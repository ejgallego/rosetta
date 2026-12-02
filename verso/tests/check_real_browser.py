"""Exercise real-server Manual tooltips and definition links in pinned Chromium."""

from datetime import datetime, timezone
from functools import partial
from hashlib import sha256
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from importlib.metadata import version
import json
from pathlib import Path
from threading import Thread
from urllib.parse import quote

from check_real_rendering import MODES, arguments, load_and_check


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        if self.path == "/favicon.ico":
            self.send_response(204)
            self.end_headers()
        else:
            super().do_GET()


def pinned_packages():
    requirements = Path(__file__).with_name("browser-requirements.txt")
    packages = {}
    for line in requirements.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, expected = line.split("==")
            actual = version(name)
            assert actual == expected, f"install {name}=={expected} from {requirements.name}"
            packages[name] = actual
    return packages


def render_hash(root):
    digest = sha256()
    for artifact in sorted(root.rglob("*")):
        if artifact.is_file():
            digest.update(artifact.relative_to(root).as_posix().encode() + b"\0")
            digest.update(sha256(artifact.read_bytes()).digest())
    return digest.hexdigest()


def check_reference(page, item, screenshots, index):
    from playwright.sync_api import expect

    reference = page.locator("[id=" + json.dumps(item["id"]) + "]")
    assert reference.text_content() == item["text"], item
    hover = reference.locator("[data-verso-hover]")
    # Wait for the generated page's binder, then reveal the tooltip using the pointer.
    popper_id = page.wait_for_function(
        "id => document.getElementById(id)?.querySelector('[data-verso-hover]')?._tippy?.popper.id",
        arg=item["id"],
    ).json_value()
    page.mouse.move(0, 0)
    hover.hover()
    tooltip = page.locator("[id=" + json.dumps(popper_id) + "]").locator(
        '.tippy-box[data-theme~="verso-rosetta"] .lsp-hover-content:visible'
    )
    tooltip.wait_for(state="visible")
    text = tooltip.text_content()
    # The browser strips a single leading newline when parsing text in <pre>.
    assert text == item["hover"].removeprefix("\n"), (item, text)
    # Move off the interactive tooltip before clicking the actual anchor.
    page.mouse.move(0, 0)
    tooltip.wait_for(state="hidden")
    link = hover.locator("xpath=ancestor::a[1]")
    assert link.get_attribute("href") == item["href"], item
    link.click()
    expected_path = f"/{item['mode']}/{item['target'][0]}"
    page.wait_for_function("""([path, id]) => {
      const current = decodeURIComponent(location.pathname);
      return (current.endsWith('/') ? current + 'index.html' : current) === path
        && decodeURIComponent(location.hash.slice(1)) === id;
    }""", arg=[expected_path, item["target"][1]])
    page.wait_for_load_state("networkidle")
    target = page.locator("[id=" + json.dumps(item["target"][1]) + "]")
    assert target.evaluate('node => node.matches(":target")'), item
    expect(target).to_be_visible()
    code = target.locator("pre code")
    expect(code).to_be_visible()
    expect(code).to_be_in_viewport()
    if screenshots:
        screenshots.mkdir(parents=True, exist_ok=True)
        target.screenshot(path=str(screenshots / f"{item['mode']}-{index:02}.png"))
    return {"mode": item["mode"], "page": item["page"], "reference": item["id"],
            "context": item["context"], "target": list(item["target"]), "hover": text,
            "click_navigation": True, "destination_source_visible": True}


def check(args):
    output = args.output.resolve()
    checks, sources, static = load_and_check(output, args.contexts, args.languages, args.occurrences)
    evidence = {"run_utc": datetime.now(timezone.utc).isoformat(), "static_html": static,
                "packages": pinned_packages(),
                "analysis_sha256": sha256((output / "analysis.json").read_bytes()).hexdigest(),
                "render_sha256": {mode: render_hash(output / mode) for mode in MODES},
                "transport": "loopback HTTP", "checks": [], "browser_source_exact": {}}
    from playwright.sync_api import sync_playwright

    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=str(output)))
    thread = Thread(target=server.serve_forever, daemon=True)
    thread.start()
    base = f"http://127.0.0.1:{server.server_port}"
    errors = []
    try:
        with sync_playwright() as p:
            executable = p.chromium.executable_path
            browser = p.chromium.launch(executable_path=executable, headless=True)
            evidence["browser"] = {"type": "chromium", "version": browser.version,
                                   "distribution": Path(executable).parents[1].name}
            context = browser.new_context(viewport={"width": 1280, "height": 960})

            def local_requests(route):
                if route.request.url.startswith(base + "/"):
                    route.continue_()
                else:
                    errors.append(f"nonlocal request {route.request.url}")
                    route.abort()

            context.route("**/*", local_requests)
            page = context.new_page()
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.on("console", lambda msg: errors.append(msg.text) if msg.type == "error" else None)
            page.on("requestfailed", lambda req: errors.append(f"{req.method} {req.url}: {req.failure}"))
            page.on("response", lambda res: errors.append(f"HTTP {res.status} {res.url}")
                    if res.status >= 400 else None)
            for mode, pages in sources.items():
                for path, expected in pages.items():
                    response = page.goto(f"{base}/{mode}/{quote(path)}", wait_until="networkidle")
                    assert response and response.ok, (mode, path)
                    rendered = page.locator("section.lsp-panel, code.lsp-reference").evaluate_all("""nodes =>
                      Object.fromEntries(nodes.map(node => [node.id, (node.matches('code')
                        ? node : node.querySelector('pre code')).textContent]))""")
                    assert rendered == expected, (mode, path, rendered, expected)
                evidence["browser_source_exact"][mode] = sum(len(items) for items in pages.values())
            for index, item in enumerate(checks, start=1):
                url = f"{base}/{item['mode']}/{quote(item['page'])}"
                response = page.goto(url, wait_until="networkidle")
                assert response and response.ok, item
                evidence["checks"].append(check_reference(page, item, args.screenshots, index))
            assert not errors, "browser reported runtime errors"
            evidence["runtime_errors"] = errors
            browser.close()
    except Exception as error:
        if errors:
            raise RuntimeError("\n".join(sorted(set(errors)))) from error
        raise
    finally:
        server.shutdown()
        server.server_close()
        thread.join()
    result = json.dumps(evidence, indent=2, ensure_ascii=False)
    if args.evidence:
        args.evidence.parent.mkdir(parents=True, exist_ok=True)
        args.evidence.write_text(result + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    parser = arguments(__doc__)
    parser.add_argument("--evidence", type=Path, help="write browser observations and artifact digests as JSON")
    parser.add_argument("--screenshots", type=Path, help="save clicked-definition screenshots")
    args = parser.parse_args()
    if args.occurrences < 1:
        parser.error("--occurrences must be positive")
    check(args)
