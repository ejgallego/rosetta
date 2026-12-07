"""Check real-server Manual rendering using the saved analysis bundle."""

import argparse
from html.parser import HTMLParser
import json
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit

MODES = ("html-single", "html-multi")
DISALLOWED_HOVER_TAGS = {"a", "img", "script", "iframe", "style"}
EXPECTED_MARKDOWN_HOVERS = {
    ("rust", "step"): (
        "\n```rust\nrosetta_real_acceptance\n```\n\n```rust\npub fn step(n: u64) -> u64\n```",
        [
            ("pre", "rosetta_real_acceptance"),
            ("pre", "pub fn step(n: u64) -> u64"),
        ],
    ),
    ("rocq", "step"): (
        "```coq\nstep: nat -> nat\n```\n - **full path**: `Probe.step`\n",
        [
            ("pre", "step: nat -> nat"),
            ("ul", "full path: Probe.step"),
        ],
    ),
}
SITE = "https://manual.invalid/"


class Node:
    def __init__(self, tag, attrs):
        self.tag = tag
        self.attrs = dict(attrs)
        self.children = []

    def text(self):
        return "".join(c if isinstance(c, str) else c.text() for c in self.children)

    def find(self, predicate):
        for child in self.children:
            if isinstance(child, Node):
                if predicate(child):
                    yield child
                yield from child.find(predicate)

    def has_class(self, name):
        return name in (self.attrs.get("class") or "").split()


class Document(HTMLParser):
    VOID_TAGS = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link",
                 "meta", "param", "source", "track", "wbr"}

    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.root = Node("document", [])
        self.stack = [self.root]
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        node = Node(tag, attrs)
        self.stack[-1].children.append(node)
        if tag not in self.VOID_TAGS:
            self.stack.append(node)

    def handle_endtag(self, tag):
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        self.stack[-1].children.append(data)


def local_target(href, base=SITE):
    reference = urlsplit(href)
    assert not reference.scheme and not reference.netloc, href
    url = urlsplit(urljoin(base, href))
    assert (url.scheme, url.netloc) == ("https", "manual.invalid"), href
    path = unquote(url.path).lstrip("/")
    if not path or path.endswith("/"):
        path += "index.html"
    return path, unquote(url.fragment)


def link_and_hover(node, enclosing_link, location):
    links = list(node.find(lambda n: n.tag == "a"))
    # Verso can wrap the reference in a link instead of emitting a link inside it.
    if enclosing_link is not None:
        links.append(enclosing_link)
    assert len(links) == 1, (location, "expected one definition link")
    link = links[0]
    href = link.attrs.get("href")
    assert href, (location, "empty definition href")
    hovers = list(node.find(lambda n: "data-verso-hover" in n.attrs))
    assert len(hovers) == 1, (location, "expected one hover span")
    assert hovers[0] in link.find(lambda n: "data-verso-hover" in n.attrs), location
    return href, hovers[0].attrs["data-verso-hover"]


def first_authored_location(mode, request, locations):
    # Each request appears in the DOM in authored order in the single-page render.
    if mode == "html-single":
        assert all(path == "index.html" for path, _ in locations), (request["key"], locations)
        return locations[0]
    # The multi-page fixture puts each context in its own chapter under both inclusions.
    first = []
    for location in locations:
        parts = Path(location[0]).parts
        assert len(parts) == 3, (request["key"], location)
        inclusion, chapter, page = parts
        assert inclusion in {"first", "second"} and page == "index.html", (request["key"], location)
        assert chapter.casefold() == request["context"].casefold(), (request["key"], location)
        if inclusion == "first":
            first.append(location)
    assert len(first) == 1, (request["key"], "expected one first authored occurrence", locations)
    return first[0]


def check_mode(root, snapshots, occurrences):
    pages = {p.relative_to(root).as_posix(): Document(p.read_text(encoding="utf-8")).root
             for p in sorted(root.rglob("*.html"))}
    assert pages, f"no pages in {root}"
    docs = json.loads((root / "-verso-docs.json").read_text(encoding="utf-8"))
    xref = json.loads((root / "xref.json").read_text(encoding="utf-8"))
    entries = xref["Rosetta.Request"]["contents"]
    assert set(entries) == set(snapshots), (root, "Rosetta cross-reference keys differ")
    registered, by_id = {}, {}
    for key, targets in entries.items():
        assert len(targets) == 1, (key, targets)
        target = targets[0]
        path, fragment = local_target(target["address"])
        assert not fragment, target
        registered[key] = path, target["id"]
        # Verso gives repeated tags a further '-next' suffix each time.
        for index in range(occurrences):
            identifier = target["id"] + "-next" * index
            assert identifier not in by_id, f"fixture tag collision: {identifier}"
            by_id[identifier] = key

    seen_ids = set()
    sources, panel_links, linked_references = {}, [], []
    locations = {key: [] for key in snapshots}
    for path, page in pages.items():
        ids = [n.attrs["id"] for n in page.find(lambda n: "id" in n.attrs)]
        assert len(ids) == len(set(ids)), f"duplicate IDs in {root / path}"
        base_tag = next(page.find(lambda n: n.tag == "base"), None)
        page_url = urljoin(SITE, path)
        base = urljoin(page_url, base_tag.attrs.get("href") or "") if base_tag else page_url
        for node in page.find(lambda n: "href" in n.attrs):
            # Verso emits bare hrefs in navigation when the destination is absent.
            href = node.attrs["href"] or ""
            parsed = urlsplit(href.replace("\\", "/"))
            assert parsed.scheme not in {"file", "vscode"} and len(parsed.scheme) != 1, href
            if not parsed.scheme and not parsed.netloc:
                assert not unquote(parsed.path).startswith(("/home/", "/tmp/", "/Users/")), href
        enclosing_links = {child: link for link in page.find(lambda n: n.tag == "a")
                           for child in link.find(lambda n: n.has_class("lsp-reference"))}
        for node in page.find(lambda n: n.has_class("lsp-panel") or n.has_class("lsp-reference")):
            identifier = node.attrs["id"]
            location = path, identifier
            assert identifier in by_id and identifier not in seen_ids, location
            seen_ids.add(identifier)
            key = by_id[identifier]
            locations[key].append(location)
            snapshot = snapshots[key]
            request = snapshot["request"]
            is_reference = request["kind"] == "reference"
            assert node.has_class("lsp-reference" if is_reference else "lsp-panel"), location
            code = node if is_reference else next(node.find(lambda n: n.tag == "code"))
            assert code.text() == request["text"], (location, code.text(), request["text"])
            sources.setdefault(path, {})[identifier] = request["text"]
            if not is_reference:
                targets = {local_target(link.attrs["href"], base) for link in code.find(lambda n: n.tag == "a")}
                if targets:
                    panel_links.append((key, location, targets))
                continue
            href, hover_id = link_and_hover(node, enclosing_links.get(node), location)
            queries = snapshot["queries"]
            local_keys = {k for q in queries for k in q["localTargets"]}
            assert len(local_keys) == 1, (location, local_keys)
            target_key = next(iter(local_keys))
            target_request = snapshots[target_key]["request"]
            assert target_request["kind"] == "code", target_request
            assert target_request["context"] == request["context"], (location, target_request)
            target = local_target(href, base)
            expected_hovers = [q["hover"]["ok"]["value"] for q in queries
                               if isinstance(q["hover"], dict) and q["hover"].get("ok", {}).get("value")]
            html = docs[int(hover_id)] if isinstance(docs, list) else docs[hover_id]
            hover_root = Document(html).root
            assert not any(hover_root.find(lambda n: n.tag in DISALLOWED_HOVER_TAGS)), (location, html)
            box = next(hover_root.find(lambda n: n.has_class("lsp-hover")), None)
            assert box is not None, (location, html)
            sections = [c for c in box.children if isinstance(c, Node) and c.tag != "hr"]
            assert sections, (location, html)

            def is_plain_pre(node):
                return node.tag == "pre" and not any(isinstance(c, Node) and c.tag == "code" for c in node.children)

            # HTML parsing drops one initial newline in a plaintext <pre>.
            fragments = [n.text().removeprefix("\n") if is_plain_pre(n) else n.text()
                         for n in sections]
            hover = "\n".join(fragments)
            rendered_blocks = [(n.tag, n.text()) for n in sections]
            expected_markdown = EXPECTED_MARKDOWN_HOVERS.get((request["context"], request["text"]))

            def matches_hover(item):
                raw = item["text"]
                if item["format"] != "markdown":
                    return hover == raw.removeprefix("\n")
                if expected_markdown is None:
                    return False
                expected_raw, expected_blocks = expected_markdown
                return raw == expected_raw and rendered_blocks == expected_blocks

            assert any(map(matches_hover, expected_hovers)) and request["text"] in hover, (location, hover)
            linked_references.append((target_key, {
                "mode": root.name, "page": path, "id": identifier, "href": href,
                "target": target, "context": request["context"], "text": request["text"], "hover": hover,
            }))
    assert seen_ids == by_id.keys(), (root, "missing occurrences", sorted(by_id.keys() - seen_ids))
    first = {}
    for key, snapshot in snapshots.items():
        first[key] = first_authored_location(root.name, snapshot["request"], locations[key])
        assert registered[key] == first[key], (key, "xref differs from first authored occurrence",
                                               registered[key], first[key])
    for key, location, targets in panel_links:
        snapshot = snapshots[key]
        local_keys = {q["localTargets"][0] for q in snapshot["queries"] if len(q["localTargets"]) == 1}
        allowed = {first[k] for k in local_keys if snapshots[k]["request"]["kind"] == "code"
                   and snapshots[k]["request"]["context"] == snapshot["request"]["context"]}
        assert targets <= allowed, (location, "unexpected code panel links", targets - allowed)
    references = []
    for target_key, reference in linked_references:
        assert reference["target"] == first[target_key], (reference, first[target_key])
        references.append(reference)
    summary = {"pages": len(pages), "references": len(references), "requests": len(seen_ids),
               "unicode_exact": True}
    return references, sources, summary


def load_and_check(output, contexts, languages, occurrences):
    bundle = json.loads((output / "analysis.json").read_text(encoding="utf-8"))
    context_languages = {c["key"]: c["languageId"] for c in bundle["contexts"]}
    assert context_languages.keys() == set(contexts), bundle["contexts"]
    assert len(context_languages) == len(bundle["contexts"]), "duplicate context keys"
    assert set(context_languages.values()) == set(languages), bundle["contexts"]
    snapshots = {s["request"]["key"]: s for s in bundle["requests"]}
    assert len(snapshots) == len(bundle["requests"]), "duplicate bundle request keys"
    for snapshot in snapshots.values():
        request = snapshot["request"]
        assert request["kind"] in {"code", "reference"}, request
        assert context_languages[request["context"]] == snapshot["languageId"], snapshot
    assert any(not s["request"]["text"].isascii() for s in snapshots.values()
               if s["request"]["kind"] == "code"), "fixture must exercise Unicode source"
    assert {s["request"]["context"] for s in snapshots.values()
            if s["request"]["kind"] == "reference"} == set(contexts), "missing context reference"
    checks, sources, summaries = [], {}, {}
    for mode in MODES:
        references, sources[mode], summaries[mode] = check_mode(output / mode, snapshots, occurrences)
        checks.extend(references)
    return checks, sources, summaries


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("output", type=Path, help="directory containing analysis.json and both HTML trees")
    parser.add_argument("--contexts", nargs="+", required=True)
    parser.add_argument("--languages", nargs="+", required=True)
    parser.add_argument("--occurrences", type=int, default=2)
    return parser


if __name__ == "__main__":
    parser = arguments(__doc__)
    args = parser.parse_args()
    if args.occurrences < 1:
        parser.error("--occurrences must be positive")
    _, _, summary = load_and_check(args.output, args.contexts, args.languages, args.occurrences)
    print(json.dumps({"static_html": summary}, indent=2))
