"""Deterministic stdio peer for the experimental Lean client. No dependencies."""

import json
import os
import re
import signal
import sys
import threading
import time
from pathlib import Path
from urllib.parse import unquote, urlsplit


def process_fields(pid):
    with open(f"/proc/{pid}/stat", "rb") as status:
        return status.read().rsplit(b")", 1)[1].decode("ascii").split()


def descendant_running(pid, group, started):
    try:
        fields = process_fields(pid)
    except (FileNotFoundError, ProcessLookupError):
        return False
    return fields[2] == group and fields[19] == started and fields[0] not in ("Z", "X")


if len(sys.argv) > 1 and sys.argv[1] == "--check-descendant":
    _, _, pid_arg, group, started, timeout_ms = sys.argv
    pid = int(pid_arg)
    deadline = time.monotonic() + int(timeout_ms) / 1000
    while descendant_running(pid, group, started):
        if time.monotonic() >= deadline:
            raise SystemExit(f"process {pid} is still running")
        time.sleep(0.01)
    sys.exit(0)


if sys.argv[1:] == ["--mark-spawn"]:
    Path("spawned").touch()


def process_identity(pid):
    fields = process_fields(pid)
    assert fields[0] not in ("Z", "X")
    return {"pid": pid, "group": fields[2], "started": fields[19]}


def wait_for_test_cleanup(path, traffic=None):
    deadline = time.monotonic() + 15
    while path.parent.exists() and not path.exists() and time.monotonic() < deadline:
        if traffic is not None:
            data = sys.stdin.buffer.read1()
            if data:
                traffic.write(data)
        time.sleep(0.01)


def spawn_descendant(*, escaped=False, detached=False, release=None):
    ready_read, ready_write = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(ready_read)
        if escaped:
            os.setsid()
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        if detached:
            with open("/proc/self/comm", "wb") as comm:
                comm.write(b"lsp)child\xff")
            with open(os.devnull, "r+b", buffering=0) as null:
                for fd in (0, 1, 2):
                    os.dup2(null.fileno(), fd)
        os.write(ready_write, b"r")
        os.close(ready_write)
        if release is not None:
            wait_for_test_cleanup(release)
        else:
            # Bound the lifetime even when cleanup under test is broken or an RPC reply is lost.
            time.sleep(30)
        os._exit(0)
    os.close(ready_write)
    try:
        assert os.read(ready_read, 1) == b"r"
    finally:
        os.close(ready_read)
    return pid


write_lock = threading.Lock()
chatter = {}
held = None
client_request = None
document_request = None
hold_next_token = False
held_feature = None
hover_override = None
cancelled_requests = []
mode = None
shutdown_delay_ms = 0
exit_delay_ms = 0
config_overflow = False
shutdown_seen = False
source_uri = None
target_uri = None
token_mode = None
expected_token_range = None
document_opens = 0
definition_requests = 0
documents = {}


def send(message):
    data = json.dumps({"jsonrpc": "2.0", **message}, ensure_ascii=False).encode()
    with write_lock:
        sys.stdout.buffer.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        sys.stdout.buffer.flush()


def reply(request_id, result):
    send({"id": request_id, "result": result})


def workspace_symbol(name, container, *, resolve=None):
    location = {"uri": source_uri}
    symbol = {"name": name, "kind": 12, "location": location}
    if container is not None:
        symbol["containerName"] = container
    if resolve is None:
        location["range"] = {"start": {"line": 0, "character": 10 if container == "Other" else 9},
                             "end": {"line": 0, "character": 26}}
    else:
        symbol["data"] = resolve
    return symbol


def diagnostics(uri, version, message=None):
    items = [] if message is None else [{
        "range": {"start": {"line": 0, "character": 0},
                  "end": {"line": 0, "character": 1}},
        "severity": 2, "message": message,
    }]
    send({"method": "textDocument/publishDiagnostics", "params": {
        "uri": uri, "version": version, "diagnostics": items,
    }})


def isabelle_decorations(document):
    wire_uri = document["uri"]
    uri = wire_uri.replace("%2B", "+")
    assert "/root+dir/" in uri and uri != wire_uri
    lines = document["text"].splitlines()
    scenario = lines[1].removeprefix("typedecl ")
    marker = re.fullmatch(r'term "([a-z0-9_]+) :: prop"', lines[-2])
    assert marker and lines[-1] == "end"
    marker_line = len(lines) - 2
    marker_span = [marker_line, marker.start(1), marker_line, marker.end(1)]
    other_uri = uri.rsplit("/", 1)[0] + "/Earlier.thy"

    def publish(target, **changes):
        entries = [{"type": key, "content": [{"range": span} for span in spans]}
                   for key, spans in changes.items()]
        send({"method": "PIDE/decoration", "params": {"uri": target, "entries": entries}})

    classes = """text_main text_keyword1 text_keyword2 text_keyword3 text_quasi_keyword
        text_improper text_operator text_tfree text_tvar text_free text_skolem text_bound
        text_var text_inner_numeral text_inner_quoted text_inner_cartouche text_comment1
        text_comment2 text_comment3 text_dynamic text_class_parameter text_antiquote
        text_raw_text text_plain_text background_unprocessed1 background_running1
        background_canceled text_overview_unprocessed text_overview_running""".split()
    publish(uri, **dict.fromkeys(classes, []))
    if scenario == "no_marker":
        publish(uri, text_free=[[marker_line, 0, marker_line, 4]])
        publish(other_uri, text_free=[marker_span])
        return
    publish(uri, background_running1=[[1, 0, 1, len(lines[1])]])
    publish(uri, text_free=[marker_span])
    if scenario == "running":
        publish(other_uri, background_running1=[])
        return
    assert scenario == "ready"
    publish(uri, text_keyword1=[[1, 0, 1, 4]])
    publish(uri, text_keyword1=[[1, 0, 1, 8]])
    extent = {"start": {"line": 1, "character": 0}, "end": {"line": 1, "character": 8}}
    # Unversioned diagnostics may vary URI encoding. Aliases and distinct URI
    # resources must leave the accepted evidence intact.
    for target, message in [(uri, "plus diagnostic"),
                            (uri.replace("/root+dir/", "/root+dir/./"), "dot segment"),
                            (uri.replace("file://", "file://unrelated"), "remote file"),
                            (uri + "?view=preview", "query URI"), (uri + "#preview", "fragment URI")]:
        send({"method": "textDocument/publishDiagnostics", "params": {
            "uri": target, "diagnostics": [{"range": extent, "message": message}],
        }})
    publish(uri, background_running1=[])


def chat(request_id, stopped):
    while not stopped.wait(0.003):
        send({"method": "window/logMessage", "params": {"type": 3, "message": "busy"}})
    # A late response must never answer the next operation.
    reply(request_id, "late")


def utf16_offset(text, position):
    breaks = list(re.finditer(r"\r\n|\r|\n", text))
    line = position["line"]
    assert 0 <= line <= len(breaks)
    start = breaks[line - 1].end() if line else 0
    end = breaks[line].start() if line < len(breaks) else len(text)
    prefix = text[start:end].encode("utf-16-le")[:2 * position["character"]]
    return start + len(prefix.decode("utf-16-le"))


class AnalysisPeer:
    features = {"hold-tokens": "textDocument/semanticTokens/full",
                "hold-hover": "textDocument/hover",
                "hold-definition": "textDocument/definition"}
    identifier = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")

    def __init__(self, token_mode, hold_first_diagnostic, push_diagnostics, definition_targets=None):
        self.token_mode = token_mode
        self.documents = {}
        self.document_events = []
        self.requests = []
        self.hold_next_diagnostic = hold_first_diagnostic
        self.push_diagnostics = push_diagnostics
        self.definition_targets = definition_targets or {}

    def tokens(self, text):
        data = []
        previous_line, previous_character = 0, 0
        for line_number, line in enumerate(text.split("\n")):
            for match in self.identifier.finditer(line):
                character = len(line[:match.start()].encode("utf-16-le")) // 2
                token_type = 0 if match.group() in ("def", "check") else 1
                delta = character - previous_character if line_number == previous_line else character
                data.extend([line_number - previous_line, delta, len(match.group()), token_type, 0])
                previous_line, previous_character = line_number, character
        return data

    def feature(self, method, request_id, params):
        uri = params["textDocument"]["uri"]
        text = self.documents[uri]
        self.requests.append({"method": method, "id": request_id, "uri": uri,
                              "position": params.get("position")})
        if method == "textDocument/diagnostic":
            if self.hold_next_diagnostic:
                self.hold_next_diagnostic = False
                send({"method": "test/analysis-held", "params": {}})
            else:
                reply(request_id, {"kind": "full", "items": []})
            return
        if method == self.features.get(self.token_mode):
            send({"method": "test/analysis-held", "params": {}})
            return
        if self.token_mode == "delay-features":
            time.sleep(0.25)
        if method == "textDocument/semanticTokens/full":
            assert self.token_mode != "none"
            reply(request_id, {"data": self.tokens(text)})
            return
        position = utf16_offset(text, params["position"])
        word = next(match.group() for match in self.identifier.finditer(text)
                    if match.start() <= position < match.end())
        if method == "textDocument/hover":
            reply(request_id, {"contents": "mock hover " + word})
            return
        if word in self.definition_targets:
            reply(request_id, self.definition_targets[word])
            return
        first = next(match for match in self.identifier.finditer(text) if match.group() == word)
        before = text[:first.start()]
        start = {"line": before.count("\n"),
                 "character": len(before.rsplit("\n", 1)[-1].encode("utf-16-le")) // 2}
        extent = {"start": start, "end": {**start, "character": start["character"] + len(word)}}
        path = urlsplit(uri)
        target_uri = Path(unquote(path.path)).resolve().as_uri() if path.scheme == "file" else uri
        reply(request_id, [{"targetUri": target_uri, "targetRange": extent, "targetSelectionRange": extent}])

    def handle(self, method, request_id, params):
        if method == "initialize":
            capabilities = {"positionEncoding": "utf-16", "textDocumentSync": 1,
                            "hoverProvider": True, "definitionProvider": True,
                            "diagnosticProvider": {"interFileDependencies": False,
                                                   "workspaceDiagnostics": False}}
            if self.token_mode != "none":
                capabilities["semanticTokensProvider"] = {"full": True, "legend": {
                    "tokenTypes": ["keyword", "function"], "tokenModifiers": []}}
            result = {"capabilities": capabilities}
            if self.push_diagnostics:
                result["offsetEncoding"] = "utf-16"
            reply(request_id, result)
        elif method == "textDocument/didOpen":
            document = params["textDocument"]
            assert document["uri"] not in self.documents
            self.documents[document["uri"]] = document["text"]
            self.document_events.append([method, document["uri"]])
            if self.push_diagnostics:
                diagnostics(document["uri"], document["version"])
        elif method == "textDocument/didChange":
            uri = params["textDocument"]["uri"]
            assert uri in self.documents
            self.documents[uri] = params["contentChanges"][0]["text"]
            self.document_events.append([method, uri])
        elif method == "textDocument/didClose":
            uri = params["textDocument"]["uri"]
            del self.documents[uri]
            self.document_events.append([method, uri])
        elif method == "test/document-text":
            reply(request_id, self.documents[params["textDocument"]["uri"]])
        elif method == "test/analysis-state":
            reply(request_id, {"pid": os.getpid(), "openUris": list(self.documents),
                               "documentEvents": self.document_events, "requests": self.requests})
        elif method == "textDocument/diagnostic" or method in self.features.values():
            self.feature(method, request_id, params)
        else:
            return False
        return True


analysis_peer = None


while True:
    headers = {}
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            # These adversarial peers also ignore EOF. The wait-eof peer
            # deliberately exits here to exercise exclusive stdin ownership.
            if mode in ("ignore-shutdown", "ignore-term"):
                while True:
                    time.sleep(60)
            sys.exit(0)
        if line == b"\r\n":
            break
        key, value = line.decode().split(":", 1)
        headers[key.lower()] = value.strip()
    message = json.loads(sys.stdin.buffer.read(int(headers["content-length"])))
    method = message.get("method")
    request_id = message.get("id")
    params = message.get("params", {})
    if held_feature is not None and method == held_feature["method"]:
        assert request_id is not None
        send({"method": held_feature["signal"], "params": {"id": request_id}})
        held_feature = None
        continue
    if method == "initialize":
        options = params.get("initializationOptions") or {}
        if options.get("mode") == "analysis":
            analysis_peer = AnalysisPeer(options.get("tokenMode"), options.get("holdFirstDiagnostic", False),
                                         options.get("pushDiagnostics", False),
                                         options.get("definitionTargets"))
    if analysis_peer is not None and analysis_peer.handle(method, request_id, params):
        continue
    if method == "initialize":
        options = params.get("initializationOptions") or {}
        mode = options.get("mode")
        shutdown_delay_ms = int(options.get("shutdownDelayMs", 0))
        exit_delay_ms = int(options.get("exitDelayMs", 0))
        config_overflow = bool(options.get("configOverflow", False))
        source_uri = options.get("sourceUri")
        target_uri = options.get("targetUri")
        token_mode = options.get("tokenMode")
        expected_token_range = options.get("expectedTokenRange")
        if mode == "hold-initialize":
            release = Path.cwd() / "release-initialize"
            descendant = spawn_descendant(detached=True, release=release)
            prover = process_identity(os.getpid())
            child = process_identity(descendant)
            assert prover["group"] == child["group"] == str(prover["pid"])
            ready = Path("initialize-ready")
            pending = ready.with_suffix(".tmp")
            # Capture buffered input too, and keep the trace if the prover is killed.
            os.set_blocking(sys.stdin.fileno(), False)
            with Path("initialize-traffic").open("xb", buffering=0) as traffic:
                pending.write_text(json.dumps({"prover": prover, "descendant": child}))
                pending.replace(ready)
                wait_for_test_cleanup(release, traffic)
            os.waitpid(descendant, 0)
            sys.exit(0)
        if mode == "workspace":
            assert params["capabilities"]["textDocument"]["semanticTokens"]["requests"]["range"] is True
            send({"method": "test/status", "params": {"ready": False}})
        if mode == "ignore-term":
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
        capabilities = {
            "positionEncoding": "utf-8" if mode == "wrong-encoding" else "utf-16",
            "textDocumentSync": 2 if mode == "incremental" else 1,
            "hoverProvider": mode != "local-definition",
        }
        definition_provider = options.get("definitionProvider", True)
        if definition_provider is not None:
            capabilities["definitionProvider"] = definition_provider
        if mode == "workspace":
            capabilities["workspaceSymbolProvider"] = {"resolveProvider": True}
            if token_mode != "absent":
                capabilities["semanticTokensProvider"] = {
                    "full": token_mode not in ("range", "none"),
                    "range": token_mode not in ("full", "none"),
                    "legend": {
                        "tokenTypes": ["type", "function"],
                        "tokenModifiers": ["declaration"],
                    },
                }
        result = {"capabilities": capabilities}
        if mode == "wrong-offset-encoding":
            result["offsetEncoding"] = "utf-8"
        elif mode == "wrong-capability-offset-encoding":
            capabilities["offsetEncoding"] = "utf-8"
        elif mode == "malformed-encoding":
            capabilities["positionEncoding"] = None
        reply(request_id, result)
    elif method == "textDocument/diagnostic" and mode == "profile":
        assert options["prover"] == "rust"
        reply(request_id, {"kind": "full", "items": []})
    elif method == "coq/getDocument" and mode == "profile":
        assert options["prover"] == "coq"
        reply(request_id, {"completed": {"status": [options.get("coqStatus", "Yes")]},
                           "version": params["textDocument"]["version"]})
    elif method == "workspace/symbol":
        query = params["query"]
        if query == "measure":
            reply(request_id, [workspace_symbol("measure", "Container"), workspace_symbol("measure", "Container"),
                               workspace_symbol("measure", "Other"), workspace_symbol("measureMore", "Container")])
        elif query == "deferred":
            reply(request_id, [workspace_symbol("deferredMore", "Container", resolve="server-error"),
                               workspace_symbol("deferredOther", 1, resolve="server-error"),
                               workspace_symbol("deferred", "Other", resolve="protocol"),
                               workspace_symbol("deferred", "Container", resolve="range")])
        elif query == "deferredMore":
            reply(request_id, [workspace_symbol(query, "Container", resolve="server-error")])
        elif query == "raw-defer":
            reply(request_id, [workspace_symbol("raw-deferred", None, resolve="range")])
        elif query == " literal::measure ":
            reply(request_id, [workspace_symbol(query, " Parent::Container ")])
        elif query == "":
            reply(request_id, [workspace_symbol(query, "Container")])
        elif query == "empty-container":
            reply(request_id, [workspace_symbol(query, "")])
        elif query == "reversed-location":
            symbol = workspace_symbol(query, "Container")
            location = symbol["location"]
            position_range = location["range"]
            position_range["start"], position_range["end"] = position_range["end"], position_range["start"]
            reply(request_id, [symbol])
        elif query in ("change-name", "change-kind", "change-container", "change-uri", "reverse-range"):
            reply(request_id, [workspace_symbol(query, "Container", resolve=query)])
        elif query == "complete-container":
            reply(request_id, [workspace_symbol(query, None, resolve=query)])
        elif query == "bad-name":
            reply(request_id, [workspace_symbol(1, "Container"), workspace_symbol(query, "Container")])
        elif query == "bad-container":
            reply(request_id, [workspace_symbol(query, 1), workspace_symbol(query, "Container")])
        elif query in ("bad-deferred-kind", "bad-deferred-container", "bad-deferred-tags"):
            symbol = workspace_symbol(query, "Container", resolve="server-error")
            if query == "bad-deferred-kind":
                del symbol["kind"]
            elif query == "bad-deferred-container":
                symbol["containerName"] = 1
            else:
                symbol["tags"] = ["invalid"]
            reply(request_id, [symbol])
        elif query in ("bad-uri", "bad-range"):
            symbol = workspace_symbol(query, "Container", resolve="server-error")
            field = "uri" if query == "bad-uri" else "range"
            symbol["location"][field] = 1
            reply(request_id, [symbol])
        elif query == "Needle" and options.get("overlayAwareSymbol"):
            target_uri = options["overlayAwareSymbol"]
            target_path = Path(unquote(urlsplit(target_uri).path))
            active_docs = analysis_peer.documents if analysis_peer is not None else documents
            src_text = active_docs.get(target_uri)
            if src_text is None:
                src_text = target_path.read_text(encoding="utf-8")
            matches = []
            for line_no, line in enumerate(src_text.splitlines()):
                col = line.find("Needle")
                if col != -1:
                    matches.append({
                        "name": "Needle", "kind": 12,
                        "location": {
                            "uri": target_uri,
                            "range": {
                                "start": {"line": line_no, "character": col},
                                "end": {"line": line_no, "character": col + len("Needle")}
                            }
                        }
                    })
                    break
            reply(request_id, matches)
        else:
            reply(request_id, [])
    elif method == "workspaceSymbol/resolve":
        if params["data"] == "server-error":
            send({"id": request_id, "error": {"code": -32097, "message": "symbol resolution failed"}})
            continue
        start = {"line": 0, "character": 0}
        end = {"line": 0, "character": 5}
        change = params["data"]
        position_range = {"start": start, "end": end}
        if change == "protocol":
            position_range = "invalid"
        elif change == "change-name":
            params["name"] += "Changed"
        elif change == "change-kind":
            params["kind"] = 5
        elif change in ("change-container", "complete-container"):
            params["containerName"] = "Other"
        elif change == "change-uri":
            params["location"]["uri"] = target_uri
        elif change == "reverse-range":
            position_range = {"start": end, "end": start}
        else:
            assert change == "range"
        params["location"]["range"] = position_range
        reply(request_id, params)
    elif method == "textDocument/hover" and mode == "workspace":
        if hover_override is not None:
            reply(request_id, hover_override)
            hover_override = None
        else:
            contents = [{"language": "test-language", "value": "MyType measure()"}, "Indexed member"]
            reply(request_id, {"contents": contents} if params["position"]["character"] == 9 else None)
    elif method == "textDocument/definition" and mode == "local-definition":
        end = {1: 1, 2: 99}[params["position"]["line"]]
        start = {"line": 0, "character": 0}
        reply(request_id, [{"targetUri": params["textDocument"]["uri"],
                            "targetRange": {"start": start, "end": {"line": 1, "character": 0}},
                            "targetSelectionRange": {"start": start, "end": {"line": 0, "character": end}}}])
    elif method == "textDocument/definition" and mode == "workspace":
        definition_requests += 1
        assert params["textDocument"]["uri"] == source_uri, params
        if params["position"] == {"line": 0, "character": 9}:
            reply(request_id, [{"targetUri": target_uri,
                               "targetRange": {"start": {"line": 0, "character": 0},
                                               "end": {"line": 0, "character": 17}},
                               "targetSelectionRange": {"start": {"line": 0, "character": 7},
                                                        "end": {"line": 0, "character": 13}},
                               "originSelectionRange": {"start": {"line": 0, "character": 9},
                                                        "end": {"line": 0, "character": 15}}}])
        else:
            assert params["position"] == {"line": 0, "character": 16}, params
            reply(request_id, [{"uri": target_uri,
                               "range": {"start": {"line": line, "character": 7},
                                         "end": {"line": line, "character": 14}}}
                              for line in (1, 2)])
    elif method in ("textDocument/semanticTokens/full", "textDocument/semanticTokens/range"):
        if hold_next_token:
            hold_next_token = False
            document_request = request_id
            send({"method": "test/held-highlight", "params": {}})
            continue
        if token_mode == "disconnect":
            sys.exit(0)
        if token_mode == "server-error":
            send({"id": request_id, "error": {"code": -32601, "message": "feature unavailable"}})
            continue
        if token_mode == "protocol":
            reply(request_id, {"data": [0]})
            continue
        if token_mode == "deadline":
            continue
        assert token_mode not in ("absent", "none")
        assert token_mode != "range" or method.endswith("/range")
        assert token_mode != "full" or method.endswith("/full")
        if expected_token_range is not None:
            assert params["range"] == expected_token_range, params
        data = [] if params["textDocument"]["uri"] == target_uri else [0, 9, 6, 0, 0, 0, 7, 7, 1, 1]
        reply(request_id, None if token_mode == "null" else {"data": data})
    elif method == "textDocument/didOpen":
        document_opens += 1
        document = params["textDocument"]
        if mode == "profile":
            prover = options["prover"]
            if prover == "rust":
                send({"method": "experimental/serverStatus", "params": {"quiescent": True}})
            if document["text"] == "hold diagnostics":
                diagnostics(document["uri"], None, "unversioned diagnostic")
            else:
                diagnostics(document["uri"], document["version"] - 1, "stale diagnostic")
                diagnostics(document["uri"], document["version"], prover + " diagnostic")
            continue
        if mode in ("incremental", "scope"):
            assert document["uri"] not in documents
            documents[document["uri"]] = document["text"]
        if mode == "isabelle":
            isabelle_decorations(document)
            continue
        if mode == "scope":
            uri = Path(unquote(urlsplit(document["uri"]).path)).resolve().as_uri()
            if config_overflow:
                send({"id": 9001, "method": "workspace/configuration", "params": {"items": [{"section": "large"}]}})
            diagnostics(uri, document["version"], "current canonical warning")
            diagnostics(uri, document["version"] - 1, "stale canonical warning")
            continue
        diagnostics(document["uri"], document["version"], "old warning")
        diagnostics(document["uri"], document["version"])
        diagnostics(document["uri"], document["version"] - 1, "stale warning")
    elif method == "textDocument/didChange":
        document = params["textDocument"]
        if mode == "incremental":
            uri = document["uri"]
            text = documents[uri]
            for change in params["contentChanges"]:
                start = utf16_offset(text, change["range"]["start"])
                end = utf16_offset(text, change["range"]["end"])
                text = text[:start] + change["text"] + text[end:]
            documents[uri] = text
        diagnostics(document["uri"], 1, "stale after edit")
        diagnostics(document["uri"], document["version"], "current warning")
    elif method == "textDocument/didClose" and mode in ("incremental", "scope"):
        del documents[params["textDocument"]["uri"]]
    elif method == "test/scope-state":
        reply(request_id, {"pid": os.getpid(), "documents": documents})
    elif method == "test/scope-pause":
        reply(request_id, True)
        # Wait for the next frame without draining its oversized body.
        assert sys.stdin.buffer.peek(1)
        send({"method": "test/scope-write-started"})
        deadline = time.monotonic() + 10
        while not Path("resume").exists():
            if time.monotonic() >= deadline:
                raise TimeoutError("scope test did not resume the peer")
            time.sleep(0.005)
    elif method == "test/scope-ping":
        reply(request_id, True)
    elif method == "test/document-text":
        reply(request_id, documents[params["textDocument"]["uri"]])
    elif method == "test/workspace-traffic":
        reply(request_id, {"documentOpens": document_opens, "definitionRequests": definition_requests})
    elif method == "test/readiness":
        send({"method": "test/status", "params": {"ready": False}})
        for _ in range(600):
            send({"method": "window/logMessage", "params": {"type": 3, "message": "indexing"}})
        send({"method": "test/status", "params": {"ready": True}})
        send({"method": "test/null-status", "params": None})
        for _ in range(600):
            send({"method": "window/logMessage", "params": {"type": 3, "message": "finished"}})
        reply(request_id, True)
    elif method == "test/not-ready":
        send({"method": "test/status", "params": {"ready": False}})
        for _ in range(600):
            send({"method": "window/logMessage", "params": {"type": 3, "message": "busy again"}})
        reply(request_id, True)
    elif method == "test/barrier":
        reply(request_id, True)
    elif method == "test/hold-document":
        document_request = request_id
        send({"method": "test/held-" + params["tag"], "params": {}})
    elif method == "test/hold-next-token":
        assert "params" in message and params is None, message
        hold_next_token = True
    elif method == "test/release-document":
        reply(document_request, "obsolete")
        document_request = None
        reply(request_id, True)
    elif method == "test/stop-reading":
        reply(request_id, True)
        if params == "observe-write":
            # Acknowledge the next frame as soon as it reaches the pipe, then
            # leave its oversized body unread so the client writer cannot finish.
            if not sys.stdin.buffer.read(1):
                break
            send({"method": "test/write-started"})
        while True:
            time.sleep(60)
    elif method == "test/stderr":
        sys.stderr.write("e" * 200000)
        sys.stderr.flush()
        reply(request_id, True)
    elif method in ("test/descendant", "test/escaped-descendant", "test/detached-descendant"):
        detached = method == "test/detached-descendant"
        release = Path(params) if isinstance(params, str) and params else None
        pid = spawn_descendant(
            escaped=method == "test/escaped-descendant", detached=detached, release=release
        )
        reply(request_id, process_identity(pid) if detached else pid)
        if method == "test/descendant":
            sys.exit(0)
    elif method == "test/bad-envelope":
        send({"id": request_id, "result": True, "error": {"code": -1, "message": "bad"}})
    elif method == "test/bad-error":
        send({"id": request_id, "error": {"code": "invalid", "message": "bad"}})
    elif method == "test/oversized":
        sys.stdout.buffer.write(b"Content-Length: 999999999\r\n\r\n")
        sys.stdout.buffer.flush()
    elif method == "test/partial":
        sys.stdout.buffer.write(b"Content-Length: 100\r\n\r\n{")
        sys.stdout.buffer.flush()
    elif method == "test/error":
        error = {"code": -32097, "message": "server-specific"}
        if isinstance(params, dict):
            error["code"] = params.get("code", error["code"])
            if "data" in params:
                error["data"] = params["data"]
        send({"id": request_id, "error": error})
    elif method == "test/null":
        assert "params" in message and params is None, message
        reply(request_id, None)
    elif method == "test/hover-result":
        hover_override = params
    elif method == "test/hold-feature":
        assert held_feature is None
        held_feature = params
    elif method == "test/cancellations":
        reply(request_id, cancelled_requests)
    elif method == "test/first":
        held = request_id
        send({"method": "test/held", "params": {}})
    elif method == "test/second":
        reply(request_id, "second")
        reply(held, "first")
    elif method == "test/client-request":
        client_request = request_id
        send({"id": "server-unsupported", "method": "client/registerCapability", "params": {}})
    elif method is None and request_id == "server-unsupported":
        reply(client_request, message.get("error", {}).get("code") == -32601)
    elif method == "test/chatter":
        stopped = threading.Event()
        chatter[request_id] = stopped
        threading.Thread(target=chat, args=(request_id, stopped), daemon=True).start()
    elif method == "$/cancelRequest":
        cancelled_requests.append(params["id"])
        if params["id"] in chatter:
            chatter[params["id"]].set()
    elif method == "test/isabelle-opens" and mode == "isabelle":
        reply(request_id, document_opens)
    elif method == "test/publish-diagnostics":
        send({"method": "textDocument/publishDiagnostics", "params": params})
        reply(request_id, True)
    elif method == "test/unversioned":
        send({"method": "textDocument/publishDiagnostics", "params": {
            "uri": params["uri"], "diagnostics": [],
        }})
        reply(request_id, True)
    elif method == "test/die":
        sys.stderr.write("intentional mock exit\n")
        sys.stderr.flush()
        sys.exit(7)
    elif method == "shutdown":
        if shutdown_delay_ms > 0:
            time.sleep(shutdown_delay_ms / 1000.0)
        if mode == "strict-shutdown":
            assert not shutdown_seen and "params" not in message and request_id is not None, message
            shutdown_seen = True
            print("shutdown", file=sys.stderr, flush=True)
        if mode not in ("ignore-shutdown", "ignore-term"):
            reply(request_id, None)
    elif method == "exit":
        if exit_delay_ms > 0:
            time.sleep(exit_delay_ms / 1000.0)
        if mode == "strict-shutdown":
            assert shutdown_seen and "params" not in message and "id" not in message, message
            print("exit", file=sys.stderr, flush=True)
        if mode not in ("ignore-shutdown", "ignore-term", "wait-eof"):
            sys.exit(0)
