#!/usr/bin/env python3
"""Parameterized deterministic mock LSP server for VersoRosetta tests.

Usage: python3 mock_lsp.py <mode>

Modes:
  ws_tag     Publish/pull diagnostics tagged with cwd basename; BAD_ONCE=1
             emits malformed JSON once (recording `tripped` in cwd) to test
             retired-transport eviction.
  hold_stdio Spawn a detached helper holding stdout/stderr open when
             ROSETTA_HOLD=1 (default) until ROSETTA_RELEASE exists, then write
             ROSETTA_DONE. Used to verify incomplete CloseReport handling.
  count_rpc  Advertise hoverProvider + definitionProvider, append JSON lines
             for hover/definition requests to ROSETTA_COUNT_LOG.
  tokenless  Advertise hoverProvider only (no semantic tokens), log hover
             positions to ROSETTA_TOKENLESS_LOG, return unsanitized Markdown.
  slow_hover Block on textDocument/hover (writing ROSETTA_SLOW_STARTED) until
             matching $/cancelRequest arrives (writing ROSETTA_SLOW_CANCELLED
             and replying -32800).
  ws_hover   Advertise hoverProvider and return `hover-from-<cwd basename>`.
  restore_probe
             Advertise hoverProvider, track overlay text across didOpen/didChange,
             log events to ROSETTA_PROBE_LOG, optionally hold textDocument/diagnostic
             while ROSETTA_HOLD_DIAG exists (signalling ROSETTA_DIAG_STARTED and
             releasing on ROSETTA_RELEASE_DIAG or $/cancelRequest unless
             ROSETTA_IGNORE_CANCEL exists), and return `hover:<text>` on hover.
"""

import json
import os
import select
import subprocess
import sys


class MsgReader:
    def __init__(self, fd):
        self.fd = fd
        self.buf = bytearray()
        self.eof = False

    def _try_parse(self):
        sep = self.buf.find(b"\r\n\r\n")
        sep_len = 4
        if sep == -1:
            sep = self.buf.find(b"\n\n")
            sep_len = 2
        if sep == -1:
            return None
        headers = {}
        for line in bytes(self.buf[:sep]).splitlines():
            if b":" in line:
                k, v = line.decode().split(":", 1)
                headers[k.strip().lower()] = v.strip()
        length = int(headers["content-length"])
        total = sep + sep_len + length
        if len(self.buf) < total:
            return None
        body = bytes(self.buf[sep + sep_len : total])
        del self.buf[:total]
        return json.loads(body.decode())

    def read_msg(self, timeout=None):
        msg = self._try_parse()
        if msg is not None:
            return (True, msg)
        if self.eof:
            return (True, None)
        while True:
            if timeout is None:
                select.select([self.fd], [], [])
            else:
                ready, _, _ = select.select([self.fd], [], [], timeout)
                if not ready:
                    return (False, None)
            chunk = os.read(self.fd, 65536)
            if not chunk:
                self.eof = True
                return (True, None)
            self.buf.extend(chunk)
            msg = self._try_parse()
            if msg is not None:
                return (True, msg)


def send(msg):
    body = json.dumps({"jsonrpc": "2.0", **msg}).encode()
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    sys.stdout.buffer.flush()


VALID_MODES = frozenset(
    {
        "ws_tag",
        "hold_stdio",
        "count_rpc",
        "tokenless",
        "slow_hover",
        "ws_hover",
        "restore_probe",
    }
)


def append_probe_log(entry):
    path = os.environ.get("ROSETTA_PROBE_LOG")
    if path:
        with open(path, "a") as f:
            f.write(json.dumps(entry) + "\n")


def main():
    if len(sys.argv) != 2:
        sys.stderr.write("usage: mock_lsp.py <mode>\n")
        sys.exit(2)
    mode = sys.argv[1]
    if mode not in VALID_MODES:
        sys.stderr.write(
            f"unknown mock_lsp.py mode: {mode!r} (expected one of {sorted(VALID_MODES)})\n"
        )
        sys.exit(2)
    tag = os.path.basename(os.getcwd())
    bad_once = os.environ.get("BAD_ONCE") == "1"
    tripped_flag = os.path.join(os.getcwd(), "tripped")
    pending_hover = None
    pending_diag = None
    last_text = ""
    hold_diag_path = os.environ.get("ROSETTA_HOLD_DIAG")
    release_diag_path = os.environ.get("ROSETTA_RELEASE_DIAG")
    diag_started_path = os.environ.get("ROSETTA_DIAG_STARTED")
    diag_cancelled_path = os.environ.get("ROSETTA_DIAG_CANCELLED")
    ignore_cancel_path = os.environ.get("ROSETTA_IGNORE_CANCEL")
    reader = MsgReader(sys.stdin.fileno())

    while True:
        if mode == "restore_probe" and pending_diag is not None:
            if release_diag_path and os.path.exists(release_diag_path):
                append_probe_log({"event": "diag_done", "id": pending_diag})
                send({"id": pending_diag, "result": {"items": []}})
                pending_diag = None
                continue
            has_msg, msg = reader.read_msg(timeout=0.01)
            if not has_msg:
                continue
        else:
            _, msg = reader.read_msg(timeout=None)
        if msg is None:
            break
        meth = msg.get("method")

        if meth == "initialize":
            caps = {"textDocumentSync": 1}
            if mode == "count_rpc":
                caps.update({"hoverProvider": True, "definitionProvider": True})
            elif mode in ("tokenless", "slow_hover", "ws_hover", "restore_probe"):
                caps["hoverProvider"] = True
            elif mode == "hold_stdio" and os.environ.get("ROSETTA_HOLD", "1") == "1":
                rel = os.environ["ROSETTA_RELEASE"]
                done = os.environ["ROSETTA_DONE"]
                holder_code = (
                    "import os, time\n"
                    "deadline = time.monotonic() + 10\n"
                    f"while not os.path.exists({rel!r}) and time.monotonic() < deadline:\n"
                    "    time.sleep(0.01)\n"
                    f"open({done!r}, 'w').write('1')\n"
                )
                subprocess.Popen(
                    [sys.executable, "-c", holder_code],
                    start_new_session=True,
                    stdin=subprocess.DEVNULL,
                    stdout=sys.stdout,
                    stderr=sys.stderr,
                )
            send({"id": msg["id"], "result": {"capabilities": caps}})

        elif meth == "textDocument/didOpen" and mode == "restore_probe":
            last_text = msg["params"]["textDocument"]["text"]
            append_probe_log({"event": "didOpen", "text": last_text})

        elif meth == "textDocument/didChange" and mode == "restore_probe":
            changes = msg["params"].get("contentChanges", [])
            if changes:
                last_text = changes[-1].get("text", last_text)
            append_probe_log({"event": "didChange", "text": last_text})

        elif meth == "textDocument/didOpen" and mode == "ws_tag":
            doc = msg["params"]["textDocument"]
            send(
                {
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": doc["uri"],
                        "version": doc["version"],
                        "diagnostics": [
                            {
                                "range": {
                                    "start": {"line": 0, "character": 0},
                                    "end": {"line": 0, "character": 3},
                                },
                                "severity": 2,
                                "message": "from-" + tag,
                            }
                        ],
                    },
                }
            )

        elif meth == "textDocument/diagnostic":
            if mode == "ws_tag":
                if bad_once and not os.path.exists(tripped_flag):
                    with open(tripped_flag, "w") as f:
                        f.write("1")
                    sys.stdout.buffer.write(b"Content-Length: 5\r\n\r\n{bad!")
                    sys.stdout.buffer.flush()
                    break
                send(
                    {
                        "id": msg["id"],
                        "result": {
                            "items": [
                                {
                                    "range": {
                                        "start": {"line": 0, "character": 0},
                                        "end": {"line": 0, "character": 3},
                                    },
                                    "severity": 2,
                                    "message": "from-" + tag,
                                }
                            ]
                        },
                    }
                )
            elif mode == "restore_probe":
                append_probe_log(
                    {"event": "diag_start", "id": msg["id"], "text": last_text}
                )
                if hold_diag_path and os.path.exists(hold_diag_path):
                    pending_diag = msg["id"]
                    if diag_started_path:
                        with open(diag_started_path, "w") as f:
                            f.write(str(msg["id"]))
                else:
                    append_probe_log({"event": "diag_done", "id": msg["id"]})
                    send({"id": msg["id"], "result": {"items": []}})
            else:
                send({"id": msg["id"], "result": {"items": []}})

        elif meth == "textDocument/hover":
            if mode == "count_rpc":
                with open(os.environ["ROSETTA_COUNT_LOG"], "a") as f:
                    f.write(
                        json.dumps({"method": meth, "pos": msg["params"]["position"]})
                        + "\n"
                    )
                send(
                    {
                        "id": msg["id"],
                        "result": {"contents": {"kind": "plaintext", "value": "h"}},
                    }
                )
            elif mode == "tokenless":
                pos = msg["params"]["position"]
                with open(os.environ["ROSETTA_TOKENLESS_LOG"], "a") as f:
                    f.write(f"{pos['line']}:{pos['character']}\n")
                send(
                    {
                        "id": msg["id"],
                        "result": {
                            "contents": {
                                "kind": "markdown",
                                "value": "**rocq-term** <script>alert(1)</script> [bad](javascript:x)",
                            }
                        },
                    }
                )
            elif mode == "slow_hover":
                pending_hover = msg["id"]
                with open(os.environ["ROSETTA_SLOW_STARTED"], "w") as f:
                    f.write("1")
            elif mode == "ws_hover":
                send(
                    {
                        "id": msg["id"],
                        "result": {
                            "contents": {
                                "kind": "markdown",
                                "value": "hover-from-" + tag,
                            }
                        },
                    }
                )
            elif mode == "restore_probe":
                append_probe_log(
                    {
                        "event": "hover",
                        "pos": msg["params"]["position"],
                        "text": last_text,
                    }
                )
                send(
                    {
                        "id": msg["id"],
                        "result": {
                            "contents": {
                                "kind": "markdown",
                                "value": "hover:" + last_text.strip(),
                            }
                        },
                    }
                )
            else:
                send({"id": msg["id"], "result": None})

        elif meth == "textDocument/definition" and mode == "count_rpc":
            with open(os.environ["ROSETTA_COUNT_LOG"], "a") as f:
                f.write(
                    json.dumps({"method": meth, "pos": msg["params"]["position"]})
                    + "\n"
                )
            send({"id": msg["id"], "result": []})

        elif meth == "$/cancelRequest" and mode == "restore_probe":
            if pending_diag is not None and msg["params"].get("id") == pending_diag:
                append_probe_log({"event": "diag_cancel", "id": pending_diag})
                if diag_cancelled_path:
                    with open(diag_cancelled_path, "w") as f:
                        f.write(str(pending_diag))
                if not (ignore_cancel_path and os.path.exists(ignore_cancel_path)):
                    send(
                        {
                            "id": pending_diag,
                            "error": {"code": -32800, "message": "cancelled"},
                        }
                    )
                    pending_diag = None

        elif meth == "$/cancelRequest" and mode == "slow_hover":
            if pending_hover is not None and msg["params"].get("id") == pending_hover:
                with open(os.environ["ROSETTA_SLOW_CANCELLED"], "w") as f:
                    f.write("1")
                send(
                    {
                        "id": pending_hover,
                        "error": {"code": -32800, "message": "cancelled"},
                    }
                )
                pending_hover = None

        elif meth == "shutdown":
            send({"id": msg["id"], "result": None})

        elif meth == "exit":
            break


if __name__ == "__main__":
    main()
