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
"""

import json
import os
import subprocess
import sys


def read_msg():
    headers = {}
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        k, v = line.decode().split(":", 1)
        headers[k.strip().lower()] = v.strip()
    return json.loads(sys.stdin.buffer.read(int(headers["content-length"])).decode())


def send(msg):
    body = json.dumps({"jsonrpc": "2.0", **msg}).encode()
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    sys.stdout.buffer.flush()


VALID_MODES = frozenset(
    {"ws_tag", "hold_stdio", "count_rpc", "tokenless", "slow_hover", "ws_hover"}
)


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

    while True:
        msg = read_msg()
        if msg is None:
            break
        meth = msg.get("method")

        if meth == "initialize":
            caps = {"textDocumentSync": 1}
            if mode == "count_rpc":
                caps.update({"hoverProvider": True, "definitionProvider": True})
            elif mode in ("tokenless", "slow_hover", "ws_hover"):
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
            else:
                send({"id": msg["id"], "result": None})

        elif meth == "textDocument/definition" and mode == "count_rpc":
            with open(os.environ["ROSETTA_COUNT_LOG"], "a") as f:
                f.write(
                    json.dumps({"method": meth, "pos": msg["params"]["position"]})
                    + "\n"
                )
            send({"id": msg["id"], "result": []})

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
