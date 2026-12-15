#!/usr/bin/env python3
"""Stdio LSP proxy wrapping `lake env lean --server` for edit-cancellation tests.

Forwards all JSON-RPC frames verbatim except that while the path in
ROSETTA_DROP_CANCEL_FLAG exists on disk, client-to-server `$/cancelRequest`
notifications are dropped so tests can verify pure `textDocument/didChange`
cancellation (`cancelledByEdit`).
"""

import json
import os
import subprocess
import sys
import threading


def main():
    drop_flag = os.environ["ROSETTA_DROP_CANCEL_FLAG"]
    child = subprocess.Popen(
        ["lake", "env", "lean", "--server"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )

    def pump_out():
        fd = child.stdout.fileno()
        try:
            while True:
                chunk = os.read(fd, 4096)
                if not chunk:
                    break
                sys.stdout.buffer.write(chunk)
                sys.stdout.buffer.flush()
        except Exception:
            pass

    t = threading.Thread(target=pump_out, daemon=True)
    t.start()

    try:
        while True:
            headers = bytearray()
            clen = None
            while True:
                line = sys.stdin.buffer.readline()
                if not line:
                    clen = -1
                    break
                headers.extend(line)
                if line in (b"\r\n", b"\n"):
                    break
                if b":" in line:
                    k, v = line.decode("ascii", "ignore").split(":", 1)
                    if k.strip().lower() == "content-length":
                        clen = int(v.strip())
            if clen is None or clen < 0:
                break
            body = sys.stdin.buffer.read(clen)
            if len(body) < clen:
                break
            skip = False
            if os.path.exists(drop_flag):
                try:
                    if json.loads(body.decode("utf-8")).get("method") == "$/cancelRequest":
                        skip = True
                except Exception:
                    pass
            if not skip:
                child.stdin.write(headers + body)
                child.stdin.flush()
    finally:
        try:
            child.stdin.close()
        except Exception:
            pass
        t.join(timeout=5)
        sys.exit(child.wait())


if __name__ == "__main__":
    main()
