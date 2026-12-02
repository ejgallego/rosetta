#!/usr/bin/env python3
"""Run pinned Rust and Rocq analysis in Verso and check exact offline replay."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]
VERSO = REPO / 'verso'
MODES = ('html-single', 'html-multi')
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO / 'scripts'))
from check_real_provers import (
    _run_probe, _supervisor, copy_fixtures, parser, tool_environment, verify_tools,
)


def run_workflow(stage, arguments, output, env, check_interrupted, timeout):
    executable = VERSO / '.lake/build/bin/real-verso-workflow'
    stderr = output / f'{stage}.stderr'
    status = _run_probe([str(executable), *map(str, arguments)], VERSO, env,
                        output / f'{stage}.stdout', stderr, check_interrupted, timeout)
    if status:
        raise RuntimeError(f'{stage} Manual workflow failed ({status}); see {stderr}')


def check_live_wire(output, bundle):
    contexts = {entry['key']: entry for entry in bundle['contexts']}
    for language, readiness in (('rust', 'textDocument/diagnostic'), ('rocq', 'coq/getDocument')):
        trace = output / f'{language}.wire.jsonl'
        entries = [json.loads(line) for line in trace.read_text().splitlines()]
        expected = ['initialize', 'initialized', 'textDocument/didOpen', readiness,
                    'textDocument/didClose', 'shutdown', 'exit']
        milestones = [(i, entry) for i, entry in enumerate(entries)
                      if entry['direction'] == 'clientToServer' and entry.get('method') in expected]
        if [entry['method'] for _, entry in milestones] != expected:
            raise RuntimeError(f'{language}: unexpected LSP session lifecycle; see {trace}')
        opened_at, opened = milestones[2]
        queried_at, queried = milestones[3]
        version = opened['version']
        if language == 'rust':
            if contexts[language]['completion']['admittedDocumentVersion'] != version:
                raise RuntimeError(f'Rust diagnostic evidence refers to a different overlay; see {trace}')
        elif queried.get('version') != version or not any(
            entry['direction'] == 'serverToClient' and
            entry.get('method') == 'textDocument/publishDiagnostics' and
            entry.get('version') == version for entry in entries[opened_at + 1:queried_at]
        ):
            raise RuntimeError(f'Rocq completion lacked preceding current-version diagnostics; see {trace}')


def tree(directory):
    return {path.relative_to(directory): path.read_bytes()
            for path in directory.rglob('*') if path.is_file()}


def main():
    arguments = parser()
    arguments.description = __doc__
    args = arguments.parse_args()
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        raise RuntimeError(f'Output must be empty: {output}')
    evidence = verify_tools({name.replace('_', '-'): path for name, path in vars(args).items()
                             if name != 'output'})
    output.mkdir(parents=True, exist_ok=True)
    (output / 'toolchain.json').write_text(json.dumps(evidence, indent=2) + '\n')
    subprocess.run(['nice', '-n', '10', 'lake', 'build', 'real-verso-workflow'], cwd=VERSO, check=True)

    live = output / 'live'
    replay = output / 'replay'
    saved = live / 'analysis.json'
    with _supervisor() as check_interrupted:
        with (tool_environment(evidence) as env,
              tempfile.TemporaryDirectory(prefix='rosetta-real-manual-') as tmp):
            projects = copy_fixtures(tmp)
            run_workflow('live', ['analyze', evidence['rust-analyzer']['path'], evidence['coq-lsp']['path'],
                                  projects['rust'], projects['rocq'], live, '--record',
                                  REPO / 'scripts/capture_lsp.py', output],
                         output, env, check_interrupted, timeout=240)
            check_live_wire(output, json.loads(saved.read_text()))

        # Both the projects and the temporary verified-tool directory have been removed.
        with tempfile.TemporaryDirectory(prefix='rosetta-offline-path-') as empty_path:
            offline_env = dict(os.environ, PATH=empty_path)
            run_workflow('replay', ['replay', saved, replay], output, offline_env,
                         check_interrupted, timeout=120)

        for mode in MODES:
            live_tree = tree(live / mode)
            if Path('index.html') not in live_tree or live_tree != tree(replay / mode):
                raise RuntimeError(f'Live and offline {mode} output differ or are missing')
        if saved.read_bytes() != (replay / 'analysis.json').read_bytes():
            raise RuntimeError('Saved analysis changed during replay')

    (output / 'replay-check.json').write_text(json.dumps({
        'byteIdentical': True, 'projectsRemovedBeforeReplay': True,
        'replayPath': empty_path, 'modes': MODES,
    }, indent=2) + '\n')
    print(f'Real Verso analysis and byte-identical offline replay passed: {output}')


if __name__ == '__main__':
    main()
