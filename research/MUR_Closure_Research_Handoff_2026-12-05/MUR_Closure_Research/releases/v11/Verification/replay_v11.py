#!/usr/bin/env python3
"""Replay additions in a pinned prebuilt Lake workspace or restored runtime."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

import verify_v11

ORDER = ['NativeGroupedClockCover', 'NativeOwnerSpeciesClips',
         'NativeExactGroupedAdmission']
PREFIX = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
MODULE_PREFIX = 'Goldbach.Research.PairedContinuation.'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project-root', type=Path, required=True)
    parser.add_argument('--package-root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--object-root', type=Path,
                        help='Unified prebuilt native/v6/v7/v8/v9/v10 object root; defaults to PROJECT/.lake/build/lib/lean.')
    parser.add_argument('--report-root', type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--runtime-root', type=Path,
                        help='Use a restored Lean/mathlib4 runtime directly, without Lake dependency checkout.')
    parser.add_argument('--modules', nargs='+', choices=ORDER,
                        help='Replay only these selected V11 additions, retaining dependency order.')
    parser.add_argument('--prepare-only', action='store_true',
                        help='Check the Lake environment and verified sources without recompiling or replaying modules.')
    args = parser.parse_args()
    project = args.project_root.resolve()
    package = args.package_root.resolve()
    objects = (args.object_root or project / '.lake/build/lib/lean').resolve()
    reports = (args.report_root or package / 'Verification/LocalReplay').resolve()
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '2'
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:6])
    # Install the unified root after selecting the dependency environment.
    # This prevents older top-level Goldbach outputs shadowing new outputs.
    lake_environment_command = None
    if args.runtime_root:
        runtime = args.runtime_root.resolve()
        mathlib = runtime / 'mathlib4'
        roots = [mathlib] + sorted(p for p in (mathlib / '.lake/packages').iterdir() if p.is_dir())
        if digest(mathlib / 'lake-manifest.json') != verify_v11.MATHLIB_MANIFEST_SHA256:
            raise RuntimeError('Restored-runtime Mathlib manifest differs from the pinned package.')
        env['PATH'] = str(runtime / 'lean-4.36.0-linux/bin') + os.pathsep + env.get('PATH', '')
        env['LEAN_PATH'] = os.pathsep.join(str(p / '.lake/build/lib/lean') for p in roots)
        env['LEAN_SRC_PATH'] = os.pathsep.join(str(p) for p in roots)
        environment_mode = 'restored_runtime'
    else:
        lake_environment_command = [args.lake, 'env']
        lake_text = subprocess.check_output(lake_environment_command, cwd=project, env=env, text=True)
        for line in lake_text.splitlines():
            if re.match(r'^[A-Za-z_][A-Za-z0-9_]*=', line):
                key, value = line.split('=', 1)
                env[key] = value
        environment_mode = 'lake'
    env['LEAN_PATH'] = str(objects) + os.pathsep + env.get('LEAN_PATH', '')
    lean = shutil.which('lean', path=env.get('PATH'))
    checker = shutil.which('leanchecker', path=env.get('PATH'))
    if not lean or not checker:
        raise RuntimeError('Pinned Lean compiler and checker must be available in the Lake environment.')
    version = subprocess.check_output([lean, '--version'], cwd=project, env=env, text=True).strip()
    if 'version 4.36.0,' not in version or ('commit ' + LEAN_COMMIT) not in version:
        raise RuntimeError('Exact pinned Lean version and commit required; received: ' + version)
    prepared = []
    verify_v11.PACKAGE = package
    verify_v11.VERIFY = package / 'Verification'
    selected = [name for name in ORDER if args.modules is None or name in args.modules]
    for name in selected:
        receipt = package / 'Verification' / (name + 'Verification.json')
        metadata = json.loads(receipt.read_text())
        source = package / metadata['source']
        if digest(source) != metadata['sha256']:
            raise RuntimeError('Source hash differs from verified package: ' + name)
        checked_source, hygiene = verify_v11.source_info(name)
        if source != checked_source or hygiene['sha256'] != metadata['sha256']:
            raise RuntimeError('Source hygiene inventory mismatch: ' + name)
        declared = re.findall(r'^(?:theorem|def)\s+(\w+)', source.read_text(), re.M)
        if declared != metadata['audited_public_declarations']:
            raise RuntimeError('Public declaration inventory mismatch: ' + name)
        prepared.append((name, source, metadata, hygiene))
    reports.mkdir(parents=True, exist_ok=True)
    if args.prepare_only:
        summary = {'status': 'prepared', 'lean_version': version,
                   'module_count': len(prepared),
                   'selected_modules': [name for name, _, _, _ in prepared],
                   'source_hashes': {name: metadata['sha256'] for name, _, metadata, _ in prepared},
                   'lake_environment_command': lake_environment_command,
                   'environment_mode': environment_mode,
                   'lean_executable': lean, 'checker_executable': checker,
                   'unified_object_root': str(objects),
                   'lean_path_starts_with_object_root': env['LEAN_PATH'].split(os.pathsep)[0] == str(objects),
                   'compiler_runs': 0, 'kernel_replays': 0,
                   'scope': 'Actual portable-helper environment and source preparation only; existing individual receipts retain the separate proof checks.'}
        (reports / 'LocalReplayPreparation.json').write_text(json.dumps(summary, indent=2) + '\n')
        print(json.dumps({'status': summary['status'], 'module_count': len(prepared), 'report_root': str(reports)}))
        return
    results = []
    for name, source, metadata, hygiene in prepared:
        module = MODULE_PREFIX + name
        audit = reports / (name + 'Audit.lean')
        audit.write_text('module\n\npublic import ' + module +
                         '\n\nset_option autoImplicit false\n\n' +
                         ''.join('#print axioms ' + PREFIX + n + '\n'
                                 for n in metadata['audited_public_declarations']))
        output = objects / Path(*module.split('.')).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        stages = [
            ('compile', [lean, '-j2', '-M4096',
                         '-DwarningAsError=true', '-R', str(package), '-o', str(output), str(source)]),
            ('axioms', [lean, '-j2', '-M4096',
                        '-DwarningAsError=true', str(audit)]),
            ('kernel', [checker, '-v', module]),
        ]
        outcomes = []
        for stage, command in stages:
            start = time.monotonic()
            result = subprocess.run(command, cwd=project, env=env, text=True, capture_output=True)
            log = reports / (name + '_' + stage + '.log')
            log.write_text(result.stdout + result.stderr)
            outcomes.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                             'seconds': round(time.monotonic() - start, 3),
                             'log': str(log), 'log_sha256': digest(log)})
            if result.returncode:
                raise RuntimeError(name + ' ' + stage + ': ' + result.stdout + result.stderr)
        text = (reports / (name + '_axioms.log')).read_text()
        found_names = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", text)
        expected = {PREFIX + n for n in metadata['audited_public_declarations']}
        if len(found_names) != len(expected) or set(found_names) != expected:
            raise RuntimeError('Incomplete foundations audit: ' + name)
        blocks = re.findall(r'depends on axioms: \[([^\]]*)\]', text, re.S)
        dependencies = {a.strip() for block in blocks for a in block.split(',') if a.strip()}
        if not dependencies <= ALLOWED:
            raise RuntimeError('Unexpected foundations: ' + name + ' ' + repr(dependencies))
        if digest(source) != metadata['sha256']:
            raise RuntimeError('Source changed during replay: ' + name)
        results.append({'module': module, 'source_sha256': metadata['sha256'],
                        'foundation_dependencies': sorted(dependencies), 'results': outcomes,
                        'compiled_objects': verify_v11.artifacts(name, objects),
                        'source_token_hits': hygiene['source_token_hits'],
                        'source_substring_hits': hygiene['source_substring_hits']})
        print(name + ': strict compile, all-public foundations and separate replay passed', flush=True)
    summary = {'status': 'verified', 'lean_version': version, 'module_count': len(results),
               'scope': 'Only these new modules; the native/v6/v7/v8/v9/v10 dependencies were assumed prebuilt in the pinned workspace.',
               'mathlib_revision_expected': '8f0b06a5e55dda386538d4d631fca67d6a523055',
               'mathlib_revision_verified_by_this_helper': False,
               'literal_whole_dependency_token_contract': 'Not satisfied; predecessor token-scope evidence is inherited unchanged.',
               'global_strict_margin_proved': False,
               'no_predecessor_rebuild_or_reaudit': True,
               'lake_environment_command': lake_environment_command,
               'environment_mode': environment_mode,
               'environment_adjustment': 'The selected unified object root was prepended after the dependency environment was selected.',
               'checker_scope': 'Separate module replay against its imported environment; no replay of the complete imported environment.',
               'project_root': str(project), 'unified_object_root': str(objects), 'modules': results}
    (reports / 'LocalReplayVerification.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps({'status': summary['status'], 'module_count': len(results), 'report_root': str(reports)}))


if __name__ == '__main__':
    main()
