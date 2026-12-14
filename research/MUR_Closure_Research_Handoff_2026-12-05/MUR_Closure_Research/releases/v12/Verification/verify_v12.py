#!/usr/bin/env python3
"""Verify the three additions or gather stable, hash-matching module receipts."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'
PREFIX = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
MODULE_PREFIX = 'Goldbach.Research.PairedContinuation.'
ORDER = ['NativeSparseClockConjunction', 'NativeSpeciesOwnerQuota',
         'NativeSpeciesFlickerReceiver']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = ['omega', 'decide', 'native_decide', 'bv_decide', 'sorry', 'admit',
             'axiom', 'maxRecDepth', 'maxHeartbeats', 'unsafe', 'implemented_by']
TOKEN = re.compile(r'\b(?:' + '|'.join(FORBIDDEN) + r')\b')
CONTINUOUS = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB_REVISION = '8f0b06a5e55dda386538d4d631fca67d6a523055'
MATHLIB_MANIFEST_SHA256 = '11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def source_info(name):
    path = PACKAGE / 'Goldbach/Research/PairedContinuation' / (name + '.lean')
    text = path.read_text()
    declarations = re.findall(r'^(theorem|def)\s+(\w+)', text, re.M)
    other_public = re.findall(r'^(?:public\s+)?(?:lemma|abbrev|structure|class|inductive)\s+\w+', text, re.M)
    if other_public:
        raise RuntimeError('Declaration parser must be extended for ' + name)
    token_hits = [{'line': i, 'tokens': TOKEN.findall(line)}
                  for i, line in enumerate(text.splitlines(), 1) if TOKEN.search(line)]
    substring_hits = [{'line': i, 'substrings': [s for s in FORBIDDEN if s in line]}
                      for i, line in enumerate(text.splitlines(), 1)
                      if any(s in line for s in FORBIDDEN)]
    imports = re.findall(r'^(?:public\s+)?import\s+([\w.]+)\s*$', text, re.M)
    continuous_hits = [m for m in imports if any(m == p or m.startswith(p + '.') for p in CONTINUOUS)]
    carrier_hits = [{'line': i, 'text': line} for i, line in enumerate(text.splitlines(), 1)
                    if re.search(r'ℝ|ℂ|\barctan\b|\bEuclideanSpace\b', line)]
    info = {'source': str(path.relative_to(PACKAGE)), 'sha256': digest(path),
            'lines': len(text.splitlines()),
            'public_theorems': sum(k == 'theorem' for k, _ in declarations),
            'public_definitions': sum(k == 'def' for k, _ in declarations),
            'audited_public_declarations': [n for _, n in declarations],
            'imports': imports, 'source_token_hits': token_hits,
            'source_substring_hits': substring_hits,
            'continuous_import_hits': continuous_hits, 'continuous_carrier_hits': carrier_hits,
            'auto_implicit_false': 'set_option autoImplicit false' in text,
            'under_800_lines': len(text.splitlines()) < 800,
            'public_section': '@[expose] public section' in text,
            'namespace': PREFIX[:-1]}
    if any([token_hits, substring_hits, continuous_hits, carrier_hits]) or not all(
            info[k] for k in ['auto_implicit_false', 'under_800_lines', 'public_section']):
        raise RuntimeError('Source hygiene failure: ' + json.dumps(info))
    if ('namespace ' + PREFIX[:-1]) not in text:
        raise RuntimeError('Unexpected namespace: ' + name)
    return path, info


def foundations(name, expected):
    log = VERIFY / (name + '_axioms.log')
    text = log.read_text()
    blocks = re.findall(r'depends on axioms: \[([^\]]*)\]', text, re.S)
    sets = [{a.strip() for a in b.split(',') if a.strip()} for b in blocks]
    names = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)", text)
    if len(names) != len(expected) or set(names) != {PREFIX + n for n in expected}:
        raise RuntimeError('Incomplete all-public foundations audit: ' + name)
    found = set().union(*sets)
    if not found <= ALLOWED:
        raise RuntimeError('Unexpected foundations: ' + name + ' ' + repr(found))
    return sorted(found)


def artifacts(name, object_root):
    base = object_root / 'Goldbach/Research/PairedContinuation' / name
    paths = [base.with_suffix(s) for s in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']]
    for path in paths:
        if not path.is_file():
            raise RuntimeError('Missing compiler output: ' + str(path))
    return [{'path': str(p.relative_to(object_root)), 'bytes': p.stat().st_size,
             'sha256': digest(p)} for p in paths]


def verify_module(name, runner, object_root):
    source, info = source_info(name)
    module = MODULE_PREFIX + name
    audit = VERIFY / (name + 'Audit.lean')
    audit.write_text('module\n\npublic import ' + module +
                     '\n\nset_option autoImplicit false\n\n' +
                     ''.join('#print axioms ' + PREFIX + n + '\n'
                             for n in info['audited_public_declarations']))
    output = object_root / Path(*module.split('.')).with_suffix('.olean')
    output.parent.mkdir(parents=True, exist_ok=True)
    steps = [('compile', [sys.executable, str(runner), '-j2', '-M4096',
                          '-DwarningAsError=true', '-o', str(output), str(source)]),
             ('axioms', [sys.executable, str(runner), '-j2', '-M4096',
                         '-DwarningAsError=true', str(audit)]),
             ('kernel', [sys.executable, str(runner), '--checker', '-v', module])]
    results = []
    for stage, command in steps:
        start = time.monotonic()
        result = subprocess.run(command, capture_output=True, text=True)
        log = VERIFY / (name + '_' + stage + '.log')
        log.write_text(result.stdout + result.stderr)
        results.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                        'seconds': round(time.monotonic() - start, 3),
                        'log': str(log.relative_to(PACKAGE)), 'log_sha256': digest(log)})
        if result.returncode:
            raise RuntimeError(name + ' ' + stage + ': ' + result.stdout + result.stderr)
    if digest(source) != info['sha256']:
        raise RuntimeError('Source changed while auditing: ' + name)
    info.update({'foundation_dependencies': foundations(name, info['audited_public_declarations']),
                 'results': results, 'compiled_objects': artifacts(name, object_root),
                 'checker_scope': 'Independent replay of this module against its imported environment.'})
    write_json(VERIFY / (name + 'Verification.json'), info)
    print(name + ': verified ' + str(len(info['audited_public_declarations'])) + ' public declarations', flush=True)


def verify_joint(runner, object_root):
    name = 'V12CombinedImportCheck'
    source = VERIFY / (name + '.lean')
    source.write_text('module\n\n' + ''.join('public import ' + MODULE_PREFIX + n + '\n' for n in ORDER)
                      + '\nset_option autoImplicit false\n')
    stages = [('compile', [sys.executable, str(runner), '-j2', '-M4096',
                           '-DwarningAsError=true', '-o', str(object_root / (name + '.olean')), str(source)]),
              ('kernel', [sys.executable, str(runner), '--checker', '-v', name])]
    results = []
    for stage, command in stages:
        start = time.monotonic()
        result = subprocess.run(command, capture_output=True, text=True)
        log = VERIFY / (name + '_' + stage + '.log')
        log.write_text(result.stdout + result.stderr)
        results.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                        'seconds': round(time.monotonic() - start, 3),
                        'log': str(log.relative_to(PACKAGE)), 'log_sha256': digest(log)})
        if result.returncode:
            raise RuntimeError(name + ' ' + stage + ': ' + result.stdout + result.stderr)
    report = {'status': 'verified', 'source': str(source.relative_to(PACKAGE)),
              'sha256': digest(source), 'imports': ORDER, 'public_declarations': 0,
              'compiled_objects': [{'path': str(p.relative_to(object_root)),
                                    'bytes': p.stat().st_size, 'sha256': digest(p)}
                                   for p in [object_root / (name + s) for s in
                                             ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']]],
              'results': results, 'scope': 'Joint import compatibility; separate module audits contain all declaration checks.'}
    write_json(VERIFY / (name + 'Verification.json'), report)
    print('All three modules: joint import compatibility verified', flush=True)


def checked_stage_logs(name, stages, expected):
    if len(stages) != len(expected) or {r['stage'] for r in stages} != set(expected):
        raise RuntimeError('Incomplete verification stages: ' + name)
    if any(r['exit_code'] for r in stages):
        raise RuntimeError('Unsuccessful verification stage: ' + name)
    logs = []
    for row in stages:
        if row['stage'] in {'compile', 'axioms'} and '-DwarningAsError=true' not in row['command']:
            raise RuntimeError('Missing strict compiler option: ' + name + ' ' + row['stage'])
        log = PACKAGE / row['log']
        if not log.is_file() or digest(log) != row['log_sha256']:
            raise RuntimeError('Missing or changed stage log: ' + str(log))
        logs.append({'stage': row['stage'], 'path': row['log'], 'sha256': digest(log)})
    return logs


def collect_module(name, object_root):
    _, current = source_info(name)
    receipt = VERIFY / (name + 'Verification.json')
    old = read_json(receipt)
    for key in ['source', 'sha256', 'public_theorems', 'public_definitions', 'audited_public_declarations']:
        if current[key] != old[key]:
            raise RuntimeError('Receipt mismatch: ' + name + ' ' + key)
    checked_logs = checked_stage_logs(name, old['results'], ['compile', 'axioms', 'kernel'])
    current_objects = artifacts(name, object_root)
    if 'compiled_objects' in old and sorted(current_objects, key=lambda r: r['path']) != sorted(
            old['compiled_objects'], key=lambda r: r['path']):
        raise RuntimeError('Compiler outputs differ from module receipt: ' + name)
    audit = VERIFY / (name + 'Audit.lean')
    audit_names = re.findall(r'^#print axioms (\S+)\s*$', audit.read_text(), re.M)
    if audit_names != [PREFIX + n for n in current['audited_public_declarations']]:
        raise RuntimeError('Audit source does not cover every public declaration: ' + name)
    current.update({'foundation_dependencies': foundations(name, current['audited_public_declarations']),
                    'receipt': str(receipt.relative_to(PACKAGE)), 'receipt_sha256': digest(receipt),
                    'results': old['results'], 'logs': checked_logs,
                    'compiled_objects': current_objects,
                    'object_snapshot_provenance':
                    ('Hash-matched to the original per-module receipt.' if 'compiled_objects' in old else
                     'First object hash snapshot at collection; original receipt records strict compilation and replay, but did not record object hashes.')})
    return current


def runtime_provenance(object_root):
    runtime = object_root.parent
    lean = runtime / 'lean-4.36.0-linux/bin/lean'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    if 'version 4.36.0,' not in version or ('commit ' + LEAN_COMMIT) not in version:
        raise RuntimeError('Exact pinned compiler version and commit required: ' + version)
    manifest = runtime / 'mathlib4/lake-manifest.json'
    if digest(manifest) != MATHLIB_MANIFEST_SHA256:
        raise RuntimeError('Pinned Mathlib dependency manifest mismatch.')
    restored_path = runtime / 'RuntimeRestoration.json'
    restored = read_json(restored_path)
    if restored['lean']['version'] != version or restored['mathlib']['revision'] != MATHLIB_REVISION:
        raise RuntimeError('Runtime restoration provenance differs from the pinned version.')
    runner = runtime / 'run_lean.py'
    if restored['mathlib']['lake_manifest_sha256'] != digest(manifest):
        raise RuntimeError('Restoration dependency manifest differs from current bytes.')
    if not restored['project']['source_and_object_hashes_match_saved_v11_manifests']:
        raise RuntimeError('The restored predecessor cache has no successful identity receipt.')
    if digest(runner) != restored['runtime']['runner_sha256']:
        raise RuntimeError('Runtime runner bytes differ from the restoration receipt.')
    identity_path = runtime / restored['project']['identity_receipt']
    identity = read_json(identity_path)
    if not identity['source_and_objects_matched']:
        raise RuntimeError('Restored source/object identity receipt is not successful.')
    if (identity['module_count'] != restored['project']['module_count'] or
            identity['object_count'] != restored['project']['object_count']):
        raise RuntimeError('Restoration identity totals disagree.')
    if (len(identity['modules']) != identity['module_count'] or
            sum(len(row['objects']) for row in identity['modules']) != identity['object_count']):
        raise RuntimeError('Restoration identity inventory is incomplete.')
    if len({row['module'] for row in identity['modules']}) != identity['module_count']:
        raise RuntimeError('Duplicate module in restored identity inventory.')
    if (identity['predecessor_rebuilds'] != 0 or
            restored['project']['project_modules_recompiled'] != 0 or
            restored['project']['predecessor_reaudits'] != 0):
        raise RuntimeError('Unexpected predecessor rebuild or re-audit in restoration receipt.')
    copied_restoration = VERIFY / 'RuntimeRestoration.json'
    copied_identity = VERIFY / 'RestoredProjectIdentity.json'
    shutil.copyfile(restored_path, copied_restoration)
    shutil.copyfile(identity_path, copied_identity)
    report = {
        'lean_version': version, 'lean_commit': LEAN_COMMIT,
        'mathlib_revision': MATHLIB_REVISION,
        'mathlib_manifest_sha256': digest(manifest),
        'compiler_version_freshly_checked': True,
        'mathlib_manifest_freshly_checked': True,
        'source_revision_provenance': 'Inherited exact official archive identity recorded at restoration; no predecessor recompilation or fresh full-source scan.',
        'lean_release_url': restored['lean']['release_archive_url'],
        'lean_archive_sha256': restored['lean']['release_archive_sha256'],
        'lean_binary_sha256': digest(lean),
        'leanchecker_binary_sha256': digest(lean.with_name('leanchecker')),
        'mathlib_source_url': restored['mathlib']['source_archive_url'],
        'mathlib_archive_sha256': restored['mathlib']['source_archive_sha256'],
        'restoration_receipt': str(copied_restoration.relative_to(PACKAGE)),
        'restoration_receipt_sha256': digest(restored_path),
        'restored_identity_receipt': str(copied_identity.relative_to(PACKAGE)),
        'restored_identity_receipt_sha256': digest(identity_path),
        'restored_identity_scope': 'Validate the successful saved restoration inventory and its totals; no fresh predecessor source/object scan or proof audit.',
        'runner_sha256': digest(runner),
        'runner_hash_scope': 'Current V12 runner hash matches the pinned restoration receipt and is recorded with the individual verification commands.',
        'project_module_rebuilds_during_restore': restored['project']['project_modules_recompiled'],
        'predecessor_proof_reaudits_during_restore': restored['project']['predecessor_reaudits'],
        'restored_predecessor_modules': restored['project']['module_count'],
        'restored_predecessor_objects': restored['project']['object_count'],
        'restored_upstream_modules': restored['mathlib']['upstream_cache_module_count'],
    }
    write_json(VERIFY / 'RuntimeVersions.json', report)
    return report


def collect(object_root):
    runtime = runtime_provenance(object_root)
    reports = [collect_module(name, object_root) for name in ORDER]
    auxiliary = []
    for path in sorted(VERIFY.rglob('*.lean')):
        lines = path.read_text().splitlines()
        queries = [i for i, line in enumerate(lines, 1)
                   if re.fullmatch(r'#print axioms ' + re.escape(PREFIX) + r'\w+\s*', line)]
        token_hits = [{'line': i, 'tokens': TOKEN.findall(line)}
                      for i, line in enumerate(lines, 1) if i not in queries and TOKEN.search(line)]
        raw_hits = [{'line': i, 'substrings': [s for s in FORBIDDEN if s in line]}
                    for i, line in enumerate(lines, 1)
                    if i not in queries and any(s in line for s in FORBIDDEN)]
        auxiliary.append({'path': str(path.relative_to(PACKAGE)), 'sha256': digest(path),
                          'token_hits': token_hits, 'substring_hits': raw_hits,
                          'permitted_foundation_query_lines': queries,
                          'under_900_lines': len(lines) < 900,
                          'auto_implicit_false': 'set_option autoImplicit false' in lines})
        if token_hits or raw_hits or len(lines) >= 900 or 'set_option autoImplicit false' not in lines:
            raise RuntimeError('Auxiliary Lean token failure: ' + str(path))
    summary = {'schema_version': 1, 'status': 'verified', 'module_count': len(reports),
               'lean_version': runtime['lean_version'], 'lean_commit': LEAN_COMMIT,
               'mathlib_revision': MATHLIB_REVISION,
               'runtime_provenance': {'path': 'Verification/RuntimeVersions.json',
                                      'sha256': digest(VERIFY / 'RuntimeVersions.json')},
               'public_theorem_count': sum(r['public_theorems'] for r in reports),
               'public_definition_count': sum(r['public_definitions'] for r in reports),
               'audited_public_declaration_count': sum(len(r['audited_public_declarations']) for r in reports),
               'foundation_dependencies': sorted(set().union(*(set(r['foundation_dependencies']) for r in reports))),
               'checker_scope': 'Separate replay of each new module against its imported environment; no fresh replay of all imports.',
               'main_module_scan_scope': 'Raw substring and complete-token scans of all three proof source files, including comments.',
               'auxiliary_scan_scope': 'Complete-token and raw-substring scans of auxiliary Lean files, except precisely recognized required foundation-query lines; no custom declarations are permitted by this exception.',
               'literal_whole_dependency_token_contract': 'Not satisfied; frozen native and standard-toolchain receipts retain documented token occurrences.',
               'global_strict_margin_proved': False, 'historical_capstone_repaired': False,
               'no_native_or_frozen_dependency_reaudit': True,
               'auxiliary_lean_files': auxiliary, 'modules': reports}
    for filename, key in [('DeltaDiscreteImportClosure.json', 'import_delta'),
                          ('FrozenEvidenceIndex.json', 'frozen_evidence'),
                          ('V12CombinedImportCheckVerification.json', 'combined_import_check')]:
        evidence = VERIFY / filename
        if not evidence.is_file():
            raise RuntimeError('Missing package gate: ' + str(evidence))
        summary[key] = {'path': str(evidence.relative_to(PACKAGE)), 'sha256': digest(evidence)}
    for frozen in read_json(VERIFY / 'FrozenEvidenceIndex.json')['files']:
        path = PACKAGE / frozen['path']
        if not path.is_file() or digest(path) != frozen['sha256']:
            raise RuntimeError('Frozen receipt mismatch: ' + str(path))
    joint = read_json(VERIFY / 'V12CombinedImportCheckVerification.json')
    if joint['imports'] != ORDER or digest(PACKAGE / joint['source']) != joint['sha256']:
        raise RuntimeError('Stale joint import receipt.')
    checked_stage_logs('V12CombinedImportCheck', joint['results'], ['compile', 'kernel'])
    for obj in joint.get('compiled_objects', []):
        path = object_root / obj['path']
        if path.stat().st_size != obj['bytes'] or digest(path) != obj['sha256']:
            raise RuntimeError('Joint import compiler output changed: ' + str(path))
    delta = VERIFY / 'DeltaDiscreteImportClosure.json'
    if delta.is_file():
        data = read_json(delta)
        if not data['law4_delta_gate_passed']:
            raise RuntimeError('Import delta failed.')
        for report in reports:
            module = report['source'][:-5].replace('/', '.')
            if data['new_modules'][module]['sha256'] != report['sha256']:
                raise RuntimeError('Stale import-delta receipt: ' + module)
    write_json(VERIFY / 'V12Verification.json', summary)
    print(json.dumps({k: summary[k] for k in ['status', 'module_count', 'public_theorem_count', 'public_definition_count']}))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--runner', type=Path, default=WORKSPACE / 'runtime_v12/run_lean.py')
    parser.add_argument('--object-root', type=Path, default=WORKSPACE / 'runtime_v12/project_olean')
    parser.add_argument('--modules', nargs='*', choices=ORDER, default=[])
    parser.add_argument('--joint', action='store_true')
    parser.add_argument('--collect', action='store_true')
    args = parser.parse_args()
    VERIFY.mkdir(parents=True, exist_ok=True)
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:6])
    for name in args.modules:
        verify_module(name, args.runner.resolve(), args.object_root.resolve())
    if args.joint:
        verify_joint(args.runner.resolve(), args.object_root.resolve())
    if args.collect:
        collect(args.object_root.resolve())


if __name__ == '__main__':
    main()
