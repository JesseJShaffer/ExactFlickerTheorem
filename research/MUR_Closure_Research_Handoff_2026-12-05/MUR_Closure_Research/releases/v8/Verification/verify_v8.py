#!/usr/bin/env python3
"""Verify the five additions or gather stable, hash-matching module receipts."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'
PREFIX = 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.'
MODULE_PREFIX = 'Goldbach.Research.PairedContinuation.'
ORDER = ['GroupedPhaseGainBounds', 'ReducedGroupedPeriodAndSchedule',
         'ConcreteGroupedTailLedger', 'NativeReducedAdmissionSchedule',
         'ShortPeriodVetoRefinement']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = ['omega', 'decide', 'native_decide', 'bv_decide', 'sorry', 'admit',
             'axiom', 'maxRecDepth', 'maxHeartbeats', 'unsafe', 'implemented_by']
TOKEN = re.compile(r'\b(?:' + '|'.join(FORBIDDEN) + r')\b')
CONTINUOUS = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']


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
    name = 'V8CombinedImportCheck'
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
              'results': results, 'scope': 'Joint import compatibility; separate module audits contain all declaration checks.'}
    write_json(VERIFY / (name + 'Verification.json'), report)
    print('All five modules: joint import compatibility verified', flush=True)


def collect(object_root):
    reports = []
    for name in ORDER:
        source, current = source_info(name)
        receipt = VERIFY / (name + 'Verification.json')
        old = read_json(receipt)
        for key in ['sha256', 'public_theorems', 'public_definitions', 'audited_public_declarations']:
            if current[key] != old[key]:
                raise RuntimeError('Receipt mismatch: ' + name + ' ' + key)
        stages = old['results']
        if {r['stage'] for r in stages} != {'compile', 'axioms', 'kernel'} or any(r['exit_code'] for r in stages):
            raise RuntimeError('Incomplete verification stages: ' + name)
        if not any('-DwarningAsError=true' in r['command'] for r in stages if r['stage'] == 'compile'):
            raise RuntimeError('Missing strict compiler option: ' + name)
        checked_logs = []
        for row in stages:
            log = PACKAGE / row['log']
            if not log.is_file():
                raise RuntimeError('Missing log: ' + str(log))
            checked_logs.append({'stage': row['stage'], 'path': row['log'], 'sha256': digest(log)})
        current.update({'foundation_dependencies': foundations(name, current['audited_public_declarations']),
                        'receipt': str(receipt.relative_to(PACKAGE)), 'receipt_sha256': digest(receipt),
                        'results': stages, 'logs': checked_logs,
                        'compiled_objects': artifacts(name, object_root)})
        reports.append(current)
    auxiliary = []
    for path in sorted(VERIFY.rglob('*.lean')):
        hits = [{'line': i, 'tokens': TOKEN.findall(line)}
                for i, line in enumerate(path.read_text().splitlines(), 1) if TOKEN.search(line)]
        auxiliary.append({'path': str(path.relative_to(PACKAGE)), 'sha256': digest(path), 'token_hits': hits})
        if hits:
            raise RuntimeError('Auxiliary Lean token failure: ' + str(path))
    summary = {'schema_version': 1, 'status': 'verified', 'module_count': len(reports),
               'public_theorem_count': sum(r['public_theorems'] for r in reports),
               'public_definition_count': sum(r['public_definitions'] for r in reports),
               'foundation_dependencies': sorted(set().union(*(set(r['foundation_dependencies']) for r in reports))),
               'checker_scope': 'Separate replay of each new module against its imported environment; no fresh replay of all imports.',
               'main_module_scan_scope': 'Raw substring and complete-token scans of all five proof source files, including comments.',
               'auxiliary_scan_scope': 'Complete-token scan of auxiliary Lean audit files; required print-axioms commands are not custom declarations.',
               'literal_whole_dependency_token_contract': 'Not satisfied; frozen native and standard-toolchain receipts retain documented token occurrences.',
               'global_strict_margin_proved': False, 'historical_capstone_repaired': False,
               'no_native_or_frozen_dependency_reaudit': True,
               'auxiliary_lean_files': auxiliary, 'modules': reports}
    for filename, key in [('DeltaDiscreteImportClosure.json', 'import_delta'),
                          ('FrozenEvidenceIndex.json', 'frozen_evidence'),
                          ('V8CombinedImportCheckVerification.json', 'combined_import_check')]:
        evidence = VERIFY / filename
        if evidence.is_file():
            summary[key] = {'path': str(evidence.relative_to(PACKAGE)), 'sha256': digest(evidence)}
    delta = VERIFY / 'DeltaDiscreteImportClosure.json'
    if delta.is_file():
        data = read_json(delta)
        if not data['law4_delta_gate_passed']:
            raise RuntimeError('Import delta failed.')
        for report in reports:
            module = report['source'][:-5].replace('/', '.')
            if data['new_modules'][module]['sha256'] != report['sha256']:
                raise RuntimeError('Stale import-delta receipt: ' + module)
    write_json(VERIFY / 'V8Verification.json', summary)
    print(json.dumps({k: summary[k] for k in ['status', 'module_count', 'public_theorem_count', 'public_definition_count']}))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--runner', type=Path, default=WORKSPACE / 'runtime_v8/run_lean.py')
    parser.add_argument('--object-root', type=Path, default=WORKSPACE / 'runtime_v8/project_olean')
    parser.add_argument('--modules', nargs='*', choices=ORDER, default=[])
    parser.add_argument('--joint', action='store_true')
    parser.add_argument('--collect', action='store_true')
    args = parser.parse_args()
    for name in args.modules:
        verify_module(name, args.runner.resolve(), args.object_root.resolve())
    if args.joint:
        verify_joint(args.runner.resolve(), args.object_root.resolve())
    if args.collect:
        collect(args.object_root.resolve())


if __name__ == '__main__':
    main()
