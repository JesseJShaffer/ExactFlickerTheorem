#!/usr/bin/env python3
"""Validate V9 import edges against the frozen V8 discrete boundary evidence."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'
ORDER = ['PhaseRestrictedFinalCapacity', 'ShortWindowGroupedSurvival',
         'JointScreenedObstruction', 'JointScreenedClosureReceiver']
PREFIX = 'Goldbach.Research.PairedContinuation.'
FORBIDDEN_PREFIXES = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']
FROZEN_NAMES = ['V8Verification.json', 'DeltaDiscreteImportClosure.json',
                'FrozenEvidenceIndex.json', 'PortableReplayHelperCheck.json']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--v8', type=Path, default=WORKSPACE / 'continuation_v8')
    parser.add_argument('--runtime', type=Path, default=WORKSPACE / 'runtime_v8')
    args = parser.parse_args()
    previous = args.v8.resolve()
    previous_verify = previous / 'Verification'
    summary = read_json(previous_verify / 'V8Verification.json')
    delta = read_json(previous_verify / 'DeltaDiscreteImportClosure.json')
    if summary['status'] != 'verified' or not delta['law4_delta_gate_passed']:
        raise RuntimeError('The frozen V8 evidence does not record successful verification.')
    for key in ['import_delta', 'frozen_evidence']:
        row = summary[key]
        if digest(previous / row['path']) != row['sha256']:
            raise RuntimeError('V8 frozen evidence linkage mismatch: ' + key)
    recorded = {row['source'][:-5].replace('/', '.'): row for row in summary['modules']}
    for module, row in delta['new_modules'].items():
        if module not in recorded or recorded[module]['sha256'] != row['sha256']:
            raise RuntimeError('V8 summary/import-delta source mismatch: ' + module)

    frozen = VERIFY / 'FrozenEvidence'
    frozen.mkdir(parents=True, exist_ok=True)
    references = []
    for name in FROZEN_NAMES:
        source = previous_verify / name
        target = frozen / ('v8_' + name)
        shutil.copyfile(source, target)
        references.append({'group': 'v8', 'name': name,
                           'path': str(target.relative_to(PACKAGE)),
                           'sha256': digest(target), 'bytes': target.stat().st_size,
                           'mode': 'Exact frozen metadata receipt; no predecessor source scan, compilation, or replay.'})
    write_json(VERIFY / 'FrozenEvidenceIndex.json', {
        'schema_version': 1,
        'scope': 'V8 metadata receipts only; no native or predecessor proof source is copied.',
        'files': references,
        'earlier_receipt_chain': 'V6/V7 metadata remain in the V8 evidence package and are hash-referenced by the copied V8 frozen index and import-delta receipt.',
        'no_native_source_copied': True,
        'no_predecessor_rebuild_or_reaudit': True,
    })

    new = {}
    for name in ORDER:
        module = PREFIX + name
        source = PACKAGE / Path(*module.split('.')).with_suffix('.lean')
        text = source.read_text()
        imports = re.findall(r'^(?:public\s+)?import\s+([\w.]+)\s*$', text, re.M)
        if not re.search(r'^prelude\s*$', text, re.M):
            imports.append('Init')
        new[module] = {'source': str(source.relative_to(PACKAGE)),
                       'sha256': digest(source), 'imports_with_implicit_init': imports}
    boundaries = {}
    unresolved = []
    prohibited = []
    for row in new.values():
        for module in row['imports_with_implicit_init']:
            if any(module == p or module.startswith(p + '.') for p in FORBIDDEN_PREFIXES):
                prohibited.append(module)
            if module in new or module in boundaries:
                continue
            if module in delta['new_modules']:
                predecessor = delta['new_modules'][module]
                source = previous / predecessor['source']
                expected = predecessor['sha256']
                authority = 'Frozen V8 verified source inventory and discrete import-delta receipt'
            elif module == 'Init' and module in delta['boundaries']:
                source = args.runtime / 'lean-4.36.0-linux/src/lean/Init.lean'
                expected = delta['boundaries'][module]['sha256']
                authority = 'Implicit Init boundary, already covered by the frozen V8 import-delta receipt'
            else:
                unresolved.append(module)
                continue
            actual = digest(source)
            if actual != expected:
                raise RuntimeError('Boundary source hash mismatch: ' + module)
            boundaries[module] = {'sha256': actual, 'expected_sha256': expected,
                                  'matches': True, 'audit_authority': authority}
    result = {
        'schema_version': 1,
        'scope': 'Only the four V9 source headers and direct V8/implicit Init boundary source hashes were inspected. Frozen transitive evidence was inherited without rebuilding or re-auditing predecessors.',
        'method': 'Every explicit V9 import resolves to a V9 source or a hash-matched V8 source; implicit Init resolves to the identical previously audited boundary.',
        'new_project_module_count': len(new),
        'new_external_modules_outside_inherited_audited_union': len(set(unresolved)),
        'boundary_count': len(boundaries), 'boundaries': boundaries,
        'new_modules': new, 'forbidden_prefixes': FORBIDDEN_PREFIXES,
        'forbidden_continuous_imports': sorted(set(prohibited)),
        'unresolved_imports': sorted(set(unresolved)),
        'law4_delta_gate_passed': not unresolved and not prohibited,
        'frozen_v7_resolved_closure_size': delta['frozen_v7_resolved_closure_size'],
        'frozen_v7_closure_size_is_not_a_fresh_v9_closure_count': True,
        'frozen_v8_import_delta_sha256': digest(previous_verify / 'DeltaDiscreteImportClosure.json'),
        'frozen_v8_verification_sha256': digest(previous_verify / 'V8Verification.json'),
        'frozen_receipts': references,
        'limitations': [
            'This import-family check is separate from all-public foundations checks and Lean kernel replay.',
            'The predecessor evidence chain is inherited; the full dependency closure was not traversed again.',
            'Current Drive equality is inherited from frozen predecessor metadata, not freshly retrieved.',
            'The literal whole-dependency token prohibition remains unsatisfied as recorded in the inherited native and standard-toolchain evidence.',
        ],
    }
    write_json(VERIFY / 'DeltaDiscreteImportClosure.json', result)
    if not result['law4_delta_gate_passed']:
        raise RuntimeError('Unverified import delta: ' + json.dumps(result))
    print(json.dumps({k: result[k] for k in ['new_project_module_count',
                     'new_external_modules_outside_inherited_audited_union',
                     'boundary_count', 'law4_delta_gate_passed']}))


if __name__ == '__main__':
    main()
