#!/usr/bin/env python3
"""Check V10 direct import boundaries against the frozen discrete receipts."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

from verify_v10 import ORDER, MODULE_PREFIX

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'
FORBIDDEN_PREFIXES = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frozen-root', type=Path, default=WORKSPACE / 'frozen_v10')
    parser.add_argument('--runtime', type=Path, default=WORKSPACE / 'runtime_v10')
    args = parser.parse_args()
    previous = args.frozen_root.resolve()
    summaries = {}
    deltas = {}
    inventory = {}
    for group in ['v7', 'v8', 'v9']:
        root = previous / group
        summary = read_json(root / 'Verification' / (group.upper() + 'Verification.json'))
        if summary['status'] != 'verified':
            raise RuntimeError('Unverified predecessor summary: ' + group)
        summaries[group] = summary
        for row in summary['modules']:
            inventory[row['source'][:-5].replace('/', '.')] = {
                'group': group, 'relative': row['source'], 'sha256': row['sha256'],
                'authority': 'Frozen ' + group.upper() + ' verified source inventory'}
        if group != 'v7':
            delta = read_json(root / 'Verification/DeltaDiscreteImportClosure.json')
            if not delta['law4_delta_gate_passed']:
                raise RuntimeError('Unverified predecessor import delta: ' + group)
            for key in ['import_delta', 'frozen_evidence']:
                row = summary[key]
                if digest(root / row['path']) != row['sha256']:
                    raise RuntimeError('Frozen evidence linkage mismatch: ' + group + ' ' + key)
            for module, row in delta['new_modules'].items():
                if module not in inventory or row['sha256'] != inventory[module]['sha256']:
                    raise RuntimeError('Frozen summary/import source mismatch: ' + module)
            deltas[group] = delta

    native_receipt = read_json(previous / 'v7/Verification/CurrentKernelCompatibility.json')
    native = {row['module']: row for row in native_receipt['files']}
    closure = read_json(previous / 'v7/Verification/DiscreteImportClosure.json')
    if not closure['law4_forbidden_prefix_gate_passed']:
        raise RuntimeError('The inherited V7 discrete closure is not verified.')
    if native_receipt['current_differing_count'] or native_receipt['native_dependency_count'] != 90:
        raise RuntimeError('Unexpected inherited native inventory.')
    if closure['category_counts']['native'] != len(native):
        raise RuntimeError('Native inventory and inherited closure count differ.')
    objects = read_json(previous / 'v9/Verification/PredecessorProjectObjectManifest.json')
    for row in objects['modules']:
        module = row['module']
        if row['group'] == 'native':
            if module not in native or native[module]['baseline_sha256'] != row['source_sha256']:
                raise RuntimeError('Native source/cache inventory mismatch: ' + module)
            inventory[module] = {'group': 'native_kernel', 'relative': row['source_relative_path'],
                                 'sha256': row['source_sha256'],
                                 'authority': 'Frozen V7 90-module native inventory and discrete closure; inherited V9 predecessor cache manifest'}
        elif row['group'] == 'v6':
            matches = [r for r in summaries['v7']['frozen_v6_dependencies']
                       if r['filename'] == Path(row['source_relative_path']).name]
            if len(matches) != 1 or matches[0]['sha256'] != row['source_sha256']:
                raise RuntimeError('V6 dependency inventory mismatch: ' + module)
            inventory[module] = {'group': 'v6', 'relative': row['source_relative_path'],
                                 'sha256': row['source_sha256'],
                                 'authority': 'Frozen V7 verified V6 dependency inventory and discrete closure'}

    # These are metadata snapshots, not duplicate predecessor Lean source.
    frozen = VERIFY / 'FrozenEvidence'
    frozen.mkdir(parents=True, exist_ok=True)
    references = []
    copies = {
        'v9': ['V9Verification.json', 'DeltaDiscreteImportClosure.json',
               'FrozenEvidenceIndex.json', 'PortableReplayHelperCheck.json'],
        'v8': ['V8Verification.json', 'DeltaDiscreteImportClosure.json'],
        'v7': ['V7Verification.json', 'DiscreteImportClosure.json',
               'CurrentKernelCompatibility.json'],
    }
    for group, names in copies.items():
        for name in names:
            source = previous / group / 'Verification' / name
            target = frozen / (group + '_' + name)
            shutil.copyfile(source, target)
            references.append({'group': group, 'name': name,
                               'path': str(target.relative_to(PACKAGE)),
                               'sha256': digest(target), 'bytes': target.stat().st_size,
                               'mode': 'Exact frozen metadata receipt; no predecessor compilation, replay, or proof-source scan.'})
    write_json(VERIFY / 'FrozenEvidenceIndex.json', {
        'schema_version': 1,
        'scope': 'Selected V7/V8/V9 metadata receipts only; no predecessor proof source copied.',
        'files': references,
        'earlier_receipt_chain': 'The copied frozen-index receipts retain earlier V6/V7 hash references.',
        'no_native_source_copied': True,
        'no_predecessor_rebuild_or_reaudit': True,
    })

    new = {}
    for name in ORDER:
        module = MODULE_PREFIX + name
        source = PACKAGE / Path(*module.split('.')).with_suffix('.lean')
        text = source.read_text()
        imports = re.findall(r'^(?:public\s+)?import\s+([\w.]+)\s*$', text, re.M)
        if not re.search(r'^prelude\s*$', text, re.M):
            imports.append('Init')
        new[module] = {'source': str(source.relative_to(PACKAGE)),
                       'sha256': digest(source), 'imports_with_implicit_init': imports}
    boundaries, unresolved, prohibited = {}, [], []
    for row in new.values():
        for module in row['imports_with_implicit_init']:
            if any(module == p or module.startswith(p + '.') for p in FORBIDDEN_PREFIXES):
                prohibited.append(module)
            if module in new or module in boundaries:
                continue
            if module in inventory:
                old = inventory[module]
                source = previous / old['group'] / old['relative']
                expected = old['sha256']
                authority = old['authority']
            elif module == 'Init':
                source = args.runtime / 'lean-4.36.0-linux/src/lean/Init.lean'
                expected = deltas['v9']['boundaries']['Init']['sha256']
                authority = 'Identical implicit Init boundary already covered by the frozen V9 import delta'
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
        'scope': 'Only four V10 source headers and direct predecessor/native/Init boundary source hashes were inspected; transitive evidence was inherited without rebuilding or re-auditing predecessors.',
        'method': 'Every explicit V10 import resolves to another V10 source or a hash-matched source in the inherited verified inventories; implicit Init resolves to the previously verified boundary.',
        'new_project_module_count': len(new),
        'new_external_modules_outside_inherited_audited_union': len(set(unresolved)),
        'boundary_count': len(boundaries), 'boundaries': boundaries,
        'new_modules': new, 'forbidden_prefixes': FORBIDDEN_PREFIXES,
        'forbidden_continuous_imports': sorted(set(prohibited)),
        'unresolved_imports': sorted(set(unresolved)),
        'law4_delta_gate_passed': not unresolved and not prohibited,
        'frozen_v7_resolved_closure_size': closure['resolved_module_count'],
        'frozen_v7_closure_size_is_not_a_fresh_v10_closure_count': True,
        'frozen_v9_import_delta_sha256': digest(previous / 'v9/Verification/DeltaDiscreteImportClosure.json'),
        'frozen_v9_verification_sha256': digest(previous / 'v9/Verification/V9Verification.json'),
        'frozen_receipts': references,
        'limitations': [
            'This import-family check is separate from all-public foundations checks and independent Lean kernel replay.',
            'The predecessor source closure is inherited and was not traversed again.',
            'Current Drive equality is a separate source-review claim; this gate validates frozen boundary bytes.',
            'The literal whole-dependency token prohibition remains unsatisfied as recorded in inherited evidence.',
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
