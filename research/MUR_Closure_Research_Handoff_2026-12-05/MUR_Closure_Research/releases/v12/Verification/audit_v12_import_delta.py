#!/usr/bin/env python3
"""Check only V12 import headers against the frozen verified V11 boundary."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

from verify_v12 import ORDER, MODULE_PREFIX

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
    parser.add_argument('--frozen-root', type=Path, default=WORKSPACE / 'frozen_v12')
    parser.add_argument('--runtime', '--runtime-root', dest='runtime', type=Path, default=WORKSPACE / 'runtime_v12')
    args = parser.parse_args()
    previous = args.frozen_root.resolve() / 'v11'
    evidence_root = previous / 'Verification'
    summary = read_json(evidence_root / 'V11Verification.json')
    delta = read_json(evidence_root / 'DeltaDiscreteImportClosure.json')
    if summary['status'] != 'verified' or summary['module_count'] != 3:
        raise RuntimeError('The frozen V11 summary is not the expected verified inventory.')
    if not delta['law4_delta_gate_passed'] or delta['new_external_modules_outside_inherited_audited_union']:
        raise RuntimeError('V11 does not provide the expected closed inherited import boundary.')
    for key in ['import_delta', 'frozen_evidence', 'runtime_provenance']:
        row = summary[key]
        if digest(previous / row['path']) != row['sha256']:
            raise RuntimeError('Frozen V11 evidence linkage mismatch: ' + key)
    inventory = {row['source'][:-5].replace('/', '.'): row for row in summary['modules']}
    for module, row in delta['new_modules'].items():
        if module not in inventory or row['sha256'] != inventory[module]['sha256']:
            raise RuntimeError('Frozen V11 summary/import source mismatch: ' + module)

    # Preserve the immediately inherited metadata and its earlier hash references.
    # No predecessor Lean source or transitive proof audit is duplicated here.
    frozen = VERIFY / 'FrozenEvidence'
    frozen.mkdir(parents=True, exist_ok=True)
    references = []
    for name in ['V11Verification.json', 'DeltaDiscreteImportClosure.json',
                 'FrozenEvidenceIndex.json', 'RuntimeVersions.json']:
        source = evidence_root / name
        target = frozen / ('v11_' + name)
        shutil.copyfile(source, target)
        references.append({'group': 'v11', 'name': name,
                           'path': str(target.relative_to(PACKAGE)),
                           'sha256': digest(target), 'bytes': target.stat().st_size,
                           'mode': 'Exact frozen metadata receipt; no predecessor compilation, replay, or proof-source scan.'})
    write_json(VERIFY / 'FrozenEvidenceIndex.json', {
        'schema_version': 1,
        'scope': 'Four immediate V11 metadata receipts; earlier source packages and receipts remain external hash-pinned prerequisites.',
        'files': references,
        'earlier_receipt_chain': 'The copied V11 frozen index and import delta retain earlier receipt identities; their referenced files are not duplicated in V12.',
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
                source = previous / inventory[module]['source']
                expected = inventory[module]['sha256']
                authority = 'Frozen verified V11 source inventory and inherited discrete import delta'
            elif module == 'Init':
                source = args.runtime / 'lean-4.36.0-linux/src/lean/Init.lean'
                expected = delta['boundaries']['Init']['sha256']
                authority = 'Identical implicit Init boundary covered by the frozen V11 import delta'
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
        'scope': 'Only three V12 source headers and direct V11/Init boundary hashes were inspected. Transitive evidence was inherited without predecessor rebuilding or re-auditing.',
        'method': 'Each explicit V12 import resolves to a V12 source or a hash-matched verified V11 source. Implicit Init matches the earlier verified boundary.',
        'new_project_module_count': len(new),
        'new_external_modules_outside_inherited_audited_union': len(set(unresolved)),
        'boundary_count': len(boundaries), 'boundaries': boundaries,
        'new_modules': new, 'forbidden_prefixes': FORBIDDEN_PREFIXES,
        'forbidden_continuous_imports': sorted(set(prohibited)),
        'unresolved_imports': sorted(set(unresolved)),
        'law4_delta_gate_passed': not unresolved and not prohibited,
        'frozen_v11_import_delta_sha256': digest(evidence_root / 'DeltaDiscreteImportClosure.json'),
        'frozen_v11_verification_sha256': digest(evidence_root / 'V11Verification.json'),
        'frozen_receipts': references,
        'limitations': [
            'The check validates import-family boundaries, separately from all-public foundations and individual kernel replay.',
            'No fresh transitive closure size or predecessor source audit is claimed.',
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
