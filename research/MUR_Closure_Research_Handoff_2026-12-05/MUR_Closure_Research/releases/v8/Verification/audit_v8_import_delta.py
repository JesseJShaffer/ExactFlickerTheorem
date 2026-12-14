#!/usr/bin/env python3
"""Check new source-header edges against frozen, hash-pinned audited boundaries."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'
ORDER = ['GroupedPhaseGainBounds', 'ReducedGroupedPeriodAndSchedule',
         'ConcreteGroupedTailLedger', 'NativeReducedAdmissionSchedule',
         'ShortPeriodVetoRefinement']
PREFIX = 'Goldbach.Research.PairedContinuation.'
FORBIDDEN_PREFIXES = ['Mathlib.Analysis', 'Mathlib.Data.Real', 'Mathlib.Data.Complex']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--runtime', type=Path, default=WORKSPACE / 'runtime_v8')
    parser.add_argument('--v6', type=Path, default=WORKSPACE / 'baseline_v6/MUR_Targeted_Flicker_Supplement_v6')
    parser.add_argument('--v7', type=Path, default=WORKSPACE / 'baseline_v7/MUR_Native_Grouped_Square_Horizon_v7')
    args = parser.parse_args()
    frozen = VERIFY / 'FrozenEvidence'
    frozen.mkdir(exist_ok=True)
    names = {
        'v6': ['DiscreteTransitiveImportAudit.json', 'DiscreteTransitiveImportManifest.json'],
        'v7': ['V7Verification.json', 'DiscreteImportClosure.json',
               'NativeDependencyTokenScope.json', 'CurrentKernelCompatibility.json'],
    }
    references = []
    for group, files in names.items():
        root = getattr(args, group)
        for name in files:
            source = root / 'Verification' / name
            target = frozen / (group + '_' + name)
            shutil.copyfile(source, target)
            references.append({'group': group, 'name': name,
                               'path': str(target.relative_to(PACKAGE)),
                               'sha256': digest(target), 'bytes': target.stat().st_size,
                               'mode': 'Exact recovered frozen receipt; not a fresh audit.'})
    write_json(VERIFY / 'FrozenEvidenceIndex.json', {'scope': 'Pinned predecessor evidence copied without source duplication.',
                                                   'files': references})
    v7audit = read_json(frozen / 'v7_DiscreteImportClosure.json')
    if not v7audit['law4_forbidden_prefix_gate_passed']:
        raise RuntimeError('Frozen v7 import gate was not successful.')
    manifest = {r['module']: r for r in read_json(frozen / 'v6_DiscreteTransitiveImportManifest.json')}
    plan = read_json(args.runtime / 'priority_import_plan.json')
    new = {}
    for name in ORDER:
        module = PREFIX + name
        source = PACKAGE / Path(*module.split('.')).with_suffix('.lean')
        text = source.read_text()
        imports = re.findall(r'^(?:public\s+)?import\s+([\w.]+)\s*$', text, re.M)
        if not re.search(r'^prelude\s*$', text, re.M):
            imports.append('Init')
        new[module] = {'source': str(source.relative_to(PACKAGE)), 'sha256': digest(source),
                       'imports_with_implicit_init': imports}
    boundaries = {}
    unresolved = []
    prohibited = []
    for row in new.values():
        for module in row['imports_with_implicit_init']:
            if any(module == p or module.startswith(p + '.') for p in FORBIDDEN_PREFIXES):
                prohibited.append(module)
            if module in new or module in boundaries:
                continue
            if module in plan['modules']:
                old = plan['modules'][module]
                source = Path(old['path'])
                expected = old['sha256']
                authority = 'Frozen v7 discrete closure and this-session selected project build plan'
            elif module in manifest:
                old = manifest[module]
                expected = old['sha256']
                if old['origin'] == 'mathlib':
                    source = args.runtime / 'mathlib4' / old['relative_path']
                elif old['origin'] == 'lean':
                    source = args.runtime / 'lean-4.36.0-linux/src/lean' / old['relative_path']
                else:
                    raise RuntimeError('Extend boundary resolver for ' + module)
                authority = 'Frozen v6 full source import manifest and discrete closure audit'
            else:
                unresolved.append(module)
                continue
            actual = digest(source)
            if actual != expected:
                raise RuntimeError('Boundary hash mismatch: ' + module)
            boundaries[module] = {'sha256': actual, 'expected_sha256': expected,
                                  'matches': True, 'audit_authority': authority}
    summary = {
        'schema_version': 1,
        'scope': 'Only the five new module headers and their boundary source hashes were checked. Frozen transitive audits were inherited; no old source token scan or baseline compilation was repeated.',
        'method': 'Every new explicit or implicit import points to another new module or a source-hash-matched boundary already covered by a frozen discrete import audit.',
        'new_project_module_count': len(new),
        'new_external_modules_outside_inherited_audited_union': len(unresolved),
        'boundary_count': len(boundaries), 'boundaries': boundaries, 'new_modules': new,
        'forbidden_prefixes': FORBIDDEN_PREFIXES,
        'forbidden_continuous_imports': sorted(set(prohibited)),
        'unresolved_imports': sorted(set(unresolved)),
        'law4_delta_gate_passed': not unresolved and not prohibited,
        'frozen_v7_resolved_closure_size': v7audit['resolved_module_count'],
        'frozen_v7_closure_size_is_not_a_fresh_v8_closure_count': True,
        'frozen_receipts': references,
        'limitations': [
            'Source import-family validation does not replace theorem-foundations auditing or kernel replay.',
            'Current Drive equality is inherited from the predecessor receipt, not freshly retrieved in this delta audit.',
            'The literal whole-dependency token prohibition remains unsatisfied as documented by frozen native and standard-toolchain evidence.'
        ],
    }
    write_json(VERIFY / 'DeltaDiscreteImportClosure.json', summary)
    if unresolved or prohibited:
        raise RuntimeError('Unverified import delta: ' + json.dumps(summary))
    print(json.dumps({k: summary[k] for k in ['new_project_module_count',
                      'new_external_modules_outside_inherited_audited_union', 'boundary_count', 'law4_delta_gate_passed']}))


if __name__ == '__main__':
    main()
