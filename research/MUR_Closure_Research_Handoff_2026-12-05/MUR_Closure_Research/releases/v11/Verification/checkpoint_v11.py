#!/usr/bin/env python3
"""Record the three V11 sources and 15 compiler outputs as a cache delta."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import zipfile

import verify_v11

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--object-root', type=Path, default=WORKSPACE / 'runtime_v11/project_olean')
    parser.add_argument('--v10-delta', type=Path,
                        default=WORKSPACE / 'restored_v11/5UP_Project_Objects_Lean4.36_v10_Delta.zip')
    parser.add_argument('--v10-source-root', type=Path, default=WORKSPACE / 'frozen_v11/v10')
    parser.add_argument('--lean', type=Path,
                        default=WORKSPACE / 'runtime_v11/lean-4.36.0-linux/bin/lean')
    parser.add_argument('--mathlib-root', type=Path, default=WORKSPACE / 'runtime_v11/mathlib4')
    parser.add_argument('--archive', type=Path, help='Optional cache archive, kept outside the proof package.')
    args = parser.parse_args()
    summary_path = VERIFY / 'V11Verification.json'
    summary = json.loads(summary_path.read_text())
    if summary['status'] != 'verified' or summary['module_count'] != 3:
        raise RuntimeError('A completed V11 verification summary is required.')
    records = [verify_v11.collect_module(name, args.object_root.resolve()) for name in verify_v11.ORDER]
    expected = {row['source']: row['sha256'] for row in summary['modules']}
    if {row['source']: row['sha256'] for row in records} != expected:
        raise RuntimeError('The verified source set changed after collection.')
    predecessor_bytes = args.v10_delta.read_bytes()
    with zipfile.ZipFile(args.v10_delta) as archive:
        v10_bytes = archive.read('V10ProjectObjectDelta.json')
        v10 = json.loads(v10_bytes)
        base_bytes = archive.read('PredecessorProjectObjectManifest.json')
        if digest(base_bytes) != v10['embedded_predecessor_manifest_sha256']:
            raise RuntimeError('Frozen predecessor-manifest linkage mismatch.')
        base = json.loads(base_bytes)
    frozen_delta = args.v10_source_root / 'Verification/V10ProjectObjectDelta.json'
    if digest(v10_bytes) != digest(frozen_delta.read_bytes()):
        raise RuntimeError('Frozen V10 source-package and object-archive metadata differ.')
    frozen_summary = args.v10_source_root / 'Verification/V10Verification.json'
    if digest(frozen_summary.read_bytes()) != v10['verification_summary_sha256']:
        raise RuntimeError('Frozen V10 verification-summary linkage mismatch.')
    version = subprocess.check_output([str(args.lean), '--version'], text=True).strip()
    if version != v10['lean_version'] or version != base['lean_version']:
        raise RuntimeError('Pinned Lean runtime mismatch.')
    manifest_hash = digest((args.mathlib_root / 'lake-manifest.json').read_bytes())
    if manifest_hash != v10['mathlib_manifest_sha256']:
        raise RuntimeError('Pinned Mathlib dependency manifest mismatch.')
    inherited = {
        'schema_version': 1,
        'purpose': 'Metadata for the already-restored native/v6/v7/v8/v9/v10 object cache.',
        'lean_version': version, 'mathlib_manifest_sha256': manifest_hash,
        'module_count': base['module_count'] + v10['new_module_count'],
        'object_count': base['object_count'] + v10['new_object_count'],
        'modules': base['modules'] + v10['modules'],
        'scope': 'Inherited metadata only; this helper does not rebuild, replay, or re-audit predecessors.',
    }
    inherited_bytes = encoded(inherited)
    modules = []
    for record in records:
        modules.append({'module': record['source'][:-5].replace('/', '.'), 'group': 'v11',
                        'source_relative_path': record['source'], 'source_sha256': record['sha256'],
                        'objects': [dict(obj, path='project_olean/' + obj['path'])
                                    for obj in record['compiled_objects']]})
    delta = {
        'schema_version': 1,
        'purpose': 'Incremental V11 compiler cache. Restore the pinned V7 base, V8 delta, V9 delta, and V10 delta first.',
        'lean_version': version, 'mathlib_revision': v10['mathlib_revision'],
        'mathlib_manifest_sha256': manifest_hash,
        'base_checkpoints': v10['base_checkpoints'] + [{
            'filename': args.v10_delta.name, 'bytes': len(predecessor_bytes),
            'sha256': digest(predecessor_bytes), 'modules': v10['new_module_count'],
            'objects': v10['new_object_count'],
        }],
        'embedded_predecessor_manifest_sha256': digest(inherited_bytes),
        'new_module_count': len(modules),
        'new_object_count': sum(len(row['objects']) for row in modules),
        'combined_module_count': inherited['module_count'] + len(modules),
        'compiler_warning_as_error': True,
        'verification_summary_sha256': digest(summary_path.read_bytes()),
        'discrete_import_delta_sha256': digest((VERIFY / 'DeltaDiscreteImportClosure.json').read_bytes()),
        'modules': modules,
        'excluded': ['All Lean proof source copies', 'Predecessor object duplicates',
                     'Lean distribution', 'Mathlib/ecosystem caches', 'Diagnostic source copies'],
        'restoration_checks': ['Exact Lean version', 'Mathlib dependency-manifest hash',
                               'Every pinned predecessor object hash', 'Every V11 proof-source hash',
                               'Every V11 object length and hash before any writes'],
    }
    delta_bytes = encoded(delta)
    (VERIFY / 'V11ProjectObjectDelta.json').write_bytes(delta_bytes)
    (VERIFY / 'PredecessorProjectObjectManifest.json').write_bytes(inherited_bytes)
    if args.archive:
        destination = args.archive.resolve()
        if destination == PACKAGE or PACKAGE in destination.parents:
            raise RuntimeError('The compiler cache must stay outside the proof package.')
        destination.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(destination, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
            archive.writestr('V11ProjectObjectDelta.json', delta_bytes)
            archive.writestr('PredecessorProjectObjectManifest.json', inherited_bytes)
            archive.write(VERIFY / 'restore_v11_project_delta.py', 'restore_v11_project_delta.py')
            for module in modules:
                for obj in module['objects']:
                    path = args.object_root / Path(*Path(obj['path']).parts[1:])
                    archive.write(path, obj['path'])
        receipt = {'archive': str(destination), 'bytes': destination.stat().st_size,
                   'sha256': digest(destination.read_bytes()), 'new_modules': len(modules),
                   'new_objects': delta['new_object_count'],
                   'combined_modules_with_predecessors': delta['combined_module_count'],
                   'base_checkpoints': delta['base_checkpoints'],
                   'source_copies': 0, 'predecessor_object_duplicates': 0,
                   'runtime_distributions': 0, 'restoration_test': 'Not yet exercised.'}
        destination.with_name(destination.stem + '_Receipt.json').write_bytes(encoded(receipt))
        print(json.dumps(receipt))
    else:
        print(json.dumps({'status': 'metadata_recorded', 'new_modules': len(modules),
                          'new_objects': delta['new_object_count'], 'archive_written': False}))


if __name__ == '__main__':
    main()
