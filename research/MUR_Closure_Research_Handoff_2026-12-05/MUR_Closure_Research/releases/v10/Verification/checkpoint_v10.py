#!/usr/bin/env python3
"""Record the four V10 sources and 20 compiler outputs as a cache delta."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import zipfile

import verify_v10

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--object-root', type=Path, default=WORKSPACE / 'runtime_v10/project_olean')
    parser.add_argument('--v9-delta', type=Path,
                        default=WORKSPACE / 'restored_v10/5UP_Project_Objects_Lean4.36_v9_Delta.zip')
    parser.add_argument('--v9-source-root', type=Path, default=WORKSPACE / 'frozen_v10/v9')
    parser.add_argument('--lean', type=Path,
                        default=WORKSPACE / 'runtime_v10/lean-4.36.0-linux/bin/lean')
    parser.add_argument('--mathlib-root', type=Path, default=WORKSPACE / 'runtime_v10/mathlib4')
    parser.add_argument('--archive', type=Path, help='Optional cache archive, kept outside the proof package.')
    args = parser.parse_args()
    summary_path = VERIFY / 'V10Verification.json'
    summary = json.loads(summary_path.read_text())
    if summary['status'] != 'verified' or summary['module_count'] != 4:
        raise RuntimeError('A completed V10 verification summary is required.')
    records = [verify_v10.collect_module(name, args.object_root.resolve()) for name in verify_v10.ORDER]
    expected = {row['source']: row['sha256'] for row in summary['modules']}
    if {row['source']: row['sha256'] for row in records} != expected:
        raise RuntimeError('The verified source set changed after collection.')
    predecessor_bytes = args.v9_delta.read_bytes()
    with zipfile.ZipFile(args.v9_delta) as archive:
        v9_bytes = archive.read('V9ProjectObjectDelta.json')
        v9 = json.loads(v9_bytes)
        base_bytes = archive.read('PredecessorProjectObjectManifest.json')
        if digest(base_bytes) != v9['embedded_predecessor_manifest_sha256']:
            raise RuntimeError('Frozen predecessor-manifest linkage mismatch.')
        base = json.loads(base_bytes)
    frozen_delta = args.v9_source_root / 'Verification/V9ProjectObjectDelta.json'
    if digest(v9_bytes) != digest(frozen_delta.read_bytes()):
        raise RuntimeError('Frozen V9 source-package and object-archive metadata differ.')
    frozen_summary = args.v9_source_root / 'Verification/V9Verification.json'
    if digest(frozen_summary.read_bytes()) != v9['verification_summary_sha256']:
        raise RuntimeError('Frozen V9 verification-summary linkage mismatch.')
    version = subprocess.check_output([str(args.lean), '--version'], text=True).strip()
    if version != v9['lean_version'] or version != base['lean_version']:
        raise RuntimeError('Pinned Lean runtime mismatch.')
    manifest_hash = digest((args.mathlib_root / 'lake-manifest.json').read_bytes())
    if manifest_hash != v9['mathlib_manifest_sha256']:
        raise RuntimeError('Pinned Mathlib dependency manifest mismatch.')
    inherited = {
        'schema_version': 1,
        'purpose': 'Metadata for the already-restored native/v6/v7/v8/v9 object cache.',
        'lean_version': version, 'mathlib_manifest_sha256': manifest_hash,
        'module_count': base['module_count'] + v9['new_module_count'],
        'object_count': base['object_count'] + v9['new_object_count'],
        'modules': base['modules'] + v9['modules'],
        'scope': 'Inherited metadata only; this helper does not rebuild, replay, or re-audit predecessors.',
    }
    inherited_bytes = encoded(inherited)
    modules = []
    for record in records:
        modules.append({'module': record['source'][:-5].replace('/', '.'), 'group': 'v10',
                        'source_relative_path': record['source'], 'source_sha256': record['sha256'],
                        'objects': [dict(obj, path='project_olean/' + obj['path'])
                                    for obj in record['compiled_objects']]})
    delta = {
        'schema_version': 1,
        'purpose': 'Incremental V10 compiler cache. Restore the pinned V7 base, V8 delta, and V9 delta first.',
        'lean_version': version, 'mathlib_revision': v9['mathlib_revision'],
        'mathlib_manifest_sha256': manifest_hash,
        'base_checkpoints': v9['base_checkpoints'] + [{
            'filename': args.v9_delta.name, 'bytes': len(predecessor_bytes),
            'sha256': digest(predecessor_bytes), 'modules': v9['new_module_count'],
            'objects': v9['new_object_count'],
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
                               'Every pinned predecessor object hash', 'Every V10 proof-source hash',
                               'Every V10 object length and hash before any writes'],
    }
    delta_bytes = encoded(delta)
    (VERIFY / 'V10ProjectObjectDelta.json').write_bytes(delta_bytes)
    (VERIFY / 'PredecessorProjectObjectManifest.json').write_bytes(inherited_bytes)
    if args.archive:
        destination = args.archive.resolve()
        if destination == PACKAGE or PACKAGE in destination.parents:
            raise RuntimeError('The compiler cache must stay outside the proof package.')
        destination.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(destination, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
            archive.writestr('V10ProjectObjectDelta.json', delta_bytes)
            archive.writestr('PredecessorProjectObjectManifest.json', inherited_bytes)
            archive.write(VERIFY / 'restore_v10_project_delta.py', 'restore_v10_project_delta.py')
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
