#!/usr/bin/env python3
"""Record the four V9 sources/20 compiler outputs; optionally package their cache delta."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import zipfile

import verify_v9

PACKAGE = Path(__file__).resolve().parents[1]
WORKSPACE = PACKAGE.parent
VERIFY = PACKAGE / 'Verification'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--object-root', type=Path, default=WORKSPACE / 'runtime_v8/project_olean')
    parser.add_argument('--v8-delta', type=Path,
                        default=WORKSPACE / 'runtime_checkpoints/5UP_Project_Objects_Lean4.36_v8_Delta.zip')
    parser.add_argument('--lean', type=Path,
                        default=WORKSPACE / 'runtime_v8/lean-4.36.0-linux/bin/lean')
    parser.add_argument('--mathlib-root', type=Path, default=WORKSPACE / 'runtime_v8/mathlib4')
    parser.add_argument('--archive', type=Path, help='Optional cache archive, kept outside the proof package.')
    args = parser.parse_args()
    summary_path = VERIFY / 'V9Verification.json'
    summary = json.loads(summary_path.read_text())
    if summary['status'] != 'verified' or summary['module_count'] != 4:
        raise RuntimeError('A completed V9 verification summary is required.')
    records = [verify_v9.collect_module(name, args.object_root.resolve()) for name in verify_v9.ORDER]
    expected = {row['source']: row['sha256'] for row in summary['modules']}
    if {row['source']: row['sha256'] for row in records} != expected:
        raise RuntimeError('The verified source set changed after collection.')
    predecessor_bytes = args.v8_delta.read_bytes()
    predecessor_receipt = args.v8_delta.with_name(args.v8_delta.stem + '_Receipt.json')
    predecessor_record = json.loads(predecessor_receipt.read_text())
    if digest(predecessor_bytes) != predecessor_record['sha256']:
        raise RuntimeError('The frozen V8 cache archive differs from its receipt.')
    with zipfile.ZipFile(args.v8_delta) as archive:
        v8 = json.loads(archive.read('V8ProjectObjectDelta.json'))
        base_bytes = archive.read('BaseProjectObjectManifest.json')
        if digest(base_bytes) != v8['base_checkpoint']['embedded_manifest_sha256']:
            raise RuntimeError('Frozen base-manifest linkage mismatch.')
        base = json.loads(base_bytes)
    version = subprocess.check_output([str(args.lean), '--version'], text=True).strip()
    if version != v8['lean_version'] or version != base['lean_version']:
        raise RuntimeError('Pinned Lean runtime mismatch.')
    manifest_hash = digest((args.mathlib_root / 'lake-manifest.json').read_bytes())
    if manifest_hash != v8['mathlib_manifest_sha256']:
        raise RuntimeError('Pinned Mathlib dependency manifest mismatch.')
    inherited = {
        'schema_version': 1, 'purpose': 'Metadata for the already-restored native/v6/v7/v8 object cache.',
        'lean_version': version, 'mathlib_manifest_sha256': manifest_hash,
        'module_count': base['module_count'] + v8['new_module_count'],
        'object_count': base['object_count'] + v8['new_object_count'],
        'modules': base['modules'] + v8['modules'],
        'scope': 'Inherited object metadata only; this helper does not rebuild, replay, or re-audit predecessors.',
    }
    inherited_bytes = encoded(inherited)
    modules = []
    for record in records:
        modules.append({'module': record['source'][:-5].replace('/', '.'), 'group': 'v9',
                        'source_relative_path': record['source'], 'source_sha256': record['sha256'],
                        'objects': [dict(obj, path='project_olean/' + obj['path'])
                                    for obj in record['compiled_objects']]})
    delta = {
        'schema_version': 1,
        'purpose': 'Incremental V9 compiler cache. Restore the pinned V7 base and V8 delta first.',
        'lean_version': version, 'mathlib_revision': v8['mathlib_revision'],
        'mathlib_manifest_sha256': manifest_hash,
        'base_checkpoints': [v8['base_checkpoint'], {
            'filename': args.v8_delta.name, 'bytes': len(predecessor_bytes),
            'sha256': digest(predecessor_bytes), 'modules': v8['new_module_count'],
            'objects': v8['new_object_count'],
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
                               'Every pinned predecessor object hash', 'Every V9 proof-source hash',
                               'Every V9 object length and hash before any writes'],
    }
    delta_bytes = encoded(delta)
    (VERIFY / 'V9ProjectObjectDelta.json').write_bytes(delta_bytes)
    (VERIFY / 'PredecessorProjectObjectManifest.json').write_bytes(inherited_bytes)
    if args.archive:
        destination = args.archive.resolve()
        if destination == PACKAGE or PACKAGE in destination.parents:
            raise RuntimeError('The compiler cache must stay outside the proof package.')
        destination.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(destination, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
            archive.writestr('V9ProjectObjectDelta.json', delta_bytes)
            archive.writestr('PredecessorProjectObjectManifest.json', inherited_bytes)
            archive.write(VERIFY / 'restore_v9_project_delta.py', 'restore_v9_project_delta.py')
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
