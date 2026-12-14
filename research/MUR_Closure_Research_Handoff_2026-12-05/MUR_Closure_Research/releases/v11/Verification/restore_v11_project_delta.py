#!/usr/bin/env python3
"""Restore the V11 cache delta after validating its pinned predecessor objects."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import subprocess
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def object_relative(path):
    value = PurePosixPath(path)
    if value.is_absolute() or '..' in value.parts or not value.parts or value.parts[0] != 'project_olean':
        raise RuntimeError('Invalid object path: ' + path)
    return Path(*value.parts[1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--lean', type=Path, required=True)
    parser.add_argument('--mathlib-root', type=Path, required=True)
    parser.add_argument('--v11-source-root', type=Path, required=True)
    parser.add_argument('--object-root', type=Path, required=True)
    args = parser.parse_args()
    with zipfile.ZipFile(args.archive) as archive:
        delta = json.loads(archive.read('V11ProjectObjectDelta.json'))
        base_bytes = archive.read('PredecessorProjectObjectManifest.json')
        if digest(base_bytes) != delta['embedded_predecessor_manifest_sha256']:
            raise RuntimeError('Predecessor manifest hash mismatch.')
        base = json.loads(base_bytes)
        version = subprocess.check_output([str(args.lean), '--version'], text=True).strip()
        if version != delta['lean_version'] or version != base['lean_version']:
            raise RuntimeError('Pinned compiler version mismatch.')
        if digest((args.mathlib_root / 'lake-manifest.json').read_bytes()) != delta['mathlib_manifest_sha256']:
            raise RuntimeError('Pinned Mathlib dependency manifest mismatch.')
        checked_base = 0
        for module in base['modules']:
            for obj in module['objects']:
                path = args.object_root / object_relative(obj['path'])
                if not path.is_file():
                    raise RuntimeError('Restore the V7 base, V8 delta, V9 delta, and V10 delta first: missing ' + str(path))
                data = path.read_bytes()
                if len(data) != obj['bytes'] or digest(data) != obj['sha256']:
                    raise RuntimeError('Predecessor object hash mismatch: ' + str(path))
                checked_base += 1
        pending = []
        for module in delta['modules']:
            relative = PurePosixPath(module['source_relative_path'])
            if relative.is_absolute() or '..' in relative.parts:
                raise RuntimeError('Invalid source path.')
            source = args.v11_source_root / Path(*relative.parts)
            if digest(source.read_bytes()) != module['source_sha256']:
                raise RuntimeError('V11 source hash mismatch: ' + module['module'])
            for obj in module['objects']:
                data = archive.read(obj['path'])
                if len(data) != obj['bytes'] or digest(data) != obj['sha256']:
                    raise RuntimeError('V11 object hash mismatch: ' + obj['path'])
                pending.append((args.object_root / object_relative(obj['path']), data))
    for path, data in pending:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    print(json.dumps({'status': 'restored', 'new_modules': len(delta['modules']),
                      'new_object_files': len(pending), 'validated_predecessor_object_files': checked_base,
                      'object_root': str(args.object_root.resolve())}))


if __name__ == '__main__':
    main()
