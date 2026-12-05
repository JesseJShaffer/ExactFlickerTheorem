"""Verify the v4 manifest, then independently regenerate every track receipt."""
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TRACKS = ('profile', 'spine', 'goldbach', 'tower', 'twist', 'blocks')


def main():
    if not __debug__:
        raise RuntimeError('Replay uses assertions; start Python without optimization.')
    manifest = ROOT/'SHA256SUMS.txt'
    files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
             if p.is_file() and '__pycache__' not in p.parts and p != manifest}
    seen = set()
    for line in manifest.read_text().splitlines():
        digest, name = line.split('  ', 1)
        if name not in files or name in seen:
            raise ValueError(f'Unexpected manifest entry: {name}')
        actual = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
        if actual != digest:
            raise ValueError(f'Checksum mismatch: {name}')
        seen.add(name)
    if seen != files:
        raise ValueError(f'Unlisted files: {sorted(files-seen)}')
    print(f'Verified {len(seen)} file checksums.', flush=True)
    for track in TRACKS:
        subprocess.run([sys.executable, '-B', 'run.py'], cwd=ROOT/track, check=True)
    print('All six computations reproduced their published receipts.', flush=True)


if __name__ == '__main__':
    main()
