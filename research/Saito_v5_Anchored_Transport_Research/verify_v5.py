"""Verify package membership and replay every published finite receipt."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
# The transport job uses three compiler workers. The other jobs use one each.
JOBS = (('transport/run.py',), ('anchors/run.py', 'anchors/crossing.py'),
        ('character/run.py',), ('extension/run.py', 'extension/seam_ablation.py', 'renewal/run.py'))


def verify_files():
    manifest = ROOT / 'SHA256SUMS.txt'
    expected = {}
    for row in manifest.read_text().splitlines():
        digest, name = row.split('  ', 1)
        if name in expected:
            raise ValueError(f'Duplicate file in manifest: {name}')
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in ROOT.rglob('*') if p.is_file() and p != manifest
              and '__pycache__' not in p.parts}
    if actual != expected:
        raise ValueError('Package file membership or hash mismatch')
    print(f'Checked {len(actual)} SHA-256 entries.', flush=True)


def replay(job):
    for name in job:
        path = ROOT / name
        print(f'Replaying {name}...', flush=True)
        subprocess.run([sys.executable, '-B', path.name], cwd=path.parent, check=True)


def main():
    if not __debug__:
        raise RuntimeError('Run Python without -O for replay.')
    verify_files()
    with ThreadPoolExecutor(max_workers=len(JOBS)) as pool:
        for result in as_completed(pool.submit(replay, job) for job in JOBS):
            result.result()
    print('All v5 receipts reproduced.', flush=True)


if __name__ == '__main__':
    main()
