"""Verify the W5 archive or regenerate all numerical products in a fresh directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from release import check_manifest, release_files, sha

ROOT = Path(__file__).resolve().parent
DESIGN = '02e281ebc16efdce9afa8e3f37603bcd390c33896c4dacbbec6456e6536d9efa'
PINS = {
    'APPENDIX_DESIGN.md': DESIGN,
    'cancel/PLAN.txt': '1482ca6f940312da39380e0faa21071de2370d48f235224e8d7c215aa8a135eb',
    'cancel/FULL_CENTER_PLAN.txt': '08ab346f0477171ac42656659e6a2349e5d7b08a4f2c1efb1aaaa1ec296ef0ee',
}
BASE_STAGES = (
    (
        ('a/run.py', '--write'),
        ('klein_hits/run.py', '--write'),
        ('native_klein/run.py', '--write'),
        ('offset_cover.py', '--write'),
    ),
    (('b/tomography.py', '--jobs', '3'), ('b/artifact_audit.py',)),
    (('cancel/run.py',), ('unrestricted_real/run.py', '--write', '--jobs', '3')),
)
LATE_STAGES = (
    (('klein_rails/analyze.py', '--jobs', '3'),),
    (('native_rails/run.py', '--jobs', '3'),),
    (('cancel/cross_tomography.py',), ('normalize.py',), ('rank_audit.py',), ('four_rail_algebra.py',)),
)
STAGE_LINES = (
    'Physical Gaussian shells, primitive signed sheets, native first-hit analysis and finite offset covers regenerated.',
    'The 250,000-shell Gaussian tomography and its independent quartic audit regenerated.',
    'The masked long-period calculations and unrestricted signed-norm control regenerated.',
    'Physical Klein-rail source and semiprime tables regenerated.',
    'The native four-rail occupancy and source-migration analysis regenerated.',
    'Gaussian mask comparisons, density and rank studies, and the four-rail projectors verified.',
)


def numerical(files):
    return {name for name in files if name.endswith(('.json', '.gz'))}


def require_pins(files):
    for name, expected in PINS.items():
        if sha(files[name]) != expected:
            raise ValueError('Design checksum mismatch: ' + name)
    record = files['APPENDIX_DESIGN_SHA256.txt'].read_text().split()
    if record != [DESIGN, 'APPENDIX_DESIGN.md']:
        raise ValueError('Appendix design record mismatch')


def run_group(root, steps):
    environment = os.environ.copy()
    for name in ('PYTHONOPTIMIZE', 'PYTHONHOME', 'PYTHONPATH'):
        environment.pop(name, None)
    environment.update(PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0', OPENBLAS_NUM_THREADS='1',
                       OMP_NUM_THREADS='1', LC_ALL='C', TZ='UTC')
    for script, *args in steps:
        job = subprocess.run([sys.executable, '-B', script, *args], cwd=root, env=environment,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if job.returncode:
            sys.stderr.buffer.write(job.stdout)
            sys.stderr.flush()
            job.check_returncode()


def identical(a, b):
    if a.stat().st_size != b.stat().st_size:
        return False
    with a.open('rb') as x, b.open('rb') as y:
        while True:
            first = x.read(1 << 20)
            second = y.read(1 << 20)
            if first != second:
                return False
            if not first:
                return True


def replay(root, files):
    products = numerical(files)
    sources = set(files) - products
    for name in sources:
        destination = root / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        copyfile(files[name], destination)
    if set(release_files(root)) != sources:
        raise ValueError('Fresh directory contains unexpected files before replay')

    # Four-rail comparisons read the independent physical counts from the first phase.
    for phase, offset in ((BASE_STAGES, 0), (LATE_STAGES, len(BASE_STAGES))):
        with ThreadPoolExecutor(max_workers=3) as pool:
            futures = [pool.submit(run_group, root, steps) for steps in phase]
            for i, job in enumerate(futures):
                job.result()
                print(STAGE_LINES[offset + i], flush=True)

    actual = release_files(root)
    if set(actual) != set(files):
        raise ValueError('File membership after replay: ' + repr(sorted(set(actual) ^ set(files))))
    for name in sorted(products):
        if not identical(files[name], actual[name]):
            raise ValueError('Byte difference: ' + name)
    check_manifest(root)
    return len(products)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--quick', action='store_true', help='check the complete inventory and original design commitments')
    mode.add_argument('--full', action='store_true', help='regenerate all numerical files (default)')
    args = parser.parse_args()
    if not __debug__:
        raise ValueError('Use Python with assertions enabled')
    files = check_manifest(ROOT)
    require_pins(files)
    print(f'W5 verified {len(files)-1} manifest entries and the original design commitments.', flush=True)
    if not args.quick:
        with TemporaryDirectory(prefix='saito-w5-') as temp:
            count = replay(Path(temp), files)
        print(f'All {count} numerical products regenerated from sources and matched byte for byte.', flush=True)
    print('PASS', flush=True)


if __name__ == '__main__':
    main()
