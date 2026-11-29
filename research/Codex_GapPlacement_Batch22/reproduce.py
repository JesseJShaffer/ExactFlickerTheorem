"""Regenerate every Batch 22 receipt, then compare it with another fresh process."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
# Dependency order is significant. stock22 reads the local factor sheets.
PRODUCERS = (
    ('source22.py',), ('legendre22.py',), ('gold22.py',), ('stock22.py',), ('winners22.py',),
    ('twins22.py',), ('siegel22.py',), ('weil22.py',), ('weil22_refine.py',),
    ('spot22.py',), ('legacy22.py',), ('cross22.py','--t1-only'), ('cross22.py',), ('ledger22.py',),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true',
                        help='recompute all outputs once and compare with the published bytes')
    parser.add_argument('--workers', type=int, default=4, choices=range(1,9),
                        help='simultaneous full-shell tiles (one uses up to 2.8 GB in addition to the shared source)')
    args = parser.parse_args()
    if not sys.dont_write_bytecode or not __debug__:
        parser.error('run python3 -B reproduce.py with assertions enabled')
    venv = Path.home()/'VirtualFiles'/'venv'/'bin'/'python3'
    python = os.environ.get('BATCH22_PYTHON', str(venv if venv.exists() else sys.executable))
    work = HERE/'.work'
    work.mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(work), PYTHONDONTWRITEBYTECODE='1', OPENBLAS_NUM_THREADS='1',
               OMP_NUM_THREADS='1', BATCH22_T1_WORKERS=str(args.workers))
    env.pop('PYTHONOPTIMIZE',None)
    for replay in ([True] if args.check else [False,True]):
        for producer in PRODUCERS:
            cmd = [python,'-B',*producer] + (['--replay'] if replay else [])
            print(' '.join(cmd), flush=True)
            subprocess.run(cmd, cwd=HERE, env=env, check=True)
        for verifier in [('spot22.py','--verify'),('verify_siegel22.py','siegel22.json')]:
            subprocess.run([python,'-I','-B',*verifier], cwd=HERE, env=env, check=True)
    print('All finite Batch 22 receipts verified.', flush=True)


if __name__ == '__main__':
    main()
