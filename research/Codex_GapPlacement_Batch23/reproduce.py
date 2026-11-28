"""Rebuild the Batch 23 finite receipts in fresh -B interpreters and compare their bytes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
TIERS={
    'A':'Discrete identities, interval inequalities and certificate receivers.',
    'B':'Hypotheses for extrapolation and limits of the physical experiment.',
    'C':'Finite coordinates, measured counts, enclosures and independent checks.',
}
TRACKS={
    'legendre': (('legendre23.py',),('coordinates23.py',),('parity23.py',),('cellcheck23.py',)),
    'goldbach': (('gold_factors23.py',),('factor_cert23.py',),('gold_source23.py',),('gold23.py',),('transfers23.py',),
                 ('winners23.py',),('winners23.py','--verify'),('widths23.py',),('independent23.py',)),
    'twins': (('twins23.py',),),
    'siegel': (('verify_siegel23.py',),('siegel23.py',)),
    'weil': (('weil23.py',),('weil23_grid.py',),('weil23_large.py',),('weil23_frontier.py',)),
    'ledger': (('ledger23.py',),)
}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true', help='recompute and compare against the published bytes')
    ap.add_argument('--track', choices=['all',*TRACKS], default='all')
    ap.add_argument('--workers', type=int, choices=range(1,9), default=4, help='concurrent Legendre tiles')
    args=ap.parse_args()
    if not sys.dont_write_bytecode or not __debug__:
        ap.error('run python3 -B with assertions enabled')
    venv=Path.home()/'VirtualFiles/venv/bin/python3'
    python=os.environ.get('BATCH23_PYTHON',str(venv if venv.exists() else sys.executable))
    work=HERE/'.work';work.mkdir(exist_ok=True)
    env=dict(os.environ,TMPDIR=str(work),PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',
             OMP_NUM_THREADS='1',BATCH23_T1_WORKERS=str(args.workers))
    env.pop('PYTHONOPTIMIZE',None)
    def track(name,check):
        for stages in TRACKS[name]:
            cmd=[python,'-B',*stages]
            if check and '--verify' not in stages:cmd.append('--replay')
            print(' '.join(cmd),flush=True)
            subprocess.run(cmd,cwd=HERE,env=env,check=True)
    for check in ([True] if args.check else [False,True]):
        if args.track!='all':
            track(args.track,check)
            continue
        # T1 uses shared read-only sources. The other tracks run serially alongside it.
        with ThreadPoolExecutor(max_workers=1) as pool:
            shell=pool.submit(track,'legendre',check)
            for name in ('goldbach','twins','siegel','weil'):track(name,check)
            shell.result()
        track('ledger',check)
    print('Byte replay complete for',args.track,flush=True)


if __name__=='__main__':main()
