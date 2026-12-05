"""Replay set-based certificates and compare all benchmark receipts on a clean extraction."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent


def run(relative,*args):
    path=ROOT/relative
    print("Replaying",relative,flush=True)
    subprocess.run([sys.executable,'-E','-B',str(path),*map(str,args)],cwd=path.parent,check=True)


def same(got,reference):
    if json.loads(got.read_text())!=json.loads((ROOT/reference).read_text()):
        raise ValueError(f"Receipt changed: {reference}")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--counts-only',action='store_true',help='Replay shell, reset, Goldbach and character tests without repricing the block certificates.')
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Replay requires Python assertions enabled.")
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split('  ',1)
        if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(f"Manifest mismatch: {name}")
    print("All listed SHA-256 hashes verified.",flush=True)
    run('reset/test_reset.py')
    run('shell/test_wave_sets.py')
    run('fullshell/test_fullshell.py')
    run('character/test_character.py')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        run('goldbach/check_goldbach.py','--output',tmp/'goldbach.json')
        same(tmp/'goldbach.json','goldbach/checks.json')
        if not args.counts_only:
            receiver=ROOT/'blocks/receiver'
            run('blocks/test_crest_fibers.py')
            run('shell/check_schur_stationarity.py','--replay',receiver)
            run('blocks/reprice.py','--replay',receiver,'--output',tmp/'block_set_receipt.json')
            same(tmp/'block_set_receipt.json','blocks/block_set_receipt.json')
            for flags,stub in [([], 'large_periods_receipt'),(['--wide'],'wide_period_receipt')]:
                output=tmp/(stub+'.json')
                run('blocks/large_periods.py',*flags,'--replay',receiver,'--prefix',tmp/'block_set_receipt.json','--output',output)
                same(output,f'blocks/{stub}.json')
    print("Passed all selected set-based replays.",flush=True)
if __name__=='__main__':
    main()
