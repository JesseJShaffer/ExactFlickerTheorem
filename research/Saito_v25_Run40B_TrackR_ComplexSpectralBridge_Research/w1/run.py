"""Rebuild native analytical entries, extrema and Sylvester certificates."""
import argparse
import hashlib
from checks import controls
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from native_frame import frame, N

HERE = Path(__file__).resolve().parent
ANCHORS = (12,60,720,2520,27720,360360)

def execute():
    out = []
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / 'exact_pencil'
        subprocess.run(['c++','-O2','-std=c++17',str(HERE/'exact_pencil.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for b in ANCHORS:
            f = frame(b)
            inp = ''.join(f'{l} {u}\n' for col in ('D','R','G','native_half_lift') for l,u in f[col])
            run = subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True)
            f['pencils'] = [json.loads(line) for line in run.stdout.splitlines()]
            assert len(f['pencils']) == 8
            out.append(f)
            print('computed anchor',b,file=sys.stderr,flush=True)
    result=dict(arithmetic="outward dyadic interval entries; exact GMP Bareiss and two-sided Loewner tests",
                scope="Riemann zeta-channel native Basis A, unlifted Dplus, h=log(B)/67",
                radius_when_D_not_PD=None,anchors=out)
    result["controls"]=controls(result)
    return result

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true',help='create canonical receipt')
    args=p.parse_args()
    data=(json.dumps(execute(),sort_keys=True,separators=(',',':'))+'\n').encode()
    dest=HERE/'receipt.json'
    if args.write:dest.write_bytes(data)
    elif data != dest.read_bytes():raise SystemExit('W1 replay mismatch')
    print(hashlib.sha256(data).hexdigest(),dest.name)

if __name__=='__main__':main()
