"""W3 source-only reconstruction. --generate writes outputs; --full checks a clean rebuild."""
import argparse
import json
import os

import subprocess

import tempfile

from pathlib import Path
HERE=Path(__file__).resolve().parent
OUT=('charges.i32d.gz','medium.i32d.gz','SPECTRUM.json','JOINT.json','QUADRATIC_PHASE.json','HANDOFF.json','CONTROL.json')
def digest(p):
    from hashlib import file_digest
    with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def compile_one(name,tmp):
    cmd=['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror']
    if name in ('charges','medium'):cmd+=['-fopenmp']
    if name=='medium' and os.uname().machine in ('x86_64','amd64'):cmd+=['-mpopcnt']
    exe=tmp/name
    subprocess.run(cmd+[HERE/(name+'.cpp'),'-o',exe],check=True)
    return exe
def generate(out):
    out.mkdir(exist_ok=True,parents=True)
    from handoff import run
    from spectrum import summarize
    from joint import analyze
    from checks import controls,phase_roots
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);med=tmp/'medium-physical';qr=tmp/'pronic_qroots'
        exe=compile_one('charges',tmp)
        # Executable and raw output have distinct names.
        raw=tmp/'raw_rows'
        subprocess.run([exe,'2','1000000','1',raw],check=True)
        subprocess.run([compile_one('medium',tmp),'1000000',raw,med],check=True)
        subprocess.run([compile_one('pronic_phase',tmp),'1000000',qr],check=True)
        summarize(raw,out/'SPECTRUM.json',True)
        analyze(raw,med,out/'JOINT.json')
        phase_roots(raw,qr,out/'QUADRATIC_PHASE.json')
        controls(raw,med,out/'CONTROL.json')
        (out/'HANDOFF.json').write_text(json.dumps(run(),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--generate',action='store_true');group.add_argument('--full',action='store_true')
    args=parser.parse_args()
    if args.generate:generate(HERE)
    else:
        with tempfile.TemporaryDirectory() as d:
            dest=Path(d);generate(dest)
            for name in OUT:assert digest(dest/name)==digest(HERE/name),name
        print('W3: seven output files byte-identical after a clean source calculation.')
