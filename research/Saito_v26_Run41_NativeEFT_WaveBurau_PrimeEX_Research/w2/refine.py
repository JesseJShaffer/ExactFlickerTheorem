"""Outward guard for the smallest positive energies of the C2 native generator."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import run as engine
import native_frame as native

DEGREE=32
PANELS=48
QHIGH=2**172

@cache
def quadrature():
    w=[]
    for i in range(DEGREE+1):
        c=[1];den=1
        for j in range(DEGREE+1):
            if i!=j:
                c=[-j*c[0]]+[c[k-1]-j*c[k] for k in range(1,len(c))]+[c[-1]]
                den*=i-j
        w.append(sum(F(a*DEGREE**k,den*(k+1)) for k,a in enumerate(c)))
    assert sum(w)==1
    weights=[F()]*(DEGREE*PANELS+1)
    for p in range(PANELS):
        for k,value in enumerate(w):weights[p*DEGREE+k]+=value/PANELS
    assert sum(weights)==1
    r=F(2,PANELS)
    return [native.interval(x) for x in weights],(1+sum(map(abs,w)))*r**(DEGREE+1)/(1-r)

def refine(frames):
    native.iv.prec=280;native.Q=QHIGH;engine.Q=QHIGH
    native.G=DEGREE*PANELS; native.quadrature=quadrature
    updated=[]
    with tempfile.TemporaryDirectory() as td:
        engine.compiler(td)
        exe=Path(td)/'fine'
        subprocess.run(['c++','-O2','-Wall','-Wextra','-Werror','-std=c++17','-I',td,
                        str(engine.HERE/'fine.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for old in frames:
            dims=[p['n'] for p in old['pencils'] if p['W']!='PD']
            if not dims:continue
            f=engine.price(old['B'],old['depth'],old['space']=='hyperbolic_cubic')
            pairs=[(f['D'],old['D']),(f['G'],old['G'])]+list(zip(f['R_layers'],old['R_layers']))
            for new,prior in pairs:
                assert all(l<=u0*(QHIGH//(2**120)) and l0*(QHIGH//(2**120))<=u
                           for (l,u),(l0,u0) in zip(new,prior))
            w=[[x[0]+sum(r[k][0] for r in f['R_layers']),x[1]+sum(r[k][1] for r in f['R_layers'])]
                for k,x in enumerate(f['D'])]
            inp=f"{f['depth']} {len(dims)}\n"+' '.join(map(str,dims))+'\n'
            inp+=''.join(f'{a} {b}\n' for col in (w,f['G']) for a,b in col)
            proc=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
            updated.append({'B':f['B'],'space':f['space'],'depth':f['depth'],'W':w,'G':f['G'],'pencils':[json.loads(line) for line in proc.stdout.splitlines()]})
            print('Refined',f['space'],f['B'],updated[-1]['pencils'],flush=True)
    return {'entry_grid':str(QHIGH),'working_bits':280,'degree':DEGREE,'panels':PANELS,'frames':updated}

if __name__=='__main__':
    old=json.loads((engine.HERE/'receipt.json').read_text())
    out=refine(old['frames'])
    blob=(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n').encode()
    dest=Path(sys.argv[sys.argv.index('--output')+1]) if '--output' in sys.argv else engine.HERE/'receipt.json'
    if '--output' in sys.argv:dest.write_bytes(blob)
    else:assert json.loads(dest.read_text())['high_precision_W']==out
