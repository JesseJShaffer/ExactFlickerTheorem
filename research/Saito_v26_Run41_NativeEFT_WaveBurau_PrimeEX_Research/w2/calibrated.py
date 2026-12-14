"""Price the new finite post-sweep repair t=6 against both signed endpoints."""
from pathlib import Path
import json
import subprocess
import tempfile
import run as engine

def price(data):
    fine=data['high_precision_W']
    sharper={(f['B'],f['space'],f['depth']):f for f in fine['frames']}
    out=[]
    with tempfile.TemporaryDirectory() as td:
        engine.compiler(td)
        exe=Path(td)/'fine'
        subprocess.run(['c++','-O2','-Wall','-Wextra','-Werror','-std=c++17','-I',td,
                        str(engine.HERE/'fine.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for f in data['frames']:
            cap=f['depth']
            ps=sharper.get((f['B'],f['space'],cap))
            scale=int(fine['entry_grid'])//2**120 if ps else 1
            d6=[[scale*(d[i]+6*g[i]) for i in (0,1)] for d,g in zip(f['D'],f['G'])]
            w=ps['W'] if ps else [[d[i]+sum(r[k][i] for r in f['R_layers']) for i in (0,1)]
                                   for k,d in enumerate(f['D'])]
            upper=[[2*d[0]-u,2*d[1]-l] for d,(l,u) in zip(d6,w)]
            margins=[]
            for rows in (w,upper):
                inp=f'{cap} 1\n{cap}\n'+''.join(f'{l} {u}\n' for col in (rows,d6) for l,u in col)
                proc=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
                margins.append(json.loads(proc.stdout).get('strict_mu_dyadic_exponent'))
            out.append({'B':f['B'],'space':f['space'],'depth':cap,'strict_W_over_D6_and_upper_over_D6_exponents':margins})
    return out
