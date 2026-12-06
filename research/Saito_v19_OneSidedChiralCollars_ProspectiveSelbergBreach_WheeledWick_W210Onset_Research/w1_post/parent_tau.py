"""Translate v18 L0 cap witnesses onto the physical v19 equality matrix."""
from discover_tau import discover
from pathlib import Path
import zipfile,json
from fractions import Fraction as F
from solver import np,apply,check,geom
from calibration import archived
from run import seal,BASE
def run():
    seal()
    with zipfile.ZipFile(next((BASE/'inputs').glob('*v18*.zip'))) as Z:
        prefix=next(p.rsplit('/receipts/',1)[0]+'/' for p in Z.namelist() if p.endswith('/receipts/w1_tau.json'))
        def read(p):return json.loads(Z.read(prefix+p))
        idx={(r['N'],r['W']):r for r in read('species_w1/incidence_index.json')}
        for row in archived(Z):
            if 'denominators' not in row:continue
            n,w,k=row['N'],row['W'],row['k']
            for mode,label in ((1,'small'),(2,'all')):
                c=(n,w,0,0,0,k,mode)
                if discover.sealed_file(c).exists():continue
                ref=read(f'species_w1/witnesses/{n}_{w}_{k}_tau{label}.json')
                d=geom(c);A,b,cost,keys,rr,rows,_=d;by={int(h):j for j,h in enumerate(keys)};rid={int(r[0]):i for i,r in enumerate(rows)}
                y={rid[int(s)]:F(v) for s,v in ref.get('y',{}).items() if F(v)}
                price,den=apply(A,y,True);err=max(0,max(price-cost.astype(object)*den))
                if err:y[rid[1]]=y.get(rid[1],F())-F(int(err),den)
                if 'x' in ref:opts=[ref['x']]
                else:
                    opts=[]
                    for entry in idx[n,w]['cases']:
                        if entry['family']!='BUF' or entry['parameter']>k:continue
                        r=read('species_w1/parent/'+entry['path'])
                        if entry['member']:r=r[entry['member']]
                        while 'zero_from' in r:r=read('species_w1/parent/witnesses/'+r['zero_from'])
                        if not F(r['x'].get('-1',0)):opts.append(r['x'])
                for opt in opts:
                    x={by[int(s)]:F(v)for s,v in opt.items() if F(v)}
                    if check(d,x,y):
                        discover.packcert(c,x,y);break
                else:raise ValueError((c,'parent pairing insufficient'))
                print('parent exact',c,flush=True)
if __name__=='__main__':run()
