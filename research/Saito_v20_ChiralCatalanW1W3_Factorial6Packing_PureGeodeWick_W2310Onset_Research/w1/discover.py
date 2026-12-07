"""Numerical LP proposals. Exact validation is mandatory before saving."""
import sys,os,subprocess,json,base64,zlib,math,traceback,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from w1.model import matrix,objectives,validate,make_vector

def run(out,params):
    n,w,grid,lev,side,k=params
    dest=out/('_'.join(map(str,params))+'.json')
    data=matrix('/tmp/w1geo',*params)
    A,b,rows,keys,rails,meta=data
    certs=[]
    for c in objectives(keys,rails):
        r=linprog(c.astype(float),A_eq=A,b_eq=b,method='highs-ds',
                  options={'time_limit':16.,'threads':1})
        if not r.success:certs.append(None);continue
        x,y=make_vector(r.x),make_vector(r.eqlin.marginals)
        try:v=validate(data,c,x,y)
        except ValueError:certs.append(None);continue
        certs.append([x,y])
    dest.write_text(json.dumps(certs,separators=(',',':')))
    return sum(s is not None for s in certs)

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options detected')
    out=Path(sys.argv[1]);out.mkdir(exist_ok=True)
    subprocess.run(['g++','-O3','-std=c++17','/mission/w1/geometry.cpp','-o','/tmp/w1geo'],check=True)
    for n in map(int,sys.argv[2:]):
        for w in (2,6):
            for lev in (3,1,2):
                for side,ks in [(1,[2,4,3,5]),(0,[1,2,3,4])]:
                    for k in ks:
                        p=(n,w,0,lev,side,k)
                        if (out/('_'.join(map(str,p))+'.json')).exists():continue
                        try:size=run(out,p)
                        except Exception:traceback.print_exc();continue
                        print(p,size,flush=True)
