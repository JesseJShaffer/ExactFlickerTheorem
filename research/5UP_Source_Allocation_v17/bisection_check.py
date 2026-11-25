#!/usr/bin/env python3
"""Physical target-cell bisection BEFORE source phase subdivision.
Recompute the narrow return bank, fixed square screen, and product clip.
No upper prime labels used in the certificate. Retain parent certificate as portfolio.
"""
import csv, math, argparse
from pathlib import Path
import numpy as np
from allocation import run, wave_horizon_primes
HERE=Path(__file__).parent

def child_rows(row,depth):
    E,J=int(row['E0']),int(row['lags'])
    if depth==0 or J==1:
        yield dict(row,E0=E,lags=J);return
    k=(J+1)//2
    yield from child_rows(dict(row,E0=E,lags=k),depth-1)
    yield from child_rows(dict(row,E0=E+420*k,lags=J-k),depth-1)

def coords(row,P):
    E,J=int(row['E0']),int(row['lags']);U=E+420*(J-1)
    z=math.isqrt(U//2)+1;b=(E-3)//z
    Q=P[(P>=z)&(P<=b)]
    assert len(Q)>0 and z**3>U-int(Q[0]) and U-E+int(Q[-1]-Q[0])<2*z
    return Q,z,b

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',type=int,default=13);ap.add_argument('--phase',type=int,default=8);ap.add_argument('--subframe',type=int,default=1);ap.add_argument('--depth',type=int,default=2);ap.add_argument('--out',type=Path,default=HERE/'bisection_audit.csv');a=ap.parse_args()
    row=next(r for r in csv.DictReader((HERE/'v15_cells.csv').open()) if (int(r['N']),int(r['phase']),int(r['subframe']))==(a.N,a.phase,a.subframe))
    P=np.asarray(wave_horizon_primes(2*math.isqrt(3*math.factorial(a.N)//2)+100),np.int64)
    Q0,z0,b0=coords(row,P); E0=int(row['E0']);J0=int(row['lags']);allrows=[]; inherited=0
    for d in range(a.depth+1):
        depth_floors=[]
        cells=list(child_rows(row,d));assert sum(int(x['lags']) for x in cells)==J0
        end=E0
        for x in cells:
            E,J=int(x['E0']),int(x['lags']);assert E==end;end+=420*J
            Q,z,b=coords(x,P);assert z<=z0 and b>=b0 and set(Q0)<=set(Q)
            rec=run(x,P,[64,100000],['cube'],condition_on=11 if J0>=33 else 1);by={}
            for r in rec:by[r['residue']]=max(by.get(r['residue'],0),r['coupled'])
            floor=min(by.values());out=dict(N=a.N,subframe=a.subframe,phase=a.phase,depth=d,E0=E,E1=E+420*(J-1),lags=J,z=z,b=b,bank=len(Q),added=len(Q)-len(Q0),span=int(Q[-1]-Q[0]),catalog=rec[0]['catalog'],source_children=len(by),floor=floor)
            out["inherited_floor"]=max(inherited,floor);depth_floors.append(out["inherited_floor"]);allrows.append(out);print(out,flush=True)
            with a.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(out));w.writeheader();w.writerows(allrows)
        assert end==E0+420*J0
        inherited=min(depth_floors)
if __name__=='__main__':main()
