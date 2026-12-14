"""Möbius interpolation on small heads and supported cover correction on each collar."""
import argparse
import numpy as np
from scipy.optimize import linprog
from majorant import *
def model(n,b,payload,free_large=False,proposal=None):
    lo,hi,ids,logs,a=payload;s=Support(n);q=s.Q
    den,aa,law,M,H=standard(s,b);unit=den**2*S
    fees=[0]*(q+1)
    for e,v in aa.items():
        for h in range(e,q+1,e):fees[h]+=v
    raw=[0]+[fees[h]**2*ln(h)[1] if gcd(h,b)==1 else 0 for h in range(1,q+1)]
    for h in range(1,q+1):
        for j in range(2*h,q+1,h):raw[j]-=raw[h]
    for p in primes(q):
        if p>n:raw[p]=0
    er=[];active=[]
    for j,h in enumerate(ids):
        ds=a.indices[a.indptr[j]:a.indptr[j+1]]
        w=sum(aa.get(int(d)+1,0) for d in ds)**2 if gcd(h,b)==1 else 0
        e=w*logs[j][1]-sum(raw[int(d)+1] for d in ds)
        er.append(e)
        if (free_large and h>n) or (not free_large and e>unit//(1<<36)):active.append(j)
    rhs=[s.row(d) for d in range(1,q+1)]
    if proposal is None:
        A=a[:,active].T.tocsr();used=np.diff(A.tocsc().indptr)>0
        needs=np.array([er[j]/unit for j in active])
        bounds=[(None,None) if free_large and i>=n else (0,None) for i in np.flatnonzero(used)]
        opt=linprog(np.array(rhs)[used],A_ub=-A[:,used],b_ub=-needs,bounds=bounds,method='highs-ds')
        assert opt.success
        corr=np.zeros(q);corr[used]=opt.x
    else:corr=proposal
    # Total price is explicitly rational, then pay any residual on the unit row.
    fix=[ceildiv(PRICE*raw[d+1],unit)+int(round(float(corr[d])*PRICE)) for d in range(q)]
    y=[(PRICE*law.get(d+1,0)*ln(hi)[0])//unit-fix[d] for d in range(q)]
    residual=0
    for j,h in enumerate(ids):
        ds=a.indices[a.indptr[j]:a.indptr[j+1]];w=sum(aa.get(int(d)+1,0) for d in ds)**2 if gcd(h,b)==1 else 0
        lower=max(0,w*(ln(hi)[0]-logs[j][1]))
        residual=max(residual,sum(y[int(d)] for d in ds)*unit-lower*PRICE)
    y[0]-=ceildiv(residual,unit)
    ext=sum(x*r for x,r in zip(y,rhs));B=F(M*(ln(s.l)[0]-ln(hi)[1]),unit)+F(ext,PRICE)
    cert={'N':n,'base':b,'collar':'buf1','price_unit':str(PRICE),'deficit_dual_ticks':[[d+1,str(x)] for d,x in enumerate(y) if x], 'primal':None,'proposal':'Möbius interpolation and restricted cover'}
    return B/(H/den**2),cert

if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('N',type=int,nargs='+');pa.add_argument('--free-large',action='store_true')
    args=pa.parse_args()
    for n in args.N:
        p=assemble(n,'buf1')
        for b in (1,2,6,30):
            val,cert=model(n,b,p,args.free_large)
            dump(ROOT/'selberg_w2'/'certs'/f'N{n}-b{b}-buf1-mobius.json',cert)
            print(n,b,float(val),flush=True)
