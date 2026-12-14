"""Forecast status from permitted raw moments and an uncapped pessimistic charge test."""
from receiver import *
from logs_v16 import log_interval,SCALE
import warnings
from scipy.optimize import OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)

def get_charge(n,w):
    a,b,rr,keys,base=matrix(n,w,'BUF',1)
    r=rows(n,w);Q=2*n; U=n*n+2*n;M=r[1]
    # Charge from powers D<=Q is exact. A power >Q in a shell occurrence
    # forces smoothness: if q>N were a second large cofactor, m>(2N)(N+1)>U.
    # Consecutive powers that can be missed occur at most once in width Q.
    ps=[p for p in range(2,n+1) if gcd(p,w)==1 and len(divisors(p))==2]
    lm,lh=log_interval(n*n);zlo=M*lm;zhi=M*lh;extra=0
    ds=set(int(k) for k in keys[base:])
    for p in ps:
        l,h=log_interval(p);v=p
        while v<=Q:
            zlo-=r.get(v,0)*h;zhi-=r.get(v,0)*l;v*=p
        if v>U:continue
        # Test divisibility only of previously generated smooth collar donors.
        while v<=U:
            if any(s%v==0 for s in ds):extra+=h
            v*=p
    return zlo-extra,zhi

def max_charge(n,w,kind,p):
    a,b,rr,keys,base=matrix(n,w,kind,p)
    vals=[log_interval(n*n,int(-q)) for q in keys[:base]]
    c=np.zeros(len(keys));c[:base]=[-v[1]/SCALE for v in vals]
    r=linprog(c[1:],A_eq=a[:,1:],b_eq=b,bounds=(0,None),method='highs',options={'time_limit':60,'threads':1})
    if not r.success:return None
    # Upper bound on physical log charge of every target-free law. Rounded
    # upward per divisor then increase constant price to absorb residuals.
    yt=[-int(Fraction.from_float(float(z))*QLOG//1) for z in r.eqlin.marginals]
    yy=Fraction()
    for j in range(1,len(keys)):
        s=sum(yt[i] for i in a.indices[a.indptr[j]:a.indptr[j+1]])
        u=Fraction(vals[j][1],SCALE) if j<base else Fraction(0)
        yy=max(yy,u*QLOG-s)
    yt[0]+= -(-yy.numerator//yy.denominator)
    hi=Fraction(sum(z*int(t) for z,t in zip(yt,b)),QLOG)
    return str(hi),{str(int(k)):str(z) for k,z in zip(rr,yt) if z}

if __name__=='__main__':
    n,w=32768,6
    lo,hi=get_charge(n,w)
    print('B enclosure',lo/SCALE,hi/SCALE,flush=True)
    x=max_charge(n,w,'BUF',4)
    if x:print('max0_upper',float(Fraction(x[0])),flush=True);(BASE/'heron_raw_budget.json').write_text(json.dumps({'B_safe_interval':[str(Fraction(lo,SCALE)),str(Fraction(hi,SCALE))],'zero_charge_upper':x[0],'upper_prices_ticks66':x[1]},separators=(',',':'))+'\n')
