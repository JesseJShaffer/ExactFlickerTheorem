"""Validated integer resource prices shared by the prospective collar models."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt
import json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(HERE/'native'))
import receiver as rc
import exact as ex
from caps import caps

def dump(p,o):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(o,sort_keys=True,separators=(',',':'))+'\n')

@cache
def bank(n):
    return caps(n)[0]

@cache
def resources(n,w):
    cap=bank(n);s=ex.Support(n);q=2*n
    z=isqrt(q//w);den,la=ex.fit(z,w);amp=[0]*(n+1)
    for e,v in la.items():
        for d in range(e,n+1,e):amp[d]+=v
    dl=ex.ln(n*n)
    lower=[0,0]+[amp[d]**2*(dl[0]-ex.ln(d)[1]) for d in range(2,n+1)]
    upper=[0,0]+[amp[d]**2*(dl[1]-ex.ln(d)[0]) for d in range(2,n+1)]
    unit=ex.S*den**2
    spec=json.loads((HERE/'shared_prices.json').read_bytes())[f'{n}/{w}']
    m=min(isqrt(q),128)
    # The last shared row is the Selberg square restricted to the wheel.
    charged=[F() for d in range(n+1)];fee=F()
    for i,raw_mu in spec:
        mu=F(int(raw_mu),2**66)
        assert mu>=0
        if i<m:
            t=i+1;level=isqrt(q//t);d0,ls=ex.fit(level,1);_,exp=ex.expanded(level,1)
            R=sum(v*s.row(t*j) for j,v in exp.items())
            aa=[0]*(n//t+1)
            for e,v in ls.items():
                for j in range(e,len(aa),e):aa[j]+=v
            for j in range(1,len(aa)):
                if aa[j] and cap[t*j] and gcd(t*j,w)==1:
                    charged[t*j]+=mu*F(aa[j]**2,d0**2)
        else:
            assert i==m
            d0=den;_,exp=ex.expanded(z,w)
            R=sum(v*sign*s.row(e*h) for e,v in exp.items() for h,sign in ex.mobwheel(w))
            for j in range(2,n+1):
                if amp[j] and cap[j] and gcd(j,w)==1:charged[j]+=mu*F(amp[j]**2,den**2)
        fee+=mu*F(R,d0**2)
    for d in range(2,n+1):
        if gcd(d,w)==1 and cap[d]:
            fee+=cap[d]*max(F(),F(upper[d],unit)-charged[d])
    # Directed dyadic rounding makes the coupled rational LP an outer relaxation.
    tick=1<<80
    lo=[a*tick//unit for a in lower]
    hi=[-(-a*tick//unit) for a in upper]
    cap_joint=-(-fee.numerator*tick//fee.denominator)
    ps=ex.primes(n);wheel=rc.wheel_terms(w)
    small=[p for p in ps if p<=isqrt(q) and w%p]
    cr=0
    for p in small:
        hs=[a for a in ps if a<=isqrt(q//p) and w%a]
        cnt=lambda j:rc.count(n,wheel,j)
        M0=cnt(p);M1=sum(cnt(p*h) for h in hs)
        M2=sum(cnt(p*a*b) for j,a in enumerate(hs) for b in hs[j+1:])
        C=(3*M0-2*M1+M2)//3
        assert C>=0
        cr+=min(C,cap[p])
    return cap,lo,hi,cap_joint,cr

def geom(n,w,k):
    return rc.matrix(n,w,'BUF',k)
