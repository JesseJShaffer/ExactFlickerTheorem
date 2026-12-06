"""Directed log-moment evaluation of finite positive prime-power prefixes."""
from functools import cache,lru_cache
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path
from mpmath import iv
from mpmath.ctx_iv import MPIntervalContext
from contextlib import suppress

HERE=Path(__file__).resolve().parent
CTX=MPIntervalContext();CTX.dps=53
Q=1<<70
F=1<<104
def up(a,b):return (a+b-1)//b
def exact_mpf(t):
    sign,m,e,_=t
    a=(-m if sign else m)
    return Fraction(a<<e) if e>=0 else Fraction(a,1<<(-e))
def endpoints(x):
    if hasattr(x,'_mpi_'):
        a,b=x._mpi_;return exact_mpf(a),exact_mpf(b)
    if hasattr(x,'_mpf_'):
        a=exact_mpf(x._mpf_);return a,a
    a=Fraction(x);return a,a
def ticks(x):
    lo,hi=endpoints(x);return (lo.numerator*F//lo.denominator,up(hi.numerator*F,hi.denominator))
def as_iv(lo,hi,scale=F):
    return iv.mpf([lo,hi])/scale
@lru_cache(maxsize=8192)
def kernel(slo,shi):
    # s is sigma minus one in F-scaled ticks. Every coefficient is nonnegative.
    q=CTX.mpf([slo,shi])/(16*F)
    dl,dh=ticks(CTX.exp(-q))
    cap=ticks(CTX.exp(q))[1]
    a=[F];b=[F]
    for r in range(1,9):
        a.append(a[-1]*slo//(16*F*r));b.append(up(b[-1]*shi,16*F*r))
    rem=up(b[8]*cap,F)
    return (a[:8],b[:8],rem,dl,dh)
@cache
def raw():
    return json.loads((HERE/'bank.json').read_bytes())
class Prefix:
    def __init__(self,record):
        self.record=record
        self.bins=[];edges=raw()['edges']
        for j,count,*mom in record['moments']:
            high=[v+(r+1)*count+up((Q>>48)*count*64*(1+r*(j+1)),edges[j])for r,v in enumerate(mom)]
            self.bins.append((j,mom,high))
        self.data=None
    def sum_ticks(self,sigma):
        slo,shi=ticks(sigma);slo-=F;shi-=F;assert slo>=0
        a,b,rem,dl,dh=kernel(slo,shi)
        Tlo=Thi=F;previous=-1
        N1lo=N1hi=N2lo=N2hi=0
        for j,m,h in self.bins:
            for _ in range(j-previous):
                Tlo=Tlo*dl//F;Thi=up(Thi*dh,F)
            previous=j
            A=sum(c*v for c,v in zip(a,m))
            B=sum(c*v for c,v in zip(b,h))+rem*h[8]
            C=sum(c*v for c,v in zip(a,m[1:]))
            D=sum(c*v for c,v in zip(b,h[1:]))+rem*h[8]
            N1lo+=Tlo*A;N1hi+=Thi*B
            N2lo+=Tlo*max(0,(j+1)*A-D);N2hi+=Thi*((j+1)*B-C)
        den=Q*F
        return (N1lo//den,up(N1hi,den)),(N2lo//(16*den),up(N2hi,16*den))
    def sums(self,sigma):
        a,b=self.sum_ticks(sigma)
        return as_iv(*a),as_iv(*b)
    def approx(self,sigma):
        # Optional proposals only. No binary numerical output enters a certificate.
        import numpy as np
        if self.data is None:
            u=np.array([(j+1)/16 for j,m,h in self.bins])
            weights=np.array([[int(v)/Q for v in m]for j,m,h in self.bins])
            self.data=(u,weights)
        u,weights=self.data
        s=np.asarray(sigma,dtype=float)-1
        if s.ndim:
            q=s.reshape(-1,1)/16
            c=np.ones((s.size,8))
            for d in range(1,8):c[:,d]=c[:,d-1]*q[:,0]/d
            exp=np.exp(-s.reshape(-1,1)*u)
            m=c@weights[:,:8].T
            return (exp*m).sum(axis=1),(exp*(u*m-(c@weights[:,1:].T)/16)).sum(axis=1)
        c=np.ones(8)
        for d in range(1,8):c[d]=c[d-1]*s/(16*d)
        exp=np.exp(-s*u);m=weights[:,:8]@c
        return exp@m,exp@(u*m-(weights[:,1:]@c)/16)
@cache
def load(D,theta2):
    d,f=tuple(D) if isinstance(D,(list,tuple)) else (D,0)
    if f and d>f:d,f=f,d
    x=isqrt(max(d,f)**theta2)
    return Prefix(raw()['records'][f'{d},{f},{x}'])
