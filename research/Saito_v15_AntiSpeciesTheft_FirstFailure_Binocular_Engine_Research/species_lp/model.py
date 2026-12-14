"""Exact shell receiver metadata and constructive head-smooth profile generation."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from math import prod,isqrt
from algebra import log_bounds,primes_to
HERE=Path(__file__).resolve().parent
DEN=1<<140
def floor(x):return x.numerator//x.denominator
def ticks(x):return F(floor(x*DEN),DEN)
@cache
def prime_log(p):
    lo,hi=log_bounds(p);q=ticks(lo);assert hi-q<=F(2,DEN);return q
@cache
def power_data(n):
    ps=primes_to(n);Q=2*n;L=n*n;U=L+Q
    rad=[1]*(Q+1);ln=[F(0)]*(Q+1)
    for p in ps:
        for d in range(p,Q+1,p):rad[d]*=p
        for h in powers(p,Q):
            for d in range(h,Q+1,h):ln[d]+=prime_log(p)
    D=[d for d in range(1,Q+1) if d==1 or rad[d]>1]
    return ps,D,rad,ln
def powers(p,lim):
    t=p
    while t<=lim:yield t;t*=p
@cache
def profiles(n,track):
    ps,D,rad,ln=power_data(n);Q=2*n;L=n*n;U=L+Q
    if track=='T0':return ()
    out=set()
    def visit(m,signature,i):
        if m!=1 and (track!='T2b' or m>L):out.add(signature)
        for j in range(i,len(ps)):
            p=ps[j]
            if m*p>U:break
            t=p;power=1
            while m*t<=U:
                if t<=Q and (track!='T1' or t==p):power=t
                visit(m*t,signature*power,j+1)
                t*=p
    visit(1,1,0)
    return tuple(sorted(out))
class Model:
    def __init__(self,n,mode,track,cap):
        self.n=n;self.track=track;self.cap=cap;self.mode=mode
        Q=2*n;L=n*n;U=L+Q;ps,D,rad,ln=power_data(n);k=n.bit_length()-1
        self.ps=ps;self.D=[d for d in D if track not in ('T0','T1') or rad[d]==d]
        self.b=[F(Q,d) if mode=='canonical' else F(U//d-L//d) for d in self.D]
        self.B=Q*2*k*prime_log(2)-sum((F(Q,p-1)if mode=='canonical'else sum(U//h-L//h for h in powers(p,U)))*prime_log(p) for p in ps)
        self.true_error=F(20*n**3,DEN)
        self.cost={d:2*k*prime_log(2)-ln[d]for d in range(2,n+1)}
        self.band={d:(d-2 if cap=='PW' else min(d.bit_length()-1,k-1)-1) for d in self.cost}
        self.cap_count=max(self.band.values())+1
        self.f={d:self.cost[d] if cap=='Theta' else F(1)for d in self.cost}
        self.h=[F(0)]*self.cap_count
        for d,l in self.cost.items():self.h[self.band[d]]+=F(Q,d)if cap=='Theta' else ticks(F(Q,d)/l)
        self.nb=len(self.D);self.lrow=self.nb;self.nr=self.nb+1+self.cap_count
        self.prof=profiles(n,track)
    def rhs(self,perturb=0):
        return self.b+[self.B+perturb]+[F(0)]*self.cap_count
    def col(self,key):
        tag,d=key
        if tag=='r':return {d:F(1)}
        if tag=='C':return {self.nb+1+j:-v for j,v in enumerate(self.h)}
        a={i:F(1)for i,j in enumerate(self.D)if d%j==0}
        if tag=='x':
            a[self.lrow]=self.cost[d];a[self.lrow+1+self.band[d]]=self.f[d]
        return a

def abstract_max(m,weights,all_sets=False):
    small=[p for p in m.ps if p*p<=2*m.n];big=[p for p in m.ps if p*p>2*m.n]
    # Subset sum transform on the small masks; D has at most one large head prime.
    N=1<<len(small);tab={p:[0]*N for p in [1]+big}
    for d,v in zip(m.D,weights):
        if not v:continue
        mask=sum(1<<i for i,p in enumerate(small) if d%p==0)
        group=next((p for p in big if d%p==0),1)
        tab[group][mask]+=v
    for arr in tab.values():
        for i in range(len(small)):
            for s in range(N):
                if s>>i&1:arr[s]+=arr[s^(1<<i)]
    vals=[]
    for s in range(N):
        included=[p for p in big if tab[p][s]>0]
        if s==0 and not included:included=[max(big,key=lambda p:tab[p][s])]
        v=tab[1][s]+sum(tab[p][s]for p in included)
        if all_sets:vals.append((v,prod(p for i,p in enumerate(small)if s>>i&1)*prod(included)))
        else:vals.append(v)
    return vals if all_sets else max(vals)
def smooth_max(m,y):
    values=[y.get(i,0) for i in range(m.nb)]
    if m.track=='T0':return abstract_max(m,values)
    if not any(values):return 0
    U=m.n*(m.n+2);buf=[values[0]]*(U+1)
    for d,v in zip(m.D[1:],values[1:]):
        if v:
            for s in range(d,U+1,d):buf[s]+=v
    return max(buf[p] for p in m.prof)
