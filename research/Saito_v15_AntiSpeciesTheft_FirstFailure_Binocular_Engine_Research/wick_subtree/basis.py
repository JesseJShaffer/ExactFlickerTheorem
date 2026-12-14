"""Exact supported-divisor moments and physical shell windows."""
from fractions import Fraction
from math import prod
from functools import cache
from geometry import Piece,mass,pieces,primes_to,supported,rosser

def blocks(n,form,M,R):
    if form in ('W0','W1'):return pieces(n,form),()
    if form=='tri_centered':
        return (Piece(1,n,(0,1),0),Piece(n+1,2*n,(0,1),2*n+1,-1)),()
    span=(n+M)**2-n*n
    core=tuple(Piece((n+j)**2-n*n+1,(n+j+1)**2-n*n-1,(R**5,),0) for j in range(M))
    poly=(0,0,0,10*R*R,-15*R,6)
    wings=(Piece(1-R,0,poly,-R),Piece(span,span+R-1,poly,span+R,-1))
    return wings[:1]+core+wings[1:],wings

def divisors(fs):
    ds=[1]
    for p in fs:ds.extend([u*p for u in ds])
    return ds

@cache
def structure(n):
    ps=primes_to(n);Q=2*n;P=prod(ps)
    fs=dict(supported(ps,Q))
    div={d:divisors(g) for d,g in fs.items()}
    sgn={d:(-1)**len(g) for d,g in fs.items()}
    ratio={d:P//d for d in fs}
    groups={p:[] for p in ps}
    for d,g in fs.items():
        if g:groups[g[-1]].append(d)
    return ps,P,fs,div,sgn,ratio,groups

class Case:
    def __init__(self,n,name,M=1,R=0):
        self.n=n;self.Q=2*n;self.name=name;self.M=M;self.R=R
        self.blocks,self.wings=blocks(n,name,M,R)
        self.ps,self.P,self.fs,self.div,self.sgn,self.ratio,self.groups=structure(n)
        self.W=mass(n,self.blocks)
        self.hit={d:mass(n,self.blocks,d) for d in self.fs}
        self.v={t:sum(self.sgn[t//u]*u*self.hit[u] for u in ds) for t,ds in self.div.items()}
        self.av={t:abs(v) for t,v in self.v.items()};self.av[1]=0
        self.raw={d:abs(d*h-self.W) for d,h in self.hit.items()}
        self.debits={}
        small=1;used=[]
        for p in self.ps:
            if self.wings and small*p<=self.Q and (not used or p==self.ps[len(used)]):
                used.append(p);small*=p
            # Every wing progression in this restricted exact upper stays below Q.
            if p in used:
                debit=sum(self.sgn[d]*mass(n,self.wings,d) for d in self.div[small])
            self.debits[p]=debit if self.wings else 0
        self.wing_wheel=used
        self.peak={'W0':1,'W1':n*n,'tri_centered':n,'quintic_chain':R**5}[name]

def all_cases():
    for n in (128,256,512,1024,2048,4096,8192):
        for f in ('W0','W1','tri_centered'):yield n,f,1,0
        for M in (2,4):
            for R in (n//8,n//4,n//2):yield n,'quintic_chain',M,R
