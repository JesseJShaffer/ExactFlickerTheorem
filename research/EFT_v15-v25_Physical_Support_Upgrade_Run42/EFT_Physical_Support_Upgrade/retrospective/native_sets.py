"""Exact integer physical sets; no destination primality oracle or fixed source table."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt, comb

@lru_cache(maxsize=8)
def primes(n):
    if n<2:return ()
    b=bytearray(b'\1')*(n+1);b[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if b[p]:b[p*p::p]=bytes((n-p*p)//p+1)
    return tuple(p for p in range(2,n+1) if b[p])

def iroot(n,k):
    a,b=0,1<<((n.bit_length()+k-1)//k)
    while b-a>1:
        m=(a+b)//2
        if m**k<=n:a=m
        else:b=m
    return b if b**k<=n else a

def growing_primorial(n):
    lim=2
    while True:
        a=1;head=0
        for p in primes(lim):
            if a*p>n:return a,head,p
            a*=p;head=p
        lim*=2

def wheel_factors(W):
    f=[];v=W
    for p in primes(isqrt(W)):
        if v%p==0:
            f.append(p)
            while v%p==0:v//=p
        if v==1:break
    if v>1:f.append(v)
    return f

def ray(a,b,q,proper=True):
    start=max(a,q*q) if proper else a
    return range(start+(-start)%q,b,q)

def coord(x,A,q):
    t,r=divmod(x,A);u,e=divmod(x,q)
    assert A*t+r==q*u+e==x
    return t,r,u,e

def source_partition(a,b,carrier=None,stop=None):
    C=set(range(a,b)) if carrier is None else set(carrier)
    assert 2<=a<b and all(a<=x<b for x in C)
    N=isqrt(b-1);R=C.copy();owners={};raw=0
    for q in primes(N):
        if stop is not None and q>stop:break
        H=C.intersection(ray(a,b,q));raw+=len(H);O=R&H
        if O:owners[q]=O;R-=O
    assert len(C)==len(R)+sum(map(len,owners.values()))
    return C,R,owners,raw

@lru_cache(maxsize=1)
def factor_shell(N):
    """Using only sources <=N, strip exact head exponents. Residual >1 is
    one prime >N because x<(N+1)^2. No target primality lookup."""
    a=N*N+1;b=(N+1)**2;left=list(range(a,b));head=[[] for _ in left]
    for p in primes(N):
        for x in ray(a,b,p,False):
            j=x-a;e=0
            while left[j]%p==0:e+=1;left[j]//=p
            if e:head[j].append((p,e))
    return a,b,head,left

def rsc(fac):
    R=S=C=1
    for p,e in fac:
        rho=int(e==1);c=int(e>=3 and e%2==1);s=e//2-c
        assert e==rho+2*s+3*c
        R*=p**rho;S*=p**s;C*=p**c
    return R,S,C

def shell_atoms(N,W=1):
    a,b,fs,rs=factor_shell(N);P=set();S=set();M=defaultdict(set);phys={};wheel=wheel_factors(W)
    for i,(fac,u) in enumerate(zip(fs,rs)):
        x=a+i
        if any(x%q==0 for q in wheel):continue
        if u==1:S.add(x)
        elif not fac:P.add(x)
        else:M[x//u].add(x)
        f=fac+([(u,1)] if u>1 else [])
        R,s,c=rsc(f);assert R*s*s*c*c*c==x
        phys[x]=(coord(x,max(1,W),f[0][0]),tuple(f),R,s,c)
    assert len(phys)==len(P)+len(S)+sum(map(len,M.values()))
    return a,b,P,S,M,phys

def smooth_profiles(N,W):
    L=N*N;U=L+2*N;Q=2*N;ps=tuple(p for p in primes(N) if W%p)
    allkeys=set();shellkeys=Counter()
    def visit(m,key,start):
        if m>1:
            allkeys.add(key)
            if L<m<=U:shellkeys[key]+=1
        for i in range(start,len(ps)):
            p=ps[i]
            if m*p>U:break
            pe=p;v=p
            while m*pe<=U:
                if pe<=Q:v=pe
                visit(m*pe,key*v,i+1);pe*=p
    visit(1,1,0)
    return allkeys,shellkeys,sum(shellkeys.values())

def mixed_offer_partition(N,W):
    """All integer cofactor offers; remove smooth support; maximum divisor
    recovers unique mixed multiplier on the non-smooth support."""
    a,b,P,S,M,phys=shell_atoms(N,W);C=set(phys);largest={};raw=0;by_d=Counter()
    for d in range(2,N+1):
        lo=max(N+1,(a+d-1)//d);hi=(b-1)//d
        if lo>hi:continue
        D=C.intersection(d*u for u in range(lo,hi+1))
        if D:by_d[d]=len(D);raw+=len(D)
        for x in D:largest[x]=d
    union=set(largest);mixed=union-S
    assert C-S-union==P
    grouped=defaultdict(set)
    for x in mixed:grouped[largest[x]].add(x)
    assert dict(grouped)==dict(M)
    return dict(N=N,W=W,carrier=len(C),smooth=len(S),mixed=sum(map(len,M.values())),prime=len(P),raw_mixed_offers=raw,distinct_mixed_offers=len(union),smooth_theft=len(union&S),duplicate_mixed_offers=raw-len(union),exact_mixed_slices=sorted((d,len(s))for d,s in M.items()),chiral=[sum(x%4==j for x in P)for j in (1,3)])

def rank_credit(r):return max(0,r-1)
def rank_shadow(r):return r-rank_credit(r)
def bonf(r,d):return 1 if r==0 else (-1)**d*comb(r-1,d)
def joint_g(a,b,d):
    if d==5:return 9*bonf(a+b,5)+comb(a,2)*comb(b,2)*(a+b-5)
    if d==7:return 16*bonf(a+b,7)+comb(a,3)*comb(b,3)*(a+b-7)
    raise ValueError(d)

def partition_mask_bound(cells,known,unknown):
    """Cells disjoint, unknown (allowed support, certified capacity) pairs."""
    seen=set();floor=0;unknown=list(unknown)
    for cell in cells:
        assert not seen&cell;seen|=cell
        live=cell-known;groups=[(live&u,k) for u,k in unknown]
        U=set().union(*(x for x,k in groups)) if groups else set()
        floor+=len(live)-min(len(U),sum(min(len(x),k)for x,k in groups))
    return floor
