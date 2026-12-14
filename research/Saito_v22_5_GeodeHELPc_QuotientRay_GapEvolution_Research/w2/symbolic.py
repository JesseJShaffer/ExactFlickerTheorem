"""Query a single physical tile using head-face moment sums and local source prefixes."""
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, prod

HEADS=(19,23,29,31)
WIDTH=64

@lru_cache(None)
def primes(n):
    flags=bytearray([1])*(n+1);flags[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if flags[p]:flags[p*p::p]=bytes((n-p*p)//p+1)
    return tuple(i for i in range(2,n+1) if flags[i])

def geode(d,r):
    if not r:return d*(d+1)//2
    return (-1)**d*(comb(r-1,d-2) if r-1>=d-2 else 0)*(r-d)*(r-d-1)//2

def moment_poly(d):
    t=d*(d+1)//2
    return [t*(-1)**j if j<=d-2 else (t-1)*(-1)**j if j==d-1 else (d-1)*d//2*(-1)**d for j in range(d+1)]

@lru_cache(None)
def faces(z,A):
    heads=tuple(p for p in primes(z) if A%p)
    return tuple(tuple(prod(C) for C in combinations(heads,i)) for i in range(len(heads)+1))

@lru_cache(None)
def mask(A):
    residues=tuple(r for r in range(A) if gcd(r,A)==1)
    counts=[0]
    for i in range(A):counts.append(counts[-1]+(i in residues))
    return residues,tuple(counts)

def count_masked(left,right,A):
    if right<left:return 0
    residues,counts=mask(A)
    periods,rem=divmod(right-left+1,A)
    r=left%A
    # Start complete periods at the actual first admissible coordinate.
    n=periods*len(residues)
    if r+rem<=A:return n+counts[r+rem]-counts[r]
    return n+len(residues)-counts[r]+counts[(r+rem)%A]

def power_sum(c,step,h,degree):
    row=[(c+step*j)**degree for j in range(degree+1)];s=0
    for j in range(degree+1):
        s+=row[0]*comb(h,j+1);row=[b-a for a,b in zip(row,row[1:])]
    return s

def weighted_face(a,b,P,A,e):
    left=(a+P-1)//P;right=b//P
    if right<left:return 0
    if not e:return count_masked(left,right,A)
    residues,_=mask(A);s=0
    for r in residues:
        c=left+(r-left)%A
        if c<=right:s+=power_sum(P*c,P*A,(right-c)//A+1,e)
    return s

def moments(a,b,z,A):
    return [sum(weighted_face(a,b,P,A,0) for P in group if P<=b) for group in faces(z,A)]

def tri(m,d):
    return sum(u*v for u,v in zip(m,moment_poly(d)))

def shifted(m,j,d):
    # Binom(r,j) Binom(r-j,t) = Binom(j+t,j) Binom(r,j+t).
    return sum(c*comb(j+t,j)*m[j+t] for t,c in enumerate(moment_poly(d)) if j+t<len(m))

def debit(lo,z):
    hi=lo+WIDTH-1;upto=isqrt(hi);rank_clear=raw4=raw6=anch4=anch6=anch_g3=0
    charged=0;sample=[];last=None
    for q in primes(upto):
        if q<=z:continue
        a=max(q,(lo+q-1)//q);b=hi//q
        if b<a:continue
        charged+=1
        m=moments(a,b,z,1);am=moments(a,b,z,210)
        direct=sum((-1)**j*v for j,v in enumerate(m))
        rank_clear+=direct;raw4+=tri(m,4)//10;raw6+=tri(m,6)//21
        anch4+=tri(am,4)//10;anch6+=tri(am,6)//21
        # Degree-nine shifted minorants are exact on the residual support <=7.
        members=[shifted(am,j,9)//45 for j in range(1,len(am))]
        fitted=am[0]-sum(members)
        assert direct==tri(am,6)//21==fitted
        anch_g3+=fitted
        if last is None or b>a:last=(q,a,b)
        if len(sample)<2:sample.append([q,lo//210,lo%210,lo//q,lo%q,hi//210,hi%210,hi//q,hi%q,a,b])
    return dict(lo=lo,hi=hi,z=z,source_primes_through=upto,nonempty_source_slices=charged,
        exact=rank_clear,U4=raw4,U6=raw6,anchored_U4=anch4,anchored_U6=anch6,anchored_shift_lift=anch_g3,
        carrier_examples=sample)

def direct(lo,z): # Audit-only target traversal; its values never enter debit().
    truth=[0]*6;A=210
    for q in primes(isqrt(lo+63)):
        if q<=z:continue
        tick=[0]*6
        for k in range(max(q,(lo+q-1)//q),(lo+63)//q+1):
            r=sum(k%p==0 for p in primes(z));h=sum(k%p==0 for p in primes(z) if A%p)
            tick[0]+=int(r==0);tick[1]+=geode(4,r);tick[2]+=geode(6,r)
            if gcd(k,A)==1:
                tick[3]+=geode(4,h);tick[4]+=geode(6,h)
                tick[5]+=int(h==0)
        for i,d in enumerate([1,10,21,10,21,1]):truth[i]+=tick[i]//d
    return truth

def oracle():
    fields=['exact','U4','U6','anchored_U4','anchored_U6','anchored_shift_lift']
    coordinates=set()
    for z in HEADS:
        for e in (20,24,26,28):
            h=1<<e
            coordinates.update((s,z) for s in (h-64,((h//3)//32)*32,((h//5)//32)*32))
    rank8=223092870
    first6=prod([11,13,17,19,23,29,31])
    for r,z in [(rank8,19),(first6,29),(10**10+64,31)]:
        coordinates.update([(r//32*32,z),(r//32*32-32,z)])
    rows=[]
    for l,z in sorted(coordinates):
        row=debit(l,z)
        assert [row[k] for k in fields]==direct(l,z)
        rows.append(row)
    # Positive-degree Faulhaber/finite differences checked independently of the
    # degree-zero D(T) cardinal sums, including multi-period masked windows.
    checks=0
    for a,b,P in [(539,9724,13),(2003,80210,17),(7,2469,1)]:
        for A in [1,30,210]:
            for d in range(7):
                truth=sum(k**d for k in range(a,b+1) if k%P==0 and gcd(k,A)==1)
                assert weighted_face(a,b,P,A,d)==truth
                checks+=1
    return dict(queries=rows,weighted_face_faulhaber_checks=checks,large_height=10**10+127,
        unmasked_rank8_onset=rank8,anchored_U4_first_possible_rank6_onset=first6)
