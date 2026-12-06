"""Independent square-root prime counts and pure rational clock/price spot checks."""
from functools import cache
from math import isqrt
from analysis_tools import iv,Q,ticks

def pi_count(x):
    """Combinatorial partial sieve on all distinct floor quotients of x."""
    if x<2:return 0
    r=isqrt(x)
    points=sorted(set(range(1,r+1))|{x//j for j in range(1,r+1)},reverse=True)
    table={v:v-1 for v in points}
    for p in range(2,r+1):
        if table[p]==table[p-1]:continue
        prev=table[p-1]
        for v in points:
            if v<p*p:break
            table[v]-=table[v//p]-prev
    return table[x]

@cache
def factors_small(hi):
    return tuple(p for p in range(2,hi+1) if all(p%f for f in range(2,isqrt(p)+1)))

def verify_bank(D,bank,samples):
    a,b=D**2,D**3
    primes=pi_count(b)-pi_count(a)
    high=sum(num-powct for (cell,c),(num,chiral,powct,mom) in bank.items() if cell>=70)
    assert high==primes
    high_powers=[(p,e,p**e) for p in factors_small(isqrt(b)) for e in range(2,b.bit_length()+1) if a<p**e<=b]
    counts={}
    for p,e,n in high_powers:
        j=0 if D%p==0 else (1 if e%2==0 else (1 if pow((-D)%p,(p-1)//2,p)==1 else -1)) if p!=2 else (1 if e%2==0 or D%8 in (1,7) else -1)
        counts[j]=counts.get(j,0)+1
    for c in (-1,0,1):
        assert counts.get(c,0)==sum(z[2] for (cell,chi),z in bank.items() if cell>=70 and chi==c)
    maxy,maxprice=sample_errors(D,samples)
    return {'independent_quotient_pi_difference':primes,'independent_higher_powers':len(high_powers),'independent_phi_samples':len(samples),'sampled_clock_error_upper_ticks':maxy,'sampled_price_error_upper_ticks':maxprice}

def sample_errors(D,samples):
    maxy=maxprice=0
    for n,p,e,cell,c,yi,price in samples:
        assert n==p**e
        val=36*iv.log(n)/iv.log(D)
        exact=iv.log(p)/iv.sqrt(n)
        yerr=ticks(abs(val-iv.mpf(yi)/Q),Q)[1]
        werr=ticks(abs(exact-iv.mpf(price)/Q),Q)[1]
        assert yerr<=512 and werr<=384
        if p>2:
            cc=pow((-D)%p,(p-1)//2,p)
            assert (0 if cc==0 else (1 if cc==1 or e%2==0 else -1))==c
        maxy=max(maxy,yerr);maxprice=max(maxprice,werr)
    return maxy,maxprice
