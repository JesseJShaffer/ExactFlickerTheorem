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

def independent_gamma(receipt):
    """Check directed rows against a separate Gauss–Legendre path and a truncated-power spline."""
    from math import comb, factorial
    from mpmath import mp
    with mp.workdps(44):
        h=mp.log(163)/36
        def kernel(u):
            x=u/h
            if abs(x)>=4:return 0
            value=0
            for derivative,weight in ((4,1/h**3),(2,-1/(2*h)),(0,h/16)):
                pieces=sum((-1)**j*comb(8,j)*(x+4-j)**(7-derivative)
                           for j in range(1+int(mp.floor(x+4))))
                value+=weight*pieces/factorial(7-derivative)
            return value
        for j,c,wide in ((0,0,0),(2,1,0),(9,1,0),(14,0,0),(8,1,1)):
            d=j*h
            def H(u):
                if wide:return 2*kernel(u)+kernel(u-90*h)+kernel(u+90*h)
                return kernel(u)
            def integrand(u):
                if u==0:return 0
                gamma=-2*mp.exp(-(mp.mpf(1)/2+c)*u)/mp.expm1(-2*u)
                return gamma*(H(d)-(H(u+d)+H(u-d))/2)
            cuts=[h*k for k in range(j+5)]
            if wide:cuts.extend(sorted({h*k for s in (90-j,90+j) for k in range(s-4,s+5)}))
            if j<4:cuts.append(mp.inf)
            central=mp.quad(integrand,cuts,method='gauss-legendre')
            ends=receipt['rows'][0]['old_and_new'][wide]['forms'][('zeta','quadratic')[c]]['arch_integral'][j]
            lo,hi=(mp.mpf(v)/receipt['scale'] for v in ends)
            assert lo<=central<=hi
