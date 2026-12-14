"""Exact-rational coset supply and optimal allocation in the finite capacity model."""
from fractions import Fraction as F
from math import isqrt,prod,gcd,comb
from pathlib import Path
from functools import lru_cache
import argparse
import json

HERE=Path(__file__).resolve().parent
E=F(6573568213,31250000000000)
HEADS={6:3,30:5,210:7,2310:11}
B=43
SIEVE=10001

def isprime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def millionths(x):
    return (x.numerator*10**6)//x.denominator

def round_up_ratio(x,scale):
    return F(-(-x.numerator*scale//x.denominator),scale)

def product(values):
    return prod(values,start=F(1))

def parameters(h):
    w=2*h
    assert 0<w<1 and w*(1-E)>2*E*(1-w)
    mean=((1+E)*(1-w)*(w-E)-4*E*w*(1-E))/h
    supply=4*(1-w+E*(3+w))
    return mean,supply

PRIMES=tuple(p for p in range(3,B+1,2) if isprime(p))
CB=product(1-F(1,(p-1)**2) for p in PRIMES)
# Beyond the last (odd) B, bound 1-prod(1-u) by sum u. For the infinite
# tail use the integral for 1/(2k)^2 after the final k=(SIEVE-1)/2.
TAIL_ERROR=round_up_ratio(sum((F(1,(p-1)**2) for p in range(B+2,SIEVE+1,2)
                              if isprime(p)),F(1,2*(SIEVE-1))),10**10)

def sqrt_up(x,scale=10**18):
    return F(isqrt(x.numerator*scale**2//x.denominator)+1,scale)

@lru_cache(None)
def excess(alpha):
    if alpha==0:return TAIL_ERROR,0
    # Evaluate the normalized tail from B to SIEVE in outward fixed-point
    # integer products. Normalized local factors are p(p-2)/(p-1)^2 when
    # p does not divide M, and p/(p-1) when it does.
    lo,hi=centered()
    Q=10**52
    candidates=[]
    for r in (2,4,6,8,10,12):
        upper=sum(comb(r,i)*((-1)**(r-i))*(hi[i] if (r-i)%2==0 else lo[i])
                  for i in range(r+1))
        assert upper>=0
        candidates.append((F(upper,Q)*F((r-1)**(r-1),r**r)/alpha**(r-1),r))
    # A two-moment one-sided bound is often sharper near the center.
    variance=F(hi[2],Q)-1
    candidates.append(((sqrt_up(variance+alpha**2)-alpha)/2,'variance'))
    best,method=min(candidates,key=lambda x:x[0])
    # For p>SIEVE the variance is prod(1+1/(p-1)^3)-1. Bound by
    # s/(1-s) using the integral over all odd integers, s<=1/[4(SIEVE-1)^2].
    tail_var=F(1,4*(SIEVE-1)**2-1)
    return min(TAIL_ERROR, round_up_ratio(best+sqrt_up(tail_var)/2,10**12)),method

@lru_cache(None)
def centered():
    precision=10**52;low=[precision]*13;high=low.copy()
    for p in range(B+2,SIEVE+1,2):
        if not isprime(p):continue
        a=p*(p-2);b=p*(p-1);v=(p-1)**2
        for k in range(2,13):
            m=(p-1)*a**k+b**k;d=p*v**k
            low[k]=low[k]*m//d
            high[k]=-(-high[k]*m//d)
    return low,high

ALPHAS=tuple(F(i,1000) for i in (0,5,10,15,20,25,30,40))

def groups(primes,shape):
    # M prime factors have CRT probabilities 1/p. Conditional on a pinned
    # upper prime and a lower reduced prime residue, these are 1/(p-1).
    rows=[(1,F(1),F(1))]
    for p in primes:
        divisor=F(1,p if shape=='midpoint' else p-1)
        rows=[(d,prob*(1-divisor),a) for d,prob,a in rows]+[
              (d*p,prob*divisor,a*F(p-1,p-2)) for d,prob,a in rows]
    return rows

SUPPORT=sorted(groups(PRIMES,'midpoint'),key=lambda row:row[2],reverse=True)
assert sum(x[1] for x in SUPPORT)==1 and sum(x[1]*x[2] for x in SUPPORT)*CB==1

@lru_cache(None)
def type_data(head):
    primes=tuple(p for p in PRIMES if p<=head)
    mid=groups(primes,'midpoint')
    pin=groups(primes,'pin')
    return {d:(u,v) for (d,u,_),(j,v,_) in zip(mid,pin,strict=True) if j==d},prod(primes)

def allocate(mean,supply,tau,W,optimistic,alpha=F(0),use_pin=True):
    # In the lower certificate allow the entire discarded positive tail
    # for free, then optimally fill benefit slots. In the model construction,
    # fill fractions within each finite atom independently of its remaining tail.
    heads=HEADS[W] if W!=1 else 1
    weight,rad=type_data(heads)
    c=16*CB*(1+alpha if optimistic else 1)
    spill=excess(alpha)[0] if optimistic else F(0)
    rooms={}
    base=F(0)
    for d,(delta,nu) in weight.items():
        U=supply*nu if use_pin else 100*nu
        free=min(U,tau*delta+16*nu*spill)
        rooms[d]=U-free
        base+=free
    wanted=mean-base
    if wanted<=0:return F(0)
    filled=F(0)
    for d,prob,a in SUPPORT:
        k=gcd(d,rad)
        benefit=c*a-tau
        assert benefit>0
        if rooms[k]<=0:continue
        add=min(rooms[k],prob*benefit,wanted)
        filled+=add/benefit
        rooms[k]-=add
        wanted-=add
        if wanted==0:return filled
    raise ArithmeticError('Capacity ledger cannot supply requested budget')

def row(h,tau0,W,bracket=True,pin=None):
    if pin is None:
        mu,supply=parameters(h)
        tau=tau0*(1+h)
    else:
        d=pin;w=2*h
        assert 0<d<=1-w and w*(1-E)>2*E*d
        mu=((1+E)*d*(w*(1-E)-E*d)-4*E*w*(1-E))/(h*d)
        supply=4*(d+E*(4-d))/d
        tau=tau0*(1+h)/d
    low,alpha=max((allocate(mu,supply,tau,W,True,a),a) for a in ALPHAS)
    upp=allocate(mu,supply,tau,W,False) if bracket else None
    assert upp is None or low<=upp
    # round down strictly when extracting an eventual density
    lo=-(-low.numerator*10**6//low.denominator)-1
    hi=None if upp is None else -(-upp.numerator*10**6//upp.denominator)
    return dict(h=str(h),threshold=str(tau0),W=W,pin_width=None if pin is None else str(pin),lower_millionths=lo,
                model_upper_millionths=hi,tail_allowance=str(alpha),tail_moment_method=excess(alpha)[1],mean_lower=str(mu),pinned_cap_sum=str(supply))

def build():
    # Grid maximization is reported as such; the continuum mean has its
    # unique stationary point at h=sqrt(e)/2.
    hs=[F(1,2000),F(1,1000),F(1,500),F(1,250),F(6,1000),F(7,1000),
        F(72,10000),F(74,10000),F(8,1000),F(9,1000),F(1,100),F(15,1000),F(2,100),F(5,100)]
    rows=[]
    for h in hs:
        for tau in [F(7,10),F(0)]:
            for W in (6,30,210,2310) if h==F(1,2000) else (2310,):
                rows.append(row(h,tau,W))
    best=[max([v for v in rows if v['threshold']==str(t)],key=lambda v:v['lower_millionths']) for t in (F(7,10),F(0))]
    hs0=F(1,2000)
    mu,U=parameters(hs0)
    base=[]
    for tau0 in (F(7,10),F(0)):
        fl=max(allocate(mu,U,tau0*(1+hs0),1,True,a,use_pin=False) for a in ALPHAS)
        base.append(dict(threshold=str(tau0),no_pinned_type_budget_lower_millionths=millionths(fl)))
    tailmom={}
    for W,y in HEADS.items():
        # Positive tail moments, outward products with an elementary infinite tail.
        r=15;den=10**20;x=den
        for p in range(y+2,SIEVE+1,2):
            if not isprime(p):continue
            a=p*(p-2)**r; b=(p-1)*(p-2)**r+(p-1)**r
            x=-(-x*b//a)
        moment=F(x,den)*F(SIEVE,SIEVE-r)
        tailmom[str(W)]=str(round_up_ratio(moment,10**6))
    # At c0=0 the same construction is feasible at all widths by scaling
    # the per-type supplies: mu(h)<=mu_ceiling and supply(h)>=2mu(h).
    scale=10**10
    sqrt_e_lower=F(isqrt(E.numerator*scale**2//E.denominator),scale)
    mu_ceiling=2*(1-2*E+5*E**2)-4*(1+E)*sqrt_e_lower
    f=allocate(mu_ceiling,2*mu_ceiling,F(0),2310,False)
    # The full physical length of the lower Selberg interval is dX at each
    # M, for an upper arm in ((2-d)X,2X]. This permits a genuinely narrower
    # pin before the first-moment operation, at the same midpoint width.
    slice_rows=[]
    test_widths=(hs0,F(7,1000),F(1,25),F(1,10),F(1,6),F(1,5),F(1,4))
    for h in test_widths:
        ds={1-2*h}
        ds.update(d for d in (F(1,25),F(63,1000),F(2,25),F(1,10),F(1,5),F(2,5),F(3,5),F(2,3),F(4,5)) if d<=1-2*h)
        for d in sorted(ds):
            slice_rows.append(row(h,F(0),2310,pin=d))
        slice_rows.append(row(h,F(7,10),2310,pin=1-2*h))
    def select(t,at_width):
        return max((v for v in slice_rows if v['threshold']==str(t) and
                    (at_width is None or v['h']==str(at_width))),key=lambda v:v['lower_millionths'])
    selected=[select(t,width) for t in (F(0),F(7,10)) for width in (hs0,None)]
    uniform=allocate(F(2),F(4),F(0),2310,False)
    return dict(full_carrier=True,prefix_cap_used=False,finite_Euler_split=B,
                optimized_model_upper_zero_millionths=-(-f.numerator*10**6//f.denominator),
                mu_ceiling=str(mu_ceiling),physical_pin_selected=selected,physical_pin_grid=slice_rows,
                uniform_pin_model_upper_zero_millionths=-(-uniform.numerator*10**6//uniform.denominator),
                rigorous_tail_deficit_upper=str(TAIL_ERROR),old_factorial_bank_e=str(E),
                residue_tail_15th_moment_upper=tailmom,rows=rows,best_on_h_grid=best,
                no_pinned_type_budget=base,model_ceiling_c0_downarrow_zero='1/8',
                mean_formula='-4(1+e)h+2(1-2e+5e^2)-e(1+e)/h')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');args=ap.parse_args()
    result=build();path=HERE/'receipt.json'
    if args.write:path.write_text(json.dumps(result,indent=2)+'\n')
    elif result!=json.loads(path.read_text()):raise ValueError('density receipt mismatch')
    print('Certified stratified rational density, anti-concentration caps and extremal-model brackets.',flush=True)
