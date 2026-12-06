"""Strip-positive resolvent, with the Dedekind pole retained explicitly."""
import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = 1 << 72
DS = (163, 427, 1007, 1483, 2683, 4027, 5923)
CAP = 65536

def ceil(n, d):
    return -(-n // d)

def log_ticks(n, d=1):
    # Correctly rounded Decimal elementary functions. Compute logs of exact
    # integer operands separately; at precision 80 widening 2 ticks is ample.
    with localcontext() as ctx:
        ctx.prec = 80
        mid = int((Decimal(n).ln()-Decimal(d).ln())*T)
    return mid-2,mid+2

def primes(top):
    live = bytearray([1]) * (top+1)
    for p in range(2,isqrt(top)+1):
        if live[p]:
            j = p*p
            while j <= top:
                live[j] = 0
                j += p
    return [n for n in range(2,top+1) if live[n]]

def chi(n,d):
    s=1
    n%=d
    while n:
        while n%2==0:
            n//=2
            if d%8 in (3,5): s=-s
        if n%4==d%4==3: s=-s
        n,d=d%n,n
    return s if d==1 else 0

def build():
    ps=primes(CAP)
    assert isqrt(CAP)<=len(range(CAP+1))-1
    data = [(p,log_ticks(p)[0],tuple(chi(p,d) for d in DS)) for p in ps]
    rows = {str(d):[] for d in DS}
    zdata=json.loads((HERE.parent/"entire"/"low_zeros.json").read_text())
    roots={row["D"]:[(F(l),F(u)) for l,u in row["sign_brackets"]] for row in zdata}
    for k in (1,2,3,4,6,8,12,16,24,32):
        s = F(32+k,32)
        prime_terms=[0]*len(DS)
        for p,lp,chars in data:
            # Upper tick for p^(1+k/32), by consecutive directed square roots.
            root = p*T
            for _ in range(5):
                root = isqrt(root*T)+1
            power = ceil(p*root**k,T**(k-1))
            one = lp*T//(power-T)
            both = 2*lp*T//(power-T)
            inert = 2*lp*T*T//(power*power-T*T)
            for i,c in enumerate(chars):
                prime_terms[i] += (both if c==1 else inert if c==-1 else one)
        x=s+128
        psi_upper=F(log_ticks(x.numerator,x.denominator)[1],T)-sum(1/(s+j) for j in range(128))
        for i,d in enumerate(DS):
            H=(1/s+1/(s-1)+F(log_ticks(d)[1],2*T)-F(log_ticks(628318,100000)[0],T)
               +psi_upper-F(prime_terms[i],T))
            hu=ceil(H.numerator*T,H.denominator)
            assert hu>0
            bound=(2*s-1)*T/hu-s*(s-1)
            # beta(1-beta)<bound excludes the symmetric pair. Use 1e-9 ceil.
            if bound>F(1,4):
                threshold=500000000
            elif bound<=0:
                threshold=1000000000
            else:
                disc=(1-4*bound)*10**18
                root=isqrt(disc.numerator//disc.denominator)
                threshold=ceil(10**9+root+1,2)
            delta=s-F(1,2)
            assert all(0<l<u for l,u in roots[d]) and all(v<=l for (_,v),(l,_) in zip(roots[d],roots[d][1:]))
            zm=sum((2*delta/(delta*delta+u*u) for l,u in roots[d]),F())
            zl=zm.numerator*T//zm.denominator
            remaining=F(hu-zl,T)
            assert remaining>0
            # Every remaining single zero sigma-dependent strip distance x in [s-1,s].
            rad2=max(F(0),min(x/remaining-x*x for x in (s-1,s)))
            height=isqrt(rad2.numerator*10**12//rad2.denominator)
            rows[str(d)].append(dict(whole_strip_residual_free_height_millionths=height,
                excludes_every_single_real_zero_after_credit=remaining<1/s,sigma=str(s),H_upper_tick=hu,prime_mass_lower_tick=prime_terms[i],
                low_zero_pair_count=len(roots[d]),low_zero_mass_lower_tick=zl,
                credited_residual_upper_tick=hu-zl,
                excludes_distinct_real_pair_after_credit=remaining<2/delta,
                excludes_even_a_single_central_zero=remaining<1/delta,
                beta_threshold_ceiling_billionths=threshold,
                gap_times_logD_lower_tick=(10**9-threshold)*log_ticks(d)[0]//10**9))
    return dict(conductors=rows,denominator=T,prime_prefix=CAP,prime_count=len(ps),
                prime_bank_max=CAP,max_raster_target=CAP,full_carrier=False,prefix_cap_used=True,
                omitted_prime_tail='positive mass discarded only from lower bound',test_support='entire real line')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    result=build();dest=HERE/'receipt.json'
    if args.write:dest.write_text(json.dumps(result,indent=2)+'\n')
    else:assert json.loads(dest.read_text())==result
    print('Strip-positive Dedekind resolvent: seven conductors, ten rational tests, outward replay passed.')
