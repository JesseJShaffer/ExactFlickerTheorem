"""Whole-rail, signed-remainder and face checks against independent constructions."""
from pathlib import Path
from math import comb,gcd,prod
import json
from post import seal
from forecast import ROOT,put

def prime_factors(w):
    factors=[]
    for p in range(2,w+1):
        if p*p>w:break
        if w%p:continue
        factors.append(p);w//=p
        while w%p==0:w//=p
    if w>1:factors.append(w)
    return factors

def crt_product(factors,sets):
    # Construct the whole tuple at once using pairwise CRT idempotents.
    from itertools import product
    m=prod(factors)
    idempotents=[m//p*pow(m//p,-1,p) for p in factors]
    return {sum(e*x for e,x in zip(idempotents,t,strict=True))%m for t in product(*sets)}

def wheel_test():
    out=[]
    for W in (30,34,210,2310,30030):
        primes=prime_factors(W);assert prod(primes)==W
        units=[x for x in range(W)if gcd(x,W)==1]
        sq={x*x%W for x in units}
        from_crt=crt_product(primes,[{a*a%p for a in range(1,p)} for p in primes])
        assert sq==from_crt
        for d in (2,4,6,12,30,210):
            local=[set(range(p))-{0,(-d)%p}for p in primes]
            f37=[1 if d%p==0 else 2 for p in primes]
            assert [p-len(s) for p,s in zip(primes,local,strict=True)]==f37
            lifted=crt_product(primes,local)
            direct={x for x in range(W)if gcd(x*(x+d),W)==1}
            assert lifted==direct and len(lifted)==prod(p-nu for p,nu in zip(primes,f37,strict=True))
            # Check an anchored 2*W-length chiral census and one incomplete tail.
            L=719;U=L+2*W+37
            counts=[sum(gcd(x*(x+d),W)==1 and x%4==c for x in range(L+1,U+1))for c in (1,3)]
            classes=[0,0]
            for r in lifted:
                start=L+1+(r-L-1)%W
                for x in range(start,U+1,W):classes[(x%4)//2]+=1
            assert counts==classes
            out.append(dict(W=W,d=d,head_primes=primes,f37=f37,rail_classes=len(lifted),square_classes=len(sq),chiral_counts=counts))
    assert gcd(17*(17+2),34)==17 and gcd(17*(17+2),2)==1
    return out

def faces():
    data=json.loads((ROOT/'forecasts/F4.json').read_bytes())
    coeff=data['coefficient_table']
    for a in range(13):
        for b in range(13):
            r=a+b
            def bneg(k):return 1 if r==0 else -comb(r-1,k)
            original={'P3':(4-r)*((1-r)*(5-r)+2*a*b)//2,'P5':9*bneg(5)+comb(a,2)*comb(b,2)*(r-5),
                      'P7':16*bneg(7)+comb(a,3)*comb(b,3)*(r-7)}
            for n,v in original.items():
                assert v==sum(c*comb(a,i)*comb(b,j)for i,j,c in coeff[n])
                if r:assert v<=0
    # Degree-5 Triangular normalized numerator denominator is 15.
    r=6;tri=15*sum((-1)**k*comb(r,k)for k in range(4))+14*comb(r,4)-10*comb(r,5)
    clean=9*(-comb(5,5))+comb(3,2)**2
    mutant=9*tri//15+comb(3,2)**2
    assert clean==0 and mutant==9
    return dict(axes=[0,12],nonzero_faces_per_polynomial=168,polynomials=3,
                wrong_base=dict(rank=[3,3],clean=clean,mutant=mutant,rejected=True,bounds_emitted=0))

def missing_tail():
    q,d,z=4096,2,17;ps=prime_factors(2*3*5*7*11*13*17);L=1000000
    count=raw_value=0
    for x in range(L+1,L+q+1):
        a=sum(x%p==0 for p in ps);b=sum((x+d)%p==0 for p in ps);r=a+b
        count+=r==0
        b5=1 if not r else -comb(r-1,5)
        raw_value+=9*b5+comb(a,2)*comb(b,2)*(r-5)
    F4=json.loads((ROOT/'forecasts/F4.json').read_bytes())
    prices=next(r['prices']['P5'] for r in F4['rows']if (r['Q'],r['d'],r['p'])==(q,d,z))
    known,lo,hi,den,baseline,missing=prices;candidate=-(-known//den)
    assert lo<=raw_value<=hi and baseline<=count<candidate and raw_value!=known and missing>0
    return dict(Q=q,d=d,p=z,name='P5',supported_sum=known,actual_omitted=raw_value-known,actual_polynomial=raw_value,
                genuine_enclosure=[lo,hi],mutant_claimed_lower=candidate,actual_zero_rank=count,rejected=True,bounds_emitted=0)

def main():
    seal()
    counts=wheel_test();p,d=7,210;L,Q=1000000,4096
    physical=sum(x%p==0 or (x+d)%p==0 for x in range(L+1,L+Q+1))
    one=(L+Q)//p-L//p
    assert d%p==0 and one==physical and 2*one!=physical
    out=dict(evidence_class='RETROSPECTIVE_CONTROL',wheels=counts,faces=faces(),omitted_tail_mutation=missing_tail(),
        duplicate_root_mutation=dict(p=p,d=d,distinct_classes=1,actual=physical,mutant_count=2*one,rejected=True,bounds_emitted=0),
        wheel_truncation_mutation=dict(W=34,d=2,x=17,missed_head_prime=17,rejected=True,bounds_emitted=0))
    put(ROOT/'receipts/w2_mutations.json',out)
if __name__=='__main__':main()
