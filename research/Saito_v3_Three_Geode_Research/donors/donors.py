"""Fourth-root counts on the physical V13 reflected row and shared three-frame carrier."""
from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

from crt_sets import ClearSet, Progression, Stats, is_prime, next_owners, prime_basis, reflected_clock

HERE = Path(__file__).resolve().parent
FROZEN = (2097153, 2097154, 111546646, 111546648)
R36_REFERENCE = Fraction(6858365440, 10**10)

def fraction(x):
    return [x.numerator, x.denominator]

def domain(m, ell):
    if ell <= 3 or ell <= isqrt(m-1) or not is_prime(ell):
        raise ValueError("Expected a prime eligible upper owner greater than 3.")
    return max(ell,m//ell+1), (2*m-3)//ell

def intersect_clock(ap, e, ell, p):
    clock = reflected_clock(e,ell,p)
    if clock is None:
        return None
    return ap if clock[0] == 1 else ap.restrict(p,clock[1])

def mixed_set(frames, cutoffs, ell, upper, basis):
    heads = []
    for p in basis:
        blocked = {0} if p <= upper else set()
        for m, cutoff in zip(frames,cutoffs):
            if p <= cutoff:
                clock = reflected_clock(2*m,ell,p)
                if clock == (1,0):
                    return ClearSet([(2,(0,1))],Stats())
                if clock:
                    blocked.add(clock[1])
        if blocked:
            heads.append((p,tuple(sorted(blocked))))
    return ClearSet(heads,Stats())

def joint_prime(frames, active, ell, a, b, basis):
    """k prime; endpoints active are prime and 6-clear, others are 6-clear."""
    if b < a:
        return 0
    cuts = [max(3,isqrt(m-1)) if i in active else 3 for i,m in enumerate(frames)]
    end = min([b]+[(2*m-c-1)//ell for m,c in zip(frames,cuts)])
    end = max(a-1,end)
    base = mixed_set(frames,cuts,ell,isqrt(b),basis).cardinality(Progression(a,1,end))
    # For eligible ell the possible prime-seed correction occupies at most one address.
    if b-end > 1:
        raise ArithmeticError("Unexpected prime-seed edge width.")
    if end < b:
        xs = [2*m-ell*b for m in frames]
        base += int(is_prime(b) and all(gcd(x,6)==1 for x in xs)
                    and all(is_prime(xs[i]) for i in active))
    return base

def projected_pairs(m, ell, a, b, z, basis):
    """Join a pair p<q on the true phase by solving p*q*t=2m (mod ell)."""
    e = 2*m
    top = e-ell*a
    bottom = e-ell*b
    large = [p for p in basis if p>z]
    squares = pairs = 0
    for i,p in enumerate(large):
        if p*p*(z+1)>top:
            break
        for q in large[i+1:]:
            if q*q>top or p*q*(z+1)>top:
                break
            t = e*pow(p*q,-1,ell) % ell
            if t <= z:
                continue
            x = p*q*t
            if not max(bottom,q*q) <= x <= top:
                continue
            if is_prime(t) and is_prime((e-x)//ell):
                pairs += 1
                squares += int(t==p or t==q)
    return pairs,squares

@lru_cache(maxsize=None)
def evaluate(m, ell, clipped=None):
    a,b = domain(m,ell)
    if clipped:
        a,b = max(a,clipped[0]),min(b,clipped[1])
    if b<a:
        return {'M':m,'ell':ell,'clip':[a,b],'P':0,'donor6':0,'M0':0,'M1':0,'M2':0,
                'Qsq':0,'W':0,'Obs':0,'seeds':0,'x3':0}
    e = 2*m
    z = isqrt(isqrt(m-1))
    upper = isqrt(b)
    if a<=upper:
        raise ValueError("Small-cofactor seed not covered by this row.")
    basis = prime_basis(max(3,isqrt(m-1),upper))
    ap = Progression(a,1,b)
    P = mixed_set((),(),ell,upper,basis).cardinality(ap)
    donor = mixed_set([m],[3],ell,upper,basis).cardinality(ap)
    head = mixed_set([m],[max(3,z)],ell,upper,basis)
    seeds = sum(int(a<=(e-p)//ell<=b and (e-p)%ell==0 and is_prime((e-p)//ell))
                for p in basis if 3<p<=z)
    m0 = head.cardinality(ap)+seeds
    m1 = 0
    for p in basis:
        end = min(b,(e-p*p)//ell)
        if end < a:
            break
        if p > max(3,z):
            m1 += head.cardinality(intersect_clock(Progression(a,1,end),e,ell,p))
    m2,qsq = projected_pairs(m,ell,a,b,max(3,z),basis)
    three_w = 3*(m0-m1)+2*m2+qsq
    assert three_w%3 == 0
    w = three_w//3
    qfree_floor = m0-m1+(2*m2+2)//3
    x3 = int((e-3)%ell==0 and a<=(e-3)//ell<=b and is_prime((e-3)//ell))
    # R36 high-end comparison on the identical addresses: x is prime > sqrt(E).
    upper_cap = min(b,(e-isqrt(e)-1)//ell)
    r36_n = joint_prime([m],(0,),ell,a,upper_cap,basis)
    balanced = joint_prime([m],(0,),ell,max(ell+1,a),min(upper_cap,isqrt(e)),basis)
    r36_y = isqrt(isqrt(e-1))+1
    while not is_prime(r36_y):
        r36_y += 1
    assert ell > r36_y and ell <= isqrt(e)
    r36_h = r36_n + balanced
    qs_top = e-ell*a
    ps = [p for p in basis if p>z and p*p*(z+1)<=qs_top]
    p_sq_cap = sum((b-a)//(p*p)+1 for p in ps)
    assert 0 <= qsq <= p_sq_cap and 0 <= qfree_floor <= w <= donor <= P
    # Independent literal oracle, restricted to the benchmark, checks both legs by trial division.
    prime_cofactors = [k for k in range(a,b+1) if is_prime(k)]
    exact_w = sum(is_prime(e-ell*k) for k in prime_cofactors if gcd(e-ell*k,6)==1)
    assert (len(prime_cofactors),exact_w)==(P,w)
    oracle = [0, 0, 0, 0]
    for k in prime_cofactors:
        x = e-ell*k
        if gcd(x,6) != 1:
            continue
        factors = []
        value = x
        for p in basis:
            if p*p > value:
                break
            while value%p == 0:
                factors.append(p)
                value //= p
        if value > 1:
            factors.append(value)
        if len(factors) > 1 and min(factors) <= z:
            continue
        proper = sum(p*p <= x for p in set(factors))
        oracle[0] += 1
        oracle[1] += proper
        oracle[2] += proper*(proper-1)//2
        oracle[3] += int(len(factors)==3 and len(set(factors))==2)
    assert oracle == [m0,m1,m2,qsq]
    return dict(M=m,ell=ell,phase=m%3,clip=[a,b],z=z,P=P,donor6=donor,
                M0=m0,M1=m1,M2=m2,Qsq=qsq,W=w,Obs=donor-w,seeds=seeds,
                x3=x3,Qsq_progression_cap=p_sq_cap,Qfree_lower=qfree_floor,
                P_relative_Qsq=fraction(Fraction(qsq,P)) if P else None,
                reflected_first_moment_over_carrier=fraction(Fraction(m1,m0)) if m0 else None,
                R36_slice_Ny=r36_n,R36_slice_H=r36_h,
                R36_slice_H_over_Ny=fraction(Fraction(r36_h,r36_n)) if r36_n else None,
                R36_slice_gap_from_dyadic=fraction(Fraction(r36_h,r36_n)-R36_REFERENCE) if r36_n else None)

def obstruction_intersection(m,n,ell,a,b,basis):
    frames=[m,n]
    return (joint_prime(frames,(),ell,a,b,basis)-
            joint_prime(frames,(0,),ell,a,b,basis)-
            joint_prime(frames,(1,),ell,a,b,basis)+
            joint_prime(frames,(0,1),ell,a,b,basis))

def triple(m,ell):
    frames = (m,m+1,m+2)
    windows = [domain(n,ell) for n in frames]
    a,b=max(t[0] for t in windows),min(t[1] for t in windows)
    if b<a:
        raise ValueError("Test triple has no shared interval.")
    rows = [evaluate(n,ell,(a,b)) for n in frames]
    base = prime_basis(max(isqrt(m+1),isqrt(b),3))
    inters = [obstruction_intersection(frames[i],frames[j],ell,a,b,base) for i,j in combinations(range(3),2)]
    both_o = sum(inters)
    n = rows[0]['P']
    assert all(t['P']==n for t in rows)
    assert sum(t['donor6'] for t in rows)==2*n
    full = sum(evaluate(j,ell)['W'] for j in frames)
    total = sum(t['W'] for t in rows)
    both_p = sum(joint_prime([frames[i],frames[j]],(0,1),ell,a,b,base)
                 for i,j in combinations(range(3),2))
    assert total == n-both_o+both_p and n>=both_o and full>=total
    return dict(M=m,ell=ell,interval=[a,b],P=n,donors=[t['donor6'] for t in rows],
                Obs=[t['Obs'] for t in rows],W=[t['W'] for t in rows],
                double_obstructed_by_pair=inters,both_prime=both_p,common_bound=n-both_o,
                common_total=total,exterior_surplus=full-total,full_total=full,
                full_Qfree_lower=sum(evaluate(j,ell)['Qfree_lower'] for j in frames))

def data():
    historical = [evaluate(m,ell) for m in FROZEN for ell in next_owners(m,3)]
    assert sum(t['Obs'] for t in historical)==4760
    extended = [evaluate(1000000007,next_owners(1000000007,1)[0])]
    assert extended[0]['ell']==31627 and extended[0]['Obs']==1285
    three = [triple(m,ell) for m in (2097153,111546646,1000000006)
             for ell in next_owners(m,1 if m==1000000006 else 3)]
    singular_ell = 101
    singular = evaluate(singular_ell*singular_ell,singular_ell)
    assert singular['W']==0 and singular['donor6']>0
    anchor_singular = evaluate(19*18,19)
    assert anchor_singular['W']==0 and anchor_singular['P']==anchor_singular['donor6']>0
    thin_many = triple(3319,73)
    assert thin_many['P']==4 and thin_many['full_total']==0
    seed_boundary = evaluate(19,5)
    assert seed_boundary['x3']==1 and seed_boundary['W']==1
    thin_ell = 127
    thin = triple((thin_ell*thin_ell+115)//2,thin_ell)
    assert thin['P']==1 and thin['full_total']==0
    return dict(schema='v3-reflected-rows.1',historical=historical,extended=extended,
                additional_anchor=evaluate(1000000008,next_owners(1000000008,1)[0]),
                three_frames=three,wide_singular_example=singular,anchor_singular_example=anchor_singular,
                thin_primitive_example=thin,multi_address_primitive_example=thin_many,
                boundary_prime_three=seed_boundary)

if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    encoded=json.dumps(data(),indent=2)+'\n'
    path=HERE/'donors.json'
    if args.write:
        path.write_text(encoded)
    else:
        assert path.read_text()==encoded
        print('Goldbach fourth-root rows, shared triple frames, and counterexamples: PASS')
