#!/usr/bin/env python3
"""R022 source-independent cofactor high-hit CRT ledger.
Certificate source is R021's published C2; corrections use *upper semiprime*
prime-factor progressions, never known Goldbach witness status.
"""
from __future__ import annotations
import csv,json,math,bisect,sys
from itertools import combinations
from pathlib import Path
W=Path('/mnt/data/r022_work')
R021=Path('/mnt/data/r021_work/R021_Phase_Depth_Certificate_Grid.csv')

def root3(n):
    z=2
    while (z+1)**3<=n:z+=1
    return z

def prime_sieve(N):
    bits=bytearray(b'\x01')*(N+1)
    bits[0:2]=b'\x00\x00'
    for p in range(2,math.isqrt(N)+1):
        if bits[p]:bits[p*p:N+1:p]=b'\x00'*(((N-p*p)//p)+1)
    return bits,[p for p in range(2,N+1) if bits[p]]

def rough_factor_pairs(E,z,primes):
    M=E//2
    for p in primes:
        if p<=z:continue
        if p*p>E-3:break
        lo=max(p,(M+p-1)//p)
        hi=(E-3)//p
        i=bisect.bisect_left(primes,lo)
        while i<len(primes) and primes[i]<=hi:
            yield p,primes[i];i+=1

def semiprime_upper(E,z,primes,active,source_bound=None):
    """Actual restricted credit comes from primality of *two upper factors* p,q.
    For upper semiprime b, all fivefold hits occur on LOWER COMPLEMENT x=E-pq;
    no test whether that complementary x is prime enters the credit.
    """
    B5=0;err=0;restricted_err=0;restricted_B5=0;count_pairs=0
    histogram={};five_cofactor=[]
    for p,q in rough_factor_pairs(E,z,primes):
        b=p*q;x=E-b
        m=sum(x%r==0 for r in active)
        B5+=math.comb(m,5) if m>=5 else 0
        val=math.comb(m-1,4) if m>=5 else 0
        err+=val
        if source_bound is not None and p<=source_bound:
            restricted_err+=val
            restricted_B5+=math.comb(m,5) if m>=5 else 0
        count_pairs+=1;histogram[m]=histogram.get(m,0)+1
        if val and len(five_cofactor)<8:five_cofactor.append(dict(p=p,q=q,b=b,lower_complement=x,m=m,credit=val))
    return dict(B5=B5,cofactor_loss=err,restricted_credit=restricted_err,restricted_B5=restricted_B5,
                semiprimes=count_pairs,histogram=histogram,examples=five_cofactor)

def q_progression(E,p,d):
    """Exact odd q candidates satisfying d | E-pq, q within physical proper
    semiprime interval and p<=q. All active factors d odd and p>z so gcd(p,d)=1.
    """
    M=E//2
    lo=max(p,(M+p-1)//p)
    hi=(E-3)//p
    if hi<lo:return (0,None,None)
    q0=(E*pow(p,-1,d))%d
    if q0%2==0:q0+=d
    step=2*d
    first=q0+step*((lo-q0+step-1)//step)
    if first>hi:return (0,None,None)
    return ((hi-first)//step+1,first,step)

def envelope(E,z,primes,active,wheel=(3,5,7)):
    M=E//2
    products=[]
    for L in combinations(active,5):
        d=math.prod(L)
        if d<=M:products.append((d,L))
    pp=[p for p in primes if z<p and p*p<=E-3]
    raw=0;wheel_bound=0;sparse=0;slots=0;paths=0
    for d,L in products:
        for p in pp:
            n,first,step=q_progression(E,p,d)
            if n==0:continue
            paths+=1;slots+=1;sparse+=n==1;raw+=n
            # Every q is prime > z, hence not divisible by small wheel primes.
            # This is a true upper envelope, even though we are *not* testing
            # primality of q. Only physical congruence slots are counted.
            for k in range(n):
                q=first+k*step
                if all(q%r for r in wheel if r<=z):wheel_bound+=1
    return dict(fivefold_products=len(products),candidate_small_factors=len(pp),progression_pairs_with_slots=paths,
                raw_slots=raw,smallwheel_slots=wheel_bound,singleton_progression_pairs=sparse,nonempty_moduli=len({d for d,L in products}))

def source_sixfold(E,z,primes,active):
    M=E//2
    A=[a for a in primes if z<a<=M]
    true_loss=sum(math.comb(m-1,5) for a in A for m in [sum((E-a)%r==0 for r in active)] if m>=6)
    d6=[math.prod(L) for L in combinations(active,6) if math.prod(L)<=E-z-1]
    raw=0
    for d in d6:
        r=E%d
        if r%2==0:r+=d
        nmin=z+1
        a=r+2*d*((nmin-r+2*d-1)//(2*d))
        if a<=M:raw+=(M-a)//(2*d)+1
    return dict(source_sixfold_error=true_loss,prime_sixfold_products=len(d6),source_sixfold_raw_upper=raw)

def run():
    rows={int(r['E']):r for r in csv.DictReader(R021.open())}
    selected=list(range(6,604,6))+[720,1000,2000,3000,5000,10000,30000,50000,100000,250000,500000,1000000,1200000]
    selected=sorted({x for x in selected if x in rows})
    sieve,primes=prime_sieve(max(selected))
    data=[];examples=[]
    for E in selected:
        z=root3(E);active=[p for p in primes if 3<=p<=z and E%p]
        cutoff=z+max(10,math.isqrt(E)//20)
        B=semiprime_upper(E,z,primes,active,source_bound=cutoff)
        H=envelope(E,z,primes,active)
        A=source_sixfold(E,z,primes,active)
        r=rows[E]
        base=int(r['exact_self_floor_k5_4']);margin=int(r['margin'])
        improved=base+B['restricted_credit']
        assert 0<=B['restricted_credit']<=B['cofactor_loss']<=B['B5']<=H['smallwheel_slots']<=H['raw_slots'],(E,B,H)
        assert A['source_sixfold_error']<=A['source_sixfold_raw_upper']
        assert base+B['cofactor_loss']+A['source_sixfold_error']==margin,(E,base,B,A,margin)
        assert improved<=margin
        obj=dict(E=E,z=z,cutoff=cutoff,active_count=len(active),prime_source=int(r['P']),semiprime_population=B['semiprimes'],
                 C2_base=base,C22_partial=improved,actual_exchange_margin_AUDIT_ONLY=margin,
                 source_sixfold_error_AUDIT_ONLY=A['source_sixfold_error'],source_sixfold_raw_upper=A['source_sixfold_raw_upper'],
                 cofactor_fivefold_error_AUDIT_ONLY=B['cofactor_loss'],prime_factor_restricted_credit=B['restricted_credit'],
                 semiprime_fifth_moment=B['B5'],physical_modulus5_count=H['fivefold_products'],
                 progression_raw_slots=H['raw_slots'],progression_smallwheel_slots=H['smallwheel_slots'],
                 progression_singletons=H['singleton_progression_pairs'],semiprime_high_collision_examples=B['examples'])
        data.append(obj)
        if E in (32,10000,30000,100000,250000,500000,1000000,1200000):examples.append(obj)
    with (W/'R022_Cofactor_CRT_Capacity_Grid.csv').open('w',newline='') as f:
        fields=[x for x in data[0] if x!='semiprime_high_collision_examples']
        wr=csv.DictWriter(f,fieldnames=fields);wr.writeheader();wr.writerows([{k:x[k] for k in fields} for x in data])
    report=dict(status='PASS',selected_targets=len(data),max_E=max(selected),positive_R021=sum(x['C2_base']>0 for x in data),
                positive_R022=sum(x['C22_partial']>0 for x in data),strictly_improved=sum(x['C22_partial']>x['C2_base'] for x in data),
                exact_self_equals_verified_margin=sum(x['C22_partial']==x['actual_exchange_margin_AUDIT_ONLY'] for x in data),
                total_cofactor_collision_loss=sum(x['cofactor_fivefold_error_AUDIT_ONLY'] for x in data),
                total_restricted_credit=sum(x['prime_factor_restricted_credit'] for x in data),
                finite_envelope_holds_all=True,samples=examples)
    (W/'R022_Primary_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='samples'},indent=2))

if __name__=='__main__':run()
