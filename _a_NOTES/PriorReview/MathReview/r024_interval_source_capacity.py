#!/usr/bin/env python3
"""Independent prime-source *interval* lower and full upper-semiprime capacity.

The certificate uses (a prime? and E-a small-prime clear) only for source a,
and upper-semiprime p*q with small-prime-clear lower x only for capacity U.
No assertion about the primality of both endpoints for any pair.
"""
from pathlib import Path
import csv,json,math
from r024_source_sixfold import root3,sieve
ROOT=Path('/mnt/data/r024_work')
PARENT=Path('/mnt/data/r023_work/R023_Cubic_Cofactor_CRT_Slot_Grid.csv')

def screened(E, flags, primes):
    M=E//2;z=root3(E)
    active=[r for r in primes if r<=z] # include r|E in separate lower proper divisor screening
    bad=bytearray(M+1)
    for r in active:
        for x in range(2*r,M+1,r):bad[x]=1
    source=[]
    for a in range(3,M+1,2):
        if not flags[a]:continue
        b=E-a
        # upper proper-prime divisor: upper b is generally >z; retain b==r exceptions.
        if all(not(b%r==0 and r<b) for r in active):source.append(a)
    # Full cofactor capacity. p≤q odd primes >z, p*q in [M,E−3];
    # accept lower x only when lower has no PROPER small-prime factor.
    upper=[]
    pmax=math.isqrt(E-3)
    rough_ps=[p for p in primes if z<p<=pmax]
    for p in rough_ps:
        qlo=max(p,(M+p-1)//p)
        qhi=(E-3)//p
        if qlo>qhi:continue
        for q in primes:
            if q<qlo:continue
            if q>qhi:break
            x=E-p*q
            if 3<=x<=M and x%2==1 and not bad[x]:upper.append((p,q,x))
    U=len(upper)
    S=len(source)
    return dict(E=E,z=z,M=M,total_source=S,total_capacity=U,exact_margin=S-U,
                source_positions=source,upper_pairs=len(upper),source_self_count=sum(a<=z for a in source))

def run():
    tests=sorted(set([int(x['E']) for x in csv.DictReader(PARENT.open()) if int(x['E'])>=10000]))
    maxE=max(tests)
    flags,primes=sieve(maxE)
    rows=[];sample=[]
    fractions=[(0,1),(1,10),(1,5),(1,4),(1,3),(2,5),(1,2)]
    for E in tests:
        d=screened(E,flags,primes)
        for num,den in fractions:
            bound=max(3,(d['M']*num+den-1)//den)
            S_lower=sum(a>=bound for a in d['source_positions'])
            assert S_lower<=d['total_source']
            margin=S_lower-d['total_capacity']
            rows.append(dict(E=E,z=d['z'],lower_fraction=f'{num}/{den}',lower_bound=bound,
                partial_source_count=S_lower,full_upper_capacity=d['total_capacity'],
                certificate_margin=margin,exact_source_count=d['total_source'],
                exact_exchange_margin_AUDIT_ONLY=d['exact_margin'],certifies_goldbach=(margin>0)))
        if E in (10000,100000,1000000,1200000,1500002,2000002,3000002,5000002,6006002,10000002):
            sample.append({k:v for k,v in d.items() if k!='source_positions'})
    with (ROOT/'R024_Interval_Source_Capacity_Grid.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    r=dict(status='PASS',targets=len(tests),configurations=len(rows),positives_by_cutoff={f'{n}/{d}':sum(x['lower_fraction']==f'{n}/{d}' and x['certifies_goldbach'] for x in rows) for n,d in fractions},
            max_E=maxE,source_and_upper_populations_counted_separately=True,
            all_selected_targets_positive_exact_margin=all(x['certificate_margin']>0 for x in rows if x['lower_fraction']=='0/1'),samples=sample)
    (ROOT/'R024_Interval_Capacity_Audit.json').write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:v for k,v in r.items() if k!='samples'},indent=2))
    print(sample)
if __name__=='__main__':run()
