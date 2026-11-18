#!/usr/bin/env python3
"""R024 certified sixth-order *source-prime* CRT credits. No Goldbach-pair oracle.

Prime a source is recognized by trial/sieve of a alone; E-a is never prime tested.
R023 exact fivefold upper cofactor credit remains a disjoint ledger population.
"""
import math, csv, json, itertools, time
from pathlib import Path
ROOT=Path('/mnt/data/r024_work')
R023=Path('/mnt/data/r023_work/R023_Cubic_Cofactor_CRT_Slot_Grid.csv')

def root3(n):
    z=round(n**(1/3))
    while (z+1)**3<=n:z+=1
    while z**3>n:z-=1
    return z

def sieve(n):
    flags=bytearray(b'\1')*(n+1)
    flags[:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if flags[p]:flags[p*p:n+1:p]=b'\0'*(((n-p*p)//p)+1)
    return flags,[p for p in range(3,n+1,2) if flags[p]]

def six_moduli(active, bound, cutoff):
    """Enumerate sorted 6-element active-prime subsets, product<=bound and max r<=cutoff."""
    active=[r for r in active if r<=cutoff]
    def walk(pos,picked,prod):
        if len(picked)==6:
            yield tuple(picked),prod
            return
        need=6-len(picked)
        for j in range(pos,len(active)-need+1):
            r=active[j]; p2=prod*r
            if p2>bound:break
            yield from walk(j+1,picked+[r],p2)
    yield from walk(0,[],1)

def source_sixfold_certificate(E, prime_flags, odd_primes, cutoff):
    M=E//2;z=root3(E)
    assert E%2==0 and E>=6 and len(prime_flags)>M
    active=[r for r in odd_primes if r<=z and E%r]
    cutoff=min(cutoff,z)
    unique=set();weighted_slots=0;mod_count=0;paths=0;single=0;multi=0;distinct_candidate_slots=0
    source_primes=set()
    for D,d in six_moduli(active,E-z-1,cutoff):
        mod_count+=1
        # a=E-k*d is prime lower source in (z,M], k is odd.
        kmin=max(1,(M+d-1)//d)
        kmax=(E-z-1)//d
        kfirst=kmin+(kmin%2==0)
        if kfirst>kmax:continue
        count=1+(kmax-kfirst)//2
        paths+=1
        single+=count==1
        multi+=count>1
        weighted_slots+=count
        for k in range(kfirst,kmax+1,2):
            a=E-k*d
            assert z<a<=M and a%2==1 and (E-a)%d==0
            unique.add(a)
            if prime_flags[a]:source_primes.add(a)
    # Each certified source a contributes its full true sixfold occupancy weight.
    credit=0;weights=[]
    for a in sorted(source_primes):
        b=E-a
        multiplicity=sum(b%r==0 for r in active)
        assert multiplicity>=6
        c=math.comb(multiplicity-1,5)
        credit+=c
        weights.append((a,multiplicity,c))
    return dict(E=E,z=z,source_cutoff=cutoff,active_count=len(active),moduli6=mod_count,
        progression_paths=paths,singleton_paths=single,multislot_paths=multi,
        raw_odd_slots=weighted_slots,distinct_odd_candidates=len(unique),
        confirmed_source_primes=len(source_primes),source_sixfold_credit=credit,
        first_sources=weights[:10])

def all_targets():
    from csv import DictReader
    r023={int(x['E']):x for x in DictReader(open(R023))}
    return sorted(r023)

def run():
    targets=all_targets()
    primes_flags,odd_primes=sieve(max(targets)//2)
    cache={}
    rows=[]
    for E in targets:
        z=root3(E)
        # small finite first-prime cutoffs compared against full active range.
        cutoff_choices=sorted(set([min(z,17),min(z,23),min(z,31),min(z,43),min(z,61),z]))
        prev=0
        for K in cutoff_choices:
            res=source_sixfold_certificate(E,primes_flags,odd_primes,K)
            assert res['source_sixfold_credit']>=prev,(E,K,prev,res)
            prev=res['source_sixfold_credit']
            row={k:v for k,v in res.items() if k!='first_sources'}
            parent=next((x for x in csv.DictReader(R023.open()) if int(x['E'])==E),None)
            if parent and parent['C23']:
                row['R023_C23']=int(parent['C23'])
                row['R024_C24_lower']=int(parent['C23'])+res['source_sixfold_credit']
                row['R023_exact_margin_AUDIT_ONLY']=int(parent['exact_exchange_margin_AUDIT_ONLY'])
                assert row['R024_C24_lower']<=row['R023_exact_margin_AUDIT_ONLY']
            else:
                row['R023_C23']='';row['R024_C24_lower']='';row['R023_exact_margin_AUDIT_ONLY']=''
            rows.append(row)
        cache[E]=res
    with (ROOT/'R024_Source_Sixfold_CRT_Certificate_Grid.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    rep=dict(status='PASS',targets=len(targets),configurations=len(rows),nonzero_full_source_credits=sum(x['source_sixfold_credit']>0 for x in cache.values()),
        max_E=max(targets),positive_C24=sum(str(r['R024_C24_lower']).lstrip('-').isdigit() and int(r['R024_C24_lower'])>0 for r in rows),
        monotonic_cutoffs=True,source_only_primality=True,all_baseline_identity_checks=True,
        samples=[cache[E] for E in (1000000,1200000,1500002,2000002,3000002,5000002,6006002,10000002) if E in cache])
    (ROOT/'R024_Primary_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
    print(json.dumps({k:v for k,v in rep.items() if k!='samples'},indent=2))
    print([(x['E'],x['source_sixfold_credit'],x['confirmed_source_primes'],x['moduli6']) for x in rep['samples']])
if __name__=='__main__':run()
