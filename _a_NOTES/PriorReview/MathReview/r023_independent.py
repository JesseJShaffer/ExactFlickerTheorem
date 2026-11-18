#!/usr/bin/env python3
"""Independent R023 CRT/cubic audit by direct bounded odd-q scan; no CRT inverse.
Oracle primality used only AFTER independent roughness equivalence is checked.
"""
import math,sys,json,csv
from pathlib import Path
ROOT=Path('/mnt/data/r023_work')
def prime_bits(N):
    a=bytearray(b'\x01')*(N+1);a[0:2]=b'\x00\x00'
    for i in range(2,math.isqrt(N)+1):
        if a[i]:a[i*i:N+1:i]=b'\x00'*(((N-i*i)//i)+1)
    return a

def floorcube(n):
    a=2
    while (a+1)**3<=n:a+=1
    return a

def brute(E,primes):
    M=E//2;z=floorcube(E)
    small=[r for r in range(3,z+1,2) if primes[r]]
    active=[r for r in small if E%r]
    wheel3=[r for r in (3,5,7) if r<=z]
    wheel7=[r for r in (3,5,7,11,13,17,19) if r<=z]
    pset=[p for p in range(z+1,math.isqrt(E-3)+1) if primes[p] and p%2==1]
    raw_coalesced=wheel_coalesced=w7loss=full_loss=0
    raw_moment=wheel_moment=full_moment=0
    raw_slots=small_slots=w7slots=full_slots=0
    verified_rough=0
    for p in pset:
        lo=max(p,(M+p-1)//p)
        hi=(E-3)//p
        if lo%2==0:lo+=1
        for q in range(lo,hi+1,2):
            x=E-p*q
            m=sum((x%r)==0 for r in active)
            if m<5:continue
            loss=math.comb(m-1,4);moment=math.comb(m,5)
            raw_slots+=1;raw_moment+=moment;raw_coalesced+=loss
            if any(q%r==0 for r in wheel3):continue
            small_slots+=1;wheel_moment+=moment;wheel_coalesced+=loss
            if any(q%r==0 for r in wheel7):continue
            w7slots+=1;w7loss+=loss
            rough=all(q%r for r in small)
            if rough:
                assert primes[q],(E,z,p,q)
                assert q<(z+1)**2
                verified_rough+=1
                full_slots+=1;full_loss+=loss;full_moment+=moment
            if primes[q]:assert rough,(E,z,p,q)
    return dict(E=E,z=z,raw_fivefold_slots=raw_moment,raw_unique_slots=raw_slots,
        raw_coalesced_upper=raw_coalesced,smallwheel_coalesced_upper=wheel_coalesced,
        extendedwheel_coalesced_upper=w7loss,full_cubic_wheel_exact_loss=full_loss,
        fullwheel_fivefold_moment=full_moment,smallwheel_unique_slots=small_slots,
        extendedwheel_unique_slots=w7slots,fullwheel_unique_slots=full_slots,
        prime_iff_cubic_rough_checks=verified_rough)

def run():
    grid={int(v['E']):v for v in csv.DictReader((ROOT/'R023_Cubic_Cofactor_CRT_Slot_Grid.csv').open())}
    test=[6,60,100,300,500,600,720,1000,2000,5000,10000,30000,50000,100000,250000,500000,1000000,1200000,
           1500002,2000002,3000002,6006002]
    test=[x for x in test if x in grid]
    ps=prime_bits(max(test))
    samples=[]
    for E in test:
        v=brute(E,ps)
        for k in v:
            if k=='prime_iff_cubic_rough_checks':continue
            assert int(grid[E][k])==v[k],(E,k,grid[E][k],v[k])
        samples.append(v)
    rep=dict(status='PASS',method='independent direct odd q enumeration, trial sieve, exact small prime screening; no modular inverse',
       targets=len(samples),max_E=max(test),rough_q_equals_prime_for_all_tested=True,
       total_cubic_prime_iff_cases=sum(v['prime_iff_cubic_rough_checks'] for v in samples),
       all_grid_columns_matched=True,samples=samples)
    (ROOT/'R023_Independent_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
    print(json.dumps({k:v for k,v in rep.items() if k!='samples'},indent=2))
if __name__=='__main__':run()
