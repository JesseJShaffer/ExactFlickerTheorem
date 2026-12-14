#!/usr/bin/env python3
"""Exact parity-normalized average upper bracket. Quotient-only supply count;
independent finite Pven mask for collision credits (not enumeration-free).
"""
from bisect import bisect_right
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
from importlib.machinery import SourceFileLoader
P=SourceFileLoader('pven',str(Path(__file__).with_name('15_pven_incidence_bounds.py'))).load_module()

def quotient_supply(lo,hi):
    assert 3<=lo<hi
    bank=P.source_bank(isqrt(hi-1))
    @lru_cache(None)
    def phi(x,k):
        if x<1:return 0
        k=min(k,bisect_right(bank,x))
        if k==0:return x
        q=bank[k-1]
        return phi(x,k-1)-phi(x//q,k-1)
    rough=phi(hi-1,len(bank))-phi(lo-1,len(bank))
    births=bisect_right(bank,hi-1)-bisect_right(bank,lo-1)
    return rough+births,phi.cache_info().currsize

def finite_pven_pair_count(A,d,j0,K):
    lo=j0*A+d;hi=(j0+K)*A+d;assert lo>=3
    o=lo+(lo%2==0);S=max(0,(hi-o+1)//2)
    # Zero = unclaimed; each source claims only previously unclaimed cells.
    block=bytearray(S);owned=0
    for q in P.source_bank(isqrt(hi-1)):
        if q==2:continue
        first=max(0,P.ceildiv(q*q-o,2));r=(-o*((q+1)//2))%q;i=first+(r-first)%q
        if i<S:
            old=block[i:S:q];owned+=len(old)-sum(old);block[i:S:q]=b'\1'*len(old)
    supply=S-owned;assert owned==sum(block)
    # Fixed adjacent odd-slot edges are a forest. Count only intra-frame edges.
    edges=0
    for i in range(S-1):
        if block[i]==block[i+1]==0 and (o+2*i-d)//A==(o+2*i+2-d)//A:edges+=1
    occ_upper=supply-edges
    assert occ_upper>=0
    return dict(A=A,delta=d,j0=j0,K=K,lo=lo,hi=hi,odd_slots=S,
        pven_composite_count=owned,prime_supply=supply,adjacent_pair_forest_credit=edges,
        occupied_frame_upper=occ_upper,dead_frame_floor=max(0,K-supply),
        dead_frame_floor_with_credit=max(0,K-occ_upper),
        average_upper=j0+supply if supply<K else None,
        credit_upper=j0+occ_upper if occ_upper<K else None)

def run():
    results=[]
    for A in [5,6,12,30,60,120]:
        mean=None;credit=None;max_band=None
        # Fixed dyadic schedule, independent of target prime labels.
        for k in range(1,19):
            K=1<<k
            if 2*K*A>8_000_000:break
            row=finite_pven_pair_count(A,0,K,K);max_band=row
            if credit is None and row['credit_upper'] is not None:credit=dict(row)
            if mean is None and row['average_upper'] is not None:mean=dict(row)
            if mean and credit:break
        # Verify the two first crossing supplies by independent quotient-only counting.
        for row in [mean,credit]:
            if row is not None:
                n,states=quotient_supply(row['lo'],row['hi']);assert n==row['prime_supply']
                row['quotient_count_states']=states;row['quotient_supply_match']=True
        results.append(dict(A=A,mean_crossing=mean,collision_crossing=credit,last_tested=max_band))
        print(A,'mean',None if not mean else (mean['j0'],mean['average_upper']),'collision',None if not credit else (credit['j0'],credit['credit_upper']),flush=True)
    return dict(schema='PVEN_MEAN_UPPER_V2',results=results,physical_limit=8_000_000,
        mean_definition='odd slots / prime supply (block density reciprocal, not mean of observed consecutive gaps)',
        collision_definition='exact adjacent odd-prime pairs within aligned frames, path forest',
        prospective_label_queries=0,collision_finite_mask_traversal=True,
        universal_symbolic_upper='common period of A and W, A*phi(W)<W; choose W product of primes <= 2^(2*A) by harmonic bound')
if __name__=='__main__':
    Path(__file__).with_name('PVEN_MEAN_UPPER_RECEIPT.json').write_text(json.dumps(run(),indent=2)+'\n')
