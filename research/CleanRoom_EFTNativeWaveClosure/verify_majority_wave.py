#!/usr/bin/env python3
"""Check the majority and defect formula on addressed Flicker rows and abstract sets."""
import json
from collections import Counter
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse, exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SHELLS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_rotor_extended_pairs import profile_from_flicker, divisor_rotor_labels
from verify_triprime_transfer import cutoff, Q


HERE = Path(__file__).resolve().parent


def test_cores(N,labels,stats):
    n = len(labels)
    terms = divisor_rotor_labels(labels)
    x = prod(labels)
    assert N*N < x <= N*(N+2)
    short = [(d,k) for d,k in terms if d<=N]
    folded = sum(1-2*(j%2) for d,j in short)
    if n>=2:
        assert folded==sum(z[-1] for z in paired_faces(N,labels))
    assert n%2 or folded==0
    for k in range((n+1)//2):
        big = labels[-(2*k+1):]
        tight = prod(big[:k+1])>N
        coefficient = (1-2*(k%2))*comb(2*k,k)
        if tight:
            assert folded==(coefficient if len(big)==n else 0)
            stats['dominant_'+str(2*k+1)]+=1
            if len(big)<n:
                stats['extra_'+str(2*k+1)]+=1
        if n%2:
            excess = sum(1-2*(j%2) for d,j in short if sum(pulse(p,d) for p in big)>k)
            assert folded==(coefficient if len(big)==n else 0)+2*excess
            stats['signed_corrections']+=1
    if n==5 and labels[-1]<=N:
        long = sum(a*b>N for a,b in combinations(labels,2))
        assert folded==6-2*long
        stats['proper_five']+=1
    return folded


def synthetic():
    stats=Counter()
    # Arbitrary disjoint source sets including even total ranks and deep composites.
    alphabet=(2,3,5,7,11,13,17,19,23,29,31)
    for length in range(1,len(alphabet)+1):
        for row in combinations(alphabet,length):
            x=prod(row)
            N=isqrt(x)
            test_cores(N,row,stats)
            stats['sets']+=1
    return stats


def replay(N,bank):
    W,H,_,ruler,_ = anchor_for_shell(N)
    reads=proper_flicker_rows(N,bank)
    budget=cutoff(N,Q(3952,1000))
    lower,upper=(cutoff(N,Q(i,1000)) for i in (54,560))
    stats=Counter()
    examples={}
    species=Counter()
    for x,raw in reads.items():
        if len(raw)<3:
            continue
        labels=profile_from_flicker(x,raw)
        if any(e!=1 for _,e in labels):
            continue
        S=tuple(p for p,e in labels)
        n=len(S)
        if S[-1]>N:
            continue
        big=S[-3:]
        has_triangle=big[0]*big[1]>N
        payments=[]
        for q,r in combinations(S,2):
            K=q*r
            if lower<q<=upper and K>N and K*r<=N*N and K*K*K*q<=budget:
                payments.append((q,r))
        if not has_triangle and not payments and n<5:
            continue
        signed=test_cores(N,S,stats)
        species[exact_species(labels)]+=1
        stats['tested']+=1
        if has_triangle and n>3:
            assert signed==0
            if 'neutral_extra' not in examples and n%2:
                examples['neutral_extra']={'labels':S,'x':x,'W':W,'grid':grid(x,W,prod(big)),'score':signed}
        for q,r in payments:
            K=q*r
            u=x//K
            assert r<u<=N and q*u>N and grid(x,W,K)[3]==0
            third=[p for p in S if p>r]
            if third:
                assert has_triangle and signed==(-2 if n==3 else 0)
                stats['below_max_prime' if n==3 else 'below_max_neutral']+=1
            else:
                assert n>3
                stats['at_max']+=1
                if signed:
                    assert not has_triangle
                    stats['at_max_nonzero']+=1
                    if 'star' not in examples:
                        examples['star']={'labels':S,'x':x,'W':W,'grid':grid(x,W,K),'score':signed}
    return {'N':N,'W':W,'H':H,'factorial_ruler':ruler,'stats':stats,'examples':examples,
            'species':species}


def main():
    abstract=synthetic()
    source=source_bank(max(SHELLS))
    cases=[replay(n,source) for n in (210,2310,*SHELLS)]
    summary=sum((c['stats'] for c in cases),Counter())
    assert min(summary[k] for k in ('below_max_prime','below_max_neutral','at_max_nonzero','extra_3','extra_5'))>0
    data={'all_checks_ok':True,'native_operator_receipts':summary,'subset_controls':abstract,'cases':cases}
    (HERE/'majority_wave_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(summary,abstract)


if __name__=='__main__':
    main()
