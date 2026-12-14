#!/usr/bin/env python3
"""Finite checks of the masked signed columns, #168 weights and rational tangent."""
from bisect import bisect_right
from collections import Counter
from itertools import combinations, product
from math import comb, prod
import json
from verify_unlifted_pair_wave import (SHELLS, source_bank, prefix_waves, proper_flicker_rows,
    factorial_ruler, power_cutoff, grid, pulse, profile, profile_from_flicker, exact_species,
    HERE, root_floor, SCALE)


def bonf(degree, rank):
    val = sum((1-2*(j%2))*comb(rank,j) for j in range(degree+1))
    assert prod(range(1,degree+1))*val==prod(j-rank for j in range(1,degree+1))
    return val


def bracketing(rs,first):
    above = below = 1
    for i,r in enumerate(rs):
        u,l = bonf(first+2*i,r),bonf(first+2*i+1,r)
        assert l<=int(r==0)<=u
        above,below = above*u,below*u-above*(u-l)
    assert below <= int(not any(rs)) <= above
    return below,above


def slopes(N,X,d,e,counters):
    # Start with actual power scales. Use small parallel test multipliers
    # as well, since the limiting order has de=1 at these finite N.
    B = max(1,power_cutoff(N,3,10))
    Q = max(1,root_floor(N,5))
    R = max(1,power_cutoff(N,2,25))
    low = power_cutoff(N,19,20)
    total = good = bad = 0
    worst = 0
    for n in range(low//d+1,N//d+1,B):
        length = min(B,N//d+1-n)
        denom = d*e*n*n
        # First denominator with |lambda - a/b| <= 1/(b Q)
        # is reduced. Check distinct residues as a second test.
        for b in range(1,Q+1):
            a = (2*X*b+denom)//(2*denom)
            if abs(a*denom-X*b)*Q<=denom:
                break
        else:
            raise AssertionError(n)
        assert len({a*i%b for i in range(b)})==b
        counters['slope_blocks'] += 1
        if b<R:
            bad += length
        else:
            good += length
        total += length
        # Check the exact rational tangent on every slot of the block.
        for s in range(length):
            assert X*n*n-X*n*(n+s)+s*X*(n+s)==X*s*s
            assert X//(d*e*(n+s))==(X//d)//e//(n+s)
            assert X%(d*e*(n+s))==X%d+d*((X//d)%(e*(n+s)))
        counters['lifted_slots'] += length
        # Twice the absolute error from 1/2 over each complete b-cycle.
        # Use a separate translate of the b-grid at each cycle. The distance
        # is at most 1/Q plus the exact tangent remainder on the whole block.
        for start in range(0,length-b+1,b):
            F = 0
            for i in range(start,start+b):
                v = d*e*(n+i)
                F += SCALE*(X%v)//v
                err = X*i*i*b + (i-start)*(a*denom-X*b)*(n+i)
                assert abs(err)*Q*n <= denom*(n+i)*b*n + X*B*B*Q*(n+i)*b
            upper_eps = (SCALE*b+Q-1)//Q + (SCALE*b*X*B*B+denom*n-1)//(denom*n)
            assert abs(2*F-b*SCALE)<=5*SCALE+6*upper_eps+2*b
            counters['rational_cycles'] += 1
            worst = max(worst,abs(2*F-b*SCALE))
    assert good+bad==total==N//d-low//d
    return [d,e,total,good,bad,worst]


def evaluate(N,bank,stages,ref,counters):
    q = ref['promoted']['q']
    z = ref['promoted']['z']
    W = ref['W']
    y = max(2,root_floor(z,2))
    head = bank[:bisect_right(bank,y)]
    early = bank[:bisect_right(bank,z)]
    future = bank[bisect_right(bank,z):bisect_right(bank,N)]
    U = N*(N+2)
    L = N*N
    # Frozen future. The partial head in the finite stress is labelled separately.
    rows = proper_flicker_rows(N,bank)
    score = [2*N]*3
    split = Counter()
    example = {}
    for x,S in rows.items():
        T = [p for p in S if p>=q]
        edges = sum(a*b<=N and a*b*a*b*q>U for a,b in combinations(T,2))
        price = 1-len(T)+edges
        score[0] += price-1
        score[1] += int(S[0]>y)*price-1
        score[2] += int(S[0]>z)*price-1
        if y<S[0]<=z:
            split[S[0]] += price
            counters['medium_owner_rows'] += 1
            if len(example)<2 and str(1 if price>0 else 0) not in example:
                full = profile_from_flicker(x,S)
                assert full == profile(x,bank)
                key = str(1 if price>0 else 0)
                example[key]=dict(x=x,owner=S[0],grid=grid(x,W,S[0]),full=full,
                                  species=exact_species(full),T=T,price=price)
    assert score[1]-score[2] == sum(split.values())
    assert score[0]==ref['promoted']['full']['raw']
    assert score[2]==ref['promoted']['full']['total']
    # Independent quotient-axis construction at the finite intermediate head.
    def count(m):
        return sum(all(not pulse(p,v) for p in head) for v in range(L//m+1,U//m+1))
    singles = sum(count(p) for p in future)
    pair = 0
    for i,a in enumerate(future):
        if a*a>N:
            break
        for b in future[i+1:bisect_right(future,N//a)]:
            if a*b*a*b*q>U:
                pair+=count(a*b)
    assert count(1)-singles+pair==score[1]
    # Verify the integer hyperbola cover for late primes on a wider stress band.
    cutoff = power_cutoff(N,19,20)
    w = max(2,root_floor(N,5))
    cap = bank[:bisect_right(bank,w)]
    base = sum(count(p) for p in future if p>cutoff)
    upper = 0
    for a in range(cutoff+1,N+1):
        if all(not pulse(p,a) for p in cap):
            upper += count(a)
    assert base<=upper
    # A short independent mask expansion on both axes.
    dh,eh=cap[:3],head[:3]
    expanded = 0
    for i in range(len(dh)+1):
        for d0 in combinations(dh,i):
            d=prod(d0)
            for j in range(len(eh)+1):
                for e0 in combinations(eh,j):
                    e=prod(e0)
                    expanded += (1-2*((i+j)%2))*sum(
                        U//(d*e*t)-L//(d*e*t) for t in range(cutoff//d+1,N//d+1))
    direct = sum(all(not pulse(p,v) for p in eh)
        for a in range(cutoff+1,N+1) if all(not pulse(p,a) for p in dh)
        for v in range(L//a+1,U//a+1))
    assert upper<=expanded==direct
    counters['hyperbola_checks'] += 1
    return dict(N=N,W=W,ruler=list(factorial_ruler(N)),q=q,z=z,stress_y=y,scores=score,
        signed_debit_by_owner=sorted(split.items()),examples=example,stress_late=[base,upper,expanded],
        tests=[slopes(N,X,d,e,counters) for X in (L,U) for d,e in ((1,1),(2,1),(1,3),(5,7))])


def main():
    data=json.loads((HERE/'unlifted_pair_wave_receipt.json').read_text())
    assert data['all_checks_ok']
    assert data['margin'][-1]['full']>1987000000
    stages=prefix_waves()
    bank=source_bank(SHELLS[-1])
    cnt=Counter()
    # Reference products across arbitrary abstract ranks include both active
    # and truncated masks, independently of the finite test shells.
    for rs in product(range(9),repeat=4):
        bracketing(rs,2)
        cnt['rank_checks']+=1
    for rs in product((0,1,20,21,22,23,24,48),repeat=3):
        bracketing(rs,20)
        cnt['rank_checks']+=1
    assert 100*prod([2]*21)*1000*prod([10]*11)<prod(range(1,22))*990
    assert 4*100<22*23
    assert 47*1000<50000 and 47*100000000<5000000000
    assert 50000*2000==100000000
    frames=[]
    for f in data['frames']:
        frame=evaluate(f['N'],bank,stages,f,cnt)
        frames.append(frame)
        print(f['N'],frame['scores'],frame['stress_late'],flush=True)
    out=dict(all_checks_ok=True,native_operator_receipts=cnt,frames=frames,
             stress_only=True,scale=SCALE)
    (HERE/'partial_head_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
