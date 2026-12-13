#!/usr/bin/env python3
"""Head and pair columns, with each source quotient priced before row comparison."""
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import combinations
from math import isqrt, prod
import json
from verify_linear_edge_price import (SCALE, directed_ratio, log_ratio, pulse, prefix_waves,
    source_bank, proper_flicker_rows, grid, profile, profile_from_flicker, root_floor,
    exact_species, factorial_ruler, HERE, slide)
from verify_prime_source_phase import power_cutoff

SHELLS = (512, 999, 2310, 5000, 20887, 30030, 100000, 117091, 510510)


def margin(den):
    # Increasing numerator, decreasing reciprocal. Both factors positive.
    assert den % 1200 == 0
    full = SCALE - log_ratio(3, 1)[1]
    for i in range(5*den//6, den):
        low = log_ratio(3*i-den, den)[0]
        assert low > 0
        full += low//(i+1)
        if i+1 == 399*den//400:
            cut = full
    return dict(grid=den, full=full, cut=cut)


def column(N, W, head, d, sign, a, counts):
    L = N*N
    U = L+2*N
    i = L//d
    j = U//d
    assert j >= i+2
    counts['columns'] += 1
    counts['slots'] += j-i
    accepted = 0
    for v in range(i+1, j+1):
        # A is head-clear. The quotient preserves the phase of every head test.
        if any(pulse(p, v) for p in head):
            continue
        x = d*v
        if accepted == 0:
            assert grid(x, W, d) == [x//W, x%W, v, 0]
            assert all(pulse(p, v) == pulse(p, x) == 0 for p in head)
            counts['checked_transfers'] += 1
        accepted += 1
        a[x-L-1] += sign
    return j-i, accepted


def measure(N, bank, stages, detail, promote=False):
    W = max(w for w in stages if w<=N)
    z0 = max(2, root_floor(N, 3))
    q0 = bank[bisect_right(bank,z0)]
    z = min(N,q0) if promote else z0
    cut = power_cutoff(N, 399, 400)
    U = N*(N+2)
    counts = Counter()
    start = bisect_right(bank, z)
    head = bank[:start]
    q = bank[start]
    future = bank[start:bisect_right(bank, N)]
    m = isqrt(U//q)+1
    assert (m-1)*(m-1)*q<=U<m*m*q
    active = [0]*(2*N)
    raw, total = column(N, W, head, 1, 1, active, counts)
    lo = hi = SCALE
    for p in future:
        raw_p, tot_p = column(N, W, head, p, -1, active, counts)
        raw -= raw_p
        total -= tot_p
        l, h = directed_ratio(1,p)
        lo -= h
        hi -= l
    before = (raw, total)
    den = prod(head)
    num = prod(t-1 for t in head)
    def summary():
        assert sum(active) == total
        return dict(total=total, raw=raw, residual=total*den-num*raw, rho=[num,den],
            period_ticks=[lo,hi], Wmin=slide(active,W), Hmin=slide(active,W*(N//W)))
    def pair_band(left, right):
        nonlocal raw, total, lo, hi
        for i,a in enumerate(future):
            if a*a>right:
                break
            j0 = max(i+1,bisect_left(future,(left+a-1)//a))
            j1 = bisect_right(future,right//a)
            for b in future[j0:j1]:
                d = a*b
                assert d*d*q>U and left<=d<=right
                r, c = column(N,W,head,d,1,active,counts)
                raw += r
                total += c
                l,h = directed_ratio(1,d)
                lo += l
                hi += h
                counts['pair_columns'] += 1
    pair_band(m,cut)
    small = active.copy()
    s = summary()
    pair_band(max(m,cut+1),N)
    f = summary()
    # Compare every slot against independently placed proper-source sets.
    rows = proper_flicker_rows(N,bank)
    example = {}
    release = extra = old_sum = 0
    for ix, val in enumerate(active):
        x = N*N+1+ix
        S = rows.get(x, ())
        if promote:
            old = 0
            if not S or S[0]>z0:
                prior = sum(1 for a,b in combinations(S,2) if a*b<=N and a*b*a*b*q0>U)
                old = 1-len(S)+prior
                if S and S[0]<=z:
                    assert S[0]==q0 and old<=0 and val==0
                    release -= old
                    counts['first_owner_rows'] += 1
                else:
                    gain = sum(1 for a,b in combinations(S,2) if a*b<=N and a*b*a*b*q0<=U<a*b*a*b*q)
                    assert old+gain==val
                    extra += gain
                old_sum += old
            assert old<=val
        if S and S[0]<=z:
            assert val == small[ix] == 0
            continue
        faces = [a*b for a,b in combinations(S,2) if a*b<=N and a*b*a*b*q>U]
        assert val == 1-len(S)+len(faces) <= int(not S)
        assert small[ix] == 1-len(S)+sum(d<=cut for d in faces)
        assert all(all(p*d>x//d or not pulse(p,x//d) for p in S) for d in faces)
        counts['clear_checks'] += 1
        if faces and (not example or (counts['clear_checks']%97==0)):
            full = profile_from_flicker(x,S)
            assert full == profile(x,bank)
            counts['full_checks'] += 1
            if not example:
                example = dict(x=x,pair=faces[0],grid=grid(x,W,faces[0]),full=full,
                               species=exact_species(full))
    if promote:
        assert total==old_sum+release+extra
        counts['released_deficit'] += release
        counts['new_edges'] += extra
    if not detail:
        return counts,s['total'],f['total']
    return dict(N=N,ruler=list(factorial_ruler(N)),W=W,z=z,q=q,minimum=m,cap=cut,
        before=before,cut=s,full=f,primes=2*N-len(rows),counts=counts,example=example,
        old_sum=old_sum if promote else None)


def main():
    stages = prefix_waves()
    bank = source_bank(SHELLS[-1])
    totals = Counter()
    failed = []
    for promote in (False,True):
        for N in range(2,512):
            cnt,s,f = measure(N,bank,stages,False,promote)
            totals.update(cnt)
            totals['prefix_shells'] += 1
            if s<=0 or f<=0:
                failed.append([N,promote,s,f])
    frames = []
    for N in SHELLS:
        r = measure(N,bank,stages,True)
        a = measure(N,bank,stages,True,True)
        assert a['old_sum']==r['full']['total']
        totals.update(a['counts'])
        r['promoted']=a
        frames.append(r)
        totals.update(r['counts'])
        print(N,r['full']['total'],a['cut']['total'],a['full']['total'],a['full']['Hmin'],flush=True)
    bounds = [margin(d) for d in (1200,4800,19200)]
    assert bounds[-1]['cut']*4000>SCALE
    print('prefix misses',len(failed),failed[:6],bounds[-1],flush=True)
    out = dict(all_checks_ok=True,native_operator_receipts=totals,frames=frames,
               margin= bounds,scale=SCALE,nonpositive_prefix=failed)
    (HERE/'unlifted_pair_wave_receipt.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
