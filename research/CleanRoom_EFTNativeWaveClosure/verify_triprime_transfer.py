#!/usr/bin/env python3
"""Carry two- and four-label terminal banks on the same physical frame."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_joint_prime_placement import interval
from verify_newton_prefix_transfer import grid
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_reciprocal_depth_moment import SHELLS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_rotor_extended_pairs import profile_from_flicker
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes
from verify_vaughan_factor_axes import cutoff
from verify_vaughan_first_owner_sign import signed_divisors

HERE = Path(__file__).resolve().parent
# Intervals open on the left. The last band also has q^4 r^3 <= N^3.952.
BANDS = ((54,80,40,50), (80,250,40,50), (250,300,27,31),
         (300,350,12,15), (350,380,4,5), (380,560,4,5))


def ceiling(a,b):
    return -(-a//b)


def limits(steps, lo, hi, inset, clipped):
    """Integrate at fixed y=alpha+beta. One thousandth is a whole number of mesh cells."""
    unit = steps//1000
    assert steps == 1000*unit
    low, high, flat_lo, flat_hi = 0,0,0,0
    for y in range((1000+inset)*unit, 1280*unit):
        # Each inner interval is valid throughout this strip. The outer includes every slice.
        a = max(lo*unit,2*(y-(1000-inset)*unit))
        b = min(hi*unit, (y+1)//2 + ((y+1)%2), 3952*unit-3*y if clipped else steps)
        c = max(lo*unit,2*(y+1-(1000-inset)*unit))
        d = min(hi*unit,y//2,3952*unit-3*(y+1) if clipped else steps)
        if a >= b:
            continue
        assert 0 < a < b < y
        k = y//unit
        # Integral da/(a(y-a)) decreases with y on fixed a limits.
        edge = log_ratio(b*(y-a),a*(y-b))[1]
        flat_hi += ceiling(edge, y)
        high += ceiling(1000*edge, y*(2000-k))
        if c < d:
            core = log_ratio(d*(y+1-c),c*(y+1-d))[0]
            flat_lo += core//(y+1)
            low += (1000*core)//((y+1)*(2000-k))
    return {'flat':[flat_lo,flat_hi], 'lifted':[low,high]}


def integrals(steps):
    sections = {str(b):limits(steps,a,b,0,True) for a,b,_,_ in BANDS}
    proposed = {str(b):limits(steps,80,b,2,False) for b in (250,300,380)}
    def total(j):
        return sum(c['lifted'][j] for tag,c in sections.items() if tag!='80')
    core = [total(j) for j in (0,1)]
    below = sections['80']['lifted']
    combined = [core[0]+24*below[0]//25,core[1]+ceiling(24*below[1],25)]
    return {'mesh':steps,'sections':sections,'requested':proposed,'above_mark':core,
            'with_discount':combined}


def ticks(N):
    # Successor scale, including exact equality, without changing the physical address.
    answers = []
    for j in range(1000,1281):
        p = cutoff(N+1,Q(j,1000))
        answers.append(p + int(integer_power(p,1000)<integer_power(N+1,j)))
    assert answers[0] == N+1 and answers==sorted(answers)
    return answers


def lifted_budget():
    records = []
    for a,b,A,C in BANDS:
        assert 2 <= A < C
        # q+3r/4 <= min(3/4+5b/8,.988), on logarithmic coordinates.
        margin = min(Q(3952,4),Q(750)+5*Q(b,8))
        assert margin+A+C <= 997
        records.append([a,b,A,C,str((997-margin-A-C)/1000)])
    return records


def exact_reads(N, bank, reference):
    W,H,_,ruler,_ = anchor_for_shell(N)
    axes = shift_axes(N,H,ruler[0])
    cum = [0]
    for mass in convolve_shifts(axes):
        cum.append(cum[-1]+mass)
    den = H*cum[-1]*SCALE
    if reference:
        assert reference['denominator'] == den
    def cut(j):
        return cutoff(N,Q(j,1000))
    edges = [(cut(a),cut(b),cut(A),cut(C),str(b)) for a,b,A,C in BANDS]
    price_ticks = ticks(N)
    level = cut(3952)
    cap,short = cut(3988),cut(2)
    inset, upper = cut(1002), cut(1996)
    xi = cut(80)
    # Raw integer ticks precede the rational successor price.
    counts = Counter()
    rows,examples = Counter(),{}
    native,rail = Counter(),Counter()
    sums = defaultdict(Counter)
    hitsets = defaultdict(set)
    def add(kind,j,c,mass):
        if mass:
            sums[kind,j][c] += mass
    physical = proper_flicker_rows(N,bank)
    for x,raw in physical.items():
        if len(raw) < 2:
            continue
        inside = x-N*N
        w = cum[min(len(cum)-1,inside)]-cum[min(len(cum)-1,max(0,inside-H))]
        if w==0:
            continue
        seen = 0
        labels = None
        for q,r in combinations(raw,2):
            if q>edges[-1][1]:
                break
            K = q*r
            if K<=N or K*r>N*N or K*K*K*q>level:
                continue
            rec = next((s for s in edges if s[0]<q<=s[1]),None)
            if rec is None:
                continue
            _,_,A,C,tag = rec
            if labels is None:
                labels = profile_from_flicker(x,raw)
            seen += 1
            u = x//K
            assert q < r < u <= N < q*u and x == K*u and r*r*q < x
            assert r*r*r*integer_power(q*A*C,4)<=cap
            assert grid(x,W,K)[2:]==[u,0] and grid(x-K,W,K)[3]==0
            factors = [(p,e-int(p==q or p==r)) for p,e in labels if e>int(p==q or p==r)]
            assert u==prod(integer_power(p,e) for p,e in factors)
            if u>1 and counts['bank']%113==0:
                assert profile(u,bank)==factors
                assert address_weight(x,N*N,H,axes)==w
                native['independent_profiles_and_binomial_shifts']+=1
            j = 1000+bisect_right(price_ticks,K)-1
            assert 1000 <= j < 1280 and C < u
            counts['bank'] += 1
            prime = factors==[(u,1)]
            cm = 0
            diagonal=K*(r+1)*(A+1)>N*(N+2)
            above=[(p,e) for p,e in factors if p>r]
            assert len(above)<=1
            if above:
                c0,e0=above[0]
                assert e0==1 and u//c0<q and not pulse(c0,K)
                native['third_source']+=1
                assert not diagonal or u//c0<=A
                if diagonal:
                    native['diagonal_third_source']+=1
                radical=prod(p for p,e in factors if p!=c0)
                if radical<=A:
                    assert all(p<=C for p,e in factors if p!=c0)
                    native['radical_gate']+=1
                if not prime:
                    # Direct check also in the presence of repeated prime labels.
                    assert not sum(sign for v,sign in signed_divisors([p for p,e in labels]) if v<=N)
                    native['third_composite_zero']+=1
                    native['third_repeated']+=int(any(e>1 for _,e in labels))

            if prime:
                assert x not in hitsets['terminal']
                hitsets['terminal'].add(x)
                assert set(paired_faces(N,[q,r,u])) == {(u,1,1,0,-2)}
                assert integer_power(u,2000) <= integer_power(x,2000-j)
                if q<=xi:
                    assert integer_power(q,25)<x
                assert exact_species(labels)=='P_B'
                add('price',j,u,w)
                for label in (q,r,u):
                    if label>xi:
                        add('available',j,label,2*w)
                counts['prime']+=1
                counts['prime_'+tag]+=1
                if q>xi and K>inset and K*r<=upper and q<=cut(380):
                    counts['requested_prime']+=1
                    add('requested',j,u,w)
            for c,depth in factors:
                if c<=C or depth!=1 or pulse(c*c,x):
                    continue
                cm+=1
                z = u//c
                assert pulse(K*c,x) and pulse(c,u) and not pulse(c,z)
                # Keep r fixed for the Type I trial so the supported set is initial.
                def fits(t):
                    return r*r*r*integer_power(q*c*t,4)<=cap
                d = A if fits(A) else short if fits(short) else 0
                if d:
                    assert z>1
                ds = [p for p,e in factors if p!=c]
                terms = signed_divisors(ds)
                pre = sum(sign for a,sign in terms if d<a<=A)
                rem = sum(sign for a,sign in terms if a>A or a<=d)
                assert pre+rem==int(u==c)
                assert all(grid(x,W,K*c*a)[3]==0 for a,sign in terms)
                if c>r:
                    assert d==0
                    if radical<=A:
                        assert rem==0 and pre==int(prime)
                if short==d<A:
                    selected = [p for p in ds if d<p<=A and
                                all(A<t*t and A<p*t for t in ds if t!=p or pulse(p*p,z))]
                    if selected:
                        assert rem==len([p for p in ds if d<p<=A])>=len(selected)
                        native['separated_interval_labels']+=len(selected)
                mark = 'below' if q<=xi else 'above'
                add('pre_'+mark,j,c,w*pre)
                add('rem_'+mark,j,c,w*rem)
                add('paid_'+mark,j,c,w*int(prime))
                counts['marks']+=1
                counts['support' if d==A else 'middle' if d else 'far']+=1
                key = (sum(e for p,e in labels)%4,x%12,x%4)
                rail[str(key)]+=1
                if ('prime' if prime else 'composite') not in examples:
                    examples['prime' if prime else 'composite'] = {
                        'x':x,'K':K,'q':q,'r':r,'u':u,'c':c,'z':z,'i':j,'profile':labels,
                        'species':exact_species(labels),'W':W,'grid':grid(x,W,K*c),
                        'previous':grid(x-K,W,K*c),'A_C_D_d':[A,C,short,d],'both':[pre,rem]}
            if prime or (above and radical<=A):
                assert cm==1
        if seen:
            rows[str(seen)]+=1
    # Independent reference by selecting ordered proper triprimes first.
    detected = set()
    for x,raw in physical.items():
        if len(raw)!=3 or x-N*N>sum(a-1 for a in axes)+H:
            continue
        q,r,u = raw
        if (q*r*u==x and q>edges[0][0] and q<=edges[-1][1] and q*r>N and
                q*r*r<=N*N and integer_power(q,4)*integer_power(r,3)<=level):
            detected.add(x)
    assert detected==hitsets['terminal']
    def total(kind,price):
        score = [Q(0),Q(0)]
        for (name,j),counter in sums.items():
            if name != kind:
                continue
            rat = Q(1000,2000-j) if price else Q(1)
            for i,v in enumerate(interval(counter)):
                score[i] += rat*v*SCALE/den
        return [score[0]//1,ceiling(score[1],1)]
    def joint(kind):
        a,b = (total(kind+'_'+tag,True) for tag in ('below','above'))
        return [a[0]*24//25+b[0],ceiling(24*a[1],25)+b[1]]
    for mark in ('below','above'):
        for j in range(1000,1280):
            a,b,c = (sums.get((k+'_'+mark,j),{}) for k in ('pre','rem','paid'))
            assert all(a.get(p,0)+b.get(p,0)==c.get(p,0) for p in set(a)|set(b)|set(c))
    native.update({'Eq185_same_weight':counts['marks'],'successor_ticks':counts['prime'],
                   'joint_triprime_carrier':counts['bank']})
    avail = total('available',False)
    pre,rem,paid = (joint(k) for k in ('pre','rem','paid'))
    assert 4*paid[1]<=avail[0] and pre[0]+rem[0]<=paid[1] and paid[0]<=pre[1]+rem[1]
    return {'N':N,'W':W,'H':H,'factorial_ruler':ruler,'counts':counts,'K_choices_per_x':rows,
            'requested_prime_payment_ticks':total('requested',True),'available_ticks':avail,
            'prefix_ticks':pre,'residual_ticks':rem,'prime_payment_ticks':paid,
            'cutoffs':edges,'rail_bins':rail,'examples':examples,'native':native}


def main():
    reserves = lifted_budget()
    old = json.loads((HERE/'joint_owner_budget_receipt.json').read_text())
    floors = [integrals(m) for m in (4000,16000,64000)]
    bank = source_bank(max(SHELLS))
    frames = [exact_reads(n,bank,row) for n,row in zip(SHELLS,old['measured'],strict=True)]
    native = sum((Counter(f['native']) for f in frames),Counter())
    result={'all_checks_ok':True,'scale':SCALE,'native_operator_receipts':native,
            'reserves':reserves,'integration':floors,'frames':frames}
    (HERE/'triprime_transfer_receipt.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(floors[-1],reserves,native)
    for f in frames:
        print(f['N'],f['counts'],f['prefix_ticks'],f['residual_ticks'],f['prime_payment_ticks'])


if __name__=='__main__':
    main()
