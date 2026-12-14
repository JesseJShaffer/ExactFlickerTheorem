#!/usr/bin/env python3
"""Exact Newton depth, reflected arms and prefix transfer on physical waves."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_joint_prime_placement import (NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR,
                                         NEGATIVE_PIVOT_TOP, VAUGHAN_CUTS, XI, interval)
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_quintet_pair_reweight import charge_profile
from verify_reciprocal_depth_moment import SHELLS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes
from verify_vaughan_factor_axes import cutoff, finite_gates, largest_axis
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import placed_axes

HERE = Path(__file__).resolve().parent


def grid(x, W, p):
    t, r = divmod(x, W)
    u, rem = divmod(x, p)
    assert W*t + r == p*u + rem == x
    assert rem == (r + t*(W % p)) % p
    assert pulse(p, x) == int(rem == 0)
    return [t, r, u, rem]


def newton(N, bank):
    W, _, _, ruler, _ = anchor_for_shell(N)
    k, F, slot = ruler
    assert F+slot == N < F*(k+1) and N < 2*k*F
    plog, wheel = 0, 1
    for p in bank:
        if wheel*p > N:
            break
        wheel *= p
        plog += 1
    assert W == wheel and plog+1 <= k
    L, U = N*N, N*(N+2)
    hits = proper_flicker_rows(N, bank)
    occurrences = Counter()
    kinds = Counter()
    for x in range(L+1, U+1):
        labels = profile_from_flicker(x, hits.get(x, ()))
        assert labels == profile(x, bank)
        kinds[exact_species(labels)] += 1
        for p, e in labels:
            occurrences[p] += e
            assert grid(x, W, p)[3] == 0
    # Include zero rows for every proper source even when it does not fire.
    # A larger p with any hit must already have been read on a residual.
    all_sources = set(occurrences) | {p for p in bank if p <= N}
    floor_counts = Counter()
    lost, lost_deep, case = 0, 0, None
    for p in sorted(all_sources):
        j, rung = 0, 1
        while rung <= U//p:
            j += 1
            rung *= p
            v = U//rung - L//rung
            floor_counts[p] += v
            if rung > N:
                lost += v
                if j > 1:
                    lost_deep += v
                    if case is None and v:
                        first = rung*(1+L//rung)
                        case = {'N': N, 'x': first, 'p': p, 'depth_at_least': j,
                                'rung': rung, 'tuple': grid(first, W, rung)}
        assert rung <= U < rung*p and floor_counts[p] == occurrences[p]
    # Independent product identity, without a logarithmic approximation.
    off = prod(range(L+1, U+1))
    on = prod(p for p, n in occurrences.items() for _ in range(n))
    assert off == on
    return {'N': N, 'W': W, 'flog_factorial_slot': ruler, 'plog': plog,
            'euler_width_den': k*F, 'shell_product_bits': on.bit_length(),
            'species': kinds, 'sources': len(occurrences), 'total_rungs': sum(occurrences.values()),
            'omitted_if_capped_at_N': lost, 'omitted_repeated_rungs': lost_deep,
            'read': case}


def mirror(N, W, hits, Y):
    T, U = N*(N+1), N*(N+2)
    late = tuple(p for p,e in profile_from_flicker(T, hits[T]) if p > Y)
    k = 1
    top = Y+1
    while top <= T:
        k += 1
        top *= Y+1
    assert len(late) < k
    reconstructed = {j*p for p in late if p % 2 for j in range(1,(N-1)//p+1)}
    common = set()
    same_owner = common_labels = distinct_arms = 0
    for r in range(1, N):
        lower, upper = T-r, T+r
        assert N*N < lower < T < upper < U
        a, b = hits.get(lower, ()), hits.get(upper, ())
        if a and b:
            same_owner += int(a[0] == b[0])
            distinct_arms += int(a[0] != b[0])
            for p in a:
                if p > Y and p % 2 and p in b:
                    common.add(r)
                    common_labels += 1
                    assert p in late and pulse(p, r)
    # A common prime exceeding N cannot divide the nonzero radius.
    assert common == reconstructed
    cap = (k-1)*((N-1)//(Y+1))
    assert len(common) <= cap
    return {'pronic': T, 'separate_right_endpoint': U, 'threshold': Y, 'k': k,
            'late_labels': late, 'both_composite_different_first': distinct_arms,
            'both_composite_same_first': same_owner, 'common_late_hits': common_labels,
            'common_late_union': len(common), 'uniform_cap': cap}


def replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, ruler[0])
    cumulative = [0]
    for value in convolve_shifts(axes):
        cumulative.append(cumulative[-1]+value)
    L, last = N*N, len(cumulative)-1
    assert cumulative[-1] == prod(axes)
    hits = proper_flicker_rows(N, bank)
    c38, c48 = cutoff(N,Q(19,50)), cutoff(N,Q(12,25))
    phases = mirror(N, W, hits, c38)
    limits, first, accepts = finite_gates(N)
    qlo, qhi, bcap, kfloor = (cutoff(N,e) for e in
        (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR))
    cuts = (tuple(cutoff(N,e) for e in VAUGHAN_CUTS), (2,3), (7,3))
    D = cutoff(N,Q(1,500))
    sums = [defaultdict(Counter) for _ in cuts]
    counts = [Counter() for _ in cuts]
    samples = {}
    quintets = Counter()
    channels = Counter()
    carry_cases = Counter()
    first_order = 0
    for x, raw in hits.items():
        if len(raw) < 4:
            continue
        off = x-L
        w = cumulative[min(last,off)] - cumulative[min(last,max(0,off-H))]
        if not w:
            continue
        if len(raw) == 5 and prod(raw) == x:
            # Every signed flag is read on the original tuple. The arms
            # count as two marks even where their source labels coincide.
            quintets['physical'] += 1
            q, r, a, b, t = raw
            if q > 3:
                assert (x*x-(x % W)*(x % W)) % (4*W) == 0
                assert x*x % 24 == 1
                base, rem = divmod(x,24)
                for p in raw:
                    assert (x*p*p)//24 == p*p*base+((p*p-1)*rem)//24
                quintets['mod24_checked'] += 1
            if q > c38 or r > c48:
                key = 'first' if q > c38 else 'second'
                quintets[key] += 1
                plus = sum(max(score,0) for d,e,j,k,score in paired_faces(N, raw))
                assert plus == 6
                if q > c38:
                    assert all(i*j <= N for i,j in combinations(raw,2))
                assert profile(x,bank) == [(p,1) for p in raw]
                if key not in samples:
                    samples[key] = {'x':x, 'labels':raw, 'grid':grid(x,W,q*r)}
            if quintets['physical'] <= 64:
                # Lower power brackets and the same five rows without weights.
                ticks = [max(j for j in range(33) if prod([N+1]*j) <= prod([p]*32)) for p in raw]
                assert sum(ticks) < 64
                charge_profile([Q(50*j,32)-20 for j in ticks])
                quintets['independent_power_ticks'] += 1
        if not any(qlo < p <= qhi for p in raw[:-3]):
            continue
        labels = profile_from_flicker(x,raw)
        for quad in combinations(raw,4):
            q,r,a,b = quad
            B = r*a*b
            K = q*B
            if not qlo < q <= qhi or B > bcap or K <= kfloor:
                continue
            reduced = tuple((p,e-(p in quad)) for p,e in labels if e > (p in quad))
            for c,e in reduced:
                if e != 1 or pulse(c*c,x):
                    continue
                C0 = K*c
                z = x//C0
                rest = tuple(p for p,_ in reduced if p != c)
                assert z*C0 == x and z == prod(p for p,d in reduced if p != c for _ in range(d))
                terms = signed_divisors(rest)
                axis = largest_axis((*quad,c),limits[0],first)[0]
                def supported(j):
                    return (bool(placed_axes(N,B,q,j,c,limits,0))
                            or accepts(axis, C0*j, owner_safe=True))
                # Check the all-rank identity against a direct signed valuation sum.
                assert sum(s for _,s in terms) == int(z == 1)
                for idx, (A,C) in enumerate(cuts):
                    if c <= C:
                        continue
                    ct, led = counts[idx], sums[idx]
                    fits = supported(A)
                    kind = 'supported' if fits else 'outside'
                    ct[kind] += 1
                    ct['z_unit'] += int(z == 1)
                    if fits:
                        assert C0 <= L and z > 1
                    forward = sum(s for j,s in terms if j > A and not supported(j))
                    low = sum(s for j,s in terms if j <= A or supported(j))
                    assert forward == int(z == 1)-low
                    if fits:
                        assert low == sum(s for j,s in terms if supported(j))
                    elif z > 1:
                        assert not any(j > A and supported(j) for j,s in terms)
                        if rest[0]*rest[0] > A:
                            predicted = sum(p <= A for p in rest)-1
                            assert forward == predicted
                            ct['above_square'] += 1
                            ct['above_square_positive'] += int(predicted > 0)
                    if not fits and supported(D):
                        assert z > 1 and C0 <= L
                        prefix_score = sum(s for j,s in terms if j <= D)
                        shifted = -sum(s for j,s in terms if D < j <= A)
                        assert shifted == forward + prefix_score
                        if rest[0]*rest[0] > A:
                            assert shifted == sum(D < t <= A for t in rest) >= 0
                        if shifted < 0:
                            assert rest[0]*rest[0] <= A
                        ct['middle'] += 1
                        ct['middle_unit_removed'] += int(A < rest[0])
                        ct['middle_positive'] += int(shifted > 0)
                        ct['middle_negative'] += int(shifted < 0)
                        led['middle_short_prefix'][c] += w*prefix_score
                        led['middle_lifted'][c] += w*shifted
                    elif not fits:
                        ct['far'] += 1
                        led['far'][c] += w*forward
                        if idx == 0 and z > 1 and A < rest[0]:
                            assert sum(e for t,e in reduced if t != c) < 21
                    if rest:
                        p = rest[0]
                        folded = sum(-s for j,s in signed_divisors(rest[1:])
                                     if (j <= A or supported(j)) and p*j > A and not supported(p*j))
                        assert folded == forward
                        if p*p > A:
                            assert sum(s for j,s in terms if j > A) == sum(i <= A for i in rest)-1
                    if forward:
                        ct[kind+'_nonzero'] += 1
                        led[kind][c] += w*forward
                        led['original'][c] += w*forward
                        for j,rank in divisor_rotor_labels(rest):
                            if j > A and not supported(j):
                                channels[f'{idx}_{kind}_{rank%4}_{x%12}_{x%4}'] += 1
                    if z > 1 and idx == 0 and first_order < 256:
                        assert labels == profile(x,bank)
                        assert w == address_weight(x,L,H,axes)
                        first_order += 1
                    example = kind + ('_unit' if z == 1 else '_nonzero' if forward else '_zero')
                    if idx == 0 and example not in samples:
                        samples[example] = {'x':x,'quad':quad, 'c':c,'z':z,'score':forward,
                                            'grid':grid(x,W,C0), 'depths':labels,'A':A}
                    if z > 1 and c > 1 and idx == 0 and forward:
                        p = rest[0]
                        u0 = x-C0
                        assert pulse(C0,x) == pulse(C0,u0) == 1
                        assert pulse(C0*p,x) == 1 and pulse(C0*p,u0) == 0
                        assert u0 % (C0*p) == u0 % C0 + C0*((u0//C0) % p)
                        carry_cases[kind] += 1
    reports = []
    for i,led in enumerate(sums):
        assert led['original'] == Counter({p:led['outside'][p]+led['supported'][p]
                                          for p in set(led['outside'])|set(led['supported'])})
        for t in set(led['outside'])|set(led['middle_lifted'])|set(led['far']):
            assert led['outside'][t]+led['middle_short_prefix'][t] == led['middle_lifted'][t]+led['far'][t]
        reports.append({'D':D,'cut':cuts[i], 'counts':counts[i],
                        'signed_ticks':{k:interval(v) for k,v in sorted(led.items())}})
    return {'N':N, 'H':H, 'W':W, 'flog_factorial_slot':ruler, 'denominator':H*prod(axes)*SCALE,
            'mirrored':phases, 'quintets':quintets, 'scores':reports, 'examples':samples,
            'rotor_mod12_mod4':channels, 'carry_controls':carry_cases, 'independent_reads':first_order}


def interval_cases():
    # Include exact ties, different truncations and signed negative controls.
    cases = Counter()
    bank = source_bank(37)
    for count in range(1,7):
        for labels in combinations(bank,count):
            terms = signed_divisors(labels)
            for A in (2,9,11,24,49,81,169):
                for D in (1,cutoff(A,Q(1,2)),A):
                    high = sum(y for a,y in terms if a > A)
                    add = sum(y for a,y in terms if a <= D)
                    middle = -sum(y for a,y in terms if D < a <= A)
                    assert high + add == middle
                    if A < labels[0]*labels[0]:
                        assert middle == sum(D < t <= A for t in labels)
                    cases['positive' if middle > 0 else 'negative' if middle < 0 else 'zero'] += 1
    assert cases['negative'] and cases['positive']
    return cases


def main():
    bank = source_bank(max(SHELLS))
    tiers = [newton(n,bank) for n in (6,30,210,2310,30030)]
    frames = [replay(n,bank) for n in SHELLS]
    native = {'atom_factorial_sum':sum(t['total_rungs'] for t in tiers),
              'pronic_shared_label_cut':sum(f['mirrored']['common_late_union'] for f in frames),
              'vaughan_all_rank_transfer':sum(s['counts']['outside']+s['counts']['supported']
                                             for f in frames for s in f['scores']),
              'lifted_quotient_remainder_identity':sum(sum(f['carry_controls'].values()) for f in frames)}
    out = {'all_checks_ok':True,'scale':SCALE,'native_operator_receipts':native,
           'interval_cases':interval_cases(),'newton':tiers,'frames':frames}
    (HERE/'newton_prefix_transfer_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(native)
    for f in frames:
        print(f['N'],f['quintets'],f['mirrored'],f['scores'][0]['counts'])


if __name__ == '__main__':
    main()
