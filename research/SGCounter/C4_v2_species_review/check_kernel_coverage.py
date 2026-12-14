"""Replay omitted C4 v2 kernel operations on the actual probe carriers."""

import json
import sys
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path

from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v2"))
import v2_common as c
from probe_v2_p4_final_solution_countercases import _cyclic_burau_escape_loop_check

ZERO = (0, 0)
ONE = (1, 0)
RAM = (1, 1)
SPLIT = [(1, 2), (2, 1)]


def anchor_transitions():
    anchor = RAM
    prefix = [RAM]
    rows = []
    for prime in [SPLIT[1], SPLIT[0], (3, 0)]:
        child = c.gauss_mul(anchor, prime)
        target = set(c.voronoi_tile_gauss(child))
        lifted, survivors = set(), set()
        carries = carried_survivors = 0
        first_carry = None
        for a in c.voronoi_tile_gauss(anchor):
            strikes = 0
            for t in c.voronoi_tile_gauss(prime):
                raw = c.gauss_add(a, c.gauss_mul(anchor, t))
                quotient, slot = c.gauss_qr(raw, child)
                assert c.gauss_add(c.gauss_mul(child, quotient), slot) == raw
                assert slot not in lifted
                lifted.add(slot)
                hit = c.b_pulse_gauss(prime, raw)
                assert hit == c.b_pulse_gauss(prime, slot)
                strikes += hit
                live = c.coprime_gauss_by_primes(prefix, a) and not hit
                if live:
                    survivors.add(slot)
                if quotient != ZERO:
                    carries += 1
                    carried_survivors += int(live)
                    if first_carry is None:
                        first_carry = dict(raw=raw, carry=quotient, slot=slot)
            assert strikes == 1
        assert lifted == target
        prefix.append(prime)
        assert survivors == {z for z in target if c.coprime_gauss_by_primes(prefix, z)}
        rows.append(dict(anchor=anchor, child=child, slots=len(target), carries=carries,
                         live=len(survivors), live_carries=carried_survivors, example=first_carry))
        anchor = child
    return rows


def stage_transfer(data):
    limit = 500
    samples = [z for z in data["primaries"] if c.gauss_norm(z) <= limit]
    prefix, prime = [RAM, SPLIT[0]], SPLIT[1]
    n = c.gauss_norm(prime)
    radius = Fraction(4)
    def trace(weights, cap, r):
        return sum((w * r**2 / (k*k + r**2) for k, w in weights if k <= cap), Fraction())
    def valuations_weight(z, ps, v):
        e = [e for pi, e in data["factors_map"][z] if pi in ps]
        return 0 if any(h >= 2 for h in e) else v ** len(e)
    rows = []
    for v in [-1, 0, 1]:
        base = [(c.gauss_norm(z), valuations_weight(z, prefix, v)) for z in samples]
        extended = [(c.gauss_norm(z), c.gauss_local_order_sum(v, prefix+[prime], z)) for z in samples]
        lhs = trace(extended, limit, radius)
        def transferred(cap1, cap2):
            return (trace(base, limit, radius)
                    + (v-1)*trace(base, cap1, radius/n)
                    - v*trace(base, cap2, radius/(n*n)))
        assert all(w == valuations_weight(z, prefix+[prime], v) for z, (_, w) in zip(samples, extended))
        assert lhs == transferred(limit//n, limit//(n*n))
        wrong = transferred(limit, limit) - lhs
        assert wrong != 0
        rows.append(dict(v=v, wrong_fixed_clip_minus_direct=float(wrong)))
    # The two one-source updates are conjugates up to units. Their radial sums agree.
    weights = [[(c.gauss_norm(z), valuations_weight(z, [RAM, pi], -1)) for z in samples] for pi in SPLIT]
    assert trace(weights[0], limit, radius) == trace(weights[1], limit, radius)
    mismatches = sum(w1 != w2 for w1, w2 in zip(*weights))
    assert mismatches > 0
    split_sample = [valuations_weight(SPLIT[1], [RAM, pi], -1) for pi in SPLIT]
    assert split_sample == [1, -1]
    m1 = [(c.gauss_norm(z), valuations_weight(z, prefix+[prime], -1)) for z in samples]
    with mp.workdps(60):
        def log_product(r):
            return mp.fsum(w*mp.log1p((r/k)**2) for k, w in m1)
        r = mp.mpf(4)
        direct = trace(m1, limit, radius)
        slope = r*mp.diff(log_product, r)/2
        assert abs(slope - mp.mpf(direct.numerator)/direct.denominator) < mp.mpf("1e-55")
    return dict(cap=limit, row_count=len(samples), radius=4, extended_cofactor_caps=[100, 20],
                channels=rows, equal_norm_split_different_weights=mismatches,
                weights_at_2_plus_i=split_sample, conjugate_radial_difference=0,
                finite_signed_log_slope_agrees_to_55_decimal_places=True)


def bounded_fold():
    w, tile = (0, 5), (-5, 5)
    pairs = [(c.gauss_qr(a, tile)[1], c.gauss_qr(c.gauss_add(a, w), tile)[1])
             for a in c.voronoi_tile_gauss(w)]
    all_slots = [z for pair in pairs for z in pair]
    assert len(set(all_slots)) == len(all_slots) == 50
    def sign(z):
        return 2*c.b_pulse_gauss(RAM, z) - 1
    assert all(sign(x) == -sign(y) for x, y in pairs)
    clip = []
    for cap in [4, 9]:
        inside = [[z for z in pair if c.gauss_norm(z) <= cap] for pair in pairs]
        singles = [group[0] for group in inside if len(group) == 1]
        balance = sum(sign(z) for z in singles)
        assert balance == sum(sign(z) for z in all_slots if c.gauss_norm(z) <= cap)
        clip.append([cap, sum(len(g) == 2 for g in inside), len(singles), balance])
    sums = [sum(sign(z)*c.b_pulse_gauss(pi, z) for z in all_slots) for pi in [SPLIT[0], RAM]]
    assert clip == [[4, 0, 13, 5], [9, 4, 21, -3]] and sums == [0, 25]
    return dict(clip_cap_complete_single_balance=clip, split_and_ramified_weighted_sums=sums)


def coordinates_and_histories(data):
    anchor = (-5, 5)
    def histories(e):
        squares = c.prime_ex_registers(e)[1]
        ways = [1] + [0]*squares
        for part in range(1, squares+1):
            for k in range(part, squares+1):
                ways[k] += ways[k-part]
        return ways[squares]
    counts = Counter()
    checked = nonzero_carries = 0
    for z in data["primaries"]:
        wave, slot = c.gauss_qr(z, anchor)
        assert c.gauss_add(c.gauss_mul(anchor, wave), slot) == z and 2*c.gauss_norm(slot) <= c.gauss_norm(anchor)
        fs = data["factors_map"][z]
        count = prod(histories(e) for _, e in fs)
        assert (count > 1) == any(e == 4 or e >= 6 for _, e in fs)
        counts[count] += 1
        for pi, _ in fs:
            q, rem = c.gauss_qr(z, pi)
            q2, r2 = c.gauss_qr(z, c.gauss_mul(pi, pi))
            carry, carry_rem = c.gauss_qr(r2, pi)
            assert c.gauss_add(c.gauss_mul(q2, c.gauss_mul(pi, pi)), r2) == z
            assert c.gauss_add(c.gauss_mul(carry, pi), carry_rem) == r2
            assert rem == carry_rem == ZERO
            assert c.gauss_mul(q, pi) == z
            assert q == c.gauss_add(c.gauss_mul(q2, pi), carry)
            nonzero_carries += carry != ZERO
            checked += 1
    first = next(z for z in data["primaries"] if any(histories(e)>1 for _, e in data["factors_map"][z]))
    assert first == (4, 0) and data["factors_map"][first] == [(RAM, 4)]
    try:
        c.gauss_qr((3, 4), ZERO)
    except ZeroDivisionError:
        zero_outcome = "ZeroDivisionError"
    else:
        zero_outcome = "returned a value"
    assert zero_outcome == "ZeroDivisionError"
    return dict(rows=len(data["primaries"]), row_owner_coordinates=checked,
                nonzero_second_clock_carries=nonzero_carries, with_extra_histories=sum(counts.values())-counts[1],
                history_multiplicity_histogram=dict(sorted(counts.items())),
                first_extra=dict(z=first, history_count=histories(4), species=data["species14_map"][first]),
                zero_anchor_outcome=zero_outcome)


def bilateral():
    rows = []
    for w, ps in [(30, [2,3,5]), (210, [2,3,5,7])]:
        for e in range(w, w+12, 2):
            row = _cyclic_burau_escape_loop_check(w, ps, e)
            assert row["K_cyclic"] == prod(p - (1 if e % p == 0 else 2) for p in ps)
            rows.append(dict(W=w, E=e, rail=e%12, K=row["K_cyclic"], energy=row["E_quad_cyclic"]))
    return rows


def ideal_power_addresses():
    bound = 4000
    rational = c.rational_primes_and_factorizations(bound)["primes"]
    ideals = c.d23_prime_ideals_up_to(bound, rational)
    seen = set()
    radial = Counter()
    probe_radial = Counter()
    for pid in ideals:
        pk = c.ideal_norm(pid)
        while pk <= bound:
            probe_radial[pk, c.ideal_norm(pid)] += 1
            pk *= c.ideal_norm(pid)
        address = pid
        target_norm = c.ideal_norm(pid)
        while target_norm <= bound:
            assert c.is_valid_ideal_hnf(23, *address)
            assert c.ideal_norm(address) == target_norm and address not in seen
            seen.add(address)
            radial[target_norm, c.ideal_norm(pid)] += 1
            address = c.ideal_mul_hnf(23, address, pid)
            target_norm *= c.ideal_norm(pid)
    assert radial == probe_radial
    p, q = c.d23_prime_ideals_of_p(2)
    targets = [c.ideal_mul_hnf(23, a, b) for a,b in [(p,p),(p,q),(q,q)]]
    assert len(set(targets)) == 3 and all(c.ideal_norm(x) == 4 for x in targets)
    assert targets[0] in seen and targets[1] not in seen and targets[2] in seen and radial[(4,2)] == 2
    return dict(prime_ideals=len(ideals), distinct_power_addresses=len(seen), radial_bins=len(radial),
                norm4_square_mixed_square=targets)


def square_backbone():
    # Test the rational-character factor on its declared support at s = 1.
    rows = []
    primes = c.rational_primes_and_factorizations(29)["primes"]
    for conductor, character in [(4, c.chi4), (3, c.chi3), (23, c.chi23)]:
        support = [p for p in primes if character(p) in [-1, 1]]
        whole = prod(1/(1-Fraction(character(p), p)) for p in support)
        spine = prod(1+Fraction(character(p), p) for p in support)
        backbone = prod(1/(1-Fraction(1, p*p)) for p in support)
        assert whole == spine*backbone
        exceptional = [p for p in primes if character(p) == 0]
        assert len(exceptional) == 1
        p = exceptional[0]
        excess = 1/(1-Fraction(1, p*p)) - 1
        rows.append(dict(conductor=conductor, exceptional_prime=p,
                         wrong_local_backbone_excess=str(excess)))
    return rows


def eisen_corners():
    count = nonzero = square_rounding_fails = 0
    example = None
    for beta in [(2, 0), (2, 1), (3, 1), (5, 0)]:
        n = c.eisen_norm(beta)
        for x in range(-6, 7):
            for y in range(-6, 7):
                z = (x, y)
                p, q = c.eisen_mul(z, c.eisen_conj(beta))
                def remainder(quotient):
                    return c.gauss_sub(z, c.eisen_mul(quotient, beta))
                corners = [(p//n+i, q//n+j) for i,j in [(0,0),(1,0),(0,1),(1,1)]]
                best = min(corners, key=lambda k: c.eisen_norm(remainder(k)))
                r = remainder(best)
                assert 3*c.eisen_norm(r) <= n and c.gauss_add(c.eisen_mul(best, beta), r) == z
                assert (c.eisen_div_exact(z,beta) is not None) == (r == ZERO)
                naive = ((2*p+n)//(2*n), (2*q+n)//(2*n))
                if 3*c.eisen_norm(remainder(naive)) > n:
                    square_rounding_fails += 1
                    if example is None or c.eisen_norm(z) < c.eisen_norm(example["z"]):
                        example = dict(z=z, beta=beta, hex_remainder=r, square_rounding_remainder=remainder(naive))
                count += 1
                nonzero += r != ZERO
    assert square_rounding_fails > 0
    return dict(divisions=count, nonzero_remainders=nonzero, square_rounding_bound_violations=square_rounding_fails,
                example=example)


if __name__ == "__main__":
    data = c.gauss_primes_and_factorizations(10000)
    result = dict(voronoi_continuation=anchor_transitions(), radial_step=stage_transfer(data),
                  weighted_bisection=bounded_fold(), coordinates_and_histories=coordinates_and_histories(data),
                  rational_bilateral=bilateral(), d23_powers=ideal_power_addresses(), eisenstein=eisen_corners(),
                  rational_character_square_backbone=square_backbone())
    print(json.dumps(result, indent=2, sort_keys=True))
