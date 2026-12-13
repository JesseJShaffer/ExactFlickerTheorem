#!/usr/bin/env python3
"""Direct the pair estimate after reflecting its two-axis cap collar."""

from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path
import sys

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import mask_upper, replay_head, short_triple_ceiling
from verify_mask_prefix_carry import single_credit
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import (
    MESH, SCALE, THETA, buchstab_mass_enclosure, dickman_enclosure, integer_power,
)
from verify_quintet_physical_debit import upper_ticks
from verify_reciprocal_stationary_carry import level_range, proth_near, short_level
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
OLD_CAP = Fraction(161, 200)
NEW_CAP = Fraction(4, 5)
EXTRA_CAP = Fraction(39, 50)
TERMINAL = 1 - THETA
FIRST_AXIS_OFFSET = Fraction(94, 125)
SHORT_CAP = Fraction(297, 1000)
GUARDED_INTERCEPT = Fraction(18, 13) - Fraction(877, 3250)


def upper_room(axis, side, used, head):
    # Below depth one the unshifted quadratic mask still applies.
    _, p1, first_level = axis
    a0, a1 = side
    room = first_level - a1
    if a1 > SHORT_CAP:
        return room
    room = max(room, 1 - p1)
    generic = 1 - head + short_level(1 - head) - used
    tested = GUARDED_INTERCEPT + Fraction(9, 13) * a0 - used
    if max(generic, tested) > head:
        room = max(room, generic, tested)
    return room


def star_partition(lo, hi, shape, densities):
    ng, nx, ny = shape
    dg = (hi - lo) / ng
    debit = 0
    choices = [0, 0, 0]
    for i in range(ng):
        g0, g1 = lo + i * dg, lo + (i + 1) * dg
        h0, h1 = 1 - g1, 1 - g0
        q_axis = g0, g1, level_range(g0, g1)[0]
        for j in range(nx):
            z0, z1 = Fraction(j, nx), Fraction(j + 1, nx)
            x0, x1 = z0 * (h0 - THETA), z1 * (h1 - THETA)
            a0, a1 = h0 * (1 - z1) + THETA * z1, h1 * (1 - z0) + THETA * z0
            v0, v1 = min(x0, a0), min(x1, a1)
            if v1 == 0:
                continue
            r_axis = 1 - x1, 1 - x0, level_range(1 - x1, 1 - x0)[0]
            jacobian = 2 * dg * (h1 - THETA) * v1 / (nx * ny)
            for k in range(ny):
                y0, y1 = k * v0 / ny, (k + 1) * v1 / ny
                p_axis = 1 - y1, 1 - y0, level_range(1 - y1, 1 - y0)[0]
                b0, b1 = max(a0, h0 - y1), h1 - y0
                used = 1 + h1 - x0 - y0
                first_branch = g0 - FIRST_AXIS_OFFSET + x0 + 3 * y0 / 4
                rooms = (
                    max(first_branch, upper_room(p_axis, (a0, a1), used, a1)),
                    upper_room(r_axis, (b0, b1), used, a1),
                    upper_room(q_axis, (a0 + b0, a1 + b1), used, a1),
                )
                room = max(rooms)
                assert room > 0 and THETA <= a0 <= a1 and a0 <= b0 <= b1
                choices[rooms.index(room)] += 1
                debit += upper_ticks(jacobian * mask_upper(room, a0, densities) / (a0 * b0))
    return {"lo": str(lo), "hi": str(hi), "upper_ticks": debit, "axis_panels": choices}


def schedules():
    rho = dickman_enclosure(8 * MESH)[1]
    mass = buchstab_mass_enclosure(8 * MESH)[1]
    densities = rho, mass
    shape = (58, 64, 16)
    caps = (EXTRA_CAP, NEW_CAP, OLD_CAP, TERMINAL)
    sectors = [star_partition(a, b, shape, densities) for a, b in zip(caps, caps[1:])]
    original_stationary = json.loads((HERE / "reciprocal_stationary_carry_receipt.json").read_bytes())
    bound = next(row for row in original_stationary["bounds"]["schedules"]
                 if row["high_pivot"] == str(OLD_CAP) and row["low_pivot"] == "6/25")
    original_reciprocal = json.loads((HERE / "reciprocal_collar_pivot_receipt.json").read_bytes())
    old = next(row for row in original_reciprocal["bounds"]["schedules"] if row["cap"] == str(OLD_CAP))
    schedules_payload = (HERE / "guarded_mask_carry_receipt.json").read_bytes()
    former = json.loads(schedules_payload)["bounds"]["schedules"]
    short_loss = single_credit(160, OLD_CAP) - single_credit(160, NEW_CAP)
    new_triples = {str(cap): short_triple_ceiling(cap, 512, densities) for cap in caps[:-1]}
    options = []
    for k, cap in enumerate(caps[:-1]):
        pairs = sum(s["upper_ticks"] for s in sectors[k:])
        triples = new_triples[str(cap)]
        record = {"cap": str(cap), "pair_upper_ticks": pairs, "triple_upper_ticks": triples}
        if cap in (OLD_CAP, NEW_CAP):
            gain = bound["high_pair_debit_ticks"] + old["short_triple_debit_ticks"] - pairs - triples
            if cap == NEW_CAP:
                gain -= old["further_credit_ticks"] + short_loss
            record["change_in_allowed_residual_ticks"] = gain
            record["schedules"] = {row["cut"]: row["strict_residual_ceiling_ticks"] + gain for row in former}
        options.append(record)
    block_limit = block_comparison(former, options)
    return {"scale": SCALE, "grid": shape, "sectors": sectors, "plans": options,
            "guarded_receipt_sha256": hashlib.sha256(schedules_payload).hexdigest(), "block_limit": block_limit,
            "old_pair_ticks": bound["high_pair_debit_ticks"], "short_credit_loss_ticks": short_loss}


def block_comparison(former, options):
    negative_complete = Fraction(57, 100) * ((4 - Fraction(65, 18)) / 6 + Fraction(5, 96))
    high_minimum_positive = Fraction(72, prod(range(1, 6)) * prod(range(1, 5)))
    loss = negative_complete + high_minimum_positive
    assert loss == Fraction(2639, 28800)
    rows = {}
    for plan in former:
        cut = plan["cut"]
        floor = sum(plan["rank_three_credit_ticks"]) - upper_ticks(loss)
        ceiling = max(r["schedules"][cut] for r in options if "schedules" in r)
        assert floor > ceiling
        rows[cut] = {"remainder_average_floor_ticks": floor, "largest_ceiling_ticks": ceiling}

    log3_over_2_lower = Fraction(2, 5)
    log2_lower = Fraction(2, 3) + Fraction(2, 81)
    assert log3_over_2_lower > Fraction(11, 20) * Fraction(5, 2) - 1
    assert log2_lower > max(Fraction(11, 20) * 3 - 1, Fraction(1, 2) + Fraction(7, 40))
    assert 17 <= 1 / THETA - 1
    macro_high_upper = -Fraction(11, 20) + THETA / prod(range(1, 18))
    shift = json.loads((HERE / "stationary_shift_frontier_receipt.json").read_bytes())["scalar_enclosure"]
    assert shift["scale"] == SCALE
    low = next(p["low_charge_upper_ticks"] for p in former if p["cut"] == "6/25")
    target = -low - 2 * shift["ticks"]["54"]
    assert upper_ticks(macro_high_upper) < target
    return {"complementary_remainder_loss": str(loss), "old_remainders": rows,
            "whole_signed_bank": {"low_cut": "6/25", "strict_target_ticks": target,
                                  "macro_upper": str(macro_high_upper),
                                  "macro_margin_lower_ticks": target - upper_ticks(macro_high_upper)}}


def certified_sources(bits, exponents):
    factors, witnesses = [], []
    for exponent in exponents:
        root = 1 << int(bits * exponent)
        p, witness = proth_near(root)
        factors.append(p)
        witnesses.append(witness)
    return factors, witnesses


def physical_profile(factors, witnesses):
    x = prod(factors)
    N = isqrt(x)
    H = 30030 * (N // 30030)
    W = 30030
    assert N * N < x <= N * (N + 2) and max(factors) <= N
    assert len(set(factors)) == len(factors)
    assert all(p * p <= x and pulse(p, x) and not pulse(p * p, x) for p in factors)
    head = replay_head(N)
    assert min(factors) > head
    ruler = factorial_ruler(N)
    start = max(N * N, x - H)
    assert start - N * N <= sum(k - 1 for k in shift_axes(N, H, ruler[0]))
    assert start < x <= start + H <= N * (N + 2)
    return {"N": N, "address": x, "wave": x // W, "slot": x % W, "W": W,
            "frame": [start, start + H], "ruler": ruler, "head": head,
            "depths": [(p, 1) for p in factors], "proth_witnesses": witnesses,
            "rotor_mod12_mod4": [len(factors) % 4, x % 12, x % 4]}


def pair_collar_control():
    bits = 1381
    factors, witnesses = certified_sources(bits, [Fraction(i, 1000) for i in (847, 151, 152, 420)])
    t, witness = proth_near((1 << (2 * bits)) // prod(factors))
    factors.append(t)
    witnesses.append(witness)
    q, r, p, s, t = factors
    e = s * t
    record = physical_profile(factors, witnesses)
    N, x = record["N"], record["address"]
    long_cap = 1 << (bits * 199 // 200 - 1)
    assert r < p < q and r < min(s, t) and N < q * r * p
    assert integer_power(long_cap, 200) <= integer_power(N, 199) < integer_power(q * r, 200)
    assert long_cap < q * r <= q * p <= N and N < r * e and long_cap * (r * e) <= N * (N + 2)
    assert x == q * r * p * e == (r * e) * (q * p)
    b = 2
    marks = []
    start, end = record["frame"]
    for address in (start, x, end):
        native_q, native_r = divmod(address, r * e)
        lifted_q, lifted_r = divmod(address, r * e * b)
        assert lifted_q == native_q // b and lifted_r == native_r + (r * e) * (native_q % b)
        marks.append({"address": address, "wave": address // record["W"], "slot": address % record["W"],
                      "u_cof": native_q, "rem": native_r, "lifted_cof": lifted_q, "lifted_rem": lifted_r})
    assert pulse(q * r * p, x) == pulse(r * e, x) == 1
    assert not pulse(r * e * b, x) and marks[1]["rem"] == 0 < marks[1]["lifted_rem"]
    return {**record, "pivot": q, "least_source": r, "larger_short_source": p, "cap": long_cap,
            "original_divisor": q * r * p, "original_cofactor": e, "reflected_divisor": r * e,
            "reflected_cofactor": q * p, "mask": b, "reads": marks}


def fourth_face_control():
    bits = 2101
    exponents = [Fraction(i, 10000) for i in (7720, 543, 549, 555, 561, 567)]
    factors, witnesses = certified_sources(bits, exponents)
    u, witness = proth_near((1 << (2 * bits)) // prod(factors))
    factors.append(u)
    witnesses.append(witness)
    q, r, *tail = factors
    record = physical_profile(factors, witnesses)
    N, x = record["N"], record["address"]
    A, D = (r, *tail), N // q
    Z = record["head"]
    assert min(A) == r and (Z + 1) * (Z + 1) * (Z + 1) * (Z + 1) <= D
    assert D < (Z + 1) * (Z + 1) * (Z + 1) * (Z + 1) * (Z + 1)
    counts = [0] * 5
    for d, k in divisor_rotor_labels(tuple(tail)):
        if d <= D < r * d:
            assert k < len(counts) and pulse(q * d, x)
            counts[k] += 1
    full = sum(1 - 2 * (k % 2) for d, k in divisor_rotor_labels(A) if d <= D)
    assert full == sum((1 - 2 * (k % 2)) * count for k, count in enumerate(counts))
    balanced = sum(1 - 2 * (k % 2) for d, k in divisor_rotor_labels(A) if d <= N < q * d)
    assert balanced == -2 * full and counts[4] == 1
    star = counts[1]
    triples = sum(prod(labels) <= D for labels in combinations(tail, 3))
    assert balanced <= 2 * (star + triples)
    return {**record, "pivot": q, "least_source": r, "short_cap": D, "crossing_counts": counts,
            "balanced_score": balanced, "positive_catalogue_cap": 2 * (star + triples)}


def signed_bank_replay():
    sizes = (20887, 117091, 510510)
    bank = source_bank(sizes[-1])
    replay = []
    for N in sizes:
        W, H, _, ruler, _ = anchor_for_shell(N)
        head, low = replay_head(N), cutoff(N, Fraction(6, 25))
        shifts = convolve_shifts(shift_axes(N, H, ruler[0]))
        prefix = [0]
        for count in shifts:
            prefix.append(prefix[-1] + count)
        bounds = [[0, 0] for _ in range(3)]
        counts = [0, 0, 0]
        example = None
        for x, raw in proper_flicker_rows(N, bank).items():
            factors = profile_from_flicker(x, raw)
            if len(factors) < 3 or factors[0][0] <= head or factors[-1][0] > N:
                continue
            if len(factors) % 2 == 0 or any(depth != 1 for _, depth in factors):
                continue
            labels = tuple(p for p, _ in factors)
            pivots = [q for q in labels if q > low]
            pos = x - N * N
            weight = prefix[min(len(shifts), pos)] - prefix[max(0, min(len(shifts), pos - H))]
            if not pivots or not weight:
                continue
            score = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
            for q in pivots:
                assert pulse(q, x)
                arm = 1 if q * (head + 1) >= N + 2 else 2
                assert arm == 2 or score == -2
                score_ticks(score, q, weight, bounds[0])
                score_ticks(score, q, weight, bounds[arm])
                counts[0] += 1
                counts[arm] += 1
                if arm == 1 and example is None:
                    example = {"x": x, "wave": x // W, "slot": x % W, "pivot": q,
                               "u_cof": x // q, "rem": x % q, "depths": factors,
                               "rotor_mod12_mod4": [len(labels) % 4, x % 12, x % 4]}
        assert bounds[0] == [x + y for x, y in zip(bounds[1], bounds[2])]
        scale = H * prefix[-1] * SCALE
        enclosure = [[left * 10**6 // scale, -(-right * 10**6 // scale)] for left, right in bounds]
        replay.append({"N": N, "W": W, "H": H, "head": head, "ruler": ruler, "pivot_counts": counts,
                       "full_terminal_and_nonterminal": enclosure, "terminal_example": example})
    print(json.dumps(replay, sort_keys=True))


def main():
    collar = pair_collar_control()
    rank4 = fourth_face_control()
    bounds = schedules()
    receipt = {"all_checks_ok": True, "native_operator_receipts": {
        "two_axis_cap_crossings": 2, "reflected_endpoint_shear_reads": len(collar["reads"]),
        "missing_marker_phase_false_hit": 1, "negative_four_label_faces": rank4["crossing_counts"][4],
        "same_carrier_block_comparisons": len(bounds["block_limit"]["old_remainders"])},
        "native_declarations": ["reciprocal_pair_collar_clip", "reciprocal_pair_mask_support",
                                "reciprocal_fifth_birth_collar_bound"],
        "controls": [collar, rank4], "bounds": bounds}
    (HERE / "reciprocal_pair_collar_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(bounds, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--signed-bank"]:
        signed_bank_replay()
    else:
        main()
