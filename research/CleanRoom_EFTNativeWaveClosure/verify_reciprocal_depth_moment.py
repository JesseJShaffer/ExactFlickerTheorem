#!/usr/bin/env python3
"""Enclose the reciprocal high-depth debit and replay placed Flicker faces."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import THETA, modular_power
from verify_quintet_physical_debit import SCALE, upper_ticks
from verify_reciprocal_stationary_carry import level_range, proth_near, short_level
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
XI = Q(2, 25)
RESERVE = Q(1, 1000)
AXIS_CAP = 1 - RESERVE
WIDTH = Q(1, 100)
RANKS = (11, 13, 15)
SHELLS = (20887, 117091, 510510)
CUTOFFS = tuple(sorted({Q(i, 100) for i in range(1, 100)} | {Q(297, 1000), Q(347, 1000)}))
axis_level = lru_cache(maxsize=None)(short_level)


@lru_cache(maxsize=None)
def face_integral_upper(e, j, degree):
    """Integrate a quadratic reciprocal upper polynomial on the simplex."""
    length = e - j * THETA
    assert length > 0
    z = length / (THETA + length)
    square = z * z
    coefficients = [Q(1)]
    for _ in range(j):
        next_coefficients = [Q(0)] * (len(coefficients) + 2)
        for index, value in enumerate(coefficients):
            next_coefficients[index] += value
            next_coefficients[index + 1] -= (z + square) * value
            next_coefficients[index + 2] += 2 * square * value
        coefficients = next_coefficients
    simplex = sum(value / factorial(j + degree + i) for i, value in enumerate(coefficients))
    assert 0 < simplex <= Q(1, factorial(j + degree))
    return (simplex * factorial(degree) * integer_power(length, j + degree)
            / (factorial(j) * integer_power(THETA, j)))


def mask_options(left, right, e, j, direct_level):
    """Level choices on the same divisor, including a selected prefix of its labels."""
    choices = [(direct_level - e, "short_divisor", 0),
               (1 - right - e, "complete_periods", 0)]
    if e < AXIS_CAP:
        choices.append((Q(499, 500) - right - 3 * e / 4, "marked_product", 0))
    for length in range(j + 1):
        smallest = length * THETA
        largest = length * e / j
        if right + largest > AXIS_CAP:
            break
        if length:
            axis_floor = left + smallest
            choices.append((axis_floor + axis_level(axis_floor) - right - e,
                            "placed_source_prefix", length))
        if left + smallest < Q(2, 3) or e - smallest > Q(297, 1000):
            continue
        choices.append((AXIS_CAP - right - largest, "whole_mask_prefix", length))
        crossing = AXIS_CAP - THETA
        room = crossing + axis_level(crossing) - right - e
        guard = (18 * AXIS_CAP - Q(877, 250) - 4 * e - 9 * largest) / 13 - right
        if max(room, guard) > THETA + RESERVE:
            choices.append((room, "mask_prefix_crossing", length))
            choices.append((guard, "tested_mask_guard", length))
    room, branch, length = max(choices)
    return min(3 * THETA, room - RESERVE), branch, length


def panel_choices(left, right):
    total_exponent = 2 + RESERVE - left
    direct_level = level_range(left, right)[0]
    best, fixed_axis = {}, {}
    for j in range(1, min(RANKS) + 1):
        for e in CUTOFFS:
            if e <= max(j * THETA, j * total_exponent / max(RANKS)):
                continue
            room, branch, length = mask_options(left, right, e, j, direct_level)
            if room <= 0:
                continue
            plain_room = min(3 * THETA, direct_level - e - RESERVE)
            for k in RANKS:
                margin = e - j * total_exponent / k
                if margin <= 0:
                    continue
                for degree in range(1, 5):
                    cost = (2 * face_integral_upper(e, j, degree)
                            / (room * comb(k, j) * integer_power(margin, degree)))
                    choice = (cost, e, j, degree, room, branch, length)
                    if k not in best or choice < best[k]:
                        best[k] = choice
                    if plain_room > 0:
                        plain_cost = cost * room / plain_room
                        if k not in fixed_axis or plain_cost < fixed_axis[k]:
                            fixed_axis[k] = plain_cost
    assert sorted(best) == sorted(fixed_axis) == list(RANKS)
    return best, fixed_axis


def directed_caps(prior):
    panels = {}
    totals = {str(k): 0 for k in RANKS}
    unsplit_totals = dict(totals)
    for i in range(int(XI / WIDTH), int(1 / WIDTH)):
        left, right = i * WIDTH, (i + 1) * WIDTH
        first_bank = 1 + min(1, max(0, (right - XI) / THETA - 1))
        first_bank += Q(57, 100) * max(0, (right - XI) / THETA - 2)
        options, fixed_axis = panel_choices(left, right)
        for k, (value, e, j, degree, room, branch, length) in options.items():
            ticks = upper_ticks(WIDTH * first_bank * value)
            panels[i, k] = (e, j, degree, room, branch, length, ticks)
            totals[str(k)] += ticks
            unsplit_totals[str(k)] += upper_ticks(WIDTH * first_bank * fixed_axis[k])
    route = next(item for item in prior["bounds"]["short_read_routes"] if item["cut"] == str(XI))
    allowance = route["reciprocal_loss_allowance_ticks"]
    assert totals["13"] < SCALE // 8 and totals["15"] < SCALE // 100
    outcomes = {k: {"upper_ticks": total, "fixed_axis_upper_ticks": unsplit_totals[k],
                    "remaining_loss_ticks": allowance - total}
                for k, total in totals.items()}
    assert all(data["upper_ticks"] < data["fixed_axis_upper_ticks"] for data in outcomes.values())
    return panels, {"scale": SCALE, "old_loss_allowance_ticks": allowance, "debits": outcomes,
                    "panels": [[i, k, str(e), j, degree, str(room), branch, length, ticks]
                               for (i, k), (e, j, degree, room, branch, length, ticks) in panels.items()]}


def exact_moment_controls():
    checked = 0
    for weights in ((2,) * 13, (1, 7, 2, 4, 2, 5, 1, 6, 3, 3, 2, 4, 2, 1, 5)):
        total = sum(weights)
        for k in (3, 7, 13):
            for j in (1, 2, 3):
                excess = Q(j * total, k)
                for extra in (0, Q(1, 4), 2):
                    E = excess + extra
                    sums = [sum(face) for face in combinations(weights, j)]
                    assert sum(sums) == comb(len(weights) - 1, j - 1) * total
                    for degree in range(1, 5):
                        assert comb(k, j) * integer_power(extra, degree) <= sum(
                            integer_power(max(0, E - s), degree) for s in sums)
                        checked += 1
    return checked


def finite_replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head, pivots = replay_head(N), cutoff(N, XI)
    counts = Counter()
    intervals = {}
    L = N * N
    shifts = convolve_shifts(shift_axes(N, H, ruler[0]))
    prefix = [0]
    for value in shifts:
        prefix.append(prefix[-1] + value)
    for x, raw in proper_flicker_rows(N, bank).items():
        labels = profile_from_flicker(x, raw)
        if labels[0][0] <= head or any(depth != 1 for _, depth in labels):
            continue
        labels = tuple(p for p, _ in labels)
        large = tuple(p for p in labels if pivots < p <= N)
        if not large:
            continue
        i = x - L
        weight = prefix[min(len(shifts), i)] - prefix[max(0, min(len(shifts), i - H))]
        if not weight:
            continue
        for m, rank_m in divisor_rotor_labels(labels):
            if m <= pivots or m > N:
                continue
            marks = tuple(p for p in large if pulse(p, m))
            if not marks:
                continue
            u, rem = divmod(x, m)
            depth = len(labels) - rank_m
            assert rem == 0 and N < u and pulse(m, x)
            counts[depth] += 1
            mark_interval = intervals.setdefault(depth, [0, 0])
            sign = 1 - 2 * (depth % 2)
            for q in marks:
                score_ticks(sign, q, weight, mark_interval)
    assert counts
    return {"N": N, "W": W, "H": H, "factorial_ruler": ruler, "head": head,
            "cofactor_depth_counts": sorted(counts.items()), "frame_count": prefix[-1],
            "weighted_signed_log_ticks_by_depth": sorted(intervals.items())}


@lru_cache(maxsize=256)
def exponent_target(N, numerator):
    return integer_power(N, numerator)


def below_power(value, N, exponent):
    return integer_power(value, exponent.denominator) <= exponent_target(N, exponent.numerator)


def locate_panel(N, m):
    first, last = int(XI / WIDTH), int(1 / WIDTH)
    assert not below_power(m, N, first * WIDTH) and m <= N
    while first + 1 < last:
        middle = (first + last) // 2
        if below_power(m, N, middle * WIDTH):
            last = middle
        else:
            first = middle
    return first


def next_width(N):
    W = 1
    for p in source_bank(2 * N.bit_length()):
        if N < p * W:
            return W, p
        W *= p
    raise ValueError("prime bank does not reach the requested primorial rung")


def lifted_address(W, m, d, b, Y):
    q_m, r_m = divmod(Y, m)
    q_d, r_d = divmod(Y, m * d)
    q_b, r_b = divmod(Y, m * d * b)
    assert (q_d, r_d) == (q_m // d, r_m + m * (q_m % d))
    assert (q_b, r_b) == (q_d // b, r_d + m * d * (q_d % b))
    assert W * (Y // W) + Y % W == (m * d * b) * q_b + r_b
    return {"x": Y, "t_wave": Y // W, "r_slot": Y % W, "m_quotient_remainder": [q_m, r_m],
            "lifted_face": [q_d, r_d], "lifted_mask": [q_b, r_b]}


def replay_carry(branch, attached, face, m, N, lo, hi):
    d = prod(face)
    b = 2
    if branch == "complete_periods":
        assert m * d * b < N
        return [m * d * b, 1]
    if branch == "marked_product":
        P, A = d, m * b
    else:
        P, A = m * prod(face[:attached]), prod(face[attached:]) * b
    if branch in ("whole_mask_prefix", "mask_prefix_crossing", "tested_mask_guard"):
        if below_power(P * b, N, AXIS_CAP):
            P, A = P * b, A // b
        else:
            assert branch != "whole_mask_prefix"
    assert P * A == m * d * b and 1 < P < N
    axis = log_ratio(P, 1)
    room, _ = level_range(Q(axis[0], hi), Q(axis[1], lo))
    assert Q(log_ratio(A, 1)[1], lo) < room
    return [P, A]


def constructed_replay(bit_sizes, axis, panels):
    rank = len(bit_sizes)
    control_bank = []
    for i, bits in enumerate(bit_sizes, start=1):
        seed = 1 << bits
        control_bank.append(proth_near(seed + i * (seed // 32)))
    cofactor = prod(p for p, _ in control_bank)
    m_bits = int(Q(cofactor.bit_length() - 1) * axis / (2 - axis))
    m, short_witness = proth_near(1 << m_bits)
    x = m * cofactor
    N = isqrt(x)
    L, U = N * N, N * (N + 2)
    W, next_prime = next_width(N)
    H = W * (N // W)
    k, F, R = factorial_ruler(N)
    left_log, right_log = log_ratio(F, 1)
    residual_low, residual_high = log_ratio(F + R, F)
    lo, hi = left_log + residual_low, right_log + residual_high
    axes = shift_axes(N, H, k)
    shift = max(0, x - L - H)
    assert 0 <= shift <= sum(length - 1 for length in axes)
    assert L + shift < x <= L + shift + H <= U
    profile = sorted([(m, short_witness), *control_bank])
    labels = tuple(p for p, _ in profile)
    assert len(set(labels)) == rank + 1 and prod(labels) == x
    assert not below_power(min(labels), N, THETA) and max(labels) <= N and not below_power(m, N, XI)
    for p, (odd, shift_bits, base) in profile:
        assert odd % 2 == 1 and 0 < odd < (1 << shift_bits)
        assert p == odd * (1 << shift_bits) + 1
        assert modular_power(base, (p - 1) // 2, p) == p - 1
        assert p * p <= x and pulse(p, x) and not pulse(p * p, x)
    assert tuple(profile_from_flicker(x, labels)) == tuple((p, 1) for p in labels)
    assert pulse(m, x) and divmod(x, m) == (cofactor, 0)
    upper_labels = tuple(p for p in labels if pulse(p, cofactor))
    assert len(upper_labels) == rank and prod(upper_labels) == cofactor
    assert rank % 2 == 1
    i = locate_panel(N, m)
    e, j, degree, room, branch, attached, _ = panels[i, rank]
    total_exponent = 2 + RESERVE - i * WIDTH
    assert Q(log_ratio(cofactor, 1)[1], lo) <= total_exponent
    target = comb(rank, j) * integer_power(e - j * total_exponent / rank, degree)
    score_low = Q(0)
    faces = set()
    active = 0
    sample = None
    for face in combinations(upper_labels, j):
        d = prod(face)
        assert d not in faces
        faces.add(d)
        log_lo, log_hi = log_ratio(d, 1)
        if log_lo > e * hi or (log_hi > e * lo and not below_power(d, N, e)):
            continue
        assert pulse(d, cofactor) and pulse(m * d, x)
        q, r = divmod(x, m * d)
        assert r == 0 and q == prod(p for p in upper_labels if p not in face)
        lower_weight = max(0, e - Q(log_hi, lo))
        score_low += integer_power(lower_weight, degree)
        active += 1
        if sample is None or (m * d > N >= sample[1] * m):
            sample = face, d, q
    assert target > 0 and score_low >= target and sample is not None
    face, d, q = sample
    assert below_power(2, N, THETA) and Q(log_ratio(2, 1)[1], lo) < room
    addresses = [lifted_address(W, m, d, 2, y) for y in (L + shift, x - 1, x, L + shift + H)]
    last_unhit = addresses[1]["lifted_face"][1]
    phase_off = addresses[1]["m_quotient_remainder"][1]
    assert last_unhit == m * d - 1 and phase_off != last_unhit
    assert addresses[2]["lifted_face"] == [q, 0]
    carry_axes = replay_carry(branch, attached, face, m, N, lo, hi)
    return {"N": N, "N_bits": N.bit_length(), "W": W, "next_prime": next_prime, "H": H,
            "factorial_ruler": [k, F, R], "head_exponent": str(THETA), "short_divisor": m,
            "cofactor": cofactor, "cofactor_depth": rank, "active_faces": active, "total_faces": len(faces),
            "selected_degree": degree, "face_size": j, "selected_euler_level": str(room),
            "axis_panel": i, "selected_carry_branch": branch, "attached_prefix_length": attached,
            "moment_lower_ticks": int(score_low * SCALE), "required_lower_ticks": upper_ticks(target),
            "sample_face": face, "addresses": addresses, "carry_axes_with_mask_2": carry_axes,
            "prime_certificates": profile,
            "cofactor_rotor_mod12_mod4": [rank % 4, cofactor % 12, cofactor % 4],
            "one_address_phase_off_remainder": phase_off}


def main():
    prior = json.loads((HERE / "high_pivot_short_reciprocal_receipt.json").read_text())
    panels, bounds = directed_caps(prior)
    print(json.dumps({"directed": bounds["debits"]}, sort_keys=True), flush=True)
    bank = source_bank(SHELLS[-1])
    shells = [finite_replay(N, bank) for N in SHELLS]
    for replay, original in zip(shells, prior["shells"], strict=True):
        assert replay["N"] == original["N"] and replay["H"] == original["H"]
        current = [sum(interval[i] for _, interval in replay["weighted_signed_log_ticks_by_depth"])
                   for i in range(2)]
        original_interval = original["interval_numerators"]["reciprocal"]
        assert current[0] <= original_interval[0] <= original_interval[1] <= current[1]
        replay["reciprocal_log_ticks"] = current
        replay["previous_reciprocal_log_ticks"] = original_interval
    controls = [constructed_replay(bit_sizes, axis, panels) for bit_sizes, axis in
                (((97,) * 13, Q(17, 100)), ((55,) * 7 + (97,) * 4, Q(39, 100)),
                 ((55,) * 10 + (124,) * 3, Q(87, 100)), ((83,) * 15, Q(97, 100)))]
    exact_checks = exact_moment_controls()
    native = {"placed_short_divisors": sum(count for s in shells for _, count in s["cofactor_depth_counts"]),
              "marked_reciprocal_subset_pulses": sum(c["active_faces"] for c in controls),
              "faces_clipped_by_product": sum(c["total_faces"] - c["active_faces"] for c in controls),
              "lifted_endpoint_reads": 4 * len(controls), "phase_off_mismatches": len(controls)}
    assert native["faces_clipped_by_product"] > 0
    receipt = {"all_checks_ok": True, "native_operator_receipts": native, "bounds": bounds,
               "finite_shells": shells, "constructed_shell_rows": controls, "rational_moment_checks": exact_checks}
    (HERE / "reciprocal_depth_moment_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"native": native,
                      "controls": [[c["N_bits"], c["cofactor_depth"], c["selected_carry_branch"], c["face_size"]]
                                   for c in controls]}, sort_keys=True))


if __name__ == "__main__":
    main()
