#!/usr/bin/env python3
"""Certify the ordered mask split and its directed square-shell estimates."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import accumulate, combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_depth_pair_bound import LAM_HI, LAM_LO, prefix_weight_tables
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import prefix_terms
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_axis_exchange import carry_gates
from verify_pivot_density_balance import (
    DENSITY_SCALE, MESH, SCALE, THETA, dickman_enclosure, integer_power, level_bounds, tick,
)
from verify_quintet_physical_debit import log_ratio_bounds, upper_ticks
from verify_reciprocal_stationary_carry import level_range, proth_near, short_level
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import shift_axes
from verify_transferable_peel_capacity import (
    PIVOT_TOP, PRIME_WEIGHT_SCALE, attached_pair_measure, ceil_grid, cutoff, floor_grid, lower_mask_mean,
)


HERE = Path(__file__).resolve().parent
MASK_SHORT_CAP = Fraction(297, 1000)
MASK_FULL_LEVEL = 1 - THETA + short_level(1 - THETA)
HIGH_PIVOT = Fraction(161, 200)
LEAST = Fraction(1, 3)
LOW_BAND_SCHEDULES = (Fraction(6, 25), Fraction(1, 4), Fraction(13, 50), Fraction(53, 200),
                      Fraction(27, 100))


@lru_cache(maxsize=4096)
def cap_modulus(level):
    start = level - THETA
    return start + short_level(start)


def mask_room(level, axis_hi, short_hi, old_room):
    return max(old_room, level - axis_hi, cap_modulus(level) - axis_hi - short_hi)


def low_pivot_ceiling(panels, rho, cut):
    """Equation (83) on the full low-pivot strip, including levels below one."""
    dg = (cut - THETA) / panels
    width = Fraction(1, panels)
    total = whole = split = original = shallow = 0
    for i in range(panels):
        g0, g1 = THETA + i * dg, THETA + (i + 1) * dg
        for j in range(panels):
            b0 = 1 - g1 * (1 - j * width)
            b1 = 1 - g0 * (1 - (j + 1) * width)
            options = (level_range(b0, b1)[0] - g1, 1 - b1, MASK_FULL_LEVEL - g1 - b1)
            best = max(options) if max(options) > THETA else max(options[:2])
            s = best / THETA
            assert s > 0
            if s <= 1:
                shallow += 1
            numerator = Fraction(57, 100) * rho[max(0, tick(s - 1, False))] * dg * g1
            total += upper_ticks(numerator / (DENSITY_SCALE * THETA * THETA * s * panels))
            choice = options.index(best)
            original += int(choice == 0)
            whole += int(choice == 1)
            split += int(choice == 2)
    return total, {"old_axis": original, "whole_mask": whole, "prefix_only": split,
                   "quadratic_mask_depth_at_most_one": shallow}


def third_arm_credit(panels, pivot_floor):
    first, stop = ceil_grid(THETA) + 1, floor_grid(LAM_HI - pivot_floor)
    weights = [0] * first
    for edge in range(first, stop + 1):
        mass = log_ratio_bounds(Fraction(edge), Fraction(edge - 1))[0]
        weights.append(int(PRIME_WEIGHT_SCALE * mass))
    cumulative = tuple(accumulate(weights))
    dl = (LAM_HI - LAM_LO) / panels
    credits = [0, 0, 0]
    for i in range(panels):
        l0, l1 = LAM_LO + i * dl, LAM_LO + (i + 1) * dl
        carry, _ = level_range(l0, l1)
        old_carry, _ = level_bounds(l0, l1)
        low = max(THETA, 1 - l0)
        safe = min(Fraction(11, 40), carry - 2 * THETA)
        if LAM_HI - l1 > 2 * THETA:
            safe = Fraction(11, 40)
        else:
            safe = max(safe, min(Fraction(11, 40), cap_modulus(LAM_HI) - l1 - 2 * THETA))
        shelves = ((low, safe, True), (max(low, safe), old_carry - 2 * THETA, False))
        for lo, hi, attach in shelves:
            if lo >= hi:
                continue
            dt = (hi - lo) / panels
            sums_lo = ceil_grid(l1 - PIVOT_TOP) + 2
            for j in range(panels):
                t0, t1 = lo + j * dt, lo + (j + 1) * dt
                sums_hi = floor_grid(min(l0 - pivot_floor, 1 - t1))
                if sums_hi < 2 * first:
                    continue
                parts = attached_pair_measure(first, stop, weights, cumulative, sums_lo, sums_hi,
                                              floor_grid(l0 + t0 - LAM_HI), ceil_grid(t1) + 1)
                s = carry - t1
                if attach:
                    s = mask_room(LAM_HI, l1, t1, s)
                assert s >= 2 * THETA
                weight = lower_mask_mean(s / THETA) * dl * dt / (THETA * t1)
                weight /= 2 * PRIME_WEIGHT_SCALE * PRIME_WEIGHT_SCALE
                for k, part in enumerate(parts):
                    credits[k] += int(weight * part * SCALE)
    return credits


def deeper_credit(panels, pivot_floor, snapshots, denominators):
    dl = (LAM_HI - LAM_LO) / panels
    credits = Counter()
    for i in range(panels):
        l0, l1 = LAM_LO + i * dl, LAM_LO + (i + 1) * dl
        carry, _ = level_range(l0, l1)
        old_carry, _ = level_bounds(l0, l1)
        low = max(THETA, 1 - l0)
        if LAM_HI - l1 > 2 * THETA:
            high = MASK_SHORT_CAP
        else:
            high = min(MASK_SHORT_CAP, max(carry - 2 * THETA, cap_modulus(LAM_HI) - l1 - 2 * THETA))
        shelves = ((low, high, True), (max(low, high), min(LEAST, old_carry - 2 * THETA), False))
        for lo, hi, attach in shelves:
            if hi <= lo:
                continue
            dt = (hi - lo) / panels
            for j in range(panels):
                t0, t1 = lo + j * dt, lo + (j + 1) * dt
                support = floor_grid(min(l0 - pivot_floor, 1 - t1))
                bank = snapshots.get(floor_grid(t0), {})
                if not bank:
                    continue
                s = carry - t1
                if attach:
                    s = mask_room(LAM_HI, l1, t1, s)
                assert s >= 2 * THETA
                weight = lower_mask_mean(s / THETA) * dl * dt / (THETA * t1)
                for rank, mass in bank.items():
                    term = weight * Fraction(mass[support], denominators[rank])
                    credits[rank + 1] += int(term * SCALE)
    return dict(sorted(credits.items()))


def single_credit(panels, stop=HIGH_PIVOT):
    """New (94) in the old short-singleton domain plus its extra room."""
    start = 1 - LEAST
    dg = (stop - start) / panels
    result = 0
    for i in range(panels):
        g0, g1 = start + i * dg, start + (i + 1) * dg
        min_k, max_k = level_bounds(g0, g1)
        low = max(1 - g0, 3 * THETA, max_k / 2)
        high = min(LEAST, min_k - 2 * THETA)
        shelves = ((low, MASK_SHORT_CAP, True),
                   (max(low, MASK_SHORT_CAP), high, False))
        for lo, hi, attach in shelves:
            if lo >= hi:
                continue
            db = (hi - lo) / panels
            for j in range(panels):
                b = lo + (j + 1) * db
                room = min_k - b
                if attach:
                    room = mask_room(LAM_HI, g1, b, room)
                assert room >= 2 * THETA
                term = lower_mask_mean(room / THETA) * dg * db / (THETA * b)
                result += int(term * SCALE)
    return result


def long_single_credit(panels, low_pivot):
    """Prime first arm, pivot on the short coordinate, and the same cofactor mask."""
    dg = (MASK_SHORT_CAP - low_pivot) / panels
    result = 0
    for i in range(panels):
        g0, g1 = low_pivot + i * dg, low_pivot + (i + 1) * dg
        b0, b1 = 1 - g0, LAM_HI
        db = (b1 - b0) / panels
        for j in range(panels):
            l0, l1 = b0 + j * db, b0 + (j + 1) * db
            level, _ = level_range(l0, l1)
            s = mask_room(LAM_HI, l1, g1, level - g1)
            if s <= 2 * THETA:
                continue
            term = lower_mask_mean(s / THETA) * dg * db / (THETA * l1)
            result += int(term * SCALE)
    return result


def directed_result():
    prior_path = HERE / "reciprocal_stationary_carry_receipt.json"
    prior_bytes = prior_path.read_bytes()
    prior = json.loads(prior_bytes)["bounds"]
    start = next(r for r in prior["schedules"]
                 if r["low_pivot"] == "6/25" and r["high_pivot"] == "161/200")
    old_high = json.loads((HERE / "reciprocal_collar_pivot_receipt.json").read_bytes())
    old_single = next(r["singleton_credit_ticks"] for r in old_high["bounds"]["schedules"]
                      if r["cap"] == "161/200")
    assert prior["scale"] == SCALE and start["least_source"] == "1/3"
    reserve = (start["strict_remaining_ceiling_ticks"] + start["complete_low_upper_ticks"]
               - start["one_label_gain_ticks"] - start["two_label_gain_ticks"]
               - start["deep_arm_credit_ticks"] - sum(start["three_label_credits_ticks"]) - old_single)
    rho = dickman_enclosure(20 * MESH)[1]
    snapshots, denominators = prefix_weight_tables()
    single = single_credit(160)
    schedules = []
    for low in LOW_BAND_SCHEDULES:
        charge, panels = low_pivot_ceiling(240, rho, low)
        three = third_arm_credit(144, low)
        deep = deeper_credit(132, low, snapshots, denominators)
        long_single = long_single_credit(128, low)
        ceiling = reserve - charge + sum(three) + sum(deep.values()) + single + long_single
        schedules.append({"low": str(low), "low_charge_upper_ticks": charge, "low_panels": panels,
                          "rank_three_credit_ticks": three, "deeper_credit_ticks": deep,
                          "short_prime_credit_ticks": single, "long_prime_credit_ticks": long_single,
                          "strict_residual_ceiling_ticks": ceiling})
    return {"prior_sha256": hashlib.sha256(prior_bytes).hexdigest(), "scale": SCALE,
            "least": str(LEAST), "high": str(HIGH_PIVOT), "unaffected_reserve_ticks": reserve,
            "mask_short_cap": str(MASK_SHORT_CAP), "full_modulus_level": str(MASK_FULL_LEVEL),
            "old_low_at_point24_ticks": start["complete_low_upper_ticks"], "schedules": schedules}


def chosen_guards(labels, initial=True, start=1):
    largest = 0
    for p in labels:
        if initial:
            largest = max(largest, start * p * p * p)
        start *= p
        initial = not initial
    return largest


def split_mask(axis, ceiling, labels):
    assert axis <= ceiling
    i = 0
    moved = 1
    for p in labels:
        if axis * moved * p > ceiling:
            break
        i += 1
        moved *= p
    return labels[:i], labels[i:]


def check_mask(x, W, q, d, label_list, T, D, up=True):
    multiplier = prod(label_list)
    front, tail = split_mask(d, T, label_list)
    guard_a = chosen_guards(front, up)
    guard_b = prod(front) * chosen_guards(tail, up != (len(front) % 2 == 1))
    mark = (multiplier, 1 - 2 * (len(label_list) % 2))
    guard = chosen_guards(label_list, up)
    assert guard == max(guard_a, guard_b)
    assert (guard < D) == (mark in prefix_terms(label_list, D, up)[0])
    assert front + tail == label_list and d * prod(front) <= T
    if tail:
        assert d * prod(front) * tail[0] > T
    old = q * d
    P, A = d * prod(front), q * prod(tail)
    u, r = divmod(x, old)
    lu, lr = divmod(x, old * multiplier)
    assert P * A == old * multiplier
    assert divmod(x, P * A) == (u // multiplier, r + old * (u % multiplier))
    return {"wave": x // W, "slot": x % W, "x": x, "pivot": q, "marked_arm": d, "mask": multiplier,
            "base_u_cof": u, "base_rem": r, "lifted_u_cof": lu, "lifted_rem": lr, "axis": P,
            "other_axis": A, "moved_labels": front, "remaining_labels": tail, "mask_sign": mark[1],
            "prefix_guard_cost": guard_a, "suffix_guard_cost": guard_b, "retained": guard < D}


def controls():
    results = []
    for bits, mark, pivot_exp, marker in ((1091, 920, 273, (23, 20)), (1543, 895, 218, (43, 36, 18, 16))):
        witnesses = []

        def place(near):
            p, proof = proth_near(near)
            witnesses.append(proof)
            return p

        scale = 1 << bits
        d, q = (place(1 << (t * bits // 1000)) for t in (mark, pivot_exp))
        labels = tuple(place(1 << (i * bits // 1000)) for i in marker)
        v = place(scale * scale // (q * d * prod(labels)))
        sources = tuple(sorted((q, d, v, *labels)))
        x = prod(sources)
        N = isqrt(x)
        level = Fraction(76 if len(marker) == 2 else 136, 1000)
        T = 1 << int(LAM_HI * bits)
        D = 1 << int(level * bits)
        assert integer_power(T, LAM_HI.denominator) <= integer_power(N, LAM_HI.numerator)
        assert integer_power(D, level.denominator) <= integer_power(N, level.numerator)
        Z = replay_head(N)
        assert len(set(sources)) == len(sources)
        assert N * N < x <= N * (N + 2) and max(sources) <= N
        assert max(labels) <= Z < min(q, d, v)
        assert all(pulse(p, x) and not pulse(p * p, x) for p in sources)
        W, H = 30030, N // 30030 * 30030
        rung = factorial_ruler(N)
        axes = shift_axes(N, H, rung[0])
        L = N * N
        start = L + max(0, x - L - H)
        assert start - L <= sum(n - 1 for n in axes)
        assert start < x <= start + H <= N * (N + 2)
        frames = [check_mask(z, W, q, d, labels, T, D) for z in (start, x, start + H)]
        mid = frames[1]
        assert mid["retained"] and mid["moved_labels"] and not mid["lifted_rem"]
        assert bool(mid["remaining_labels"]) == (len(marker) == 4)
        modulus = mid["axis"] * mid["other_axis"]
        assert not any(carry_gates(N, d, modulus))
        assert any(carry_gates(N, mid["axis"], modulus))
        assert frames[2]["lifted_u_cof"] - frames[0]["lifted_u_cof"] == 1
        quotient = frames[0]["base_u_cof"]
        assert any(a["base_rem"] != a["lifted_rem"] for a in (frames[0], frames[2]))
        results.append({"N": N, "W": W, "H": H, "ruler": rung, "mask_level": D, "long_cap": T,
                        "first_base_quotient": quotient, "witnesses": witnesses, "sources": sources,
                        "rotor": len(sources) % 4, "mod12": x % 12, "mod4": x % 4, "frames": frames})
    return results


def shell_replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    T = cutoff(N, LAM_HI)
    checks, sample = Counter(), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        full = profile_from_flicker(x, raw)
        if full[-1][0] > N or any(depth != 1 for _, depth in full):
            continue
        labels = tuple(p for p, _ in full)
        if len(labels) < 3:
            continue
        pivot_index = min(3, len(labels) - 2)
        q = labels[pivot_index]
        for d, rank in divisor_rotor_labels(labels[pivot_index + 1:]):
            if q * d <= N or d > T or d == 1:
                continue
            e = x // (q * d)
            marks = tuple(p for p in reversed(labels) if p != q and pulse(p, e) and p < q)
            if not marks:
                continue
            assert d <= N and e <= N and pulse(q * d, x)
            if len(marks) > 5:
                continue
            limit = 1 + marks[0] * marks[0] * marks[0] * marks[-1]
            for r in range(1, len(marks) + 1):
                for selected in combinations(marks, r):
                    pair = check_mask(x, W, q, d, selected, T, limit, rank % 2 == 0)
                    key = ("whole" if not pair["remaining_labels"] else
                           "partial" if pair["moved_labels"] else "empty")
                    checks[key] += 1
                    status = "retained" if pair["retained"] else "stopped"
                    checks[status] += 1
                    checks["addressed_phase_reads"] += 1
                    sample.setdefault(key + "_" + status, {**pair, "factor_depths": full})
    return {"N": N, "W": W, "H": H, "ruler": ruler, "checks": dict(checks), "samples": sample}


def main():
    addressed = controls()
    sizes = (2350, 20887, 117091)
    bank = source_bank(sizes[-1])
    shells = [shell_replay(N, bank) for N in sizes]
    count = Counter()
    for shell in shells:
        count.update(shell["checks"])
    assert all(count[key] > 0 for key in ("whole", "empty", "retained", "stopped"))
    count["large_promoted_support"] = len(addressed)
    count["large_clipped_endpoint_reads"] = sum(len(item["frames"]) for item in addressed)
    bounds = directed_result()
    assert bounds["schedules"][0]["low_charge_upper_ticks"] < bounds["old_low_at_point24_ticks"]
    receipt = {"all_checks_ok": True, "native_operator_receipts": dict(count),
               "control_shells": addressed, "finite_shells": shells, "bounds": bounds}
    (HERE / "mask_prefix_carry_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"bounds": bounds, "checks": dict(count)}, sort_keys=True))


if __name__ == "__main__":
    main()
