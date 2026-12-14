#!/usr/bin/env python3
"""Verify least feasible peels and enclose their signed carry credits."""

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import accumulate, combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_depth_pair_bound import (
    GRID, LAM_HI, LAM_LO, PRIME_WEIGHT_SCALE, THETA, XI, lower_mask_gate,
)
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_axis_exchange import carry_gates, proth_labels
from verify_pivot_density_balance import integer_power, level_bounds
from verify_prime_source_phase import SCALE, power_cutoff
from verify_quintet_physical_debit import log_ratio_bounds
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import describe_cell


HERE = Path(__file__).resolve().parent
PIVOT_TOP = Fraction(4, 5)
SIGMA = Fraction(14, 15)
OTHER_PEEL_CONTROL = (
    ("first", ((615, 215, 11), (519, 70, 5), (519, 75, 5), (1113, 150, 5), (1183, 440, 3))),
    ("middle", ((875, 303, 3), (525, 28, 17), (517, 50, 3), (595, 130, 3),
                (655, 208, 3), (545, 221, 3))),
    ("last", ((605, 363, 3), (517, 50, 3), (519, 55, 5), (519, 73, 7), (653, 409, 3))),
    ("single", ((529, 410, 3), (585, 95, 7), (719, 465, 3))),
)


def floor_grid(x):
    return (x * GRID).__floor__()


def ceil_grid(x):
    return (x * GRID).__ceil__()


def lower_mask_mean(s):
    return 2 * log_ratio_bounds(s - 1, Fraction(1))[0] / s


def attached_pair_measure(first, stop, weights, cumulative, minimum, maximum, short_end, long_start):
    """Count both placements of mixed bins, before dividing by two."""
    both_small = mixed = both_large = 0
    for a in range(first, min(short_end, maximum - first) + 1):
        low, high = max(first, minimum - a), min(short_end, maximum - a)
        if low <= high:
            both_small += weights[a] * (cumulative[high] - cumulative[low - 1])
        low, high = max(long_start, minimum - a), min(stop, maximum - a)
        if low <= high:
            mixed += weights[a] * (cumulative[high] - cumulative[low - 1])
    for a in range(long_start, maximum - long_start + 1):
        low, high = max(long_start, minimum - a), maximum - a
        if low <= high:
            both_large += weights[a] * (cumulative[high] - cumulative[low - 1])
    return both_large, 2 * mixed, both_small


def triple_arm_credit(panels):
    step = (LAM_HI - LAM_LO) / panels
    first, stop = ceil_grid(THETA) + 1, floor_grid(LAM_HI - XI)
    weights = [0] * first
    for edge in range(first, stop + 1):
        lo, _ = log_ratio_bounds(Fraction(edge), Fraction(edge - 1))
        weights.append(int(PRIME_WEIGHT_SCALE * lo))
    cumulative = tuple(accumulate(weights))
    ticks = [0, 0, 0]
    for i in range(panels):
        l0, l1 = LAM_LO + i * step, LAM_LO + (i + 1) * step
        carry = level_bounds(l0, l1)[0]
        low, high = max(THETA, 1 - l0), carry - 2 * THETA
        if high <= low:
            continue
        dt = (high - low) / panels
        sums_lo, sums_hi = ceil_grid(l1 - PIVOT_TOP) + 2, floor_grid(l0 - XI)
        for j in range(panels):
            t0, t1 = low + j * dt, low + (j + 1) * dt
            short_end = floor_grid(l0 + t0 - LAM_HI)
            long_start = ceil_grid(t1) + 1
            parts = attached_pair_measure(first, stop, weights, cumulative,
                                          sums_lo, sums_hi, short_end, long_start)
            factor = lower_mask_mean((carry - t1) / THETA) * step * dt / (THETA * t1)
            weight = factor / (2 * PRIME_WEIGHT_SCALE * PRIME_WEIGHT_SCALE)
            for k, part in enumerate(parts):
                ticks[k] += int(weight * part * SCALE)
    return dict(zip(("first", "middle", "last"), ticks))


def singleton_arm_credit(least, panels, stop=SIGMA):
    start = 1 - least
    step = (stop - start) / panels
    lower = 0
    for i in range(panels):
        g0, g1 = start + i * step, start + (i + 1) * step
        k0, k1 = level_bounds(g0, g1)
        low, high = max(1 - g0, 3 * THETA, k1 / 2), min(least, k0 - 2 * THETA)
        if high <= low:
            continue
        dt = (high - low) / panels
        for j in range(panels):
            tau = low + (j + 1) * dt
            lower += int(lower_mask_mean((k0 - tau) / THETA) * step * dt * SCALE / (THETA * tau))
    return lower


def directed_ceiling():
    previous = (HERE / "coupled_depth_pair_bound_receipt.json").read_bytes()
    old = json.loads(previous)["bounds"]["chosen"]
    legacy3 = json.loads((HERE / "pivot_axis_exchange_receipt.json").read_text())
    replacement = legacy3["bounds"]["three_source_arm_credit_ticks"]
    least = Fraction(old["least_source_cut"])
    triple = triple_arm_credit(144)
    single = singleton_arm_credit(least, 192)
    reserve = old["strict_remaining_ceiling_ticks"] - replacement + sum(triple.values()) + single
    return {"scale": SCALE, "least": str(least), "prefix_mesh": GRID, "triple_panel_count": 144,
            "singleton_panel_count": 192, "replaces_previous_triple_ticks": replacement,
            "triple_credit_by_peel_ticks": triple, "singleton_credit_ticks": single,
            "strict_remaining_ceiling_ticks": reserve,
            "prior_sha256": hashlib.sha256(previous).hexdigest()}


def cutoff(N, exponent):
    numerator, order = exponent.numerator, exponent.denominator
    if numerator <= order:
        return power_cutoff(N, numerator, order)
    target = integer_power(N, numerator)
    root = 1 << ((target.bit_length() + order - 1) // order)
    next_root = ((order - 1) * root + target // integer_power(root, order - 1)) // order
    while next_root < root:
        root = next_root
        next_root = ((order - 1) * root + target // integer_power(root, order - 1)) // order
    assert integer_power(root, order) <= target < integer_power(root + 1, order)
    return root


def shell_gates(N, least):
    gates = {name: cutoff(N, exponent) for name, exponent in {
        "head": THETA, "pivot_floor": XI, "pivot_top_triple": PIVOT_TOP, "pivot_top": SIGMA,
        "min_axis": LAM_LO, "max_axis": LAM_HI, "min_mark": 3 * THETA,
        "max_high_minimum": least, "legacy_min_axis": Fraction(81, 100),
        "legacy_max_axis": Fraction(99, 100), "legacy_peel": Fraction(1, 4),
        "first_mask": Fraction(89, 25), "second_mask": Fraction(83, 150),
        "extra_region": Fraction(499, 125),
    }.items()}
    target = integer_power(N, 89)
    if integer_power(gates["first_mask"], 25) == target:
        gates["first_mask"] -= 1
    return gates


def mask_admitted(N, gates, axis, peel):
    if integer_power(axis, 3) * integer_power(peel, 4) <= gates["first_mask"]:
        return True
    square = peel * peel
    low = gates["second_mask"] * square
    if axis <= low:
        return False
    return axis >= low + square or lower_mask_gate(N, axis, peel)


def expand_peel(N, gates, q, d, marked):
    total = q * d
    feasible = tuple(p for p in marked if total // p <= gates["max_axis"])
    if not feasible:
        return None
    peel = min(feasible)
    axis = total // peel
    assert axis * peel == total and axis == max(total // p for p in feasible)
    assert all(p == peel or p > peel or total > p * gates["max_axis"] for p in marked)
    if axis <= gates["min_axis"] or not mask_admitted(N, gates, axis, peel):
        return None
    return peel, axis


def extra_region_gate(gates, q, d):
    # q is at or below N^(14/15), so this is the first branch of (82).
    return integer_power(d, 8) * integer_power(q, 3) <= gates["extra_region"]


def single_gate(N, gates, q, d):
    return (d <= gates["max_high_minimum"] and not extra_region_gate(gates, q, d)
            and mask_admitted(N, gates, q, d))


def addressed_peel(N, x, W, H, q, d, factors, marked, peel, axis, axes):
    e, rem = divmod(x, axis * peel)
    assert rem == 0 and e <= N and axis * peel == q * d and d <= N < q * d
    assert prod(marked) == d and all(pulse(p, d) for p in marked)
    positions = tuple(p for p, depth in factors if p != q and depth == 1 and pulse(p, e))
    assert prod(positions) == e
    companion = 1 - 2 * (len(positions) % 2)
    w = address_weight(x, N * N, H, axes)
    cell = describe_cell(x, W, q, d, e, factors, True, w)
    cell.update({"axis": axis, "peel": peel, "marked_labels": marked, "marked_sign": -1,
                 "companion_labels": positions, "companion_sign": companion})
    for edge in (N * N, N * (N + 2), x):
        for pulse_divisor in (2, 3, 5, 7):
            base = axis * peel
            d1 = axis * (peel * pulse_divisor)
            assert d1 == base * pulse_divisor
            quotient, base_rem = divmod(edge, base)
            assert divmod(edge, d1) == (quotient // pulse_divisor,
                                       base_rem + base * (quotient % pulse_divisor))
    return cell


def replay(N, bank, least):
    gates = shell_gates(N, least)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 6)
    counts, bins, cases = Counter(), defaultdict(Counter), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        factors = profile_from_flicker(x, raw)
        if factors[0][0] <= gates["head"] or factors[-1][0] > N:
            continue
        if any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        for q in labels:
            if not gates["pivot_floor"] < q <= gates["pivot_top"]:
                continue
            remaining = tuple(p for p in labels if p != q)
            ranks = (1, 3) if q <= gates["pivot_top_triple"] else (1,)
            for rank in ranks:
                for marked in combinations(remaining, rank):
                    d = prod(marked)
                    if not gates["min_mark"] < d <= N or q * d <= N:
                        continue
                    if rank == 1:
                        if not single_gate(N, gates, q, d):
                            continue
                        peel, axis, category = d, q, "single"
                    else:
                        result = expand_peel(N, gates, q, d, marked)
                        last = marked[-1]
                        last_axis = q * (d // last)
                        last_admitted = (gates["min_axis"] < last_axis <= gates["max_axis"]
                                         and mask_admitted(N, gates, last_axis, last))
                        if last_admitted:
                            assert result is not None
                        if result is None:
                            continue
                        peel, axis = result
                        category = ("first", "middle", "last")[marked.index(peel)]
                        assert axis >= last_axis or last_axis > gates["max_axis"]
                        counts["fixed_last_only_missed"] += int(not last_admitted)
                    cell = addressed_peel(N, x, W, H, q, d, factors, marked, peel, axis, axes)
                    counts[category + "_arm"] += 1
                    sign = "opposite" if cell["companion_sign"] == 1 else "matching"
                    counts[sign + "_companion"] += 1
                    bins[len(labels) % 4, x % 12, x % 4][category + "_" + sign] += 1
                    cases.setdefault(category + "_" + sign, cell)
    return {"N": N, "W": W, "H": H, "Z": gates["head"], "factorial_rung": ruler,
            "checks": dict(counts), "rotor_mod12_mod4_bins": [[list(k), v] for k, v in sorted(bins.items())],
            "addressed_cases": cases}


def large_controls(least):
    controls = []
    for category, witnesses in OTHER_PEEL_CONTROL:
        q, *tail = proth_labels(witnesses)
        labels = sorted((q, *tail))
        x = prod(labels)
        N = isqrt(x)
        gates = shell_gates(N, least)
        assert len(set(labels)) == len(labels) and N * N < x <= N * (N + 2)
        assert all(gates["head"] < p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
        assert gates["pivot_floor"] < q <= gates["pivot_top"]
        marked = tuple(tail[:1] if category == "single" else tail[:3])
        d = prod(marked)
        assert gates["min_mark"] < d <= N < q * d and not extra_region_gate(gates, q, d)
        if category == "single":
            assert single_gate(N, gates, q, d)
            peel, axis = d, q
        else:
            assert q <= gates["pivot_top_triple"]
            peel, axis = expand_peel(N, gates, q, d, marked)
            assert peel == marked[("first", "middle", "last").index(category)]
            last_axis = q * (d // marked[-1])
            old_domain = (gates["legacy_min_axis"] < last_axis <= gates["legacy_max_axis"]
                          and marked[-1] <= gates["legacy_peel"] and lower_mask_gate(N, last_axis, marked[-1]))
            assert not old_domain and not lower_mask_gate(N, q, d)
        W = 30030
        H = N // W * W
        axes = shift_axes(N, H, 6)
        cap = cutoff(N, 2 * THETA)
        assert lower_mask_gate(N, axis, peel) and any(carry_gates(N, axis, q * d * cap))
        cell = addressed_peel(N, x, W, H, q, d, [(p, 1) for p in labels], marked, peel, axis, axes)
        assert cell.pop("address_weight") > 0
        cell.update({"N": N, "N_bits": N.bit_length(), "category": category, "W": W, "H": H,
                     "factorial_rung": factorial_ruler(N), "proth_witnesses": witnesses,
                     "paired_score": cell["companion_sign"] - 1})
        controls.append(cell)
    return controls


def main():
    bounds = directed_ceiling()
    least = Fraction(bounds["least"])
    shells = (2350, 20887, 117091, 510510)
    bank = source_bank(max(shells))
    data = [replay(N, bank, least) for N in shells]
    controls = large_controls(least)
    totals = Counter()
    for result in data:
        totals.update(result["checks"])
    for cell in controls:
        totals["large_" + cell["category"]] += 1
    totals = {k: v for k, v in totals.items() if v > 0}
    result = {"all_checks_ok": True, "native_operator_receipts": totals,
              "bounds": bounds, "shells": data, "large_controls": controls}
    (HERE / "transferable_peel_capacity_receipt.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"counts": totals, "bounds": bounds}, sort_keys=True))


if __name__ == "__main__":
    main()
