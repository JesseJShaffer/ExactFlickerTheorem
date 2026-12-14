#!/usr/bin/env python3
"""Check the reciprocal stationary support and directed square-shell transfers."""

from fractions import Fraction
import hashlib
from itertools import accumulate
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_coupled_depth_pair_bound import LAM_HI, LAM_LO, deep_arm_credit
from verify_cubic_reciprocal_pivot import coupled_star_ceiling, replay_head
from verify_near_source_phase import factorial_ruler
from verify_pivot_axis_exchange import carry_gates, gain_floor, two_label_gain_floor
from verify_pivot_density_balance import (
    MESH, SCALE, THETA, buchstab_mass_enclosure, dickman_enclosure, integer_power,
    level_bounds, modular_power, small_pivot_ceiling,
)
from verify_quintet_physical_debit import log_ratio_bounds
from verify_stationary_shift_frontier import shift_axes
from verify_transferable_peel_capacity import (
    PRIME_WEIGHT_SCALE, PIVOT_TOP, attached_pair_measure, ceil_grid, floor_grid, lower_mask_mean,
)
from verify_weighted_pivot_frontier import mask_product_level


HERE = Path(__file__).resolve().parent
OLD_PIVOT_FLOOR = Fraction(11, 50)
OLD_STATIONARY_INTERCEPT = Fraction(997, 3000)
DEGREES = (4, 5, 6, 7, 8)


def branch(degree):
    denominator = (1 << degree) - 2
    reserve = Fraction(degree - 2, 1000)
    intercept = Fraction(degree - 1, 2 * degree) - reserve
    slope = Fraction(denominator - degree, 2 * degree)
    return denominator, reserve, intercept, slope


def check_corners():
    """Check affine inequalities on entire branch intervals by their endpoints."""
    preceding_intercept, preceding_slope = OLD_STATIONARY_INTERCEPT, Fraction(1, 2)
    last = Fraction(1, 15)
    corners = []
    for degree in DEGREES:
        denominator, reserve, intercept, slope = branch(degree)
        switch = (intercept - preceding_intercept) / (slope - preceding_slope)
        assert 0 < switch < last and slope > preceding_slope
        alpha = preceding_intercept - preceding_slope * switch
        assert alpha == intercept - slope * switch
        phi = 1 + switch - 2 * alpha
        main = switch + (1 - degree * phi) / denominator
        coefficient = Fraction(degree, denominator) - Fraction(4, 1 << degree)
        secondary = switch - Fraction(1, denominator) + coefficient * phi
        small_frequency = 2 * phi - (1 - switch)
        fourier_coefficient = alpha + (1 - switch) - 2
        assert main == -2 * degree * reserve / denominator and main < 0
        assert coefficient >= 0 and secondary < 0
        assert small_frequency < 0 and fourier_coefficient < 0
        assert Fraction(1, degree) <= 1 - 2 * intercept <= phi
        corners.append({"degree": degree, "intersection_distance": str(switch),
                        "alpha": str(alpha), "principal": str(main),
                        "secondary": str(secondary), "small_frequency": str(small_frequency)})
        preceding_intercept, preceding_slope, last = intercept, slope, switch
    return corners


def short_level(axis):
    return max(mask_product_level(axis),
               *(a - slope * (1 - axis) for _, _, a, slope in map(branch, DEGREES)))


def level_range(lo, hi):
    switch = Fraction(14, 15)
    return short_level(min(hi, max(lo, switch))), max(short_level(lo), short_level(hi))


def triple_credit(panels, pivot_floor):
    """Lower (93) on the physical selected peel and below the high-minimum bank."""
    dl = (LAM_HI - LAM_LO) / panels
    first, stop = ceil_grid(THETA) + 1, floor_grid(LAM_HI - pivot_floor)
    weights = [0] * first
    for edge in range(first, stop + 1):
        lo = log_ratio_bounds(Fraction(edge), Fraction(edge - 1))[0]
        weights.append(int(PRIME_WEIGHT_SCALE * lo))
    cumulative = tuple(accumulate(weights))
    ticks = [0, 0, 0]
    for i in range(panels):
        l0, l1 = LAM_LO + i * dl, LAM_LO + (i + 1) * dl
        new = level_range(l0, l1)[0]
        old = level_bounds(l0, l1)[0]
        low = max(THETA, 1 - l0)
        high = max(old - 2 * THETA, min(Fraction(11, 40), new - 2 * THETA))
        if high <= low:
            continue
        dt = (high - low) / panels
        sums_lo = ceil_grid(l1 - PIVOT_TOP) + 2
        for j in range(panels):
            t0, t1 = low + j * dt, low + (j + 1) * dt
            sums_hi = floor_grid(min(l0 - pivot_floor, 1 - t1))
            if sums_hi < 2 * first:
                continue
            parts = attached_pair_measure(first, stop, weights, cumulative, sums_lo, sums_hi,
                                          floor_grid(l0 + t0 - LAM_HI), ceil_grid(t1) + 1)
            weight = lower_mask_mean((new - t1) / THETA) * dl * dt / (THETA * t1)
            weight /= 2 * PRIME_WEIGHT_SCALE * PRIME_WEIGHT_SCALE
            for k, part in enumerate(parts):
                ticks[k] += int(weight * part * SCALE)
    return ticks


def directed_transfers():
    old_payload = (HERE / "reciprocal_collar_pivot_receipt.json").read_bytes()
    old = json.loads(old_payload)["bounds"]
    old_low = json.loads((HERE / "reflected_pivot_collar_receipt.json").read_bytes())["bounds"]
    old_deep = json.loads((HERE / "coupled_depth_pair_bound_receipt.json").read_bytes())["bounds"]
    old_three = json.loads((HERE / "transferable_peel_capacity_receipt.json").read_bytes())["bounds"]
    assert old_low["lower_cut"] == str(OLD_PIVOT_FLOOR)
    assert old["scale"] == old_low["scale"] == old_deep["scale"] == old_three["scale"] == SCALE
    old_small = (old_low["unswitched_charge_ticks"] - old_low["one_label_gain_ticks"]
                 - old_low["two_label_gain_ticks"])
    fixed_deep = old_deep["total_deep_gain_ticks"]
    fixed_three = sum(old_three["triple_credit_by_peel_ticks"].values())
    rho = dickman_enclosure(20 * MESH)
    mass = buchstab_mass_enclosure(20 * MESH)
    high_plans = [r for r in old["schedules"] if r["cap"] != "881/1000"]
    high = {r["cap"]: coupled_star_ceiling(Fraction(r["cap"]), 96, 80, 12, (rho[1], mass[1]),
                                          attached_level=short_level) for r in high_plans}
    schedules = []
    for lower in (OLD_PIVOT_FLOOR, Fraction(23, 100), Fraction(47, 200), Fraction(6, 25)):
        charge = small_pivot_ceiling(256, rho[1], lower, level_range)
        one = gain_floor(lower, 32, rho, mass, level_range, short_level)[0]
        two = two_label_gain_floor(lower, 20, rho, mass, level_range, short_level)[0]
        deep = fixed_deep if lower == OLD_PIVOT_FLOOR else sum(deep_arm_credit(144, lower).values())
        triple = triple_credit(144, lower)
        for prior in high_plans:
            debit = high[prior["cap"]]["placed_debit_ticks"]
            ceiling = (prior["strict_remaining_ceiling_ticks"] + old_small - (charge - one - two)
                       + deep - fixed_deep + sum(triple) - fixed_three
                       + prior["placed_debit_ticks"] - debit)
            schedules.append({"low_pivot": str(lower), "high_pivot": prior["cap"],
                              "least_source": prior["least_source"], "complete_low_upper_ticks": charge,
                              "one_label_gain_ticks": one, "two_label_gain_ticks": two,
                              "deep_arm_credit_ticks": deep, "three_label_credits_ticks": triple,
                              "high_pair_debit_ticks": debit, "strict_remaining_ceiling_ticks": ceiling})
    return {"scale": SCALE, "prior_sha256": hashlib.sha256(old_payload).hexdigest(),
            "schedules": schedules, "previous_complete_low_upper_ticks": old_low["unswitched_charge_ticks"]}


def proth_near(target):
    width = target.bit_length()
    shift = max(width - 14, (width + 1) // 2 + 1)
    step = 1 << shift
    least = ((target - 1 + step - 1) // step) | 1
    for k in range(least, least + 4096, 2):
        if k >= step:
            break
        p = k * step + 1
        for a in (3, 5, 7, 11, 13, 17, 19):
            if modular_power(a, (p - 1) // 2, p) == p - 1:
                return p, [k, shift, a]
    raise ValueError("Proth witness search exhausted")


def exact_support(N, P, A, degree):
    _, _, a, slope = branch(degree)
    intercept = slope - a
    denom = next(k for k in range(1, slope.denominator * intercept.denominator + 1)
                 if (k * slope).denominator == (k * intercept).denominator == 1)
    return (integer_power(A, denom) * integer_power(N, int(denom * intercept))
            <= integer_power(P, int(denom * slope)))


def physical_control(bits, degree, axis_tick, short_tick):
    target = 1 << bits
    witnesses = []

    def add_source(near):
        p, witness = proth_near(near)
        witnesses.append(witness)
        return p

    p1, p2 = add_source(1 << (bits * 123 // 1000)), add_source(1 << (bits * 139 // 1000))
    q = add_source((1 << (bits * axis_tick // 1000)) // (p1 * p2))
    p = add_source(1 << (bits * (short_tick - 124) // 1000))
    b1, b2 = add_source(1 << (bits * 36 // 1000)), add_source(1 << (bits * 41 // 1000))
    b3 = add_source((1 << (bits * short_tick // 1000)) // (p * b1 * b2))
    marker = b1 * b2 * b3
    P, A = q * p1 * p2, p * marker
    u = add_source(target * target // (P * A))
    d, e = p1 * p2 * p, marker * u
    x = q * d * e
    N = isqrt(x)
    L, U = N * N, N * (N + 2)
    W, H = 30030, N // 30030 * 30030
    rung, factorial, remainder = factorial_ruler(N)
    axes = shift_axes(N, H, rung)
    shift = max(0, x - L - H)
    start = L + shift
    assert 0 <= shift <= sum(length - 1 for length in axes)
    assert L <= start < x <= start + H <= U
    assert d <= N and e <= N and N < q * d
    assert p1 < p2 < p and sorted((q, p1, p2, p, u))[-1] <= N
    head = replay_head(N)
    assert max(b1, b2, b3) <= head < min(q, p1, p2, p, u)
    labels = sorted((p1, p2, q, p, b1, b2, b3, u))
    assert len(set(labels)) == len(labels) and prod(labels) == x
    assert all(s * s <= x and pulse(s, x) and not pulse(s * s, x) for s in labels)
    assert P * A == q * d * marker and pulse(marker, e)
    assert not any(carry_gates(N, P, P * A)) and exact_support(N, P, A, degree)
    lifts = []
    endpoint_phase_ablation = 0
    for z in (start, x, start + H):
        cof, rem = divmod(z, q * d)
        lift_cof, lift_rem = divmod(z, P * A)
        assert lift_cof == cof // marker and lift_rem == rem + (q * d) * (cof % marker)
        assert z == P * A * lift_cof + lift_rem
        # Compare on the same address after dropping the marker phase.
        endpoint_phase_ablation += int(lift_rem != rem)
        lifts.append({"x": z, "wave": z // W, "slot": z % W, "cofactor": cof, "remainder": rem,
                      "lifted_cofactor": lift_cof, "lifted_remainder": lift_rem})
    first, _, last = lifts
    delta = last["lifted_cofactor"] - first["lifted_cofactor"]
    assert delta == 1 and H + first["lifted_remainder"] - last["lifted_remainder"] == delta * P * A
    flat_delta = H + first["remainder"] - last["remainder"]
    assert flat_delta != delta * P * A
    return {"N": N, "ruler": [rung, factorial, remainder], "W": W, "H": H, "start": start,
            "degree": degree, "long_axis": P, "other_axis": A, "pivot": q, "marked_arm": d,
            "head_marker": marker, "factors_and_depths": [[s, 1] for s in labels],
            "rotor_mod12_mod4": [len(labels) % 4, x % 12, x % 4],
            "old_gates": [False, False], "new_gate": True, "addresses": lifts, "witnesses": witnesses,
            "lifted_frame_pulse_count": delta, "flat_delta_numerator": flat_delta,
            "changed_remainders_without_marker_phase": endpoint_phase_ablation}


def main():
    corners = check_corners()
    controls = [physical_control(*case) for case in ((560, 4, 963, 323), (880, 5, 988, 353),
                                                      (1200, 6, 995, 375))]
    bounds = directed_transfers()
    result = {"all_checks_ok": True, "native_operator_receipts": {
        "addressed_factor_pulses": sum(len(c["factors_and_depths"]) for c in controls),
        "physical_quotient_and_remainder_lifts": sum(len(c["addresses"]) for c in controls),
        "phase_ablation_failures": sum(c["changed_remainders_without_marker_phase"] for c in controls),
        "enlarged_carry_support": len(controls), "affine_corner_checks": len(corners)},
        "descriptions": {"pulse": "native bPulse and proper square horizon",
                         "carry": "lifted_quotient_remainder_identity on each physical endpoint"},
        "symbolic_support_corners": corners, "physical_controls": controls, "bounds": bounds}
    (HERE / "reciprocal_stationary_carry_receipt.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"native_operator_receipts": result["native_operator_receipts"], "bounds": bounds},
                     sort_keys=True))


if __name__ == "__main__":
    main()
