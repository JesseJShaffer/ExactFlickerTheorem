#!/usr/bin/env python3
"""Direct the two sieve mask levels after a guarded prefix crosses the cap."""

from fractions import Fraction
import hashlib
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_coupled_depth_pair_bound import LAM_HI, prefix_weight_tables
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_prefix_carry import (
    MASK_FULL_LEVEL, cap_modulus, check_mask, deeper_credit, long_single_credit, third_arm_credit,
)
from verify_near_source_phase import factorial_ruler
from verify_pivot_axis_exchange import carry_gates
from verify_pivot_density_balance import (
    DENSITY_SCALE, MESH, SCALE, THETA, buchstab_mass_enclosure, dickman_enclosure, tick,
)
from verify_quintet_physical_debit import upper_ticks
from verify_reciprocal_stationary_carry import level_range, proth_near
from verify_stationary_shift_frontier import shift_axes


HERE = Path(__file__).resolve().parent
GUARDED_INTERCEPT = Fraction(18, 13) - Fraction(877, 3250)
GUARDED_PIVOT_SLOPE = Fraction(4, 13)
PIVOT_CUTS = tuple(Fraction(i, 1000) for i in (240, 250, 260, 265, 270, 275, 280, 285))


def guarded_low_charge(panels, cut, rho, mass):
    dg = (cut - THETA) / panels
    dv = Fraction(1, panels)
    charge, upper_gain, lower_gain = 0, 0, 0
    for i in range(panels):
        g0, g1 = THETA + i * dg, THETA + (i + 1) * dg
        for j in range(panels):
            b0 = 1 - g1 * (1 - j * dv)
            b1 = 1 - g0 * (1 - (j + 1) * dv)
            original = max(level_range(b0, b1)[0] - g1, 1 - b1)
            prefix = MASK_FULL_LEVEL - g1 - b1
            same = max(original, prefix) if prefix > THETA else original
            tested = GUARDED_INTERCEPT - GUARDED_PIVOT_SLOPE * g1 - b1
            upper = max(same, tested) if tested > THETA else same
            lower = upper if b1 <= 1 - THETA else same
            upper_gain += upper > same
            lower_gain += lower > same
            su, sl, s0 = upper / THETA, lower / THETA, same / THETA
            assert min(su, sl, s0) > 0
            if su <= 3:
                F = 2 / su
            else:
                F = Fraction(mass[1][tick(su, True)] + rho[tick(su - 1, False)], DENSITY_SCALE) / su
            if sl <= 2:
                f = 0
            else:
                f = Fraction(max(0, mass[0][tick(sl, False)] - rho[tick(sl - 1, False)]),
                             DENSITY_SCALE) / sl
            equal_depth_gap = Fraction(rho[max(0, tick(s0 - 1, False))], DENSITY_SCALE) / s0
            gap = min(equal_depth_gap, max(0, (F - f) / 2))
            charge += upper_ticks(Fraction(57, 100) * gap * dg * dv * g1 / (THETA * THETA))
    return charge, upper_gain, lower_gain


def guarded_schedules():
    payload = (HERE / "mask_prefix_carry_receipt.json").read_bytes()
    previous = json.loads(payload)["bounds"]
    assert previous["scale"] == SCALE and previous["high"] == "161/200" and previous["least"] == "1/3"
    rho = dickman_enclosure(20 * MESH)[1]
    mass = buchstab_mass_enclosure(20 * MESH)
    old = {case["low"]: case for case in previous["schedules"]}
    short_credit = old["27/100"]["short_prime_credit_ticks"]
    reserve = previous["unaffected_reserve_ticks"] + short_credit
    snapshots, denominators = prefix_weight_tables()
    plans = []
    for cut in PIVOT_CUTS:
        charge, upper_cells, lower_cells = guarded_low_charge(240, cut, rho, mass)
        prior = old.get(str(cut))
        if prior is not None:
            margin = prior["strict_residual_ceiling_ticks"] + prior["low_charge_upper_ticks"] - charge
            three = prior["rank_three_credit_ticks"]
            deep = prior["deeper_credit_ticks"]
            long_prime = prior["long_prime_credit_ticks"]
        else:
            three = third_arm_credit(144, cut)
            deep = deeper_credit(132, cut, snapshots, denominators)
            long_prime = long_single_credit(128, cut)
            margin = reserve + sum(three) + sum(deep.values()) + long_prime - charge
        plans.append({"cut": str(cut), "low_charge_upper_ticks": charge,
                      "upper_level_gain_boxes": upper_cells, "lower_level_gain_boxes": lower_cells,
                      "rank_three_credit_ticks": three, "deeper_credit_ticks": deep,
                      "long_prime_credit_ticks": long_prime, "strict_residual_ceiling_ticks": margin})
    assert next(p["strict_residual_ceiling_ticks"] for p in plans if p["cut"] == "7/25") > 0
    return {"scale": SCALE, "prior_sha256": hashlib.sha256(payload).hexdigest(),
            "unaffected_and_short_prime_reserve_ticks": reserve, "high": previous["high"],
            "least": previous["least"], "schedules": plans}


def tested_crossing_control():
    bits = 1381
    target = 1 << bits
    witnesses = []

    def factor(near):
        p, witness = proth_near(near)
        witnesses.append(witness)
        return p

    d, q = (factor(1 << (bits * j // 1000)) for j in (895, 255))
    labels = tuple(factor(1 << (bits * j // 1000)) for j in (43, 36, 18, 16))
    v = factor(target * target // (q * d * prod(labels)))
    sources = tuple(sorted((q, d, v, *labels)))
    x = prod(sources)
    N = isqrt(x)
    D = 1 << (bits * 136 // 1000)
    T = 1 << int(bits * LAM_HI)
    assert len(set(sources)) == len(sources)
    assert max(labels) <= replay_head(N) and all(p * p <= x and pulse(p, x) and not pulse(p * p, x)
                                                for p in sources)
    assert max(sources) <= N and N * N < x <= N * (N + 2)
    W, H = 30030, N // 30030 * 30030
    ruler = factorial_ruler(N)
    axes = shift_axes(N, H, ruler[0])
    start = max(N * N, x - H)
    assert start - N * N <= sum(z - 1 for z in axes)
    assert start < x <= start + H <= N * (N + 2)
    reads = [check_mask(z, W, q, d, labels, T, D) for z in (start, x, start + H)]
    hit = reads[1]
    assert hit["retained"] and hit["lifted_rem"] == 0 and len(hit["moved_labels"]) == 3
    p = hit["remaining_labels"][0]
    P = hit["axis"]
    M = P * hit["other_axis"]
    assert T < P * p and P * p * p < d * D and T * T < P * d * D
    assert not any(carry_gates(N, d, M))
    assert any(carry_gates(N, P, M))
    old_split_cut = cap_modulus(LAM_HI)
    assert (M.bit_length() - 1) * old_split_cut.denominator > N.bit_length() * old_split_cut.numerator
    cap_const = 18 * LAM_HI - Fraction(877, 250)
    assert 13 * M.bit_length() < cap_const * (N.bit_length() - 1) + 9 * (q.bit_length() - 1)
    return {"N": N, "W": W, "H": H, "ruler": ruler, "mask_level": D, "long_cap": T,
            "next_guarded": False, "previous_guarded_label": hit["moved_labels"][-1], "sources": sources,
            "witnesses": witnesses, "rotor": len(sources) % 4, "mod12": x % 12, "reads": reads}


def main():
    control = tested_crossing_control()
    bounds = guarded_schedules()
    count = {"tested_crossing_inequality": 1, "old_head_only_range_failures": 1, "addressed_phase_reads": 3}
    receipt = {"all_checks_ok": True, "native_operator_receipts": count, "guarded_control": control,
               "bounds": bounds}
    (HERE / "guarded_mask_carry_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(bounds, sort_keys=True))


if __name__ == "__main__":
    main()
