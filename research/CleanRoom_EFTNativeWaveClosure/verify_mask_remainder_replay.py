#!/usr/bin/env python3
"""Replay the oriented remainder and its exact reciprocal partners."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_prefix_carry import HIGH_PIVOT, LAM_HI, LAM_LO, LEAST, MASK_SHORT_CAP, cap_modulus
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import THETA, integer_power
from verify_reciprocal_stationary_carry import DEGREES, branch
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff
from verify_weighted_pivot_frontier import log_interval


HERE = Path(__file__).resolve().parent
CUTS = tuple(Fraction(i, 1000) for i in (240, 250, 260, 265, 270, 275, 280))


def clear_power_gate(intercept, slope):
    """Clear the exponents in small * N^(2 theta - intercept) < axis^slope."""
    offset = 2 * THETA - intercept
    order = next(i for i in range(1, offset.denominator * slope.denominator + 1)
                 if (i * offset).denominator == (i * slope).denominator == 1)
    return order, int(order * offset), int(order * slope)


def shell_limits(N):
    head = replay_head(N)
    cuts = {k: cutoff(N, a) for k, a in {
        "short": 3 * THETA, "min_axis": LAM_LO, "max_axis": LAM_HI, "least": LEAST,
        "star": Fraction(4, 5), "high": HIGH_PIVOT, "rank_three_peel": Fraction(11, 40),
        "mask_short": MASK_SHORT_CAP, "extra": Fraction(499, 125),
        "stationary_switch": 1 - Fraction(61, 1125),
        "whole": LAM_HI - 2 * THETA, "split": cap_modulus(LAM_HI) - 2 * THETA,
        "first_level": Fraction(89, 25),
    }.items()}
    # Use strict lower room at the marked support boundary.
    for name, exponent in (("whole", LAM_HI - 2 * THETA),
                           ("split", cap_modulus(LAM_HI) - 2 * THETA),
                           ("first_level", Fraction(89, 25))):
        if integer_power(cuts[name], exponent.denominator) == integer_power(N, exponent.numerator):
            cuts[name] -= 1
    return head, cuts


def select_classifier(N, cuts):
    extra_branches = []
    for degree in DEGREES:
        _, _, intercept, slope = branch(degree)
        r, n, p = clear_power_gate(intercept - slope, slope)
        extra_branches.append((r, n, p))
    stationary_scale = integer_power(N, 83)
    nlo, nhi = log_interval(N)

    def extra_fit(axis, small):
        if axis <= cuts["stationary_switch"]:
            return False
        alo, ahi = log_interval(axis)
        slo, shi = log_interval(small)
        for r, n, p in extra_branches:
            if r * shi + n * nhi < p * alo:
                return True
            if r * slo + n * nlo < p * ahi:
                if integer_power(small, r) * integer_power(N, n) < integer_power(axis, p):
                    return True
        return False

    @lru_cache(maxsize=65536)
    def below_mask_level(axis, small, shifted):
        if axis * axis * axis * small * small * small * small <= cuts["first_level"]:
            return True
        if integer_power(small, 300) * stationary_scale < integer_power(axis, 150):
            return True
        if not shifted:
            return False
        if axis <= cuts["whole"] or axis * small <= cuts["split"]:
            return True
        return extra_fit(axis, small)

    def classify(q, d, labels):
        if d <= cuts["short"]:
            return "short"
        if integer_power(d, 8) * q * q * q <= cuts["extra"]:
            return "mean"
        if len(labels) == 1:
            if d <= cuts["least"] and below_mask_level(q, d, d <= cuts["mask_short"]):
                return "short_prime"
            if q <= cuts["mask_short"] and cuts["min_axis"] < d <= cuts["max_axis"]:
                if below_mask_level(d, q, True):
                    return "long_prime"
        elif len(labels) == 3 and q <= cuts["star"]:
            for p in labels:
                axis = q * (d // p)
                if axis <= cuts["max_axis"]:
                    if cuts["min_axis"] < axis and below_mask_level(axis, p, p <= cuts["rank_three_peel"]):
                        return "three"
                    break
        elif len(labels) >= 5 and len(labels) % 2:
            p = labels[-1]
            axis = q * (d // p)
            if cuts["min_axis"] < axis <= cuts["max_axis"] and p <= cuts["least"]:
                if below_mask_level(axis, p, p <= cuts["mask_short"]):
                    return "deeper"
        return "remaining"

    return classify


def score_ticks(value, q, w, bounds):
    lo, hi = log_interval(q)
    if value < 0:
        lo, hi = hi, lo
    bounds[0] += value * w * lo
    bounds[1] += value * w * hi


def addressed_example(x, W, q, d, e, labels, side, mate):
    for m in (q * d, q * e):
        quotient, r = divmod(x, m)
        assert quotient > 0 and r == x % q + q * ((x // q) % (m // q)) == 0
    return {"x": x, "wave": x // W, "slot": x % W, "pivot": q, "d": d, "e": e,
            "divisor": q * d, "u_cof": e, "rem": 0, "labels": labels,
            "rotor": len(labels) % 4, "mod12": x % 12, "mod4": x % 4,
            "arm": side, "reciprocal_arm": mate}


def replay(N, bank):
    head, cuts = shell_limits(N)
    classify = select_classifier(N, cuts)
    starts = tuple(cutoff(N, cut) for cut in CUTS)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, ruler[0])
    shift_counts = convolve_shifts(axes)
    normalization = H
    for n in axes:
        normalization *= n
    prefix = [0]
    for count in shift_counts:
        prefix.append(prefix[-1] + count)
    totals = [[[0, 0], [0, 0]] for _ in CUTS]
    counts, controls = Counter(), {}
    L = N * N
    for x, raw in proper_flicker_rows(N, bank).items():
        factors = profile_from_flicker(x, raw)
        if factors[0][0] <= head or factors[0][0] > cuts["least"] or factors[-1][0] > N:
            continue
        if any(e != 1 for _, e in factors):
            continue
        labels = tuple(p for p, _ in factors)
        parity = len(labels) % 2
        pos = x - L
        weight = prefix[min(len(shift_counts), pos)] - prefix[max(0, min(len(shift_counts), pos - H))]
        if not weight:
            continue
        for q in labels:
            if not starts[0] < q <= cuts["high"]:
                continue
            tail = tuple(p for p in labels if p != q)
            arms = {}
            for d, rank in divisor_rotor_labels(tail):
                if d <= N < q * d:
                    assert pulse(q * d, x)
                    e, rem = divmod(x, q * d)
                    assert not rem and e <= N
                    marked = tuple(p for p in tail if pulse(p, d))
                    assert len(marked) == rank
                    arms[d] = (e, 1 - 2 * (rank % 2), classify(q, d, marked))
            direct = sum(sign for e, sign, kind in arms.values() if kind == "remaining")
            pairs = 0
            for d, (e, sd, kd) in arms.items():
                if d > e:
                    continue
                assert d < e
                rd, se, ke = arms[e]
                assert rd == d and (sd == se) == bool(parity)
                bd, be = kd == "remaining", ke == "remaining"
                contribution = sd * bd + se * be
                pairs += contribution
                if not parity and bd and be:
                    assert contribution == 0
                    counts["even_both_retained_cancel"] += 1
                if not parity and bd != be:
                    counts["even_single_retained_positive" if contribution > 0 else
                           "even_single_retained_negative"] += 1
                    key = (kd, ke, contribution)
                    controls.setdefault(key, addressed_example(x, W, q, d, e, labels, kd, ke))
                if parity and bd and be:
                    assert abs(contribution) == 2
                    counts["odd_both_retained"] += 1
                counts["reciprocal_pairs"] += 1
            assert direct == pairs
            for i, bottom in enumerate(starts):
                if q > bottom and pairs:
                    score_ticks(pairs, q, weight, totals[i][parity])
    # log_interval uses a common fixed point scale of 10^12.
    normalization *= 1_000_000_000_000
    return {"N": N, "W": W, "H": H, "ruler": ruler, "head": head, "counts": dict(counts),
            "intervals": {str(cut): {"even": row[0], "odd": row[1],
                                    "total": [a + b for a, b in zip(*row)]}
                          for cut, row in zip(CUTS, totals)},
            "denominator": normalization, "same_address_controls": list(controls.values())}


def main():
    settings = (20887, 117091, 510510)
    bank = source_bank(settings[-1])
    shells = [replay(N, bank) for N in settings]
    summary = Counter()
    for row in shells:
        summary.update(row["counts"])
    assert summary["even_both_retained_cancel"] > 0 and summary["even_single_retained_positive"] > 0
    receipt = {"all_checks_ok": True, "native_operator_receipts": dict(summary), "shells": shells}
    (HERE / "mask_remainder_replay_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"counts": summary, "shells": [
        {"N": r["N"], "denominator": r["denominator"], "intervals": r["intervals"]} for r in shells
    ]}, sort_keys=True))


if __name__ == "__main__":
    main()
