#!/usr/bin/env python3
"""Enclose the high pivot debit on its signed reciprocal collar."""

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_axis_exchange import carry_gates, proth_labels
from verify_pivot_density_balance import (
    DENSITY_SCALE, MESH, SCALE, THETA, buchstab_mass_enclosure, dickman_enclosure,
    further_sector_floor, integer_power, level_bounds, tick,
)
from verify_quintet_physical_debit import upper_ticks
from verify_reciprocal_pivot_pairs import pivot_reads, truncated_short_credit
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_transferable_peel_capacity import LAM_HI, cutoff, singleton_arm_credit
from verify_weighted_pivot_frontier import describe_cell, mask_product_level


HERE = Path(__file__).resolve().parent
TRANSFER_CAP = Fraction(22, 25)
QUARTIC_CAP = Fraction(161, 200)
LABEL_CONTROLS = (
    ("odd", ((849, 877, 7), (513, 45, 5), (521, 47, 3), (581, 91, 3), (1287, 890, 19))),
    ("even", ((849, 877, 7), (513, 45, 5), (521, 47, 3), (581, 91, 3), (745, 434, 3), (955, 446, 3))),
    ("closed", ((1407, 1764, 5), (657, 100, 5), (547, 104, 3), (537, 106, 13), (1027, 1876, 3))),
    ("triple", ((843, 810, 5), (543, 46, 5), (521, 47, 3), (555, 48, 7),
                (517, 50, 3), (543, 460, 13), (551, 469, 3))),
)
MASK_CONTROL = ((133, 30, 3), (135, 31, 7), (157, 32, 3), (141, 33, 5), (175, 36, 3))


def replay_head(N):
    order = THETA.denominator
    value = integer_power(N, THETA.numerator)
    lo, hi = 0, 1 << ((value.bit_length() + order - 1) // order)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if integer_power(mid, order) <= value:
            lo = mid
        else:
            hi = mid
    assert integer_power(lo, order) <= value < integer_power(lo + 1, order)
    return lo


def mask_upper(level, head, densities):
    depth = level / head
    assert 0 < depth <= 8
    if depth <= 3:
        return 2 / level
    rho, mass = densities
    numerator = mass[tick(depth, True)] + rho[tick(depth - 1, False)]
    return Fraction(numerator, DENSITY_SCALE) / level


def attached_mask_upper(g0, g1, used, head, choices, original, densities,
                        attached_level=mask_product_level):
    price, selected = original, "pivot"
    for label, (p0, p1) in choices:
        if g1 + p1 > LAM_HI:
            continue
        axis = g0 + p0
        room = axis + attached_level(axis) - used
        if room <= 0:
            continue
        candidate = mask_upper(room, head, densities)
        if candidate < price:
            price, selected = candidate, label
    return price, selected


def coupled_star_ceiling(cap, wide, local, labels, densities, attached_level=mask_product_level):
    tail = 1 - THETA
    split = max(cap, 1 - 2 * THETA)
    naive = lifted = 0
    axes = Counter()
    for lo, hi in ((cap, split), (split, tail)):
        if hi <= lo:
            continue
        dg = (hi - lo) / wide
        for i in range(wide):
            g0, g1 = lo + i * dg, lo + (i + 1) * dg
            h0, h1 = 1 - g1, 1 - g0
            cut0, cut1 = max(h0, 2 * THETA), max(h1, 2 * THETA)
            dt0, dt1 = (2 * h0 - cut0) / local, (2 * h1 - cut1) / local
            base = level_bounds(g0, g1)[0]
            for j in range(local):
                t0, t1 = cut0 + j * dt0, cut1 + (j + 1) * dt1
                a0, a1 = max(THETA, t0 - h1), min(t1 / 2, max(THETA, t1 - h0))
                span = min(t1 / 2 - THETA, h1 - t0 / 2)
                if span <= 0:
                    continue
                mass = 2 * dg * dt1 * span / labels
                used = g1 + t1
                for k in range(labels):
                    v0, v1 = Fraction(k, labels), Fraction(k + 1, labels)
                    p0, p1 = (1 - v0) * a0 + v0 * t0 / 2, (1 - v1) * a1 + v1 * t1 / 2
                    r0, r1 = max(t0 / 2, t0 - p1), min(h1, t1 - p0)
                    assert p0 <= p1 and r0 <= r1
                    original = mask_upper(base - t1, p0, densities)
                    choices = (("least_attached", (p0, p1)), ("larger_attached", (r0, r1)))
                    switched, label = attached_mask_upper(g0, g1, used, p0, choices,
                                                          original, densities, attached_level)
                    common = mass / (p0 * r0)
                    naive += upper_ticks(common * original)
                    lifted += upper_ticks(common * switched)
                    axes[label] += 1
    return {"pivot_only_ticks": naive, "placed_debit_ticks": lifted, "axes": dict(axes)}


def short_triple_ceiling(cap, panels, densities):
    end = 1 - 3 * THETA
    if cap >= end:
        return 0
    dg = (end - cap) / panels
    upper = 0
    for i in range(panels):
        g0, g1 = cap + i * dg, cap + (i + 1) * dg
        h = 1 - g0
        width = (h - 3 * THETA) / THETA
        density = width * width * width / 36
        upper += upper_ticks(2 * dg * density * mask_upper(level_bounds(g0, g1)[0] - h, THETA, densities))
    return upper


def bound_schedules():
    high = (HERE / "high_minimum_split_receipt.json").read_bytes()
    previous = {r["least"]: r for r in json.loads(high)["schedules"]}
    old = json.loads((HERE / "reciprocal_pivot_pairs_receipt.json").read_text())["bounds"]["routes"][0]
    rho = dickman_enclosure(8 * MESH)
    mass = buchstab_mass_enclosure(8 * MESH)
    plans = ((Fraction(881, 1000), "11/40"), (TRANSFER_CAP, "11/40"),
             (Fraction(43, 50), "29/100"), (Fraction(83, 100), "61/200"),
             (QUARTIC_CAP, "1/3"))
    schedules = []
    densities = rho[1], mass[1]
    for cap, least in plans:
        debit = coupled_star_ceiling(cap, 96, 80, 12, densities)
        triples = short_triple_ceiling(cap, 512, densities)
        short_credit = truncated_short_credit(cap, 192, rho, mass) if cap > 1 - 3 * THETA else 0
        further_credit = further_sector_floor(cap, 192, rho, mass)
        single_credit = singleton_arm_credit(Fraction(least), 192, cap)
        prior = previous[least]
        frozen = prior["strict_remaining_ceiling_ticks"] - prior["singleton_credit_ticks"]
        frozen += old["pair_debit_upper_ticks"] - old["short_credit_lower_ticks"] - old["further_credit_lower_ticks"]
        ceiling = frozen + short_credit + further_credit + single_credit - debit["placed_debit_ticks"] - triples
        schedules.append({"cap": str(cap), "least_source": least, "short_credit_ticks": short_credit,
                          "singleton_credit_ticks": single_credit, "further_credit_ticks": further_credit,
                          "short_triple_debit_ticks": triples,
                          "strict_remaining_ceiling_ticks": ceiling, **debit})
    return {"prior_sha256": hashlib.sha256(high).hexdigest(), "scale": SCALE, "schedules": schedules}


def star_products(x, N, W, q, factors, w, axis_fits):
    labels = tuple(p for p, _ in factors)
    direct, low, phase, short, _ = pivot_reads(x, q, labels, N)
    least = min(p for p in labels if p != q)
    pair_catalog = [(r, p) for r, p in combinations(short, 2) if N < q * r * p]
    short_faces = len(short) * (len(short) - 1) // 2 - len(pair_catalog)
    triples = [r for r in combinations(short, 3) if q * prod(r) <= N]
    star = [(r, p) for r, p in pair_catalog if r == least]
    paid_singletons = max(0, len(short) - 1) - len(star)
    collar = [r for r in triples if least not in r and N < q * least * prod(r)]
    pair_collar = sum(least not in (a, b) and q * a * b <= N < q * least * a * b
                      for a, b in combinations(short, 2))
    collar_score = int(N < q * least) - len(star) + pair_collar - len(collar)
    assert 0 <= paid_singletons <= short_faces and low == 1 - len(short) + short_faces - len(triples)
    assert low == collar_score and direct <= 2 * (len(star) + len(collar))
    records = []
    for r, p in star:
        base = q * (r * p)
        cof, rem = divmod(x, base)
        assert rem == 0 and N < base and q * base <= N * N
        assert q < cof <= N and all(v > r for v in labels if v not in (q, r, p))
        assert pulse(base, x) and prod(v for v in labels if v not in (r, p, q)) == cof
        choices = [(q * a, b) for a, b in ((r, p), (p, r)) if axis_fits(q * a)]
        axis, rest = max([(q, r * p), *choices])
        assert axis * rest == base
        record = describe_cell(x, W, q, r * p, cof, factors, True, w)
        record.update({"least_short_source": r, "other_short_source": p,
                       "long_axis": axis, "other_axis": rest, "short_pair_faces": short_faces,
                       "all_long_pairs": len(pair_catalog), "star_pairs": len(star), "signed_pivot_read": direct})
        records.append(record)
    triple_records = []
    for labels3 in collar:
        marked = prod(labels3)
        m = q * marked
        e, rem = divmod(x, m)
        assert rem == 0 and pulse(m, x) and m <= N < e
        assert pulse(least, e)
        record = describe_cell(x, W, q, marked, e, factors, True, w)
        record.update({"least_short_source": least, "triple_labels": labels3,
                       "lifted_modulus": m * least, "signed_pivot_read": direct})
        triple_records.append(record)
    return {"score": direct, "phase": phase, "short_count": len(short), "short_faces": short_faces,
            "all_long_pairs": len(pair_catalog), "star_pairs": len(star), "records": records,
            "paid_singletons": paid_singletons, "short_triples": len(triples),
            "triple_collar_faces": len(collar), "triple_records": triple_records}


def scan_shell(N, bank):
    lower, upper = N * N, N * (N + 2)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 6)
    Z = cutoff(N, THETA)
    floor = cutoff(N, QUARTIC_CAP)
    limit = cutoff(N, LAM_HI)
    counts, bins, examples = Counter(), defaultdict(Counter), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        if raw[0] <= Z or raw[-1] <= floor:
            continue
        factors = profile_from_flicker(x, raw)
        if any(depth != 1 for _, depth in factors) or factors[-1][0] > N:
            continue
        for q, _ in factors:
            if q <= floor or q * (Z + 1) > N or q * integer_power(Z + 1, 4) <= N:
                continue
            assert lower < x <= upper
            result = star_products(x, N, W, q, factors, address_weight(x, lower, H, axes),
                                   lambda axis: axis <= limit)
            removed = result["all_long_pairs"] - result["star_pairs"]
            counts["pivot_reads"] += 1
            counts["short_pair_faces"] += result["short_faces"]
            counts["short_pairs_through_least"] += result["paid_singletons"]
            counts["discarded_nonstar_pairs"] += removed
            counts["kept_pairs"] += result["star_pairs"]
            counts["kept_triples"] += result["triple_collar_faces"]
            label = "positive" if result["score"] > 0 else "nonpositive"
            key = len(factors) % 4, x % 12, x % 4
            bins[key][label] += 1
            counts[label + "_reads"] += 1
            if label not in examples and result["records"]:
                examples[label] = result["records"][0]
            if "triple" not in examples and result["triple_records"]:
                examples["triple"] = result["triple_records"][0]
    return {"N": N, "W": W, "H": H, "Z": Z, "factorial_rung": ruler, "counts": counts,
            "rotor_mod12_mod4": [[list(k), v] for k, v in sorted(bins.items())], "examples": examples}


def large_controls():
    controls = {}
    mask_primes = tuple(proth_labels(MASK_CONTROL))
    j = prod(mask_primes)
    for category, witnesses in LABEL_CONTROLS:
        q, *tail = proth_labels(witnesses)
        labels = tuple(sorted((q, *tail)))
        x = prod(labels)
        N = isqrt(x)
        L, U = N * N, N * (N + 2)
        W = 30030
        H = N // W * W
        Z = replay_head(N)
        assert len(set(labels)) == len(labels) and L < x <= U
        assert all(Z < p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
        cap = QUARTIC_CAP if category == "triple" else TRANSFER_CAP
        order = 3 if category == "triple" else 2
        assert integer_power(q, cap.denominator) > integer_power(N, cap.numerator)
        assert q * integer_power(Z + 1, order) <= N < q * integer_power(Z + 1, order + 1)
        weight = address_weight(x, L, H, shift_axes(N, H, 6))
        assert weight > 0
        axis_limit_power = integer_power(N, LAM_HI.numerator)
        result = star_products(x, N, W, q, [(p, 1) for p in labels], weight,
                               lambda axis: integer_power(axis, LAM_HI.denominator) <= axis_limit_power)
        if category == "triple":
            assert result["score"] == 2 and result["short_count"] == 4
            assert result["star_pairs"] == 0 and result["triple_collar_faces"] == 1
        else:
            assert result["score"] == (2 if category == "odd" else 0)
            assert result["short_count"] == 3 and result["all_long_pairs"] > result["star_pairs"]
            assert result["short_faces"] == (2 if category == "closed" else 1)
            assert result["star_pairs"] == (0 if category == "closed" else 1)
        if category == "odd":
            cell = result["records"][0]
            m = cell["divisor"]
            axis = cell["long_axis"]
            assert all(p < cell["least_short_source"] for p in mask_primes)
            assert not any(carry_gates(N, q, m * j)) and any(carry_gates(N, axis, m * j))
            lifted = []
            for edge in (L, U, x):
                cof, rem = divmod(edge, m)
                c1, r1 = divmod(edge, m * j)
                assert c1 == cof // j and r1 == rem + m * (cof % j)
                lifted.append({"x": edge, "base_cof": cof, "base_rem": rem, "cof": c1, "rem": r1})
            result["extra_mask_divisor"] = j
            result["lifted_edges"] = lifted
        result.update({"N": N, "N_bits": N.bit_length(), "W": W, "H": H, "Z": Z,
                       "factorial_rung": factorial_ruler(N), "proth_witnesses": witnesses,
                       "x": x, "pivot": q, "t_wave": x // W, "r_slot": x % W})
        controls[category] = result
    return {"mask_proth_witnesses": MASK_CONTROL, "rows": controls}


def main():
    bounds = bound_schedules()
    controls = large_controls()
    Ns = (2350, 20887, 117091, 510510)
    bank = source_bank(max(Ns))
    rows = [scan_shell(N, bank) for N in Ns]
    counts = Counter()
    for row in rows:
        counts.update(row["counts"])
    counts = {k: v for k, v in counts.items() if v}
    counts.update({"cubic_carry_controls": len(controls["rows"]), "extra_mask_lifts": 3,
                   "constructed_triple_crossings": controls["rows"]["triple"]["triple_collar_faces"]})
    data = {"all_checks_ok": True, "native_operator_receipts": counts, "bounds": bounds,
            "observed_shells": rows, "constructed_shells": controls}
    (HERE / "reciprocal_collar_pivot_receipt.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"bounds": bounds, "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
