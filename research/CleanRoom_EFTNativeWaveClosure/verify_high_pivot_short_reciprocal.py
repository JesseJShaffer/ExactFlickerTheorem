#!/usr/bin/env python3
"""Direct the common short-divisor mask and replay the reciprocal score."""

from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_guarded_mask_carry import guarded_low_charge
from verify_mask_prefix_carry import chosen_guards
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import (
    DENSITY_SCALE, MESH, SCALE, THETA, buchstab_mass_enclosure, dickman_enclosure, integer_power, tick,
)
from verify_quintet_physical_debit import upper_ticks
from verify_reciprocal_stationary_carry import level_range, proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
CUTS = (Fraction(2, 25), Fraction(9, 100), Fraction(1, 10), Fraction(3, 25), Fraction(9, 50))
SHELLS = (20887, 117091, 510510)
ADAPTIVE_FLOOR = Fraction(161, 200)
ADAPTIVE_CAP = Fraction(997, 1000)
MASK_DEPTH = Fraction(11, 2)


def unsigned_primitive(t):
    return t + (max(0, t - 1) * max(0, t - 1)
                - Fraction(43, 100) * max(0, t - 2) * max(0, t - 2)) / 2


def directed_bounds():
    rho = dickman_enclosure(20 * MESH)
    mass = buchstab_mass_enclosure(20 * MESH)
    w_lower = Fraction(mass[0][tick(MASK_DEPTH, False)], DENSITY_SCALE) / MASK_DEPTH
    gap_upper = Fraction(rho[1][tick(MASK_DEPTH - 1, False)], DENSITY_SCALE) / MASK_DEPTH
    source = json.loads((HERE / "stationary_shift_frontier_receipt.json").read_text())["scalar_enclosure"]
    assert source["scale"] == SCALE
    head_debit = 2 * source["ticks"]["54"]
    options = []
    for cut in CUTS:
        t = (1 - cut) / THETA
        last = tick(t, False)
        positive = w_lower * Fraction(sum(rho[0][1:last + 1]), MESH * DENSITY_SCALE)
        negative = gap_upper * unsigned_primitive(t)
        positive_ticks, negative_ticks = int(SCALE * positive), upper_ticks(negative)
        reserve = positive_ticks - negative_ticks
        charge, _, _ = guarded_low_charge(240, cut, rho[1], mass)
        allowance = reserve - charge - head_debit
        assert allowance > 0
        options.append({"cut": str(cut), "center_lower_ticks": positive_ticks,
                        "mask_gap_upper_ticks": negative_ticks, "short_read_lower_ticks": reserve,
                        "complete_low_upper_ticks": charge, "reciprocal_loss_allowance_ticks": allowance})

    sectors = []
    points = ADAPTIVE_FLOOR, Fraction(17, 20), Fraction(9, 10), 1 - THETA, ADAPTIVE_CAP
    for left, right in zip(points, points[1:]):
        width = (right - left) / 360
        total = composite = 0
        for i in range(360):
            g0, g1 = left + i * width, left + (i + 1) * width
            room = level_range(g0, g1)[0]
            depth = room / max(THETA, 1 - g0)
            lower = Fraction(0)
            if depth > 2:
                lower = Fraction(max(0, mass[0][tick(depth, False)] - rho[1][tick(depth - 1, False)]),
                                 DENSITY_SCALE) / room
            total += int(SCALE * width * lower)
            composite += int(SCALE * width * max(Fraction(0), lower - 2 / room))
        sectors.append({"from": str(left), "to": str(right), "clear_lower_ticks": total,
                        "proper_composite_lower_ticks": composite})
    return {"scale": SCALE, "mask_depth": str(MASK_DEPTH), "head_debit_ticks": head_debit,
            "short_read_routes": options, "adaptive_terminal_sectors": sectors,
            "adaptive_clear_lower_ticks": sum(s["clear_lower_ticks"] for s in sectors),
            "adaptive_proper_composite_lower_ticks": sum(s["proper_composite_lower_ticks"] for s in sectors)}


def read_short_marks(N, x, q, terms):
    e = tuple(p for p, _ in terms if p != q)
    depth_sign = 1 - 2 * (len(e) % 2)
    marks = []
    for d, rank in divisor_rotor_labels(e):
        if d > N // q:
            continue
        m = q * d
        u, rem = divmod(x, m)
        assert rem == 0 and N < u and pulse(m, x)
        cofactor_labels = tuple(p for p in e if pulse(p, u))
        assert len(cofactor_labels) + rank == len(e) and prod(cofactor_labels) == u
        lower_sign = 1 - 2 * (rank % 2)
        upper_sign = 1 - 2 * (len(cofactor_labels) % 2)
        assert upper_sign == depth_sign * lower_sign
        marks.append((m, u, lower_sign, upper_sign))
    return marks


def addressed_sample(W, x, q, mark, terms):
    m, u, sd, su = mark
    return {"x": x, "wave": x // W, "slot": x % W, "q": q, "d": m // q,
            "divisor": m, "u_cof": u, "rem": x % m, "signs": [sd, su],
            "depths": terms, "rotor_mod12_mod4": [len(terms) % 4, x % 12, x % 4]}


def shell_replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head = replay_head(N)
    low = cutoff(N, CUTS[0])
    high0, high1 = cutoff(N, ADAPTIVE_FLOOR), cutoff(N, ADAPTIVE_CAP)
    shifts = convolve_shifts(shift_axes(N, H, ruler[0]))
    prefix = [0]
    for count in shifts:
        prefix.append(prefix[-1] + count)
    totals = {name: [0, 0] for name in ("short", "reciprocal", "full", "adaptive", "uniform", "proper_composite")}
    counts = {name: 0 for name in ("marked", "nonproper_zero", "duplicate_modulus", "new_terminal", "terminal_even")}
    examples = {}
    grouped = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        terms = tuple(profile_from_flicker(x, raw))
        if len(terms) < 2 or terms[0][0] <= head or any(k != 1 for _, k in terms):
            continue
        pos = x - N * N
        weight = prefix[min(len(shifts), pos)] - prefix[max(0, min(len(shifts), pos - H))]
        if not weight:
            continue
        labels = tuple(p for p, _ in terms)
        score = sum(1 - 2 * (k % 2) for d, k in divisor_rotor_labels(labels) if d <= N)
        for q in labels:
            if not low < q <= N:
                continue
            marks = read_short_marks(N, x, q, terms)
            a, b = (sum(mark[i] for mark in marks) for i in (2, 3))
            assert a + b == -score
            score_ticks(a, q, weight, totals["short"])
            score_ticks(b, q, weight, totals["reciprocal"])
            score_ticks(score, q, weight, totals["full"])
            counts["marked"] += len(marks)
            if labels[-1] > N:
                assert score == 0
                counts["nonproper_zero"] += 1
                if "nonproper_zero" not in examples:
                    examples["nonproper_zero"] = addressed_sample(W, x, q, marks[0], terms)
            for m, u, sd, su in marks:
                if m not in grouped:
                    m_labels = tuple(p for p in labels if pulse(p, m))
                    grouped[m] = tuple(p for p in m_labels if p > low), 1 - 2 * (len(m_labels) % 2)
                    assert all(p <= N for p in m_labels)
                marks_on_m, sign_m = grouped[m]
                assert q in marks_on_m and sd == -sign_m
                assert sum(p * p > N for p in marks_on_m) <= 1
            if not high0 < q <= high1:
                continue
            cut = max(head, (N + 1) // q)
            e = tuple(p for p in labels if p != q)
            if min(e) > cut:
                assert q * (cut + 1) >= N + 2 and len(marks) == 1
                assert score == (-2 if len(e) % 2 == 0 else 0)
                score_ticks(1, q, weight, totals["adaptive"])
                if len(e) > 1:
                    assert max(e) <= N
                    score_ticks(1, q, weight, totals["proper_composite"])
                if q * (head + 1) >= N + 2:
                    score_ticks(1, q, weight, totals["uniform"])
                else:
                    counts["new_terminal"] += 1
                    if "new_terminal" not in examples:
                        examples["new_terminal"] = addressed_sample(W, x, q, marks[0], terms)
                counts["terminal_even"] += int(len(e) % 2 == 0)
    counts["duplicate_modulus"] = sum(len(qs) > 1 for qs, _ in grouped.values())
    denominator = H * prefix[-1] * SCALE
    assert -totals["short"][1] - totals["reciprocal"][1] <= totals["full"][0]
    assert totals["full"][1] <= -totals["short"][0] - totals["reciprocal"][0]
    return {"N": N, "W": W, "H": H, "ruler": ruler, "head": head, "pivot_floor": low,
            "counts": counts, "examples": examples, "interval_numerators": totals,
            "denominator": denominator}


def adaptive_frequency_control():
    bits = 1101
    witnesses = []

    def prime_at(target):
        p, witness = proth_near(target)
        witnesses.append(witness)
        return p

    q, d, p, r = [prime_at(1 << (bits * e // 1000)) for e in (320, 675, 24, 18)]
    b = p * r
    m = q * d * b
    u = prime_at((1 << (2 * bits)) // m)
    x = m * u
    N = isqrt(x)
    head = replay_head(N)
    assert r < p <= head < q < d < u <= N and q * q < N
    assert N * N < x <= N * (N + 2) and q * d <= N < m
    assert all(pulse(s, x) and not pulse(s * s, x) for s in (q, d, p, r, u))
    local_level = 1 << (bits * 81 // 1000)
    assert chosen_guards((p, r), initial=True) < local_level
    assert chosen_guards((p, r), initial=False) < local_level
    assert integer_power(q * d * local_level, 1000) <= integer_power(N, 998) * integer_power(q, 250)
    fourier = cutoff(q, Fraction(3, 4))
    assert fourier <= q and m * m < N * N * fourier
    W = 30030
    H = N // W * W
    start = max(N * N, x - H)
    ruler = factorial_ruler(N)
    assert start < x <= start + H <= N * (N + 2)
    assert start - N * N <= sum(i - 1 for i in shift_axes(N, H, ruler[0]))
    reads = []
    for address in (start, x, start + H):
        original, rem = divmod(address, q * d)
        lifted, shifted_rem = divmod(address, m)
        assert lifted == original // b and shifted_rem == rem + q * d * (original % b)
        reads.append({"address": address, "wave": address // W, "slot": address % W, "u_cof": original,
                      "rem": rem, "lifted_cof": lifted, "lifted_rem": shifted_rem})
    first, _, last = reads
    lifted_hits = last["lifted_cof"] - first["lifted_cof"]
    assert lifted_hits == 1 and H + first["lifted_rem"] - last["lifted_rem"] == m * lifted_hits
    assert H + first["rem"] - last["rem"] != m * lifted_hits
    return {"N": N, "W": W, "H": H, "ruler": ruler, "owner_axis": q, "marked_divisor": d,
            "mask_labels": [p, r], "cofactor_after_mask": u, "fourier_cutoff": fourier,
            "local_mask_level": local_level, "reads": reads, "proth_witnesses": witnesses}


def main():
    control = adaptive_frequency_control()
    bounds = directed_bounds()
    bank = source_bank(SHELLS[-1])
    replays = [shell_replay(N, bank) for N in SHELLS]
    totals = {name: sum(s["counts"][name] for s in replays) for name in replays[0]["counts"]}
    assert all(totals.values())
    receipt = {"all_checks_ok": True, "native_operator_receipts": {**totals, "lifted_endpoint_reads": 3,
               "missing_marker_phase_failures": 1}, "bounds": bounds, "shells": replays,
               "adaptive_frequency_control": control}
    (HERE / "high_pivot_short_reciprocal_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    summary = [(s["N"], s["counts"],
                {key: [part * 10**6 // s["denominator"] for part in value]
                 for key, value in s["interval_numerators"].items()}) for s in replays]
    print(json.dumps({"bounds": bounds, "counts": totals, "shell_millionth_lower_ticks": summary}, sort_keys=True))


if __name__ == "__main__":
    main()
