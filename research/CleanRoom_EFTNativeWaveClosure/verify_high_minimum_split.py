#!/usr/bin/env python3
"""Check the positive-row debit below the cube-root cutoff."""

from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_near_source_phase import factorial_ruler
from verify_pivot_axis_exchange import proth_labels
from verify_pivot_density_balance import integer_power, level_bounds
from verify_rotor_extended_pairs import divisor_rotor_labels
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_quintet_physical_debit import log_ratio_bounds, upper_ticks
from verify_transferable_peel_capacity import cutoff, singleton_arm_credit
from verify_weighted_pivot_frontier import describe_cell, log_interval


HERE = Path(__file__).resolve().parent
MINIMUM = Fraction(11, 40)
CONTROLS = (
    ((519, 145, 7), (653, 149, 3), (603, 152, 7), (549, 155, 5), (651, 163, 11), (885, 176, 7)),
    ((519, 129, 11), (595, 130, 3), (515, 131, 3), (555, 132, 7), (575, 133, 3), (651, 135, 11), (897, 140, 5)),
    ((1105, 128, 3), (519, 129, 11), (599, 143, 3), (1001, 259, 3), (575, 291, 3)),
)


def clipped_quintet_debit(least, panels):
    start, stop = 2 * least, Fraction(6, 5) - least
    step = (stop - start) / panels
    upper = 0
    for i in range(panels):
        left = start + i * step
        right = left + step
        level = min(2 * least, level_bounds(left, right)[0])
        hinge = Fraction(3, 5) * (stop - left) / (stop - Fraction(4, 5))
        log_density = log_ratio_bounds(right - least, least)[1] / left
        upper += upper_ticks(4 * step * hinge * log_density / level)
    return upper


def replay(witnesses):
    labels = tuple(sorted(proth_labels(witnesses)))
    assert len(set(labels)) == len(labels)
    x = prod(labels)
    N = isqrt(x)
    L, U = N * N, N * (N + 2)
    bank = cutoff(N, MINIMUM)
    assert all(bank < p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
    assert L < x <= U < integer_power(bank + 1, 8)
    W = 30030
    H = N // W * W
    assert address_weight(x, L, H, shift_axes(N, H, 6)) > 0
    xlo, xhi = log_interval(x)
    nlo, nhi = log_interval(N)
    score = sum(1 - 2 * (r % 2) for d, r in divisor_rotor_labels(labels) if d <= N)
    pivots = []
    for q in labels:
        tail = tuple(p for p in labels if p != q)
        assert pulse(q, x) and prod(tail) == x // q
        direct = 0
        for d, rank in divisor_rotor_labels(tail):
            e, rem = divmod(x, q * d)
            assert rem == 0 and (e <= N) == (N < q * d)
            if d <= N and e <= N:
                if len(labels) == 7:
                    assert rank == 3
                direct += 1 - 2 * (rank % 2)
        assert direct == score
        pivots.append({"q": q, "u_cof": x // q, "rem": 0, "full_pivot_score": direct})
    t, r = divmod(x, W)
    result = {"N": N, "N_bits": N.bit_length(), "W": W, "H": H,
              "factorial_rung": factorial_ruler(N), "bank": bank,
              "proth_witnesses": witnesses, "source_labels": labels, "rank": len(labels),
              "physical_x": x, "t_wave": t, "r_slot": r,
              "rotor": len(labels) % 4, "mod12": x % 12, "mod4": x % 4,
              "squarefree_score": score, "pivots": pivots}
    if len(labels) == 6:
        assert score == 0
        return result
    if len(labels) == 7:
        assert N < integer_power(bank + 1, 4) and score < 0
        return result

    T = Fraction(6, 5) - MINIMUM
    pairs = tuple((p, r, p * r) for p, r in combinations(labels, 2))
    k = sum(m <= N for _, _, m in pairs)
    assert 0 < score < 6 and score == 2 * k - 14
    assert prod(m for _, _, m in pairs) == integer_power(x, 4)
    pair_hi = sum(max(0, T * nhi - log_interval(m)[0]) for _, _, m in pairs)
    pair_lo = sum(max(0, T * nlo - log_interval(m)[1]) for _, _, m in pairs)
    assert pair_hi >= 10 * (T * nlo - Fraction(2, 5) * xhi)
    assert pair_lo > 10 * (T * nhi - Fraction(2, 5) * xlo) > 0
    result["short_pairs"] = k
    result["pair_cells"] = []
    first_mask_target = integer_power(N, 448)
    for p, r, m in pairs:
        cell = describe_cell(x, W, p, r, x // m, [(v, 1) for v in labels], True, 1)
        cell["cofactor_mask_clipped_to_head"] = integer_power(m, 750) < first_mask_target
        result["pair_cells"].append(cell)
    assert any(row["cofactor_mask_clipped_to_head"] for row in result["pair_cells"])
    return result


def main():
    old = (HERE / "transferable_peel_capacity_receipt.json").read_bytes()
    previous = json.loads(old)["bounds"]
    high = json.loads((HERE / "coupled_depth_pair_bound_receipt.json").read_text())["bounds"]["chosen"]
    assert previous["least"] == high["least_source_cut"]
    base = previous["strict_remaining_ceiling_ticks"] - previous["singleton_credit_ticks"]
    base += high["whole_row_charge_ticks"]
    cases = []
    for least in (MINIMUM, Fraction(29, 100), Fraction(61, 200), Fraction(1, 3)):
        single = singleton_arm_credit(least, 192)
        debit = clipped_quintet_debit(least, 1024)
        cases.append({"least": str(least), "singleton_credit_ticks": single, "high_minimum_debit_ticks": debit,
                      "strict_remaining_ceiling_ticks": base + single - debit})
    controls = [replay(witnesses) for witnesses in CONTROLS]
    counts = {"closed_even_rank_six": 1, "rank_seven_nonpositive": 1, "quintet_with_a_long_pair": 1,
              "same_row_pivot_reads": sum(len(row["pivots"]) for row in controls)}
    result = {"all_checks_ok": True, "native_operator_receipts": counts, "scale": previous["scale"],
              "prior_sha256": hashlib.sha256(old).hexdigest(), "controls": controls, "schedules": cases}
    (HERE / "high_minimum_split_receipt.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(json.dumps(cases, sort_keys=True))


if __name__ == "__main__":
    main()
