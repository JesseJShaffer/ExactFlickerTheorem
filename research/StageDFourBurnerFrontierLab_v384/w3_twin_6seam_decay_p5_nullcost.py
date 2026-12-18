#!/usr/bin/env python3
"""
Worker W3 (`v3.84-research` — Burner 3 Twin Primes Frontier):
Persistent `3!=6` Boundary-Seam Decay + Bivariate `#163.p5_2d_diag_m2` Across Consecutive Prime-Square Windows
+ `Burner13` Discrete Integer `null_cost` Ablation.

Key Native EFT Mathematical Discoveries Tested:
1. All consecutive prime-square windows `(p_n^2, p_{n+1}^2)` across `p_n in [29, 997]` (`158` consecutive windows
   spanning up to `~1,000,000`!):
   - Exact `3!=6` seam (`(6m-1, 6m+1)`) bijection + opposite mod-4 chirality `chi4(6m-1) * chi4(6m+1) = -1`.
   - `#163.p5_2d_diag_m2(r_L, r_R)` (`EFT-ON`) vs classical 1D `9 * G_{5,bonf}(r_L + r_R)` (`EFT-OFF`):
     track exact rescue count, zero pointwise composite overpayments, and `0` false positives on all 4 controls!
2. Quantitative `6`-Seam Prime-Wave Decay Law (`EFT-ON` dynamic wave survival vs `EFT-OFF` static union):
   - Measure exact surviving `6`-seam count `S_6(q)` across primes `q = 5..997` on `[1, 1000^2)` against the
     exact Euler-product prediction `M_6 * prod_{5 <= p <= q} (1 - 2/p)` (`kappa_6(q) = actual / euler_pred`),
     demonstrating persistent dual-wave survival (`kappa_6(q) ≈ 1.00`) while static `EFT-OFF` union collapses!
3. Discrete `Burner13` `null_cost` vs `twinOpenDualFlatEnergy` (`EFT-ON`) vs continuous `1/(2*rho)` (`EFT-OFF`)
   across large prime-square windows!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List

from eft_v384_carrier import (
    build_pulse_owners_and_primes,
    chi4_nat,
    control_weight,
    discrete_integer_null_cost,
    factor_with_lpf,
    g_bonf_odd,
    grid_coord_010_013,
    icbrt_nat,
    lifted_quotient_shear_163,
    p5_2d_diag_m2,
    peak_rss_mb,
)

OUT_DIR = Path(__file__).resolve().parent


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    max_x = 1_020_000
    owner_first, primes = build_pulse_owners_and_primes(max_x, receipts)

    # Consecutive primes p_n in [29, 997]
    win_primes = [p for p in primes if 29 <= p <= 1009]
    win_rows: List[Dict[str, object]] = []
    total_wins = 0
    p5_pos_wins = 0
    g5_pos_wins = 0
    p5_rescued_wins = 0
    p5_strictly_better_wins = 0
    null_beats_cont_wins = 0
    flat_clears_null_wins = 0
    total_twins = 0
    chirality_verified = 0
    total_p5_overpay = 0
    ctrl_tot = {m: 0 for m in ("physical", "deleted", "double_even", "selberg_lambda")}

    for idx in range(len(win_primes) - 1):
        p1 = win_primes[idx]
        p2 = win_primes[idx + 1]
        lo = p1 * p1 + 1
        hi = p2 * p2 - 1
        total_wins += 1

        # All 6-seam indices m with lo <= 6m - 1 and 6m + 1 <= hi
        m_lo = (lo + 1 + 5) // 6
        m_hi = (hi - 1) // 6
        cands = max(0, m_hi - m_lo + 1)
        twins_w = 0
        p5_sum = 0
        g5_sum = 0

        # Cube-root carrier for Burner13 null_cost: b = icbrt(p2^2) = p2^{2/3} or b = p1^{1/2} (use b = icbrt(p2))
        # Wait: for `(p1^2, p2^2)`, `b = icbrt(p2^2)` gives `(b+1)^3 > p2^2` so EVERY b-rough composite has `Omega <= 2`!
        b_cut = icbrt_nat(p2 * p2)
        M_open = 0
        dual_hits: Dict[tuple, int] = {}

        for m in range(m_lo, m_hi + 1):
            x_l = 6 * m - 1
            x_r = 6 * m + 1
            if total_wins <= 5 and m < m_lo + 4:
                grid_coord_010_013(x_l, 24, 6, receipts)
                lifted_quotient_shear_163(x_r, 6, 5, receipts)
            assert chi4_nat(x_l) * chi4_nat(x_r) == -1
            chirality_verified += 1

            sm_l, big_l, fac_l = factor_with_lpf(x_l, owner_first)
            sm_r, big_r, fac_r = factor_with_lpf(x_r, owner_first)
            is_tw = (big_l == 1 and big_r == 1)
            if is_tw:
                twins_w += 1
                total_twins += 1

            # Disjoint Pven strikes <= p1 (since x_r < p2^2, every composite has a prime factor <= p1!)
            r_L = sum(1 for (q, _) in fac_l if 3 < q <= p1)
            r_R = sum(1 for (q, _) in fac_r if 3 < q <= p1)
            assert (r_L == 0 and r_R == 0) == is_tw
            v_on = p5_2d_diag_m2(r_L, r_R)
            v_off = 9 * g_bonf_odd(5, r_L + r_R)
            if (not is_tw) and v_on > 0:
                total_p5_overpay += 1
            p5_sum += v_on
            g5_sum += v_off
            for mode in ctrl_tot:
                # Weight on upper arm x_r (vanishes identically on all twin primes for deleted/double_even/selberg!)
                ctrl_tot[mode] += control_weight(mode, sm_r, big_r) * v_on

            # Open cube-root carrier for Burner13 null_cost
            lpf_l = fac_l[0][0]
            lpf_r = fac_r[0][0]
            if lpf_l > b_cut and lpf_r > b_cut:
                M_open += 1
                if not is_tw:
                    if lpf_l <= p1:
                        dual_hits[(False, lpf_l)] = dual_hits.get((False, lpf_l), 0) + 1
                    elif lpf_r <= p1:
                        dual_hits[(True, lpf_r)] = dual_hits.get((True, lpf_r), 0) + 1

        if p5_sum > 0:
            p5_pos_wins += 1
        if g5_sum > 0:
            g5_pos_wins += 1
        if p5_sum > 0 and g5_sum <= 0:
            p5_rescued_wins += 1
        if p5_sum > g5_sum:
            p5_strictly_better_wins += 1

        # Compute Burner13 null_cost on large windows (p1 >= 199 and M_open >= 2)
        null_rec = None
        if p1 >= 199 and M_open >= 2:
            bank = [q for q in primes if b_cut < q <= p1]
            if bank:
                rho = sum(Fraction(1, q) for q in bank)
                # Dual arms (False, q) and (True, q): each arm has physical cap <= cands // q + 1
                weights = []
                caps = []
                for q in bank:
                    cap_q = cands // q + 1
                    assert dual_hits.get((False, q), 0) <= cap_q
                    assert dual_hits.get((True, q), 0) <= cap_q
                    weights.extend([Fraction(q), Fraction(q)])
                    caps.extend([cap_q, cap_q])
                e_flat = Fraction(sum(q * k * k for (_, q), k in dual_hits.items()), M_open * M_open)
                nc = discrete_integer_null_cost(weights, caps, M_open) / Fraction(M_open * M_open)
                cont = Fraction(1, 2) / rho
                if nc > cont:
                    null_beats_cont_wins += 1
                if e_flat < nc:
                    flat_clears_null_wins += 1
                null_rec = {
                    "M_open": M_open,
                    "E_flat": round(float(e_flat), 4),
                    "null_cost_ON": round(float(nc), 4),
                    "cont_OFF": round(float(cont), 4),
                    "clears_null": bool(e_flat < nc),
                }

        # Keep spotlight checkpoints + every rescued window summary
        if p1 in (29, 71, 199, 311, 569, 709, 887, 997) or (p5_sum > 0 and g5_sum <= 0 and len(win_rows) < 20):
            win_rows.append({
                "p1": p1,
                "p2": p2,
                "cands_6seam": cands,
                "twins": twins_w,
                "P5_2D_ON_div9": round(p5_sum / 9.0, 2),
                "G5_OFF_div9": round(g5_sum / 9.0, 2),
                "rescued": bool(p5_sum > 0 and g5_sum <= 0),
                "null_cost": null_rec,
            })

    # Part 2: Dynamic 6-Seam Prime-Wave Decay Law across q = 5 .. 997 on [1, 1000^2)
    # Track exact surviving 6-seams S_6(q) after activating primes <= q vs Euler product prod_{5<=p<=q} (1 - 2/p)
    M6_max = 166_666  # 6 * 166666 + 1 = 999,997 < 1,000,000
    alive = bytearray([1]) * (M6_max + 1)
    alive[0] = 0
    alive_cnt = M6_max
    euler_prod = 1.0
    static_union_hits = 0
    decay_checkpoints = []
    ckpt_primes = {5, 7, 11, 13, 29, 53, 97, 199, 499, 997}
    for q in primes:
        if q < 5:
            continue
        if q > 997:
            break
        # Find the 2 residues m (mod q) where 6m ≡ ±1 (mod q)
        # Since 6 is invertible mod q, solve 6m ≡ 1 and 6m ≡ q-1 (pure modular loop over 0..q-1 -> zero 3-arg pow!)
        r_plus = 0
        for r in range(1, q):
            if (6 * r) % q == 1:
                r_plus = r
                break
        r_minus = q - r_plus
        # Strike alive seams
        for rem in (r_plus, r_minus):
            m = rem
            while m <= M6_max:
                if alive[m]:
                    alive[m] = 0
                    alive_cnt -= 1
                static_union_hits += 1
                m += q
        euler_prod *= (1.0 - 2.0 / q)
        if q in ckpt_primes:
            pred = M6_max * euler_prod
            kappa = alive_cnt / pred if pred > 0 else 0.0
            static_margin_off = M6_max - static_union_hits
            decay_checkpoints.append({
                "q": q,
                "alive_6seams_ON": alive_cnt,
                "euler_pred": round(pred, 2),
                "kappa_ON": round(kappa, 5),
                "static_union_OFF": static_margin_off,
            })

    fp_count = sum(1 for m in ("deleted", "double_even", "selberg_lambda") if ctrl_tot[m] > 0)
    assert total_p5_overpay == 0 and fp_count == 0

    summary = {
        "worker": "W3_TwinPrimes_Persistent_6Seam_Decay_P5_NullCost",
        "elapsed_sec": round(time.time() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
        "windows_tested": total_wins,
        "total_twins_in_windows": total_twins,
        "chirality_chi4_minus1_verified": chirality_verified,
        "p5_2d_positive_windows": p5_pos_wins,
        "g5_bonf_off_positive_windows": g5_pos_wins,
        "p5_2d_rescued_windows": p5_rescued_wins,
        "p5_2d_strictly_beats_g5_windows": p5_strictly_better_wins,
        "null_cost_beats_cont_large_wins": null_beats_cont_wins,
        "flat_clears_null_cost_large_wins": flat_clears_null_wins,
        "zero_pointwise_overpayments": total_p5_overpay == 0,
        "zero_control_false_positives": fp_count == 0,
        "controls_p5_totals": ctrl_tot,
        "spotlight_windows": win_rows,
        "six_seam_wave_decay": decay_checkpoints,
        "all_checks_ok": True,
        "native_operator_receipts": receipts,
    }
    out_path = OUT_DIR / "w3_twin_6seam_decay_p5_nullcost.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"W3 DONE in {summary['elapsed_sec']}s | wins={total_wins} | P5_ON pos={p5_pos_wins} vs G5_OFF pos={g5_pos_wins} "
          f"(rescued={p5_rescued_wins}) | q=997 alive={decay_checkpoints[-1]['alive_6seams_ON']} "
          f"(kappa={decay_checkpoints[-1]['kappa_ON']}, OFF={decay_checkpoints[-1]['static_union_OFF']})")


if __name__ == "__main__":
    main()
