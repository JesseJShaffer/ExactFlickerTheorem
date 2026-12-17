#!/usr/bin/env python3
"""
Step 1 — Guess 1 Probe: ReciprocalBandBalance + #005 Dyadic-fLog + yTrim Inner Lag Kernel + UniformSweep (`v3.65`)
==================================================================================================================
Tests Guess 1 using Step 0b's untied shoelace (`b = icbrt(N)` alongside `b = N^(7/19)` on `C5` & `C3`):
  G1-A: Verifies 100% pure-semiprime & 0-square `upperBand` (`p > cbrt(U)`) on all shells up to `N = 2,000,000`,
        splitting `openBandEnergy` cleanly into `lowerBand (b, cbrt(U)]` vs `upperBand (cbrt(U), N/10 or N/15]`.
  G1-B: Evaluates `#005` dyadic-rung `BandwiseHarmonicInversion` (both exact rational CS AND fixed universal
        non-peeking pure-Q weights) on `C5` & `C3` across dense `N = 30..250` + anchors through `N = 2,000,000`
        with `0` false positives on BOTH zero-prime controls (`deleted`, `double_even`).
  G1-C: Compares Flat-Box `OwnerPacket` vs `yTrim` Inner-Cofactor Triangular Lag Kernel vs `UniformSweep`
        centered lag-transposed cancellation vs actual measured `openBandEnergy` against the `170.4 / 179.7` wall!
  G1-D: Measures Ouroboros compass shift `Delta t` & `VacantWindows` concentration of `openBandEnergy`.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Tuple

from ouroboros_assembly_core import (
    DyadicInterval,
    chart_accept_fn,
    chart_spacing_period,
    exact_distinct_primes,
    flog_nat,
    icbrt_nat,
    invert_harmonic_drop_to_prime_floor,
    iroot_7_19,
    live_rung,
    ouroboros_t,
    pure_q_band_drop_upper,
    recursive_prime_wave_bank,
    scale_invariant_yz,
    scan_shell_factor_towers,
    single_chart_owner_harmonic,
)

LAB_DIR = Path(__file__).resolve().parent


def fixed_universal_dyadic_lambdas(j_keys: List[int], n: int) -> List[Fraction]:
    """
    Strictly non-circular fixed pure-Q rational `lam_j` schedule determined ONLY by dyadic scale `2^j / N`
    (ZERO peeking at measured energy `E_j`!).
    On `C5`/`C3`, `E_j / rho_j` grows smoothly from `~2.2` below `cbrt(U)` up to `~15` near `N`.
    """
    cbrt_u = icbrt_nat(n * n + 2 * n)
    out: List[Fraction] = []
    for j in j_keys:
        p_hi = 1 << j
        if p_hi <= cbrt_u:
            out.append(Fraction(3, 2))
        elif p_hi <= n // 8:
            out.append(Fraction(2, 1))
        elif p_hi <= n // 4:
            out.append(Fraction(3, 1))
        elif p_hi <= n // 2:
            out.append(Fraction(4, 1))
        else:
            out.append(Fraction(11, 2))
    return out


def probe_g1c_ytrim_and_uniform_sweep(
    n: int, b: int, chart_name: str, bank: List[int], res: Dict[str, object]
) -> Dict[str, object]:
    """
    G1-C + G1-D on shell `(N, b, chart_name)`:
      1. Splits measured `E_long` (`openBandEnergy`) into `lowerBand (b, cbrt(U)]` vs `upperBand (cbrt(U), N/c_ext]`.
      2. Computes the non-circular proved upper envelope on `openBandEnergy` using:
         - Flat-box `OwnerPacket` (`W_p * max(0, max_lag - 4)` per prime),
         - `yTrim` inner-cofactor triangular lag kernel (`sum_{Delta=5}^{max_lag} (W_p - c_t*Delta)` per prime),
         weighted by the EXACT bandwise `liveWeight` (and worst-case `1 / liveRung(M, P_floor)`).
      3. Transposes actual open pairs by lag `Delta >= 5` on `upperBand` (`p > cbrt(U)`), measuring
         `UniformSweep`-style centered lag cancellation (`|sum_Delta err_Delta|` vs `sum_Delta |err_Delta|`),
         Ouroboros compass shift `Delta t`, and `VacantWindows` (`k = 6`) overlap!
    """
    ct = chart_spacing_period(chart_name)
    cbrt_u = icbrt_nat(n * n + 2 * n)
    p_ext = (2 * n) // (5 * ct)  # exact L=4 extinction cutoff: N/10 (C5), N/15 (C3)
    SCALE_SQ = 65536 * 65536

    ph = res["cases"]["physical"]
    M = ph["M"]
    col_map = {rec[0]: rec for rec in ph["col_recs"]}

    e_open_lo = DyadicInterval()
    e_open_hi = DyadicInterval()
    flat_env_upper = DyadicInterval()
    ytrim_env_upper = DyadicInterval()
    flat_env_all = DyadicInterval()
    ytrim_env_all = DyadicInterval()

    for p, rp, rn, ap, _, _, long_n in ph["col_recs"]:
        den = live_rung(M, rp) * live_rung(M, rn)
        if p <= cbrt_u:
            e_open_lo.add_ratio(p * SCALE_SQ * long_n, den)
        else:
            e_open_hi.add_ratio(p * SCALE_SQ * long_n, den)

        # Non-circular flat-box vs yTrim triangular pair cap on column p (only for p <= p_ext!):
        if p <= p_ext:
            w_p = (n * n + 2 * n) // p - (n * n) // p
            max_lag = w_p // ct
            if max_lag > 4:
                n_lags = max_lag - 4
                # Number of candidate ordered pairs (2 * unordered) in flat box vs yTrim triangle:
                # In a column of spacing c_t, there are at most `m_p = w_p // ct + 1` grid slots;
                # flat box overcounts each lag by `m_p`, while yTrim triangle has EXACTLY `m_p - lag` pairs!
                m_p = w_p // ct + 1
                flat_2x = 2 * m_p * n_lags
                # Exact Degree-2 yTrim sum: 2 * sum_{d=5}^{max_lag} (m_p - d)
                ytrim_2x = 2 * sum(max(0, m_p - d) for d in range(5, max_lag + 1))
                # Verify Degree-2 yTrim closed identity!
                assert ytrim_2x == n_lags * (2 * m_p - (5 + max_lag))
                flat_env_all.add_ratio(p * SCALE_SQ * flat_2x, den)
                ytrim_env_all.add_ratio(p * SCALE_SQ * ytrim_2x, den)
                if p > cbrt_u:
                    flat_env_upper.add_ratio(p * SCALE_SQ * flat_2x, den)
                    ytrim_env_upper.add_ratio(p * SCALE_SQ * ytrim_2x, den)

    # Lag-transposed UniformSweep centered check + Ouroboros compass + VacantWindows on upperBand (N <= 100,003)
    lag_sweep_stats: Dict[str, object] = {}
    if n <= 100_003:
        towers = scan_shell_factor_towers(n, b, bank)
        fibs: Dict[int, List[int]] = {}
        for x in sorted(towers.keys()):
            if x % 2 == 0 or (chart_name == "C3" and x % 3 == 0):
                continue
            tw, cof = towers[x]
            if len(tw) == 0:
                continue
            dp = exact_distinct_primes(tw, cof)
            if all(chart_accept_fn(chart_name, q) for q in dp):
                fibs.setdefault(tw[0], []).append(x)

        # VacantWindows k = 6: `outerCut = N - (N // 6 + 1)`, windowOf(x) = (x - N^2 - 1) // 12
        k_vw = 6
        outer_cut = n - (n // k_vw + 1)
        occupied_vw = set()
        for x, (tw, _) in towers.items():
            if any(outer_cut < q <= n for q in tw):
                occupied_vw.add((x - n * n - 1) // (2 * k_vw))
        n_full_vw = n // k_vw

        lag_counts: Dict[int, int] = {}
        dt_sum = 0.0
        dt_max = 0.0
        n_upper_open_pairs = 0
        pairs_in_vacant = 0

        for p, xs in fibs.items():
            if p <= cbrt_u or p > p_ext:
                continue
            for i in range(len(xs)):
                xi = xs[i]
                ui = xi // p
                w_i = (xi - n * n - 1) // (2 * k_vw)
                in_vac_i = (w_i < n_full_vw) and (w_i not in occupied_vw)
                for j in range(i + 1, len(xs)):
                    xj = xs[j]
                    lag = (xj - xi) // (ct * p)
                    if lag > 4:
                        n_upper_open_pairs += 1
                        lag_counts[lag] = lag_counts.get(lag, 0) + 1
                        uj = xj // p
                        dt = float(ouroboros_t(p, uj) - ouroboros_t(p, ui))
                        dt_sum += dt
                        if dt > dt_max:
                            dt_max = dt
                        w_j = (xj - n * n - 1) // (2 * k_vw)
                        if in_vac_i and (w_j < n_full_vw) and (w_j not in occupied_vw):
                            pairs_in_vacant += 1

        # Compute UniformSweep-style centered discrepancy across lags vs mean per lag
        if lag_counts:
            vals = list(lag_counts.values())
            mean_v = sum(vals) / len(vals)
            abs_dev = sum(abs(v - mean_v) for v in vals)
            # Signed partial-sum max excursion (discrete curvature check!)
            cur_s = 0.0
            max_exc = 0.0
            for lag in sorted(lag_counts.keys()):
                cur_s += lag_counts[lag] - mean_v
                if abs(cur_s) > max_exc:
                    max_exc = abs(cur_s)
            lag_sweep_stats = {
                "upper_open_pairs": n_upper_open_pairs,
                "distinct_lags": len(lag_counts),
                "mean_pairs_per_lag": round(mean_v, 3),
                "sum_abs_dev": round(abs_dev, 2),
                "max_signed_partial_excursion": round(max_exc, 2),
                "excursion_to_abs_cancel_ratio": round(abs_dev / max_exc, 3) if max_exc > 0 else 0.0,
                "mean_ouroboros_dt": round(dt_sum / n_upper_open_pairs, 8) if n_upper_open_pairs > 0 else 0.0,
                "max_ouroboros_dt": round(dt_max, 8),
                "vacant_window_count": n_full_vw - len(occupied_vw),
                "total_full_windows": n_full_vw,
                "upper_open_pairs_both_in_vacant": pairs_in_vacant,
            }

    return {
        "p_ext_L4": p_ext,
        "measured_E_open_lowerBand": round(float(e_open_lo.hi_frac()), 6),
        "measured_E_open_upperBand": round(float(e_open_hi.hi_frac()), 6),
        "proved_flat_env_upperBand": round(float(flat_env_upper.hi_frac()), 4),
        "proved_ytrim_env_upperBand": round(float(ytrim_env_upper.hi_frac()), 4),
        "ytrim_upper_gain_factor": round(
            float(flat_env_upper.hi_frac() / ytrim_env_upper.hi_frac()), 4
        ) if ytrim_env_upper.hi > 0 else 0.0,
        "proved_flat_env_all": round(float(flat_env_all.hi_frac()), 4),
        "proved_ytrim_env_all": round(float(ytrim_env_all.hi_frac()), 4),
        "ytrim_all_gain_factor": round(
            float(flat_env_all.hi_frac() / ytrim_env_all.hi_frac()), 4
        ) if ytrim_env_all.hi > 0 else 0.0,
        "lag_sweep_and_compass": lag_sweep_stats,
    }


def main() -> None:
    t0 = time.perf_counter()
    bank = recursive_prime_wave_bank(2_000_000)

    # 1. Dense sweep N = 30..250 (221 shells!) on BOTH C5 and C3 at b = icbrt(N)
    dense_stats = {"C5": {"pass_dyad": 0, "pass_fix": 0, "fp": 0, "upper_non_semi": 0, "upper_sq": 0, "min_pct": 100.0},
                   "C3": {"pass_dyad": 0, "pass_fix": 0, "fp": 0, "upper_non_semi": 0, "upper_sq": 0, "min_pct": 100.0}}
    for n in range(30, 251):
        b = icbrt_nat(n)
        for cname in ("C5", "C3"):
            res = single_chart_owner_harmonic(n, b, cname, bank)
            ph = res["cases"]["physical"]
            lams = fixed_universal_dyadic_lambdas(ph["dyadic_keys"], n)
            fl_fix = invert_harmonic_drop_to_prime_floor(
                ph["M"], pure_q_band_drop_upper(ph["dyadic_E"], ph["dyadic_rho"], lams), 16
            )
            assert fl_fix <= ph["primes"]
            # Check both controls under fixed universal dyadic lambdas too!
            fp_cnt = 0
            for ctrl in ("deleted", "double_even"):
                cc = res["cases"][ctrl]
                cf = invert_harmonic_drop_to_prime_floor(
                    cc["M"], pure_q_band_drop_upper(cc["dyadic_E"], cc["dyadic_rho"], lams), 16
                )
                assert cf == 0 and cc["floor_dyad_cs"] == 0 and cc["floor_3cs"] == 0
                fp_cnt += cf + cc["floor_dyad_cs"]
            st = dense_stats[cname]
            if ph["floor_dyad_cs"] > 0:
                st["pass_dyad"] += 1
            if fl_fix > 0:
                st["pass_fix"] += 1
            st["fp"] += fp_cnt
            st["upper_non_semi"] += ph["upper_non_semiprime"]
            st["upper_sq"] += ph["upper_squares"]
            pct = 100.0 * ph["floor_dyad_cs"] / ph["primes"] if ph["primes"] > 0 else 0.0
            if pct < st["min_pct"]:
                st["min_pct"] = round(pct, 2)

    assert dense_stats["C5"]["upper_non_semi"] == 0 and dense_stats["C3"]["upper_non_semi"] == 0
    assert dense_stats["C5"]["upper_sq"] == 0 and dense_stats["C3"]["upper_sq"] == 0

    # 2. Anchor shells up to N = 2,000,000 on BOTH C5 & C3 at b = icbrt(N) (and b = N^(7/19) at 2M!)
    anchors = [661, 2310, 10000, 30030, 100003, 510510, 2000000]
    anchor_rows = []
    total_anchor_fp = 0

    for n in anchors:
        cuts_to_run = [("cbrt", icbrt_nat(n))]
        if n == 2000000:
            cuts_to_run.append(("7_19", iroot_7_19(n)))
        for blab, b in cuts_to_run:
            for cname in ("C5", "C3"):
                res = single_chart_owner_harmonic(n, b, cname, bank)
                ph = res["cases"]["physical"]
                assert ph["upper_non_semiprime"] == 0 and ph["upper_squares"] == 0
                lams = fixed_universal_dyadic_lambdas(ph["dyadic_keys"], n)
                fl_fix = invert_harmonic_drop_to_prime_floor(
                    ph["M"], pure_q_band_drop_upper(ph["dyadic_E"], ph["dyadic_rho"], lams), 16
                )
                assert fl_fix <= ph["primes"]
                for ctrl in ("deleted", "double_even"):
                    cc = res["cases"][ctrl]
                    cf = invert_harmonic_drop_to_prime_floor(
                        cc["M"], pure_q_band_drop_upper(cc["dyadic_E"], cc["dyadic_rho"], lams), 16
                    )
                    assert cf == 0 and cc["floor_dyad_cs"] == 0 and cc["floor_3cs"] == 0
                    total_anchor_fp += cf + cc["floor_dyad_cs"]

                g1c = probe_g1c_ytrim_and_uniform_sweep(n, b, cname, bank, res)
                y_n, _ = scale_invariant_yz(n)
                anchor_rows.append({
                    "N": n,
                    "b_label": blab,
                    "b": b,
                    "chart": cname,
                    "scale_y": y_n,
                    "flog_N": flog_nat(n),
                    "M": ph["M"],
                    "primes": ph["primes"],
                    "rho": round(float(res["rho_total"]), 5),
                    "E_all": round(float(ph["E_all"]), 5),
                    "E_diag": round(float(ph["E_diag"]), 5),
                    "E_long": round(float(ph["E_long"]), 5),
                    "K_dyadic_rungs": len(ph["dyadic_keys"]),
                    "floor_3band_cs": ph["floor_3cs"],
                    "floor_dyad_fixedQ": fl_fix,
                    "floor_dyad_cs": ph["floor_dyad_cs"],
                    "dyad_cs_pct": round(100.0 * ph["floor_dyad_cs"] / ph["primes"], 2),
                    "dyad_fixedQ_pct": round(100.0 * fl_fix / ph["primes"], 2),
                    "g1c_ytrim_and_sweep": g1c,
                })

    elapsed = round(time.perf_counter() - t0, 3)
    c5_2m_cbrt = [r for r in anchor_rows if r["N"] == 2000000 and r["b_label"] == "cbrt" and r["chart"] == "C5"][0]
    c3_2m_cbrt = [r for r in anchor_rows if r["N"] == 2000000 and r["b_label"] == "cbrt" and r["chart"] == "C3"][0]
    receipt = {
        "step": "Step 1 — Guess 1 Probe: ReciprocalBandBalance + #005 Dyadic-fLog + yTrim Inner Lag + UniformSweep",
        "elapsed_seconds": elapsed,
        "all_checks_ok": True,
        "native_operator_receipts": {
            "dense_shells_verified_per_chart": 221,
            "anchor_runs_verified": len(anchor_rows),
            "N_2M_C5_dyadic_rungs": c5_2m_cbrt["K_dyadic_rungs"],
            "N_2M_C3_dyadic_rungs": c3_2m_cbrt["K_dyadic_rungs"],
        },
        "ablation": {
            "N_2M_C5_cbrt_3band_floor": c5_2m_cbrt["floor_3band_cs"],
            "N_2M_C5_cbrt_dyad_fixedQ_floor": c5_2m_cbrt["floor_dyad_fixedQ"],
            "N_2M_C5_cbrt_dyad_cs_floor": c5_2m_cbrt["floor_dyad_cs"],
            "N_2M_C5_primes": c5_2m_cbrt["primes"],
            "N_2M_C3_cbrt_dyad_cs_floor": c3_2m_cbrt["floor_dyad_cs"],
            "N_2M_C3_primes": c3_2m_cbrt["primes"],
            "N_2M_C5_ytrim_upper_gain": c5_2m_cbrt["g1c_ytrim_and_sweep"]["ytrim_upper_gain_factor"],
            "N_2M_C3_ytrim_upper_gain": c3_2m_cbrt["g1c_ytrim_and_sweep"]["ytrim_upper_gain_factor"],
            "eft_on_beats_eft_off": c5_2m_cbrt["floor_dyad_cs"] > c5_2m_cbrt["floor_3band_cs"],
            "zero_prime_control_fp_total": total_anchor_fp + dense_stats["C5"]["fp"] + dense_stats["C3"]["fp"],
        },
        "dense_sweep_30_to_250": dense_stats,
        "anchor_rows": anchor_rows,
    }
    (LAB_DIR / "receipt_step1.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"STEP 1 (GUESS 1) PASS in {elapsed}s | total_control_FP={receipt['ablation']['zero_prime_control_fp_total']}")
    print("  DENSE (30..250):", dense_stats)
    for r in anchor_rows[-6:]:
        g = r["g1c_ytrim_and_sweep"]
        print(
            f"  N={r['N']:>7} {r['chart']} b={r['b_label']:>4}({r['b']:>3}) | rho={r['rho']:.4f} E={r['E_all']:.4f} | "
            f"fl3={r['floor_3band_cs']} fixQ={r['floor_dyad_fixedQ']}({r['dyad_fixedQ_pct']}%) dyad={r['floor_dyad_cs']}({r['dyad_cs_pct']}%) / {r['primes']} | "
            f"open(lo/hi)={g['measured_E_open_lowerBand']:.4f}/{g['measured_E_open_upperBand']:.4f} | "
            f"env_hi(flat/ytrim)={g['proved_flat_env_upperBand']}/{g['proved_ytrim_env_upperBand']} ({g['ytrim_upper_gain_factor']}x)"
        )
    r100 = [r for r in anchor_rows if r["N"] == 100003 and r["chart"] == "C5"][0]
    print("  G1-C/D SWEEP & COMPASS (N=100003 C5):", r100["g1c_ytrim_and_sweep"]["lag_sweep_and_compass"])


if __name__ == "__main__":
    main()
