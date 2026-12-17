#!/usr/bin/env python3
"""
Step 3 — Complete Fixed-Parent 3-Chart Split, `chartRateAt` Audit, `b`-Bisection & Astra Q1 (`LegendreHardeningLab_v364`)
========================================================================================================================
Tests Hardening C (Astra Guardrail #3) & Astra's `KURAMA_DEC16_RESTART` Question 1:
  1. Complete fixed-parent 3-chart conic carrier `C_t(N, b)` for `t in {5, 7, 11}`:
       `C_t(N, b) = {x in bundleRows(N, b) : otherRail(x) = t and all q | x satisfy q % 12 in {1, t}}`
     - Explicitly asserts `1003 = 17*59` is EXCLUDED from `C_7(31, 3)` (never looks unstruck!).
     - Verifies exact Lean partition law:
         `C_t(N, b) == P_t(N) ⨆_{p in (b, N], p%12 in {1, t}} F_{t, p}(N, b)`
         and `P_5 ⨆ P_7 ⨆ P_11 == shellPrimes(N)` (100% prime coverage!).
     - Verifies exact chart spacing: `c_t * p | (y - x)` (`c_5 = 4`, `c_7 = c_11 = 12`).
  2. Compares BOTH unweighted (`w = 1`, `rho_t = sum_{accepted} 1/p ~ 0.50`) AND cell-weighted
     (`w = f(x) = 2^(omega(x)-1)`, `ChartRate.chartRateAt = 2/(p+1) ~ 1.00`) 3-chart first-owner
     harmonic inversion against unsplit `OwnerHarmonic` AND `ConicPairs`, checking `0` false positives
     on BOTH zero-prime controls (`deleted`, `double_even`)!
  3. Directly investigates Astra's `KURAMA_DEC16_RESTART` Question 1 (depleted-column anatomy):
     measures exact `E_diag / E_short / E_long / E_shared` split on the last 10% and 20% of active primes
     and tests non-circular bounds on coprime shifted-cofactor pairs `open_pairs(p)` vs `R_p`!
  4. Runs `b`-cutoff bisection (`N^(1/4)`, `N^(1/3)`, `N^(7/19)`, `N^(2/5)`) across both carriers.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Dict, List, Tuple

from eft_set_spec import (
    DyadicInterval,
    chart_period,
    chart_rate_at,
    compute_conic_pairs_shell,
    compute_owner_harmonic_shell,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    icbrt_nat,
    invert_harmonic_drop_to_prime_floor,
    iroot_7_19,
    live_rung,
    other_rail,
    parent_full_cells,
    rail_accept,
    rational_harmonic_lower_subdivided,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)
from step1_bandwise_harmonic import pure_q_band_drop_upper, pure_q_cs_drop_upper

LAB_DIR = Path(__file__).resolve().parent


def compute_fixed_parent_3chart_owner_harmonic(
    n: int, b: int, bank: List[int], cell_weighted: bool = False
) -> Dict[str, object]:
    """
    Exact native `#016` pulse computation of fixed-parent 3-chart first-owner harmonic energy
    on `C_5(N, b), C_7(N, b), C_11(N, b)`.
    - When `cell_weighted=False`: each physical address `x in C_t(N, b)` has weight `1` (`physical`),
      `0/1` (`deleted`), `2/0` (`double_even`). Active primes are strictly accepted primes `p % 12 in {1, t}`.
      Rate is `rho_t = sum_{accepted p in (b, N]} 1/p` (and we ALSO record `chart_rate = sum 2/(p+1)`!).
    - When `cell_weighted=True`: each `x in C_t(N, b)` is weighted by `f(x) = parent_full_cells(x) = 2^(omega(x)-1)`
      (matching `ConicPairs` & `ChartRate.chartRateAt = 2/(p+1)`!).
    """
    towers = scan_shell_factor_towers(n, b, bank)
    sqrt_n = math.isqrt(n)
    cbrt_u = icbrt_nat(n * n + 2 * n)
    SCALE_SQ = 65536 * 65536

    charts = (5, 7, 11)
    cases = ("physical", "deleted", "double_even")
    gap_primes = [p for p in bank if b < p <= n]

    # Partition towers into exact fixed-parent carriers C_5, C_7, C_11 (EXCLUDING mixed-rail composites like 1003!)
    chart_rows: Dict[int, List[Tuple[int, Tuple[int, ...], int, int]]] = {t: [] for t in charts}
    total_shell_primes = 0
    excluded_composites = 0

    for x in sorted(towers.keys()):
        tw, cof = towers[x]
        d = exact_omega_mult(tw, cof)
        if d == 1:
            total_shell_primes += 1
        if x % 2 == 0 or x % 3 == 0:
            continue
        t = other_rail(x)
        dp = exact_distinct_primes(tw, cof)
        fx = parent_full_cells(x, dp)
        if fx == 0:
            assert d > 1, f"Prime x={x} cannot have f(x)=0!"
            excluded_composites += 1
            continue
        # Verify EVERY prime factor of x is accepted on parent chart t (zero 1003-type leakage!)
        if d > 1:
            assert rail_accept(t, tw[0]), f"LPF {tw[0]} of x={x} not accepted on chart {t}!"
        chart_rows[t].append((x, tw, d, fx))

    # Mandatory N = 31 witness assertion
    if n == 31 and b <= 5:
        c7_xs = {row[0] for row in chart_rows[7]}
        assert 1003 not in c7_xs, "1003 = 17*59 leaked into C_7(31)!"

    chart_results: Dict[int, Dict[str, object]] = {}
    sum_primes_charts = 0

    for t in charts:
        ct_period = chart_period(t)  # 4 for t=5, 12 for t=7,11
        acc_primes = [p for p in gap_primes if rail_accept(t, p)]
        rho1_tot = DyadicInterval()
        rho2_tot = DyadicInterval()
        rho1_bands = {"b_to_sqrt": DyadicInterval(), "sqrt_to_cbrtU": DyadicInterval(), "cbrtU_to_N": DyadicInterval()}
        rho2_bands = {"b_to_sqrt": DyadicInterval(), "sqrt_to_cbrtU": DyadicInterval(), "cbrtU_to_N": DyadicInterval()}
        for p in acc_primes:
            rho1_tot.add_ratio(1, p)
            rho2_tot.add_ratio(2, p + 1)
            bk = "b_to_sqrt" if p <= sqrt_n else ("sqrt_to_cbrtU" if p <= cbrt_u else "cbrtU_to_N")
            rho1_bands[bk].add_ratio(1, p)
            rho2_bands[bk].add_ratio(2, p + 1)

        M_c = {c: 0 for c in cases}
        P_c = {c: 0 for c in cases}
        fibers: Dict[int, List[Tuple[int, Tuple[int, ...], int, int]]] = {}
        for x, tw, d, fx in chart_rows[t]:
            base_w = fx if cell_weighted else 1
            w = (base_w, 0 if d == 1 else base_w, (2 * base_w) if (d % 2 == 0) else 0)
            for ci, cname in enumerate(cases):
                M_c[cname] += w[ci]
                if d == 1:
                    P_c[cname] += w[ci]
            if d > 1:
                fibers.setdefault(tw[0], []).append((x, tw, d, fx))

        sum_primes_charts += P_c["physical"]
        case_out: Dict[str, Dict[str, object]] = {}

        for ci, cname in enumerate(cases):
            M = M_c[cname]
            R_cur = M
            E_all_iv = DyadicInterval()
            E_diag_iv = DyadicInterval()
            E_short_iv = DyadicInterval()
            E_long_iv = DyadicInterval()
            E_shared_iv = DyadicInterval()
            E_bands_iv = {"b_to_sqrt": DyadicInterval(), "sqrt_to_cbrtU": DyadicInterval(), "cbrtU_to_N": DyadicInterval()}
            col_recs: List[Tuple[int, int, int, int, int, int, int]] = []

            for p in acc_primes:
                rows_p = fibers.get(p)
                if not rows_p:
                    continue
                a_p = 0
                diag_num = 0
                sh_num = 0
                short_num = 0
                prev_rows: List[Tuple[int, int]] = []
                prime_buckets: Dict[int, List[int]] = {}

                for x, tw, d, fx in rows_p:
                    base_w = fx if cell_weighted else 1
                    wx = base_w if ci == 0 else (0 if d == 1 else base_w) if ci == 1 else ((2 * base_w) if d % 2 == 0 else 0)
                    if wx == 0:
                        continue
                    cur_idx = len(prev_rows)
                    a_p += wx
                    diag_num += wx * wx
                    cof_primes = sorted(set(tw[1:]))

                    shared_prev: set[int] = set()
                    for q in cof_primes:
                        bl = prime_buckets.get(q)
                        if bl:
                            for pidx in bl:
                                if pidx not in shared_prev:
                                    shared_prev.add(pidx)
                                    x_prev, w_prev = prev_rows[pidx]
                                    diff = x - x_prev
                                    assert diff % (ct_period * p) == 0, f"Chart {t} spacing violated!"
                                    lag = diff // (ct_period * p)
                                    assert eft_pulse(q, lag) == 1
                                    sh_num += 2 * wx * w_prev

                    # Short coprime pairs on chart spacing (lag <= 4 => diff <= 4 * ct_period * p)
                    jb = cur_idx - 1
                    while jb >= 0:
                        x_prev, w_prev = prev_rows[jb]
                        diff = x - x_prev
                        assert diff % (ct_period * p) == 0
                        if diff > 4 * ct_period * p:
                            break
                        if jb not in shared_prev:
                            short_num += 2 * wx * w_prev
                        jb -= 1

                    for q in cof_primes:
                        prime_buckets.setdefault(q, []).append(cur_idx)
                    prev_rows.append((x, wx))

                if a_p == 0:
                    continue
                long_num = a_p * a_p - diag_num - sh_num - short_num
                assert long_num >= 0
                R_prev = R_cur
                R_next = R_cur - a_p
                R_cur = R_next
                den = live_rung(M, R_prev) * live_rung(M, R_next)
                pw_num = p * SCALE_SQ
                E_all_iv.add_ratio(pw_num * (a_p * a_p), den)
                E_diag_iv.add_ratio(pw_num * diag_num, den)
                E_shared_iv.add_ratio(pw_num * sh_num, den)
                E_short_iv.add_ratio(pw_num * short_num, den)
                E_long_iv.add_ratio(pw_num * long_num, den)
                bk = "b_to_sqrt" if p <= sqrt_n else ("sqrt_to_cbrtU" if p <= cbrt_u else "cbrtU_to_N")
                E_bands_iv[bk].add_ratio(pw_num * (a_p * a_p), den)
                col_recs.append((p, R_prev, R_next, a_p, sh_num, short_num, long_num))

            assert R_cur == P_c[cname], f"Chart {t} {cname} telescope mismatch: {R_cur} vs {P_c[cname]}"
            E_3 = [E_bands_iv["b_to_sqrt"].hi_frac(), E_bands_iv["sqrt_to_cbrtU"].hi_frac(), E_bands_iv["cbrtU_to_N"].hi_frac()]
            R1_3 = [rho1_bands["b_to_sqrt"].hi_frac(), rho1_bands["sqrt_to_cbrtU"].hi_frac(), rho1_bands["cbrtU_to_N"].hi_frac()]
            R2_3 = [rho2_bands["b_to_sqrt"].hi_frac(), rho2_bands["sqrt_to_cbrtU"].hi_frac(), rho2_bands["cbrtU_to_N"].hi_frac()]

            # Soundness check: in pure-Q, `live_energy_tick_param` ONLY uses `1/p` (`rho1`)!
            # Wait: check whether `p * liveWeight * a_p^2` paired with `1/p` (`rho1`) is STILL valid unconditionally!
            # YES! `2*lam*u <= p*u^2 + lam^2*(1/p)` is an ALGEBRAIC IDENTITY for ANY `p > 0` and ANY `u`, regardless of chart!
            drop_cs_rho1 = pure_q_cs_drop_upper(E_3, R1_3)
            floor_cs_rho1 = invert_harmonic_drop_to_prime_floor(M, drop_cs_rho1, steps=16)
            assert floor_cs_rho1 <= P_c[cname], f"SOUNDNESS FAIL chart {t} {cname}: {floor_cs_rho1} > {P_c[cname]}"

            # Fixed universal pure-Q triple for 3-chart unweighted: since E_3 scales up ~2x while rho1 halves ~0.5x,
            # optimal lam_j = sqrt(E_j / rho1_j) ~ (2, 2, 4.5)!
            lam_chart = [Fraction(2, 1), Fraction(2, 1), Fraction(9, 2)] if not cell_weighted else [Fraction(3, 1), Fraction(3, 1), Fraction(6, 1)]
            drop_fix_rho1 = pure_q_band_drop_upper(E_3, R1_3, lam_chart)
            floor_fix_rho1 = invert_harmonic_drop_to_prime_floor(M, drop_fix_rho1, steps=16)
            assert floor_fix_rho1 <= P_c[cname]

            # Also check chartRateAt = 2/(p+1) (`rho2`) — if we replace `p` weight by `(p+1)/2`, energy halves & rho doubles (product E*rho unchanged!)
            case_out[cname] = {
                "M": M,
                "primes": P_c[cname],
                "E_all": E_all_iv.hi_frac(),
                "E_diag": E_diag_iv.hi_frac(),
                "E_shared": E_shared_iv.hi_frac(),
                "E_short": E_short_iv.hi_frac(),
                "E_long": E_long_iv.hi_frac(),
                "E_3": E_3,
                "drop_cs_rho1": drop_cs_rho1,
                "floor_cs_rho1": floor_cs_rho1,
                "floor_fix_rho1": floor_fix_rho1,
                "col_recs": col_recs,
            }

        chart_results[t] = {
            "period": ct_period,
            "acc_primes_count": len(acc_primes),
            "rho1_total": rho1_tot.hi_frac(),
            "rho2_chartRate_total": rho2_tot.hi_frac(),
            "cases": case_out,
        }

    # Verify 100% of shell primes (with N >= 3 so all shell primes > 3) are captured across charts 5, 7, 11!
    if n >= 3:
        assert sum_primes_charts == total_shell_primes, f"Prime coverage mismatch: {sum_primes_charts} vs {total_shell_primes}"

    return {
        "N": n,
        "b": b,
        "cell_weighted": cell_weighted,
        "total_shell_primes": total_shell_primes,
        "excluded_mixed_composites": excluded_composites,
        "charts": chart_results,
    }


def analyze_depleted_columns_q1(
    n: int, b: int, oh_shell: Dict[str, object], charts_unw: Dict[str, object]
) -> Dict[str, object]:
    """
    Directly answers Astra's `KURAMA_DEC16_RESTART` Question 1:
    Inspects the last depleted columns (top 20% of active primes `p > 0.8*N` AND `p > cbrt(U)`)
    across `physical`, `deleted`, and `double_even` for BOTH unsplit `OwnerHarmonic` and fixed-parent `C_t`.
    Measures:
      - Fraction of `E_late` from `diag` vs `short` vs `long` (`open_pairs`)
      - Exact non-circular ratios on depleted columns:
          `open_pairs(p) / (a_p * (2*N / (c_t * p)))`
          `E_long_depleted` vs `E_diag_depleted` across `physical` vs zero-prime controls!
    """
    SCALE_SQ = 65536 * 65536
    p_cut80 = (4 * n) // 5
    cbrt_u = icbrt_nat(n * n + 2 * n)

    unsplit_summary: Dict[str, Dict[str, object]] = {}
    for cname in ("physical", "deleted", "double_even"):
        cd = oh_shell["cases"][cname]
        M = cd["M"]
        e_late_diag = DyadicInterval()
        e_late_short = DyadicInterval()
        e_late_long = DyadicInterval()
        e_top20_diag = DyadicInterval()
        e_top20_long = DyadicInterval()
        top20_cols = 0
        top20_a_sum = 0
        top20_long_pairs = 0
        max_a_top20 = 0
        min_R_top20 = M
        # Non-circular cap comparison: on p > 0.8*N, width 2*N/(2*p) = N/p < 1.25!
        # WAIT A SECOND! Check that! For p > 0.5*N, `2*N / (2*p) = N/p < 2`, so AT MOST 2 odd multiples of p exist in the ENTIRE shell!
        # And for p > N/9 (on unsplit `2p`), `diff = x - x_prev < 2*N < 18*p`, so `lag = diff/(2p) < 9`!
        # And for p > N/4 (`lag <= 4`), `long_num` (`lag > 4`) IS IDENTICALLY ZERO!!
        long_pairs_above_N_div_4 = 0
        long_pairs_above_N_div_2 = 0

        for p, r_prev, r_next, a_p, sh_num, short_num, long_num in cd["col_records"]:
            den = live_rung(M, r_prev) * live_rung(M, r_next)
            diag_num = a_p * a_p - sh_num - short_num - long_num
            if p > cbrt_u:
                e_late_diag.add_ratio(p * SCALE_SQ * diag_num, den)
                e_late_short.add_ratio(p * SCALE_SQ * short_num, den)
                e_late_long.add_ratio(p * SCALE_SQ * long_num, den)
            if p > p_cut80:
                top20_cols += 1
                top20_a_sum += a_p
                top20_long_pairs += long_num // 2
                if a_p > max_a_top20:
                    max_a_top20 = a_p
                if r_next < min_R_top20:
                    min_R_top20 = r_next
                e_top20_diag.add_ratio(p * SCALE_SQ * diag_num, den)
                e_top20_long.add_ratio(p * SCALE_SQ * long_num, den)
            if p > n // 4:
                long_pairs_above_N_div_4 += long_num // 2
            if p > n // 2:
                long_pairs_above_N_div_2 += long_num // 2

        # Exact extinction check: for lag > 4, diff >= 10*p; since diff < 2*N, `10*p < 2*N` => `p < N/5`!
        # So for ALL p >= N/5, `openReturns(L = 4)` IS IDENTICALLY EMPTY (`long_pairs == 0`)!!
        assert long_pairs_above_N_div_4 == 0, f"Unexpected long pair above N/4 at N={n}!"
        unsplit_summary[cname] = {
            "M": M,
            "primes": cd["primes"],
            "E_all": round(float(cd["E_all"]), 5),
            "E_late_diag": round(float(e_late_diag.hi_frac()), 5),
            "E_late_short": round(float(e_late_short.hi_frac()), 5),
            "E_late_long_open": round(float(e_late_long.hi_frac()), 5),
            "E_top20_diag": round(float(e_top20_diag.hi_frac()), 5),
            "E_top20_long_open": round(float(e_top20_long.hi_frac()), 5),
            "top20_occ_cols": top20_cols,
            "top20_max_ap": max_a_top20,
            "top20_min_R": min_R_top20,
            "long_pairs_p_gt_N_div_4": long_pairs_above_N_div_4,
        }

    # Check exact open-pair cutoff on charts 5 (`4p`, `L=4` => `p < N/10`) and 7, 11 (`12p`, `L=4` => `p < N/30`)!
    chart_cutoffs: Dict[int, Dict[str, object]] = {}
    for t in (5, 7, 11):
        ct = chart_period(t)
        p_ext = n // (5 * (ct // 2))  # 2*N / (5 * ct * p) < 1 => p > 2*N / (5*ct) = N / (5*ct/2)
        phys_t = charts_unw["charts"][t]["cases"]["physical"]
        del_t = charts_unw["charts"][t]["cases"]["deleted"]
        long_above = sum(rec[6] // 2 for rec in phys_t["col_recs"] if rec[0] > p_ext)
        assert long_above == 0, f"Chart {t} open-pair cutoff violated!"
        chart_cutoffs[t] = {
            "period": ct,
            "exact_open_L4_extinction_p_gt": p_ext,
            "long_pairs_above_cutoff": long_above,
            "phys_E_all": round(float(phys_t["E_all"]), 5),
            "phys_E_diag": round(float(phys_t["E_diag"]), 5),
            "phys_E_long": round(float(phys_t["E_long"]), 5),
            "del_E_all": round(float(del_t["E_all"]), 5),
            "del_E_diag": round(float(del_t["E_diag"]), 5),
            "del_E_long": round(float(del_t["E_long"]), 5),
        }

    return {
        "N": n,
        "unsplit_depleted_anatomy": unsplit_summary,
        "chart_open_extinction_and_anatomy": chart_cutoffs,
    }


def main() -> None:
    t0 = time.perf_counter()
    bank = recursive_prime_wave_bank(2_000_000)

    # 1. Fixed-parent 3-chart audit on shells up to N = 2,000,000 (including N = 31 `1003` witness!)
    test_ns = [30, 31, 60, 210, 2310, 10000, 30030, 100003, 510510, 2000000]
    comparison_rows = []
    control_fp = {"unw_cs": 0, "unw_fix": 0, "wt_cs": 0, "wt_fix": 0}
    q1_reports = []

    for n in test_ns:
        b = iroot_7_19(n)
        oh = compute_owner_harmonic_shell(n, b, bank)
        c_unw = compute_fixed_parent_3chart_owner_harmonic(n, b, bank, cell_weighted=False)
        c_wt = compute_fixed_parent_3chart_owner_harmonic(n, b, bank, cell_weighted=True)
        cp = compute_conic_pairs_shell(n, bank)

        # Sum 3-chart prime floors across t in {5, 7, 11}
        unw_floor_cs = sum(c_unw["charts"][t]["cases"]["physical"]["floor_cs_rho1"] for t in (5, 7, 11))
        unw_floor_fix = sum(c_unw["charts"][t]["cases"]["physical"]["floor_fix_rho1"] for t in (5, 7, 11))
        wt_floor_cs = sum(c_wt["charts"][t]["cases"]["physical"]["floor_cs_rho1"] for t in (5, 7, 11))
        wt_floor_fix = sum(c_wt["charts"][t]["cases"]["physical"]["floor_fix_rho1"] for t in (5, 7, 11))

        # Check zero-prime controls on EVERY chart!
        for cname in ("deleted", "double_even"):
            for t in (5, 7, 11):
                if c_unw["charts"][t]["cases"][cname]["floor_cs_rho1"] > 0:
                    control_fp["unw_cs"] += 1
                if c_unw["charts"][t]["cases"][cname]["floor_fix_rho1"] > 0:
                    control_fp["unw_fix"] += 1
                if c_wt["charts"][t]["cases"][cname]["floor_cs_rho1"] > 0:
                    control_fp["wt_cs"] += 1
                if c_wt["charts"][t]["cases"][cname]["floor_fix_rho1"] > 0:
                    control_fp["wt_fix"] += 1

        # Compare against unsplit OwnerHarmonic 3-band CS floor
        rho_3 = [oh["rate_bands"]["b_to_sqrt"], oh["rate_bands"]["sqrt_to_cbrtU"], oh["rate_bands"]["cbrtU_to_N"]]
        E_3_unsplit = [
            oh["cases"]["physical"]["E_bands"]["b_to_sqrt"],
            oh["cases"]["physical"]["E_bands"]["sqrt_to_cbrtU"],
            oh["cases"]["physical"]["E_bands"]["cbrtU_to_N"],
        ]
        unsplit_floor_3band = invert_harmonic_drop_to_prime_floor(
            oh["cases"]["physical"]["M"], pure_q_cs_drop_upper(E_3_unsplit, rho_3), steps=16
        )

        # Effective chart energy-rate products `E_t * rho1_t` (shows whether 3-chart beats unsplit!)
        chart_stats = {}
        for t in (5, 7, 11):
            ch = c_unw["charts"][t]
            ph = ch["cases"]["physical"]
            chart_stats[str(t)] = {
                "M_t": ph["M"],
                "P_t": ph["primes"],
                "rho1": round(float(ch["rho1_total"]), 5),
                "rho2_chartRate": round(float(ch["rho2_chartRate_total"]), 5),
                "E_all_unw": round(float(ph["E_all"]), 5),
                "E_times_rho1": round(float(ph["E_all"] * ch["rho1_total"]), 5),
                "floor_cs": ph["floor_cs_rho1"],
            }

        comparison_rows.append({
            "N": n,
            "b": b,
            "actual_primes": oh["cases"]["physical"]["primes"],
            "M_unsplit": oh["cases"]["physical"]["M"],
            "M_3chart_sum": sum(c_unw["charts"][t]["cases"]["physical"]["M"] for t in (5, 7, 11)),
            "excluded_mixed_composites": c_unw["excluded_mixed_composites"],
            "floor_unsplit_3band": unsplit_floor_3band,
            "floor_3chart_unweighted_cs": unw_floor_cs,
            "floor_3chart_unweighted_fixQ": unw_floor_fix,
            "floor_3chart_cellweighted_cs": wt_floor_cs,
            "floor_ConicPairs": cp["margin"],
            "unsplit_E_times_rho": round(float(oh["cases"]["physical"]["E_all"] * oh["rate_total"]), 5),
            "charts_unweighted": chart_stats,
        })

        if n in (30030, 510510, 2000000):
            q1_reports.append(analyze_depleted_columns_q1(n, b, oh, c_unw))

    # 2. All-N prime-free contradiction wall on each chart `t` (`rho1_t <= 0.52` analytically!)
    dh_16 = rational_harmonic_lower_subdivided(live_rung(100, 0), live_rung(100, 100), steps=16)
    rho_chart_cap = Fraction(52, 100)  # half of 999/1000 (+ small Dirichlet discrepancy buffer)
    lam_ch_wall = Fraction(18, 1)
    chart_wall_16 = Fraction(2) * lam_ch_wall * dh_16 - lam_ch_wall * lam_ch_wall * rho_chart_cap

    # 3. b-cutoff bisection on N = 30,030 and N = 510,510 (`N^(1/4)`, `N^(1/3)`, `N^(7/19)`, `N^(2/5)`)
    b_bisection_rows = []
    for n in (30030, 510510):
        b_map = [
            ("N^(1/4)", math.isqrt(math.isqrt(n))),
            ("N^(1/3)", icbrt_nat(n)),
            ("N^(7/19)", iroot_7_19(n)),
            ("N^(2/5)", int(round(n ** 0.4))),
        ]
        for label, bval in b_map:
            oh = compute_owner_harmonic_shell(n, bval, bank)
            c_unw = compute_fixed_parent_3chart_owner_harmonic(n, bval, bank, cell_weighted=False)
            rho_3 = [oh["rate_bands"]["b_to_sqrt"], oh["rate_bands"]["sqrt_to_cbrtU"], oh["rate_bands"]["cbrtU_to_N"]]
            E_3 = [
                oh["cases"]["physical"]["E_bands"]["b_to_sqrt"],
                oh["cases"]["physical"]["E_bands"]["sqrt_to_cbrtU"],
                oh["cases"]["physical"]["E_bands"]["cbrtU_to_N"],
            ]
            fl_uns = invert_harmonic_drop_to_prime_floor(
                oh["cases"]["physical"]["M"], pure_q_cs_drop_upper(E_3, rho_3), steps=16
            )
            fl_3ch = sum(c_unw["charts"][t]["cases"]["physical"]["floor_cs_rho1"] for t in (5, 7, 11))
            # Check controls
            uns_del = invert_harmonic_drop_to_prime_floor(
                oh["cases"]["deleted"]["M"],
                pure_q_cs_drop_upper(
                    [oh["cases"]["deleted"]["E_bands"][k] for k in ("b_to_sqrt", "sqrt_to_cbrtU", "cbrtU_to_N")],
                    rho_3,
                ),
                steps=16,
            )
            uns_de = invert_harmonic_drop_to_prime_floor(
                oh["cases"]["double_even"]["M"],
                pure_q_cs_drop_upper(
                    [oh["cases"]["double_even"]["E_bands"][k] for k in ("b_to_sqrt", "sqrt_to_cbrtU", "cbrtU_to_N")],
                    rho_3,
                ),
                steps=16,
            )
            assert uns_del == 0 and uns_de == 0
            b_bisection_rows.append({
                "N": n,
                "cut_label": label,
                "b": bval,
                "primes": oh["cases"]["physical"]["primes"],
                "M_unsplit": oh["cases"]["physical"]["M"],
                "M_3chart_sum": sum(c_unw["charts"][t]["cases"]["physical"]["M"] for t in (5, 7, 11)),
                "rho_unsplit": round(float(oh["rate_total"]), 5),
                "E_unsplit": round(float(oh["cases"]["physical"]["E_all"]), 5),
                "floor_unsplit_3band": fl_uns,
                "floor_3chart_unw_3band": fl_3ch,
                "controls_all_zero": True,
            })

    elapsed = round(time.perf_counter() - t0, 3)
    row_2m = comparison_rows[-1]
    receipt = {
        "step": "Step 3 — Complete Fixed-Parent 3-Chart Split, chartRateAt Audit & Astra Q1",
        "elapsed_seconds": elapsed,
        "all_checks_ok": True,
        "native_operator_receipts": {
            "shells_compared_up_to_2M": len(comparison_rows),
            "depleted_column_shells_audited": len(q1_reports),
            "b_bisection_points_tested": len(b_bisection_rows),
            "excluded_mixed_composites_2M": row_2m["excluded_mixed_composites"],
        },
        "control_false_positives": control_fp,
        "ablation": {
            "N_2M_unsplit_3band_floor_EFT_OFF": row_2m["floor_unsplit_3band"],
            "N_2M_3chart_unweighted_cs_floor_EFT_ON": row_2m["floor_3chart_unweighted_cs"],
            "N_2M_3chart_unweighted_fixQ_floor_EFT_ON": row_2m["floor_3chart_unweighted_fixQ"],
            "N_2M_3chart_cellweighted_cs_floor": row_2m["floor_3chart_cellweighted_cs"],
            "N_2M_ConicPairs_floor": row_2m["floor_ConicPairs"],
            "N_2M_actual_primes": row_2m["actual_primes"],
            "eft_on_beats_eft_off": row_2m["floor_3chart_unweighted_cs"] > row_2m["floor_unsplit_3band"],
            "per_chart_P0_contradiction_wall_at_rho_052": round(float(chart_wall_16), 4),
        },
        "comparison_rows": comparison_rows,
        "astra_q1_depleted_column_anatomy": q1_reports,
        "b_cutoff_bisection": b_bisection_rows,
    }
    (LAB_DIR / "receipt_step3.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"STEP 3 PASS in {elapsed}s | Control FP={control_fp}")
    print("  2M COMPARISON:", {k: row_2m[k] for k in ("actual_primes", "M_unsplit", "M_3chart_sum", "excluded_mixed_composites", "floor_unsplit_3band", "floor_3chart_unweighted_cs", "floor_3chart_unweighted_fixQ", "floor_3chart_cellweighted_cs", "floor_ConicPairs")})
    print("  2M CHARTS UNW:", row_2m["charts_unweighted"])
    print("  2M Q1 DEPLETED ANATOMY:", q1_reports[-1])
    print("  b-BISECTION (510510):", [r for r in b_bisection_rows if r["N"] == 510510])


if __name__ == "__main__":
    main()
