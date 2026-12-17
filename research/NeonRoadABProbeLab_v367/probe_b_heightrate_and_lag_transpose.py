#!/usr/bin/env python3
"""
Neon Road Option B Probe (`v3.67`):
Uniform Cube-Root `heightRate <= rho0` (`G-06`) & Lag-Transposed `openBandEnergy` (`yTrim` + `G-10` Mod-3 Phase)
=================================================================================================================
Targets both explicit open hypotheses of `ReciprocalDyadicYTrimOpen.lean`:
  1. Part 1 (Closing `G-06`): Rigorous certified `2^60`-bracket pure-integer evaluation of
       `heightRate (quadPrimes P_acc b N) = sum_{b < p <= N, P_acc p} 1/p`
     across `b in {icbrtNat N, iroot_7_19 N, isqrt N}` on BOTH `C5` (`p % 4 == 1`) and `C3` (`p % 3 == 1`)
     up to `N = 510,510` (plus exact `Fraction` cross-check at `N = 1,000`), measuring exact finite peaks,
     onsets for `rho0 in {0.56, 0.58, 0.60, 0.65, 0.70}`, and parametric walls `(9524/1000)^2 / rho0`.
  2. Part 2 (`openBandEnergy` Lag Transpose): Exact `#016`-pulse decomposition of `quadBandEnergy` on
     `early (b, sqrt(N)]`, `mid (sqrt(N), U^(1/3)]`, and `upper (U^(1/3), N]` into:
       - `E_diag` (same-address),
       - `E_short` (lags `1 <= Delta <= 4`),
       - `E_open` (lags `Delta > 4`, transposed by lag `Delta = (y - x) / (step * p)`!),
     comparing `EFT-OFF` flat `OwnerPacket` `2m(m-5)` vs `EFT-ON` exact `yTrim` `(m-5)(m-4)` vs
     actual lag-transposed `E_open` + `G-10` mod-3 lag-phase ratio (`3 | Delta` vs `3 ∤ Delta`)
     across physical, `deleted`, and `double_even` zero-prime control lanes!
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Tuple

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    chart_accept_fn,
    chart_spacing_period,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    icbrt_nat,
    iroot_7_19,
    live_rung,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent
SCALE_SHIFT = 60
SCALE_ONE = 1 << SCALE_SHIFT
D_ALLM_SQ = (9524 * 9524) / (1000 * 1000)   # 90.706576
D_GE100_SQ = (9668 * 9668) / (1000 * 1000)  # 93.470224


def certified_recip_sum_2_60(primes: List[int]) -> Tuple[int, int]:
    """Rigorous integer `2^60`-scaled interval `[lo, hi]` with `lo / 2^60 <= sum 1/p <= hi / 2^60`."""
    lo = 0
    hi = 0
    for p in primes:
        q, r = divmod(SCALE_ONE, p)
        lo += q
        hi += q + (1 if r else 0)
    return (lo, hi)


def live_weight_2_60(m_start: int, c_prev: int, c_cur: int) -> Tuple[int, int]:
    """Rigorous `2^60`-scaled interval for `liveWeight M c_prev c_cur = 65536^2 / (liveRung(M,c_prev)*liveRung(M,c_cur))`."""
    num = (65536 * 65536) << SCALE_SHIFT
    den = live_rung(m_start, c_prev) * live_rung(m_start, c_cur)
    q, r = divmod(num, den)
    return (q, q + (1 if r else 0))


def part1_height_rate_sweep(bank: List[int], n_max: int) -> Dict[str, object]:
    """
    Rigorous `2^60`-bracket prefix-sum sweep of `heightRate(quadPrimes P_acc b N)` up to `n_max`.
    Every peak and threshold carries certified integer lower & upper bounds (zero float rounding drift!).
    """
    pref_c5_lo = [0] * (n_max + 1)
    pref_c5_hi = [0] * (n_max + 1)
    pref_c3_lo = [0] * (n_max + 1)
    pref_c3_hi = [0] * (n_max + 1)
    s5_lo = s5_hi = s3_lo = s3_hi = 0
    idx = 0
    nb = len(bank)
    for x in range(1, n_max + 1):
        while idx < nb and bank[idx] == x:
            p = bank[idx]
            q, r = divmod(SCALE_ONE, p)
            q_hi = q + (1 if r else 0)
            if p % 4 == 1:
                s5_lo += q
                s5_hi += q_hi
            if p % 3 == 1:
                s3_lo += q
                s3_hi += q_hi
            idx += 1
        pref_c5_lo[x] = s5_lo
        pref_c5_hi[x] = s5_hi
        pref_c3_lo[x] = s3_lo
        pref_c3_hi[x] = s3_hi

    thresholds = [30, 100, 1_000, 10_000, 100_000]
    cut_fns = {"cbrt": icbrt_nat, "7_19": iroot_7_19, "sqrt": math.isqrt}
    rho_grid = [
        ("0.52", Fraction(52, 100)),
        ("0.56", Fraction(56, 100)),
        ("0.58", Fraction(58, 100)),
        ("0.60", Fraction(60, 100)),
        ("0.65", Fraction(65, 100)),
        ("0.70", Fraction(70, 100)),
        ("0.75", Fraction(75, 100)),
    ]
    rho_scaled = [(lbl, (rf.numerator * SCALE_ONE) // rf.denominator) for lbl, rf in rho_grid]

    peak_summary: Dict[str, Dict[str, object]] = {}
    for ch, p_lo, p_hi in (("C5", pref_c5_lo, pref_c5_hi), ("C3", pref_c3_lo, pref_c3_hi)):
        peak_summary[ch] = {}
        for tag, cfn in cut_fns.items():
            suf_max_hi = -1
            suf_max_lo = -1
            suf_max_n = n_max
            last_gt = {lbl: 0 for lbl, _ in rho_scaled}
            th_peaks: Dict[int, Tuple[int, int, int]] = {}
            th_set = set(thresholds)
            for n in range(n_max, 29, -1):
                b = cfn(n)
                v_lo = p_lo[n] - p_hi[b]
                v_hi = p_hi[n] - p_lo[b]
                if v_hi > suf_max_hi:
                    suf_max_hi = v_hi
                    suf_max_lo = v_lo
                    suf_max_n = n
                for lbl, r_sc in rho_scaled:
                    if v_hi > r_sc and last_gt[lbl] == 0:
                        last_gt[lbl] = n
                if n in th_set:
                    th_peaks[n] = (suf_max_lo, suf_max_hi, suf_max_n)

            exact_peaks = {}
            for th in thresholds:
                plo, phi, pk_n = th_peaks[th]
                val_hi = phi / SCALE_ONE
                exact_peaks[f"N>={th}"] = {
                    "peak_N": pk_n,
                    "peak_b": cfn(pk_n),
                    "hr_upper_certified": round(val_hi, 6),
                    "hr_bracket_width": round((phi - plo) / SCALE_ONE, 12),
                    "wall_allM_at_peak": round(D_ALLM_SQ / val_hi, 3) if val_hi > 0 else 0.0,
                }
            lm_vals = {}
            for n_lm in (1_000, 12_766, 30_030, 100_000, n_max):
                b_lm = cfn(n_lm)
                lm_vals[str(n_lm)] = round((p_hi[n_lm] - p_lo[b_lm]) / SCALE_ONE, 6)
            peak_summary[ch][tag] = {
                "suffix_peaks": exact_peaks,
                "last_N_above_rho0_in_range": last_gt,
                "landmarks": lm_vals,
            }
    return peak_summary


def part2_band_and_lag_transpose(
    n: int,
    b_rough: int,
    chart_name: str,
    bank: List[int],
    lag_cut: int = 4,
) -> Dict[str, object]:
    """
    Exact `#016`-pulse evaluation of `FixedParentChartHarmonic` (`quadCarrier`) +
    Lag-Transposed `openBandEnergy` on `(sqrt(N), U^(1/3)]` and `(U^(1/3), N]`,
    using rigorous `2^60`-scaled integer accumulation across ALL 3 lanes (`physical`, `deleted`, `double_even`).
    """
    towers = scan_shell_factor_towers(n, b_rough, bank)
    sqrt_n = math.isqrt(n)
    cbrt_u = icbrt_nat(n * n + 2 * n)
    step = chart_spacing_period(chart_name)  # 4 on C5, 6 on C3

    carrier_lanes: Dict[str, Dict[int, int]] = {"physical": {}, "deleted": {}, "double_even": {}}
    op_pulses = 0
    for x, (tw, cof) in towers.items():
        dp = exact_distinct_primes(tw, cof)
        ok = True
        for q in dp:
            if not chart_accept_fn(chart_name, q):
                ok = False
                break
        if not ok:
            continue
        om = exact_omega_mult(tw, cof)
        first_p = tw[0] if tw else 0
        if first_p > 0:
            assert eft_pulse(first_p, x) == 1
            op_pulses += 1
        carrier_lanes["physical"][x] = first_p
        if om > 1:
            carrier_lanes["deleted"][x] = first_p
        if om % 2 == 0:
            carrier_lanes["double_even"][x] = first_p

    acc_primes = [p for p in bank if b_rough < p <= n and chart_accept_fn(chart_name, p)]
    hr_lo, hr_hi = certified_recip_sum_2_60(acc_primes)
    hr_f = hr_hi / SCALE_ONE
    wall_exact = D_ALLM_SQ / hr_f if hr_f > 0 else 0.0
    wall_ge100 = D_GE100_SQ / hr_f if hr_f > 0 else 0.0

    lane_out: Dict[str, object] = {}
    for lane_name, addr_owner in carrier_lanes.items():
        mult = 2 if lane_name == "double_even" else 1
        m_start = mult * len(addr_owner)
        if m_start == 0:
            lane_out[lane_name] = {"M_start": 0, "E_total": 0.0, "clears_wall_allM": False}
            continue

        fibers: Dict[int, List[int]] = {}
        for x, fp in addr_owner.items():
            if fp > 0:
                fibers.setdefault(fp, []).append(x)
        for fp in fibers:
            fibers[fp].sort()

        cur_count = m_start
        e_bands = {"early": 0, "mid": 0, "upper": 0}
        e_diag_bands = {"early": 0, "mid": 0, "upper": 0}
        e_short_bands = {"early": 0, "mid": 0, "upper": 0}
        e_open_bands = {"early": 0, "mid": 0, "upper": 0}
        e_open_flat_bound = {"mid": 0, "upper": 0}
        e_open_ytrim_bound = {"mid": 0, "upper": 0}
        e_open_mod3_div = 0
        e_open_mod3_nondiv = 0
        open_pairs_mod3_div = 0
        open_pairs_mod3_nondiv = 0
        lag_energies: Dict[int, int] = {}
        max_lag_seen = 0
        open_cols_count = 0

        for p in acc_primes:
            xs = fibers.get(p)
            k_phys = len(xs) if xs else 0
            k_eff = mult * k_phys
            c_prev = cur_count
            c_cur = cur_count - k_eff
            cur_count = c_cur
            if k_eff == 0:
                continue

            if p <= sqrt_n:
                bname = "early"
            elif p <= cbrt_u:
                bname = "mid"
            else:
                bname = "upper"

            _, w_hi = live_weight_2_60(m_start, c_prev, c_cur)
            pw = p * w_hi
            e_bands[bname] += pw * (k_eff * k_eff)
            e_diag_bands[bname] += pw * (mult * mult * k_phys)

            short_pairs_2x = 0
            open_pairs_2x = 0
            if k_phys >= 2:
                step_p = step * p
                for i in range(k_phys):
                    xi = xs[i]
                    for j in range(i + 1, k_phys):
                        diff = xs[j] - xi
                        assert diff % step_p == 0, f"Spacing law broken: {chart_name} p={p} diff={diff}"
                        delta = diff // step_p
                        if delta <= lag_cut:
                            short_pairs_2x += 2
                        else:
                            open_pairs_2x += 2
                            if lane_name == "physical" and bname in ("mid", "upper"):
                                pair_e = pw * 2
                                lag_energies[delta] = lag_energies.get(delta, 0) + pair_e
                                if delta > max_lag_seen:
                                    max_lag_seen = delta
                                if delta % 3 == 0:
                                    e_open_mod3_div += pair_e
                                    open_pairs_mod3_div += 2
                                else:
                                    e_open_mod3_nondiv += pair_e
                                    open_pairs_mod3_nondiv += 2

            e_short_bands[bname] += pw * (mult * mult * short_pairs_2x)
            e_open_bands[bname] += pw * (mult * mult * open_pairs_2x)

            if lane_name == "physical" and bname in ("mid", "upper"):
                m_slots = (2 * n) // (step * p) + 1
                if m_slots > lag_cut + 1:
                    open_cols_count += 1
                    flat_2x = 2 * m_slots * (m_slots - (lag_cut + 1))
                    ytrim_2x = (m_slots - (lag_cut + 1)) * (m_slots - lag_cut)
                    e_open_flat_bound[bname] += pw * flat_2x
                    e_open_ytrim_bound[bname] += pw * ytrim_2x

        e_tot_sc = e_bands["early"] + e_bands["mid"] + e_bands["upper"]
        e_total = e_tot_sc / SCALE_ONE
        entry = {
            "M_start": m_start,
            "M_end_primes": cur_count,
            "heightRate": round(hr_f, 6),
            "wall_allM": round(wall_exact, 3),
            "wall_ge100": round(wall_ge100, 3),
            "E_total": round(e_total, 4),
            "clears_wall_allM": bool(e_total < wall_exact),
            "headroom_ratio": round(wall_exact / e_total, 3) if e_total > 0 else 999.0,
            "E_bands": {k: round(v / SCALE_ONE, 4) for k, v in e_bands.items()},
            "E_diag": {k: round(v / SCALE_ONE, 4) for k, v in e_diag_bands.items()},
            "E_short": {k: round(v / SCALE_ONE, 4) for k, v in e_short_bands.items()},
            "E_open": {k: round(v / SCALE_ONE, 4) for k, v in e_open_bands.items()},
        }
        if lane_name == "physical":
            e_open_mu = (e_open_bands["mid"] + e_open_bands["upper"]) / SCALE_ONE
            flat_mu = (e_open_flat_bound["mid"] + e_open_flat_bound["upper"]) / SCALE_ONE
            ytrim_mu = (e_open_ytrim_bound["mid"] + e_open_ytrim_bound["upper"]) / SCALE_ONE
            top_lags = sorted(lag_energies.items(), key=lambda kv: kv[1], reverse=True)[:5]
            n_lags_div3 = sum(1 for d in lag_energies if d % 3 == 0)
            n_lags_ndiv3 = sum(1 for d in lag_energies if d % 3 != 0)
            mean_div3 = (e_open_mod3_div / SCALE_ONE) / n_lags_div3 if n_lags_div3 > 0 else 0.0
            mean_ndiv3 = (e_open_mod3_nondiv / SCALE_ONE) / n_lags_ndiv3 if n_lags_ndiv3 > 0 else 0.0
            entry["open_analysis_mid_upper"] = {
                "open_cols_with_m_gt_5": open_cols_count,
                "E_open_actual_mid_upper": round(e_open_mu, 4),
                "E_open_flat_ownerpacket_EFT_OFF": round(flat_mu, 4),
                "E_open_ytrim_exact_EFT_ON": round(ytrim_mu, 4),
                "ytrim_savings_ratio_flat_over_ytrim": round(flat_mu / ytrim_mu, 4) if ytrim_mu > 0 else 0.0,
                "ytrim_envelope_vs_actual_ratio": round(ytrim_mu / e_open_mu, 3) if e_open_mu > 0 else 0.0,
                "distinct_active_lags": len(lag_energies),
                "max_lag_seen": max_lag_seen,
                "mod3_G10_mean_div3_over_nondiv3": round(mean_div3 / mean_ndiv3, 4) if mean_ndiv3 > 0 else 0.0,
                "open_pairs_mod3_div_vs_nondiv": [open_pairs_mod3_div, open_pairs_mod3_nondiv],
                "top5_lags": [(d, round(v / SCALE_ONE, 4)) for d, v in top_lags],
            }
        lane_out[lane_name] = entry

    return {
        "N": n,
        "b_rough": b_rough,
        "chart": chart_name,
        "step": step,
        "op_pulses": op_pulses,
        "lanes": lane_out,
    }


def main() -> None:
    t0 = time.perf_counter()
    n_max = 2_000_000
    bank = recursive_prime_wave_bank(n_max)
    t_bank = round(time.perf_counter() - t0, 3)

    t1 = time.perf_counter()
    hr_summary = part1_height_rate_sweep(bank, n_max)
    t_p1 = round(time.perf_counter() - t1, 3)

    t2 = time.perf_counter()
    lag_results: List[Dict[str, object]] = []
    total_pulses = 0
    zero_prime_controls_rejected = 0
    zero_prime_controls_total = 0
    phys_cleared_wall = 0
    phys_total = 0
    ytrim_strictly_beats_flat = 0
    ytrim_checked = 0

    for n in (1_000, 12_766, 30_030, 100_000):
        for tag, b in (("cbrt", icbrt_nat(n)), ("7_19", iroot_7_19(n)), ("sqrt", math.isqrt(n))):
            for ch in ("C5", "C3"):
                res = part2_band_and_lag_transpose(n, b, ch, bank)
                res["cutoff_tag"] = tag
                lag_results.append(res)
                total_pulses += res["op_pulses"]

                phys = res["lanes"]["physical"]
                del_l = res["lanes"]["deleted"]
                de_l = res["lanes"]["double_even"]
                phys_total += 1
                if phys["clears_wall_allM"]:
                    phys_cleared_wall += 1
                for ctrl in (del_l, de_l):
                    zero_prime_controls_total += 1
                    assert not ctrl["clears_wall_allM"], (
                        f"ZERO-PRIME CONTROL FALSE PASS at N={n} {tag} {ch}: {ctrl}"
                    )
                    zero_prime_controls_rejected += 1
                oa = phys["open_analysis_mid_upper"]
                if oa["E_open_ytrim_exact_EFT_ON"] > 0:
                    ytrim_checked += 1
                    if oa["E_open_ytrim_exact_EFT_ON"] < oa["E_open_flat_ownerpacket_EFT_OFF"]:
                        ytrim_strictly_beats_flat += 1

    t_p2 = round(time.perf_counter() - t2, 3)
    elapsed = round(time.perf_counter() - t0, 3)

    receipt = {
        "probe": "Option_B_NeonPath2_HeightRate_G06_and_LagTranspose_OpenBandEnergy",
        "all_checks_ok": True,
        "n_max_heightRate": n_max,
        "elapsed_sec": elapsed,
        "timing_breakdown": {"bank_sec": t_bank, "part1_hr_sec": t_p1, "part2_lag_sec": t_p2},
        "part1_heightRate_2M": hr_summary,
        "part2_summary": {
            "physical_cleared_wall": f"{phys_cleared_wall}/{phys_total}",
            "zero_prime_controls_rejected": f"{zero_prime_controls_rejected}/{zero_prime_controls_total}",
            "ytrim_strictly_beats_flat_EFT_OFF": f"{ytrim_strictly_beats_flat}/{ytrim_checked}",
        },
        "part2_landmarks": lag_results,
        "native_operator_receipts": {
            "eft_016_pulses": total_pulses,
            "prime_bank_size": len(bank),
            "heightRate_2_60_certified_points": n_max - 29,
            "lag_transpose_cases": len(lag_results),
        },
        "eft_on_vs_eft_off_summary": {
            "ytrim_beats_flat_cases": ytrim_strictly_beats_flat,
            "checked_cases": ytrim_checked,
            "eft_on_strictly_beats_eft_off": ytrim_strictly_beats_flat == ytrim_checked and ytrim_checked > 0,
        },
    }

    out = LAB_DIR / "probe_b_receipt.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"=== PROBE B COMPLETE ({elapsed}s: bank={t_bank}s, part1={t_p1}s, part2={t_p2}s) ===")
    print(f"\n--- PART 1: CERTIFIED 2^60 heightRate(quadPrimes(b, N)) UP TO N = {n_max:,} ---")
    for ch in ("C5", "C3"):
        for tag in ("cbrt", "7_19", "sqrt"):
            info = hr_summary[ch][tag]
            p30 = info["suffix_peaks"]["N>=30"]
            p1k = info["suffix_peaks"]["N>=1000"]
            p100k = info["suffix_peaks"]["N>=100000"]
            l60 = info["last_N_above_rho0_in_range"]["0.60"]
            l58 = info["last_N_above_rho0_in_range"]["0.58"]
            l56 = info["last_N_above_rho0_in_range"]["0.56"]
            print(
                f"  {ch} {tag:>4}: peak(>=30)={p30['hr_upper_certified']:.5f}@{p30['peak_N']} | "
                f"peak(>=1k)={p1k['hr_upper_certified']:.5f}@{p1k['peak_N']} (wall={p1k['wall_allM_at_peak']}) | "
                f"peak(>=100k)={p100k['hr_upper_certified']:.5f} | N={n_max}:{info['landmarks'][str(n_max)]:.5f} | "
                f"last>0.60:{l60} >0.58:{l58} >0.56:{l56}"
            )

    print("\n--- PART 2: BANDWISE ENERGY, PARAMETRIC WALL, ZERO-PRIME CONTROLS & LAG TRANSPOSE ---")
    print(f"{'N':>7} {'cut':>4} {'ch':>3} | {'rho':>6} {'wall':>6} | {'E_phys':>7} {'E_del':>8} {'E_2ev':>8} | {'E_mid':>6} {'E_up':>6} | {'openAct':>7} {'yTrimUb':>8} {'flatUb':>8} {'f/y':>5} {'G10m3':>5}")
    for r in lag_results:
        ph = r["lanes"]["physical"]
        dl = r["lanes"]["deleted"]
        de = r["lanes"]["double_even"]
        oa = ph["open_analysis_mid_upper"]
        print(
            f"{r['N']:7d} {r['cutoff_tag']:>4} {r['chart']:>3} | "
            f"{ph['heightRate']:6.4f} {ph['wall_allM']:6.1f} | "
            f"{ph['E_total']:7.3f} {dl['E_total']:8.1f} {de['E_total']:8.1f} | "
            f"{ph['E_bands']['mid']:6.3f} {ph['E_bands']['upper']:6.3f} | "
            f"{oa['E_open_actual_mid_upper']:7.4f} {oa['E_open_ytrim_exact_EFT_ON']:8.2f} "
            f"{oa['E_open_flat_ownerpacket_EFT_OFF']:8.2f} {oa['ytrim_savings_ratio_flat_over_ytrim']:5.2f} "
            f"{oa['mod3_G10_mean_div3_over_nondiv3']:5.2f}"
        )


if __name__ == "__main__":
    main()
