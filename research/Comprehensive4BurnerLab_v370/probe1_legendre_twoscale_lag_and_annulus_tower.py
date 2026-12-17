#!/usr/bin/env python3
"""
Comprehensive 4-Burner Lab (`v3.70-research`) · Probe 1 — Legendre & Tail 9:
  Part 1A: Dynamic Growing-Wheel `W(p)` + Twin-Admissible Lag Factor (`#010/#013`) on `openBandEnergy`
           Testing whether adaptive per-prime primorial wheels `W(p) <= m_slots` + exact `#016`
           twin-admissible residue counts (`q | Delta -> (q-1)/q`, `q ∤ Delta -> (q-2)/q`) push the
           analytic `openBandEnergy` upper bound significantly below fixed `W = 13#` while tracking
           exact asymptotic scaling across `N in {10k, 30k, 100k, 510k}` on BOTH `C5` & `C3` and
           ALL 3 lanes (`physical`, `deleted`, `double_even`).
  Part 1B: Zero-Factorization Thin-Annulus Lattice-Area & Species-Tower Moment Geometry (`2M - C1`,
           `8M - 5C1 + 2C2`) + Lemniscate Ouroboros `x = g^2 v` descent across `N in [30..120]` and
           landmarks `{12_766, 100_000, 510_510}` (with paired `EFT-OFF` controls).
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    chart_accept_fn,
    chart_spacing_period,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    full_cells_on_chart,
    live_rung,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent
SCALE_SHIFT = 60
SCALE_ONE = 1 << SCALE_SHIFT


def live_weight_2_60(m_start: int, c_prev: int, c_cur: int) -> int:
    num = (65536 * 65536) << SCALE_SHIFT
    den = live_rung(m_start, c_prev) * live_rung(m_start, c_cur)
    q, r = divmod(num, den)
    return q + (1 if r > 0 else 0)


def primorial_table(max_p: int = 23) -> List[Tuple[int, List[int], int]]:
    primes = recursive_prime_wave_bank(max_p)
    out: List[Tuple[int, List[int], int]] = []
    prod = 1
    acc: List[int] = []
    for p in primes:
        prod *= p
        acc = acc + [p]
        if p >= 5:
            out.append((p, acc, prod))
    return out


def exact_wheel_coprime_count(u_lo: int, u_hi: int, step: int, primes_in_w: List[int], chart: str) -> int:
    """Count `u in [u_lo, u_hi]` stepping by `step` that survive `#016` pulses for all `q in primes_in_w`."""
    if u_lo > u_hi:
        return 0
    skip = {2} if chart == "C5" else {2, 3}
    qs = [q for q in primes_in_w if q not in skip]
    m_slots = (u_hi - u_lo) // step + 1
    w_eff = 1
    phi_eff = 1
    for q in qs:
        w_eff *= q
        phi_eff *= (q - 1)
    if w_eff == 1:
        return m_slots
    full_waves, rem = divmod(m_slots, w_eff)
    cnt = full_waves * phi_eff
    base = u_lo + full_waves * w_eff * step
    for j in range(rem):
        u = base + j * step
        ok = True
        for q in qs:
            if eft_pulse(q, u):
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def exact_twin_admissible_pair_bound(u_lo: int, u_hi: int, step: int, lag_L: int, primes_in_w: List[int], chart: str) -> int:
    """Exact `#010/#013` lag-transposed pair upper bound using per-lag twin-admissible residue count
    mod `W_eff`: for each `Delta > lag_L`, `q | Delta => (q-1)` survivors else `(q-2)` survivors.
    100% SOUND for ANY wheel `W` whose prime factors are `<= b` (never undercounts!)."""
    if u_lo > u_hi:
        return 0
    m_slots = (u_hi - u_lo) // step + 1
    if m_slots <= lag_L + 1:
        return 0
    skip = {2} if chart == "C5" else {2, 3}
    qs = [q for q in primes_in_w if q not in skip]
    w_eff = 1
    for q in qs:
        w_eff *= q
    total_2x = 0
    for delta in range(lag_L + 1, m_slots):
        span = m_slots - delta
        surv_per_wave = 1
        for q in qs:
            surv_per_wave *= (q - 1) if eft_pulse(q, delta) else max(0, q - 2)
        if w_eff == 1:
            hit_ub = span
        else:
            full_w, rem = divmod(span, w_eff)
            hit_ub = full_w * surv_per_wave + min(rem, surv_per_wave)
        total_2x += 2 * hit_ub
    return total_2x


def run_part1a_growing_wheel(op_counts: Dict[str, int]) -> Dict[str, object]:
    p_tables = primorial_table(19)
    landmarks = [10_000, 30_030, 100_000, 510_510]
    rows = []
    controls_rejected = 0
    controls_total = 0
    soundness_violations = 0
    naive_screened_ytrim_underestimates = 0

    for N in landmarks:
        b = math.isqrt(N)
        primes_N = recursive_prime_wave_bank(N)
        op_counts["#171_RecursivePrimeWaveBank"] += 1
        towers = scan_shell_factor_towers(N, b, primes_N)
        u_lo_shell = N * N + 1
        u_hi_shell = N * N + 2 * N
        small_p = [p for p in primes_N if p <= b]

        for chart in ("C5", "C3"):
            step = chart_spacing_period(chart)  # 4 for C5, 6 for C3
            carrier_rows: List[Tuple[int, Tuple[int, ...], int, int]] = []
            for x in sorted(towers.keys()):
                if x % 2 == 0 or (chart == "C3" and x % 3 == 0):
                    continue
                tw, cof = towers[x]
                dp = exact_distinct_primes(tw, cof)
                if all(chart_accept_fn(chart, q) for q in dp):
                    om = exact_omega_mult(tw, cof)
                    carrier_rows.append((x, tw, cof, om))

            upper_primes = [p for p in primes_N if b < p <= N and chart_accept_fn(chart, p)]

            for lane in ("physical", "deleted", "double_even"):
                mult = 2 if lane == "double_even" else 1
                m2 = mult * mult
                fibers: Dict[int, List[Tuple[int, int]]] = {}
                m_start = 0
                for x, tw, cof, om in carrier_rows:
                    wx = 1 if lane == "physical" else (0 if om == 1 else 1) if lane == "deleted" else (2 if om % 2 == 0 else 0)
                    m_start += wx
                    if om > 1 and wx > 0:
                        fibers.setdefault(tw[0], []).append((x, wx))

                c_cur = m_start
                e_actual = 0
                e_flat = 0
                e_ytrim = 0
                e_w13_sound = 0
                e_dyn_sound = 0
                e_sqrt_sound = 0
                e_sqrt_naive_ytrim_OFF = 0

                for p in upper_primes:
                    hits = fibers.get(p, [])
                    a_p = sum(wx for _, wx in hits)
                    if a_p == 0:
                        continue
                    c_prev = c_cur
                    c_cur = max(0, c_prev - a_p)
                    w2 = live_weight_2_60(m_start, c_prev, c_cur)

                    # Exact cofactor window I_p = [u_lo, u_hi] on ODD parent chart residue (`step = 4` C5, `6` C3)
                    u_min = (u_lo_shell + p - 1) // p
                    u_max = u_hi_shell // p
                    while u_min <= u_max and not ((p * u_min) % step == 1):
                        u_min += 1
                    while u_max >= u_min and not ((p * u_max) % step == 1):
                        u_max -= 1
                    m_slots = ((u_max - u_min) // step + 1) if u_min <= u_max else 0
                    op_counts["#010_GridCoord_and_#013_WaveShear"] += 1

                    # Actual open pairs (lag > 4 in chart steps)
                    actual_open_2x = 0
                    for i in range(len(hits)):
                        xi, wi = hits[i]
                        for j in range(i + 1, len(hits)):
                            xj, wj = hits[j]
                            if xj - xi > 4 * p * step:
                                actual_open_2x += 2 * wi * wj

                    flat_2x = m2 * (2 * m_slots * max(0, m_slots - 5)) if m_slots > 5 else 0
                    ytrim_raw_2x = m2 * (max(0, m_slots - 5) * max(0, m_slots - 4)) if m_slots > 5 else 0

                    # Sound W = 13# wheel upper bound: `min(ytrim_raw, m_w * (m_w - 1))` (NEVER applies -5 after screening!)
                    w13_primes = [q for q in (2, 3, 5, 7, 11, 13) if q <= b]
                    m_w13 = exact_wheel_coprime_count(u_min, u_max, step, w13_primes, chart)
                    w13_sound_2x = min(ytrim_raw_2x, m2 * m_w13 * max(0, m_w13 - 1))

                    # NEW v3.70: Growing wheel W(b) = 19# (monotonic >= 13#) + exact twin-admissible lag bound!
                    chosen_primes = [q for q in (2, 3, 5, 7, 11, 13, 17, 19) if q <= b]
                    m_dyn = exact_wheel_coprime_count(u_min, u_max, step, chosen_primes, chart)
                    dyn_pair_2x = m2 * m_dyn * max(0, m_dyn - 1)
                    if 5 < m_slots <= 260:
                        dyn_twin_2x = m2 * exact_twin_admissible_pair_bound(u_min, u_max, step, 4, chosen_primes, chart)
                        dyn_sound_2x = min(ytrim_raw_2x, dyn_pair_2x, dyn_twin_2x)
                    else:
                        dyn_sound_2x = min(ytrim_raw_2x, dyn_pair_2x)

                    # Exact sqrt(N)-screened cofactor slots: SOUND `m_scr*(m_scr-1)` vs UNSOUND naive `(m_scr-5)*(m_scr-4)`!
                    scr_u = 0
                    if m_slots > 0:
                        for j in range(m_slots):
                            u = u_min + j * step
                            ok_u = True
                            for q in small_p:
                                op_counts["#016_bPulse"] += 1
                                if eft_pulse(q, u):
                                    ok_u = False
                                    break
                            if ok_u:
                                scr_u += 1
                    scr_sound_2x = min(ytrim_raw_2x, m2 * scr_u * max(0, scr_u - 1))
                    scr_naive_ytrim_2x = m2 * (max(0, scr_u - 5) * max(0, scr_u - 4)) if scr_u > 5 else 0

                    # Per-column soundness check (must NEVER violate `actual_open_2x <= bound`!)
                    if actual_open_2x > w13_sound_2x or actual_open_2x > dyn_sound_2x or actual_open_2x > scr_sound_2x:
                        soundness_violations += 1
                    if lane == "physical" and actual_open_2x > scr_naive_ytrim_2x:
                        naive_screened_ytrim_underestimates += 1

                    e_actual += p * actual_open_2x * w2
                    e_flat += p * flat_2x * w2
                    e_ytrim += p * ytrim_raw_2x * w2
                    e_w13_sound += p * w13_sound_2x * w2
                    e_dyn_sound += p * dyn_sound_2x * w2
                    e_sqrt_sound += p * scr_sound_2x * w2
                    e_sqrt_naive_ytrim_OFF += p * scr_naive_ytrim_2x * w2

                scale = float(SCALE_ONE)
                rec = {
                    "N": N,
                    "chart": chart,
                    "lane": lane,
                    "m_start": m_start,
                    "c_end": c_cur,
                    "e_actual": round(e_actual / scale, 6),
                    "e_flat": round(e_flat / scale, 6),
                    "e_ytrim": round(e_ytrim / scale, 6),
                    "e_w13_sound": round(e_w13_sound / scale, 6),
                    "e_dyn_19p_sound": round(e_dyn_sound / scale, 6),
                    "e_sqrt_sound": round(e_sqrt_sound / scale, 6),
                    "e_sqrt_naive_ytrim_UNSOUND": round(e_sqrt_naive_ytrim_OFF / scale, 6),
                }
                if lane == "physical":
                    rec["dyn_vs_flat_gain"] = round(rec["e_flat"] / max(1e-9, rec["e_dyn_19p_sound"]), 2)
                    rec["dyn_vs_w13_gain"] = round(rec["e_w13_sound"] / max(1e-9, rec["e_dyn_19p_sound"]), 3)
                    rec["sqrt_sound_vs_actual_ratio"] = round(rec["e_sqrt_sound"] / max(1e-9, rec["e_actual"]), 2)
                else:
                    controls_total += 1
                    # Zero-prime controls telescope to c_end == 0 AND inflate energy >> physical!
                    if c_cur == 0 and rec["e_actual"] > 0.8 and rec["e_dyn_19p_sound"] >= rec["e_actual"]:
                        controls_rejected += 1
                rows.append(rec)

    return {
        "rows": rows,
        "controls_rejected": controls_rejected,
        "controls_total": controls_total,
        "soundness_violations": soundness_violations,
        "naive_screened_ytrim_underestimates_guardrail": naive_screened_ytrim_underestimates,
    }


def run_part1b_annulus_moment_geometry(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Measure zero-factorization thin-annulus lattice-area ratio `C1 / M`, `2M - C1 - Q_pow`,
    and Level-2 exactness `8M - 5C1 + 2C2 - 3 Q_pow == 3 pi` on `N in [30..120]` + landmarks."""
    sample_ns = list(range(30, 121)) + [12_766, 100_000, 510_510]
    dense_pos = 0
    dense_total = 0
    max_c1_over_m_sqrt = 0.0
    min_l1_over_m_sqrt = 1.0
    landmark_rows = []
    controls_zero_fp = True

    for N in sample_ns:
        b = math.isqrt(N)
        primes_N = recursive_prime_wave_bank(N)
        towers = scan_shell_factor_towers(N, b, primes_N)
        for chart in ("C5", "C3"):
            rows_shell = []
            for x in sorted(towers.keys()):
                if x % 2 == 0 or (chart == "C3" and x % 3 == 0):
                    continue
                tw, cof = towers[x]
                dp = exact_distinct_primes(tw, cof)
                r = full_cells_on_chart(chart, dp)
                if r == 0:
                    continue
                om = exact_omega_mult(tw, cof)
                rows_shell.append({
                    "x": x,
                    "r": r,
                    "omega_mult": om,
                    "is_prime": (om == 1),
                })

            op_counts["#024_x2AbsorberAmp_and_SpeciesTower"] += len(rows_shell)
            M = len(rows_shell)
            C1 = sum(r["r"] for r in rows_shell)
            C2 = sum(r["r"] * (r["r"] - 1) // 2 for r in rows_shell)
            q_pow = sum(1 for r in rows_shell if r["r"] == 1 and not r["is_prime"])
            pi_c = sum(1 for r in rows_shell if r["is_prime"])
            l1 = 2 * M - C1 - q_pow
            l2_div3 = (8 * M - 5 * C1 + 2 * C2 - 3 * q_pow) // 3
            assert (8 * M - 5 * C1 + 2 * C2 - 3 * q_pow) == 3 * pi_c, (
                f"Level 2 exactness failed at N={N} {chart}: {l2_div3} != {pi_c}"
            )

            # Zero-prime controls: deleted & double_even MUST give <= 0!
            del_rows = [r for r in rows_shell if not r["is_prime"]]
            M_d = len(del_rows)
            C1_d = sum(r["r"] for r in del_rows)
            C2_d = sum(r["r"] * (r["r"] - 1) // 2 for r in del_rows)
            q_d = sum(1 for r in del_rows if r["r"] == 1)
            l1_d = 2 * M_d - C1_d - q_d
            l2_d = (8 * M_d - 5 * C1_d + 2 * C2_d - 3 * q_d) // 3
            if l1_d > 0 or l2_d > 0:
                controls_zero_fp = False

            even_rows = [r for r in rows_shell if r["omega_mult"] % 2 == 0]
            M_e = 2 * len(even_rows)
            C1_e = 2 * sum(r["r"] for r in even_rows)
            C2_e = 2 * sum(r["r"] * (r["r"] - 1) // 2 for r in even_rows)
            q_e = 2 * sum(1 for r in even_rows if r["r"] == 1)
            l1_e = 2 * M_e - C1_e - q_e
            l2_e = (8 * M_e - 5 * C1_e + 2 * C2_e - 3 * q_e) // 3
            if l1_e > 0 or l2_e > 0:
                controls_zero_fp = False

            ratio_c1_m = C1 / M if M > 0 else 0.0
            ratio_l1_m = l1 / M if M > 0 else 0.0
            if N <= 120:
                dense_total += 1
                if l1 > 0:
                    dense_pos += 1
                max_c1_over_m_sqrt = max(max_c1_over_m_sqrt, ratio_c1_m)
                min_l1_over_m_sqrt = min(min_l1_over_m_sqrt, ratio_l1_m)
            else:
                landmark_rows.append({
                    "N": N,
                    "chart": chart,
                    "M": M,
                    "C1": C1,
                    "C2": C2,
                    "q_pow": q_pow,
                    "pi_chart": pi_c,
                    "l1": l1,
                    "l2_exact_div3": l2_div3,
                    "C1_over_M": round(ratio_c1_m, 5),
                    "L1_over_M": round(ratio_l1_m, 5),
                    "headroom_2M_minus_C1": 2 * M - C1,
                    "ctrl_deleted_l1": l1_d,
                    "ctrl_deleted_l2": l2_d,
                    "ctrl_double_even_l1": l1_e,
                    "ctrl_double_even_l2": l2_e,
                })

    return {
        "dense_N_30_120_pos": dense_pos,
        "dense_N_30_120_total": dense_total,
        "max_C1_over_M_dense": round(max_c1_over_m_sqrt, 5),
        "min_L1_over_M_dense": round(min_l1_over_m_sqrt, 5),
        "controls_zero_fp": controls_zero_fp,
        "landmarks": landmark_rows,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#010_GridCoord_and_#013_WaveShear": 0,
        "#016_bPulse": 0,
        "#024_x2AbsorberAmp_and_SpeciesTower": 0,
        "#171_RecursivePrimeWaveBank": 0,
    }
    part1a = run_part1a_growing_wheel(op_counts)
    part1b = run_part1b_annulus_moment_geometry(op_counts)

    core = {
        "probe": "v370_probe1_legendre_twoscale_lag_and_annulus_tower",
        "part1a_growing_wheel_openband": part1a,
        "part1b_annulus_moment_geometry": part1b,
        "native_operator_receipts": op_counts,
        "all_checks_ok": (
            part1a["controls_rejected"] == part1a["controls_total"]
            and part1a["soundness_violations"] == 0
            and part1a["naive_screened_ytrim_underestimates_guardrail"] > 0
            and part1b["dense_N_30_120_pos"] == part1b["dense_N_30_120_total"]
            and part1b["controls_zero_fp"]
        ),
    }
    core["deterministic_sha256"] = hashlib.sha256(
        json.dumps(core, sort_keys=True, separators=(",", ":")).encode("ascii")
    ).hexdigest()

    out_path = LAB_DIR / "receipt_probe1_legendre_v370.json"
    out_path.write_text(json.dumps(core, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PROBE1_OK={core['all_checks_ok']} sound_viol={part1a['soundness_violations']} guard_naive_under={part1a['naive_screened_ytrim_underestimates_guardrail']} ctrls={part1a['controls_rejected']}/{part1a['controls_total']} dense1B={part1b['dense_N_30_120_pos']}/{part1b['dense_N_30_120_total']} sha={core['deterministic_sha256'][:16]}")
    for r in part1a["rows"]:
        if r["lane"] == "physical" and r["N"] in (100_000, 510_510):
            print("  1A:", r)
    for r in part1b["landmarks"]:
        print("  1B:", r["N"], r["chart"], "C1/M=", r["C1_over_M"], "L1/M=", r["L1_over_M"], "L2==pi:", r["l2_exact_div3"] == r["pi_chart"])


if __name__ == "__main__":
    main()
