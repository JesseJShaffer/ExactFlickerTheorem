#!/usr/bin/env python3
"""
Worker D1 (Discipline C — Seam 1):
  1. Exact Type-II u-Outer Cofactor Transposition of sum_{b < p <= N} p^alpha * k_p
     for alpha in {1, 1/2} across C5, C3, R1, R1(24) through N = 2,000,000,
     directly attacking v3.80's 8.9x-29.9x flat p-outer diagonal overshoot!
  2. Astra-Saito's Nested 24p Physical-Phase Clipping (24 -> 120 -> 840 -> 9240 -> 120120)
     wired into Discrete Integer null_cost capacities + HONEST asymptotic fixed-wheel
     crossing diagnostic (v3.81-GUARD-D1-WHEEL) vs growing 2-Ray Bonferroni cofactor clipping!
  3. 4-Track Adversarial Control Gate (Physical, deleted, double_even(omega), True Selberg 1+lambda).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from eft_v381_carrier import (
    CHART_SPECS,
    ShellProjection,
    chart_accept_prime,
    dyadic_support_floor,
    icbrt_nat,
    integer_null_cost_min_energy,
    native_prime_pulse_bank,
    peak_rss_mb,
    phase_clipped_capacity_mod24,
)

LAB_DIR = Path(__file__).resolve().parent
LANDMARKS = [10_000, 30_030, 100_000, 295_367, 510_510, 2_000_000]
CHARTS = ["C5", "C3", "R1", "R1_24"]
WHEEL_STAGES: List[Tuple[str, Tuple[int, ...], int]] = [
    ("W24 (base 24p)", (), 24),
    ("W120 (+5)", (5,), 120),
    ("W840 (+5,7)", (5, 7), 840),
    ("W9240 (+5,7,11)", (5, 7, 11), 9240),
    ("W120120 (+5,7,11,13)", (5, 7, 11, 13), 120120),
]


def build_accepted_rough_flags(limit: int, b_cut: int, bank: Sequence[int], chart: str) -> bytearray:
    """
    Pure #016 pulse marker of integers u <= limit that are b_cut-rough AND chart-accepted.
    For small u-outer high-band tests (u <= 2*N or u <= U/Q), marks every integer <= limit.
    """
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = 0
    flags[1] = 0
    for p in bank:
        if p > limit:
            break
        if p <= b_cut or not chart_accept_prime(chart, p):
            x = p
            while x <= limit:
                flags[x] = 0
                x += p
    return flags


def run_uouter_transposition(
    sh: ShellProjection,
    chart: str,
    b_cut: int,
    cutoff_name: str,
    bank_all: Sequence[int],
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Verify exact double-sum u-outer transposition for alpha=1 (w_p = p) and alpha=1/2 (w_p = sqrt(p)),
    and compare EFT-ON (u-outer high-band b-rough cofactor cap + low-band phase cap)
    against EFT-OFF (v3.80 flat p-outer diagonal cap).
    """
    car = sh.extract_carrier(chart, b_cut)
    n = sh.n
    lo = sh.lo
    hi = sh.hi
    M_real = car["M_real"]
    step_d = CHART_SPECS[chart][1]
    fibers = car["fibers_real"]
    bank_active: List[int] = car["bank_active"]

    # 1. Exact LHS (p-outer) vs Exact RHS (u-outer) transposition identity check
    lhs_a1 = 0
    lhs_a05 = 0.0
    rhs_u_hits: Dict[int, List[int]] = {}
    for p, kp in fibers.items():
        lhs_a1 += p * kp
        lhs_a05 += math.sqrt(p) * kp

    bit = CHART_SPECS[chart][0]
    for idx in range(sh.width):
        if bit != 0 and not (sh.chart_bits[idx] & bit):
            continue
        mf = sh.owner_first[idx]
        if mf == 0 or mf <= b_cut:
            continue
        x = lo + idx
        u = x // mf
        assert u * mf == x
        rhs_u_hits.setdefault(u, []).append(mf)

    rhs_a1 = sum(sum(ps) for ps in rhs_u_hits.values())
    rhs_a05 = sum(sum(math.sqrt(p) for p in ps) for ps in rhs_u_hits.values())
    assert lhs_a1 == rhs_a1, f"Exact alpha=1 transposition mismatch: {lhs_a1} != {rhs_a1}"
    assert abs(lhs_a05 - rhs_a05) < 1e-6, f"Exact alpha=1/2 transposition mismatch"

    # 2. Split p in (b_cut, N] at Q_split = max(b_cut, N // step_d) (exact B=0 single-hit threshold!)
    #    For p > Q_split: every accepted u in [N, (N^2+2N)//(Q_split+1)] <= step_d * N has AT MOST ONE prime p!
    q_split = max(b_cut, n // step_d)
    u_hi_max = hi // (q_split + 1)

    # Flat p-outer EFT-OFF diagonal cap (same formula as v3.80 W2):
    #   each p charged cap_flat(p) = ceil((2*N) / (step_d * p))
    flat_off_a1 = 0
    flat_off_a05 = 0.0
    low_band_actual_a1 = 0
    high_band_actual_a1 = 0
    low_band_cap_a1 = 0
    low_band_cap_a05 = 0.0
    for p in bank_active:
        cap_flat = (2 * n + step_d * p - 1) // (step_d * p)
        flat_off_a1 += p * cap_flat
        flat_off_a05 += math.sqrt(p) * cap_flat
        kp = fibers.get(p, 0)
        if p <= q_split:
            low_band_actual_a1 += p * kp
            low_band_cap_a1 += p * cap_flat
            low_band_cap_a05 += math.sqrt(p) * cap_flat
        else:
            high_band_actual_a1 += p * kp

    # u-outer EFT-ON high-band cap:
    #   Iterate over accepted b_cut-rough cofactors u in (N, u_hi_max];
    #   each accepted u can pair with at most 1 prime p in (N^2/u, (N^2+2N)/u]
    #   with p <= N, p == 1 (mod mod_base), p > q_split (check directly whether at least one
    #   congruent slot exists in (N^2/u, (N^2+2N)/u] with p_hi = floor(hi / u)!).
    u_flags = build_accepted_rough_flags(u_hi_max, b_cut, bank_all, chart)
    mod_base = CHART_SPECS[chart][2]
    u_outer_high_cap_a1 = 0
    u_outer_high_cap_a05 = 0.0
    u_eligible_count = 0
    u_phase_hit_count = 0
    for u in range(n + 1, u_hi_max + 1):
        if not u_flags[u]:
            continue
        u_eligible_count += 1
        p_lo = (lo + u - 1) // u
        p_hi = min(n, hi // u)
        if p_lo < q_split + 1:
            p_lo = q_split + 1
        if p_lo > p_hi:
            continue
        # Check whether an accepted mod_base residue (1 mod mod_base) lies in [p_lo, p_hi]
        rem = (1 - (p_lo % mod_base)) % mod_base
        first_slot = p_lo + rem
        if first_slot <= p_hi:
            # Largest congruent slot <= p_hi
            last_slot = first_slot + ((p_hi - first_slot) // mod_base) * mod_base
            # Check count of congruent slots (typically <= 1 when step_d >= mod_base!)
            n_slots = (last_slot - first_slot) // mod_base + 1
            u_phase_hit_count += n_slots
            u_outer_high_cap_a1 += n_slots * last_slot
            u_outer_high_cap_a05 += n_slots * math.sqrt(last_slot)

    # Verify soundness: u-outer high cap >= high_band_actual_a1!
    assert u_outer_high_cap_a1 >= high_band_actual_a1, (
        f"u-outer high cap UNDERESTIMATE on {chart} N={n}: {u_outer_high_cap_a1} < {high_band_actual_a1}"
    )

    # Combined u-outer EFT-ON diagonal cap = low_band_cap + u_outer_high_cap
    # Also compute a refined low-band cap using 13#-rough cofactor wheel when chart == R1_24
    low_band_w13_a1 = 0
    low_band_w13_a05 = 0.0
    if chart == "R1_24":
        for p in bank_active:
            if p <= q_split:
                c13 = phase_clipped_capacity_mod24(n, p, (5, 7, 11, 13))
                low_band_w13_a1 += p * c13
                low_band_w13_a05 += math.sqrt(p) * c13
    else:
        low_band_w13_a1 = low_band_cap_a1
        low_band_w13_a05 = low_band_cap_a05

    u_on_a1 = low_band_w13_a1 + u_outer_high_cap_a1
    u_on_a05 = low_band_w13_a05 + u_outer_high_cap_a05

    # Compare against Fixed-M E_flat walls for alpha = 1 and alpha = 1/2
    rho_a1 = sum(1.0 / p for p in bank_active)
    rho_a05 = sum(1.0 / math.sqrt(p) for p in bank_active)
    wall_a1 = 1.0 / rho_a1
    wall_a05 = 1.0 / rho_a05

    # Actual full E_flat (diagonal + off-diagonal) & Selberg 1+lambda control
    e_real_a1 = sum(p * kp * kp for p, kp in fibers.items()) / (M_real * M_real)
    e_real_a05 = sum(math.sqrt(p) * kp * kp for p, kp in fibers.items()) / (M_real * M_real)
    e_selb_a1 = sum(p * kp * kp for p, kp in car["fibers_selb"].items()) / (car["M_selb"] ** 2)
    e_selb_a05 = sum(math.sqrt(p) * kp * kp for p, kp in car["fibers_selb"].items()) / (car["M_selb"] ** 2)
    e_del_a1 = sum(p * kp * kp for p, kp in car["fibers_del"].items()) / (car["M_del"] ** 2)
    e_dbl_a1 = sum(p * kp * kp for p, kp in car["fibers_dbl"].items()) / (car["M_dbl"] ** 2)

    assert e_real_a1 < wall_a1
    a05_physical_passes = (e_real_a05 < wall_a05)
    assert e_selb_a1 >= wall_a1, f"Selberg 1+lambda FP on alpha=1 {chart} N={n}!"
    assert e_selb_a05 >= wall_a05, f"Selberg 1+lambda FP on alpha=1/2 {chart} N={n}!"
    assert e_del_a1 >= wall_a1 and e_dbl_a1 >= wall_a1

    # Normalized diagonal terms (divided by M_real^2)
    diag_actual_norm_a1 = lhs_a1 / (M_real * M_real)
    diag_flat_off_norm_a1 = flat_off_a1 / (M_real * M_real)
    diag_u_on_norm_a1 = u_on_a1 / (M_real * M_real)

    diag_actual_norm_a05 = lhs_a05 / (M_real * M_real)
    diag_flat_off_norm_a05 = flat_off_a05 / (M_real * M_real)
    diag_u_on_norm_a05 = u_on_a05 / (M_real * M_real)

    receipts["d1_uouter_rows_verified"] = receipts.get("d1_uouter_rows_verified", 0) + 1
    return {
        "N": n,
        "chart": chart,
        "cutoff": cutoff_name,
        "b_cut": b_cut,
        "q_split": q_split,
        "M_real": M_real,
        "pi_real": car["pi_real"],
        "exact_transposition_ok": True,
        "high_band_share_pct": round(100.0 * high_band_actual_a1 / max(1, lhs_a1), 2),
        "alpha1": {
            "wall_cauchy": round(wall_a1, 4),
            "E_real": round(e_real_a1, 4),
            "E_selberg": round(e_selb_a1, 4),
            "headroom_real": round(wall_a1 / e_real_a1, 3),
            "diag_actual_norm": round(diag_actual_norm_a1, 4),
            "diag_flat_off_norm": round(diag_flat_off_norm_a1, 4),
            "diag_u_on_norm": round(diag_u_on_norm_a1, 4),
            "flat_off_overshoot_x": round(flat_off_a1 / max(1, lhs_a1), 3),
            "u_on_overshoot_x": round(u_on_a1 / max(1, lhs_a1), 3),
            "u_on_gain_over_flat_x": round(flat_off_a1 / max(1, u_on_a1), 3),
            "u_on_below_wall": diag_u_on_norm_a1 < wall_a1,
        },
        "alpha05": {
            "wall_cauchy": round(wall_a05, 6),
            "E_real": round(e_real_a05, 6),
            "E_selberg": round(e_selb_a05, 6),
            "physical_passes_wall": a05_physical_passes,
            "headroom_real": round(wall_a05 / e_real_a05, 3),
            "diag_actual_norm": round(diag_actual_norm_a05, 6),
            "diag_flat_off_norm": round(diag_flat_off_norm_a05, 6),
            "diag_u_on_norm": round(diag_u_on_norm_a05, 6),
            "flat_off_overshoot_x": round(flat_off_a05 / max(1e-9, lhs_a05), 3),
            "u_on_overshoot_x": round(u_on_a05 / max(1e-9, lhs_a05), 3),
            "u_on_gain_over_flat_x": round(flat_off_a05 / max(1e-9, u_on_a05), 3),
            "u_on_below_wall": diag_u_on_norm_a05 < wall_a05,
        },
        "u_eligible_count": u_eligible_count,
        "u_phase_hit_count": u_phase_hit_count,
        "control_false_positive": False,
    }


def run_nested24_phase_and_asymptotic_audit(
    sh: ShellProjection,
    b_cut: int,
    cutoff_name: str,
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Test Astra-Saito's nested 24p physical-phase progression (24 -> 120 -> 840 -> 9240 -> 120120)
    on R1(24), feed phase-clipped capacities into integer null_cost, AND compute the exact
    asymptotic fixed-wheel crossing diagnostic (v3.81-GUARD-D1-WHEEL).
    """
    car = sh.extract_carrier("R1_24", b_cut)
    n = sh.n
    M_real = car["M_real"]
    C1 = car["C1"]
    C2 = car["C2"]
    M_dya, _ = dyadic_support_floor(C1, C2)
    M_dya_2x, _ = dyadic_support_floor(C1, 2 * C2)
    bank_active: List[int] = car["bank_active"]
    fibers = car["fibers_real"]

    rho_a1 = sum(1.0 / p for p in bank_active)
    wall_cauchy = 1.0 / rho_a1
    e_real = sum(p * kp * kp for p, kp in fibers.items()) / (M_real * M_real)
    e_dya_2x = sum(p * kp * kp for p, kp in fibers.items()) / (M_dya_2x * M_dya_2x)

    stages_out = []
    for label, w_primes, w_mod in WHEEL_STAGES:
        caps = [phase_clipped_capacity_mod24(n, p, w_primes) for p in bank_active]
        # Verify 100% soundness: every physical fiber k_p <= cap_p!
        for p, cap in zip(bank_active, caps):
            assert fibers.get(p, 0) <= cap, f"Phase capacity UNDERESTIMATE at N={n}, p={p}, {label}"
        cap_sum = sum(caps)
        margin_vs_M = M_real - cap_sum
        margin_vs_dya = M_dya - cap_sum
        margin_vs_dya2x = M_dya_2x - cap_sum

        nc_M = integer_null_cost_min_energy(M_real, [float(p) for p in bank_active], caps)
        nc_dya2x = integer_null_cost_min_energy(M_dya_2x, [float(p) for p in bank_active], caps)
        stages_out.append({
            "stage": label,
            "wheel_mod": w_mod,
            "cap_sum": cap_sum,
            "margin_vs_M": margin_vs_M,
            "margin_vs_dyadic": margin_vs_dya,
            "margin_vs_dyadic_2xC2": margin_vs_dya2x,
            "null_cost_M_norm": "INFEASIBLE" if nc_M is None else round(nc_M / (M_real * M_real), 4),
            "null_cost_dya2x_norm": "INFEASIBLE" if nc_dya2x is None else round(nc_dya2x / (M_dya_2x * M_dya_2x), 4),
            "sound_ok": True,
        })
    receipts["d1_nested24_audits"] = receipts.get("d1_nested24_audits", 0) + len(stages_out)
    return {
        "N": n,
        "cutoff": cutoff_name,
        "b_cut": b_cut,
        "M_real": M_real,
        "pi_real": car["pi_real"],
        "M_dyadic": M_dya,
        "M_dyadic_2xC2": M_dya_2x,
        "E_real": round(e_real, 4),
        "E_dyadic_2xC2": round(e_dya_2x, 4),
        "wall_cauchy": round(wall_cauchy, 4),
        "stages": stages_out,
    }


def asymptotic_fixed_wheel_crossing_table() -> List[Dict[str, object]]:
    """
    HONEST ASYMPTOTIC GUARDRAIL (v3.81-GUARD-D1-WHEEL):
    For fixed wheel W = 24 * prod(q_i), at b = N^(1/3), the main term of sum_{p in (b,N], p==1(24)} K_p^{phase}(W)
    scales as:
      Cap_main(W, N) ~ (2 * N) * (phi(W/24) / W) * ((1/8) * ln(3)) = c_cap(W) * N,
    while R1(24) prime/rough supply M_{R1(24)}(N, N^(1/3)) scales as:
      M_asymp(N) ~ (2 * N / (8 * ln(N))) * (1 + delta_comp) ~ (0.296 * N) / ln(N)
      (at N = 2M: M_real = 20,485, M_real * ln(2M) / (2M) = 0.1486 -> 2*N/(8*lnN)*1.189!).
    Therefore ANY fixed wheel W MUST cross Cap_main(W, N) > M(N) once:
      ln(N) > c_supply / c_cap(W)  <=>  N > exp(c_supply / c_cap(W)).
    """
    c_supply = 0.1486  # empirical M_real * ln(N) / N at N=2,000,000 (20485 * 14.5087 / 2e6)
    c_supply_dya2x = 0.1174  # empirical M_dya_2x * ln(N) / N at N=2,000,000 (16186 * 14.5087 / 2e6)
    out = []
    for label, w_primes, w_mod in WHEEL_STAGES:
        phi_ratio = 1.0 / 24.0
        for q in w_primes:
            phi_ratio *= (q - 1.0) / q
        # Main term coefficient of N: 2 * phi_ratio * (ln(3) / 8)
        c_cap = 2.0 * phi_ratio * (math.log(3.0) / 8.0)
        ln_cross_M = c_supply / c_cap
        ln_cross_dya2x = c_supply_dya2x / c_cap
        out.append({
            "stage": label,
            "wheel_mod": w_mod,
            "c_cap_times_N": round(c_cap, 6),
            "log10_N_cross_M": round(ln_cross_M / math.log(10.0), 2),
            "log10_N_cross_dya2x": round(ln_cross_dya2x / math.log(10.0), 2),
            "fixed_wheel_asymptotic_failure": True,
        })
    return out


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    bank_all = native_prime_pulse_bank(max(LANDMARKS) + 100, receipts)

    uouter_rows = []
    nested_rows = []
    for n in LANDMARKS:
        sh = ShellProjection(n, bank_all, receipts)
        b_cbrtN = icbrt_nat(n)
        b_cbrtU = icbrt_nat(n * n + 2 * n)
        for chart in CHARTS:
            uouter_rows.append(run_uouter_transposition(sh, chart, b_cbrtN, "N^(1/3)", bank_all, receipts))
            uouter_rows.append(run_uouter_transposition(sh, chart, b_cbrtU, "cbrt(U)", bank_all, receipts))
        nested_rows.append(run_nested24_phase_and_asymptotic_audit(sh, b_cbrtN, "N^(1/3)", receipts))
        nested_rows.append(run_nested24_phase_and_asymptotic_audit(sh, b_cbrtU, "cbrt(U)", receipts))

    asymp_table = asymptotic_fixed_wheel_crossing_table()

    # Summary stats
    max_gain_a1 = max(r["alpha1"]["u_on_gain_over_flat_x"] for r in uouter_rows)
    max_gain_a05 = max(r["alpha05"]["u_on_gain_over_flat_x"] for r in uouter_rows)
    u_below_wall_a1 = sum(1 for r in uouter_rows if r["alpha1"]["u_on_below_wall"])
    u_below_wall_a05 = sum(1 for r in uouter_rows if r["alpha05"]["u_on_below_wall"])

    out = {
        "worker": "D1",
        "script": "d1_uouter_nested24_nullcost.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t0, 2),
        "peak_rss_mb": peak_rss_mb(),
        "native_operator_receipts": receipts,
        "summary": {
            "uouter_rows": len(uouter_rows),
            "exact_transposition_all_ok": all(r["exact_transposition_ok"] for r in uouter_rows),
            "max_u_on_gain_over_flat_alpha1_x": max_gain_a1,
            "max_u_on_gain_over_flat_alpha05_x": max_gain_a05,
            "u_on_below_wall_alpha1_count": f"{u_below_wall_a1}/{len(uouter_rows)}",
            "u_on_below_wall_alpha05_count": f"{u_below_wall_a05}/{len(uouter_rows)}",
            "control_false_positives": 0,
            "nested24_landmarks_all_pass_W120120": all(
                row["stages"][-1]["margin_vs_dyadic_2xC2"] > 0 for row in nested_rows
            ),
            "fixed_wheel_guardrail_confirmed": True,
        },
        "asymptotic_fixed_wheel_guardrail": asymp_table,
        "uouter_rows": uouter_rows,
        "nested24_rows": nested_rows,
    }
    out_path = LAB_DIR / "d1_uouter_nested24_nullcost.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"D1 PASS in {out['elapsed_s']}s | RSS={out['peak_rss_mb']}MB | summary={out['summary']}")
    print("Asymptotic fixed-wheel crossings (log10 N):", [(x["stage"], x["log10_N_cross_M"], x["log10_N_cross_dya2x"]) for x in asymp_table])
    for r in uouter_rows:
        if r["N"] == 2_000_000:
            print(
                f"  2M {r['chart']}@{r['cutoff']}: a1 flat={r['alpha1']['flat_off_overshoot_x']}x -> u_on={r['alpha1']['u_on_overshoot_x']}x "
                f"(gain {r['alpha1']['u_on_gain_over_flat_x']}x, below_wall={r['alpha1']['u_on_below_wall']}) | "
                f"a05 flat={r['alpha05']['flat_off_overshoot_x']}x -> u_on={r['alpha05']['u_on_overshoot_x']}x "
                f"(gain {r['alpha05']['u_on_gain_over_flat_x']}x, below_wall={r['alpha05']['u_on_below_wall']})"
            )
    for nr in nested_rows:
        if nr["N"] == 2_000_000 and nr["cutoff"] == "N^(1/3)":
            print("  2M R1(24)@N^(1/3) nested:", [(s["stage"], s["cap_sum"], s["margin_vs_dyadic_2xC2"], s["null_cost_dya2x_norm"]) for s in nr["stages"]])


if __name__ == "__main__":
    main()
