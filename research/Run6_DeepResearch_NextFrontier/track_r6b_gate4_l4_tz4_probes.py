#!/usr/bin/env python3
"""
Track R6-B Next-Frontier Probes (`Run6_DeepResearch_NextFrontier`):
  - R6-B1: Twin Gate 4 `G4-A` + `G4-B` Explicit Constant Calibration from `GRH61a` `1/42`
           across Korial-3 Mod-210 classes (`q in {13, 19, 31, 47, 71, 101}`).
  - R6-B2: Dyadic Legendre One-Sided `L^4` Scaled to `2 S_0 = 10,000` (`n <= 10^8`)
           via Segmented Pure Integer-Division Pulses + Explicit `zeta`-Zero 4-Point Decomposition.
  - R6-B3: Pure Discrete Non-Circular Lower Bound Test on `T_{z4}` `H_1 = |T_{z4}| - S_1`
           and `H_1 + (2/3) E_pairs` via `G2.53` `kappa_+`, `G2.63` `mixedTriprimeCap`,
           and Anchored `P_n#` Wave-0 / Wave-Tail Bisection (`R6-GUARD-L1`).

Compliance (`NFF-LAW-1` - `NFF-LAW-6`):
  - Pure integer-division pulses (`b_pulse_z`, `first_multiple_ge`, `pure_divmod`),
  - Square Cutoff `q <= floor(sqrt(U))` only (zero CubeShell proxies),
  - Full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`,
  - Anchored prefix/tail bisection, signed mirror borrow `b = [r_x > r_E]`,
  - Zero forbidden tokens (verified by built-in AST + source self-audit).
"""

from __future__ import annotations

import ast
import cmath
import json
import math
import re
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Pure Integer-Division Primitives & Coordinate Grid (`#010` / `#013`)
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: 1 iff v | m else 0 (`bPulseZ`)."""
    return (m // v) - ((m - 1) // v)


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    """Exact integer-division Euclidean quotient and remainder (d >= 1)."""
    q = a // d
    r = a - d * q
    return q, r


def pure_gcd(a: int, b: int) -> int:
    """Euclidean greatest common divisor via pure integer division."""
    x = abs(a)
    y = abs(b)
    while y != 0:
        _, r = pure_divmod(x, y)
        x, y = y, r
    return x


def pure_mod_inv(a: int, m: int) -> int:
    """Extended Euclidean modular inverse via pure integer division (no 3-arg pow)."""
    t, new_t = 0, 1
    r, new_r = m, a - m * (a // m)
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    if r != 1:
        raise ValueError(f"Non-invertible {a} mod {m}")
    return t if t >= 0 else t + m


def first_multiple_ge(a: int, q: int) -> int:
    """Smallest multiple of q >= a via integer division only."""
    return q * ((a + q - 1) // q)


def verify_grid_coord_and_shear(n_val: int, anchor_a: int, d_mod: int) -> Tuple[int, int, int, int]:
    """
    Full `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness`:
    `A * t_wave + r_slot = n_val = d * u_cof + rem`.
    """
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    return t_wave, r_slot, u_cof, rem


def verify_signed_mirror_borrow(e_val: int, x_val: int, d_val: int) -> Tuple[int, int, int]:
    """Exact signed mirror borrow `b = [r_x > r_E]` -> `(q_E - q_x - b, r_E - r_x + d*b)`."""
    q_e, r_e = pure_divmod(e_val, d_val)
    q_x, r_x = pure_divmod(x_val, d_val)
    borrow = 1 if r_x > r_e else 0
    q_m = q_e - q_x - borrow
    r_m = r_e - r_x + d_val * borrow
    assert (q_m, r_m) == pure_divmod(e_val - x_val, d_val)
    return q_m, r_m, borrow


def pure_pulse_primes_and_lpf_up_to(u_bound: int) -> Tuple[List[int], List[int]]:
    """
    Square-Cutoff pure integer-division prime & LPF generator up to `u_bound` (`q <= isqrt(u_bound)`).
    """
    lpf = [0] * (u_bound + 1)
    sqrt_u = math.isqrt(u_bound)
    small_primes: List[int] = []
    for n in range(2, sqrt_u + 1):
        is_p = True
        for p in small_primes:
            if p * p > n:
                break
            if b_pulse_z(p, n) == 1:
                is_p = False
                break
        if is_p:
            small_primes.append(n)
            lpf[n] = n
            start = n * n
            for m in range(start, u_bound + 1, n):
                if lpf[m] == 0:
                    lpf[m] = n
    primes: List[int] = []
    for n in range(2, u_bound + 1):
        if lpf[n] == 0:
            lpf[n] = n
        if lpf[n] == n:
            primes.append(n)
    return primes, lpf


def pure_pulse_small_primes(sqrt_bound: int) -> List[int]:
    """Generate primes <= `sqrt_bound` solely via `b_pulse_z`."""
    primes: List[int] = []
    for n in range(2, sqrt_bound + 1):
        is_p = True
        for p in primes:
            if p * p > n:
                break
            if b_pulse_z(p, n) == 1:
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


# ---------------------------------------------------------------------------
# Discrete Quadratic Character chi_{-D} (pure integer arithmetic)
# ---------------------------------------------------------------------------


def legendre_mod_odd_prime(a: int, d_prime: int) -> int:
    """Euler criterion `(a / d_prime) in {-1, 0, 1}` using pure `pure_divmod`."""
    _, r = pure_divmod(a, d_prime)
    if r == 0:
        return 0
    exp = (d_prime - 1) // 2
    res = 1
    base = r
    while exp > 0:
        if exp & 1:
            _, res = pure_divmod(res * base, d_prime)
        _, base = pure_divmod(base * base, d_prime)
        exp >>= 1
    return 1 if res == 1 else -1


def build_quad_char_table(d_odd_prime: int) -> List[int]:
    """Table of `chi_{-D}(r) = (r / D)` for `D = 3 mod 4` prime (`r in [0, D-1]`)."""
    assert d_odd_prime % 4 == 3
    return [legendre_mod_odd_prime(r, d_odd_prime) for r in range(d_odd_prime)]


def eval_quad_char(tbl: List[int], d_odd_prime: int, n: int) -> int:
    _, r = pure_divmod(n, d_odd_prime)
    return tbl[r]


def mod210_twin_admissible() -> List[int]:
    """Exact 15 classes in `mod210TwinAdmissible` (`Gate4Mod210InertSmallFrechetBridge`)."""
    res = [
        r for r in range(210)
        if pure_gcd(r, 210) == 1 and pure_gcd(r + 2, 210) == 1
    ]
    assert len(res) == 15
    return res


# ---------------------------------------------------------------------------
# Probe R6-B1: Twin Gate 4 G4-A + G4-B Explicit Constant Calibration
# ---------------------------------------------------------------------------


def _dh_width(c1: float, c2: float, delta_abs: float, eps: float, log_4q: float) -> float:
    if eps <= 0.0:
        return delta_abs
    if eps >= c2:
        return 0.0
    return min(delta_abs, (c1 * math.log(c2 / eps)) / log_4q)


def run_r6_b1() -> Dict[str, object]:
    """
    R6-B1:
      1) Evaluate Korial-3 Mod-210 15-class `S_mm`, `InertSmall_lo + InertSmall_hi`,
         `J_both`, and `SplitSmall` across `q in {13, 19, 31, 47, 71, 101}` (`hi = q^3 - 3 <= 1,030,298`).
      2) Calibrate exact Heath-Brown (1983) / Selberg upper-bound sieve constants for `G4-B`
         (`2 * log(3/2) ~ 0.81093 < 1`, finite-`q` Mertens sum `2 * sum_{q<=p<=sqrt(hi+2)} 1/p`,
         and Buchstab prime-cofactor integral `2 * log(2)/(1+log(2)) ~ 0.81877`).
      3) Calibrate exact `GRH61a` `1/42` repulsion & Brun-Titchmarsh thresholds required for `G4-A`
         to clear `R5-GUARD-T3`.
    """
    q_list = [13, 19, 31, 47, 71, 101]
    u_max = 101 ** 3 + 5
    primes_all, lpf = pure_pulse_primes_and_lpf_up_to(u_max)
    adm210 = mod210_twin_admissible()
    adm_set = set(adm210)

    char_23 = build_quad_char_table(23)
    char_163 = build_quad_char_table(163)

    grid_checks = 0
    borrow_checks = 0

    def eval_g4b_shell(q_cut: int, hi_cap: int, d_disc: int, mode: str) -> Dict[str, object]:
        nonlocal grid_checks, borrow_checks
        lo = q_cut * q_cut
        hi = min(hi_cap, q_cut ** 3 - 3)
        sqrt_hi2 = math.isqrt(hi + 2)
        tbl = char_163 if d_disc == 163 else char_23

        def chi_eff(n: int) -> int:
            if mode == "real_D":
                return eval_quad_char(tbl, d_disc, n)
            p1 = lpf[n]
            if p1 == n:
                if q_cut <= p1 <= sqrt_hi2:
                    return -1
                return 1 if mode == "adversarial_above_sqrt" else eval_quad_char(tbl, d_disc, p1)
            p2 = n // p1
            c1 = -1 if q_cut <= p1 <= sqrt_hi2 else (1 if mode == "adversarial_above_sqrt" else eval_quad_char(tbl, d_disc, p1))
            c2 = -1 if q_cut <= p2 <= sqrt_hi2 else (1 if mode == "adversarial_above_sqrt" else eval_quad_char(tbl, d_disc, p2))
            return c1 * c2

        # Exact finite-q Mertens sum on [q_cut, sqrt_hi2]
        mertens_inert_band = sum(1.0 / p for p in primes_all if q_cut <= p <= sqrt_hi2)
        # Finite-q Buchstab prime-cofactor integral prediction: sum_{p in [q, sqrt]} 1 / (p * log(hi / p)) / (omega(3)/log q)
        log_q = math.log(q_cut)
        omega_3 = (1.0 + math.log(2.0)) / 3.0
        buchstab_pred_arm = sum(
            (1.0 / p) * (log_q / (omega_3 * math.log(hi / p)))
            for p in primes_all
            if q_cut <= p <= sqrt_hi2
        )

        # Scan Korial-3 [lo, hi] via full (t_wave, r_slot) Mod-210 carrier
        t_start = lo // 210
        t_end = hi // 210
        cls_s_mm = defaultdict(int)
        cls_j_both = defaultdict(int)
        cls_inert_lo = defaultdict(int)
        cls_inert_hi = defaultdict(int)
        cls_split_lo = defaultdict(int)
        cls_split_hi = defaultdict(int)
        cls_twins = defaultdict(int)
        inert_pven_owners: Counter = Counter()

        for t_wave in range(t_start, t_end + 1):
            base = 210 * t_wave
            for r_slot in adm210:
                n = base + r_slot
                if n < lo or n > hi:
                    continue
                # q-roughness on (n, n + 2) via Square-Cutoff LPF
                if lpf[n] < q_cut or lpf[n + 2] < q_cut:
                    continue
                if chi_eff(n) != -1 or chi_eff(n + 2) != -1:
                    continue

                # Sample full GridCoord & signed mirror borrow verification
                if grid_checks < 500:
                    tw, rs, _, _ = verify_grid_coord_and_shear(n, 210, q_cut)
                    assert tw == t_wave and rs == r_slot
                    grid_checks += 1
                if borrow_checks < 500:
                    verify_signed_mirror_borrow(hi + 2, n, 210)
                    borrow_checks += 1

                # R15.2 Squarefree check
                p_lo = lpf[n]
                p_hi = lpf[n + 2]
                comp_lo = p_lo < n
                comp_hi = p_hi < (n + 2)
                if comp_lo:
                    assert (n // p_lo) != p_lo
                if comp_hi:
                    assert ((n + 2) // p_hi) != p_hi

                cls_s_mm[r_slot] += 1
                if not comp_lo and not comp_hi:
                    cls_twins[r_slot] += 1
                if comp_lo and comp_hi:
                    cls_j_both[r_slot] += 1
                if comp_lo:
                    if chi_eff(p_lo) == -1:
                        cls_inert_lo[r_slot] += 1
                        inert_pven_owners[p_lo] += 1
                    else:
                        cls_split_lo[r_slot] += 1
                if comp_hi:
                    if chi_eff(p_hi) == -1:
                        cls_inert_hi[r_slot] += 1
                        inert_pven_owners[p_hi] += 1
                    else:
                        cls_split_hi[r_slot] += 1

        tot_s_mm = sum(cls_s_mm.values())
        tot_j_both = sum(cls_j_both.values())
        tot_inert_lo = sum(cls_inert_lo.values())
        tot_inert_hi = sum(cls_inert_hi.values())
        tot_split_lo = sum(cls_split_lo.values())
        tot_split_hi = sum(cls_split_hi.values())
        tot_twins = sum(cls_twins.values())

        if tot_split_lo == 0 and tot_split_hi == 0:
            assert tot_twins + tot_inert_lo + tot_inert_hi == tot_s_mm + tot_j_both

        cls_ratios: List[Tuple[float, int]] = []
        passing = 0
        for c210 in adm210:
            lhs = cls_inert_lo[c210] + cls_inert_hi[c210]
            rhs = cls_s_mm[c210] + cls_j_both[c210]
            if lhs < rhs:
                passing += 1
            if rhs > 0:
                cls_ratios.append((lhs / rhs, c210))
        cls_ratios_sorted = sorted(cls_ratios)
        med_rat = cls_ratios_sorted[len(cls_ratios_sorted) // 2][0] if cls_ratios_sorted else None

        # Check R15.1 pigeonhole witness
        max_cls_card = max(cls_s_mm.values(), default=0)
        assert tot_s_mm <= 15 * max_cls_card

        inert_sum = tot_inert_lo + tot_inert_hi
        emp_over_smm = inert_sum / max(1, tot_s_mm)
        emp_over_rhs = inert_sum / max(1, tot_s_mm + tot_j_both)
        hb_two_log_3_2 = 2.0 * math.log(1.5)

        return {
            "q": q_cut,
            "lo": lo,
            "hi": hi,
            "sqrt_hi2": sqrt_hi2,
            "D": d_disc,
            "mode": mode,
            "S_mm": tot_s_mm,
            "TwinWinners": tot_twins,
            "J_both": tot_j_both,
            "SplitSmall_sum": tot_split_lo + tot_split_hi,
            "InertSmall_lo": tot_inert_lo,
            "InertSmall_hi": tot_inert_hi,
            "InertSmall_sum": inert_sum,
            "S_mm_plus_J_both": tot_s_mm + tot_j_both,
            "InertSmall_over_S_mm": round(emp_over_smm, 6),
            "InertSmall_over_S_mm_plus_Jboth": round(emp_over_rhs, 6),
            "finite_q_2x_mertens_sum": round(2.0 * mertens_inert_band, 6),
            "asymptotic_2_log_3_2": round(hb_two_log_3_2, 6),
            "finite_q_2x_buchstab_pred": round(2.0 * buchstab_pred_arm, 6),
            "clears_2_log_3_2_cap": emp_over_smm <= hb_two_log_3_2,
            "distinct_inert_pven_owners": len(inert_pven_owners),
            "classes_passing_15": passing,
            "min_cls_ratio": round(cls_ratios_sorted[0][0], 6) if cls_ratios_sorted else None,
            "median_cls_ratio": round(med_rat, 6) if med_rat is not None else None,
            "max_cls_ratio": round(cls_ratios_sorted[-1][0], 6) if cls_ratios_sorted else None,
            "worst_c210_class": cls_ratios_sorted[-1][1] if cls_ratios_sorted else None,
            "pigeonhole_max_S_c": max_cls_card,
        }

    g4b_rows: List[Dict[str, object]] = []
    # Natural SplitSmall=0 D=163 witness at q=13, hi=2194
    g4b_rows.append(eval_g4b_shell(13, 2194, 163, "real_D"))
    for q_cut in q_list:
        g4b_rows.append(eval_g4b_shell(q_cut, q_cut ** 3 - 3, 23, "real_D"))
        g4b_rows.append(eval_g4b_shell(q_cut, q_cut ** 3 - 3, 23, "inert_below_sqrt_real_above"))
    # Adversarial above-sqrt guard at q=13 and q=31
    for q_adv in (13, 31):
        g4b_rows.append(eval_g4b_shell(q_adv, q_adv ** 3 - 3, 23, "adversarial_above_sqrt"))

    # Part 1B: GRH61a (1/42 vs dhContractDistinct 1/43) Repulsion & G4-A Threshold Calibration
    c1_old, c2_old, d_old = 1.0 / 1040.0, 1.0 / (2.0 * 10**16), 1.0 / 45.0
    c1_new, c2_new, d_new = 1.0 / 258.0, 1.0 / 800.0, 1.0 / 43.0
    c_tight_42 = 1.0 / 42.0
    c_page = 1.0 / 385.0

    # Crossover where r_DH > r_Page = 1 / (18732 * log(4Q))
    eps_cross_old = c2_old * math.exp(-(1.0 / 18732.0) / c1_old)
    eps_cross_new = c2_new * math.exp(-(1.0 / 18732.0) / c1_new)
    # Saturation eps where (1/258) * log((1/800)/eps) / log(4Q) hits 1/43 (i.e. 1/800 * exp(-258/43 * log(4Q)))
    # In tight GRH61a (1/42), saturation occurs at (1/129)/L * log((1/400)/(eps_L)) = 1/42 => eps_L = (1/400)*exp(-(129/42)*L)

    g4a_threshold_rows: List[Dict[str, object]] = []
    for log10_q in (6, 12, 24):
        log4q = math.log(4.0) + log10_q * math.log(10.0)
        for eps in (1e-3, 1e-4, 1e-6, 1e-10, 1e-18, 1e-40):
            w_old = _dh_width(c1_old, c2_old, d_old, eps, log4q)
            w_new = _dh_width(c1_new, c2_new, d_new, eps, log4q)
            w_42 = min(c_tight_42, (1.0 / 129.0) * math.log(max(1.0, (1.0 / 400.0) / eps)) / log4q)
            # For X = Q^k and Y = sqrt(X) = Q^(k/2):
            # Siegel suppression on Y: 1 - Y^{beta_1 - 1} = 1 - exp(-eps * (k/2) * log Q / log(4Q))
            # Repelled-zero damping on Y: Y^{-w_42} = exp(-w_42 * (k/2) * log Q)
            # Required k_crit so Y^{-w_42} < eps * 0.01 (beating Siegel residual by 100x):
            k_req_new = (2.0 * math.log(100.0 / eps)) / (w_new * (log10_q * math.log(10.0))) if w_new > 0 else float("inf")
            k_req_42 = (2.0 * math.log(100.0 / eps)) / (w_42 * (log10_q * math.log(10.0))) if w_42 > 0 else float("inf")
            k_req_old = (2.0 * math.log(100.0 / eps)) / (w_old * (log10_q * math.log(10.0))) if w_old > 0 else float("inf")

            # At k = 12 (X = Q^12, Y = Q^6):
            log_q_only = log10_q * math.log(10.0)
            y_pow_siegel_k12 = 1.0 - math.exp(-eps * (6.0 * log_q_only) / log4q)
            y_damp_42_k12 = math.exp(-w_42 * 6.0 * log_q_only)
            x_damp_42_k12 = math.exp(-w_42 * 12.0 * log_q_only)
            g4a_threshold_rows.append(
                {
                    "log10_Q": log10_q,
                    "eps": eps,
                    "dhWidth_uncond": w_old,
                    "dhWidth_GRH61a_1_43": w_new,
                    "dhWidth_tight_1_42": w_42,
                    "k_req_Y_damp_lt_eps_100_old": round(k_req_old, 3) if math.isfinite(k_req_old) else None,
                    "k_req_Y_damp_lt_eps_100_1_43": round(k_req_new, 3),
                    "k_req_Y_damp_lt_eps_100_1_42": round(k_req_42, 3),
                    "k12_siegel_residual_1_sub_Y_beta1": round(y_pow_siegel_k12, 8),
                    "k12_Y_damp_42": y_damp_42_k12,
                    "k12_X_damp_42": x_damp_42_k12,
                    "k12_repulsion_beats_siegel": y_damp_42_k12 < y_pow_siegel_k12,
                }
            )

    # Exact Brun-Titchmarsh constant C_BT calibration for G4-B:
    # Under G4-A (positive prime mass above sqrt(hi+2) -> chi_1(r) unbiased 1/2 split, 1/2 inert):
    # Arm InertSmall <= C_BT * (1/2) * Buchstab_arm(|S_mm|) where Buchstab_arm ~ (log 2)/(1 + log 2) = 0.40938
    # (or Mertens arm ~ log(3/2) = 0.405465).
    # So total InertSmall <= C_BT * 0.40938 * |S_mm|. Clearing |S_mm| + J_both requires C_BT < (1 + J_both/|S_mm|) / 0.40938.
    buchstab_arm_asymp = math.log(2.0) / (1.0 + math.log(2.0))
    c_bt_threshold_no_jboth = 1.0 / buchstab_arm_asymp  # ~ 2.4427 (> 2.0!)
    # Compare against Mertens 2*log(3/2) = 0.81093 (which corresponds to C_BT = 2.0 on log(3/2)!)
    c_bt_threshold_mertens = 1.0 / math.log(1.5)  # ~ 2.4663 (> 2.0!)

    inert_rows = [r for r in g4b_rows if r["mode"] == "inert_below_sqrt_real_above"]
    assert all(r["classes_passing_15"] == 15 for r in inert_rows if r["q"] >= 19)
    assert all(r["clears_2_log_3_2_cap"] for r in inert_rows)

    return {
        "ok": True,
        "grid_coord_and_shear_checks": grid_checks,
        "signed_mirror_borrow_checks": borrow_checks,
        "g4b_korial3_mod210_rows": g4b_rows,
        "g4b_constants_summary": {
            "asymptotic_2_log_3_2": 2.0 * math.log(1.5),
            "asymptotic_2_buchstab_cofactor_ratio": 2.0 * buchstab_arm_asymp,
            "c_bt_critical_buchstab_without_jboth": round(c_bt_threshold_no_jboth, 5),
            "c_bt_critical_mertens_without_jboth": round(c_bt_threshold_mertens, 5),
            "max_inert_over_smm_inert_below_sqrt": max(r["InertSmall_over_S_mm"] for r in inert_rows),
            "max_inert_over_rhs_inert_below_sqrt": max(r["InertSmall_over_S_mm_plus_Jboth"] for r in inert_rows),
            "all_q_ge_19_inert_below_sqrt_15_of_15_classes_pass": all(
                r["classes_passing_15"] == 15 for r in inert_rows if r["q"] >= 19
            ),
            "classes_passing_by_q_inert_below_sqrt": {
                str(r["q"]): r["classes_passing_15"] for r in inert_rows
            },
        },
        "g4a_grh61a_repulsion_calibration": {
            "c_Page": c_page,
            "c_GRH61a_1_42": c_tight_42,
            "repulsion_gain_vs_Page": c_tight_42 / c_page,
            "eps_crossover_beats_rPage_old": eps_cross_old,
            "eps_crossover_beats_rPage_GRH61a": eps_cross_new,
            "threshold_rows": g4a_threshold_rows,
        },
    }


# ---------------------------------------------------------------------------
# Probe R6-B2: Dyadic Legendre One-Sided L^4 to 2 S_0 = 10,000 (n <= 10^8)
#              + Explicit Zeta-Zero 4-Point Decomposition
# ---------------------------------------------------------------------------


def _odd_power_cap_lean(s: int) -> float:
    """Exact replica of `HemisphereZeroDensityToLegendreBridge.oddPowerCap S` (`line 69`)."""
    hi = (s + 1) * (s + 1) - 1
    log2_hi = hi.bit_length() - 1
    log_sp1 = math.log(s + 1)
    return sum((2.0 / e) * log_sp1 for e in range(3, log2_hi + 1, 2))


def _log_gamma(z: complex) -> complex:
    acc = 1.0 + 0.0j
    for k in range(10):
        acc *= z + k
    w = z + 10.0
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    coeffs = [1.0 / 12.0, -1.0 / 360.0, 1.0 / 1260.0, -1.0 / 1680.0, 1.0 / 1188.0, -691.0 / 360360.0, 1.0 / 156.0]
    ser = 0.0 + 0.0j
    p = inv_w
    for c in coeffs:
        ser += c * p
        p *= inv_w2
    return (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2.0 * math.pi) + ser - cmath.log(acc)


def _riemann_theta(t: float) -> float:
    return _log_gamma(0.25 + 0.5j * t).imag - 0.5 * t * math.log(math.pi)


def _zeta_em(s: complex, n_cut: int = 200) -> complex:
    total = 0.0 + 0.0j
    for n in range(1, n_cut):
        total += cmath.exp(-s * math.log(n))
    ln_n = math.log(n_cut)
    n_s = cmath.exp(-s * ln_n)
    total += cmath.exp((1.0 - s) * ln_n) / (s - 1.0) + 0.5 * n_s
    b2k = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0, -691.0 / 2730.0, 7.0 / 6.0]
    inv_n2 = 1.0 / (n_cut * n_cut)
    term_base = n_s / n_cut
    prod_s = s
    fact = 2.0
    for idx, b in enumerate(b2k):
        k = idx + 1
        if k > 1:
            prod_s *= (s + 2 * k - 3) * (s + 2 * k - 2)
            fact *= (2 * k - 1) * (2 * k)
        total += (b / fact) * prod_s * term_base
        term_base *= inv_n2
    return total


def _hardy_z(t: float) -> float:
    th = _riemann_theta(t)
    z = _zeta_em(0.5 + 1j * t, n_cut=200)
    return (cmath.exp(1j * th) * z).real


def compute_zeta_zeros(k_zeros: int) -> Tuple[List[float], str]:
    """Use `mpmath.zetazero` if installed, else 14-digit Hardy-Z bisection."""
    try:
        import mpmath  # type: ignore

        gammas = [float(mpmath.im(mpmath.zetazero(k))) for k in range(1, k_zeros + 1)]
        return gammas, "mpmath.zetazero"
    except ImportError:
        gammas: List[float] = []
        t = 13.5
        z_prev = _hardy_z(t)
        dt = 0.2
        while len(gammas) < k_zeros:
            t_next = t + dt
            z_next = _hardy_z(t_next)
            if z_prev * z_next <= 0.0:
                a, b = t, t_next
                za = z_prev
                for _ in range(48):
                    m = 0.5 * (a + b)
                    zm = _hardy_z(m)
                    if za * zm <= 0.0:
                        b = m
                    else:
                        a, za = m, zm
                gammas.append(0.5 * (a + b))
            t, z_prev = t_next, z_next
        # Verify against known gamma_1..gamma_3 to 1e-11
        assert abs(gammas[0] - 14.1347251417346938) < 1e-11
        assert abs(gammas[1] - 21.0220396387715550) < 1e-11
        assert abs(gammas[2] - 25.0108575801456888) < 1e-11
        return gammas, "pure_python_hardyZ_euler_maclaurin"


def fejer_mellin_exact(a: float, b: float, rho: complex) -> complex:
    """
    Exact closed-form `fejerMellinTransform a b rho = (a^{rho+1} - 2 M^{rho+1} + b^{rho+1}) / (D * rho * (rho + 1))`.
    """
    m_mid = 0.5 * (a + b)
    d_half = 0.5 * (b - a)
    rp1 = rho + 1.0
    num = cmath.exp(rp1 * math.log(a)) - 2.0 * cmath.exp(rp1 * math.log(m_mid)) + cmath.exp(rp1 * math.log(b))
    return num / (d_half * rho * rp1)


def run_r6_b2() -> Dict[str, object]:
    """
    R6-B2:
      1) Segmented pure-pulse sieve up to `S = 10,000` (`n <= 100,020,001`), evaluating Fejer & C^1 Hann
         one-sided normalized-deficit L^4, two-sided min-margin L^4, L^2, L^6, and anchored bisection
         across inclusive `[S_0, 2 S_0]` for `S_0 in {100, 500, 1000, 2500, 5000}`.
      2) Explicit `zeta`-zero 4-point decomposition (`K_zeros = 80`) into diagonal (`2 L^{2,2}`,
         Gaussian `3 V^2 - 6 sum |w|^4`) vs off-diagonal 4-point resonance clusters `(gamma_1..gamma_4)`.
    """
    s_min = 100
    s_max = 10000
    n_max = (s_max + 1) * (s_max + 1)
    small_primes = pure_pulse_small_primes(s_max + 5)

    # Pre-bucket prime powers p^k (k >= 2) into shell index S = isqrt(pk)
    prime_power_buckets: Dict[int, List[Tuple[int, float]]] = defaultdict(list)
    for p in small_primes:
        if p * p > n_max:
            break
        lp = math.log(p)
        pk = p * p
        while pk <= n_max:
            s_idx = math.isqrt(pk)
            if s_min <= s_idx <= s_max and pk > s_idx * s_idx:
                prime_power_buckets[s_idx].append((pk, lp))
            pk *= p

    d_fej: Dict[int, float] = {}
    d_han: Dict[int, float] = {}
    t_margin: Dict[int, float] = {}

    # Segmented pure-pulse marking in ~1M chunks; process shells cleanly per segment
    seg_target = 1_000_000
    s_cur = s_min
    while s_cur <= s_max:
        seg_lo = s_cur * s_cur + 1
        # Choose s_end so (s_end + 1)^2 - 1 - seg_lo ~ seg_target
        s_end = s_cur
        while s_end < s_max and ((s_end + 2) ** 2 - seg_lo) <= seg_target:
            s_end += 1
        seg_hi = (s_end + 1) ** 2 - 1
        slen = seg_hi - seg_lo + 1
        seg = bytearray(slen)
        for p in small_primes:
            p2 = p * p
            if p2 > seg_hi:
                break
            start = p2 if p2 >= seg_lo else first_multiple_ge(seg_lo, p)
            off = start - seg_lo
            cnt = (slen - 1 - off) // p + 1
            seg[off :: p] = b"\x01" * cnt

        for s in range(s_cur, s_end + 1):
            a = s * s
            b = (s + 1) * (s + 1)
            mid = a + s + 0.5
            half_w = s + 0.5
            pi_over_hw = math.pi / half_w
            acc_f = 0.0
            acc_h = 0.0

            rel_pos = (a + 1) - seg_lo
            rel_end = b - seg_lo
            while rel_pos < rel_end:
                hit = seg.find(0, rel_pos, rel_end)
                if hit == -1:
                    break
                n_val = seg_lo + hit
                lp = math.log(n_val)
                diff = abs(n_val - mid)
                acc_f += (1.0 - diff / half_w) * lp
                acc_h += 0.5 * (1.0 + math.cos(pi_over_hw * (n_val - mid))) * lp
                rel_pos = hit + 1

            for pk, lp in prime_power_buckets.get(s, ()):
                diff = abs(pk - mid)
                acc_f += (1.0 - diff / half_w) * lp
                acc_h += 0.5 * (1.0 + math.cos(pi_over_hw * (pk - mid))) * lp

            d_fej[s] = acc_f - half_w
            d_han[s] = acc_h - half_w
            t_margin[s] = half_w - _odd_power_cap_lean(s)
            assert t_margin[s] > 0.0

        s_cur = s_end + 1

    dyadic_rows: List[Dict[str, object]] = []
    for s0 in (100, 500, 1000, 2500, 5000):
        s_end = 2 * s0
        s_mid = s0 + (s0 // 2)
        shells_inc = list(range(s0, s_end + 1))
        shells_h1 = list(range(s0, s_mid + 1))
        shells_h2 = list(range(s_mid + 1, s_end + 1))
        min_t = min(t_margin[s] for s in shells_inc)
        s0_log_s0 = s0 * math.log(s0)
        slack_cap = s0 ** (1.0 / 20.0)

        def _metrics(dmap: Dict[int, float]) -> Dict[str, object]:
            vals = [dmap[s] for s in shells_inc]
            n_sh = len(shells_inc)
            l2_mean = sum(v * v for v in vals) / n_sh
            l4_mean = sum(v ** 4 for v in vals) / n_sh
            kurt = l4_mean / max(1e-30, l2_mean ** 2)
            l2_norm_local = sum((dmap[s] / t_margin[s]) ** 2 for s in shells_inc)
            l4_2sided_min_t = sum(v ** 4 for v in vals) / (min_t ** 4)
            l4_2sided_local = sum((dmap[s] / t_margin[s]) ** 4 for s in shells_inc)
            l4_one_sided = sum((max(0.0, -dmap[s]) / t_margin[s]) ** 4 for s in shells_inc)
            l6_one_sided = sum((max(0.0, -dmap[s]) / t_margin[s]) ** 6 for s in shells_inc)
            l4_h1_one = sum((max(0.0, -dmap[s]) / t_margin[s]) ** 4 for s in shells_h1)
            l4_h2_one = sum((max(0.0, -dmap[s]) / t_margin[s]) ** 4 for s in shells_h2)
            n_exc_emp = sum(1 for s in shells_inc if abs(dmap[s]) >= t_margin[s])
            max_def_ratio = max(max(0.0, -dmap[s]) / t_margin[s] for s in shells_inc)
            return {
                "mean_L2_over_SlogS": l2_mean / s0_log_s0,
                "kurtosis_L4_over_L2sq": kurt,
                "N_exc_empirical": n_exc_emp,
                "L2_local_sum": l2_norm_local,
                "two_sided_minT_L4": l4_2sided_min_t,
                "two_sided_local_L4": l4_2sided_local,
                "one_sided_deficit_L4": l4_one_sided,
                "one_sided_bisect_half1_L4": l4_h1_one,
                "one_sided_bisect_half2_L4": l4_h2_one,
                "one_sided_deficit_L6": l6_one_sided,
                "max_deficit_over_margin": max_def_ratio,
                "one_sided_L4_clears_1": l4_one_sided < 1.0,
                "two_sided_L4_clears_1": l4_2sided_min_t < 1.0,
                "L2_clears_S_1_20": l2_norm_local < slack_cap,
            }

        row_b2 = {
            "S0": s0,
            "inclusive_end": s_end,
            "num_shells": len(shells_inc),
            "min_margin_T": min_t,
            "ShellIndexSlack_S_1_20": slack_cap,
            "fejer": _metrics(d_fej),
            "hann": _metrics(d_han),
        }
        assert row_b2["fejer"]["one_sided_L4_clears_1"] and row_b2["hann"]["one_sided_L4_clears_1"]
        assert row_b2["fejer"]["two_sided_L4_clears_1"] and row_b2["hann"]["two_sided_L4_clears_1"]
        dyadic_rows.append(row_b2)

    # Part 2B: Explicit zeta-zero 4-point decomposition (K = 80 zeros)
    k_zeros = 80
    gammas, zero_src = compute_zeta_zeros(k_zeros)

    # Verify fejer_mellin_exact vs 200-step Simpson at S=100, gamma_1
    a_chk, b_chk = 10000.0, 10201.0
    m_chk, d_chk = 0.5 * (a_chk + b_chk), 0.5 * (b_chk - a_chk)
    rho_chk = 0.5 + 1j * gammas[0]
    w_ex = fejer_mellin_exact(a_chk, b_chk, rho_chk)
    h_step = (m_chk - a_chk) / 200.0
    w_simp = 0j
    for side, lo_s in ((0, a_chk), (1, m_chk)):
        acc_s = 0j
        for i in range(201):
            x = lo_s + i * h_step
            wt = 1 if (i == 0 or i == 200) else (4 if i % 2 == 1 else 2)
            ft = (x - a_chk) / d_chk if side == 0 else (b_chk - x) / d_chk
            acc_s += wt * ft * cmath.exp((rho_chk - 1.0) * math.log(x))
        w_simp += acc_s * (h_step / 3.0)
    assert abs(w_ex - w_simp) < 1e-10

    # Precompute signed zero frequencies for K_cluster = 60 (120 signed zeros -> 14,400 pairs)
    k_cl = 60
    signed_gammas: List[Tuple[int, float]] = []
    for idx in range(k_cl):
        signed_gammas.append((idx + 1, gammas[idx]))
        signed_gammas.append((-(idx + 1), -gammas[idx]))

    # Build all non-diagonal pairs (a, b) with idx_a != -idx_b
    # Group by pair_sum = g_a + g_b and filter to pairs where |(g1+g2)+(g3+g4)| <= 5.0 via sorted two-pointer!
    n_sg = len(signed_gammas)
    pairs_sorted: List[Tuple[float, int, int]] = []
    for i in range(n_sg):
        id_i, gi = signed_gammas[i]
        for j in range(n_sg):
            id_j, gj = signed_gammas[j]
            if id_i == -id_j:
                continue  # conjugate pair is part of diagonal 2 L^{2,2}!
            pairs_sorted.append((gi + gj, i, j))
    pairs_sorted.sort(key=lambda x: x[0])

    # Identify exact (2,2) cross-pairings inside the |s_ab + s_cd| <= 2.0 band using bisect
    import bisect

    m_pairs = len(pairs_sorted)
    p_sums = [x[0] for x in pairs_sorted]
    pair_lookup: Dict[Tuple[int, int], int] = {
        (pairs_sorted[idx][1], pairs_sorted[idx][2]): idx for idx in range(m_pairs)
    }
    # Map signed index k (0..2*k_cl-1) -> conjugate signed index k ^ 1
    band_05_ranges: List[Tuple[int, int, List[int]]] = []
    band_20_ranges: List[Tuple[int, int, List[int]]] = []
    cnt_le_05 = 0
    cnt_05_20 = 0

    for a_idx, (s_ab, i, j) in enumerate(pairs_sorted):
        lo05 = bisect.bisect_left(p_sums, -s_ab - 0.5)
        hi05 = bisect.bisect_right(p_sums, -s_ab + 0.5)
        lo20 = bisect.bisect_left(p_sums, -s_ab - 2.0)
        hi20 = bisect.bisect_right(p_sums, -s_ab + 2.0)

        # Conjugates of i, j (since signed_gammas stores +(k+1) at 2k and -(k+1) at 2k+1)
        ci, cj = i ^ 1, j ^ 1
        cross_idxs = set()
        for cp, cq in ((ci, cj), (cj, ci)):
            b_cross = pair_lookup.get((cp, cq))
            if b_cross is not None:
                cross_idxs.add(b_cross)

        ex05 = [b for b in cross_idxs if lo05 <= b < hi05]
        ex20 = [b for b in cross_idxs if lo20 <= b < hi20]
        cnt_le_05 += (hi05 - lo05) - len(ex05)
        cnt_05_20 += ((hi20 - lo20) - len(ex20)) - ((hi05 - lo05) - len(ex05))
        band_05_ranges.append((lo05, hi05, ex05))
        band_20_ranges.append((lo20, hi20, ex20))

    zero_decomp_rows: List[Dict[str, object]] = []
    for s0 in (100, 500, 1000, 2500):
        s_end = 2 * s0
        shells_inc = list(range(s0, s_end + 1))

        # Compute w_mat[s_rel][k] for K = 80
        w_mat_80: List[List[complex]] = []
        delta_z_80: List[float] = []
        delta_z_60: List[float] = []
        diag_2_l22_80 = 0.0
        gauss_paired_80 = 0.0
        diag_2_l22_60 = 0.0
        gauss_paired_60 = 0.0

        for s in shells_inc:
            a_f = float(s * s)
            b_f = float((s + 1) * (s + 1))
            t_m4 = t_margin[s] ** 4
            row_w = [fejer_mellin_exact(a_f, b_f, 0.5 + 1j * g) for g in gammas]
            w_mat_80.append(row_w)

            re_sum_80 = sum(w.real for w in row_w)
            dz80 = -2.0 * re_sum_80
            delta_z_80.append(dz80)
            v2_80 = 2.0 * sum(w.real * w.real + w.imag * w.imag for w in row_w)
            w4_sum_80 = sum((w.real * w.real + w.imag * w.imag) ** 2 for w in row_w)
            diag_2_l22_80 += (2.0 * (v2_80 ** 2)) / t_m4
            gauss_paired_80 += (3.0 * (v2_80 ** 2) - 6.0 * w4_sum_80) / t_m4

            row_w60 = row_w[:k_cl]
            re_sum_60 = sum(w.real for w in row_w60)
            delta_z_60.append(-2.0 * re_sum_60)
            v2_60 = 2.0 * sum(w.real * w.real + w.imag * w.imag for w in row_w60)
            w4_sum_60 = sum((w.real * w.real + w.imag * w.imag) ** 2 for w in row_w60)
            diag_2_l22_60 += (2.0 * (v2_60 ** 2)) / t_m4
            gauss_paired_60 += (3.0 * (v2_60 ** 2) - 6.0 * w4_sum_60) / t_m4

        exact_z80_l4 = sum((dz / t_margin[s]) ** 4 for s, dz in zip(shells_inc, delta_z_80))
        exact_z60_l4 = sum((dz / t_margin[s]) ** 4 for s, dz in zip(shells_inc, delta_z_60))
        exact_z80_one_sided_l4 = sum((max(0.0, -dz) / t_margin[s]) ** 4 for s, dz in zip(shells_inc, delta_z_80))
        prime_true_2sided_l4 = sum((d_fej[s] / t_margin[s]) ** 4 for s in shells_inc)
        prime_true_1sided_l4 = sum((max(0.0, -d_fej[s]) / t_margin[s]) ** 4 for s in shells_inc)
        residual_tail_l4 = sum(((d_fej[s] - dz) / t_margin[s]) ** 4 for s, dz in zip(shells_inc, delta_z_80))

        # Exact O(m_pairs) prefix-sum 4-point cluster decomposition at S0 in {100, 500, 1000} (for K_cl = 60)!
        cluster_le_05 = None
        cluster_05_20 = None
        cluster_gt_20 = None
        if s0 in (100, 500, 1000):
            tot_05 = 0.0
            tot_20 = 0.0
            n_sh = len(shells_inc)
            # Process per shell in O(m_pairs) per shell -> 1000 * 14,400 ~ 14M ops -> < 1.5s!
            for s_rel, s in enumerate(shells_inc):
                tm = t_margin[s]
                row_w = w_mat_80[s_rel]
                w_sg: List[complex] = []
                for idx_k in range(k_cl):
                    w = row_w[idx_k] / tm
                    w_sg.append(w)
                    w_sg.append(w.conjugate())

                # Prefix sums of pair products P[idx] = w_sg[i] * w_sg[j]
                p_vals: List[complex] = [0j] * m_pairs
                pref: List[complex] = [0j] * (m_pairs + 1)
                acc_p = 0j
                for idx_p, (_, i, j) in enumerate(pairs_sorted):
                    pv = w_sg[i] * w_sg[j]
                    p_vals[idx_p] = pv
                    acc_p += pv
                    pref[idx_p + 1] = acc_p

                sh_05 = 0.0
                sh_20 = 0.0
                for a_idx in range(m_pairs):
                    pa = p_vals[a_idx]
                    lo05, hi05, ex05 = band_05_ranges[a_idx]
                    s05 = pref[hi05] - pref[lo05]
                    for b_ex in ex05:
                        s05 -= p_vals[b_ex]
                    lo20, hi20, ex20 = band_20_ranges[a_idx]
                    s20 = pref[hi20] - pref[lo20]
                    for b_ex in ex20:
                        s20 -= p_vals[b_ex]
                    sh_05 += (pa * s05).real
                    sh_20 += (pa * (s20 - s05)).real
                tot_05 += sh_05
                tot_20 += sh_20

            cluster_le_05 = tot_05
            cluster_05_20 = tot_20 - 0.0
            cluster_gt_20 = exact_z60_l4 - gauss_paired_60 - cluster_le_05 - cluster_05_20

        zero_decomp_rows.append(
            {
                "S0": s0,
                "inclusive_end": s_end,
                "K_zeros": k_zeros,
                "gamma_max": gammas[-1],
                "fejer_cutoff_T_S0": 2.0 * (s0 + 1) ** 2 / (s0 + 0.5),
                "prime_true_2sided_local_L4": prime_true_2sided_l4,
                "prime_true_1sided_deficit_L4": prime_true_1sided_l4,
                "zeta80_2sided_local_L4": exact_z80_l4,
                "zeta80_1sided_deficit_L4": exact_z80_one_sided_l4,
                "zeta80_truncation_residual_L4": residual_tail_l4,
                "zeta80_diag_2L22": diag_2_l22_80,
                "zeta80_gaussian_paired_diag": gauss_paired_80,
                "zeta80_offdiag_4pt_vs_gauss": exact_z80_l4 - gauss_paired_80,
                "zeta80_offdiag_4pt_vs_2L22": exact_z80_l4 - diag_2_l22_80,
                "zeta60_2sided_local_L4": exact_z60_l4,
                "zeta60_gaussian_paired_diag": gauss_paired_60,
                "zeta60_diag_2L22": diag_2_l22_60,
                "zeta60_cluster_abs_sum_le_05_count": cnt_le_05,
                "zeta60_cluster_abs_sum_05_to_20_count": cnt_05_20,
                "zeta60_cluster_le_05_contrib": cluster_le_05,
                "zeta60_cluster_05_to_20_contrib": cluster_05_20,
                "zeta60_osc_tail_gt_20_contrib": cluster_gt_20,
            }
        )

    return {
        "ok": True,
        "s_max_verified": s_max,
        "n_max_verified": n_max,
        "zeta_zero_source": zero_src,
        "K_zeros": k_zeros,
        "first_3_gammas": gammas[:3],
        "gamma_80": gammas[-1],
        "dyadic_rows_up_to_10000": dyadic_rows,
        "zeta_4pt_decomposition_rows": zero_decomp_rows,
        "weakest_4pt_analytic_hypothesis": (
            "Since exact Gaussian paired diagonal `3 V^2 - 6 sum |w|^4` (and `2 L^{2,2}`) scales as "
            "`O((S log S)^2 / S^4 * S) = O((log S)^2 / S) -> 0` (already `< 0.005` by `S_0 = 500`), "
            "the weakest analytic 4-point hypothesis forcing dyadic `L^4 < 1` (and `L^4 < S^{1/20}` via "
            "`ShellIndexSlack`) past `RH-GUARD-24` and `R5-GUARD-L1-L4` is: RH (or GRH24 + fourth-moment zero "
            "density) PLUS a dyadic 4-point off-diagonal cluster bound `|sum_{S in [S_0, 2S_0]} O_4(S)| <= "
            "(1 - eps) S_0^4 - 3 sum V(S)^2` — specifically a GUE / Montgomery-style pair-plus-4-point "
            "resonance cap showing non-paired `|gamma_1 + gamma_2 + gamma_3 + gamma_4| <= 2` clusters contribute "
            "`o(S_0^3 (log S_0)^2)` (i.e., `o(1)` normalized by `T_margin^4`)."
        ),
    }


# ---------------------------------------------------------------------------
# Probe R6-B3: Pure Discrete Non-Circular Lower Bound Test on T_{z4} H_1 & E_pairs
# ---------------------------------------------------------------------------


def _rosser_iwaniec_F_upper(s: float) -> float:
    """Classical linear-sieve upper-bound function F(s) for 1 <= s <= 3: 2 e^gamma / s."""
    e_gamma = math.exp(0.5772156649015329)
    if s <= 1.0:
        return 2.0 * e_gamma
    if s <= 3.0:
        return 2.0 * e_gamma / s
    # For s > 3: 2 e^gamma / s + ... (for our range s <= 2.5, 2 e^gamma / s is exact!)
    return 2.0 * e_gamma / s


def _rosser_iwaniec_f_lower(s: float) -> float:
    """Classical linear-sieve lower-bound function f(s) for 2 <= s <= 4: 2 e^gamma log(s - 1) / s."""
    e_gamma = math.exp(0.5772156649015329)
    if s <= 2.0:
        return 0.0
    if s <= 4.0:
        return 2.0 * e_gamma * math.log(s - 1.0) / s
    return 1.0


def run_r6_b3() -> Dict[str, object]:
    """
    R6-B3: Pure discrete non-circular lower bound test on `T_{z4}` `H_1 = |T_{z4}| - S_1`
           and `H_1 + (2/3) E_pairs` under strict Square Cutoff `q <= S` across
           `S in {50, 100, 200, 500, 1000, 2000}`.
    """
    scales = [50, 100, 200, 500, 1000, 2000]
    s_max = max(scales)
    small_primes = pure_pulse_small_primes(s_max + 5)
    small_prime_set = set(small_primes)

    # Precompute small-prime array up to s_max for Regime-3 primality checks
    is_small_prime = bytearray(s_max + 5)
    for p in small_primes:
        if p < len(is_small_prime):
            is_small_prime[p] = 1

    rows: List[Dict[str, object]] = []
    for s in scales:
        a = s * s + 1
        b = (s + 1) * (s + 1) - 1
        length = b - a + 1  # == 2 * s
        assert length == 2 * s
        z4 = math.isqrt(s)

        # Pure-pulse Square-Cutoff LPF on [a, b] via q <= s
        lpf_arr = [0] * length
        for q in small_primes:
            if q > s:
                break
            off = first_multiple_ge(a, q) - a
            for idx in range(off, length, q):
                if lpf_arr[idx] == 0:
                    lpf_arr[idx] = q

        pi_shell = 0
        is_tz4 = bytearray(length)
        tz4_indices: List[int] = []
        for idx in range(length):
            lpf = lpf_arr[idx]
            if lpf == 0:
                pi_shell += 1
                is_tz4[idx] = 1
                tz4_indices.append(idx)
            elif lpf > z4:
                is_tz4[idx] = 1
                tz4_indices.append(idx)

        # Collect prime divisors in (z4, s]
        divs_gt_z4: Dict[int, List[int]] = {idx: [] for idx in tz4_indices}
        p_band_gt_z4 = [q for q in small_primes if z4 < q <= s]
        s1_by_q: Dict[int, int] = {}
        for q in p_band_gt_z4:
            off = first_multiple_ge(a, q) - a
            cnt_q = 0
            for idx in range(off, length, q):
                if is_tz4[idx]:
                    divs_gt_z4[idx].append(q)
                    cnt_q += 1
            s1_by_q[q] = cnt_q

        tz4_size = len(tz4_indices)
        s1 = sum(s1_by_q.values())
        h1 = tz4_size - s1
        k_hist = Counter()
        e_pairs = 0
        h2 = 0
        mixed_tri = 0
        distinct_tri = 0
        cofactor_counts: Counter = Counter()
        pair_hit_weights: Counter = Counter()

        for idx in tz4_indices:
            divs = divs_gt_z4[idx]
            k_cnt = len(divs)
            assert k_cnt <= 3
            k_hist[k_cnt] += 1
            e_pairs += (k_cnt * (k_cnt - 1)) // 2
            m_val = 1 - k_cnt
            h2 += m_val * m_val
            n_val = a + idx
            if k_cnt == 2:
                p, q = divs[0], divs[1]
                k_cof, rem = pure_divmod(n_val, p * q)
                assert rem == 0
                if k_cof == p or k_cof == q:
                    mixed_tri += 1
            elif k_cnt == 3:
                distinct_tri += 1
            for i in range(k_cnt):
                for j in range(i + 1, k_cnt):
                    p, q = divs[i], divs[j]
                    pair_hit_weights[(p, q)] += 1
                    k_cof, rem = pure_divmod(n_val, p * q)
                    assert rem == 0 and z4 < k_cof < (z4 + 1) ** 2 and is_small_prime[k_cof] == 1
                    cofactor_counts[k_cof] += 1

        quad_num = h2 + 2 * h1
        assert quad_num == 3 * h1 + 2 * e_pairs
        quad_floor_val = h1 + (2.0 / 3.0) * e_pairs
        quad_floor_int = (quad_num + 2) // 3 if quad_num >= 0 else -((-quad_num) // 3)
        assert quad_floor_int <= pi_shell

        # G2.63 mixedTriprimeCap & G2.53 kappa_+
        mix_cap_h1 = math.isqrt((s + 1) ** 2 // (z4 + 1))
        mix_cap_h1_primes = sum(1 for p in small_primes if z4 < p <= mix_cap_h1)
        assert mixed_tri <= mix_cap_h1_primes

        c_pos_cof = len(cofactor_counts)
        l_sum_cof = sum(v * v for v in cofactor_counts.values())
        kappa_plus_cof = (c_pos_cof * l_sum_cof) / (e_pairs * e_pairs) if e_pairs > 0 else 1.0
        c_g_primes = len(p_band_gt_z4)
        kappa_geom_cof = (c_g_primes * l_sum_cof) / (e_pairs * e_pairs) if e_pairs > 0 else 1.0

        c_pos_pairs = len(pair_hit_weights)
        l_sum_pairs = sum(v * v for v in pair_hit_weights.values())
        kappa_plus_pairs = (c_pos_pairs * l_sum_pairs) / (e_pairs * e_pairs) if e_pairs > 0 else 1.0
        # G2.53 non-circular Cauchy-Schwarz lower bound from active pair bank:
        cs_pairs_lb = c_pos_pairs / kappa_plus_pairs if e_pairs > 0 else 0.0

        # Anchored Wave-0 / Wave-tail P_n# bisection on J_S = [a, b] (length 2*S)
        # Choose largest primorial W in {30, 210, 2310} with W <= 2*S (and also record W = 30 for all S)
        primorials = [(30, 8, 5), (210, 48, 7), (2310, 480, 11)]
        anc_bisections: List[Dict[str, object]] = []
        for w_anc, phi_w, p_max_w in primorials:
            if w_anc > length:
                continue
            t_waves, r_tail = pure_divmod(length, w_anc)
            # Exact W-rough count on the Wave-tail [a + t_waves*W, b]
            tail_start_idx = t_waves * w_anc
            tail_w_rough = sum(
                1 for idx in range(tail_start_idx, length)
                if lpf_arr[idx] == 0 or lpf_arr[idx] > p_max_w
            )
            # Worst-case Wave-0/Wave-tail floor on remainder r_tail: max(0, r_tail - (w_anc - phi_w))
            tail_worst_lb = max(0, r_tail - (w_anc - phi_w))
            w_rough_exact = t_waves * phi_w + tail_w_rough
            w_rough_lb = t_waves * phi_w + tail_worst_lb
            assert w_rough_lb <= w_rough_exact
            # Residual primes in (p_max_w, z4]
            res_primes = [r for r in small_primes if p_max_w < r <= z4]
            # Exact Euler survival product for (p_max_w, z4]
            prod_res = 1.0
            for r in res_primes:
                prod_res *= (1.0 - 1.0 / r)
            # Linear sieve parameter u_res = log(length) / log(z4)
            u_sieve = math.log(length) / math.log(max(2, z4))
            f_ri_lb = _rosser_iwaniec_f_lower(u_sieve)
            # Rosser-Iwaniec non-circular lower bound on |T_{z4}|:
            # Using anchored W-rough density phi(W)/W * prod_res * f_ri_lb * length (or f_ri_lb * (phi(W)/W)*prod_res*length * e^gamma)
            e_gamma = math.exp(0.5772156649015329)
            tz4_ri_lb = length * (phi_w / w_anc) * prod_res * e_gamma * f_ri_lb
            anc_bisections.append(
                {
                    "W_primorial": w_anc,
                    "phi_W": phi_w,
                    "t_full_waves": t_waves,
                    "r_tail": r_tail,
                    "W_rough_exact": w_rough_exact,
                    "W_rough_anchored_lb": w_rough_lb,
                    "u_sieve_log2S_over_logz4": round(u_sieve, 5),
                    "f_rosser_iwaniec": round(f_ri_lb, 5),
                    "T_z4_ri_noncirc_lb": round(tz4_ri_lb, 3),
                }
            )

        # Buchstab Parity Barrier Diagnostic on H_1 vs H_1 + (2/3) E_pairs:
        # 1) Non-circular linear-sieve upper bound UB_S1 on S_1 = sum_{z4 < q <= S} |{n in T_{z4} : q | n}|:
        #    For each q in (z4, S], cofactor m in (S^2/q, (S+1)^2/q) has interval length L_q = 2S/q and z4-roughness.
        #    When L_q >= z4 (i.e. q <= 2S / z4), linear sieve upper bound for z4-rough count in L_q is:
        #    UB(q) = F(log(L_q) / log(z4)) * L_q * prod_{p <= z4}(1 - 1/p) * e^gamma
        #    When L_q < z4 (i.e. q > 2S / z4), L_q = 2S / q < z4 and Brun-Titchmarsh / Selberg at level z4 gives
        #    F(1) * L_q * V(z4) * e^gamma (or trivial <= ceil(L_q) capped at 2 * L_q * V(z4) * e^gamma).
        e_gamma = math.exp(0.5772156649015329)
        v_z4 = 1.0
        for p in small_primes:
            if p <= z4:
                v_z4 *= (1.0 - 1.0 / p)
        ub_s1_selberg = 0.0
        for q in p_band_gt_z4:
            l_q = (2.0 * s) / q
            s_q = math.log(max(1.01, l_q)) / math.log(max(2, z4))
            f_q = _rosser_iwaniec_F_upper(max(1.0, s_q))
            ub_q = f_q * l_q * v_z4 * e_gamma
            # Trivial integer multiple cap in length 2S is floor(2S/q) + 1
            ub_q = min(ub_q, float((2 * s) // q + 1))
            ub_s1_selberg += ub_q

        # True density ratios & parity thresholds:
        alpha_1_true = s1 / tz4_size
        lambda_ub_selberg = ub_s1_selberg / tz4_size
        # Also compute the averaged-over-q Bombieri-Vinogradov / Selberg level-2S benchmark:
        # F(2) * sum_{z4 < q <= S} (1/q) * |T_{z4}| where F(2) = e^gamma ~ 1.78107
        harm_sum_gt_z4 = sum(1.0 / q for q in p_band_gt_z4)
        bv_level2s_ub_s1 = e_gamma * harm_sum_gt_z4 * tz4_size
        lambda_bv_level2s = bv_level2s_ub_s1 / tz4_size
        beta_e = e_pairs / tz4_size
        # Critical parity tolerance lambda_crit (max allowed UB_S1 / |T_{z4}| so surplus > 0):
        lambda_crit_h1 = 1.0
        lambda_crit_quad = 1.0 + (2.0 / 3.0) * beta_e
        best_anc = anc_bisections[-1]
        tz4_best_ri_lb = best_anc["T_z4_ri_noncirc_lb"]

        rows.append(
            {
                "S": s,
                "z4": z4,
                "pi_shell": pi_shell,
                "T_z4_size": tz4_size,
                "S_1": s1,
                "H_1": h1,
                "E_pairs": e_pairs,
                "H_1_plus_2_3_E_pairs": round(quad_floor_val, 3),
                "quad_floor_int": quad_floor_int,
                "k_histogram": {str(k): k_hist[k] for k in sorted(k_hist)},
                "G2_63_mixed_triprimes": mixed_tri,
                "G2_63_distinct_triprimes": distinct_tri,
                "G2_63_mixedTriprimeCap_h1": mix_cap_h1,
                "G2_63_mixedTriprimeCap_h1_primes": mix_cap_h1_primes,
                "G2_53_kappa_plus_cof": round(kappa_plus_cof, 5),
                "G2_53_kappa_geom_cof": round(kappa_geom_cof, 5),
                "G2_53_kappa_plus_pairs": round(kappa_plus_pairs, 5),
                "G2_53_cs_pairs_lb": round(cs_pairs_lb, 3),
                "anchored_primorial_bisections": anc_bisections,
                "true_S1_over_Tz4": round(alpha_1_true, 5),
                "harm_sum_gt_z4": round(harm_sum_gt_z4, 5),
                "selberg_UB_S1": round(ub_s1_selberg, 3),
                "selberg_UB_S1_over_Tz4": round(lambda_ub_selberg, 5),
                "bv_level2S_UB_S1": round(bv_level2s_ub_s1, 3),
                "bv_level2S_UB_S1_over_Tz4": round(lambda_bv_level2s, 5),
                "H1_true_Tz4_minus_UB_S1": round(tz4_size - ub_s1_selberg, 3),
                "Quad_true_Tz4_minus_UB_S1": round(tz4_size - ub_s1_selberg + (2.0 / 3.0) * e_pairs, 3),
                "H1_RI_LB_minus_UB_S1": round(tz4_best_ri_lb - ub_s1_selberg, 3),
                "Quad_RI_LB_minus_UB_S1": round(tz4_best_ri_lb - ub_s1_selberg + (2.0 / 3.0) * cs_pairs_lb, 3),
                "lambda_crit_H1": lambda_crit_h1,
                "lambda_crit_Quad_m2": round(lambda_crit_quad, 5),
                "parity_gap_H1": round(lambda_ub_selberg - lambda_crit_h1, 5),
                "parity_gap_Quad_m2": round(lambda_ub_selberg - lambda_crit_quad, 5),
                "bv_parity_gap_H1": round(lambda_bv_level2s - lambda_crit_h1, 5),
                "bv_parity_gap_Quad_m2": round(lambda_bv_level2s - lambda_crit_quad, 5),
                "quad_strictly_improves_parity_margin": lambda_crit_quad > lambda_crit_h1,
                "hits_buchstab_parity_barrier": (tz4_size - ub_s1_selberg) <= 0.0,
            }
        )

    ge100_rows = [r for r in rows if r["S"] >= 100]
    r_last = rows[-1]
    bv_gap_h1_last = r_last["bv_parity_gap_H1"]
    bv_gap_quad_last = r_last["bv_parity_gap_Quad_m2"]
    bv_rel_cut_last = (bv_gap_h1_last - bv_gap_quad_last) / max(1e-12, bv_gap_h1_last)

    return {
        "ok": True,
        "scales_tested": scales,
        "rows": rows,
        "r6_guard_l1_summary": {
            "all_scales_H1_true_positive": all(r["H_1"] > 0 for r in rows),
            "all_scales_hit_buchstab_parity_barrier_on_H1": all(r["hits_buchstab_parity_barrier"] for r in rows),
            "all_scales_ge_100_quad_strictly_improves_parity_threshold": all(
                r["quad_strictly_improves_parity_margin"] for r in ge100_rows
            ),
            "parity_gap_reduction_at_S2000_indiv": round(
                r_last["parity_gap_H1"] - r_last["parity_gap_Quad_m2"], 5
            ),
            "bv_parity_gap_reduction_at_S2000": round(bv_gap_h1_last - bv_gap_quad_last, 5),
            "bv_parity_gap_rel_cut_at_S2000": round(bv_rel_cut_last, 5),
            "diagnosis": (
                f"R6-GUARD-L1 (Buchstab Parity Barrier on T_{{z4}}): Empirically, true H_1 = |T_{{z4}}| - S_1 > 0 "
                f"across all scales S = 50..2000 (S_1 / |T_{{z4}}| in [{min(r['true_S1_over_Tz4'] for r in rows):.5f}, "
                f"{max(r['true_S1_over_Tz4'] for r in rows):.5f}] < 1). However, non-circular linear sieve bounds "
                f"at level 2S = z_4^2 hit the classical u = 2 parity barrier: Rosser-Iwaniec lower bound f(u) gives "
                f"T_z4_ri_noncirc_lb < |T_{{z4}}| (f(2)=0 asymptotically), and unaveraged individual-q Selberg "
                f"bounds (D_q = 2S/q < z_4 forcing s_q = 1, F(1) = 2 e^gamma) give UB_S1 / |T_{{z4}}| = "
                f"{min(r['selberg_UB_S1_over_Tz4'] for r in rows):.3f}..{max(r['selberg_UB_S1_over_Tz4'] for r in rows):.3f} > 1. "
                f"Even under an averaged level-2S Bombieri-Vinogradov benchmark (F(2) = e^gamma ~ 1.781), "
                f"bv_level2S_UB_S1 / |T_{{z4}}| reaches {r_last['bv_level2S_UB_S1_over_Tz4']:.5f} at S=2000 (> 1.0). "
                f"Adding +(2/3) E_pairs (ShellShadowMoments m = -2 floor) strictly raises the critical parity "
                f"threshold from 1.0000 to {r_last['lambda_crit_Quad_m2']:.5f} at S=2000 (cutting the BV parity gap "
                f"by {100.0 * bv_rel_cut_last:.1f}%), yet cannot clear the Buchstab barrier without Type-II / bilinear "
                f"or analytic L^4 off-diagonal input."
            ),
        },
    }


# ---------------------------------------------------------------------------
# AST & Source Self-Audit (`NFF-LAW-2` & `NFF-LAW-3`)
# ---------------------------------------------------------------------------


def self_audit_forbidden_shortcuts(script_path: Path) -> Dict[str, object]:
    """
    Verify 0 code hits (AST + full-file regex scan) for all forbidden shortcuts
    per NFF-LAW-2 & NFF-LAW-3.
    """
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    forbidden_names = {
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    forbidden_attrs = {"math" + ".gcd", "mp" + ".e1"}

    ast_hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                arg3 = node.args[2]
                if isinstance(arg3, ast.UnaryOp) and isinstance(arg3.op, ast.USub):
                    if isinstance(arg3.operand, ast.Constant) and arg3.operand.value == 1:
                        ast_hits.append(f"AST_POW_INV:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\bpow\s*\([^)]*,\s*-1\s*,",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
    ]
    regex_hits: List[str] = []
    for pat in forbidden_patterns:
        for m in re.finditer(pat, src):
            regex_hits.append(f"REGEX:{pat}:{m.group(0)}")

    return {
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": len(ast_hits) + len(regex_hits),
        "audit_passed": (len(ast_hits) + len(regex_hits)) == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parent

    t_b1_0 = time.perf_counter()
    r6_b1 = run_r6_b1()
    t_b1 = time.perf_counter() - t_b1_0

    t_b2_0 = time.perf_counter()
    r6_b2 = run_r6_b2()
    t_b2 = time.perf_counter() - t_b2_0

    t_b3_0 = time.perf_counter()
    r6_b3 = run_r6_b3()
    t_b3 = time.perf_counter() - t_b3_0

    audit = self_audit_forbidden_shortcuts(Path(__file__).resolve())
    assert audit["audit_passed"], f"Forbidden token audit failed: {audit}"

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run6-DeepResearch-NextFrontier-R6B",
        "elapsed_seconds": round(elapsed, 3),
        "timings_seconds": {
            "R6_B1_twin_gate4_g4a_g4b": round(t_b1, 3),
            "R6_B2_legendre_l4_10000_zeta_4pt": round(t_b2, 3),
            "R6_B3_tz4_noncircular_parity_barrier": round(t_b3, 3),
        },
        "self_audit_nff_law_2_3": audit,
        "R6_B1_twin_gate4": r6_b1,
        "R6_B2_legendre_l4_and_zeta_4pt": r6_b2,
        "R6_B3_tz4_noncircular_lower_bounds": r6_b3,
        "all_checks_ok": bool(
            r6_b1["ok"] and r6_b2["ok"] and r6_b3["ok"] and audit["audit_passed"]
        ),
    }

    receipt_path = out_dir / "track_r6b_receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {receipt_path} in {elapsed:.3f}s (all_checks_ok={receipt['all_checks_ok']})")


if __name__ == "__main__":
    main()
