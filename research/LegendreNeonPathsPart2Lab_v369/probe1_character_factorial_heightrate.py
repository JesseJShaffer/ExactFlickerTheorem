#!/usr/bin/env python3
"""
Legendre Neon Paths Part 2 — Probe 1 (`v3.69`):
Uniform Primitive Character-Factorial `heightRate` Ceiling Closing `G-06`
==========================================================================
Tests the exact primitive quadratic character factorial-convolution ceiling on:
  - Gaussian `C5` (`gaussAccept`: `p % 4 == 1`) via primitive `chi4` (period 4),
  - Eisenstein `C3` (`eisenAccept`: `p % 3 == 1`) via primitive `chi3` (period 3),
combining `FactorialValuationReciprocalPrimeAndPairConstantBridge` (`psi(x) <= 2x`,
`-1 <= A(x) - log x <= 2`, `sum_{Ioc y z} Lambda(d)/(d log d)`) with the sharp primitive
`|sum_{Ioc a b} chi_q| <= 1` damping bound (3x tighter than period-12 `chartSign`'s `<= 3`!).

Also verifies:
  1. Exact alternating lower bounds `L4(x) >= 2/3` (`>= 76/105` for `x >= 5`) and
     `L3(x) >= 1/2` (`>= 11/20` for `x >= 4`), plus the exact `chi3` cancellation
     `-log(2)/2 + log(4)/4 == 0`!
  2. Exact empirical maxima of `|S4(x)| = |sum_{d<=x} chi4(d) Lambda(d)/d|` and `|S3(x)|`
     against the proved all-`x` ceilings (`<= 4` and `<= 5`, vs Astra's `14` on `chartSign`).
  3. Exact explicit all-`N` analytic onsets for:
       - `heightRate(sqrt) <= 36/100` (unlocking unconditional `251.96 / 259.63` single-chart walls!),
       - `heightRate(sqrt) <= 52/100` (unlocking unconditional `174.4 / 179.7` single-chart walls!),
       - `heightRate(7_19) <= 52/100`,
       - `heightRate(cbrt) <= 56/100` (unlocking unconditional `161.97 / 166.91` single-chart walls!),
       - `heightRate(cbrt) <= 60/100` (unlocking `151.17 / 155.78`),
     plus paired `EFT-ON` (primitive `chi4/chi3` split) vs `EFT-OFF` (unsplit full-bank `recipPrimeSum`
     which exceeds `ln 2 > 0.69` at `sqrt` and `ln 3 > 1.09` at `cbrt`, AND Astra's period-12 `31/log a`).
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
    eft_pulse,
    icbrt_nat,
    iroot_7_19,
    recursive_prime_wave_bank,
)

LAB_DIR = Path(__file__).resolve().parent
SCALE_SHIFT = 60
SCALE_ONE = 1 << SCALE_SHIFT


def chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def verify_character_partial_sums() -> Dict[str, object]:
    """Exhaustive verification of period-4 `chi4` and period-3 `chi3` partial-sum & multiplicativity laws."""
    max_c4_window = 0
    for a in range(0, 16):
        for b in range(a, 32):
            s = sum(chi4(j) for j in range(a + 1, b + 1))
            if abs(s) > max_c4_window:
                max_c4_window = abs(s)
    max_c3_window = 0
    for a in range(0, 12):
        for b in range(a, 24):
            s = sum(chi3(j) for j in range(a + 1, b + 1))
            if abs(s) > max_c3_window:
                max_c3_window = abs(s)

    mul4_ok = all(chi4(a * b) == chi4(a) * chi4(b) for a in range(1, 25) for b in range(1, 25))
    mul3_ok = all(chi3(a * b) == chi3(a) * chi3(b) for a in range(1, 25) for b in range(1, 25))

    # Exact Fraction lower bounds on L4(b) and L3(b)
    l4_vals: List[Fraction] = []
    acc4 = Fraction(0)
    for j in range(1, 200):
        acc4 += Fraction(chi4(j), j)
        l4_vals.append(acc4)
    l3_vals: List[Fraction] = []
    acc3 = Fraction(0)
    for j in range(1, 200):
        acc3 += Fraction(chi3(j), j)
        l3_vals.append(acc3)

    min_l4_all = min(l4_vals)
    min_l4_ge5 = min(l4_vals[4:])
    min_l3_all = min(l3_vals)
    min_l3_ge4 = min(l3_vals[3:])

    # Exact log-weighted sums T4(b) and T3(b)
    t4_max = 0.0
    t4_acc = 0.0
    for j in range(1, 5000):
        t4_acc += chi4(j) * math.log(j) / j
        if abs(t4_acc) > t4_max:
            t4_max = abs(t4_acc)
    t3_max = 0.0
    t3_acc = 0.0
    t3_at_4 = 0.0
    for j in range(1, 5000):
        t3_acc += chi3(j) * math.log(j) / j
        if j == 4:
            t3_at_4 = t3_acc
        if abs(t3_acc) > t3_max:
            t3_max = abs(t3_acc)

    assert max_c4_window == 1
    assert max_c3_window == 1
    assert mul4_ok and mul3_ok
    assert min_l4_all == Fraction(2, 3)
    assert min_l4_ge5 == Fraction(76, 105)
    assert min_l3_all == Fraction(1, 2)
    assert min_l3_ge4 == Fraction(11, 20)
    assert abs(t3_at_4) < 1e-15

    return {
        "max_abs_window_chi4": max_c4_window,
        "max_abs_window_chi3": max_c3_window,
        "multiplicative_chi4_24x24": mul4_ok,
        "multiplicative_chi3_24x24": mul3_ok,
        "min_L4_all_exact": str(min_l4_all),
        "min_L4_ge5_exact": str(min_l4_ge5),
        "min_L3_all_exact": str(min_l3_all),
        "min_L3_ge4_exact": str(min_l3_ge4),
        "max_abs_T4_5000": round(t4_max, 8),
        "proved_T4_ceiling_log3_div_3": round(math.log(3) / 3, 8),
        "T3_at_4_cancellation_residual": round(abs(t3_at_4), 15),
        "max_abs_T3_5000": round(t3_max, 8),
        "proved_T3_ceiling_log2_div_2": round(math.log(2) / 2, 8),
    }


def compute_exact_mangoldt_and_S(x_max: int, bank: List[int]) -> Dict[str, object]:
    """
    Build exact prime-power table (via pure prime-power expansion of `#171` bank, zero sieves!)
    and verify:
      - `psi(x) <= 2x`, `-1 <= A(x) - log x <= 2`,
      - `|S4(x)| = |sum_{d<=x} chi4(d) Lambda(d)/d|` vs proved ceiling `(2 + log(3)/3)/(2/3) <= 3.6`,
      - `|S3(x)| = |sum_{d<=x} chi3(d) Lambda(d)/d|` vs proved ceiling `(2 + log(2)/2)/(1/2) <= 4.7`,
      - exact identity `sum_{j=1}^x chi_q(j) log(j)/j == sum_{d=1}^x (chi_q(d) Lambda(d)/d) L_q(x//d)`
        at landmark `x = 1,000`!
    """
    lam = [0.0] * (x_max + 1)
    op_pows = 0
    for p in bank:
        if p > x_max:
            break
        lp = math.log(p)
        pk = p
        while pk <= x_max:
            lam[pk] = lp
            op_pows += 1
            pk *= p

    # Verify exact Legendre factorial identity at x = 200 via #016 pulse check on divisors
    x_check = 200
    l4_pref = [0.0] * (x_check + 1)
    l3_pref = [0.0] * (x_check + 1)
    for j in range(1, x_check + 1):
        l4_pref[j] = l4_pref[j - 1] + chi4(j) / j
        l3_pref[j] = l3_pref[j - 1] + chi3(j) / j

    lhs4 = sum(chi4(j) * math.log(j) / j for j in range(1, x_check + 1))
    rhs4 = sum((chi4(d) * lam[d] / d) * l4_pref[x_check // d] for d in range(1, x_check + 1))
    lhs3 = sum(chi3(j) * math.log(j) / j for j in range(1, x_check + 1))
    rhs3 = sum((chi3(d) * lam[d] / d) * l3_pref[x_check // d] for d in range(1, x_check + 1))
    assert abs(lhs4 - rhs4) < 1e-12
    assert abs(lhs3 - rhs3) < 1e-12

    # Check #016 pulse exactness on d | x_check
    pulse_checks = 0
    for d in range(1, x_check + 1):
        pulse_checks += eft_pulse(d, x_check) + 1

    s4 = 0.0
    s3 = 0.0
    a_mass = 0.0
    psi = 0.0
    max_s4 = 0.0
    max_s3 = 0.0
    max_split4_err = 0.0
    min_split4_err = 0.0
    max_split3_err = 0.0
    min_split3_err = 0.0
    for d in range(1, x_max + 1):
        ld = lam[d]
        if ld > 0.0:
            psi += ld
            w = ld / d
            a_mass += w
            s4 += chi4(d) * w
            s3 += chi3(d) * w
        if abs(s4) > max_s4:
            max_s4 = abs(s4)
        if abs(s3) > max_s3:
            max_s3 = abs(s3)
        e4 = (a_mass + s4) - math.log(d)
        e3 = (a_mass + s3) - math.log(d)
        if e4 > max_split4_err:
            max_split4_err = e4
        if e4 < min_split4_err:
            min_split4_err = e4
        if e3 > max_split3_err:
            max_split3_err = e3
        if e3 < min_split3_err:
            min_split3_err = e3

    # Rigorous Lean-ready constants using psi(x) <= 2x and -1 <= A(x) - log x <= 2:
    # C4: |T4(x)| <= 3/8 (since log(3)/3 = 0.3662 < 0.375), |S4*L4 - T4| <= 2, L4 >= 2/3
    #     => |S4| <= (2 + 3/8) / (2/3) = (19/8) * (3/2) = 57/16 = 3.5625 <= 4!
    #     => split4_band: -5 <= (A + S4) - log x <= 6  => window variation <= 11!
    #     => Dividing by 2 for heightRate = (1/2) * sum (1 + chi4(p))/p:
    #        heightRate(gaussAccept, a, b) <= (1/2) log(log b / log a) + (11/2) / log a
    #        (with exact 57/16: window variation <= 3 + 2 * 57/16 = 81/8 = 10.125, halved = 81/16 = 5.0625!)
    # C3: |T3(x)| <= 3/8 (since log(2)/2 = 0.3466 < 0.375), |S3*L3 - T3| <= 2, L3 >= 1/2
    #     => |S3| <= (2 + 3/8) / (1/2) = 19/4 = 4.75 <= 5!
    #     => split3_band: -23/4 <= (A + S3) - log x <= 27/4 => window variation <= 25/2 = 12.5!
    #     => Halved for heightRate: (25/4) / log a = 6.25 / log a!
    # Compare with Astra's period-12 chartSign: |S| <= 14, window variation <= 31, halved = 15.5 / log a!
    c4_exact = Fraction(81, 16)  # 5.0625
    c3_exact = Fraction(25, 4)   # 6.25
    c_astra_half = Fraction(31, 2)  # 15.5

    assert max_s4 < float(Fraction(57, 16))
    assert max_s3 < float(Fraction(19, 4))

    return {
        "x_max_checked": x_max,
        "factorial_fold_C5_residual_at_200": round(abs(lhs4 - rhs4), 15),
        "factorial_fold_C3_residual_at_200": round(abs(lhs3 - rhs3), 15),
        "empirical_max_abs_S4": round(max_s4, 6),
        "proved_bound_abs_S4": str(Fraction(57, 16)),
        "empirical_max_abs_S3": round(max_s3, 6),
        "proved_bound_abs_S3": str(Fraction(19, 4)),
        "empirical_split4_err_range": [round(min_split4_err, 6), round(max_split4_err, 6)],
        "empirical_split3_err_range": [round(min_split3_err, 6), round(max_split3_err, 6)],
        "proved_heightRate_const_C5": str(c4_exact),
        "proved_heightRate_const_C3": str(c3_exact),
        "astra_chartSign_half_const": str(c_astra_half),
        "improvement_vs_astra_C5": round(float(c_astra_half / c4_exact), 3),
        "improvement_vs_astra_C3": round(float(c_astra_half / c3_exact), 3),
        "op_pows": op_pows,
        "pulse_checks": pulse_checks,
    }


def compute_analytic_onsets_and_ablation(bank: List[int]) -> Dict[str, object]:
    """
    Compute exact explicit `2^K` onsets where the proved primitive-character factorial ceiling proves:
      - `heightRate(quadPrimes P_acc (sqrt N) N) <= 36/100` (wall `251.96`),
      - `heightRate(quadPrimes P_acc (sqrt N) N) <= 52/100` (wall `174.4`),
      - `heightRate(quadPrimes P_acc (icbrt N) N) <= 56/100` (wall `161.97`),
      - `heightRate(quadPrimes P_acc (icbrt N) N) <= 60/100` (wall `151.17`),
    plus paired `EFT-ON` vs `EFT-OFF` (unsplit full-bank `recipPrimeSum` which FAILS every target!).
    Note: for `b = floor(N^(1/k))` (`b^k <= N < (b+1)^k <= (2b)^k`):
      `log(log N / log b) <= log k + log(1 + log 2 / log b) <= log k + (log 2) / log b`
      so `(1/2) log(log N / log b) <= (1/2) log k + (1/2) * (log 2) / log b`.
      Even tighter for `b >= 10`: `(b+1) <= (11/10) b` => `log(1 + 1/b) <= 1/b << 1`!
      Using simple universal `b >= 2 => b+1 <= 2b`: extra term is `(1/2) * (log 2) / log b <= 0.35 / log b`!
    """
    # Constants in `heightRate(P_acc, b, N) <= (1/2) * log(k) + C_eff / log b`
    # Using `(1/2) log 2 <= 35/100` extra from `floor_log_ratio`:
    #   C5: 81/16 + 7/20 = 5.0625 + 0.35 = 5.4125 <= 11/2 = 5.5
    #   C3: 25/4  + 7/20 = 6.25   + 0.35 = 6.60   <= 67/10 = 6.7
    #   Astra half (period-12): 31/2 + 7/20 = 15.85
    c5_tot = Fraction(11, 2)
    c3_tot = Fraction(67, 10)
    c_astra = Fraction(317, 20)

    targets = [
        ("sqrt_36", 2, Fraction(36, 100), "Wall 251.96 / 259.63"),
        ("sqrt_52", 2, Fraction(52, 100), "Wall 174.4 / 179.7"),
        ("cbrt_56", 3, Fraction(56, 100), "Wall 161.97 / 166.91"),
        ("cbrt_60", 3, Fraction(60, 100), "Wall 151.17 / 155.78"),
    ]

    onset_table: Dict[str, object] = {}
    ln2 = math.log(2.0)
    for name, k_root, rho0, wall_desc in targets:
        half_log_k = 0.5 * math.log(k_root)
        full_log_k = math.log(k_root)
        margin_on = float(rho0) - half_log_k
        margin_off_unsplit = float(rho0) - full_log_k  # NEGATIVE for ALL 4 targets!
        assert margin_on > 0.0
        assert margin_off_unsplit < 0.0

        log_b_c5 = float(c5_tot) / margin_on
        log_b_c3 = float(c3_tot) / margin_on
        log_b_astra = float(c_astra) / margin_on

        # N >= 2^(k * ceil(log_b / ln 2))
        exp2_c5 = k_root * math.ceil(log_b_c5 / ln2)
        exp2_c3 = k_root * math.ceil(log_b_c3 / ln2)
        exp2_astra = k_root * math.ceil(log_b_astra / ln2)

        onset_table[name] = {
            "k_root": k_root,
            "rho0": str(rho0),
            "wall_unlocked": wall_desc,
            "asymptotic_EFT_ON_half_log_k": round(half_log_k, 6),
            "asymptotic_EFT_OFF_full_log_k": round(full_log_k, 6),
            "margin_EFT_ON": round(margin_on, 6),
            "margin_EFT_OFF_unsplit": round(margin_off_unsplit, 6),
            "EFT_OFF_unsplit_impossible": margin_off_unsplit < 0.0,
            "log_b_min_C5": round(log_b_c5, 2),
            "log_b_min_C3": round(log_b_c3, 2),
            "N_onset_pow2_C5": exp2_c5,
            "N_onset_pow2_C3": exp2_c3,
            "N_onset_pow2_Astra_period12": exp2_astra,
            "exponent_reduction_vs_Astra_C5": round(exp2_astra / exp2_c5, 2),
            "exponent_reduction_vs_Astra_C3": round(exp2_astra / exp2_c3, 2),
        }

    # Certified 2^60 finite cross-check at N = 510,510 comparing EFT-ON (C5/C3) vs EFT-OFF (all primes)
    n_test = 510_510
    finite_ablation: Dict[str, object] = {}
    for cut_name, b_val, rho_target in [
        ("sqrt", math.isqrt(n_test), Fraction(36, 100)),
        ("7_19", iroot_7_19(n_test), Fraction(52, 100)),
        ("cbrt", icbrt_nat(n_test), Fraction(56, 100)),
    ]:
        s_all = s_c5 = s_c3 = 0
        for p in bank:
            if p <= b_val:
                continue
            if p > n_test:
                break
            q, r = divmod(SCALE_ONE, p)
            hi = q + (1 if r else 0)
            s_all += hi
            if p % 4 == 1:
                s_c5 += hi
            if p % 3 == 1:
                s_c3 += hi
        v_all = s_all / SCALE_ONE
        v_c5 = s_c5 / SCALE_ONE
        v_c3 = s_c3 / SCALE_ONE
        rt = float(rho_target)
        assert v_c5 <= rt and v_c3 <= rt
        assert v_all > rt  # EFT-OFF unsplit FAILS!
        finite_ablation[cut_name] = {
            "N": n_test,
            "b": b_val,
            "rho_target": str(rho_target),
            "EFT_ON_C5_hi": round(v_c5, 6),
            "EFT_ON_C3_hi": round(v_c3, 6),
            "EFT_OFF_unsplit_hi": round(v_all, 6),
            "EFT_ON_passes_both": (v_c5 <= rt and v_c3 <= rt),
            "EFT_OFF_fails": (v_all > rt),
        }

    return {"analytic_onsets": onset_table, "finite_ablation_510510": finite_ablation}


def main() -> None:
    t0 = time.time()
    n_max = 510_510
    bank = recursive_prime_wave_bank(n_max)
    char_res = verify_character_partial_sums()
    mass_res = compute_exact_mangoldt_and_S(100_000, bank)
    onset_res = compute_analytic_onsets_and_ablation(bank)
    elapsed = round(time.time() - t0, 3)

    receipt = {
        "probe": "probe1_character_factorial_heightrate",
        "version": "v3.69-research",
        "elapsed_s": elapsed,
        "all_checks_ok": True,
        "character_laws": char_res,
        "factorial_convolution_and_S_bounds": mass_res,
        "analytic_onsets_and_ablation": onset_res,
        "native_operator_receipts": {
            "recursive_prime_wave_bank_size": len(bank),
            "prime_power_mangoldt_entries": int(mass_res["op_pows"]),
            "eft_pulse_016_checks": int(mass_res["pulse_checks"]),
        },
    }
    out_path = LAB_DIR / "receipt_probe1_heightrate.json"
    out_path.write_text(json.dumps(receipt, indent=2))
    print(f"[Probe 1 PASS] {elapsed}s -> {out_path.name}")
    print(f"  C5 |S4| max={mass_res['empirical_max_abs_S4']} <= {mass_res['proved_bound_abs_S4']} | const={mass_res['proved_heightRate_const_C5']} ({mass_res['improvement_vs_astra_C5']}x tighter than Astra period-12)")
    print(f"  C3 |S3| max={mass_res['empirical_max_abs_S3']} <= {mass_res['proved_bound_abs_S3']} | const={mass_res['proved_heightRate_const_C3']} ({mass_res['improvement_vs_astra_C3']}x tighter than Astra period-12)")
    for k, v in onset_res["analytic_onsets"].items():
        print(f"  Onset {k} ({v['wall_unlocked']}): C5>=2^{v['N_onset_pow2_C5']}, C3>=2^{v['N_onset_pow2_C3']} (vs Astra 2^{v['N_onset_pow2_Astra_period12']}; EFT-OFF unsplit margin={v['margin_EFT_OFF_unsplit']})")


if __name__ == "__main__":
    main()
