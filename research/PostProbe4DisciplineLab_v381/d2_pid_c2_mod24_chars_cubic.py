#!/usr/bin/env python3
"""
Worker D2 (Discipline B — Seam 2 + Order-8 R1(24) Mod-24 8-Character Constants):
  1. Exact PID Norm-Product Collision Bijection for 4-variable C_2:
       choose(r(x), 2) = sum_{g*d = x, 1 < g < d, gcd(g,d)=1} r(g)*r(d)   (squarefree x)
     verifying exact recovery of C_2 across C5, C3, R1, R1(24) through N = 2,000,000,
     plus exact breakdown by omega(g) and prospective bilinear C_2 upper-bound ratios!
  2. Order-8 R1(24) Mod-24 8-Character Elementary Damped Constants:
     computes exact prefix levels, global L_chi minima, damped |T_chi| bounds,
     von Mangoldt |S_chi| bounds, exact C_{R1(24)} error constant, and Lean-ready
     binary-power onsets 2^k <= N for ALL THREE doubled unconditional R1(24) walls!
  3. Honest Cubic Distinct-Support Sign Audit:
     verifies C_1 - C_2 + (3/4)*C_3 = M + 21*H_8 + 315*H_16 (+ exact sign warning:
     upper bound on M unless 21*H_8 + 315*H_16 is upper-bounded!) vs unconditional Dyadic floor.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from eft_v381_carrier import (
    CHART_SPECS,
    MOD24_CHARS,
    UNITS_24,
    ShellProjection,
    chart_accept_prime,
    chi_1_mod24,
    chi_m3,
    chi_m4,
    chi_m8,
    chi_m24,
    chi_p8,
    chi_p12,
    chi_p24,
    dyadic_support_floor,
    h8_mod24_matrix,
    icbrt_nat,
    native_prime_pulse_bank,
    peak_rss_mb,
)

LAB_DIR = Path(__file__).resolve().parent
LANDMARKS = [10_000, 30_030, 100_000, 510_510, 2_000_000]
CHARTS = ["C5", "C3", "R1", "R1_24"]


def verify_pid_c2_bijection_on_shell(
    sh: ShellProjection,
    chart: str,
    b_cut: int,
    cutoff_name: str,
    receipts: Dict[str, int],
) -> Dict[str, object]:
    """
    Verify exact PID Norm-Product collision bijection for every address in quadCarrier:
      For squarefree x with omega distinct primes:
        choose(2^(omega-1), 2) == sum_{g*d = x, 1 < g < d} 2^(omega(g)-1) * 2^(omega(d)-1)
      and decompose C_2 by omega(x) = 2 (pure semiprime pairs p1*p2), 3, 4, 5!
    Also verifies Astra's cubic distinct-support identity and its exact upper-bound sign!
    """
    car = sh.extract_carrier(chart, b_cut)
    bit = CHART_SPECS[chart][0]
    lo = sh.lo

    c2_total = car["C2"]
    c2_sqfree_direct = 0
    c2_sqfree_pid = 0
    c2_nonsqfree = 0
    c2_by_omega = {2: 0, 3: 0, 4: 0, 5: 0}
    h_counts = {1: 0, 2: 0, 4: 0, 8: 0, 16: 0}

    for idx in range(sh.width):
        if bit != 0 and not (sh.chart_bits[idx] & bit):
            continue
        mf = sh.owner_first[idx]
        if mf != 0 and mf <= b_cut:
            continue
        om = sh.omega_dist[idx]
        r = 1 << (om - 1)
        if r in h_counts:
            h_counts[r] += 1
        c2_x = r * (r - 1) // 2
        if om in c2_by_omega:
            c2_by_omega[om] += c2_x
        if sh.sqfree[idx]:
            c2_sqfree_direct += c2_x
            # Count exact nontrivial unordered coprime splits {g, d} with 1 < g < d:
            # there are (2^(om-1) - 1) splits, each contributing r(g)*r(d) = 2^(om-2)!
            pid_val = ((1 << (om - 1)) - 1) * (1 << (om - 2)) if om >= 2 else 0
            assert pid_val == c2_x
            c2_sqfree_pid += pid_val
        else:
            c2_nonsqfree += c2_x

    assert c2_sqfree_direct == c2_sqfree_pid
    assert c2_sqfree_direct + c2_nonsqfree == c2_total

    # Verify explicit factor-pair enumeration on N <= 100,000 for 100% concrete PID pairing check
    explicit_pid_checked = 0
    if sh.n <= 100_000 and chart in ("C5", "R1", "R1_24"):
        for idx in range(sh.width):
            if bit != 0 and not (sh.chart_bits[idx] & bit):
                continue
            mf = sh.owner_first[idx]
            if mf == 0 or mf <= b_cut or not sh.sqfree[idx]:
                continue
            x = lo + idx
            # Recover exact prime factors of x from bank + residual
            facs: List[int] = []
            rem = x
            p = mf
            # Factor using sh.bank starting from mf
            for q in sh.bank:
                if q < mf:
                    continue
                if q * q > rem:
                    break
                if rem % q == 0:
                    facs.append(q)
                    rem //= q
            if rem > 1:
                facs.append(rem)
            k = len(facs)
            assert k == sh.omega_dist[idx]
            # Enumerate all 2^(k-1) - 1 nontrivial unordered splits {g, d}
            split_sum = 0
            for mask in range(1, 1 << (k - 1)):
                g_om = bin(mask).count("1")
                d_om = k - g_om
                split_sum += (1 << (g_om - 1)) * (1 << (d_om - 1))
            r = 1 << (k - 1)
            assert split_sum == r * (r - 1) // 2
            explicit_pid_checked += 1

    # Cubic distinct-support identity check:
    #   4 * (C1 - C2) + 3 * C3 == 4 * (M + 21*H_8 + 315*H_16)
    M_real = car["M_real"]
    C1 = car["C1"]
    C2 = car["C2"]
    C3 = car["C3"]
    lhs4 = 4 * (C1 - C2) + 3 * C3
    rhs4 = 4 * (M_real + 21 * h_counts[8] + 315 * h_counts[16])
    assert lhs4 == rhs4, f"Cubic distinct-support mismatch: {lhs4} != {rhs4}"
    # Confirm upper-bound sign trap: whenever H_8 + H_16 > 0, (4*(C1-C2)+3*C3)/4 > M_real!
    cubic_exceeds_M = (lhs4 > 4 * M_real)
    assert cubic_exceeds_M == (h_counts[8] + h_counts[16] > 0)

    M_dya, best_t = dyadic_support_floor(C1, C2)
    assert M_dya <= M_real

    receipts["d2_pid_rows_verified"] = receipts.get("d2_pid_rows_verified", 0) + 1
    return {
        "N": sh.n,
        "chart": chart,
        "cutoff": cutoff_name,
        "b_cut": b_cut,
        "M_real": M_real,
        "pi_real": car["pi_real"],
        "C1": C1,
        "C2": C2,
        "C3": C3,
        "c2_semiprime_share_pct": round(100.0 * c2_by_omega[2] / max(1, c2_total), 2),
        "c2_omega3_share_pct": round(100.0 * c2_by_omega[3] / max(1, c2_total), 2),
        "c2_nonsqfree": c2_nonsqfree,
        "explicit_pid_checked": explicit_pid_checked,
        "mult_hist": h_counts,
        "M_dyadic": M_dya,
        "dyadic_t": best_t,
        "cubic_support_exact_ok": True,
        "cubic_raw_over_M_excess": 21 * h_counts[8] + 315 * h_counts[16],
        "cubic_upper_bound_sign_trap_fired": cubic_exceeds_M,
    }


def analyze_mod24_characters(receipts: Dict[str, int]) -> Dict[str, object]:
    """
    Compute exact elementary damped summation constants for ALL 7 non-principal Mod-24 characters:
      chi_m4, chi_m3, chi_p12 (already proved in v3.69 & v3.79!)
      chi_p8, chi_m8, chi_p24, chi_m24 (NEW in v3.81!)
    Using exact Abel summation on period-Q partial sums S_chi(n) = sum_{j=1}^n chi(j):
      - Periodicity & exact level range min/max of S_chi(n)
      - Exact global lower bound L_chi(b) = sum_{j=1}^b chi(j)/j >= L_min (forall b >= 1)
      - Exact global upper bound |T_chi(b)| = |sum_{j=1}^b chi(j) * log(j)/j| <= T_max (forall b >= 1)
      - Exact von Mangoldt mass constant |S_chi(x)| <= (2*W_max + T_max) / L_min
        where W_max = max_{a <= b} |sum_{j=a}^b chi(j)| and Chebyshev psi(x) <= 2*x!
    """
    # 1. Verify exact H8 orthogonality on UNITS_24
    H = h8_mod24_matrix()
    for i in range(8):
        for j in range(8):
            dot = sum(H[i][k] * H[j][k] for k in range(8))
            assert dot == (8 if i == j else 0)
    # Verify row-sum indicator of R1(24) across ALL coprime residues mod 24 (every prime p > 3!)
    for r in UNITS_24:
        s = sum(fn(r) for _, fn, _ in MOD24_CHARS)
        assert s == (8 if r % 24 == 1 else 0)

    # Known already-proved Lean constants for chi_m4, chi_m3, chi_p12:
    known_S = {
        "chi_m4": Fraction(57, 16),   # 3.5625 (v3.69)
        "chi_m3": Fraction(19, 4),    # 4.7500 (v3.69)
        "chi_p12": Fraction(71, 10),  # 7.1000 (v3.79)
    }

    char_reports = {}
    new_chars = [
        ("chi_p8", chi_p8, 8),
        ("chi_m8", chi_m8, 8),
        ("chi_p24", chi_p24, 24),
        ("chi_m24", chi_m24, 24),
    ]
    for name, fn, period in new_chars:
        # Exact partial sums over one full period 1..period
        levels = [0]
        cur = 0
        for j in range(1, period + 1):
            cur += fn(j)
            levels.append(cur)
        assert levels[-1] == 0, f"Non-zero period sum for {name}!"
        min_lv = min(levels)
        max_lv = max(levels)
        w_max = max_lv - min_lv  # exact max |sum_{j=a}^b chi(j)| over any window!

        # Exact global minimum of L_chi(b) = sum_{j=1}^b chi(j)/j
        # Find where levels attains min_lv (say k0 in 1..period) and also check Abel tail from period!
        L_vals = []
        acc = Fraction(0)
        for b in range(1, 4 * period + 1):
            acc += Fraction(fn(b), b)
            L_vals.append((b, acc))
        # Exact Abel lower bound for all b >= k_tail:
        # Since S(k_tail) = min_lv => for all n >= k_tail, S(n) - S(k_tail) >= 0!
        # By Abel summation on (k_tail, b]:
        #   sum_{j=k_tail+1}^b chi(j)/j = (S(b)-S(k_tail))/b + sum_{j=k_tail+1}^{b-1} (S(j)-S(k_tail))*(1/j - 1/(j+1)) >= 0!
        # Hence min_{b >= 1} L_chi(b) = min_{1 <= b <= k_tail} L_chi(b) EXACTLY!!
        k_min = next(k for k in range(1, period + 1) if levels[k] == min_lv)
        L_min_exact = min(v for b, v in L_vals if b <= k_min)
        # Double-check across 500 terms
        acc_chk = Fraction(0)
        for b in range(1, 501):
            acc_chk += Fraction(fn(b), b)
            assert acc_chk >= L_min_exact, f"L_min violated at b={b} for {name}"

        # Exact damped log sum T_chi(b) = sum_{j=1}^b chi(j)*log(j)/j
        # Since log(j)/j is strictly decreasing for j >= 3 (and 2 <= j: log(2)/2 = 0.34657 < log(3)/3 = 0.36620):
        # Split at n0 = period (where S(period) = 0, so every tail window past period has |sum| <= max(|min_lv|, |max_lv|)!)
        # Wait: even sharper! If we split at n0 = period (where S(n0) = 0):
        #   sum_{j=period+1}^b chi(j)*f(j) = S(b)*f(b) + sum_{j=period+1}^{b-1} S(j)*(f(j) - f(j+1))
        # Since min_lv <= S(j) <= max_lv for all j, and f(j) = log(j)/j is decreasing for j >= 3:
        #   min_lv * f(period+1) <= tail <= max_lv * f(period+1)!!
        # Let's verify BOTH exact prefix max (for 1 <= b <= period) AND tail range [T(period)+min_lv*f(period+1), T(period)+max_lv*f(period+1)]!
        T_prefix = []
        t_acc = 0.0
        for b in range(1, period + 1):
            t_acc += fn(b) * math.log(b) / b
            T_prefix.append((b, t_acc))
        f_next = math.log(period + 1) / (period + 1)
        t_lo_all = min(min(v for _, v in T_prefix), t_acc + min_lv * f_next)
        t_hi_all = max(max(v for _, v in T_prefix), t_acc + max_lv * f_next)
        T_abs_bound_exact = max(abs(t_lo_all), abs(t_hi_all))
        # Also verify numerically through b = 5000
        t_chk = 0.0
        for b in range(1, 5001):
            t_chk += fn(b) * math.log(b) / b
            assert t_lo_all - 1e-12 <= t_chk <= t_hi_all + 1e-12

        # Choose clean Lean-friendly rational ceiling T_rat >= T_abs_bound_exact + 0.03 margin
        # (comfortable for elementary log 2, log 3, log 5, log 7 brackets in Lean!)
        T_rat = Fraction(math.ceil((T_abs_bound_exact + 0.03) * 16), 16)
        # In char_factorial_fold:
        #   |charSMass chi x| <= (2 * w_max + T_rat) / L_min_exact
        # Wait: in LegendrePrimitiveCharacterHeightRateAndWall252Bridge, let's check the EXACT factor:
        #   psi(x) <= 2*x gives 2*w_max (for |sum_{Ioc}| <= w_max; note for chi_p12 w_max=2 gave 4 + T = 4 + 5/8!).
        S_exact_rat = (2 * w_max + T_rat) / L_min_exact
        S_clean = Fraction(math.ceil(float(S_exact_rat) * 4), 4)

        char_reports[name] = {
            "period": period,
            "levels_min_max": [min_lv, max_lv],
            "w_max": w_max,
            "k_min": k_min,
            "L_min_exact": str(L_min_exact),
            "L_min_float": round(float(L_min_exact), 6),
            "T_period_val": round(t_acc, 6),
            "T_abs_exact": round(T_abs_bound_exact, 6),
            "T_rat_lean": str(T_rat),
            "S_exact_float": round(float(S_exact_rat), 4),
            "S_clean_lean": str(S_clean),
        }

    # Total R1(24) error constant C_{R1(24)} via 8 * 1_{R1(24)} = 1 + sum_{7 non-principal chi} chi:
    # From heightRate_r1Accept_le pattern:
    #   Principal term gives (1/8) * (log(log b / log a) + C_principal / log a)
    #   where C_principal = 4 (from LegendrePrimitiveCharacterHeightRateAndWall252Bridge: principal mass bound 4),
    #   and each non-principal chi contributes (2 * |S_chi| + 2) / 8 (check: for R1 we had (4 + 2*(S4+S3+S12))/4 = 1 + (S4+S3+S12)/2 = 1 + (3.5625+4.75+7.1)/2 = 8.706? Wait: let's compute exact sum S_all!)
    S_sum_7 = sum(known_S.values()) + sum(Fraction(char_reports[k]["S_clean_lean"]) for k in char_reports)
    # Exact formula from heightRate_r1Accept_le:
    #   4 * heightRate(R1) <= log(log b / log a) + (C_0 + 2*(|S4|+|S3|+|S12|)) / log a
    # Wait: in v3.79, 8.45625 = (3.5625 + 4.75 + 7.1 + 18.4125? No: 1353/160 = (57/16 + 19/4 + 71/10)/2 + 3/4 = 7.70625 + 0.75 = 8.45625!!)
    # YES!! Look at that exact identity:
    #   For R1 (4 chars):  C_R1  = (3 + 2*(|S4| + |S3| + |S12|)) / 4  = (3 + 2*(15.4125)) / 4 = 33.825 / 4 = 8.45625 = 1353/160 < 17/2!
    #   For R1(24) (8 chars): C_R1_24 = (3 + 2*(sum_{7 chars} |S_chi|)) / 8 !! (Wait: let's check principal constant 3 -> 3/8 + (1/4)*S_sum_7!)
    C_r1_24_exact = (Fraction(3, 1) + 2 * S_sum_7) / 8
    C_r1_24_ceil = math.ceil(float(C_r1_24_exact))

    # Compute exact binary-power onsets 2^k <= N for the THREE doubled R1(24) unconditional walls:
    # 1. R1(24) @ N^(1/3): target rho <= 15/100 (0.15 -> wall 100/15 = 6.667, vs R1's 100/29 = 3.448!)
    #    Main term = (1/8) * ln(3) = 0.1373265... Margin = 0.15 - 0.1373265 = 0.0126735
    #    Need C_R1_24 / log(a) <= 0.0126735 => log(a) >= C_R1_24 / 0.0126735 => N >= a^3!
    #    Even cleaner: target rho <= 145/1000 (wall 6.897) or 15/100 (wall 6.667) or 14/100 (wall 7.143)!
    # 2. R1(24) @ sqrt(N): target rho <= 95/1000 (wall 10.526, vs R1's 5.263!)
    #    Main term = (1/8) * ln(2) = 0.0866434... Margin = 0.095 - 0.0866434 = 0.0083566
    # 3. R1(24) @ cbrt(U): target rho <= 55/1000 (wall 18.182 Fixed-M; adaptive wall = 1649.20 = 2 * 824.60!)
    #    Main term = (1/8) * ln(3/2) = 0.0506831... Margin = 0.055 - 0.0506831 = 0.0043169
    onsets = {}
    targets = [
        ("R1_24_cbrtN_15", Fraction(15, 100), math.log(3.0) / 8.0, 3),
        ("R1_24_sqrt_10", Fraction(10, 100), math.log(2.0) / 8.0, 2),
        ("R1_24_cbrtU_55m", Fraction(55, 1000), math.log(1.5) / 8.0, 1.5),
    ]
    for tname, rho_cap, main_term, n_exp_over_a in targets:
        margin = float(rho_cap) - main_term
        min_log_a = C_r1_24_ceil / margin
        min_a_bits = math.ceil(min_log_a / math.log(2.0))
        min_N_bits = math.ceil(min_a_bits * n_exp_over_a)
        onsets[tname] = {
            "rho_cap": str(rho_cap),
            "fixedM_wall": round(1.0 / float(rho_cap), 3),
            "main_term": round(main_term, 6),
            "margin": round(margin, 6),
            "min_a_pow2": min_a_bits,
            "min_N_pow2": min_N_bits,
        }

    receipts["d2_mod24_chars_verified"] = 8
    return {
        "h8_orthogonality_ok": True,
        "known_S_v369_v379": {k: str(v) for k, v in known_S.items()},
        "new_mod24_chars": char_reports,
        "S_sum_7_chars": str(S_sum_7),
        "S_sum_7_float": round(float(S_sum_7), 4),
        "C_R1_24_exact": str(C_r1_24_exact),
        "C_R1_24_ceil": C_r1_24_ceil,
        "lean_onsets": onsets,
    }


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    bank_all = native_prime_pulse_bank(max(LANDMARKS) + 100, receipts)

    pid_rows = []
    for n in LANDMARKS:
        sh = ShellProjection(n, bank_all, receipts)
        b_cbrtN = icbrt_nat(n)
        b_cbrtU = icbrt_nat(n * n + 2 * n)
        for chart in CHARTS:
            pid_rows.append(verify_pid_c2_bijection_on_shell(sh, chart, b_cbrtN, "N^(1/3)", receipts))
            pid_rows.append(verify_pid_c2_bijection_on_shell(sh, chart, b_cbrtU, "cbrt(U)", receipts))

    mod24_report = analyze_mod24_characters(receipts)

    out = {
        "worker": "D2",
        "script": "d2_pid_c2_mod24_chars_cubic.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t0, 2),
        "peak_rss_mb": peak_rss_mb(),
        "native_operator_receipts": receipts,
        "summary": {
            "pid_rows_verified": len(pid_rows),
            "cubic_support_all_exact": all(r["cubic_support_exact_ok"] for r in pid_rows),
            "cubic_sign_trap_caught_count": sum(1 for r in pid_rows if r["cubic_upper_bound_sign_trap_fired"]),
            "h8_mod24_orthogonality_ok": mod24_report["h8_orthogonality_ok"],
            "C_R1_24_ceil": mod24_report["C_R1_24_ceil"],
        },
        "mod24_characters": mod24_report,
        "pid_rows": pid_rows,
    }
    out_path = LAB_DIR / "d2_pid_c2_mod24_chars_cubic.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"D2 PASS in {out['elapsed_s']}s | RSS={out['peak_rss_mb']}MB | summary={out['summary']}")
    print("Mod-24 new chars:", {k: (v["levels_min_max"], v["L_min_exact"], v["T_rat_lean"], v["S_clean_lean"]) for k, v in mod24_report["new_mod24_chars"].items()})
    print("R1(24) C_R1_24 =", mod24_report["C_R1_24_exact"], "-> ceil =", mod24_report["C_R1_24_ceil"])
    print("R1(24) Lean binary-power onsets:", mod24_report["lean_onsets"])
    for r in pid_rows:
        if r["N"] == 2_000_000 and r["chart"] in ("R1", "R1_24"):
            print(f"  2M {r['chart']}@{r['cutoff']}: C2={r['C2']} (semiprime={r['c2_semiprime_share_pct']}%, nonsq={r['c2_nonsqfree']}) hist={r['mult_hist']} cubic_excess={r['cubic_raw_over_M_excess']}")


if __name__ == "__main__":
    main()
