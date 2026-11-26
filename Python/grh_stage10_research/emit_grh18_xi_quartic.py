#!/usr/bin/env python3
"""
Standalone GRH18 Generator & Verifier for Riemann xi(s) All-n Degree-4 Quartic Jensen Hyperbolicity:
  1. Verifies & emits XiAllNGe140QuarticTailTheorem.lean (25 zero-gap exact rational analytic regimes
     covering EVERY n >= 140 to infinity via 8.3x-sharpened BL + boosted MGF + two-sided V3).
  2. Computes, verifies & emits 7 pure-Nat P36 quartic prefix bands covering 1 <= n <= 139:
       - XiQuarticPrefixBands1To59.lean   (Q1: 1..19 unshifted; Q2: 20..39 S0=25; Q3: 40..59 S0=40)
       - XiQuarticPrefixBands60To99.lean  (Q4: 60..79 S0=52; Q5: 80..99 S0=64)
       - XiQuarticPrefixBands100To139.lean (Q6: 100..119 S0=74; Q7: 120..139 S0=84)
       - XiAllNQuarticJensenTheorem.lean  (capstone forall n : Nat)
"""
import math
import os
import sys
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

from probe_grh12_p36_cert import (
    P36, PI_LO36, PI_HI36, ceil_div, lo_mul36, hi_mul36, lo_sq36, hi_sq36,
    lo_pow36, hi_pow36, exp_pos36_small, exp_pos36_any, exp_neg36_bracket,
)
from emit_chi4_prefix_bands import (
    collect_leaves, format_nat_list, format_pair_list, format_mom_list,
)
from emit_grh15_xi_prefix_bands import (
    xi_band_packed36_win, xi_scaled_m4_check_and_hi36,
    xi_err_simp_hi36, xi_err_left_hi36, xi_err_right_hi36,
)
from emit_grh17b_chi12_quartic_prefix_bands import (
    pow_mul_list_lo36, pow_mul_list_hi36, find_quartic_nodes, format_node_list,
)


def frac_str(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator} / {f.denominator}"


def div8_exp_lo(y: Fraction, digits=5):
    x = y / 8
    s = sum((x ** k) / math.factorial(k) for k in range(9))
    scale = 10 ** digits
    bLo = Fraction(math.floor(float(s) * scale), scale)
    while bLo > s:
        bLo -= Fraction(1, scale)
    p = bLo ** 8
    lo = Fraction(math.floor(float(p) * 1000), 1000)
    while lo > p:
        lo -= Fraction(1, 1000)
    assert lo <= p and bLo <= s
    return bLo, lo


def div8_exp_hi(y: Fraction, digits=5):
    assert 0 <= y <= 8, f"y={float(y)} > 8 for div8!"
    x = y / 8
    s = sum((x ** k) / math.factorial(k) for k in range(9)) + (x ** 9) * Fraction(10, math.factorial(9) * 9)
    scale = 10 ** digits
    bHi = Fraction(math.ceil(float(s) * scale), scale)
    while bHi < s:
        bHi += Fraction(1, scale)
    p = bHi ** 8
    hi = Fraction(math.ceil(float(p) * 1000), 1000)
    while hi < p:
        hi += Fraction(1, 1000)
    assert p <= hi and s <= bHi
    return bHi, hi


def verify_xi_curv_pair(n0: int):
    lo, hi = 0.2, 5.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if 4 * math.pi * (mid ** 3) * math.exp(2 * mid) < 2 * n0:
            lo = mid
        else:
            hi = mid
    ustar = 0.5 * (lo + hi)
    uA = Fraction(math.floor(ustar * 1000), 1000)
    uB = uA + Fraction(1, 1000)
    bALo, eALo = div8_exp_lo(2 * uA)
    bAHi, eAHi = div8_exp_hi(2 * uA)
    bBLo, eBLo = div8_exp_lo(2 * uB)
    aLo = 4 * Fraction(31415, 10000)
    aHi = 4 * Fraction(31416, 10000)
    assert 2 * aHi * eAHi <= Fraction(4 * n0, 1) / (uA ** 3)
    assert Fraction(4 * n0, 1) / (uB ** 3) <= 2 * aLo * eBLo
    val_mid = Fraction(2 * n0, 1) / (uB ** 2) + aLo * eALo
    c_int = math.floor(float(val_mid))
    assert Fraction(c_int, 1) <= val_mid
    return c_int


def best_xi_mgf_sy(n0: int, c: int, y_min=Fraction(128, 100) ** 2):
    aHi = 4 * Fraction(31416, 10000)
    lo, hi = 1280, 4000
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        sy0 = Fraction(mid, 1000)
        bHi, eHi = div8_exp_hi(2 * sy0)
        lhs = aHi * eHi
        rhs = (Fraction(4 * n0 + 2, 1) / sy0 + 9 - Fraction(9, 1) / (c * y_min)) * (1 - Fraction(4, c))
        if lhs < rhs:
            best = (sy0, bHi, eHi)
            lo = mid + 1
        else:
            hi = mid - 1
    assert best is not None
    return best


def quartic_outer_exact(B: Fraction, psiN: Fraction, K3: Fraction, s: Fraction, is_left: bool):
    c0 = (s**4 - 12*s**2 + 12) + B*(6*s**2 - 12) + (B**2 + psiN*B) + 4*K3*B*(-s if is_left else s)
    c1 = (24*s**3 - 112*s) + B*(-12*s**3 + 96*s) + (B**2 + psiN*B)*(-4*s) + 4*K3*B*(3*s**2 - 6 if is_left else 6 - 3*s**2)
    c2 = (144*s**2 - 144) + B*(6*s**4 - 156*s**2 + 144) + (B**2 + psiN*B)*(6*s**2) + 4*K3*B*(-3*s**3 + 18*s if is_left else 3*s**3 - 18*s)
    c3 = 192*s + B*(72*s**3 - 288*s) + (B**2 + psiN*B)*(-4*s**3) + 4*K3*B*(s**4 - 18*s**2 if is_left else -s**4 + 18*s**2)
    c4 = B*(144*s**2) + (B**2 + psiN*B)*(s**4) + 4*K3*B*(6*s**3 if is_left else -6*s**3)
    return c0, c1, c2, c3, c4


def poly4_tail_exact(c0, c1, c2, c3, c4, t0):
    inner = c1 + max(Fraction(0), c2 * t0) + max(Fraction(0), c3 * t0**2) + max(Fraction(0), c4 * t0**3)
    return c0 + t0 * max(Fraction(0), inner)


def poly4_interval_exact(c0, c1, c2, c3, c4, t_lo, t_hi):
    v = c0
    for deg, ck in [(1, c1), (2, c2), (3, c3), (4, c4)]:
        v += ck * (t_hi**deg if ck >= 0 else t_lo**deg)
    return v


def compute_regime(name, nLo, nHi, c, sy_lo, sy_hi, sy_prev_lo):
    bl_div = 50
    NLo = Fraction(2 * nLo + 1, 1)
    inv_sq2n = Fraction(math.ceil(10000.0 / (bl_div * math.sqrt(2.0 * nLo))), 10000)
    assert 1 <= (bl_div ** 2) * (inv_sq2n ** 2) * (2 * nLo)
    bl_fac = 1 - Fraction(2, nLo) - inv_sq2n
    assert bl_fac > 0
    if nHi is not None:
        NHi = Fraction(2 * nHi + 1, 1)
        B_den = ((1 + 2 * sy_lo) + 9 * (sy_lo**2 - Fraction(1, c)) / NHi) * (1 - Fraction(4, c)) * bl_fac
    else:
        B_den = (1 + 2 * sy_lo) * (1 - Fraction(4, c)) * bl_fac
    B_hi = Fraction(math.ceil(10000.0 * float(4 / B_den)), 10000)
    assert 4 <= B_hi * B_den
    assert B_hi * ((NLo + 6) ** 2) < NLo * (NLo + 2)
    t_hi = Fraction(math.ceil(10000.0 / math.sqrt(float(NLo))), 10000)
    assert 1 <= (t_hi ** 2) * NLo
    if sy_hi is None:
        th, mode, bExp, eExp = Fraction(1, 1), "triv", None, None
        psiN_raw = Fraction(8 * (2 * nLo + 1), nLo)
        assert 1 <= sy_lo * (sy_lo - 1) * (1 - Fraction(4, c))
    else:
        found = None
        for k in range(1, 1000):
            th_try = Fraction(k, 1000)
            if th_try * sy_lo <= Fraction(102, 100):
                continue
            q_lo = 2 * (1 - th_try) * th_try * sy_lo**2 - 2 * sy_lo + 1
            q_hi = 2 * (1 - th_try) * th_try * sy_hi**2 - 2 * sy_hi + 1
            rhs = (th_try ** 2) * sy_lo * (th_try * sy_lo - 1) * (1 - Fraction(4, c))
            if q_lo <= 0 and q_hi <= 0:
                y_exp = 2 * (1 - th_try) * sy_lo
                if y_exp <= 8:
                    bE, eE = div8_exp_hi(y_exp)
                    if eE <= rhs:
                        found = (th_try, "anti", bE, eE)
                        break
            y_exp_b = 2 * (1 - th_try) * sy_hi
            if y_exp_b <= 8:
                bE, eE = div8_exp_hi(y_exp_b)
                if eE <= rhs:
                    found = (th_try, "box", bE, eE)
                    break
        assert found is not None, f"{name}: no theta"
        th, mode, bExp, eExp = found
        psiN_raw = Fraction(8 * (2 * nLo + 1), nLo) * (th ** 4) * (th * sy_hi - 1) / (th * sy_hi + 1)
    psiN = Fraction(math.ceil(10000.0 * float(psiN_raw)), 10000)
    spsi = Fraction(math.ceil(10000.0 * math.sqrt(float(psiN))), 10000)
    assert psiN <= spsi ** 2

    box_extra = None
    if nHi is None:
        t_lo, K3_left, K3_right = Fraction(0, 1), spsi, spsi
    else:
        NHi = Fraction(2 * nHi + 1, 1)
        t_lo = Fraction(math.floor(10000.0 / math.sqrt(float(NHi))), 10000)
        sqN_hi = Fraction(math.ceil(1000.0 * math.sqrt(float(NHi))), 1000)
        assert (t_lo ** 2) * NHi <= 1 and NHi <= sqN_hi ** 2
        den_L = (1 - Fraction(4, c)) * (Fraction(1, 2) + sy_lo) - Fraction(19, 6) * sy_hi / NLo
        num_L = sqN_hi * (4 / NLo + Fraction(4, c) + Fraction(19, 3) * sy_hi / NLo)
        assert den_L > 0
        K3_left = Fraction(math.ceil(1000.0 * float(num_L / den_L)), 1000)
        assert num_L <= K3_left * den_L
        inv_sq2n_p = Fraction(math.ceil(10000.0 / (bl_div * math.sqrt(2.0 * (nLo - 1)))), 10000)
        assert 1 <= (bl_div ** 2) * (inv_sq2n_p ** 2) * (2 * (nLo - 1))
        bl_fac_p = 1 - Fraction(2, nLo - 1) - inv_sq2n_p
        B_prev_den = (1 + 2 * sy_prev_lo) * (1 - Fraction(4, c)) * bl_fac_p
        B_prev = Fraction(math.ceil(10000.0 * float(4 / B_prev_den)), 10000)
        assert 4 <= B_prev * B_prev_den
        eta = Fraction(math.floor(10000.0 / math.sqrt(1.0 + float(B_prev) / (2 * nLo - 1))), 10000)
        assert (eta ** 2) * (1 + B_prev / (2 * nLo - 1)) <= 1
        F_p = (1 - Fraction(4, c)) * bl_fac_p

        def ratio_at(sv, w):
            lhs = (1 + 1 / NLo) + (2 + 2 / NLo) * sv + (9 / NLo) * (sv ** 2)
            rhs = ((1 - 2 / NLo) * (1 + 2 * eta * sv) + (9 * w) * ((eta ** 2) * (sv ** 2) - Fraction(1, c)) / NHi) * F_p
            return lhs / rhs

        w_use = Fraction(1, 1)
        R_max = Fraction(math.ceil(10000.0 * float(max(ratio_at(sy_lo, w_use), ratio_at(sy_hi, w_use)))), 10000)
        a2 = (9 / NLo) - R_max * F_p * (9 * w_use) * (eta ** 2) / NHi
        if a2 < 0:
            w_use = Fraction(math.floor(1000.0 * float(NHi / (NLo * R_max * F_p * (eta ** 2)))), 1000)
            w_use = min(Fraction(1, 1), max(Fraction(0, 1), w_use - Fraction(1, 100)))
            R_max = Fraction(math.ceil(10000.0 * float(max(ratio_at(sy_lo, w_use), ratio_at(sy_hi, w_use)))), 10000)
            a2 = (9 / NLo) - R_max * F_p * (9 * w_use) * (eta ** 2) / NHi
        assert 0 <= w_use <= 1 and a2 >= 0 and R_max >= 1
        K3_right = Fraction(math.ceil(1000.0 * float(sqN_hi * (R_max - 1))), 1000)
        assert sqN_hi * (R_max - 1) <= K3_right
        box_extra = dict(
            sy_prev_lo=sy_prev_lo, inv_sq2n_p=inv_sq2n_p, sqN_hi=sqN_hi, t_lo=t_lo,
            B_prev=B_prev, eta=eta, w=w_use, R_max=R_max, K3_left=K3_left, K3_right=K3_right,
        )

    best_s1, best_m1 = None, Fraction(10**9)
    for k in range(-48, -30):
        s1 = Fraction(k, 20)
        if 6 * t_hi >= -s1:
            continue
        c0 = quartic_outer_exact(Fraction(0), psiN, K3_left, s1, True)
        cB = quartic_outer_exact(B_hi, psiN, K3_left, s1, True)
        m1 = max(poly4_tail_exact(*c0, t_hi), poly4_tail_exact(*cB, t_hi)) if nHi is None else max(poly4_interval_exact(*c0, t_lo, t_hi), poly4_interval_exact(*cB, t_lo, t_hi))
        if m1 < best_m1:
            best_m1, best_s1 = m1, s1
    best_s3, best_m3 = None, Fraction(10**9)
    for k in range(28, 48):
        s3 = Fraction(k, 20)
        if s3 * t_hi >= 1:
            continue
        c0 = quartic_outer_exact(Fraction(0), psiN, K3_right, s3, False)
        cB = quartic_outer_exact(B_hi, psiN, K3_right, s3, False)
        m3 = max(poly4_tail_exact(*c0, t_hi), poly4_tail_exact(*cB, t_hi)) if nHi is None else max(poly4_interval_exact(*c0, t_lo, t_hi), poly4_interval_exact(*cB, t_lo, t_hi))
        if m3 < best_m3:
            best_m3, best_s3 = m3, s3
    assert best_m1 < 0 and best_m3 < 0, f"{name} FAIL m1={float(best_m1)} m3={float(best_m3)}"
    return dict(
        name=name, nLo=nLo, nHi=nHi, c=c, sy_lo=sy_lo, sy_hi=sy_hi,
        inv_sq2n=inv_sq2n, t_hi=t_hi, B_hi=B_hi, psiN=psiN, spsi=spsi,
        th=th, mode=mode, bExp=bExp, eExp=eExp, s1=best_s1, s3=best_s3, box=box_extra,
    )


def render_tail_call(reg, ind, hcurv_expr, hn_expr, hsy_lo_expr, hsy_hi_expr=None):
    sp = " " * ind
    L = []
    if reg["mode"] == "triv":
        L.append(
            f"{sp}refine xi_deg4_tail_regime (nLo := {reg['nLo']}) (c := {reg['c']}) (sy_lo := {frac_str(reg['sy_lo'])}) "
            f"(inv_sq2n := {frac_str(reg['inv_sq2n'])}) (t0 := {frac_str(reg['t_hi'])})"
        )
        L.append(
            f"{sp}  (B_hi := {frac_str(reg['B_hi'])}) (psiN := {frac_str(reg['psiN'])}) (spsi := {frac_str(reg['spsi'])}) "
            f"(s1 := {frac_str(reg['s1'])}) (s3 := {frac_str(reg['s3'])})"
        )
        L.append(
            f"{sp}  (by norm_num) {hn_expr} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)"
        )
        L.append(
            f"{sp}  (by norm_num) (by norm_num) (by norm_num) {hcurv_expr} {hsy_lo_expr} (by norm_num) (by norm_num) (by norm_num)"
        )
        L.append(f"{sp}  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}set y := xiPolyaMoments (n + 1) / xiPolyaMoments n")
        L.append(f"{sp}have hy_pos : 0 < y := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1")
        L.append(f"{sp}refine ⟨2 * (n : ℝ) / y ^ 2, by positivity, xi_h_inf_triv (by linarith) (by norm_num) {hcurv_expr} (by linarith) (by nlinarith), ?_⟩")
        L.append(f"{sp}rw [mul_div_cancel₀ _ (sq_pos_of_pos hy_pos).ne']")
        L.append(f"{sp}have : ({reg['nLo']} : ℝ) ≤ (n : ℝ) := by exact_mod_cast {hn_expr}")
        L.append(f"{sp}push_cast; linarith")
    else:
        y_var = frac_str(reg["sy_lo"]) if reg["mode"] == "anti" else frac_str(reg["sy_hi"])
        L.append(
            f"{sp}have he := exp_le_of_div8' (y := 2 * (1 - {frac_str(reg['th'])}) * ({y_var})) "
            f"(bHi := {frac_str(reg['bExp'])}) (hi := {frac_str(reg['eExp'])})"
        )
        L.append(f"{sp}  (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)")
        if reg["mode"] == "anti":
            hcond = f"(exp_cond_of_anti' ({frac_str(reg['sy_hi'])} : ℝ) (by norm_num) (by norm_num) (by norm_num) {hsy_lo_expr} {hsy_hi_expr} (by norm_num) (by norm_num) he (by norm_num))"
        else:
            hcond = f"(exp_cond_of_box' ({frac_str(reg['sy_hi'])} : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {hsy_lo_expr} {hsy_hi_expr} he (by norm_num))"
        L.append(
            f"{sp}exact xi_deg4_tail_regime (nLo := {reg['nLo']}) (c := {reg['c']}) (sy_lo := {frac_str(reg['sy_lo'])}) "
            f"(inv_sq2n := {frac_str(reg['inv_sq2n'])}) (t0 := {frac_str(reg['t_hi'])})"
        )
        L.append(
            f"{sp}  (B_hi := {frac_str(reg['B_hi'])}) (psiN := {frac_str(reg['psiN'])}) (spsi := {frac_str(reg['spsi'])}) "
            f"(s1 := {frac_str(reg['s1'])}) (s3 := {frac_str(reg['s3'])})"
        )
        L.append(f"{sp}  (by norm_num) {hn_expr} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        L.append(f"{sp}  (by norm_num) (by norm_num) (by norm_num) {hcurv_expr} {hsy_lo_expr} (by norm_num) (by norm_num) (by norm_num)")
        L.append(f"{sp}  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
        L.append(
            f"{sp}  (xi_H_spec_theta (nLo := {reg['nLo']}) (θ := {frac_str(reg['th'])}) (sy_lo := {frac_str(reg['sy_lo'])}) (sy_hi := {frac_str(reg['sy_hi'])}) "
            f"(by norm_num) {hn_expr} (by norm_num) (by norm_num) (by norm_num) {hcurv_expr} {hsy_lo_expr} {hsy_hi_expr} {hcond} (by norm_num))"
        )
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
        L.append(f"{sp}  (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))")
    return "\n".join(L)


def render_box_call(reg, ind, hcurv_p, hcurv_n, hn_lo, hn_hi, hsy_lo, hsy_hi, hsyp_lo):
    sp = " " * ind
    bx = reg["box"]
    y_var = frac_str(reg["sy_lo"]) if reg["mode"] == "anti" else frac_str(reg["sy_hi"])
    if reg["mode"] == "anti":
        hcond = f"(exp_cond_of_anti' ({frac_str(reg['sy_hi'])} : ℝ) (by norm_num) (by norm_num) (by norm_num) {hsy_lo} {hsy_hi} (by norm_num) (by norm_num) he (by norm_num))"
    else:
        hcond = f"(exp_cond_of_box' ({frac_str(reg['sy_hi'])} : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {hsy_lo} {hsy_hi} he (by norm_num))"
    L = [
        f"{sp}have he := exp_le_of_div8' (y := 2 * (1 - {frac_str(reg['th'])}) * ({y_var})) (bHi := {frac_str(reg['bExp'])}) (hi := {frac_str(reg['eExp'])})",
        f"{sp}  (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)",
        f"{sp}exact xi_deg4_box_regime (nLo := {reg['nLo']}) (nHi := {reg['nHi']}) (c := {reg['c']}) (sy_lo := {frac_str(reg['sy_lo'])}) (sy_hi := {frac_str(reg['sy_hi'])})",
        f"{sp}  (sy_prev_lo := {frac_str(bx['sy_prev_lo'])}) (inv_sq2n := {frac_str(reg['inv_sq2n'])}) (inv_sq2n_p := {frac_str(bx['inv_sq2n_p'])}) (sqN_hi := {frac_str(bx['sqN_hi'])})",
        f"{sp}  (t_lo := {frac_str(bx['t_lo'])}) (t_hi := {frac_str(reg['t_hi'])}) (B_hi := {frac_str(reg['B_hi'])}) (B_prev := {frac_str(bx['B_prev'])})",
        f"{sp}  (η := {frac_str(bx['eta'])}) (w := {frac_str(bx['w'])}) (R_max := {frac_str(bx['R_max'])}) (psiN := {frac_str(reg['psiN'])}) (K3_left := {frac_str(bx['K3_left'])}) (K3_right := {frac_str(bx['K3_right'])})",
        f"{sp}  (s1 := {frac_str(reg['s1'])}) (s3 := {frac_str(reg['s3'])})",
        f"{sp}  (by norm_num) {hn_lo} {hn_hi} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"{sp}  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"{sp}  {hcurv_p} {hsy_lo} {hsy_hi} {hsyp_lo} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"{sp}  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"{sp}  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        f"{sp}  (xi_H_spec_theta (nLo := {reg['nLo']}) (θ := {frac_str(reg['th'])}) (sy_lo := {frac_str(reg['sy_lo'])}) (sy_hi := {frac_str(reg['sy_hi'])}) (by norm_num) {hn_lo} (by norm_num)",
        f"{sp}    (by norm_num) (by norm_num) {hcurv_n} {hsy_lo} {hsy_hi} {hcond} (by norm_num))",
        f"{sp}  (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))",
        f"{sp}  (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))",
        f"{sp}  (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))",
        f"{sp}  (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))",
    ]
    return "\n".join(L)


def render_mgf_have(var, n0, c, mgf_tuple, hcurv_expr, hn_expr, ind, is_prev=False):
    sp = " " * ind
    sy0, bHi, eHi = mgf_tuple
    if is_prev:
        return (
            f"{sp}have {var} : ({frac_str(sy0)} : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by\n"
            f"{sp}  simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := {n0}) (c := {c}) (sy0 := {frac_str(sy0)}) (eHi := {frac_str(eHi)})\n"
            f"{sp}    (by norm_num) {hn_expr} (by norm_num) (by norm_num) {hcurv_expr}\n"
            f"{sp}    (exp_le_of_div8' (bHi := {frac_str(bHi)}) (by norm_num) (by norm_num)\n"
            f"{sp}      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)"
        )
    return (
        f"{sp}have {var} : ({frac_str(sy0)} : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := {n0}) (c := {c}) (sy0 := {frac_str(sy0)}) (eHi := {frac_str(eHi)})\n"
        f"{sp}  (by norm_num) {hn_expr} (by norm_num) (by norm_num) {hcurv_expr}\n"
        f"{sp}  (exp_le_of_div8' (bHi := {frac_str(bHi)}) (by norm_num) (by norm_num)\n"
        f"{sp}    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)"
    )


def emit_xi_tail_theorem():
    curvs = {n0: verify_xi_curv_pair(n0) for n0 in [139, 140, 159, 199, 299, 499, 799, 1199, 2400]}
    mgfs = {}
    for n0, c_key in [(139, 139), (140, 139), (159, 159), (160, 159), (199, 199), (200, 199),
                      (299, 299), (300, 299), (499, 499), (500, 499), (799, 799), (800, 799),
                      (1199, 1199), (1200, 1199), (2400, 2400)]:
        mgfs[n0] = best_xi_mgf_sy(n0, curvs[c_key])

    R = {}
    specs = [
        ("XA1", 140, None, curvs[140], Fraction(10, 1), None, None),
        ("XA2", 140, None, curvs[140], Fraction(13, 2), Fraction(10, 1), None),
        ("XA3", 140, None, curvs[140], Fraction(9, 2), Fraction(13, 2), None),
        ("XA4", 140, None, curvs[140], Fraction(7, 2), Fraction(9, 2), None),
        ("XB0", 2400, None, curvs[2400], Fraction(14, 5), Fraction(7, 2), None),
        ("XB1", 2400, None, curvs[2400], mgfs[2400][0], Fraction(14, 5), None),
        ("XC0a", 1200, 2400, curvs[1199], Fraction(14, 5), Fraction(7, 2), mgfs[1199][0]),
        ("XC0b", 500, 1200, curvs[499], Fraction(14, 5), Fraction(7, 2), mgfs[499][0]),
        ("XC0c", 200, 500, curvs[199], Fraction(14, 5), Fraction(7, 2), mgfs[199][0]),
        ("XC0d", 140, 200, curvs[139], Fraction(14, 5), Fraction(7, 2), mgfs[139][0]),
        ("XC1a", 1200, 2400, curvs[1199], mgfs[1200][0], Fraction(14, 5), mgfs[1199][0]),
        ("XC1b", 800, 1200, curvs[799], mgfs[800][0], Fraction(14, 5), mgfs[799][0]),
        ("XC1c", 500, 800, curvs[499], mgfs[500][0], Fraction(14, 5), mgfs[499][0]),
        ("XC2a", 300, 500, curvs[299], Fraction(11, 5), Fraction(14, 5), mgfs[299][0]),
        ("XC2b", 300, 500, curvs[299], mgfs[300][0], Fraction(11, 5), mgfs[299][0]),
        ("XC3a", 200, 300, curvs[199], Fraction(11, 5), Fraction(14, 5), mgfs[199][0]),
        ("XC3b", 200, 300, curvs[199], Fraction(2, 1), Fraction(11, 5), mgfs[199][0]),
        ("XC3c", 200, 300, curvs[199], mgfs[200][0], Fraction(2, 1), mgfs[199][0]),
        ("XC4a", 160, 200, curvs[159], Fraction(11, 5), Fraction(14, 5), mgfs[159][0]),
        ("XC4b", 160, 200, curvs[159], Fraction(19, 10), Fraction(11, 5), mgfs[159][0]),
        ("XC4c", 160, 200, curvs[159], mgfs[160][0], Fraction(19, 10), mgfs[159][0]),
        ("XC5a", 140, 160, curvs[139], Fraction(11, 5), Fraction(14, 5), mgfs[139][0]),
        ("XC5b", 140, 160, curvs[139], Fraction(19, 10), Fraction(11, 5), mgfs[139][0]),
        ("XC5c", 140, 160, curvs[139], Fraction(7, 4), Fraction(19, 10), mgfs[139][0]),
        ("XC5d", 140, 160, curvs[139], mgfs[140][0], Fraction(7, 4), mgfs[139][0]),
    ]
    for sp in specs:
        R[sp[0]] = compute_regime(*sp)
    print(f"Verified all {len(R)} GRH18 analytic regimes covering n >= 140 to infinity!")

    src = f"""module

public import RiemannHypothesis.Research.XiQuarticTailEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiSharpBLAndFourthMoment
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticTailEngine

@[expose] public section

-- ============================================================================
-- ALL 25 VERIFIED ANALYTIC REGIMES COVERING EVERY `n ≥ 140` TO `∞` (`ξ(s)`)
-- ============================================================================

private theorem xi_deg4_tail_XA1_XA4 {{n : ℕ}} (hn : 140 ≤ n)
    (hsy : (7 / 2 : ℝ) ≤ Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hcurv := xi_curv_331 hn
  by_cases h10 : (10 : ℝ) ≤ sy
  · -- Regime XA1: `n ≥ 140`, `sy ≥ 10`
{render_tail_call(R['XA1'], 4, 'hcurv', 'hn', 'h10')}
  · by_cases h65 : (13 / 2 : ℝ) ≤ sy
    · -- Regime XA2: `n ≥ 140`, `sy ∈ [13/2, 10]`
{render_tail_call(R['XA2'], 6, 'hcurv', 'hn', 'h65', '(by linarith)')}
    · by_cases h45 : (9 / 2 : ℝ) ≤ sy
      · -- Regime XA3: `n ≥ 140`, `sy ∈ [9/2, 13/2]`
{render_tail_call(R['XA3'], 8, 'hcurv', 'hn', 'h45', '(by linarith)')}
      · -- Regime XA4: `n ≥ 140`, `sy ∈ [7/2, 9/2]`
{render_tail_call(R['XA4'], 8, 'hcurv', 'hn', 'hsy', '(by linarith)')}

private theorem xi_deg4_tail_XB0_XB1 {{n : ℕ}} (hn : 2400 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  by_cases h35 : (7 / 2 : ℝ) ≤ sy
  · exact xi_deg4_tail_XA1_XA4 (by linarith) h35
  · have hcurv := xi_curv_1881 hn
{render_mgf_have('hsy_lo', 2400, 1881, mgfs[2400], 'hcurv', 'hn', 4)}
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XB0: `n ≥ 2400`, `sy ∈ [14/5, 7/2]`
{render_tail_call(R['XB0'], 6, 'hcurv', 'hn', 'h28', '(by linarith)')}
    · -- Regime XB1: `n ≥ 2400`, `sy ∈ [701/250, 14/5]`
{render_tail_call(R['XB1'], 6, 'hcurv', 'hn', 'hsy_lo', '(by linarith)')}

private theorem xi_deg4_box_500_to_2400 {{n : ℕ}} (hn_lo : 500 ≤ n) (hn_hi : n ≤ 2400)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h1200 : 1200 ≤ n
  · have hcurv_p := xi_curv_1197 (show 1199 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_1197 (show 1199 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 1199, 1197, mgfs[1199], 'hcurv_p', '(by linarith)', 4, is_prev=True)}
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XC0a: `1200 ≤ n ≤ 2400`, `sy ∈ [14/5, 7/2]`
{render_box_call(R['XC0a'], 6, 'hcurv_p', 'hcurv_n', 'h1200', 'hn_hi', 'h28', 'hsy_hi', 'hsyp_lo')}
    · -- Regime XC1a: `1200 ≤ n ≤ 2400`, `sy ∈ [314/125, 14/5]`
{render_mgf_have('hsy_lo', 1200, 1197, mgfs[1200], 'hcurv_n', 'h1200', 6)}
{render_box_call(R['XC1a'], 6, 'hcurv_p', 'hcurv_n', 'h1200', 'hn_hi', 'hsy_lo', '(by linarith)', 'hsyp_lo')}
  · have hn1200 : n ≤ 1200 := by linarith
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XC0b: `500 ≤ n ≤ 1200`, `sy ∈ [14/5, 7/2]`
      have hcurv_p := xi_curv_693 (show 499 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_693 (show 499 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 499, 693, mgfs[499], 'hcurv_p', '(by linarith)', 6, is_prev=True)}
{render_box_call(R['XC0b'], 6, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn1200', 'h28', 'hsy_hi', 'hsyp_lo')}
    · by_cases h800 : 800 ≤ n
      · -- Regime XC1b: `800 ≤ n ≤ 1200`, `sy ∈ [469/200, 14/5]`
        have hcurv_p := xi_curv_926 (show 799 ≤ n - 1 by linarith)
        have hcurv_n := xi_curv_926 (show 799 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 799, 926, mgfs[799], 'hcurv_p', '(by linarith)', 8, is_prev=True)}
{render_mgf_have('hsy_lo', 800, 926, mgfs[800], 'hcurv_n', 'h800', 8)}
{render_box_call(R['XC1b'], 8, 'hcurv_p', 'hcurv_n', 'h800', 'hn1200', 'hsy_lo', '(by linarith)', 'hsyp_lo')}
      · -- Regime XC1c: `500 ≤ n ≤ 800`, `sy ∈ [2153/1000, 14/5]`
        have hcurv_p := xi_curv_693 (show 499 ≤ n - 1 by linarith)
        have hcurv_n := xi_curv_693 (show 499 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 499, 693, mgfs[499], 'hcurv_p', '(by linarith)', 8, is_prev=True)}
{render_mgf_have('hsy_lo', 500, 693, mgfs[500], 'hcurv_n', 'hn_lo', 8)}
{render_box_call(R['XC1c'], 8, 'hcurv_p', 'hcurv_n', 'hn_lo', '(by linarith)', 'hsy_lo', '(by linarith)', 'hsyp_lo')}

private theorem xi_deg4_box_200_to_500 {{n : ℕ}} (hn_lo : 200 ≤ n) (hn_hi : n ≤ 500)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h28 : (14 / 5 : ℝ) ≤ sy
  · -- Regime XC0c: `200 ≤ n ≤ 500`, `sy ∈ [14/5, 7/2]`
    have hcurv_p := xi_curv_404 (show 199 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_404 (show 199 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 199, 404, mgfs[199], 'hcurv_p', '(by linarith)', 4, is_prev=True)}
{render_box_call(R['XC0c'], 4, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn_hi', 'h28', 'hsy_hi', 'hsyp_lo')}
  · by_cases h300 : 300 ≤ n
    · have hcurv_p := xi_curv_511 (show 299 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_511 (show 299 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 299, 511, mgfs[299], 'hcurv_p', '(by linarith)', 6, is_prev=True)}
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC2a: `300 ≤ n ≤ 500`, `sy ∈ [11/5, 14/5]`
{render_box_call(R['XC2a'], 8, 'hcurv_p', 'hcurv_n', 'h300', 'hn_hi', 'h22', '(by linarith)', 'hsyp_lo')}
      · -- Regime XC2b: `300 ≤ n ≤ 500`, `sy ∈ [1949/1000, 11/5]`
{render_mgf_have('hsy_lo', 300, 511, mgfs[300], 'hcurv_n', 'h300', 8)}
{render_box_call(R['XC2b'], 8, 'hcurv_p', 'hcurv_n', 'h300', 'hn_hi', 'hsy_lo', '(by linarith)', 'hsyp_lo')}
    · have hn300 : n ≤ 300 := by linarith
      have hcurv_p := xi_curv_404 (show 199 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_404 (show 199 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 199, 404, mgfs[199], 'hcurv_p', '(by linarith)', 6, is_prev=True)}
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC3a: `200 ≤ n ≤ 300`, `sy ∈ [11/5, 14/5]`
{render_box_call(R['XC3a'], 8, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn300', 'h22', '(by linarith)', 'hsyp_lo')}
      · by_cases h20 : (2 : ℝ) ≤ sy
        · -- Regime XC3b: `200 ≤ n ≤ 300`, `sy ∈ [2, 11/5]`
{render_box_call(R['XC3b'], 10, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn300', 'h20', '(by linarith)', 'hsyp_lo')}
        · -- Regime XC3c: `200 ≤ n ≤ 300`, `sy ∈ [1791/1000, 2]`
{render_mgf_have('hsy_lo', 200, 404, mgfs[200], 'hcurv_n', 'hn_lo', 10)}
{render_box_call(R['XC3c'], 10, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn300', 'hsy_lo', '(by linarith)', 'hsyp_lo')}

private theorem xi_deg4_box_140_to_200 {{n : ℕ}} (hn_lo : 140 ≤ n) (hn_hi : n ≤ 200)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h28 : (14 / 5 : ℝ) ≤ sy
  · -- Regime XC0d: `140 ≤ n ≤ 200`, `sy ∈ [14/5, 7/2]`
    have hcurv_p := xi_curv_330 (show 139 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_330 (show 139 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 139, 330, mgfs[139], 'hcurv_p', '(by linarith)', 4, is_prev=True)}
{render_box_call(R['XC0d'], 4, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn_hi', 'h28', 'hsy_hi', 'hsyp_lo')}
  · by_cases h160 : 160 ≤ n
    · have hcurv_p := xi_curv_356 (show 159 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_356 (show 159 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 159, 356, mgfs[159], 'hcurv_p', '(by linarith)', 6, is_prev=True)}
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC4a: `160 ≤ n ≤ 200`, `sy ∈ [11/5, 14/5]`
{render_box_call(R['XC4a'], 8, 'hcurv_p', 'hcurv_n', 'h160', 'hn_hi', 'h22', '(by linarith)', 'hsyp_lo')}
      · by_cases h19 : (19 / 10 : ℝ) ≤ sy
        · -- Regime XC4b: `160 ≤ n ≤ 200`, `sy ∈ [19/10, 11/5]`
{render_box_call(R['XC4b'], 10, 'hcurv_p', 'hcurv_n', 'h160', 'hn_hi', 'h19', '(by linarith)', 'hsyp_lo')}
        · -- Regime XC4c: `160 ≤ n ≤ 200`, `sy ∈ [341/200, 19/10]`
{render_mgf_have('hsy_lo', 160, 356, mgfs[160], 'hcurv_n', 'h160', 10)}
{render_box_call(R['XC4c'], 10, 'hcurv_p', 'hcurv_n', 'h160', 'hn_hi', 'hsy_lo', '(by linarith)', 'hsyp_lo')}
    · have hn160 : n ≤ 160 := by linarith
      have hcurv_p := xi_curv_330 (show 139 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_330 (show 139 ≤ n by linarith)
{render_mgf_have('hsyp_lo', 139, 330, mgfs[139], 'hcurv_p', '(by linarith)', 6, is_prev=True)}
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC5a: `140 ≤ n ≤ 160`, `sy ∈ [11/5, 14/5]`
{render_box_call(R['XC5a'], 8, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn160', 'h22', '(by linarith)', 'hsyp_lo')}
      · by_cases h19 : (19 / 10 : ℝ) ≤ sy
        · -- Regime XC5b: `140 ≤ n ≤ 160`, `sy ∈ [19/10, 11/5]`
{render_box_call(R['XC5b'], 10, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn160', 'h19', '(by linarith)', 'hsyp_lo')}
        · by_cases h175 : (7 / 4 : ℝ) ≤ sy
          · -- Regime XC5c: `140 ≤ n ≤ 160`, `sy ∈ [7/4, 19/10]`
{render_box_call(R['XC5c'], 12, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn160', 'h175', '(by linarith)', 'hsyp_lo')}
          · -- Regime XC5d: `140 ≤ n ≤ 160`, `sy ∈ [331/200, 7/4]`
{render_mgf_have('hsy_lo', 140, 330, mgfs[140], 'hcurv_n', 'hn_lo', 12)}
{render_box_call(R['XC5d'], 12, 'hcurv_p', 'hcurv_n', 'hn_lo', 'hn160', 'hsy_lo', '(by linarith)', 'hsyp_lo')}

/-- **`GRH18` UNCONDITIONAL ALL-`n ≥ 140` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY THEOREM (RIEMANN `ξ(s)`):**
    For EVERY `n ≥ 140`, `J^{{4,n}}_ξ(X)` has 4 distinct real roots. -/
theorem xi_all_n_ge_140_deg4_jensen_hyperbolic (n : ℕ) (hn : 140 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  by_cases h2400 : 2400 ≤ n
  · exact xi_deg4_tail_XB0_XB1 h2400
  · have hn2400 : n ≤ 2400 := by linarith
    by_cases h35 : (7 / 2 : ℝ) ≤ Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
    · exact xi_deg4_tail_XA1_XA4 hn h35
    · by_cases h500 : 500 ≤ n
      · exact xi_deg4_box_500_to_2400 h500 hn2400 (by linarith)
      · by_cases h200 : 200 ≤ n
        · exact xi_deg4_box_200_to_500 h200 (by linarith) (by linarith)
        · exact xi_deg4_box_140_to_200 hn (by linarith) (by linarith)

end

#print axioms xi_all_n_ge_140_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem
"""
    return src


# ============================================================================
# PART 2: PURE-NAT P36 QUARTIC PREFIX BANDS Q1..Q7 (n = 1..139)
# ============================================================================

def lo_pow36_split(eL, e128L, k):
    return lo_mul36(lo_pow36(7, e128L, k // 128), lo_pow36(7, eL, k % 128))


def hi_pow36_split(eH, e128H, k):
    return hi_mul36(hi_pow36(7, e128H, k // 128), hi_pow36(7, eH, k % 128))


def exp_signed36(S0, xL, xH):
    sN = S0 * P36
    if sN <= xL:
        return exp_neg36_bracket(xL - sN, xH - sN)
    elif xH <= sN:
        return exp_pos36_any(sN - xH, sN - xL)
    else:
        return (exp_neg36_bracket(0, xH - sN)[0], exp_pos36_any(0, sN - xL)[1])


def xi_phi_node36_shift(S0, eA12L, eA12H, eA2L, eA2H, eL, eH, e128L, e128H, i):
    e12L = lo_mul36(eA12L, lo_pow36_split(eL, e128L, i))
    e12H = hi_mul36(eA12H, hi_pow36_split(eH, e128H, i))
    e2L = lo_mul36(eA2L, lo_pow36_split(eL, e128L, 4 * i))
    e2H = hi_mul36(eA2H, hi_pow36_split(eH, e128H, 4 * i))
    xL = lo_mul36(PI_LO36, e2L)
    xH = hi_mul36(PI_HI36, e2H)
    ex1 = exp_signed36(S0, xL, xH)
    ex4 = exp_signed36(S0, 4 * xL, 4 * xH)
    ex9 = exp_signed36(S0, 9 * xL, 9 * xH)
    ex13H = hi_mul36(ex1[1], exp_neg36_bracket(12 * xL, 12 * xH)[1])
    t1L = lo_mul36(lo_mul36(xL, max(0, 4 * xL - 6 * P36)), ex1[0])
    t1H = hi_mul36(hi_mul36(xH, max(0, 4 * xH - 6 * P36)), ex1[1])
    t2L = lo_mul36(lo_mul36(4 * xL, max(0, 4 * (4 * xL) - 6 * P36)), ex4[0])
    t2H = hi_mul36(hi_mul36(4 * xH, max(0, 4 * (4 * xH) - 6 * P36)), ex4[1])
    t3L = lo_mul36(lo_mul36(9 * xL, max(0, 4 * (9 * xL) - 6 * P36)), ex9[0])
    t3H = hi_mul36(hi_mul36(9 * xH, max(0, 4 * (9 * xH) - 6 * P36)), ex9[1])
    return 2 * lo_mul36(e12L, t1L + t2L + t3L), 2 * hi_mul36(e12H, t1H + t2H + t3H + ex13H)


def xi_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, e128L, e128H, i):
    uN = aN + i * hN
    phi = xi_phi_node36_shift(S0, eA12L, eA12H, eA2L, eA2H, eL, eH, e128L, e128H, i)
    wLo = (cDen * uN) // cNum
    wHi = ceil_div(cDen * uN, cNum)
    return (
        pow_mul_list_lo36(lo_sq36(wLo), phi[0], m, lo_pow36(9, wLo, 2 * kStart))
        + pow_mul_list_hi36(hi_sq36(wHi), phi[1], m, hi_pow36(9, wHi, 2 * kStart))
    )


def exp_pos36_hi2(xHi):
    wHi = (xHi + 15) // 16
    s, p, f = P36, P36, 1
    for d in range(8):
        p = hi_mul36(p, wHi)
        f = f * (d + 1)
        s = s + (p + (f - 1)) // f
    s += 10 ** 23
    return hi_sq36(hi_sq36(hi_sq36(hi_sq36(s))))


def fused_tangent_pow36(pwr, cNum, cDen, expoHi, lamLo):
    qE = exp_pos36_hi2(ceil_div(expoHi, pwr))
    base = ceil_div(1000 * pwr * cDen * qE * P36, 2718 * cNum * lamLo)
    return hi_pow36(9, base, pwr)


def xi_scaled_m4_check_and_hi36_fused(S0, k, cNum, cDen, u0N, utN, e2Lo, e2Hi, e2tLo, e2tHi):
    twoA = 2 * lo_mul36(PI_LO36, e2Lo)
    expoHi = hi_mul36(PI_HI36, hi_mul36(2 * u0N - P36, e2Hi)) + S0 * P36
    lamT = (7 * lo_mul36(PI_LO36, e2tLo)) // 2
    tailExpoHi = ceil_div(7 * hi_mul36(PI_HI36, hi_mul36(2 * utN - P36, e2tHi)), 4) + S0 * P36
    ok = (
        3 <= k and 0 < cNum and 0 < cDen and 2 * k < 512
        and P36 // 2 <= u0N <= 3 * P36 and P36 // 2 <= utN <= 3 * P36
        and (25 * P36) // 2 < twoA and expoHi <= 2 * (2 * k - 4) * P36
        and 0 < lamT and tailExpoHi <= 2 * (2 * k - 4) * P36
    )
    if not ok:
        return False, 0
    lam1 = twoA - (5 * P36) // 2; lam2 = twoA - (9 * P36) // 2; lam3 = twoA - (13 * P36) // 2
    lam4 = twoA - (17 * P36) // 2; lam5 = twoA - (21 * P36) // 2; lam6 = twoA - (25 * P36) // 2
    pi1 = PI_HI36; pi2 = hi_sq36(pi1); pi3 = hi_mul36(pi2, pi1)
    pi4 = hi_sq36(pi2); pi5 = hi_mul36(pi4, pi1); pi6 = hi_sq36(pi3)
    tpM = lambda p, l: fused_tangent_pow36(p, cNum, cDen, expoHi, l)
    tpT = lambda p: fused_tangent_pow36(p, cNum, cDen, tailExpoHi, lamT)
    f0 = lambda p: 12 * hi_mul36(pi1, tpM(p, lam1)) + 8 * hi_mul36(pi2, tpM(p, lam2)) + 53 * tpT(p)
    f1 = lambda p: 30 * hi_mul36(pi1, tpM(p, lam1)) + 60 * hi_mul36(pi2, tpM(p, lam2)) + 16 * hi_mul36(pi3, tpM(p, lam3)) + 649 * tpT(p)
    f2 = lambda p: 75 * hi_mul36(pi1, tpM(p, lam1)) + 330 * hi_mul36(pi2, tpM(p, lam2)) + 224 * hi_mul36(pi3, tpM(p, lam3)) + 32 * hi_mul36(pi4, tpM(p, lam4)) + 11163 * tpT(p)
    f3 = lambda p: 188 * hi_mul36(pi1, tpM(p, lam1)) + 1635 * hi_mul36(pi2, tpM(p, lam2)) + 2116 * hi_mul36(pi3, tpM(p, lam3)) + 720 * hi_mul36(pi4, tpM(p, lam4)) + 64 * hi_mul36(pi5, tpM(p, lam5)) + 247249 * tpT(p)
    f4 = lambda p: 469 * hi_mul36(pi1, tpM(p, lam1)) + 7733 * hi_mul36(pi2, tpM(p, lam2)) + 17024 * hi_mul36(pi3, tpM(p, lam3)) + 10352 * hi_mul36(pi4, tpM(p, lam4)) + 2112 * hi_mul36(pi5, tpM(p, lam5)) + 128 * hi_mul36(pi6, tpM(p, lam6)) + 6697879 * tpT(p)
    m = 2 * k
    t0 = ceil_div(m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4) * (cDen ** 4), cNum ** 4)
    t1 = ceil_div(4 * m * (m - 1) * (m - 2) * f1(m - 3) * (cDen ** 3), cNum ** 3)
    t2 = ceil_div(6 * m * (m - 1) * f2(m - 2) * (cDen ** 2), cNum ** 2)
    t3 = ceil_div(4 * m * f3(m - 1) * cDen, cNum)
    return True, t0 + t1 + t2 + t3 + f4(m)


def build_simpson_tree(N, g_vals, fuel, start, length, leaf_fuel):
    m_vec = len(g_vals[0])
    if length == 0:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 0, "val": [0] * m_vec}
    if length == 1:
        i = start
        w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 1, "val": [w * x for x in g_vals[i]]}
    if fuel <= leaf_fuel:
        acc = [0] * m_vec
        for i in range(start, start + length):
            w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
            gi = g_vals[i]
            for j in range(m_vec):
                acc[j] += w * gi[j]
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": length, "val": acc}
    half = length // 2
    left = build_simpson_tree(N, g_vals, fuel - 1, start, half, leaf_fuel)
    right = build_simpson_tree(N, g_vals, fuel - 1, start + half, length - half, leaf_fuel)
    return {
        "kind": "node", "fuel": fuel, "start": start, "len": length,
        "left": left, "right": right,
        "val": [a + b for a, b in zip(left["val"], right["val"])],
    }


def compute_xi_quartic_band(name, kStart, nHi, cNum, cDen, aCent, bCent, N, fuel, leaf_fuel, wide=True, S0=0):
    kEnd = nHi + 4
    m = kEnd - kStart + 1
    aN = aCent * (P36 // 100)
    bN = bCent * (P36 // 100)
    assert 2 * N + 1 <= (1 << fuel)
    assert (bN - aN) % (4 * N) == 0
    half_hN = (bN - aN) // (4 * N)
    hN = 2 * half_hN
    assert half_hN <= P36 // 16
    eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
    eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
    eL, eH = exp_pos36_small(half_hN, half_hN)
    e128L, e128H = lo_pow36(8, eL, 128), hi_pow36(8, eH, 128)
    if wide:
        assert 8 * N < (1 << 14) and aN > 0 and S0 <= 128
        g_vals = [
            xi_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, e128L, e128H, i)
            for i in range(2 * N + 1)
        ]
    else:
        assert 8 * N < (1 << 13)
        g_vals = [
            xi_band_packed36_win(kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
            for i in range(2 * N + 1)
        ]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]

    e2BLo, _ = exp_pos36_any(2 * bN, 2 * bN)
    xBLoN = lo_mul36(PI_LO36, e2BLo)
    e45BHiN = exp_pos36_any((9 * bN) // 2, (9 * bN + 1) // 2)[1]
    if wide:
        xALoN = lo_mul36(PI_LO36, eA2L)
        xAHiN = hi_mul36(PI_HI36, eA2H)
        e45AHiN = exp_pos36_any((9 * aN) // 2, (9 * aN + 1) // 2)[1]
        eShiftAHiN = exp_signed36(S0, xALoN, xAHiN)[1]
        assert S0 * P36 <= xBLoN
        half_diff = (xBLoN - S0 * P36) // 2
        eHalfHiN = exp_neg36_bracket(half_diff, half_diff + 1)[1]
        eNegxBHiN = 0
    else:
        xALoN = xAHiN = e45AHiN = eShiftAHiN = eHalfHiN = 0
        eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    mLo, mHi = {}, {}
    worst_rel = 0.0
    for r in range(m):
        k = kStart + r
        sLo = (sumVec[r] * hN) // (3 * P36)
        sHi = (sumVec[m + r] * hN + (3 * P36 - 1)) // (3 * P36)
        best = None
        for u0 in range(64, 210, 2):
            u0N = u0 * (P36 // 100)
            e2 = exp_pos36_any(2 * u0N, 2 * u0N)
            ut = max(55, u0 - 30)
            utN = ut * (P36 // 100)
            e2t = exp_pos36_any(2 * utN, 2 * utN)
            if wide:
                ok, val = xi_scaled_m4_check_and_hi36_fused(S0, k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
            else:
                ok, val = xi_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
            if ok and (best is None or val < best[0]):
                best = (val, u0, ut, e2, e2t)
        assert best is not None, f"{name}: no u0/ut at k={k}"
        M4Hi, u0, ut, e2, e2t = best
        errS = xi_err_simp_hi36(M4Hi, bN - aN, hN)
        if wide:
            assert 2 * xAHiN <= (2 * k * P36 * P36) // aN + (9 * P36) // 2
            acPow = hi_pow36(9, ceil_div(cDen * aN, cNum), 2 * k)
            errL = 125 * hi_mul36(hi_mul36(hi_mul36(aN, acPow), e45AHiN), eShiftAHiN)
            rateLoN = 2 * xBLoN - ((9 * P36) // 2 + ceil_div(2 * k * P36 * P36, bN))
            assert rateLoN > 0
            bcPow = hi_pow36(9, ceil_div(cDen * bN, cNum), 2 * k)
            errR = ceil_div(125 * hi_mul36(hi_mul36(hi_mul36(bcPow, e45BHiN), eHalfHiN), eHalfHiN) * P36, rateLoN)
        else:
            errL = xi_err_left_hi36(k, aN, cNum, cDen)
            errR = xi_err_right_hi36(k, bN, cNum, cDen, xBLoN, e45BHiN, eNegxBHiN)
        assert errS < sLo, f"{name}: errS >= sLo at k={k}"
        mLo[k] = sLo - errS
        mHi[k] = sHi + errS + errL + errR
        worst_rel = max(worst_rel, (mHi[k] - mLo[k]) / mLo[k])
        u0s.append(u0); uts.append(ut); e2s.append(e2); e2ts.append(e2t)
        moms.append((True, mLo[k], mHi[k]))

    nodes = [
        find_quartic_nodes(
            n, mLo[n], mHi[n], mLo[n + 1], mHi[n + 1], mLo[n + 2], mHi[n + 2],
            mLo[n + 3], mHi[n + 3], mLo[n + 4], mHi[n + 4],
        )
        for n in range(kStart, nHi + 1)
    ]
    max_q = max(nd[3] for nd in nodes)
    print(
        f"[{name}] n={kStart}..{nHi} (k={kStart}..{kEnd}) PASS | wide={wide} S0={S0} N={N} fuel={fuel} "
        f"leaves={len(leaves)} max_leaf={max(lf['len'] for lf in leaves)} worst_rel={worst_rel:.2e} max_q={max_q}"
    )
    return {
        "name": name, "prefix": name.lower(), "wide": wide, "S0": S0,
        "kStart": kStart, "nHi": nHi, "kEnd": kEnd, "m": m,
        "cNum": cNum, "cDen": cDen, "aN": aN, "bN": bN, "hN": hN, "half_hN": half_hN,
        "N": N, "fuel": fuel, "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H), "eH": (eL, eH), "e128": (e128L, e128H),
        "xALoN": xALoN, "xAHiN": xAHiN, "e45AHiN": e45AHiN, "eShiftAHiN": eShiftAHiN,
        "xBLoN": xBLoN, "e45BHiN": e45BHiN, "eHalfHiN": eHalfHiN, "eNegxBHiN": eNegxBHiN,
        "u0s": u0s, "uts": uts, "e2s": e2s, "e2ts": e2ts, "moms": moms, "nodes": nodes,
        "leaves": leaves, "tree": tree, "sumVec": sumVec,
    }


def render_xi_quartic_band_section(band):
    p = band["prefix"]
    wide, S0 = band["wide"], band["S0"]
    kStart, nHi, m, N, fuel = band["kStart"], band["nHi"], band["m"], band["N"], band["fuel"]
    aN, bN, hN, half_hN = band["aN"], band["bN"], band["hN"], band["half_hN"]
    cNum, cDen = band["cNum"], band["cDen"]
    eA12L, eA12H = band["eA12"]
    eA2L, eA2H = band["eA2"]
    eL, eH = band["eH"]
    e128L, e128H = band["e128"]
    xALoN, xAHiN, e45AHiN, eShiftAHiN = band["xALoN"], band["xAHiN"], band["e45AHiN"], band["eShiftAHiN"]
    xBLoN, e45BHiN, eHalfHiN, eNegxBHiN = band["xBLoN"], band["e45BHiN"], band["eHalfHiN"], band["eNegxBHiN"]

    lines = [f"-- Band {band['name']}: n = {kStart}..{nHi} (N = {N}, m = {m}, c = {cNum}/{cDen}, wide = {wide}, S0 = {S0})"]
    if wide:
        lines.append(
            f"private abbrev {p}G : ℕ → List ℕ := xiBandPacked36Shift {S0} {kStart} {m} {aN} {hN} {cNum} {cDen} "
            f"{eA12L} {eA12H} {eA2L} {eA2H} {eL} {eH} {e128L} {e128H}"
        )
    else:
        lines.append(
            f"private abbrev {p}G : ℕ → List ℕ := xiBandPacked36Win {kStart} {m} {aN} {hN} {cNum} {cDen} "
            f"{eA12L} {eA12H} {eA2L} {eA2H} {eL} {eH}"
        )
    for lf in band["leaves"]:
        idx = lf["leaf_idx"]
        lines.append(
            f"private theorem {p}_L{idx:03d} : "
            f"simpRangeVecSum {N} {p}G {lf['fuel']} {lf['start']} {lf['len']} = "
            f"{format_nat_list(lf['val'])} := rfl"
        )
    lines.append(f"private def {p}SumVec : List ℕ := {format_nat_list(band['sumVec'])}")
    lines.append(f"private def {p}U0s : List ℕ := {format_nat_list(band['u0s'])}")
    lines.append(f"private def {p}Uts : List ℕ := {format_nat_list(band['uts'])}")
    lines.append(f"private def {p}E2s : List (ℕ × ℕ) := {format_pair_list(band['e2s'])}")
    lines.append(f"private def {p}E2ts : List (ℕ × ℕ) := {format_pair_list(band['e2ts'])}")
    lines.append(f"private def {p}Moms : List (Bool × ℕ × ℕ) := {format_mom_list(band['moms'])}")
    lines.append(f"private def {p}Nodes : List (ℕ × ℕ × ℕ × ℕ) := {format_node_list(band['nodes'])}")
    lines.append(f"private theorem {p}_eA12 : expPos36_any ({aN} / 2) (({aN} + 1) / 2) = ({eA12L}, {eA12H}) := rfl")
    lines.append(f"private theorem {p}_eA2 : expPos36_any (2 * {aN}) (2 * {aN}) = ({eA2L}, {eA2H}) := rfl")
    lines.append(f"private theorem {p}_eH : expPos36_small {half_hN} {half_hN} = ({eL}, {eH}) := rfl")
    if wide:
        lines.append(f"private theorem {p}_e128 : (loPow36 8 {eL} 128, hiPow36 8 {eH} 128) = ({e128L}, {e128H}) := rfl")
        lines.append(
            f"private theorem {p}_aVals : (loMul36 PI_LO36 {eA2L}, hiMul36 PI_HI36 {eA2H}, "
            f"(expPos36_any ((9 * {aN}) / 2) ((9 * {aN} + 1) / 2)).2, "
            f"(expSigned36 {S0} {xALoN} {xAHiN}).2) = ({xALoN}, {xAHiN}, {e45AHiN}, {eShiftAHiN}) := rfl"
        )

    def build_tree_term(prefix, node):
        if "leaf_idx" in node:
            return f"{prefix}_L{node['leaf_idx']:03d}"
        return f"(simpRangeVecSum_pair rfl rfl {build_tree_term(prefix, node['left'])} {build_tree_term(prefix, node['right'])})"

    lines.append(f"private theorem {p}_sum : simpRangeVecSum {N} {p}G {fuel} 0 {2 * N + 1} = {p}SumVec :=")
    lines.append(f"  ({build_tree_term(p, band['tree'])}).trans rfl")
    lines.append(
        f"private theorem {p}_bVals : (loMul36 PI_LO36 (expPos36_any (2 * {bN}) (2 * {bN})).1, "
        f"(expPos36_any ((9 * {bN}) / 2) ((9 * {bN} + 1) / 2)).2) = ({xBLoN}, {e45BHiN}) := rfl"
    )
    if wide:
        lines.append(
            f"private theorem {p}_eHalf : "
            f"(expNeg36_bracket (({xBLoN} - P36 * {S0}) / 2) (({xBLoN} - P36 * {S0}) / 2 + 1)).2 = {eHalfHiN} := rfl"
        )
    else:
        lines.append(f"private theorem {p}_eNeg : (expNeg36_bracket {xBLoN} ({xBLoN} + 1)).2 = {eNegxBHiN} := rfl")
    lines.append(f"private theorem {p}_e2s : expPosList36 {p}U0s = {p}E2s := rfl")
    lines.append(f"private theorem {p}_e2ts : expPosList36 {p}Uts = {p}E2ts := rfl")
    if wide:
        lines.append(
            f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
            f"xiBandMomentCert36Wide {S0} {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{xAHiN} {e45AHiN} {eShiftAHiN} {xBLoN} {e45BHiN} {eHalfHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
        )
    else:
        lines.append(
            f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
            f"xiBandMomentCert36 {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{xBLoN} {e45BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
        )
    chunk_sz = 4
    chunks, idx = [], 0
    while idx < m:
        sz = min(chunk_sz, m - idx)
        c_idx = len(chunks)
        chunks.append((c_idx, idx, sz, band["moms"][idx:idx + sz]))
        lines.append(
            f"private theorem {p}_M{c_idx} : "
            f"buildMomFrom {p}MCert {idx} {sz} = {format_mom_list(band['moms'][idx:idx + sz])} := rfl"
        )
        idx += sz
    lines.append(f"private theorem {p}_moms : buildMomFrom {p}MCert 0 {m} = {p}Moms := by")
    cur_len = chunks[0][2]
    lines.append(f"  have h0 : buildMomFrom {p}MCert 0 {cur_len} = {format_mom_list(chunks[0][3])} := {p}_M0")
    for c_idx, start_i, sz, _ in chunks[1:]:
        new_len = cur_len + sz
        lines.append(
            f"  have h{c_idx} : buildMomFrom {p}MCert 0 {new_len} = "
            f"buildMomFrom {p}MCert 0 {cur_len} ++ buildMomFrom {p}MCert {start_i} {sz} := "
            f"buildMomFrom_append {p}MCert 0 {cur_len} {sz}"
        )
        lines.append(f"  rw [h{c_idx - 1}, {p}_M{c_idx}] at h{c_idx}")
        cur_len = new_len
    lines.append(f"  exact h{len(chunks) - 1}.trans rfl")
    if wide:
        lines.append(
            f"private theorem {p}_cert : "
            f"xiCheckQuarticBandCert36Wide {kStart} {m} {N} {aN} {bN} {half_hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms {p}Nodes = true := rfl"
        )
    else:
        lines.append(
            f"private theorem {p}_cert : "
            f"xiCheckQuarticBandCert36 {kStart} {m} {N} {aN} {bN} {half_hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms {p}Nodes = true := rfl"
        )
    lines.append(f"/-- Certified degree-4 quartic Jensen hyperbolicity for Riemann `ξ(s)` on `{kStart} ≤ n ≤ {nHi}`. -/")
    lines.append(f"theorem xi_{p}_deg4_jensen_hyperbolic (n : ℕ) (hlo : {kStart} ≤ n) (hhi : n ≤ {nHi}) :")
    lines.append("    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) :=")
    if wide:
        lines.append(
            f"  xi_band_all_rows_deg4_hyperbolic_wide (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"(by norm_num : {S0} ≤ 128) (Nat.le_of_ble_eq_true (rfl : Nat.ble (P36 * {S0}) {xBLoN} = true)) "
            f"{p}_eA12 {p}_eA2 {p}_eH {p}_e128 {p}_aVals {p}_sum {p}_bVals {p}_eHalf {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    else:
        lines.append(
            f"  xi_band_all_rows_deg4_hyperbolic (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"{p}_eA12 {p}_eA2 {p}_eH {p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    lines.append("")
    return "\n".join(lines)


def emit_xi_prefix_module(mod_name, thm_name, nLo, nHi, bands):
    header = f"""module

public import RiemannHypothesis.Research.XiP36WideM4Engine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36QuarticBandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36ShiftedNodeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WideM4Engine

@[expose] public section

private theorem simpRangeVecSum_pair {{N fuel start len : ℕ}} {{g : ℕ → List ℕ}} {{vl vr : List ℕ}}
    (h0 : (len == 0) = false) (h1 : (len == 1) = false)
    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)
    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :
    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by
  unfold simpRangeVecSum
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [hl, hr]

"""
    body = "\n".join(render_xi_quartic_band_section(b) for b in bands)
    if len(bands) == 2:
        b0, b1 = bands
        dispatch = (
            f"  by_cases h0 : n ≤ {b0['nHi']}\n"
            f"  · exact xi_{b0['prefix']}_deg4_jensen_hyperbolic n hlo h0\n"
            f"  · exact xi_{b1['prefix']}_deg4_jensen_hyperbolic n (by linarith) hhi"
        )
    else:
        b0, b1, b2 = bands
        dispatch = (
            f"  by_cases h0 : n ≤ {b0['nHi']}\n"
            f"  · exact xi_{b0['prefix']}_deg4_jensen_hyperbolic n hlo h0\n"
            f"  · by_cases h1 : n ≤ {b1['nHi']}\n"
            f"    · exact xi_{b1['prefix']}_deg4_jensen_hyperbolic n (by linarith) h1\n"
            f"    · exact xi_{b2['prefix']}_deg4_jensen_hyperbolic n (by linarith) hhi"
        )
    comb = f"""/-- Certified degree-4 quartic Jensen hyperbolicity for Riemann `ξ(s)` on `{nLo} ≤ n ≤ {nHi}`. -/
theorem {thm_name} (n : ℕ) (hlo : {nLo} ≤ n) (hhi : n ≤ {nHi}) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
{dispatch}

end

#print axioms {thm_name}

end ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}
"""
    return header + body + comb


def emit_xi_capstone():
    return """module

public import RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem
public import RiemannHypothesis.Research.XiQuarticPrefixBands1To59
public import RiemannHypothesis.Research.XiQuarticPrefixBands60To99
public import RiemannHypothesis.Research.XiQuarticPrefixBands100To139
public import RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands1To59
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands60To99
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands100To139
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

@[expose] public section

/-- **`GRH18` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR RIEMANN `ξ(s)`):**
    For EVERY natural number `n : ℕ`, the degree-4 Pólya–Jensen polynomial `J^{4,n}_ξ(X)` of
    the completed Riemann zeta function `ξ(s)` is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `n = 0`: `GRH12c` certified row-0 degree-4 hyperbolicity (`XiRow0Deg4To8JensenTheorem`);
    - `1 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (1..19)` (unshifted),
      `Q2 (20..39, S0=25)`, `Q3 (40..59, S0=40)`;
    - `60 ≤ n ≤ 99`: TWO certified fused `e^{S0}`-shifted `P36` 3-point bands
      `Q4 (60..79, S0=52)`, `Q5 (80..99, S0=64)`;
    - `100 ≤ n ≤ 139`: TWO certified fused `e^{S0}`-shifted `P36` 3-point bands
      `Q6 (100..119, S0=74)`, `Q7 (120..139, S0=84)`;
    - `140 ≤ n`: unconditional two-sided `V_3` quartic bridge + 8.3×-sharpened Brascamp–Lieb +
      4th-moment envelope + matched-`9y` boosted MGF across 25 zero-gap analytic regimes
      covering ALL `n ≥ 140` to `∞`. -/
theorem xi_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  rcases n with _ | m
  · exact xi_deg4_jensen_hyperbolic_row0
  · by_cases h59 : m + 1 ≤ 59
    · exact xi_prefix_1_to_59_deg4_jensen_hyperbolic (m + 1) (Nat.succ_pos m) h59
    · by_cases h99 : m + 1 ≤ 99
      · exact xi_prefix_60_to_99_deg4_jensen_hyperbolic (m + 1) (by linarith) h99
      · by_cases h139 : m + 1 ≤ 139
        · exact xi_prefix_100_to_139_deg4_jensen_hyperbolic (m + 1) (by linarith) h139
        · exact xi_all_n_ge_140_deg4_jensen_hyperbolic (m + 1) (by linarith)

end

#print axioms xi_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNQuarticJensenTheorem
"""


def main():
    out_dir = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research")
    print("=== PART 1: EMITTING XiAllNGe140QuarticTailTheorem.lean (25 REGIMES) ===")
    tail_src = emit_xi_tail_theorem()
    p_tail = os.path.join(out_dir, "XiAllNGe140QuarticTailTheorem.lean")
    with open(p_tail, "w") as f:
        f.write(tail_src)
    print(f"Wrote {os.path.basename(p_tail)} ({len(tail_src.splitlines())} lines)")

    print("\n=== PART 2: COMPUTING 7 PURE-NAT P36 QUARTIC PREFIX BANDS FOR XI (n = 1..139) ===")
    q1 = compute_xi_quartic_band("Q1",   1,  19,  8, 10,   0, 160,  500, 10, 3, wide=False, S0=0)
    q2 = compute_xi_quartic_band("Q2",  20,  39, 12, 10,  56, 184,  800, 11, 4, wide=True,  S0=25)
    q3 = compute_xi_quartic_band("Q3",  40,  59, 14, 10,  76, 188, 1000, 11, 4, wide=True,  S0=40)
    q4 = compute_xi_quartic_band("Q4",  60,  79, 15, 10,  92, 192, 1250, 12, 4, wide=True,  S0=52)
    q5 = compute_xi_quartic_band("Q5",  80,  99, 16, 10, 104, 196, 1600, 12, 4, wide=True,  S0=64)
    q6 = compute_xi_quartic_band("Q6", 100, 119, 17, 10, 114, 198, 1600, 12, 4, wide=True,  S0=74)
    q7 = compute_xi_quartic_band("Q7", 120, 139, 17, 10, 122, 202, 1600, 12, 4, wide=True,  S0=84)

    files = [
        ("XiQuarticPrefixBands1To59.lean", emit_xi_prefix_module("XiQuarticPrefixBands1To59", "xi_prefix_1_to_59_deg4_jensen_hyperbolic", 1, 59, [q1, q2, q3])),
        ("XiQuarticPrefixBands60To99.lean", emit_xi_prefix_module("XiQuarticPrefixBands60To99", "xi_prefix_60_to_99_deg4_jensen_hyperbolic", 60, 99, [q4, q5])),
        ("XiQuarticPrefixBands100To139.lean", emit_xi_prefix_module("XiQuarticPrefixBands100To139", "xi_prefix_100_to_139_deg4_jensen_hyperbolic", 100, 139, [q6, q7])),
        ("XiAllNQuarticJensenTheorem.lean", emit_xi_capstone()),
    ]
    for fname, src in files:
        path = os.path.join(out_dir, fname)
        with open(path, "w") as f:
            f.write(src)
        print(f"Wrote {fname} ({len(src.splitlines())} lines)")


if __name__ == "__main__":
    main()
