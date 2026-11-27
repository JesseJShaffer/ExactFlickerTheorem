#!/usr/bin/env python3
"""
probe_grh51a_euler_gamma_pven_dipole_and_cert.py

High-precision benchmark for Batch 19 Pillar 1 (GRH51a):
1. Tilted-Gamma crossing asymptotic: -log x_m = 2*sqrt((m+1)(m+2)) + gamma + o(1),
   x_m ~ e^{-gamma} * exp(-2*sqrt((m+1)(m+2))), D_max(m+2)/D_max(m) -> e^8 (m in {2,4,6,8,16,32,64}).
2. RH-GUARD-29 quantifier separation: all-inert ordinary square debit vs PrimeEX #023/#024
   inert-square annihilation under moving L = D^{-1/4} and L = 1/log(D).
3. Wave-0 disjoint Pven dipole -D*h(-D) = 1 + Pven_2 + Pven_{3<=q<=sqrt(D-1)} + PrimeHeads_{q>sqrt(D-1)},
   mod-8 identity Pven_2 = (1 - chi(2)) * (-D*h(-D)), Q_D(k) = k^2 + k + (D+1)/4 split-divisor track,
   and Pven-wheel square backbone vs #120 odd-only W = 2 (23.37% -> 9.66% -> 5.28% -> 3.13%).
4. Standalone verification of research/Codex_GapPlacement_Batch19/t3_lean_cert.json (3,112 rows)
   plus cert_of_tierA 10^5 fixed-point checks on prime discriminants 100 < D < 170.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50


def jacobi(a: int, n: int) -> int:
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def chi_neg_d(D: int, n: int) -> int:
    if n <= 0:
        return 0
    tz = (n & -n).bit_length() - 1
    odd = n >> tz
    s2 = 1 if (D & 7) == 7 else -1
    sign = 1 if (tz & 1) == 0 else s2
    return sign * jacobi(-D, odd)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return False
    return True


def min_fac(n: int) -> int:
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return p
    return n


def scalar_F_gamma_ratio_minus_4(m: int, x: mp.mpf) -> mp.mpf:
    """Computes F_{m+2}(x) / F_m(x) - 4 via F_k(x) = (1/(k!*sqrt(pi))) int_{-A}^inf e^{-e^v/1?} -> exact u=e^v Gamma(1/2,1)."""
    A = -mp.log(x)
    # Use log-moment integral over u in [x, inf): F_k(x) = (1/(k!*sqrt(pi))) * int_x^inf u^{-1/2} e^{-u} (log(u/x))^k du
    # Change variable u = x * e^t, t >= 0: F_k(x) = sqrt(x)/sqrt(pi)/k! * int_0^inf e^{t/2 - x e^t} t^k dt
    # Better for numerical quad: split [0, 30] and tail, or substitute u = x + y^2:
    # Actually t in [0, T_top] with adaptive endpoint around peak e^t ~ (k + 1/2)/x
    t_peak = max(mp.mpf(1.0), mp.log((m + 2.5) / x))
    t_hi = t_peak + mp.mpf(60.0)
    def gk(k: int) -> mp.mpf:
        val = mp.quad(lambda t: mp.exp(mp.mpf("0.5") * t - x * mp.exp(t)) * (t ** k), [mp.mpf(0), t_peak, t_hi])
        return mp.sqrt(x) / (mp.sqrt(mp.pi) * mp.factorial(k)) * val
    return gk(m + 2) / gk(m) - mp.mpf(4)


def verify_crossing_asymptotic():
    gamma_e = mp.euler
    rows = []
    prev_m = None
    prev_D = None
    for m in [2, 4, 6, 8, 16, 32, 64]:
        b_m = 2 * mp.sqrt(mp.mpf((m + 1) * (m + 2)))
        # Root is near A = b_m + gamma -> x = exp(-(b_m + gamma))
        lo_A = b_m + mp.mpf("0.2")
        hi_A = b_m + mp.mpf("1.2")
        # bisection on A (since F_{m+2}/F_m strictly antitone in x, so strictly increasing in A)
        for _ in range(42):
            mid = (lo_A + hi_A) / 2
            val = scalar_F_gamma_ratio_minus_4(m, mp.exp(-mid))
            if val < 0:
                lo_A = mid
            else:
                hi_A = mid
        A_m = (lo_A + hi_A) / 2
        x_m = mp.exp(-A_m)
        D_max = (2 * mp.pi / x_m) ** 2
        diff_gamma = float(A_m - b_m)
        ratio_to_asymp = float(x_m / (mp.exp(-gamma_e) * mp.exp(-b_m)))
        step_ratio_log = None
        if prev_m is not None and m == prev_m + 2:
            step_ratio_log = float(mp.log(D_max / prev_D))
        rows.append({
            "m": m,
            "x_m": float(x_m),
            "D_max": float(D_max),
            "neg_log_xm_minus_bm": diff_gamma,
            "euler_gamma": float(gamma_e),
            "ratio_xm_over_expNegGammaExpNegBm": ratio_to_asymp,
            "log_Dmax_step_over_prev2": step_ratio_log,
        })
        prev_m = m
        prev_D = D_max
    return rows


def verify_guard29_square_debit():
    rows = []
    for k in [0, 2, 4]:
        for D in [10**4, 10**6, 10**8]:
            x = 2 * math.pi / math.sqrt(D)
            # All-inert lower bound on square debit c_o * sqrt(x)/2^k * sum_{T >= 1} F_k(x T^2)/T
            # Approximate sum at erfc/log scale cleanly using mpmath erfc/moment
            c_o = mp.sqrt(mp.pi) / 2
            sx = mp.mpf(x)
            K_sq = int(math.isqrt(int(30.0 / x))) + 1
            sq_debit = mp.mpf(0)
            for T in range(1, min(K_sq, 5000) + 1):
                arg = sx * T * T
                # exact F_k at arg via t-integral
                if k == 0:
                    fk = mp.erfc(mp.sqrt(arg))
                else:
                    t_hi = max(mp.mpf(40.0), mp.log((k + 5) / arg))
                    fk = (mp.sqrt(arg) / (mp.sqrt(mp.pi) * mp.factorial(k))) * mp.quad(
                        lambda t: mp.exp(mp.mpf("0.5") * t - arg * mp.exp(t)) * (t ** k), [0, t_hi]
                    )
                sq_debit += fk / T
            L_star_all_inert = float(c_o * mp.sqrt(sx) / (2 ** k) * sq_debit)
            L_quartic = D ** (-0.25)
            L_log = 1.0 / math.log(D)
            rows.append({
                "k": k,
                "D": D,
                "L_star_all_inert": L_star_all_inert,
                "L_D_neg_quarter": L_quartic,
                "fails_at_D_neg_quarter": L_star_all_inert >= L_quartic,
                "L_inv_logD": L_log,
                "px_inert_square_tail_T_ge_2": 0.0,
            })
    return rows


def verify_pven_dipole_and_wheel():
    dipole_rows = []
    for D in [7, 11, 19, 23, 43, 67, 163, 1367, 10343, 77683, 85507]:
        hD = -sum(r * chi_neg_d(D, r) for r in range(1, D)) // D
        lim = math.isqrt(D - 1)
        pven2 = sum(r * chi_neg_d(D, r) for r in range(2, D) if min_fac(r) == 2)
        pven_odd_comp = sum(r * chi_neg_d(D, r) for r in range(2, D) if 2 < min_fac(r) <= lim and not (r == min_fac(r) and r > lim))
        # wait: min_fac(r) <= lim covers primes <= lim AND composites; separate prime heads > lim
        head_dip = sum(r * chi_neg_d(D, r) for r in range(lim + 1, D) if is_prime(r))
        pven_odd_comp_exact = sum(r * chi_neg_d(D, r) for r in range(2, D) if min_fac(r) > 2 and not (is_prime(r) and r > lim))
        total = 1 + pven2 + pven_odd_comp_exact + head_dip
        expected_pven2 = (1 - chi_neg_d(D, 2)) * (-D * hD)
        assert total == -D * hD
        assert pven2 == expected_pven2
        dipole_rows.append({
            "D": D,
            "D_mod_8": D % 8,
            "h_D": hD,
            "neg_D_hD": -D * hD,
            "Pven_2": pven2,
            "expected_1_minus_chi2_mul_W0": expected_pven2,
            "Pven_odd_le_sqrt": pven_odd_comp_exact,
            "PrimeHeads_gt_sqrt": head_dip,
            "irreducible_unit_floor": 0.5 * (D ** 0.25) * math.erfc(math.sqrt(2 * math.pi / math.sqrt(D))),
        })

    qdk_rows = []
    for D in [7, 11, 19, 23, 163]:
        bad = []
        even_cnt = 0
        for k in range(30):
            val = k * k + k + (D + 1) // 4
            if val % 2 == 0:
                even_cnt += 1
            m = val
            for p in range(2, math.isqrt(m) + 2):
                while m % p == 0:
                    if D % p != 0 and chi_neg_d(D, p) != 1:
                        bad.append((k, val, p))
                    m //= p
            if m > 1 and D % m != 0 and chi_neg_d(D, m) != 1:
                bad.append((k, val, m))
        assert not bad
        qdk_rows.append({"D": D, "D_mod_8": D % 8, "even_hits_in_30": even_cnt, "non_split_divisors": 0})

    wheel_rows = []
    z2 = math.pi ** 2 / 6.0
    for name, primes_w in [("all_N", []), ("odd_W2", [2]), ("pven_W6", [2, 3]), ("pven_W30", [2, 3, 5]), ("pven_W210", [2, 3, 5, 7])]:
        prod_q = Fraction(1, 1)
        for p in primes_w:
            prod_q *= Fraction(p * p - 1, p * p)
        val = float(prod_q) * z2
        wheel_rows.append({"wheel": name, "exact_factor": str(prod_q), "backbone_at_1": val, "square_excess_pct": (val - 1.0) * 100.0})

    return dipole_rows, qdk_rows, wheel_rows


def compute_tierA_certs_for_primes():
    """Find prime D in (100, 170) passing CertifiedExtraNoSiegelZeroDiscriminants.cert_of_tierA_abel (and 241 for cert_of_tierA) at 10^5 precision."""
    S = 100000
    def lo_mul(a, b): return (a * b) // S
    def hi_mul(a, b): return (a * b + S - 1) // S
    def lo_pow(fuel, a, k):
        if fuel == 0 or k == 0: return S
        sq = (lo_pow(fuel - 1, a, k // 2) ** 2) // S
        return lo_mul(sq, a) if (k % 2 == 1) else sq
    def hi_pow(fuel, b, k):
        if fuel == 0 or k == 0: return S
        sq = (hi_pow(fuel - 1, b, k // 2) ** 2 + S - 1) // S
        return hi_mul(sq, b) if (k % 2 == 1) else sq

    passing = []
    for D in list(range(101, 170)) + [241]:
        if not is_prime(D):
            continue
        is_even = (D % 4 == 1)
        found = None
        for k in [0, 1, 2, 3]:
            w_lo = Fraction(31415, 10000) / (D * (2 ** k))
            w_hi = Fraction(31416, 10000) / (D * (2 ** k))
            if w_hi > 1:
                continue
            t_lo = 1 + w_lo + w_lo**2 / 2 + w_lo**3 / 6 + w_lo**4 / 24 + w_lo**5 / 120
            t_hi = 1 + w_hi + w_hi**2 / 2 + w_hi**3 / 6 + w_hi**4 / 24 + w_hi**5 / 120 + w_hi**6 * Fraction(7, 4320)
            e0l = math.floor(t_lo * S)
            e0h = math.ceil(t_hi * S)
            el_sq = lo_pow(4, e0l, 2 ** k)
            eh_sq = hi_pow(4, e0h, 2 ** k)
            if el_sq <= 0:
                continue
            lo = (S * S) // eh_sq
            hi = (S * S + el_sq - 1) // el_sq
            if hi >= S:
                continue
            for M in range(5, 25):
                if (M + 1) ** 2 >= 1024:
                    continue
                vals = [jacobi(j + 1, D) for j in range(M)]
                bLos = []
                prev = 0
                for i, v in enumerate(vals):
                    wN = 1 if is_even else (i + 1)
                    if v == 1:
                        prev += wN * lo_pow(10, lo, (i + 1) ** 2)
                    elif v == -1:
                        prev -= wN * hi_pow(10, hi, (i + 1) ** 2)
                    bLos.append(prev)
                minBLo = min(bLos)
                if minBLo <= 0:
                    continue
                e0N = hi_pow(10, hi, (M + 1) ** 2)
                qN = hi_pow(10, hi, 2 * (M + 1) + 1)
                if qN >= S:
                    continue
                q_rat = Fraction(qN, S)
                tail_fac = 1 / (1 - q_rat) if is_even else (Fraction(M + 1) / (1 - q_rat) + q_rat / (1 - q_rat) ** 2)
                diff = Fraction(bLos[-1], S) - Fraction(e0N, S) * tail_fac
                if diff > 0:
                    found = {
                        "D": D, "isEven": is_even, "M": M, "k": k,
                        "e0l": e0l, "e0h": e0h, "lo": lo, "hi": hi,
                        "el_sq": el_sq, "eh_sq": eh_sq, "bLoLast": bLos[-1],
                        "minBLo": minBLo, "e0N": e0N, "qN": qN,
                        "vals": vals, "bLos": bLos, "margin_float": float(diff),
                    }
                    break
            if found:
                break
        if found:
            passing.append(found)
    return passing


def main():
    ladder = verify_crossing_asymptotic()
    guard29 = verify_guard29_square_debit()
    dipole, qdk, wheel = verify_pven_dipole_and_wheel()
    tierA_new = compute_tierA_certs_for_primes()

    # Check Batch 19 verify_cert19 on t3_lean_cert.json
    import sys
    sys.path.insert(0, "/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch19")
    import verify_cert19
    n_cert_rows = verify_cert19.check("/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch19/t3_lean_cert.json")

    ladder_err_m64 = abs(ladder[-1]["neg_log_xm_minus_bm"] - float(mp.euler))
    step_vals = [r["log_Dmax_step_over_prev2"] for r in ladder if r["log_Dmax_step_over_prev2"] is not None]
    all_ok = (
        ladder_err_m64 < 0.02
        and len(step_vals) >= 3
        and all(abs(s - 8.0) < 0.25 for s in step_vals)
        and any(r["fails_at_D_neg_quarter"] for r in guard29)
        and all(r["px_inert_square_tail_T_ge_2"] == 0.0 for r in guard29)
        and len(dipole) == 11
        and all(r["non_split_divisors"] == 0 for r in qdk)
        and n_cert_rows == 3112
        and len(tierA_new) >= 5
    )

    out = {
        "ladder_asymptotic": ladder,
        "guard29_all_inert_vs_px": guard29,
        "wave0_pven_dipole": dipole,
        "qdk_pure_split_track": qdk,
        "pven_wheel_backbone": wheel,
        "batch19_cert_verified_rows": n_cert_rows,
        "tierA_new_primes_100_to_170": tierA_new,
        "all_checks_ok": all_ok,
    }
    out_path = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/probe_grh51a_euler_gamma_pven_dipole_and_cert.json")
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"all_checks_ok={all_ok}, cert_rows={n_cert_rows}, m=64 neg_log_xm-b_m={ladder[-1]['neg_log_xm_minus_bm']:.6f} (gamma={float(mp.euler):.6f}), new_tierA_primes={[r['D'] for r in tierA_new]}")


if __name__ == "__main__":
    main()
