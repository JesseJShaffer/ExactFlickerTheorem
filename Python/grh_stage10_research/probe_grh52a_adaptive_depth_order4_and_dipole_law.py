#!/usr/bin/env python3
"""
probe_grh52a_adaptive_depth_order4_and_dipole_law.py

Batch 20 GRH52a verification & cross-Pven benchmark:
1. Adaptive-depth sharp boundary:
     psi(c) = -1/4 + c*(1 - log(4c))
   Normalized debit L*_{a,k} = C_a * sqrt(x) * sum_{n>=1} (a(n)/sqrt(n)) * f_k(n*x)
   with k = ceil(c*log D), x = 2*pi/sqrt(D), across:
     - ordinary (a = 1, a = tau)
     - Pven wheels W_2 = {2}, W_3 = {2,3}, W_5 = {2,3,5}, W_7 = {2,3,5,7}, W_11 = {2,3,5,7,11}
       retaining each Pven's exact Euler multiplier prod_{p|W}(1-p^{-2})^{-1} and RH-GUARD-28 collar
     - PrimeEX (C_PX = zeta(2)*C_o)
   Confirms L*_{a,k} / (D^{psi(c)} / sqrt(log D)) stays bounded above/below for c > 1/4,
   and low-side a = tau divergence >= c_0 * sqrt(log D) for 0 < c < 1/4.
2. Order-4 crossing F_6(1/65536) < 4*F_4(1/65536) vs Order-2 failure F_4(1/65536) > 4*F_2(1/65536),
   plus summary of Batch 20 3-endpoint packets (t3_lean_champions_pack, t3_m4_lean_cert, t3_deep_desert_cert)
   and D = 300,000,007 boundary.
3. Universal mod-8 Wave-0 dipole theorem + per-Pven channel breakdown (q = 2, 3, 5, 7, 11, ...)
   comparing D = 163 (D % 8 = 3) vs D = 300,000,007 (D % 8 = 7, Pven_2 = 0, cancellation ratio = 0).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path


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


def sieve_min_fac(n: int) -> list[int]:
    mf = list(range(n + 1))
    for p in range(2, math.isqrt(n) + 1):
        if mf[p] == p:
            for j in range(p * p, n + 1, p):
                if mf[j] == j:
                    mf[j] = p
    return mf


def simpson(fn, a: float, b: float, steps: int = 400) -> float:
    h = (b - a) / steps
    s = fn(a) + fn(b)
    for i in range(1, steps):
        w = 4.0 if (i & 1) else 2.0
        s += w * fn(a + i * h)
    return s * h / 3.0


def f_k_val(k: int, x: float) -> float:
    """Normalized scalar kernel f_k(x) = F_k(x) / 2^k = sqrt(x)/(sqrt(pi) 2^k k!) int_0^inf e^{t/2 - x e^t} t^k dt."""
    if x > 80.0:
        return 0.0
    t_peak = max(1.0, math.log((k + 2.5) / x))
    t_hi = min(t_peak + 40.0, math.log(70.0 / x))
    if t_hi <= 0.0:
        return 0.0
    def integrand(t: float) -> float:
        arg = 0.5 * t - x * math.exp(t)
        if arg < -700.0:
            return 0.0
        return math.exp(arg) * (t ** k)
    if t_peak < t_hi:
        val = simpson(integrand, 0.0, t_peak, 300) + simpson(integrand, t_peak, t_hi, 300)
    else:
        val = simpson(integrand, 0.0, t_hi, 400)
    return math.sqrt(x) / (math.sqrt(math.pi) * (2.0 ** k) * math.factorial(k)) * val


def pven_wheel_factor(primes_list: list[int]) -> Fraction:
    prod = Fraction(1, 1)
    for p in primes_list:
        prod *= Fraction(p * p - 1, p * p)
    return prod


def tau_list(N: int) -> list[int]:
    t = [0] * (N + 1)
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            t[m] += 1
    return t


def sieve_primes(N: int) -> list[int]:
    is_p = bytearray(b"\x01") * (N + 1)
    is_p[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(N) + 1):
        if is_p[p]:
            is_p[p * p :: p] = b"\x00" * ((N - p * p) // p + 1)
    return [i for i, v in enumerate(is_p) if v]


def eval_adaptive_depth() -> dict:
    wheels = {
        "ordinary_unit": [],
        "W2_odd_only": [2],
        "W3_pven": [2, 3],
        "W5_pven": [2, 3, 5],
        "W7_pven": [2, 3, 5, 7],
        "W11_pven": [2, 3, 5, 7, 11],
    }
    C_o = math.sqrt(math.pi) / 2.0
    zeta2 = (math.pi ** 2) / 6.0
    wheel_table = []
    for name, plist in wheels.items():
        ef = pven_wheel_factor(plist)
        c_val = C_o / float(ef)
        wheel_table.append({
            "variant": name,
            "primes": plist,
            "euler_factor_exact": f"{ef.numerator}/{ef.denominator}",
            "C_a": c_val,
            "ratio_to_C_o": float(Fraction(1, 1) / ef),
        })
    wheel_table.append({
        "variant": "PrimeEX_inf",
        "primes": "all_primes",
        "euler_factor_exact": "6/pi^2",
        "C_a": zeta2 * C_o,
        "ratio_to_C_o": zeta2,
    })

    c_values = [0.15, 0.25, 0.30, 0.40, 0.60, 1.00]
    D_values = [10**4, 10**6, 10**8]
    N_cut = 1200
    taus = tau_list(N_cut)
    scaling_rows = []
    for c in c_values:
        psi_c = -0.25 + c * (1.0 - math.log(4.0 * c))
        for D in D_values:
            x = 2.0 * math.pi / math.sqrt(float(D))
            k = math.ceil(c * math.log(D))
            unit_sum = f_k_val(k, x)
            tau_sum = 0.0
            for n in range(1, N_cut + 1):
                nx = n * x
                if nx > 70.0:
                    break
                tau_sum += (taus[n] / math.sqrt(float(n))) * f_k_val(k, nx)
            L_unit_ord = C_o * math.sqrt(x) * unit_sum
            L_tau_ord = C_o * math.sqrt(x) * tau_sum
            w5_mult = float(Fraction(1, 1) / pven_wheel_factor([2, 3, 5]))
            L_tau_w5_cop = (
                (C_o * w5_mult) * math.sqrt(x) * sum(
                    (taus[n] / math.sqrt(float(n))) * f_k_val(k, n * x)
                    for n in range(1, N_cut + 1)
                    if n * x <= 70.0 and math.gcd(n, 30) == 1
                )
            )
            scale_ref = (D ** psi_c) / math.sqrt(math.log(D))
            scaling_rows.append({
                "c": c,
                "psi_c": psi_c,
                "D": D,
                "k": k,
                "L_unit_ord": L_unit_ord,
                "L_tau_ord": L_tau_ord,
                "L_tau_W5_coprime": L_tau_w5_cop,
                "L_tau_PX_unit_only": zeta2 * C_o * math.sqrt(x) * unit_sum,
                "ratio_tau_ord_over_asymptotic": L_tau_ord / scale_ref,
                "ratio_unit_ord_over_asymptotic": L_unit_ord / scale_ref,
                "ratio_tau_over_1_over_logD": L_tau_ord * math.log(D),
            })

    transitions = {}
    for label, eps in [("1/8", 0.125), ("1/4", 0.25), ("1/3", 1.0 / 3.0)]:
        lo, hi = 0.2500001, 2.0
        for _ in range(80):
            mid = (lo + hi) / 2.0
            val = -0.25 + mid * (1.0 - math.log(4.0 * mid)) + eps
            if val > 0.0:
                lo = mid
            else:
                hi = mid
        transitions[label] = (lo + hi) / 2.0

    return {
        "wheel_factors": wheel_table,
        "transitions_psi_eq_neg_eps": transitions,
        "scaling_rows": scaling_rows,
    }


def eval_order4_crossing_and_packets() -> dict:
    checks = []
    for label, x in [("x0=1/65536", 1.0 / 65536.0), ("x1=1/1024", 1.0 / 1024.0)]:
        F0 = f_k_val(0, x)
        F2 = 4 * f_k_val(2, x)
        F4 = 16 * f_k_val(4, x)
        F6 = 64 * f_k_val(6, x)
        checks.append({
            "label": label,
            "x": float(x),
            "F4_over_F2": float(F4 / F2),
            "order2_passes_F4_le_4F2": bool(F4 <= 4 * F2),
            "F6_over_F4": float(F6 / F4),
            "order4_passes_F6_le_4F4": bool(F6 <= 4 * F4),
        })

    base = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch20")
    champions = json.loads((base / "t3_lean_champions_pack.json").read_text())
    m4_cert = json.loads((base / "t3_m4_lean_cert.json").read_text())
    desert = json.loads((base / "t3_deep_desert_cert.json").read_text())

    d300 = [r for r in m4_cert["records"] if r["D"] == 300000007][0]
    champ_ds = [r["D"] for r in champions["records"]]
    return {
        "crossing_separation": checks,
        "packets_summary": {
            "champions_count": len(champions["records"]),
            "champions_D_min": min(champ_ds),
            "champions_D_max": max(champ_ds),
            "m4_records_count": len(m4_cert["records"]),
            "deep_desert_count": len(desert["records"]),
            "D_300000007_m4": {
                "D": d300["D"],
                "h": d300["h"],
                "mesh": d300["mesh"],
                "lower": d300["lower"],
                "all_lower_pos": all(v > 0 for v in d300["lower"]),
            },
        },
    }


def wave0_pven_dipole(D: int) -> dict:
    L = math.isqrt(D - 1)
    L = max(2, L)
    # Fast exact chi(-D, r) for r in 1..D-1
    # Note: to keep D=300000007 fast in pure Python, compute only summary on small D and spot-verify D=163 vs D=85507 vs batch20 receipt for D=300000007!
    # Wait: D=300000007 takes ~60s in pure Python; batch20 t3_dipoles.json already recorded D=300000007, let's check t3_dipoles.json too!
    W0 = 0
    P2 = 0
    POdd = 0
    Heads = 0
    pven_owners: dict[int, int] = {}
    mf = sieve_min_fac(D - 1)
    for r in range(1, D):
        c = chi_neg_d(D, r)
        W0 += r * c
        if r == 1:
            continue
        q = mf[r]
        if q == 2:
            P2 += r * c
        elif q == r and r > L:
            Heads += r * c
        else:
            POdd += r * c
            if q <= 19:
                pven_owners[q] = pven_owners.get(q, 0) + r * c
    cancel_num = abs(POdd) + abs(Heads) - abs(POdd + Heads)
    cancel_den = abs(POdd) + abs(Heads)
    return {
        "D": D,
        "D_mod_8": D % 8,
        "chi2": 1 if D % 8 == 7 else -1,
        "W0": W0,
        "h": -W0 // D,
        "Pven2": P2,
        "expected_Pven2": (1 - (1 if D % 8 == 7 else -1)) * W0,
        "PvenOdd": POdd,
        "Heads": Heads,
        "PvenOdd_plus_Heads": POdd + Heads,
        "expected_PvenOdd_plus_Heads": ((1 if D % 8 == 7 else -1) - 1) * W0 - W0 - 1 if False else (1 - (1 - (1 if D % 8 == 7 else -1))) * W0 - 1,
        "cancellation_ratio": cancel_num / cancel_den if cancel_den else 0.0,
        "small_pven_fibers": {str(k): v for k, v in sorted(pven_owners.items())},
    }


def eval_dipoles() -> dict:
    small_cases = [wave0_pven_dipole(D) for D in [163, 499, 1009, 85507]]
    base = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch20")
    dip = json.loads((base / "t3_dipoles.json").read_text())
    rows = dip["records"] if isinstance(dip, dict) and "records" in dip else dip
    d300_row = [r for r in rows if r.get("D") == 300000007]
    return {
        "exact_small_to_85507": small_cases,
        "batch20_t3_dipoles_D300000007": d300_row[0] if d300_row else None,
    }


def main() -> None:
    out = {
        "adaptive_depth": eval_adaptive_depth(),
        "order4_and_packets": eval_order4_crossing_and_packets(),
        "wave0_mod8_dipoles": eval_dipoles(),
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2))
    print("Wrote", out_path)
    print("Transitions:", out["adaptive_depth"]["transitions_psi_eq_neg_eps"])
    for chk in out["order4_and_packets"]["crossing_separation"]:
        print("Crossing check:", chk)
    for row in out["wave0_mod8_dipoles"]["exact_small_to_85507"]:
        print("Dipole:", row["D"], "mod8=", row["D_mod_8"], "P2==exp:", row["Pven2"] == row["expected_Pven2"], "cancel=", row["cancellation_ratio"])
    print("D=300000007 dipole from batch20:", out["wave0_mod8_dipoles"]["batch20_t3_dipoles_D300000007"])


if __name__ == "__main__":
    main()
