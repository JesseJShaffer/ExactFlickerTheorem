#!/usr/bin/env python3
"""Tier-(C) Step 1 Probe (GRH50a):
1. Super-exponential point-to-ray crossings x_m (F_{m+2}(x_m) = 4 F_m(x_m)) and ceilings D_max(m) = (2 pi / x_m)^2;
2. Closed J_k(y) recurrence J_0(y) = 2(exp(-y)/sqrt(pi y) - F_0(y)), J_{k+1}(y) = 2(J_k(y) - F_{k+1}(y)) vs quadrature;
3. Native-EFT vs Classical benchmark with first NON-INERT prime P (explicitly fixing D = 85,507 -> P = 37 vs split 61)
   and Euler-prefix (Y = 251) ordinary vs PrimeEX continuum depths (zeta(2)/zeta(2s) > 1).
"""
import json, math, pathlib
import mpmath as mp

mp.mp.dps = 15
OUT_JSON = pathlib.Path(__file__).with_suffix(".json")


def kronecker_neg_d(D: int, n: int) -> int:
    if n == 0:
        return 0
    res, m, e2 = 1, n, 0
    while m % 2 == 0:
        m //= 2
        e2 += 1
    if e2 > 0:
        d8 = (-D) % 8
        if d8 % 2 == 0:
            return 0
        if d8 in (3, 5) and (e2 % 2 == 1):
            res = -res
    a, b = (-D) % m, m
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def first_non_inert_prime(D: int) -> tuple[int, int]:
    """Return (P, chi(P)) for the first prime where chi(P) != -1 (never skipping ramified primes)."""
    p = 2
    while True:
        if all(p % q != 0 for q in range(2, int(p**0.5) + 1)):
            c = kronecker_neg_d(D, p)
            if c != -1:
                return p, c
        p += 1


def first_split_prime(D: int) -> int:
    p = 2
    while True:
        if all(p % q != 0 for q in range(2, int(p**0.5) + 1)) and kronecker_neg_d(D, p) == 1:
            return p
        p += 1


def primes_up_to(N: int) -> list[int]:
    s = [True] * (N + 1)
    s[0] = s[1] = False
    for i in range(2, int(N**0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


def class_number_neg(D: int) -> int:
    s = 0
    for a in range(1, D):
        k = kronecker_neg_d(D, a)
        if k:
            s += a * k
    return -s // D


def F_k(k: int, x: mp.mpf) -> mp.mpf:
    x = mp.mpf(x)
    if k == 0:
        return mp.erfc(mp.sqrt(x))
    fact = mp.factorial(k - 1)
    # Use substitution t = u^2 or fast midpoint on [0, t_max]
    t_max = max(mp.mpf(12), mp.log(65 / max(x, mp.mpf("1e-18"))) + 12)
    return mp.quad(lambda t: (t ** (k - 1)) * mp.erfc(mp.sqrt(x * mp.exp(t))), [0, t_max], maxdegree=6) / fact


def J_k_quad(k: int, y: mp.mpf) -> mp.mpf:
    y = mp.mpf(y)
    # Fast 1D gamma-reduced integral:
    # J_0(y) = int_0^inf e^{w/2} F_0(y e^w) dw
    # J_k(y) = int_0^inf [e^{w/2} / (k-1)! * int_0^w e^{-u/2} u^{k-1} du] F_0(y e^w) dw
    t_max = max(mp.mpf(12), mp.log(65 / max(y, mp.mpf("1e-18"))) + 12)
    if k == 0:
        return mp.quad(lambda w: mp.exp(w / 2) * mp.erfc(mp.sqrt(y * mp.exp(w))), [0, t_max], maxdegree=6)
    # Closed polynomial in e^{-w/2} for ∫_0^w e^{-u/2} u^{k-1}/(k-1)! du = 2^k (1 - e^{-w/2} ∑_{j<k} (w/2)^j / j!)
    def kernel_weight(w):
        hw = w / 2
        tail_sum = mp.fsum([(hw ** j) / mp.factorial(j) for j in range(k)])
        return (2 ** k) * (mp.exp(hw) - tail_sum)
    return mp.quad(lambda w: kernel_weight(w) * mp.erfc(mp.sqrt(y * mp.exp(w))), [0, t_max], maxdegree=6)


def J_k_rec(max_k: int, y: mp.mpf) -> list[mp.mpf]:
    y = mp.mpf(y)
    F0 = F_k(0, y)
    J = [2 * (mp.exp(-y) / mp.sqrt(mp.pi * y) - F0)]
    for k in range(max_k):
        F_next = F_k(k + 1, y)
        J.append(2 * (J[-1] - F_next))
    return J


def main():
    # 1. Super-exponential point-to-ray crossings x_m where F_{m+2}(x_m) = 4 F_m(x_m)
    ladder = []
    # Bracket progressively smaller x_m as m grows
    lo_guess = {1: mp.mpf("0.01"), 2: mp.mpf("1e-4"), 3: mp.mpf("1e-5"), 4: mp.mpf("1e-6"), 5: mp.mpf("1e-7"), 6: mp.mpf("1e-8")}
    prev_x = mp.mpf("1.0")
    ratio_antitone_ok = True
    for m in range(1, 7):
        hi = prev_x
        lo = lo_guess[m]
        while F_k(m + 2, lo) / F_k(m, lo) <= 4:
            lo /= 10
        while F_k(m + 2, hi) / F_k(m, hi) >= 4:
            hi *= 2
        for _ in range(55):
            mid = (lo + hi) / 2
            if F_k(m + 2, mid) > 4 * F_k(m, mid):
                lo = mid
            else:
                hi = mid
        xm = (lo + hi) / 2
        d_max = (2 * mp.pi / xm) ** 2
        asymp = mp.exp(-2 * mp.sqrt((m + 1) * (m + 2)))
        # Monotonicity spot-check at xm*0.8 vs xm*1.2
        r_left = F_k(m + 2, xm * mp.mpf("0.8")) / F_k(m, xm * mp.mpf("0.8"))
        r_right = F_k(m + 2, xm * mp.mpf("1.2")) / F_k(m, xm * mp.mpf("1.2"))
        if not (r_left > 4 and 4 > r_right):
            ratio_antitone_ok = False
        ladder.append({
            "m": m,
            "x_m": float(xm),
            "D_max": float(d_max),
            "exp_asymp": float(asymp),
            "ratio_xm_over_asymp": float(xm / asymp),
            "r_08": float(r_left),
            "r_12": float(r_right),
        })
        prev_x = xm

    m2_dmax = ladder[1]["D_max"]
    m2_bracket_ok = (170.9e6 < m2_dmax < 175.1e6)
    m4_past_watkins = (ladder[3]["D_max"] > 3e8)

    # 2. Closed J_k(y) recurrence vs direct quadrature
    jk_rows = []
    max_jk_rel_err = 0.0
    for y_str in ["0.01", "0.1", "0.5", "1.0"]:
        y = mp.mpf(y_str)
        rec = J_k_rec(4, y)
        for k in range(5):
            qv = J_k_quad(k, y)
            rel = float(abs(rec[k] - qv) / abs(qv))
            max_jk_rel_err = max(max_jk_rel_err, rel)
            jk_rows.append({"y": float(y), "k": k, "J_rec": float(rec[k]), "J_quad": float(qv), "rel_err": rel})

    # 3. Native-EFT vs Classical with first NON-INERT prime P & Euler-prefix (Y = 251)
    primes_251 = primes_up_to(251)
    champions = [163, 10343, 77683, 85507, 462883, 991027]
    comp_rows = []
    # Check normalized PX/ordinary ratio zeta(2)/zeta(2s) > 1
    ratios = {str(s): float(mp.zeta(2) / mp.zeta(2 * s)) for s in [1.5, 2.0, 2.5]}
    all_ratios_gt_one = all(v > 1.0 for v in ratios.values())

    for D in champions:
        h = class_number_neg(D)
        wD = 6 if D == 3 else (4 if D == 4 else 2)
        L1 = (2 * mp.pi * h) / (wD * mp.sqrt(D))
        xD = 2 * mp.pi / mp.sqrt(D)
        P_non_inert, chiP = first_non_inert_prime(D)
        P_split = first_split_prime(D)

        # Euler-prefix majorant F_ord(s) through Y=251
        def F_euler_ord(s: mp.mpf) -> mp.mpf:
            val = mp.zeta(s) ** 2
            for p in primes_251:
                ps = mp.power(p, -s)
                c = kronecker_neg_d(D, p)
                if c == -1:
                    val *= (1 - ps) / (1 + ps)
                elif c == 0:
                    val *= (1 - ps)
            return val

        def min_k_U(mode: str, max_k: int = 16) -> int:
            # Find smallest k such that there exists delta > 1/2 (on grid) with U_{k} < 1
            deltas = [mp.mpf("0.5") + mp.mpf(i) * mp.mpf("0.1") for i in range(1, 45)]
            for k in range(max_k + 1):
                for delta in deltas:
                    s = delta + mp.mpf("0.5")
                    c_j = mp.sqrt(mp.pi) / 2 if mode.endswith("_o") else (mp.zeta(2) * mp.sqrt(mp.pi) / 2)
                    if mode == "cl_o":
                        F = mp.zeta(s) ** 2
                    elif mode == "sd_px":
                        # GRH47a delta=2 or general split-desert with non-inert P
                        if delta <= 1:
                            continue
                        F = 1 + mp.power(P_non_inert, 1 - delta) * (mp.zeta(mp.mpf("1.5")) ** 2)
                    elif mode == "ep_o":
                        F = F_euler_ord(s)
                    elif mode == "ep_px":
                        F = F_euler_ord(s) / mp.zeta(2 * s)
                    U = (c_j / L1) * ((delta / mp.e) ** delta) * F * (xD ** (mp.mpf("0.5") - delta)) * ((2 * delta) ** (-k))
                    if U < 1:
                        return k
            return 99

        comp_rows.append({
            "D": D,
            "h": h,
            "L1": float(L1),
            "P_non_inert": P_non_inert,
            "chi_P_non_inert": chiP,
            "P_split": P_split,
            "k_cl_ord": min_k_U("cl_o"),
            "k_sd_px_nonInert": min_k_U("sd_px"),
            "k_euler251_ord": min_k_U("ep_o"),
            "k_euler251_px": min_k_U("ep_px"),
        })

    # Explicitly verify D=85,507 has ramified 37 before split 61
    d85507_row = [r for r in comp_rows if r["D"] == 85507][0]
    ramified_fix_ok = (d85507_row["P_non_inert"] == 37 and d85507_row["chi_P_non_inert"] == 0 and d85507_row["P_split"] == 61)

    all_ok = (
        ratio_antitone_ok
        and m2_bracket_ok
        and m4_past_watkins
        and max_jk_rel_err < 1e-12
        and all_ratios_gt_one
        and ramified_fix_ok
    )
    out = {
        "ladder_m1_to_6": ladder,
        "m2_bracket_170_9M_to_175_1M_ok": m2_bracket_ok,
        "m4_Dmax_past_watkins_3e8_ok": m4_past_watkins,
        "max_jk_rel_err": max_jk_rel_err,
        "jk_sample_count": len(jk_rows),
        "zeta2_over_zeta2s": ratios,
        "native_eft_vs_classical_table": comp_rows,
        "ramified_85507_fix_ok": ramified_fix_ok,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({"m2_Dmax": ladder[1]["D_max"], "m4_Dmax": ladder[3]["D_max"], "max_jk_rel_err": max_jk_rel_err, "comp_rows": comp_rows, "all_checks_ok": all_ok}, indent=2))
    assert all_ok


if __name__ == "__main__":
    main()
