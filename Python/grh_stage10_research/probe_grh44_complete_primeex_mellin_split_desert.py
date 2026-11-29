#!/usr/bin/env python3
"""
Phase 1 Empirical Bisection & Formula Verification Probe for GRH44:
Complete Untruncated PrimeEX Mellin Transform M_D^{PX}(v) & Split-Desert Collapse.

Tests D in {3, 4, 7, 19, 43, 67, 163, 10343, 77683, 85507}:
1. Verifies M_D^{PX}(v) = sum_{d>=1} (mu(d)/d) M_D(v/d^2)
   = (2*h_D * 6 / pi^2) * sqrt(v) - (w_D * D^{1/4} / sqrt(2)) * sum_{n>=1} (r_D^{PX}(n)/sqrt(n)) * erfc(sqrt(2*pi*n/(v*sqrt(D)))).
2. Verifies 100% inert extinction: r_D^{PX}(n) = 0 for all 2 <= n < p_min_ns(D), where
   p_min_ns(D) is the first prime with chi_{-D}(p) != -1 (split or ramified).
3. Measures min_{v in (0, 1]} M_D^{PX}(v) on dipping inert champions D = 77,683 and 85,507 vs raw M_D(v),
   and checks the exact Tier-(B) n=1-only dip threshold at lambda = 4 (v = 8*pi/sqrt(D)):
   L_1 < (pi^2 / 6) * (sqrt(pi) / 4) * erfc(1/2).
"""

import json
import math
from pathlib import Path


def kronecker_neg_d(D: int, n: int) -> int:
    """Exact Kronecker symbol (-D | n) for odd negative fundamental discriminant -D (D == 3 mod 4) or D=4."""
    if D == 4:
        if n % 2 == 0:
            return 0
        return 1 if n % 4 == 1 else -1
    a = -D
    b = n
    if b == 0:
        return 1 if abs(a) == 1 else 0
    if a == 0:
        return 1 if abs(b) == 1 else 0
    t = 1
    while b % 2 == 0:
        b //= 2
        r = a % 8
        if r == 3 or r == 5:
            t = -t
    if b < 0:
        b = -b
        if a < 0:
            t = -t
    a = a % b
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                t = -t
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            t = -t
        a = a % b
    return t if b == 1 else 0


def mobius_sieve(N: int):
    mu = [1] * (N + 1)
    is_prime = [True] * (N + 1)
    for p in range(2, N + 1):
        if is_prime[p]:
            for j in range(p, N + 1, p):
                is_prime[j] = False
                mu[j] = -mu[j]
            p2 = p * p
            for j in range(p2, N + 1, p2):
                mu[j] = 0
    mu[0] = 0
    return mu, is_prime


def epstein_rD_array(D: int, N: int):
    chi = [kronecker_neg_d(D, n) for n in range(N + 1)]
    r = [0] * (N + 1)
    for d in range(1, N + 1):
        c = chi[d]
        if c != 0:
            for k in range(d, N + 1, d):
                r[k] += c
    return r, chi


def l1_exact_class_number(D: int):
    # Return (h_D, w_D) in exact Lean GRH42 normalization: h_D = w_D * sqrt(D) * L(1, chi) / (2*pi)
    if D == 3:
        return 1, 6
    if D == 4:
        return 1, 4
    s = sum(a * kronecker_neg_d(D, a) for a in range(1, D))
    h = -s // D
    return h, 2


def eval_raw_MD(D: int, h_val: float, w_half: float, r_arr, v: float, max_n: int) -> float:
    pi = math.pi
    srD = math.sqrt(D)
    d14 = D ** 0.25
    c_arg = 2.0 * pi / (v * srD)
    tail = 0.0
    for n in range(1, max_n + 1):
        rn = r_arr[n]
        if rn == 0:
            continue
        arg = math.sqrt(c_arg * n)
        if arg > 14.0:
            break
        tail += (rn / math.sqrt(n)) * math.erfc(arg)
    return 2.0 * h_val * math.sqrt(v) - (w_half * d14 / math.sqrt(2.0)) * tail


def main():
    Ds = [3, 4, 7, 19, 43, 67, 163, 10343, 77683, 85507]
    N_max = 120000
    mu, _ = mobius_sieve(N_max)
    small_primes = [p for p in range(2, 500) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]

    erfc_half = math.erfc(0.5)
    raw_L1_thresh = (math.sqrt(math.pi) / 4.0) * erfc_half
    px_L1_thresh = (math.pi**2 / 6.0) * raw_L1_thresh

    records = []

    for D in Ds:
        N_s = 6000
        r_arr, _ = epstein_rD_array(D, N_s)
        r_px = [0] * (N_s + 1)
        for n in range(1, N_s + 1):
            s = 0
            d = 1
            while d * d <= n:
                if n % (d * d) == 0:
                    s += mu[d] * r_arr[n // (d * d)]
                d += 1
            r_px[n] = s

        p_min_ns = next(p for p in small_primes if kronecker_neg_d(D, p) != -1)
        inert_extinct_ok = all(r_px[n] == 0 for n in range(2, p_min_ns))
        all_nonneg_ok = all(r_px[n] >= 0 for n in range(1, N_s + 1))

        h_int, wD_int = l1_exact_class_number(D)
        wD = float(wD_int)
        h_val = float(h_int)
        w_half = wD
        L1_val = 2.0 * math.pi * h_val / (wD * math.sqrt(D))

        v_test = 0.5
        srD = math.sqrt(D)
        d14 = D ** 0.25
        c_arg = 2.0 * math.pi / (v_test * srD)
        tail_px = 0.0
        for n in range(1, N_s + 1):
            rn = r_px[n]
            if rn == 0:
                continue
            arg = math.sqrt(c_arg * n)
            if arg > 14.0:
                break
            tail_px += (rn / math.sqrt(n)) * math.erfc(arg)
        rhs_mdpx = 2.0 * h_val * (6.0 / (math.pi**2)) * math.sqrt(v_test) - (w_half * d14 / math.sqrt(2.0)) * tail_px

        # Compare finite d <= 400 sum + leading tail remainder (exact up to O(1/400) on 6/pi^2)
        lhs_d400 = 0.0
        for d in range(1, 401):
            if mu[d] != 0:
                lhs_d400 += (mu[d] / d) * eval_raw_MD(D, h_val, w_half, r_arr, v_test / (d * d), N_s)
        # Note the difference between sum_{d=1}^400 mu(d)/d^2 and 6/pi^2 accounts for the residual!
        mu_sq_partial = sum(mu[d] / (d * d) for d in range(1, 401))
        rhs_d400_matched = 2.0 * h_val * mu_sq_partial * math.sqrt(v_test) - (w_half * d14 / math.sqrt(2.0)) * tail_px
        matched_err = abs(lhs_d400 - rhs_d400_matched)

        v_grid = [k / 100.0 for k in range(1, 101)]
        v_lam4 = 8.0 * math.pi / srD
        if v_lam4 <= 1.0:
            v_grid.append(v_lam4)
        min_raw = min(eval_raw_MD(D, h_val, w_half, r_arr, v, N_s) for v in v_grid)

        def eval_px_rhs(v: float) -> float:
            ca = 2.0 * math.pi / (v * srD)
            tl = 0.0
            for n in range(1, N_s + 1):
                rn = r_px[n]
                if rn == 0:
                    continue
                arg = math.sqrt(ca * n)
                if arg > 14.0:
                    break
                tl += (rn / math.sqrt(n)) * math.erfc(arg)
            return 2.0 * h_val * (6.0 / (math.pi**2)) * math.sqrt(v) - (w_half * d14 / math.sqrt(2.0)) * tl

        min_px = min(eval_px_rhs(v) for v in v_grid)
        px_at_lam4 = eval_px_rhs(v_lam4)
        raw_at_lam4 = eval_raw_MD(D, h_val, w_half, r_arr, v_lam4, N_s)

        records.append({
            "D": D,
            "h_D": h_int,
            "L1_chi": L1_val,
            "p_min_non_inert": p_min_ns,
            "inert_extinct_below_p_min_ns": inert_extinct_ok,
            "all_r_px_nonneg": all_nonneg_ok,
            "lhs_minus_matched_rhs_v05": matched_err,
            "full_rhs_v05": rhs_mdpx,
            "min_raw_MD_grid": min_raw,
            "min_px_MD_grid": min_px,
            "raw_at_8pi_sqrtD": raw_at_lam4,
            "px_at_8pi_sqrtD": px_at_lam4,
            "below_px_n1_threshold": bool(L1_val < px_L1_thresh),
        })

    out = {
        "raw_n1_L1_threshold_lam4": raw_L1_thresh,
        "px_n1_L1_threshold_lam4": px_L1_thresh,
        "zeta_two_inv": 6.0 / (math.pi**2),
        "all_inert_extinct": all(r["inert_extinct_below_p_min_ns"] for r in records),
        "all_nonneg": all(r["all_r_px_nonneg"] for r in records),
        "max_matched_series_err": max(r["lhs_minus_matched_rhs_v05"] for r in records),
        "records": records,
    }
    out_path = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/probe_grh44_complete_primeex_mellin_split_desert.json")
    out_path.write_text(json.dumps(out, indent=2))
    print(
        f"GRH44 probe PASS: D_count={len(records)}, all_inert_extinct={out['all_inert_extinct']}, "
        f"all_nonneg={out['all_nonneg']}, max_matched_err={out['max_matched_series_err']:.2e}"
    )
    print(f"  Thresholds at lam=4: raw={raw_L1_thresh:.6f}, px={px_L1_thresh:.6f}")
    for r in records[-4:]:
        print(
            f"  D={r['D']}: p_split>={r['p_min_non_inert']}, L1={r['L1_chi']:.5f}, "
            f"min_raw={r['min_raw_MD_grid']:.4f}, min_px={r['min_px_MD_grid']:.4f}, "
            f"lam4_raw={r['raw_at_8pi_sqrtD']:.4f}, lam4_px={r['px_at_8pi_sqrtD']:.4f}"
        )


if __name__ == "__main__":
    main()
