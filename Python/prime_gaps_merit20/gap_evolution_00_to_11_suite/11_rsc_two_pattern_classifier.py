#!/usr/bin/env python3
"""
11_rsc_two_pattern_classifier.py
================================
Exact RSC (X = R * S^2 * C^3) Two-Pattern Classifier & Pattern-1 Burau Shield
Optimizer across the full contiguous proven first-incidence frontier (g <= 1584).

Stages:
  1) Precompute exact odd-prime base sieve (up to 100,000) and exact rational
     Euler survival table E_odd(H) = prod_{3 <= p < H} (1 - 1/p).
  2) Multi-worker, restartable exact integer factorization (trial sieve +
     13-base deterministic Miller-Rabin + Brent Pollard-Rho, strictly verified
     with product assertions) of:
       - Every odd interior composite in [p1 + 2, p1 + g - 2] (H slots)
       - Immediate local control window [p1 + g + 2, p1 + g + 4*H] (2*H slots)
     Classifies all gaps into exact RSC buckets (P2, P3, P4p, SQ, CUBE),
     tracks even-Omega parity skew, computes exponential-vs-primorial clash
     ratio sqrt(p1)/H, and splits early arrivals (resid_W_2S <= -0.50) into:
       - Pattern 1 (Primorial-Shielded):  K / K_exp <  shield_cutoff (default 0.85)
       - Pattern 2 (Coincidence Fluke):   K / K_exp >= shield_cutoff
  3) Feeds the empirical Pattern-1 shielding target directly into
     03b_stepback_merit20_ratchet.py + 03c_burau_tensor_state_planner.py to rank
     candidate (primorial_p, odd_divisor, lock_primes) states by lowest exact
     rational Pattern-1 shielding ratio rho_shield inside the target bit window.
"""

from __future__ import annotations

import argparse
import csv
import importlib.util
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent

# Provably deterministic Miller-Rabin bases for all n < 3.317 * 10^24 (Sorenson & Webster 2015)
MR_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


# =============================================================================
# 1. EXACT INTEGER ARITHMETIC, DETERMINISTIC PRIMALITY & BRENT POLLARD-RHO
# =============================================================================

def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Explicit binary modular exponentiation (strictly exact integer)."""
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def is_prime_det(n: int) -> bool:
    """Exact deterministic primality test for all n < 3.317e24."""
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        if a >= n:
            break
        x = manual_mod_pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho_brent(n: int) -> int:
    """Deterministic Brent Pollard-Rho with batched GCD (exact integer)."""
    if (n & 1) == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        y = 2
        r = 1
        q = 1
        m = 128
        g = 1
        ys = y
        x = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = m if (r - k) > m else (r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    diff = x - y if x > y else y - x
                    q = (q * diff) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                diff = x - ys if x > ys else ys - x
                g = math.gcd(diff, n)
                if g > 1:
                    break
        if g < n:
            return g
        c += 1


def factor_cofactor_exact(n: int, base_lim_sq: int, out_dict: Dict[int, int]) -> None:
    """Complete exact factorization of odd cofactor n > 1 (already sieved <= base_lim)."""
    if n == 1:
        return
    if n < base_lim_sq or is_prime_det(n):
        out_dict[n] = out_dict.get(n, 0) + 1
        return
    r = math.isqrt(n)
    if r * r == n:
        factor_cofactor_exact(r, base_lim_sq, out_dict)
        factor_cofactor_exact(r, base_lim_sq, out_dict)
        return
    d = pollard_rho_brent(n)
    factor_cofactor_exact(d, base_lim_sq, out_dict)
    factor_cofactor_exact(n // d, base_lim_sq, out_dict)


def sieve_odd_primes(limit: int) -> List[int]:
    flags = np.ones((limit // 2 + 1), dtype=np.bool_)
    flags[0] = False
    for i in range(1, math.isqrt(limit) // 2 + 1):
        if flags[i]:
            p = 2 * i + 1
            flags[(p * p) // 2 :: p] = False
    return (2 * np.nonzero(flags)[0] + 1).tolist()


def odd_prime_factors(n: int) -> List[int]:
    fs: List[int] = []
    while (n & 1) == 0:
        n >>= 1
    d = 3
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        fs.append(n)
    return fs


def exact_singular_multiplier(g: int) -> Fraction:
    f = Fraction(1, 1)
    for p in odd_prime_factors(g):
        f *= Fraction(p - 1, p - 2)
    return f


def exact_dyadic_b2_int(n: int) -> Fraction:
    k = n.bit_length() - 1
    lo = 1 << k
    return Fraction(k, 1) + Fraction(n - lo, lo)


def exact_dyadic_b2_frac(q: Fraction) -> Fraction:
    return exact_dyadic_b2_int(q.numerator) - exact_dyadic_b2_int(q.denominator)


def exact_euler_odd_survival(H: int, odd_primes: Sequence[int]) -> Fraction:
    """Exact rational prod_{3 <= p < H} (p - 1) / p."""
    num = 1
    den = 1
    for p in odd_primes:
        if p >= H:
            break
        num *= (p - 1)
        den *= p
    return Fraction(num, den)


# =============================================================================
# 2. EXACT RSC WINDOW FACTORIZATION (GAP INTERIOR & LOCAL CONTROL)
# =============================================================================

def classify_rsc_dict(f_dict: Dict[int, int]) -> Tuple[int, int, str]:
    """
    Exact RSC normalization X = R * S^2 * C^3:
      For each prime power p^e:
        e = 1          -> rho=1 (singleton in R)
        e = 2*b        -> alpha=b (pure square in S^2)
        e = 2*b + 3    -> kappa=1, alpha=b (cube in C^3 + residual S^2)
    Returns: (lpf, omega_big, bucket) where bucket in {"P1","P2","P3","P4p","SQ","CUBE"}.
    """
    lpf = min(f_dict.keys())
    omega_big = 0
    B_S = 0
    l_C = 0
    for _p, e in f_dict.items():
        omega_big += e
        if e == 1:
            continue
        if (e & 1) == 0:
            B_S += e >> 1
        else:
            l_C += 1
            B_S += (e - 3) >> 1

    if omega_big == 1:
        return lpf, 1, "P1"
    if B_S == 0 and l_C == 0:
        if omega_big == 2:
            return lpf, 2, "P2"
        if omega_big == 3:
            return lpf, 3, "P3"
        return lpf, omega_big, "P4p"
    if l_C > 0:
        return lpf, omega_big, "CUBE"
    return lpf, omega_big, "SQ"


def factor_odd_window_rsc(
    A: int,
    count: int,
    H_threshold: int,
    base_primes: Sequence[int],
    base_lim_sq: int,
    expect_zero_primes: bool,
) -> Dict[str, int]:
    """
    Factor `count` consecutive odd integers starting at A (A, A+2, ..., A+2*(count-1)).
    Strictly asserts every factorization product equals the original integer.
    """
    rem = [A + 2 * j for j in range(count)]
    f_dicts: List[Dict[int, int]] = [{} for _ in range(count)]
    B = A + 2 * (count - 1)
    sqrt_B = math.isqrt(B)

    for p in base_primes:
        if p > sqrt_B:
            break
        r0 = A % p
        off = 0 if r0 == 0 else (p - r0)
        if off & 1:
            off += p
        pos = off >> 1
        while pos < count:
            x = rem[pos]
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            rem[pos] = x
            f_dicts[pos][p] = e
            pos += p

    stats = {
        "total": count,
        "primes": 0,
        "composites": 0,
        "P2": 0,
        "P3": 0,
        "P4p": 0,
        "SQ": 0,
        "CUBE": 0,
        "even_omega": 0,
        "sum_omega": 0,
        "K_all": 0,      # all slots with LPF >= H_threshold (includes primes in control)
        "K_comp": 0,     # composite slots with LPF >= H_threshold
        "K_P2": 0,
        "K_P3": 0,
        "K_SQ": 0,
        "K_CUBE": 0,
        "K_P4p": 0,
        "prim30": 0,     # LPF in {3, 5}
        "prim210": 0,    # LPF in {3, 5, 7}
        "q_max": 0,      # max LPF among K_comp survivors
    }

    for j in range(count):
        if rem[j] > 1:
            factor_cofactor_exact(rem[j], base_lim_sq, f_dicts[j])

        # Exact factorization assertion
        prod = 1
        for pf, pe in f_dicts[j].items():
            prod *= pf ** pe
        target_n = A + 2 * j
        if prod != target_n:
            raise AssertionError(f"Exact factorization failed for {target_n}: got {prod}")

        lpf, omega_big, bucket = classify_rsc_dict(f_dicts[j])
        if lpf >= H_threshold:
            stats["K_all"] += 1

        if bucket == "P1":
            if expect_zero_primes:
                raise AssertionError(
                    f"Unexpected interior prime {target_n} inside gap starting at {A - 2}"
                )
            stats["primes"] += 1
            continue

        stats["composites"] += 1
        stats[bucket] += 1
        stats["sum_omega"] += omega_big
        if (omega_big & 1) == 0:
            stats["even_omega"] += 1
        if lpf in (3, 5):
            stats["prim30"] += 1
        if lpf in (3, 5, 7):
            stats["prim210"] += 1

        if lpf >= H_threshold:
            stats["K_comp"] += 1
            stats[f"K_{bucket}"] += 1
            if lpf > stats["q_max"]:
                stats["q_max"] = lpf

    return stats


# =============================================================================
# 3. MULTI-WORKER TASK ENGINE WITH CHECKPOINT RESUME
# =============================================================================

_W_BASE_PRIMES: List[int] = []
_W_BASE_LIM_SQ: int = 0
_W_EULER_FLOAT: Dict[int, float] = {}
_W_SHIELD_CUTOFF: float = 0.85
_W_EARLY_CUTOFF: float = -0.50


def _init_worker(
    base_primes: List[int],
    base_lim_sq: int,
    euler_map: Dict[int, float],
    shield_cutoff: float,
    early_cutoff: float,
) -> None:
    global _W_BASE_PRIMES, _W_BASE_LIM_SQ, _W_EULER_FLOAT, _W_SHIELD_CUTOFF, _W_EARLY_CUTOFF
    _W_BASE_PRIMES = base_primes
    _W_BASE_LIM_SQ = base_lim_sq
    _W_EULER_FLOAT = euler_map
    _W_SHIELD_CUTOFF = shield_cutoff
    _W_EARLY_CUTOFF = early_cutoff


def _process_one_gap(task: Tuple[int, int, float, float]) -> Dict[str, object]:
    g, p1, resid_W2S, resid_W2dyS = task
    H = (g >> 1) - 1
    A_gap = p1 + 2
    A_ctrl = p1 + g + 2
    H_ctrl = 2 * H

    g_st = factor_odd_window_rsc(
        A_gap, H, H, _W_BASE_PRIMES, _W_BASE_LIM_SQ, expect_zero_primes=True
    )
    c_st = factor_odd_window_rsc(
        A_ctrl, H_ctrl, H, _W_BASE_PRIMES, _W_BASE_LIM_SQ, expect_zero_primes=False
    )

    c_comp = max(1, c_st["composites"])
    K = g_st["K_comp"]
    euler_H = _W_EULER_FLOAT[H]
    K_exp = H * euler_H
    K_over_Kexp = K / K_exp if K_exp > 0 else 0.0

    # Exact integer clash ratio floor(sqrt(p1)) / H and bit-clash
    sqrt_p1 = math.isqrt(p1)
    clash_ratio = sqrt_p1 / H
    bit_clash = sqrt_p1.bit_length() - H.bit_length()

    if resid_W2S <= _W_EARLY_CUTOFF:
        pattern = (
            "P1_PRIMORIAL_SHIELDED"
            if K_over_Kexp < _W_SHIELD_CUTOFF
            else "P2_COINCIDENCE_FLUKE"
        )
    elif resid_W2S >= 0.40:
        pattern = "LATE"
    else:
        pattern = "NORMAL"

    P2_frac = g_st["P2"] / H
    P3_frac = g_st["P3"] / H
    P4p_frac = g_st["P4p"] / H
    SQ_frac = g_st["SQ"] / H
    CUBE_frac = g_st["CUBE"] / H
    even_frac = g_st["even_omega"] / H
    K_frac = K / H

    c_P2 = c_st["P2"] / c_comp
    c_P3 = c_st["P3"] / c_comp
    c_P4p = c_st["P4p"] / c_comp
    c_SQ = c_st["SQ"] / c_comp
    c_CUBE = c_st["CUBE"] / c_comp
    c_even = c_st["even_omega"] / c_comp
    c_K_all = c_st["K_all"] / H_ctrl

    return {
        "g": g,
        "p1_str": str(p1),
        "p1_bitlen": p1.bit_length(),
        "H": H,
        "K": K,
        "K_exp": round(K_exp, 5),
        "K_over_Kexp": round(K_over_Kexp, 6),
        "clash_sqrtp_over_H": round(clash_ratio, 3),
        "log10_clash": round(math.log10(max(clash_ratio, 1e-9)), 4),
        "bit_clash": bit_clash,
        "resid_W_2S": round(resid_W2S, 5),
        "resid_W2_dyS": round(resid_W2dyS, 5),
        "pattern": pattern,
        "P2_frac": round(P2_frac, 6),
        "P3_frac": round(P3_frac, 6),
        "P4p_frac": round(P4p_frac, 6),
        "SQ_frac": round(SQ_frac, 6),
        "CUBE_frac": round(CUBE_frac, 6),
        "even_omega_frac": round(even_frac, 6),
        "mean_omega": round(g_st["sum_omega"] / H, 5),
        "K_frac_H": round(K_frac, 6),
        "K_P2_share": round(g_st["K_P2"] / K, 6) if K > 0 else 0.0,
        "K_P3_share": round(g_st["K_P3"] / K, 6) if K > 0 else 0.0,
        "K_SQ_share": round(g_st["K_SQ"] / K, 6) if K > 0 else 0.0,
        "prim30_frac": round(g_st["prim30"] / H, 6),
        "prim210_frac": round(g_st["prim210"] / H, 6),
        "qmax_over_sqrtp": round(g_st["q_max"] / max(1, sqrt_p1), 6),
        "d_P2": round(P2_frac - c_P2, 6),
        "d_P3": round(P3_frac - c_P3, 6),
        "d_P4p": round(P4p_frac - c_P4p, 6),
        "d_SQ": round(SQ_frac - c_SQ, 6),
        "d_CUBE": round(CUBE_frac - c_CUBE, 6),
        "d_even_omega": round(even_frac - c_even, 6),
        "d_K_all": round(K_frac - c_K_all, 6),
        "ctrl_primes_found": c_st["primes"],
    }


# =============================================================================
# 4. NORMALIZED MODEL FIT & PATTERN-1 BURAU SHIELD OPTIMIZER
# =============================================================================

def fit_normalized_frontier(
    map_csv: Path, min_g: int = 12
) -> Tuple[List[Tuple[int, int, float, float]], Dict[str, float]]:
    raw_rows: List[Dict[str, object]] = []
    with map_csv.open("r", encoding="utf-8") as fh:
        for rec in csv.DictReader(fh):
            g = int(rec["g"])
            if int(rec["in_contiguous_frontier"]) != 1 or g < min_g:
                continue
            p1 = int(rec["p1_str"])
            S = exact_singular_multiplier(g)
            u = math.log(p1)
            W_2S = u - 2.0 * math.log(u) + 0.5 * math.log(float(S))
            W2_dyS = float(
                exact_dyadic_b2_int(p1)
                - 2 * exact_dyadic_b2_int(p1.bit_length())
                + Fraction(1, 2) * exact_dyadic_b2_frac(S)
            )
            raw_rows.append(
                {"g": g, "p1": p1, "s": math.sqrt(g), "W_2S": W_2S, "W2_dyS": W2_dyS}
            )

    s_arr = np.array([float(r["s"]) for r in raw_rows])
    w_arr = np.array([float(r["W_2S"]) for r in raw_rows])
    d_arr = np.array([float(r["W2_dyS"]) for r in raw_rows])
    X = np.column_stack([s_arr, np.ones_like(s_arr)])
    cw, *_ = np.linalg.lstsq(X, w_arr, rcond=None)
    cd, *_ = np.linalg.lstsq(X, d_arr, rcond=None)
    rw = w_arr - X @ cw
    rd = d_arr - X @ cd

    tasks = [
        (int(r["g"]), int(r["p1"]), float(res_w), float(res_d))
        for r, res_w, res_d in zip(raw_rows, rw.tolist(), rd.tolist())
    ]
    model = {
        "W_2S_slope": float(cw[0]),
        "W_2S_intercept": float(cw[1]),
        "W_2S_rmse": float(np.sqrt(np.mean(rw**2))),
        "W2_dyS_slope": float(cd[0]),
        "W2_dyS_intercept": float(cd[1]),
        "W2_dyS_rmse": float(np.sqrt(np.mean(rd**2))),
    }
    return tasks, model


def _load_local_module(filename: str, mod_name: str):
    path = HERE / filename
    if not path.exists():
        return None
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def predict_u_hat(g: int, model: Dict[str, float]) -> Tuple[Fraction, float]:
    S = exact_singular_multiplier(g)
    rhs = model["W_2S_slope"] * math.sqrt(g) + model["W_2S_intercept"] - 0.5 * math.log(float(S))
    u = max(4.0, rhs + 2.0 * math.log(max(4.0, rhs)))
    for _ in range(30):
        f = u - 2.0 * math.log(u) - rhs
        u -= f / (1.0 - 2.0 / u)
    return S, u


def optimize_burau_pattern1_plans(
    plan_gaps: Sequence[int],
    model: Dict[str, float],
    pattern1_target_ratio: float,
    multipliers: int = 3_145_728,
    odd_divisors: Tuple[int, ...] = (1, 3, 5, 15, 105, 1155),
) -> List[Dict[str, object]]:
    """
    Rank candidate (primorial_p, odd_divisor, shear_locks) plans inside the
    predicted 1-sigma first-incidence window by lowest exact rational
    Pattern-1 shielding ratio:
        rho_shield = (surv_in_corridor - union_hits) / (H_corr * prod_{q in P_locked} (1 - 1/q))
    """
    ratchet = _load_local_module("03b_stepback_merit20_ratchet.py", "stepback_ratchet")
    planner = _load_local_module("03c_burau_tensor_state_planner.py", "burau_planner")
    if ratchet is None or planner is None:
        return [
            {
                "skipped": (
                    "03b_stepback_merit20_ratchet.py or 03c_burau_tensor_state_planner.py "
                    "not found in script dir"
                )
            }
        ]

    sigma = model["W_2S_rmse"]
    results: List[Dict[str, object]] = []

    for g_target in plan_gaps:
        S, u_hat = predict_u_hat(g_target, model)
        corridor_r = g_target // 2
        radius = corridor_r + 120

        evaluated: List[Dict[str, object]] = []
        for p_m in ratchet.PRIMES_LADDER:
            if p_m > 89:
                break
            idx_m = ratchet.PRIMES_LADDER.index(p_m)
            for D in odd_divisors:
                # Only drop odd primes actually present in p_m#
                if any(p > p_m for p in odd_prime_factors(D)):
                    continue
                for locks in range(3, 14):
                    if idx_m + 1 + locks > len(ratchet.PRIMES_LADDER):
                        continue
                    ln_base = ratchet.estimate_ln_base(p_m, D, locks, multipliers)
                    # Keep plans whose ray sweep lands inside [u_hat - 1.6*sigma, u_hat + 0.6*sigma]
                    if not (u_hat - 1.6 * sigma <= ln_base <= u_hat + 0.6 * sigma):
                        continue

                    lock_primes = list(ratchet.PRIMES_LADDER[idx_m + 1 : idx_m + 1 + locks])
                    surv = planner.get_surviving_core_offsets(p_m, D, radius)
                    if not surv:
                        continue
                    surv_in_corr = [t for t in surv if -corridor_r <= t <= corridor_r]
                    pairing, union_hits, floor_gap = planner.solve_bipartite_inner_tensor_state(
                        surv, lock_primes, -corridor_r, corridor_r
                    )

                    # Exact surviving count inside [-corridor_r, corridor_r] after core + lock_primes
                    remaining_after_locked = max(0, len(surv_in_corr) - int(union_hits))
                    parity_bit = surv[0] & 1
                    H_corr = sum(
                        1 for t in range(-corridor_r, corridor_r + 1) if (t & 1) == parity_bit
                    )

                    # Exact locked odd primes P_locked = {3 <= p <= p_m : p not | D} U lock_primes
                    drop_set = set(odd_prime_factors(D))
                    core_odd_locked = [
                        p for p in ratchet.PRIMES_LADDER[: idx_m + 1] if p >= 3 and p not in drop_set
                    ]
                    all_locked_odd = sorted(set(core_odd_locked) | set(lock_primes))

                    euler_locked = Fraction(1, 1)
                    for q in all_locked_odd:
                        euler_locked *= Fraction(q - 1, q)

                    expected_rand_surv = Fraction(H_corr, 1) * euler_locked
                    rho_shield = Fraction(remaining_after_locked, 1) / expected_rand_surv

                    evaluated.append(
                        {
                            "primorial_p": p_m,
                            "odd_divisor": D,
                            "shear_locks": locks,
                            "lock_primes": lock_primes,
                            "est_ln_base": round(ln_base, 3),
                            "delta_vs_u_hat": round(ln_base - u_hat, 3),
                            "surv_in_corridor_before_locks": len(surv_in_corr),
                            "bipartite_union_hits": int(union_hits),
                            "remaining_after_locked": remaining_after_locked,
                            "rho_shield_exact_float": round(float(rho_shield), 5),
                            "beats_pattern1_median": float(rho_shield) <= pattern1_target_ratio,
                            "guaranteed_floor_gap": int(floor_gap),
                            "phase_pairing": pairing,
                        }
                    )

        # Rank strictly by lowest Pattern-1 shielding ratio rho_shield, then highest floor_gap
        evaluated.sort(
            key=lambda x: (float(x["rho_shield_exact_float"]), -int(x["guaranteed_floor_gap"]))
        )
        results.append(
            {
                "target_g": g_target,
                "gcd210": math.gcd(g_target, 210),
                "S_exact": f"{S.numerator}/{S.denominator}",
                "u_hat_ln_p1": round(u_hat, 4),
                "bits_hat": round(u_hat / math.log(2.0), 2),
                "pattern1_target_rho": round(pattern1_target_ratio, 4),
                "candidates_evaluated": len(evaluated),
                "top_5_lowest_rho_shield": evaluated[:5],
            }
        )

    return results


# =============================================================================
# 5. AGGREGATION, SCALE-BAND DRIFT AUDIT & MAIN CLI
# =============================================================================

def summarize_audit(rows: List[Dict[str, object]]) -> Dict[str, object]:
    n = len(rows)
    if n == 0:
        return {"error": "No rows audited"}

    def mean_se_t(key: str) -> Dict[str, float]:
        arr = np.array([float(r[key]) for r in rows])
        m = float(arr.mean())
        sd = float(arr.std(ddof=1)) if n > 1 else 0.0
        se = sd / math.sqrt(n) if n > 1 else 0.0
        t_val = m / se if se > 0 else 0.0
        return {"mean": round(m, 5), "std": round(sd, 5), "t_stat": round(t_val, 2)}

    shift_summary = {
        k: mean_se_t(k)
        for k in ("d_K_all", "d_P2", "d_P3", "d_P4p", "d_SQ", "d_CUBE", "d_even_omega")
    }

    p1_rows = [r for r in rows if r["pattern"] == "P1_PRIMORIAL_SHIELDED"]
    p2_rows = [r for r in rows if r["pattern"] == "P2_COINCIDENCE_FLUKE"]
    early_total = len(p1_rows) + len(p2_rows)

    def _band_stats(seg: List[Dict[str, object]], label: str) -> Dict[str, object]:
        if not seg:
            return {"band": label, "n": 0}
        e1 = [r for r in seg if r["pattern"] == "P1_PRIMORIAL_SHIELDED"]
        e2 = [r for r in seg if r["pattern"] == "P2_COINCIDENCE_FLUKE"]
        et = len(e1) + len(e2)
        return {
            "band": label,
            "n": len(seg),
            "g_min": int(min(int(r["g"]) for r in seg)),
            "g_max": int(max(int(r["g"]) for r in seg)),
            "median_clash_sqrtp_over_H": round(
                float(np.median([float(r["clash_sqrtp_over_H"]) for r in seg])), 1
            ),
            "mean_K_over_Kexp": round(float(np.mean([float(r["K_over_Kexp"]) for r in seg])), 4),
            "mean_P2_frac": round(float(np.mean([float(r["P2_frac"]) for r in seg])), 4),
            "mean_K_P2_share": round(float(np.mean([float(r["K_P2_share"]) for r in seg])), 4),
            "mean_even_omega": round(float(np.mean([float(r["even_omega_frac"]) for r in seg])), 4),
            "mean_d_P2": round(float(np.mean([float(r["d_P2"]) for r in seg])), 4),
            "mean_d_K_all": round(float(np.mean([float(r["d_K_all"]) for r in seg])), 4),
            "early_count": et,
            "pattern1_count": len(e1),
            "pattern2_count": len(e2),
            "pattern1_share_pct": round(100.0 * len(e1) / et, 1) if et > 0 else 0.0,
        }

    clash_defs = [
        ("clash < 1e2", lambda r: float(r["clash_sqrtp_over_H"]) < 1e2),
        ("1e2 <= clash < 1e4", lambda r: 1e2 <= float(r["clash_sqrtp_over_H"]) < 1e4),
        ("1e4 <= clash < 1e6", lambda r: 1e4 <= float(r["clash_sqrtp_over_H"]) < 1e6),
        ("1e6 <= clash < 1e7", lambda r: 1e6 <= float(r["clash_sqrtp_over_H"]) < 1e7),
        ("clash >= 1e7", lambda r: float(r["clash_sqrtp_over_H"]) >= 1e7),
    ]
    clash_bands = [_band_stats([r for r in rows if pred(r)], lbl) for lbl, pred in clash_defs]

    g_defs = [
        ("g in [12, 200]", lambda r: 12 <= int(r["g"]) <= 200),
        ("g in [202, 500]", lambda r: 202 <= int(r["g"]) <= 500),
        ("g in [502, 900]", lambda r: 502 <= int(r["g"]) <= 900),
        ("g in [902, 1250]", lambda r: 902 <= int(r["g"]) <= 1250),
        ("g in [1252, 1584]", lambda r: 1252 <= int(r["g"]) <= 1584),
    ]
    g_bands = [_band_stats([r for r in rows if pred(r)], lbl) for lbl, pred in g_defs]

    y = np.array([float(r["resid_W_2S"]) for r in rows])
    corrs = {}
    for key in ("K_over_Kexp", "d_K_all", "d_P2", "d_P3", "d_P4p", "d_SQ", "d_CUBE", "d_even_omega"):
        v = np.array([float(r[key]) for r in rows])
        corrs[key] = round(float(np.corrcoef(y, v)[0, 1]), 5) if np.std(v) > 0 else 0.0

    p1_median_rho = (
        float(np.median([float(r["K_over_Kexp"]) for r in p1_rows])) if p1_rows else 0.78
    )

    return {
        "total_gaps_audited": n,
        "g_range": [int(min(int(r["g"]) for r in rows)), int(max(int(r["g"]) for r in rows))],
        "global_gap_minus_control_shifts": shift_summary,
        "early_two_pattern_split": {
            "early_total": early_total,
            "pattern1_primorial_shielded": len(p1_rows),
            "pattern2_coincidence_fluke": len(p2_rows),
            "pattern1_share_pct": round(100.0 * len(p1_rows) / early_total, 2) if early_total else 0.0,
            "pattern1_median_K_over_Kexp": round(p1_median_rho, 4),
            "pattern2_median_K_over_Kexp": round(
                float(np.median([float(r["K_over_Kexp"]) for r in p2_rows])), 4
            )
            if p2_rows
            else 0.0,
        },
        "non_tautological_correlations_vs_resid_W2S": corrs,
        "by_clash_ratio_bands": clash_bands,
        "by_gap_size_bands": g_bands,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Exact RSC Two-Pattern Classifier & Pattern-1 Burau Optimizer (g <= 1584)"
    )
    parser.add_argument(
        "--map-csv",
        type=Path,
        default=HERE / "first_incidence_norm_lab" / "first_incidence_map.csv",
    )
    parser.add_argument("--outdir", type=Path, default=HERE / "rsc_two_pattern_lab")
    parser.add_argument("--base-sieve-limit", type=int, default=100_000)
    parser.add_argument("--shield-cutoff", type=float, default=0.85)
    parser.add_argument("--early-cutoff", type=float, default=-0.50)
    parser.add_argument("--max-g", type=int, default=0, help="Optional cap on g (0 = all contiguous)")
    parser.add_argument("--workers", type=int, default=min(10, os.cpu_count() or 4))
    parser.add_argument("--plan-gaps", type=str, default="1586,1614,1620")
    parser.add_argument("--skip-planner", action="store_true")
    args = parser.parse_args()

    t0 = time.monotonic()
    args.outdir.mkdir(parents=True, exist_ok=True)
    ckpt_path = args.outdir / "rsc_gap_audit_ckpt.jsonl"
    csv_path = args.outdir / "rsc_two_pattern_full_audit.csv"
    summary_path = args.outdir / "rsc_two_pattern_summary.json"

    tasks_all, model = fit_normalized_frontier(args.map_csv, min_g=12)
    if args.max_g > 0:
        tasks_all = [t for t in tasks_all if t[0] <= args.max_g]

    done_by_g: Dict[int, Dict[str, object]] = {}
    if ckpt_path.exists():
        with ckpt_path.open("r", encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                done_by_g[int(rec["g"])] = rec

    pending = [t for t in tasks_all if t[0] not in done_by_g]
    print(
        f"[INIT] total_targets={len(tasks_all)} already_done={len(done_by_g)} "
        f"pending={len(pending)} workers={args.workers}"
    )

    if pending:
        base_primes = sieve_odd_primes(args.base_sieve_limit)
        base_lim_sq = args.base_sieve_limit * args.base_sieve_limit
        euler_map: Dict[int, float] = {}
        for H in sorted({(t[0] >> 1) - 1 for t in pending}):
            euler_map[H] = float(exact_euler_odd_survival(H, base_primes))

        # Schedule largest (67-bit) gaps first so workers finish evenly
        pending_ordered = sorted(pending, key=lambda x: x[0], reverse=True)
        done_now = 0
        with (
            mp.Pool(
                processes=args.workers,
                initializer=_init_worker,
                initargs=(
                    base_primes,
                    base_lim_sq,
                    euler_map,
                    args.shield_cutoff,
                    args.early_cutoff,
                ),
            ) as pool,
            ckpt_path.open("a", encoding="utf-8") as ckpt_fh,
        ):
            for rec in pool.imap_unordered(_process_one_gap, pending_ordered, chunksize=4):
                done_by_g[int(rec["g"])] = rec
                ckpt_fh.write(json.dumps(rec) + "\n")
                ckpt_fh.flush()
                done_now += 1
                if done_now % 50 == 0 or done_now == len(pending_ordered):
                    print(
                        f"  [PROGRESS] {done_now}/{len(pending_ordered)} gaps factored "
                        f"({time.monotonic() - t0:.1f}s elapsed)"
                    )

    ordered_rows = [done_by_g[t[0]] for t in tasks_all if t[0] in done_by_g]
    if ordered_rows:
        with csv_path.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(ordered_rows[0].keys()))
            writer.writeheader()
            writer.writerows(ordered_rows)

    audit_summary = summarize_audit(ordered_rows)
    p1_target_rho = float(
        audit_summary.get("early_two_pattern_split", {}).get(
            "pattern1_median_K_over_Kexp", 0.78
        )
    )

    planner_out: List[Dict[str, object]] = []
    if not args.skip_planner:
        target_gs = [int(x) for x in args.plan_gaps.split(",") if x.strip()]
        planner_out = optimize_burau_pattern1_plans(
            target_gs, model, pattern1_target_ratio=p1_target_rho
        )

    final_report = {
        "elapsed_sec": round(time.monotonic() - t0, 2),
        "normalized_model": {k: round(v, 5) for k, v in model.items()},
        "rsc_two_pattern_audit": audit_summary,
        "pattern1_burau_shield_plans": planner_out,
    }
    summary_path.write_text(json.dumps(final_report, indent=2), encoding="utf-8")
    print(json.dumps(final_report, indent=2))


if __name__ == "__main__":
    main()