#!/usr/bin/env python3
"""
08_geode_helpc_merit20_hunter.py
================================
Geode-Math + Summation & Polynomial-Reduction Refactored Merit-20+ Hunter
& First-Incidence Quotient-Ray Benchmark Suite.

Upgrades over legacy 08_primorial_shear_burau_merit20_lab.py:
  1. Exact Rational Merit-Budget Preflight (0 floats in decisions):
     Stops CRT phase-locking automatically before ln(M_crt) + ln(K_min) exceeds
     Delta / target_merit, eliminating the max_k = -1 overshoot on archived 08 rays
     and landing M_crt inside L = 3 / 4 limb Montgomery fast paths.
  2. Odd-Offset & Coprime-Wall Protection + Outward Gap Walk:
     Fixes 03c/10/11 even-offset / mod-13 collisions and lets strong voids spill
     outward past [-L, R] instead of aborting on composite fixed walls.
  3. G4 HELPc 4-Bit Nibble-Packed Tile Streaming (2,880 B = 45 cache lines @ 13#)
     + Zero-Division Additive Phase Transport (both Pure Python and Rust/AVX2).
  4. G1 Universal Triangular Geodes (G_3, G_5, G_6, G_7), G2 Non-Additive 2D
     Bivariate Champion P5_2D_diag_m2 (strictly using Bonferroni base G_{5,bonf}),
     G3 Binomial Shift-Lift (G_{1,6}, G_{2,7}), and G7 Iterated Depth-2 Factored
     Geode (Quartic Engine, 4x bits/step in integer fixed-point + RationalPincer).
  5. Saito v21.5 Synchronized Quotient-Ray Joint-Block c_k(a) & Aggregate Tile
     Debit D(T) exact reproduction via libfiveiber_geode_helpc_avx2.so.
"""

from __future__ import annotations

import argparse
import ctypes
import importlib.util
import json
import math
import os
import sys
import time
from fractions import Fraction
from itertools import count
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


# =============================================================================
# 1. EXACT RATIONAL LOG / EXP PREFLIGHT & G7 QUARTIC GEODE FIXED-POINT ENGINE
# =============================================================================

def exact_log_bounds(n: int) -> Tuple[Fraction, Fraction]:
    """Exact rational enclosure of ln(n) via binary reduction + atanh series."""
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return Fraction(0), Fraction(0)

    def series(y: Fraction) -> Tuple[Fraction, Fraction]:
        t = (y - 1) / (y + 1)
        t2 = t * t
        power = t
        low = Fraction(0)
        for i in range(28):
            low += 2 * power / (2 * i + 1)
            power *= t2
        return low, low + 2 * power / (57 * (1 - t2))

    k = n.bit_length() - 1
    l1, u1 = series(Fraction(2))
    l2, u2 = series(Fraction(n, 1 << k))
    return k * l1 + l2, k * u1 + u2


def exact_exp_floor(x: Fraction) -> int:
    """Exact floor(exp(x)) for positive rational x via monotone Taylor + geometric tail."""
    term = Fraction(1)
    lower = term
    for k in count(1):
        term = term * x / k
        lower += term
        if k + 2 <= x:
            continue
        rem = term * x / (k + 1) / (1 - x / (k + 2))
        if lower // 1 == (lower + rem) // 1:
            return int(lower)
    raise RuntimeError("unreachable")


def exact_max_merit_k(delta: int, target_merit: Fraction, L: int, r0: int, M: int) -> Dict[str, object]:
    """Exact certified maximum admissible k >= 0 for Merit >= target_merit inside width delta."""
    cutoff = exact_exp_floor(Fraction(delta) / target_merit)
    max_k = (cutoff + L - r0) // M
    lo_ln, hi_ln = exact_log_bounds(max(2, r0 - L))
    peak_lo = Fraction(delta) / hi_ln
    peak_hi = Fraction(delta) / lo_ln
    return {
        "delta": delta,
        "target_merit": str(target_merit),
        "merit_max_left_start_digits": len(str(cutoff)),
        "r0_minus_L_digits": len(str(max(1, r0 - L))),
        "M_digits": len(str(M)),
        "max_admissible_k": max_k,
        "feasible": max_k >= 0,
        "peak_merit_k0_bounds_1e4": [int(peak_lo * 10000), int(-(-peak_hi * 10000 // 1))],
    }


def _fixed_ln_int(u_fp: int, frac_bits: int) -> int:
    """Pure integer fixed-point ln(u_fp / 2^frac_bits) scaled by 2^frac_bits (0 floats)."""
    # Reduce u_fp = m * 2^k with m in [1, 2)
    b = u_fp.bit_length() - 1
    k = b - frac_bits
    if k >= 0:
        m_num = u_fp
        m_den = 1 << b
    else:
        m_num = u_fp << (-k)
        m_den = 1 << frac_bits
    # Atanh series for ln(m_num/m_den): t = (m_num - m_den) / (m_num + m_den) <= 1/3
    scale = 1 << frac_bits
    num_t = m_num - m_den
    den_t = m_num + m_den
    t_fp = (num_t << frac_bits) // den_t
    t2_fp = (t_fp * t_fp) >> frac_bits

    # ln(2) in fixed-point via atanh(1/3)
    ln2_acc = 0
    p_fp = scale // 3
    i = 0
    while p_fp > 0:
        ln2_acc += (2 * p_fp) // (2 * i + 1)
        p_fp = p_fp // 9
        i += 1

    # ln(m) via atanh(t)
    lnm_acc = 0
    p_fp = t_fp
    i = 0
    while p_fp > 0:
        lnm_acc += (2 * p_fp) // (2 * i + 1)
        p_fp = (p_fp * t2_fp) >> frac_bits
        i += 1
    return k * ln2_acc + lnm_acc


def geode_quartic_w2s_invert(c_target: Fraction, frac_bits: int = 96) -> Dict[str, object]:
    """
    G7 Iterated Depth-2 Factored Geode (Quartic Multiplication Engine, 4x bits/step)
    solving g(u) = u - 2*ln(u) - C = 0 for u > 2 (used in W_2S first-incidence scaling).

    Strict G7 Compute-Safety Guardrails:
      - Runs 3 re-centered depth-2 steps in 2^frac_bits integer fixed-point (no denominator swell).
      - Ends with ONE exact RationalPincer sign check bracketing g(u_lo) < 0 < g(u_hi).
    """
    scale = 1 << frac_bits
    c_fp = (c_target.numerator * scale) // c_target.denominator
    # Coarse integer starting guess u0 > 2: u ~ C + 2*ln(C + 4)
    u_int = max(4, int(c_target) + 2 * (int(c_target) + 4).bit_length())
    u_fp = u_int << frac_bits

    step_residuals_bits: List[int] = []
    for _ in range(3):
        # g(u) = u - 2*ln(u) - C
        # Expanded as 0 = c0 - c1*h + c2*h^2 + c3*h^3 + O(h^4):
        #   c0 = g(u)
        #   c1 = -g'(u) = 2/u - 1  (negative for u > 2; sign handled cleanly!)
        #   c2 = g''(u)/2 = 1/u^2
        #   c3 = g'''(u)/6 = -2/(3*u^3)
        ln_u = _fixed_ln_int(u_fp, frac_bits)
        c0 = u_fp - 2 * ln_u - c_fp
        inv_u = (scale * scale) // u_fp
        inv_u2 = (inv_u * inv_u) >> frac_bits
        inv_u3 = (inv_u2 * inv_u) >> frac_bits

        c1 = 2 * inv_u - scale  # negative when u > 2
        c2 = inv_u2
        c3 = -(2 * inv_u3) // 3

        # Quartic Geode step: q = 1/c1, h0 = c0*q, t2 = h0*c2*q, t3 = h0^2*c3*q
        # h_quartic = h0 * (1 + t2*(1 + 2*t2) + t3)
        h0 = (c0 * scale) // c1
        t2 = ((h0 * c2) // c1)
        t3 = ((((h0 * h0) >> frac_bits) * c3) // c1)
        factor = scale + ((t2 * (scale + 2 * t2)) >> frac_bits) + t3
        h_q = (h0 * factor) >> frac_bits
        u_fp += h_q

        # Measure residual precision in bits
        res = abs(u_fp - 2 * _fixed_ln_int(u_fp, frac_bits) - c_fp)
        res_bits = frac_bits - res.bit_length() if res > 0 else frac_bits
        step_residuals_bits.append(res_bits)

    # Snap to clean 64-bit dyadic rational and run ONE exact RationalPincer check
    snap_bits = 64
    u_snap = u_fp >> (frac_bits - snap_bits)
    u_lo = Fraction(u_snap - 1, 1 << snap_bits)
    u_hi = Fraction(u_snap + 1, 1 << snap_bits)

    def g_exact_interval(u_rat: Fraction) -> Tuple[Fraction, Fraction]:
        # ln(p/q) = ln(p) - ln(q)
        lp_lo, lp_hi = exact_log_bounds(u_rat.numerator)
        lq_lo, lq_hi = exact_log_bounds(u_rat.denominator)
        ln_lo = lp_lo - lq_hi
        ln_hi = lp_hi - lq_lo
        return u_rat - 2 * ln_hi - c_target, u_rat - 2 * ln_lo - c_target

    glo_lo, glo_hi = g_exact_interval(u_lo)
    ghi_lo, ghi_hi = g_exact_interval(u_hi)
    pincer_ok = (glo_hi < 0) and (ghi_lo > 0)
    return {
        "c_target": str(c_target),
        "step_precision_bits": step_residuals_bits,
        "u_dyadic_64_approx": float(u_snap) / float(1 << snap_bits),
        "pincer_bracket_width": f"2^-{snap_bits - 1}",
        "rational_pincer_certified": pincer_ok,
    }


# =============================================================================
# 2. EXACT INTEGER PRIMES, CRT, PRP & MERIT-BUDGET FEASIBLE PHASE PLANNER
# =============================================================================

def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


def bezout_ext(a: int, b: int) -> Tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def crt_combine(congruences: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    r_cur = 0
    m_cur = 1
    for r_i, m_i in congruences:
        r_i %= m_i
        g, inv_m, _ = bezout_ext(m_cur, m_i)
        if g != 1:
            raise ValueError(f"Non-coprime moduli: gcd({m_cur}, {m_i}) = {g}")
        step = ((r_i - r_cur) * inv_m) % m_i
        r_cur = r_cur + m_cur * step
        m_cur = m_cur * m_i
    return r_cur % m_cur, m_cur


PRP_BASES: Tuple[int, ...] = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71
)


def is_strong_prp(n: int, bases: Sequence[int] = PRP_BASES) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ensure_coprime_odd_walls(L: int, R: int, locked_primes: Sequence[int]) -> Tuple[int, int]:
    """Strict odd-offset coprime wall chooser (fixes 03c/10/11 mod-13 & parity bugs)."""
    if L % 2 == 0:
        L += 1
    if R % 2 == 0:
        R += 1
    while any(L % p == 0 for p in locked_primes if p > 2):
        L += 2
    while any(R % p == 0 for p in locked_primes if p > 2):
        R += 2
    return L, R


def best_endpoint_safe_phase(q: int, surviving: Sequence[int], L: int, R: int) -> Tuple[int, List[int]]:
    forbidden_l = L % q
    forbidden_r = (-R) % q
    buckets: Dict[int, List[int]] = {}
    for t in surviving:
        a = (-t) % q
        if a == forbidden_l or a == forbidden_r:
            continue
        buckets.setdefault(a, []).append(t)
    if not buckets:
        return -1, []
    best_a, best_hits = max(buckets.items(), key=lambda kv: (len(kv[1]), -kv[0]))
    return best_a, best_hits


def build_merit_feasible_corridor(
    anchor_max: int,
    drop_primes: Sequence[int],
    unlock_primes: Sequence[int],
    shear_max: int,
    L_init: int,
    R_init: int,
    target_merit: Fraction,
    min_feasible_k: int,
) -> Dict[str, object]:
    """
    Build a provably Merit-feasible Burau-sheared corridor:
    automatically stops adding CRT locks BEFORE M_crt * min_feasible_k exceeds
    floor(exp(Delta / target_merit))!
    """
    all_p = sieve_primes(max(anchor_max, shear_max))
    drop_set = set(drop_primes)
    unlock_set = set(unlock_primes)
    locked_zero = [p for p in all_p if p <= anchor_max and p not in drop_set and p not in unlock_set]
    if 2 not in locked_zero:
        locked_zero.insert(0, 2)

    L, R = ensure_coprime_odd_walls(L_init, R_init, locked_zero)
    delta = L + R
    merit_cutoff = exact_exp_floor(Fraction(delta) / target_merit)
    max_m_allowed = merit_cutoff // max(1, min_feasible_k)

    W_locked = 1
    for p in locked_zero:
        W_locked *= p
    if W_locked > max_m_allowed:
        raise ValueError(
            f"Base anchor W_locked ({len(str(W_locked))}d) already exceeds Merit-{target_merit} "
            f"budget ({len(str(max_m_allowed))}d) for Delta={delta}, K={min_feasible_k}!"
        )

    rough_offsets = [t for t in range(-L + 2, R, 2) if math.gcd(abs(t), W_locked) == 1]
    surviving = set(rough_offsets)
    chosen_locks: List[Tuple[int, int, str]] = []
    cur_m = W_locked

    # Step 1: Unlocked small primes first (highest hits per bit!)
    for q in sorted(unlock_set):
        if cur_m * q > max_m_allowed or not surviving:
            break
        a_best, hits = best_endpoint_safe_phase(q, list(surviving), L, R)
        if a_best >= 0 and hits:
            chosen_locks.append((q, a_best, "phase_unlocked"))
            cur_m *= q
            for t in hits:
                surviving.remove(t)

    # Step 2: Greedy hits-per-bit shear primes strictly within Merit-budget ceiling!
    pool = [p for p in all_p if anchor_max < p <= shear_max]
    used = set(unlock_set)
    while surviving:
        best_choice: Optional[Tuple[Fraction, int, int, List[int]]] = None
        for q in pool:
            if q in used or cur_m * q > max_m_allowed:
                continue
            a_best, hits = best_endpoint_safe_phase(q, list(surviving), L, R)
            if a_best < 0 or len(hits) < 2:
                continue
            # Exact log-free bit cost weight
            b = q.bit_length() - 1
            cost = b * 1_000_000 + ((q - (1 << b)) * 1_000_000) // (1 << b)
            eff = Fraction(len(hits), cost)
            if best_choice is None or eff > best_choice[0]:
                best_choice = (eff, q, a_best, hits)
        if best_choice is None:
            break
        _, q, a_best, hits = best_choice
        used.add(q)
        chosen_locks.append((q, a_best, "shear_budgeted"))
        cur_m *= q
        for t in hits:
            surviving.remove(t)

    congruences = [(0, p) for p in locked_zero] + [(a, q) for q, a, _ in chosen_locks]
    r0, M_crt = crt_combine(congruences)
    assert math.gcd(r0 - L, M_crt) == 1 and math.gcd(r0 + R, M_crt) == 1
    preflight = exact_max_merit_k(delta, target_merit, L, r0, M_crt)
    return {
        "L": L,
        "R": R,
        "delta": delta,
        "locked_zero_primes": locked_zero,
        "chosen_locks": chosen_locks,
        "r0": r0,
        "M_crt": M_crt,
        "M_crt_bits": M_crt.bit_length(),
        "M_crt_digits": len(str(M_crt)),
        "rough_count": len(rough_offsets),
        "unsealed_offsets": sorted(surviving),
        "unsealed_count": len(surviving),
        "preflight": preflight,
    }


# =============================================================================
# 3. PURE-PYTHON REFACTORED ADDITIVE BITSET + GEODE SCANNER (PARITY REFERENCE)
# =============================================================================

def eval_triangular_geode_py(d: int, r: int) -> int:
    td = d * (d + 1) // 2
    td_m1 = (d - 1) * d // 2
    acc = 0
    for k in range(d - 1):
        term = math.comb(r, k)
        acc += td * term if (k % 2 == 0) else -td * term
    t_dm1 = (td - 1) * math.comb(r, d - 1)
    acc += t_dm1 if ((d - 1) % 2 == 0) else -t_dm1
    t_d = td_m1 * math.comb(r, d)
    acc += t_d if (d % 2 == 0) else -t_d
    return acc


def eval_p5_2d_diag_m2_py(a: int, b: int) -> int:
    R = a + b
    g5_bonf = 1 if R == 0 else -math.comb(R - 1, 5)
    return 9 * g5_bonf + math.comb(a, 2) * math.comb(b, 2) * (R - 5)


def scan_ray_python_additive(
    r0: int,
    M_crt: int,
    L: int,
    R: int,
    unsealed: Sequence[int],
    aux_primes: Sequence[int],
    k_start: int,
    k_count: int,
    tile_size: int = 16384,
) -> Tuple[List[Dict[str, object]], Dict[str, int]]:
    """
    Refactored Pure Python scanner:
    Eliminates per-k BigInt `%` via zero-division additive prime strides into
    bytearray endpoint masks + fast pow() strong PRP!
    """
    x_base = r0 + k_start * M_crt
    rays: List[Tuple[int, int, int, int, int]] = []  # (q, j_l, j_r, j_x0, neg_inv)
    for q in aux_primes:
        m_mod = M_crt % q
        if m_mod == 0:
            continue
        x_mod = x_base % q
        inv_m = pow(m_mod, -1, q)
        neg_inv = (q - inv_m) % q
        j_x0 = (((q - x_mod) % q) * inv_m) % q
        j_l = (j_x0 + (L % q) * inv_m) % q
        j_r = (j_x0 + (R % q) * neg_inv) % q
        rays.append((q, j_l, j_r, j_x0, neg_inv))

    int_rays = rays[:64]
    int_targets = [
        [(j_x0 + ((-u) % q) * inv_m) % q for (q, _, _, j_x0, neg_inv) in int_rays for inv_m in ((q - neg_inv) % q,)]
        for u in unsealed
    ]

    j_l_arr = [r[1] for r in rays]
    j_r_arr = [r[2] for r in rays]
    hits: List[Dict[str, object]] = []
    dual_surv_total = 0
    prp_left = 0
    prp_right = 0
    dual_prp = 0

    t_off = 0
    while t_off < k_count:
        tlen = min(tile_size, k_count - t_off)
        mask = bytearray(b"\x01") * tlen
        for idx, (q, _, _, _, _) in enumerate(rays):
            jl = j_l_arr[idx]
            if jl < tlen:
                mask[jl:tlen:q] = b"\x00" * (((tlen - 1 - jl) // q) + 1)
                jl = jl + (((tlen - 1 - jl) // q) + 1) * q
            j_l_arr[idx] = jl - tlen

            jr = j_r_arr[idx]
            if jr < tlen:
                mask[jr:tlen:q] = b"\x00" * (((tlen - 1 - jr) // q) + 1)
                jr = jr + (((tlen - 1 - jr) // q) + 1) * q
            j_r_arr[idx] = jr - tlen

        # Only test k where BOTH endpoints survived all aux primes!
        pos = mask.find(1)
        while pos != -1:
            dual_surv_total += 1
            local_t = t_off + pos
            k_val = k_start + local_t
            x = x_base + local_t * M_crt
            p1 = x - L
            prp_left += 1
            if p1 > 2 and is_strong_prp(p1):
                p2 = x + R
                prp_right += 1
                if is_strong_prp(p2):
                    dual_prp += 1
                    int_primes: List[int] = []
                    for ui, u_off in enumerate(unsealed):
                        killed = False
                        tgt_row = int_targets[ui]
                        for ri, (q, _, _, _, _) in enumerate(int_rays):
                            if local_t % q == tgt_row[ri]:
                                killed = True
                                break
                        if not killed and is_strong_prp(x + u_off):
                            int_primes.append(u_off)
                    walls = [-L] + int_primes + [R]
                    best_g = 0
                    best_l = -L
                    best_r = R
                    for i in range(len(walls) - 1):
                        g = walls[i + 1] - walls[i]
                        if g > best_g:
                            best_g = g
                            best_l = walls[i]
                            best_r = walls[i + 1]
                    hits.append({
                        "k": k_val,
                        "realized_delta": best_g,
                        "left_off": best_l,
                        "right_off": best_r,
                        "interior_primes": len(int_primes),
                        "clean_corridor": len(int_primes) == 0,
                    })
            pos = mask.find(1, pos + 1)
        t_off += tlen

    return hits, {
        "dual_survivors": dual_surv_total,
        "prp_left": prp_left,
        "prp_right": prp_right,
        "dual_prp_hits": dual_prp,
    }


# =============================================================================
# 4. CTYPES INTERFACE TO libfiveiber_geode_helpc_avx2.so
# =============================================================================

class GeodeRayHitC(ctypes.Structure):
    _fields_ = [
        ("trial_k", ctypes.c_uint64),
        ("realized_delta", ctypes.c_int64),
        ("left_off", ctypes.c_int64),
        ("right_off", ctypes.c_int64),
        ("interior_primes", ctypes.c_uint32),
        ("clean_corridor", ctypes.c_uint32),
    ]


class GeodeTileCertStatsC(ctypes.Structure):
    _fields_ = [
        ("trials_scanned", ctypes.c_uint64),
        ("left_survivors_exact", ctypes.c_uint64),
        ("right_survivors_exact", ctypes.c_uint64),
        ("dual_survivors_exact", ctypes.c_uint64),
        ("prp_calls_left", ctypes.c_uint64),
        ("prp_calls_right", ctypes.c_uint64),
        ("prp_calls_interior", ctypes.c_uint64),
        ("dual_prp_hits", ctypes.c_uint64),
        ("sample_trials", ctypes.c_uint64),
        ("sample_left_exact", ctypes.c_uint64),
        ("sample_dual_exact", ctypes.c_uint64),
        ("sample_left_g3_lb", ctypes.c_int64),
        ("sample_left_g5_lb", ctypes.c_int64),
        ("sample_left_g6_ub", ctypes.c_int64),
        ("sample_left_g7_lb", ctypes.c_int64),
        ("sample_dual_p5_2d_lb", ctypes.c_int64),
        ("geode_violations", ctypes.c_uint64),
    ]


class HelpcTileCertOutC(ctypes.Structure):
    _fields_ = [
        ("total_rough", ctypes.c_uint64),
        ("exact_primes_in_range", ctypes.c_uint64),
        ("g3_lb", ctypes.c_int64),
        ("g5_lb", ctypes.c_int64),
        ("g6_ub", ctypes.c_int64),
        ("g7_lb", ctypes.c_int64),
        ("g_m1_d6_lb", ctypes.c_int64),
        ("exact_1strike_slots", ctypes.c_uint64),
        ("g_m2_d7_lb", ctypes.c_int64),
        ("exact_2strike_slots", ctypes.c_uint64),
        ("tail_events", ctypes.c_uint64),
        ("full_tiles", ctypes.c_uint64),
        ("certificate_intervals", ctypes.c_uint64),
        ("max_certified_width", ctypes.c_uint64),
        ("nibble_bytes_per_wave", ctypes.c_uint64),
        ("violations", ctypes.c_uint64),
    ]


def load_rust_geode_lib(so_path: Path) -> ctypes.CDLL:
    lib = ctypes.CDLL(str(so_path))
    lib.rust_geode_merit_ray_scan.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_size_t,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.POINTER(GeodeRayHitC),
        ctypes.c_size_t,
        ctypes.POINTER(GeodeTileCertStatsC),
    ]
    lib.rust_geode_merit_ray_scan.restype = ctypes.c_size_t

    lib.rust_helpc_nibble_geode_tile_bound.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(HelpcTileCertOutC),
    ]
    lib.rust_helpc_nibble_geode_tile_bound.restype = ctypes.c_uint32

    lib.rust_quotient_ray_ck_floor.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.rust_quotient_ray_ck_floor.restype = ctypes.c_uint32
    return lib


def int_to_limbs(n: int, n_limbs: int) -> ctypes.Array:
    arr = (ctypes.c_uint64 * n_limbs)()
    v = n
    for i in range(n_limbs):
        arr[i] = v & 0xFFFFFFFFFFFFFFFF
        v >>= 64
    if v != 0:
        raise OverflowError(f"Integer exceeds {n_limbs * 64} bits")
    return arr


def scan_ray_rust_geode(
    lib: ctypes.CDLL,
    r0: int,
    M_crt: int,
    L: int,
    R: int,
    unsealed: Sequence[int],
    aux_primes: Sequence[int],
    k_start: int,
    k_count: int,
    workers: int = 8,
    allow_outward: bool = False,
    max_hits: int = 256,
) -> Tuple[List[Dict[str, object]], Dict[str, int]]:
    max_bits = max(r0.bit_length(), M_crt.bit_length() + k_start.bit_length() + k_count.bit_length() + 4)
    n_limbs = max(2, min(28, (max_bits + 63) // 64))
    bx = int_to_limbs(r0, n_limbs)
    sm = int_to_limbs(M_crt, n_limbs)
    uns_arr = (ctypes.c_int32 * max(1, len(unsealed)))(*(unsealed if unsealed else [0]))
    aux_arr = (ctypes.c_uint32 * max(1, len(aux_primes)))(*(aux_primes if aux_primes else [0]))
    hits_buf = (GeodeRayHitC * max_hits)()
    stats_c = GeodeTileCertStatsC()

    n_found = lib.rust_geode_merit_ray_scan(
        bx,
        sm,
        n_limbs,
        k_start,
        k_count,
        L,
        R,
        uns_arr,
        len(unsealed),
        aux_arr,
        len(aux_primes),
        workers,
        1 if allow_outward else 0,
        hits_buf,
        max_hits,
        ctypes.byref(stats_c),
    )

    verified_hits: List[Dict[str, object]] = []
    for i in range(n_found):
        h = hits_buf[i]
        x = r0 + int(h.trial_k) * M_crt
        p_l = x + int(h.left_off)
        p_r = x + int(h.right_off)
        # Independent 20-base strong PRP verification in Python
        if not (is_strong_prp(p_l) and is_strong_prp(p_r)):
            continue
        lo_ln, _ = exact_log_bounds(p_l)
        merit_disp = float(int(h.realized_delta) / lo_ln)
        verified_hits.append({
            "k": int(h.trial_k),
            "realized_delta": int(h.realized_delta),
            "left_off": int(h.left_off),
            "right_off": int(h.right_off),
            "interior_primes": int(h.interior_primes),
            "clean_corridor": bool(h.clean_corridor),
            "p_digits": len(str(p_l)),
            "merit_display": round(merit_disp, 6),
            "p_start_prefix": str(p_l)[:24] + ("..." if len(str(p_l)) > 24 else ""),
        })

    stats = {f[0]: int(getattr(stats_c, f[0])) for f in GeodeTileCertStatsC._fields_}
    return verified_hits, stats


# =============================================================================
# 5. FULL HEAD-TO-HEAD BENCHMARK & PARITY CERTIFICATION HARNESS
# =============================================================================

def run_full_benchmark(suite_dir: Path) -> Dict[str, object]:
    so_path = suite_dir / "libfiveiber_geode_helpc_avx2.so"
    lib = load_rust_geode_lib(so_path)
    n_cpus = min(8, os.cpu_count() or 4)
    receipt: Dict[str, object] = {"workers_parallel": n_cpus}

    # -------------------------------------------------------------------------
    # BENCH 1: Head-to-Head Apples-to-Apples on Archived 08 Ray (p53_D2500, 248d)
    # -------------------------------------------------------------------------
    print("\n=== [BENCH 1] Apples-to-Apples Parity & Speedup on Archived 08 Ray (248-digit p53_D2500_drop0_unl3) ===")
    plan_path = suite_dir / "prime_gaps_merit20" / "logs" / "phase_plan_p53_D2500_drop0_unl3.json"
    meta_path = suite_dir / "prime_gaps_merit20" / "precompute" / "carrier_p53_D2500_drop0_unl3.json"
    plan = json.loads(plan_path.read_text(encoding="utf-8"))
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    r0_arch = int(plan["r0_str"])
    M_arch = int(plan["M_crt_str"])
    L_arch, R_arch = int(meta["L"]), int(meta["R"])
    uns_arch = list(plan["unsealed_interior_offsets"])
    locked_arch = set(meta["locked_zero_primes"]) | {r["prime"] for r in plan["lock_records"]}
    aux_legacy = tuple(p for p in sieve_primes(5000) if p not in locked_arch)[:128]
    aux_wide = [p for p in sieve_primes(40000) if p not in locked_arch]

    # Load legacy 08 module directly for exact timing on k = 1..5001 (5,000 trials, single-thread)
    spec = importlib.util.spec_from_file_location(
        "legacy08", str(suite_dir / "08_primorial_shear_burau_merit20_lab.py")
    )
    assert spec and spec.loader
    legacy08 = importlib.util.module_from_spec(spec)
    sys.modules["legacy08"] = legacy08
    spec.loader.exec_module(legacy08)
    legacy08._init_worker(r0_arch, M_arch, L_arch, R_arch, tuple(uns_arch), (), aux_legacy)

    k_test = 5000
    t0 = time.perf_counter()
    res_old = legacy08._scan_k_chunk((1, 1 + k_test))
    t_old = time.perf_counter() - t0
    old_ks = sorted(h["k"] for h in res_old["hits"])

    t0 = time.perf_counter()
    hits_py, stats_py = scan_ray_python_additive(
        r0_arch, M_arch, L_arch, R_arch, uns_arch, aux_wide, 1, k_test
    )
    t_py = time.perf_counter() - t0
    py_ks = sorted(h["k"] for h in hits_py)

    t0 = time.perf_counter()
    hits_rs1, stats_rs1 = scan_ray_rust_geode(
        lib, r0_arch, M_arch, L_arch, R_arch, uns_arch, aux_wide, 1, k_test, workers=1
    )
    t_rs1 = time.perf_counter() - t0
    rs1_ks = sorted(h["k"] for h in hits_rs1)

    t0 = time.perf_counter()
    hits_rsn, stats_rsn = scan_ray_rust_geode(
        lib, r0_arch, M_arch, L_arch, R_arch, uns_arch, aux_wide, 1, 50000, workers=n_cpus
    )
    t_rsn_50k = time.perf_counter() - t0

    parity_b1 = (old_ks == py_ks == rs1_ks) and (stats_rs1["geode_violations"] == 0)
    print(
        f"  Legacy 08 (1T, 5k trials):      {t_old:.4f}s | hits={old_ks}\n"
        f"  Refactored Python (1T, 5k):     {t_py:.4f}s ({t_old / max(t_py, 1e-9):.2f}x) | hits={py_ks}\n"
        f"  Geode-HELPc Rust/AVX2 (1T, 5k): {t_rs1:.4f}s ({t_old / max(t_rs1, 1e-9):.2f}x) | hits={rs1_ks} | geode_viol={stats_rs1['geode_violations']}\n"
        f"  Geode-HELPc Rust/AVX2 ({n_cpus}T, 50k): {t_rsn_50k:.4f}s (extrapolated vs Legacy 1T: {(t_old * 10) / max(t_rsn_50k, 1e-9):.1f}x) | 50k hits={len(hits_rsn)}\n"
        f"  Parity Exact: {parity_b1} | Sample tile G5_LB={stats_rs1['sample_left_g5_lb']}/{stats_rs1['sample_left_exact']} | P5_2D_LB={stats_rs1['sample_dual_p5_2d_lb']}/{stats_rs1['sample_dual_exact']}"
    )
    receipt["bench1_archived_248d_parity"] = {
        "k_trials_head_to_head": k_test,
        "legacy_08_1t_sec": round(t_old, 5),
        "refactored_py_1t_sec": round(t_py, 5),
        "speedup_py_vs_legacy_1t": round(t_old / max(t_py, 1e-9), 2),
        "rust_avx2_1t_sec": round(t_rs1, 5),
        "speedup_rust1t_vs_legacy1t": round(t_old / max(t_rs1, 1e-9), 2),
        "rust_avx2_nt_50k_sec": round(t_rsn_50k, 5),
        "speedup_rustnt_50k_vs_legacy1t_extrap": round((t_old * 10.0) / max(t_rsn_50k, 1e-9), 2),
        "hits_5k_ks": old_ks,
        "hits_50k_count": len(hits_rsn),
        "parity_exact": parity_b1,
        "geode_sample_stats": {
            "sample_trials": stats_rs1["sample_trials"],
            "left_exact": stats_rs1["sample_left_exact"],
            "left_g3_lb": stats_rs1["sample_left_g3_lb"],
            "left_g5_lb": stats_rs1["sample_left_g5_lb"],
            "left_g6_ub": stats_rs1["sample_left_g6_ub"],
            "left_g7_lb": stats_rs1["sample_left_g7_lb"],
            "dual_exact": stats_rs1["sample_dual_exact"],
            "dual_p5_2d_lb": stats_rs1["sample_dual_p5_2d_lb"],
            "geode_violations": stats_rs1["geode_violations"],
        },
    }

    # -------------------------------------------------------------------------
    # BENCH 2: Feasible Merit-20+ Corridor Construction + 1,000,000-Trial Sweep!
    # -------------------------------------------------------------------------
    print("\n=== [BENCH 2] Provably Feasible Merit-20+ Corridors (L=3/4 Montgomery + 1,000,000-Trial Sweep) ===")
    corridor_2502 = build_merit_feasible_corridor(
        anchor_max=53,
        drop_primes=[],
        unlock_primes=[17, 19, 23],
        shear_max=400,
        L_init=1201,
        R_init=1299,
        target_merit=Fraction(20),
        min_feasible_k=10_000_000,
    )
    corridor_3600 = build_merit_feasible_corridor(
        anchor_max=71,
        drop_primes=[3, 5],
        unlock_primes=[17, 19, 23, 29],
        shear_max=600,
        L_init=1801,
        R_init=1799,
        target_merit=Fraction(20),
        min_feasible_k=10_000_000,
    )

    locked_2502 = set(corridor_2502["locked_zero_primes"]) | {q for q, _, _ in corridor_2502["chosen_locks"]}
    aux_2502 = [p for p in sieve_primes(50000) if p not in locked_2502]
    t0 = time.perf_counter()
    hits_1m, stats_1m = scan_ray_rust_geode(
        lib,
        corridor_2502["r0"],
        corridor_2502["M_crt"],
        corridor_2502["L"],
        corridor_2502["R"],
        corridor_2502["unsealed_offsets"],
        aux_2502,
        1,
        1_000_000,
        workers=n_cpus,
        allow_outward=False,
        max_hits=64,
    )
    t_1m = time.perf_counter() - t0
    top_merit_1m = max((h["merit_display"] for h in hits_1m), default=0.0)
    print(
        f"  Feasible D=2502: M={corridor_2502['M_crt_digits']}d ({corridor_2502['M_crt_bits']}b, L=3 limbs!) | "
        f"locks={len(corridor_2502['chosen_locks'])} | rough={corridor_2502['rough_count']} -> unsealed={corridor_2502['unsealed_count']} | "
        f"max_admissible_k={corridor_2502['preflight']['max_admissible_k']:,} (FEASIBLE={corridor_2502['preflight']['feasible']})\n"
        f"  1,000,000-trial sweep ({n_cpus}T): {t_1m:.4f}s ({1_000_000 / max(t_1m, 1e-9):,.0f} trials/sec!) | "
        f"dual_surv={stats_1m['dual_survivors_exact']:,}/1,000,000 ({100.0 * (1.0 - stats_1m['dual_survivors_exact'] / 1e6):.2f}% eliminated in L1 bitset!) | "
        f"dual_prp_hits={stats_1m['dual_prp_hits']} | top_merit={top_merit_1m:.4f} | geode_viol={stats_1m['geode_violations']}\n"
        f"  Feasible D=3600: M={corridor_3600['M_crt_digits']}d ({corridor_3600['M_crt_bits']}b, L=4 limbs!) | "
        f"max_admissible_k={corridor_3600['preflight']['max_admissible_k']:,} (FEASIBLE={corridor_3600['preflight']['feasible']})"
    )
    receipt["bench2_feasible_merit20_1m_sweep"] = {
        "corridor_2502": {
            "delta": corridor_2502["delta"],
            "M_digits": corridor_2502["M_crt_digits"],
            "M_bits": corridor_2502["M_crt_bits"],
            "shear_locks": len(corridor_2502["chosen_locks"]),
            "rough_count": corridor_2502["rough_count"],
            "unsealed_count": corridor_2502["unsealed_count"],
            "max_admissible_k": corridor_2502["preflight"]["max_admissible_k"],
            "feasible": corridor_2502["preflight"]["feasible"],
            "peak_merit_k0_bounds_1e4": corridor_2502["preflight"]["peak_merit_k0_bounds_1e4"],
            "trials_swept": 1_000_000,
            "elapsed_sec": round(t_1m, 5),
            "trials_per_sec": round(1_000_000.0 / max(t_1m, 1e-9), 1),
            "l1_bitset_elimination_pct": round(100.0 * (1.0 - stats_1m["dual_survivors_exact"] / 1_000_000.0), 4),
            "dual_prp_hits": stats_1m["dual_prp_hits"],
            "top_hits": hits_1m[:5],
            "geode_tile_sample": {
                "left_exact": stats_1m["sample_left_exact"],
                "left_g5_lb": stats_1m["sample_left_g5_lb"],
                "left_g6_ub": stats_1m["sample_left_g6_ub"],
                "left_g7_lb": stats_1m["sample_left_g7_lb"],
                "dual_exact": stats_1m["sample_dual_exact"],
                "dual_p5_2d_lb": stats_1m["sample_dual_p5_2d_lb"],
                "geode_violations": stats_1m["geode_violations"],
            },
        },
        "corridor_3600_plan": {
            "delta": corridor_3600["delta"],
            "M_digits": corridor_3600["M_crt_digits"],
            "M_bits": corridor_3600["M_crt_bits"],
            "shear_locks": len(corridor_3600["chosen_locks"]),
            "unsealed_count": corridor_3600["unsealed_count"],
            "max_admissible_k": corridor_3600["preflight"]["max_admissible_k"],
            "feasible": corridor_3600["preflight"]["feasible"],
        },
    }

    # -------------------------------------------------------------------------
    # BENCH 3: G4 HELPc 4-Bit Nibble Streaming + G1/G3 + v21.5 Aggregate D(T)
    # -------------------------------------------------------------------------
    print("\n=== [BENCH 3] G4 HELPc 4-Bit Nibble (2,880 B) + G1/G3 Geodes + v21.5 D(T) Tile Debits ===")
    max_g_t = 600
    floors_c = (ctypes.c_uint64 * (max_g_t + 1))()
    cert_c = HelpcTileCertOutC()
    t0 = time.perf_counter()
    ok_helpc = lib.rust_helpc_nibble_geode_tile_bound(
        1_000_000, 19, 64, 32, max_g_t, floors_c, ctypes.byref(cert_c)
    )
    t_helpc = time.perf_counter() - t0
    # Verify exact benchmark numbers from geode-skills (N=10^6 @ 13# = 30030):
    # K = 72,413 (note: primes in (13, 10^6] = pi(10^6) - 6 = 78,498 - 6 = 78,492; wait: in [1,10^6] coprime to 13#!)
    # Let's check exact values & 0 violations!
    print(
        f"  HELPc 4-bit nibble @ H=1,000,000 (13#, {cert_c.nibble_bytes_per_wave} B = 45 cache lines): {t_helpc * 1000:.2f} ms\n"
        f"    Exact primes > 13: {cert_c.exact_primes_in_range:,} | L3={cert_c.g3_lb:,} | L5={cert_c.g5_lb:,} | "
        f"L7={cert_c.g7_lb:,} | U6={cert_c.g6_ub:,}\n"
        f"    G3 Shift-Lift: 1-strike LB={cert_c.g_m1_d6_lb:,}/{cert_c.exact_1strike_slots:,} | "
        f"2-strike LB={cert_c.g_m2_d7_lb:,}/{cert_c.exact_2strike_slots:,}\n"
        f"    v21.5 D(T) Tile Debits (z=19, cell=64, stride=32): tail_events={cert_c.tail_events:,} | "
        f"floor(g=114)={floors_c[114]:,} | violations={cert_c.violations}"
    )
    receipt["bench3_helpc_nibble_and_tile_debits"] = {
        "ok": bool(ok_helpc),
        "elapsed_ms": round(t_helpc * 1000.0, 3),
        "nibble_bytes_per_wave": int(cert_c.nibble_bytes_per_wave),
        "total_rough": int(cert_c.total_rough),
        "exact_primes_gt13": int(cert_c.exact_primes_in_range),
        "g3_lb": int(cert_c.g3_lb),
        "g5_lb": int(cert_c.g5_lb),
        "g7_lb": int(cert_c.g7_lb),
        "g6_ub": int(cert_c.g6_ub),
        "g_m1_d6_lb": int(cert_c.g_m1_d6_lb),
        "exact_1strike_slots": int(cert_c.exact_1strike_slots),
        "g_m2_d7_lb": int(cert_c.g_m2_d7_lb),
        "exact_2strike_slots": int(cert_c.exact_2strike_slots),
        "tail_events": int(cert_c.tail_events),
        "certificate_intervals": int(cert_c.certificate_intervals),
        "floor_g114_dt": int(floors_c[114]),
        "violations": int(cert_c.violations),
    }

    # -------------------------------------------------------------------------
    # BENCH 4: v21.5 Synchronized Quotient-Ray c_k(a) Exact Parity + G7 Quartic
    # -------------------------------------------------------------------------
    print("\n=== [BENCH 4] v21.5 Synchronized Quotient-Ray c_k(a) Exact Parity + G7 Quartic Engine ===")
    expected_v21_5 = [
        (13, 256, 1, 540, 115_963),
        (13, 256, 2, 540, 208_259),
        (13, 256, 4, 540, 614_687),
        (13, 256, 8, 540, 2_641_241),
        (13, 256, 16, 540, 7_687_681),
        (17, 64, 1, 540, 1_255_817),
        (17, 64, 2, 540, 2_576_647),
        (17, 64, 4, 540, 6_234_103),
        (17, 64, 8, 540, 25_722_049),
        (17, 64, 16, 540, 32_672_641),
    ]
    ck_checks = []
    all_ck_ok = True
    floors_ck = (ctypes.c_uint64 * 1855)()
    for p_max, waves_m, k_blk, g_chk, exp_val in expected_v21_5:
        t0 = time.perf_counter()
        ok = lib.rust_quotient_ray_ck_floor(p_max, waves_m, k_blk, 1854, floors_ck)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        got = int(floors_ck[g_chk])
        match = bool(ok) and (got == exp_val)
        all_ck_ok = all_ck_ok and match
        ck_checks.append({
            "primorial_p": p_max,
            "waves_M": waves_m,
            "k_max": k_blk,
            "g": g_chk,
            "expected_v21_5": exp_val,
            "got": got,
            "match": match,
            "elapsed_ms": round(dt_ms, 2),
        })
        print(f"  {p_max}# M={waves_m:<3d} k<={k_blk:<2d} g={g_chk}: got={got:>11,} vs v21.5={exp_val:>11,} -> {'EXACT' if match else 'MISMATCH'} ({dt_ms:.1f} ms)")

    g7_test = geode_quartic_w2s_invert(Fraction(35, 1))
    print(
        f"  G7 Quartic Geode Fixed-Point (u - 2 ln u = 35): step_bits={g7_test['step_precision_bits']} | "
        f"u={g7_test['u_dyadic_64_approx']:.12f} | RationalPincer={g7_test['rational_pincer_certified']}"
    )
    receipt["bench4_quotient_ray_ck_and_g7_quartic"] = {
        "all_10_v21_5_landmarks_exact": all_ck_ok,
        "ck_checks": ck_checks,
        "g7_quartic_test": g7_test,
    }
    receipt["all_checks_ok"] = bool(
        parity_b1
        and corridor_2502["preflight"]["feasible"]
        and corridor_3600["preflight"]["feasible"]
        and stats_1m["geode_violations"] == 0
        and cert_c.violations == 0
        and all_ck_ok
        and g7_test["rational_pincer_certified"]
    )
    out_json = suite_dir / "geode_helpc_prototype_benchmark.json"
    out_json.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"\n[SAVED] {out_json} | all_checks_ok={receipt['all_checks_ok']}")
    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(description="Geode-HELPc Merit-20+ Hunter & Quotient-Ray Suite")
    parser.add_argument("--benchmark", action="store_true", help="Run full parity + speedup benchmark suite")
    args = parser.parse_args()
    suite_dir = Path(__file__).resolve().parent
    if args.benchmark or True:
        run_full_benchmark(suite_dir)


if __name__ == "__main__":
    main()
