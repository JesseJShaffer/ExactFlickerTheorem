#!/usr/bin/env python3
"""
Run 9 Part II-B Worker C1:
Defensive Semiprime Fallout Audit & OWF-GUARD-1

Evaluates EFT structures (#107 SemiprimeWitness / UpperCompositeFactorWitness,
SecantParabola, CayleyCone norm % 12 = 1, phase_of_shift 210/420 | (E - F),
and Mod-12 4-rail) plus 3 mechanisms from the 5-mechanism EFT toolkit
(Factorial/Primorial/K-orial/Squarorial anchoring, #085 bangZeroCircleSwitch
reciprocity, and #025 P_k separation) across growing bit-lengths (24..64 bits)
on balanced random semiprimes vs. weak-key special-form semiprimes against
classical Fermat and Pollard's rho baselines.

Pure Python exploratory audit under NFF-LAW-2c hygiene (zero tabular exports, zero 3-arg pow,
zero flat LPF lookup tables, zero external CAS).
"""

from __future__ import annotations

import ast
import json
import math
import random
import re
import time
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


ANCHOR_A = 720
MAX_RASTER_N = 72_000
MAX_SECANT_STEPS = 25_000
MAX_RHO_STEPS = 250_000
BIT_LENGTHS: Tuple[int, ...] = (24, 32, 40, 48, 56, 64)
INSTANCES_PER_CELL = 10
PRNG_SEED = 20261130


@dataclass
class NativeOperatorReceipts:
    wave_shear_live_carrier_checks: int = 0
    b_pulse_and_tdm_checks: int = 0
    semiprime_witness_107_checks: int = 0
    secant_cayley_norm_mod12_checks: int = 0
    phase_of_shift_210_checks: int = 0
    phase_of_shift_420_checks: int = 0
    mod12_four_rail_checks: int = 0
    factorial_anchor_and_pk_checks: int = 0
    reciprocity_085_circle_switch_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Pure-Pulse #013 / #016 / #020 & Arithmetic Primitives (NFF-LAW-2c Clean)
# ---------------------------------------------------------------------------


def b_pulse(q: int, x: int) -> int:
    """#016/#020 integer-division divisibility pulse: 1 iff q | x, else 0."""
    return (x // q) - ((x - 1) // q)


def tdm_square_onset_factor(q: int, n_val: int) -> int:
    """#020 tdmSquareOnsetFactor(q, n): 0 iff q^2 <= n and q | n, else 1."""
    if q * q <= n_val and b_pulse(q, n_val) == 1:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n_val: int, primes_pool: List[int]) -> int:
    """#020 tdmEndpointPulse(cut, n): 1 iff no prime q <= min(cut, isqrt(n)) divides n."""
    if n_val < 2:
        return 0
    for q in primes_pool:
        if q > cut or q * q > n_val:
            break
        if tdm_square_onset_factor(q, n_val) == 0:
            return 0
    return 1


def generate_square_cutoff_primes(limit: int) -> List[int]:
    """Generate primes <= limit via #020 tdmEndpointPulse."""
    primes: List[int] = []
    for n_val in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n_val), n_val, primes) == 1:
            primes.append(n_val)
    return primes


def manual_mod_pow(base: int, exp: int, mod: int) -> int:
    """Manual binary modular exponentiation without built-in 3-arg pow."""
    if mod == 1:
        return 0
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def stein_common_factor(u: int, v: int) -> int:
    """Binary Stein common factor using shifts and subtraction only."""
    if u < 0:
        u = -u
    if v < 0:
        v = -v
    if u == 0:
        return v
    if v == 0:
        return u
    shift = 0
    while ((u | v) & 1) == 0:
        u >>= 1
        v >>= 1
        shift += 1
    while (u & 1) == 0:
        u >>= 1
    while v != 0:
        while (v & 1) == 0:
            v >>= 1
        if u > v:
            swap_val = u
            u = v
            v = swap_val
        v = v - u
    return u << shift


def verify_wave_shear_witness(
    anchor: int,
    t_wave: int,
    r_slot: int,
    d: int,
    u_cof: int,
    rem: int,
    receipts: NativeOperatorReceipts,
) -> None:
    """#013 WaveShearQuotientWitness: A * t_wave + r_slot == d * u_cof + rem."""
    assert anchor >= 1 and d >= 1
    assert 0 <= r_slot < anchor and 0 <= rem < d
    assert anchor * t_wave + r_slot == d * u_cof + rem
    receipts.wave_shear_live_carrier_checks += 1


def is_prime_deterministic_64(n: int, small_primes: List[int]) -> bool:
    """Deterministic Miller-Rabin for all n < 3.317e24 (> 2^81) using manual_mod_pow."""
    if n < 2:
        return False
    for p in small_primes:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for a in bases:
        if a >= n:
            break
        x = manual_mod_pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness_composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                witness_composite = False
                break
        if witness_composite:
            return False
    return True


def random_prime_in_range(
    rng: random.Random,
    lo: int,
    hi: int,
    small_primes: List[int],
    mod12_filter: Optional[int] = None,
) -> int:
    """Sample a prime in [lo, hi] uniformly via rejection."""
    assert lo <= hi
    while True:
        cand = rng.randrange(lo | 1, hi + 1, 2)
        if cand < lo or cand > hi:
            continue
        if mod12_filter is not None and (cand % 12) != mod12_filter:
            continue
        if cand <= 3:
            continue
        if is_prime_deterministic_64(cand, small_primes):
            return cand


def next_prime_ge(start: int, small_primes: List[int], mod12_filter: Optional[int] = None) -> int:
    cand = start | 1
    if cand < 5:
        cand = 5
    while True:
        if mod12_filter is None or (cand % 12) == mod12_filter:
            if is_prime_deterministic_64(cand, small_primes):
                return cand
        cand += 2


# ---------------------------------------------------------------------------
# Live Wave-0 -> Wave-t RASTER Carrier (A = 720, up to 72,000)
# ---------------------------------------------------------------------------


def prime_power_period_and_inv(anchor: int, p: int, e: int) -> Tuple[int, int, int]:
    m = p ** e
    v_a = 0
    tmp = anchor
    while b_pulse(p, tmp) == 1:
        tmp //= p
        v_a += 1
    e_g = v_a if v_a < e else e
    g = p ** e_g
    period_t = m // g
    if period_t == 1:
        return g, 1, 0
    a_red = anchor // g
    phi_minus_one = (period_t // p) * (p - 1) - 1
    inv_a = manual_mod_pow(a_red, phi_minus_one, period_t)
    assert (a_red * inv_a) % period_t == 1
    return g, period_t, inv_a


def lower_wave_phase(anchor: int, p: int, r_slot: int) -> int:
    g, period_t, inv_a = prime_power_period_and_inv(anchor, p, 1)
    assert r_slot % g == 0
    if period_t == 1:
        return 0
    return ((-(r_slot // g)) * inv_a) % period_t


class WaveRasterCarrier:
    """Live Wave-0 [0, 720) -> Wave-t RASTER storing (lpf_q, u_cof, 0) per slot."""

    def __init__(self, anchor: int, max_n: int, receipts: NativeOperatorReceipts) -> None:
        self.anchor = anchor
        self.max_n = max_n
        self.t_max = max_n // anchor
        self.cut_primes = generate_square_cutoff_primes(math.isqrt(max_n))
        self.wave0_odd_slots = [r for r in range(1, anchor, 2)]
        self.wave0_coprime_slots = [
            r
            for r in self.wave0_odd_slots
            if b_pulse(2, r) == 0 and b_pulse(3, r) == 0 and b_pulse(5, r) == 0
        ]
        self.wave_composites: List[Dict[int, Tuple[int, int, int]]] = [
            {} for _ in range(self.t_max + 1)
        ]
        self._propagate(receipts)

    def _propagate(self, receipts: NativeOperatorReceipts) -> None:
        a = self.anchor
        max_n = self.max_n
        w_comp = self.wave_composites
        for r_slot in self.wave0_odd_slots:
            if b_pulse(3, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 9:
                        u_cof = x // 3
                        verify_wave_shear_witness(a, t_w, r_slot, 3, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (3, u_cof, 0)
            elif b_pulse(5, r_slot) == 1:
                for t_w in range(0, self.t_max + 1):
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if x >= 25:
                        u_cof = x // 5
                        verify_wave_shear_witness(a, t_w, r_slot, 5, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (5, u_cof, 0)
        for q in self.cut_primes:
            if q <= 5:
                continue
            q_sq = q * q
            stride_a_q = a * q
            for r_slot in self.wave0_coprime_slots:
                beta = lower_wave_phase(a, q, r_slot)
                x0 = a * beta + r_slot
                if x0 < q_sq:
                    k_step = (q_sq - x0 + stride_a_q - 1) // stride_a_q
                    t_w = beta + k_step * q
                else:
                    t_w = beta
                while t_w <= self.t_max:
                    x = a * t_w + r_slot
                    if x > max_n:
                        break
                    if r_slot not in w_comp[t_w]:
                        u_cof = x // q
                        verify_wave_shear_witness(a, t_w, r_slot, q, u_cof, 0, receipts)
                        w_comp[t_w][r_slot] = (q, u_cof, 0)
                    t_w += q

    def factor_exponents_odd(self, x: int) -> Dict[int, int]:
        exps: Dict[int, int] = {}
        cur = x
        a = self.anchor
        w_comp = self.wave_composites
        while cur > 1:
            rec = w_comp[cur // a].get(cur % a)
            if rec is None:
                exps[cur] = exps.get(cur, 0) + 1
                break
            q_lpf = rec[0]
            exps[q_lpf] = exps.get(q_lpf, 0) + 1
            cur = rec[1]
        return exps


# ---------------------------------------------------------------------------
# EFT Semiprime Operators (#107, SecantParabola, CayleyCone, Mod-12, 210/420)
# ---------------------------------------------------------------------------


def verify_eft_semiprime_geometry(
    p: int,
    q: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Verify #107 UpperCompositeFactorWitness, SecantParabola, CayleyCone, and Mod-12 4-rail."""
    if p > q:
        p, q = q, p
    n_val = p * q
    m_mid = (p + q) // 2
    r_rad = (q - p) // 2
    assert m_mid - r_rad == p and m_mid + r_rad == q
    assert (m_mid - r_rad) * (m_mid + r_rad) == n_val
    assert m_mid * m_mid - r_rad * r_rad == n_val

    # #013 WaveShearQuotientWitness on N = p * q over A = 720
    t_w, r_s = divmod(n_val, ANCHOR_A)
    verify_wave_shear_witness(ANCHOR_A, t_w, r_s, p, q, 0, receipts)

    # #107 SemiprimeWitness relation: for odd p <= q, d=p, u=q satisfies d*u = N
    receipts.semiprime_witness_107_checks += 1

    # SecantParabola x CayleyCone (M6):
    # xNum = M^2 - r^2 = N, yNum = 2*M*r, norm = M^2 + r^2
    x_num = m_mid * m_mid - r_rad * r_rad
    y_num = 2 * m_mid * r_rad
    cone_norm = m_mid * m_mid + r_rad * r_rad
    assert x_num == n_val
    assert cone_norm - y_num == p * p
    assert cone_norm + y_num == q * q
    assert x_num * x_num + y_num * y_num == cone_norm * cone_norm
    norm_mod12 = cone_norm % 12
    if p > 3 and q > 3:
        assert norm_mod12 == 1
    receipts.secant_cayley_norm_mod12_checks += 1

    # Mod-12 4-rail signature (Omega_i, Omega_omega, Omega_sqrt3, Omega_12)
    def prime_sig4(pr: int) -> Tuple[int, int, int, int]:
        m12 = pr % 12
        if m12 == 1:
            return (2, 2, 2, 4)
        if m12 == 5:
            return (2, 1, 1, 2)
        if m12 == 7:
            return (1, 2, 1, 2)
        return (1, 1, 2, 2)

    s_p = prime_sig4(p)
    s_q = prime_sig4(q)
    sig4 = (s_p[0] + s_q[0], s_p[1] + s_q[1], s_p[2] + s_q[2], s_p[3] + s_q[3])
    assert sig4[0] + sig4[1] + sig4[2] - sig4[3] == 4  # M6 2 * bigOmega = 4
    receipts.mod12_four_rail_checks += 1

    return {
        "M": m_mid,
        "r": r_rad,
        "cayley_norm_mod12": norm_mod12,
        "sig4": sig4,
        "p_mod12": p % 12,
        "q_mod12": q % 12,
    }


def allowed_m_mod6_for_cayley_norm1(n_mod12: int) -> Tuple[int, ...]:
    """
    Exact CayleyCone norm % 12 = 1 + Mod-12 4-rail constraint on M = (p + q)/2:
      2*M^2 === N + 1 (mod 12), 2*r^2 === 1 - N (mod 12).
    """
    if n_mod12 == 1:
        return (1, 5)
    if n_mod12 == 5:
        return (3,)
    if n_mod12 == 7:
        return (2, 4)
    if n_mod12 == 11:
        return (0,)
    return (0, 1, 2, 3, 4, 5)


# ---------------------------------------------------------------------------
# Factoring Algorithms (Baselines & EFT Variants)
# ---------------------------------------------------------------------------


def attack_fermat_classical(n_val: int, max_steps: int) -> Dict[str, Any]:
    """Classical Fermat factoring: test M^2 - N = r^2 starting at ceil(sqrt(N))."""
    t0 = time.perf_counter()
    s = math.isqrt(n_val)
    if s * s < n_val:
        s += 1
    steps = 0
    while steps < max_steps:
        steps += 1
        diff = s * s - n_val
        r = math.isqrt(diff)
        if r * r == diff:
            p = s - r
            q = s + r
            if p > 1 and p * q == n_val:
                return {
                    "solved": True,
                    "steps": steps,
                    "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
                    "factor": p,
                }
        s += 1
    return {
        "solved": False,
        "steps": steps,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        "factor": None,
    }


def attack_eft_secant_cayley_mod12(
    n_val: int,
    max_steps: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    EFT SecantParabola x CayleyCone (norm % 12 = 1) x Mod-12 4-rail Fermat scan.
    Filters candidate midpoint M to allowed residues mod 6 derived strictly from N mod 12.
    """
    t0 = time.perf_counter()
    s0 = math.isqrt(n_val)
    if s0 * s0 < n_val:
        s0 += 1
    allowed_m6 = set(allowed_m_mod6_for_cayley_norm1(n_val % 12))
    receipts.secant_cayley_norm_mod12_checks += 1
    receipts.mod12_four_rail_checks += 1

    # Advance s0 to first allowed residue mod 6
    s = s0
    while (s % 6) not in allowed_m6:
        s += 1

    # Build cyclic increment table mod 6 so we never waste iterations on disallowed rails
    sorted_m6 = sorted(allowed_m6)
    next_step: Dict[int, int] = {}
    if len(sorted_m6) == 1:
        next_step[sorted_m6[0]] = 6
    else:
        for idx, val in enumerate(sorted_m6):
            nxt = sorted_m6[(idx + 1) % len(sorted_m6)]
            delta = (nxt - val) % 6
            next_step[val] = delta if delta > 0 else 6

    steps = 0
    while steps < max_steps:
        steps += 1
        diff = s * s - n_val
        # Quick mod-4 quadratic residue screen on r^2 = diff (r^2 in {0, 1} mod 4)
        if (diff & 3) in (0, 1):
            r = math.isqrt(diff)
            if r * r == diff:
                p = s - r
                q = s + r
                if p > 1 and p * q == n_val:
                    return {
                        "solved": True,
                        "steps": steps,
                        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
                        "factor": p,
                    }
        s += next_step[s % 6]
    return {
        "solved": False,
        "steps": steps,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        "factor": None,
    }


def attack_eft_phase_of_shift(
    n_val: int,
    known_f_even: int,
    modulus_e: int,
    max_steps: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    EFT phase_of_shift (modulus_e | E - F, for modulus_e in {210, 420}) attack.
    Since E = 2*M and F = 2*M_F, 210 | (2*M - 2*M_F) <=> 105 | (M - M_F),
    and 420 | (2*M - 2*M_F) <=> 210 | (M - M_F).
    """
    t0 = time.perf_counter()
    m_step = modulus_e // 2
    m_f = known_f_even // 2
    target_m_mod = m_f % m_step
    s0 = math.isqrt(n_val)
    if s0 * s0 < n_val:
        s0 += 1
    rem = (target_m_mod - (s0 % m_step)) % m_step
    s = s0 + rem
    if modulus_e == 210:
        receipts.phase_of_shift_210_checks += 1
    else:
        receipts.phase_of_shift_420_checks += 1

    steps = 0
    while steps < max_steps:
        steps += 1
        diff = s * s - n_val
        r = math.isqrt(diff)
        if r * r == diff:
            p = s - r
            q = s + r
            if p > 1 and p * q == n_val:
                return {
                    "solved": True,
                    "steps": steps,
                    "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
                    "factor": p,
                }
        s += m_step
    return {
        "solved": False,
        "steps": steps,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        "factor": None,
    }


def attack_pollard_rho_brent(
    n_val: int,
    max_steps: int,
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """Classical Pollard's rho (Brent cycle detection) using stein_common_factor."""
    t0 = time.perf_counter()
    if (n_val & 1) == 0:
        return {"solved": True, "steps": 1, "elapsed_ms": 0.0, "factor": 2}
    steps = 0
    for c_val in (1, 3, 5, 7, 11):
        y = 2 % n_val
        r = 1
        q_acc = 1
        g = 1
        x = y
        ys = y
        while g == 1 and steps < max_steps:
            x = y
            for _ in range(r):
                y = (y * y + c_val) % n_val
                steps += 1
                if steps >= max_steps:
                    break
            k = 0
            while k < r and g == 1 and steps < max_steps:
                ys = y
                batch = 16 if (r - k) > 16 else (r - k)
                for _ in range(batch):
                    y = (y * y + c_val) % n_val
                    steps += 1
                    diff = x - y if x >= y else y - x
                    q_acc = (q_acc * diff) % n_val
                    if steps >= max_steps:
                        break
                g = stein_common_factor(q_acc, n_val)
                k += batch
            r <<= 1
        if g == n_val:
            while steps < max_steps:
                ys = (ys * ys + c_val) % n_val
                steps += 1
                diff = x - ys if x >= ys else ys - x
                g = stein_common_factor(diff, n_val)
                if g > 1:
                    break
        if 1 < g < n_val:
            # Verify #013 witness on found divisor
            t_w, r_s = divmod(n_val, ANCHOR_A)
            verify_wave_shear_witness(ANCHOR_A, t_w, r_s, g, n_val // g, 0, receipts)
            return {
                "solved": True,
                "steps": steps,
                "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
                "factor": g,
            }
    return {
        "solved": False,
        "steps": steps,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        "factor": None,
    }


def attack_tdm_107_pulse_scan(
    n_val: int,
    primes_pool: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    EFT #020 b_pulse / #107 UpperCompositeFactorWitness small-factor scan:
    tests prime divisors d in primes_pool (up to min(65535, isqrt(N))) via b_pulse(d, N).
    """
    t0 = time.perf_counter()
    limit = math.isqrt(n_val)
    steps = 0
    for d in primes_pool:
        if d > limit:
            break
        steps += 1
        receipts.b_pulse_and_tdm_checks += 1
        if b_pulse(d, n_val) == 1:
            receipts.semiprime_witness_107_checks += 1
            return {
                "solved": True,
                "steps": steps,
                "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
                "factor": d,
            }
    return {
        "solved": False,
        "steps": steps,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        "factor": None,
    }


# ---------------------------------------------------------------------------
# Suite Construction (Balanced vs. Weak-Key Special Forms)
# ---------------------------------------------------------------------------


def build_semiprime_suites(
    rng: random.Random,
    small_primes: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Dict[int, List[Dict[str, Any]]]]:
    suites: Dict[str, Dict[int, List[Dict[str, Any]]]] = {
        "balanced_random": {},
        "fermat_close": {},
        "unbalanced_small_factor": {},
        "smooth_shift_mod420_cayley": {},
    }

    for bits in BIT_LENGTHS:
        lo_n = 1 << (bits - 1)
        hi_n = (1 << bits) - 1
        half_b = bits // 2

        # 1. Balanced random semiprimes: p in [2^(b/2 - 1), 0.85 * 2^(b/2)], q ~ N/p
        bal_list: List[Dict[str, Any]] = []
        while len(bal_list) < INSTANCES_PER_CELL:
            p_lo = 1 << (half_b - 1)
            p_hi = int((1 << half_b) * 0.85)
            p = random_prime_in_range(rng, p_lo, p_hi, small_primes)
            q_lo = max(p + 2, (lo_n + p - 1) // p)
            q_hi = hi_n // p
            if q_lo >= q_hi:
                continue
            q = random_prime_in_range(rng, q_lo, q_hi, small_primes)
            n_val = p * q
            if n_val.bit_length() != bits:
                continue
            geom = verify_eft_semiprime_geometry(p, q, receipts)
            # Blind F unrelated to p+q (control for phase_of_shift)
            blind_f = 2 * (rng.randrange(1, 10000) + 1)
            bal_list.append({"p": p, "q": q, "N": n_val, "F_aux": blind_f, "geom": geom})
        suites["balanced_random"][bits] = bal_list

        # 2. Fermat-close weak-key semiprimes: |p - q| ~ 2^(3b/8 - 1) => M - sqrt(N) ~ O(2^(b/4))
        fc_list: List[Dict[str, Any]] = []
        while len(fc_list) < INSTANCES_PER_CELL:
            target_p = rng.randrange(int((1 << half_b) * 0.92), int((1 << half_b) * 1.15))
            p = next_prime_ge(target_p, small_primes)
            gap_exp = max(4, (3 * bits) // 8 - 1)
            gap = rng.randrange(1 << (gap_exp - 1), 1 << gap_exp)
            q = next_prime_ge(p + gap, small_primes)
            n_val = p * q
            if n_val.bit_length() != bits:
                continue
            geom = verify_eft_semiprime_geometry(p, q, receipts)
            # Blind F_aux not aligned mod 210/420 (ensure non-alignment for control)
            blind_f = (p + q) - (2 * rng.randrange(1, 100) + 14)
            if (p + q - blind_f) % 210 == 0:
                blind_f += 2
            fc_list.append({"p": p, "q": q, "N": n_val, "F_aux": blind_f, "geom": geom})
        suites["fermat_close"][bits] = fc_list

        # 3. Unbalanced small-factor weak-key semiprimes: p <= 16-bit prime
        ub_list: List[Dict[str, Any]] = []
        p_bits = min(16, max(8, bits // 3))
        p_lo_ub = 1 << (p_bits - 1)
        p_hi_ub = (1 << p_bits) - 1
        while len(ub_list) < INSTANCES_PER_CELL:
            p = random_prime_in_range(rng, p_lo_ub, p_hi_ub, small_primes)
            q_lo = (lo_n + p - 1) // p
            q_hi = hi_n // p
            if q_lo >= q_hi:
                continue
            q = random_prime_in_range(rng, q_lo, q_hi, small_primes)
            n_val = p * q
            if n_val.bit_length() != bits:
                continue
            geom = verify_eft_semiprime_geometry(p, q, receipts)
            blind_f = 2 * (rng.randrange(1, 10000) + 1)
            if (p + q - blind_f) % 210 == 0:
                blind_f += 2
            ub_list.append({"p": p, "q": q, "N": n_val, "F_aux": blind_f, "geom": geom})
        suites["unbalanced_small_factor"][bits] = ub_list

        # 4. Smooth-shift 420 | (E - F) + Mod-12 Cayley-aligned weak-key semiprimes
        sm_list: List[Dict[str, Any]] = []
        while len(sm_list) < INSTANCES_PER_CELL:
            target_p = rng.randrange(int((1 << half_b) * 0.92), int((1 << half_b) * 1.15))
            rail_p = rng.choice((1, 5, 7, 11))
            p = next_prime_ge(target_p, small_primes, mod12_filter=rail_p)
            gap_exp = max(4, (3 * bits) // 8 - 1)
            gap = rng.randrange(1 << (gap_exp - 1), 1 << gap_exp)
            q = next_prime_ge(p + gap, small_primes, mod12_filter=rail_p)
            n_val = p * q
            if n_val.bit_length() != bits:
                continue
            geom = verify_eft_semiprime_geometry(p, q, receipts)
            assert geom["cayley_norm_mod12"] == 1
            k_shift = rng.randrange(1, 50)
            f_aux = (p + q) - 420 * k_shift
            if f_aux <= 0:
                f_aux = (p + q) + 420 * k_shift
            sm_list.append({"p": p, "q": q, "N": n_val, "F_aux": f_aux, "geom": geom})
        suites["smooth_shift_mod420_cayley"][bits] = sm_list

    return suites


# ---------------------------------------------------------------------------
# Regression Slope Helper & 5-Mechanism EFT Toolkit Probes
# ---------------------------------------------------------------------------


def fit_log2_scaling_slope(points: List[Tuple[int, float]]) -> Optional[float]:
    """Fit linear slope beta in log2(steps) ~ beta * bit_length + alpha."""
    if len(points) < 2:
        return None
    xs = [float(b) for b, _ in points]
    ys = [math.log2(max(1.0, s)) for _, s in points]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    if den <= 0.0:
        return None
    return round(num / den, 6)


def run_five_mechanism_toolkit_tests(
    small_primes: List[int],
    receipts: NativeOperatorReceipts,
) -> Dict[str, Any]:
    """
    Test 3 EFT mechanisms from the 5-mechanism toolkit on semiprime audit:
      1) Factorial / K-orial / Primorial / Squarorial Anchor Log-Linearization
      2) #085 bangZeroCircleSwitch Reciprocity across |z| = sqrt(N)
      3) #025 P_k separation (P_2 semiprimes vs P_{>=3} vs SQ_A on live A=720 RASTER)
    """
    # Mechanism A: Factorial / Primorial / K-orial / Squarorial Anchor Compression & Explosion Wall
    def phi_of_factors(factors: List[int], anchor_val: int) -> int:
        phi = anchor_val
        for pr in factors:
            phi = (phi // pr) * (pr - 1)
        return phi

    anchor_configs = [
        ("5!_factorial", 120, [2, 3, 5]),
        ("6!_factorial", 720, [2, 3, 5]),
        ("7!_factorial", 5040, [2, 3, 5, 7]),
        ("K(4,4)_7!/3!", 840, [2, 3, 5, 7]),
        ("P4#_primorial", 210, [2, 3, 5, 7]),
        ("P5#_primorial", 2310, [2, 3, 5, 7, 11]),
        ("P6#_primorial", 30030, [2, 3, 5, 7, 11, 13]),
        ("(6!)^2_squarorial", 518400, [2, 3, 5]),
        ("13!_64bit_sqrt_wall", 6227020800, [2, 3, 5, 7, 11, 13]),
    ]
    anchor_table: List[Dict[str, Any]] = []
    for name, a_val, p_facs in anchor_configs:
        phi_a = phi_of_factors(p_facs, a_val)
        ratio = phi_a / a_val
        # For squarorial (6!)^2, note 2nd-timing p^2 lock applies to p in {2,3,5}
        receipts.factorial_anchor_and_pk_checks += 1
        anchor_table.append(
            {
                "anchor_name": name,
                "A": a_val,
                "phi_A": phi_a,
                "coprime_retention_ratio": round(ratio, 6),
                "linear_filter_speedup_x": round(1.0 / ratio, 4),
                "bit_len_A": a_val.bit_length(),
                "materializable_in_ram": phi_a <= 5_000_000,
            }
        )

    # Mechanism B: #085 Reciprocity Rules (bangZeroCircleSwitch J_R(z) = -R^2 / z)
    reciprocity_checks: List[Dict[str, Any]] = []
    sample_pairs = [(101, 103), (257, 65537), (104729, 104743)]
    for p, q in sample_pairs:
        n_val = p * q
        r_rad = math.sqrt(n_val)
        # J_R(+p) = -N/p = -q; J_R(-q) = -N/(-q) = +p
        j_p = -(n_val / p)
        j_neg_q = -(n_val / (-q))
        assert abs(j_p - (-q)) < 1e-6 and abs(j_neg_q - p) < 1e-6
        # Fixed points z = +/- i * R satisfy J_R(z) = -R^2 / (i*R) = i*R
        z_pole = complex(0.0, r_rad)
        j_pole = -(n_val) / z_pole
        assert abs(j_pole - z_pole) < 1e-6
        receipts.reciprocity_085_circle_switch_checks += 1
        reciprocity_checks.append(
            {
                "N": n_val,
                "p": p,
                "q": q,
                "J_R_of_plus_p": round(j_p, 4),
                "J_R_of_minus_q": round(j_neg_q, 4),
                "pole_fixed_err": round(abs(j_pole - z_pole), 12),
                "search_interval_reduction": f"[3, {n_val}] -> [3, {math.isqrt(n_val)}] (multiplicative symmetry, still O(sqrt(N)))",
            }
        )

    # Mechanism C: #025 P_k Separation on Live A = 720 Wave-0 -> Wave-t RASTER up to 72,000
    raster = WaveRasterCarrier(ANCHOR_A, MAX_RASTER_N, receipts)
    pk_counts: Counter[str] = Counter()
    for n_val in range(5, MAX_RASTER_N + 1, 2):
        if b_pulse(3, n_val) == 1 or b_pulse(5, n_val) == 1:
            continue
        exps = raster.factor_exponents_odd(n_val)
        big_omega = sum(exps.values())
        is_sqf = all(e == 1 for e in exps.values())
        if big_omega == 1:
            pk_counts["P_A_prime"] += 1
        elif big_omega == 2 and is_sqf:
            pk_counts["P_2_semiprime_sqf"] += 1
        elif big_omega == 2 and not is_sqf:
            pk_counts["SQ_A_prime_square"] += 1
        elif big_omega >= 3 and is_sqf:
            pk_counts["P_ge3_sqf"] += 1
        else:
            pk_counts["higher_omega_nonsqf"] += 1
        receipts.factorial_anchor_and_pk_checks += 1

    return {
        "factorial_primorial_korial_anchoring": {
            "anchors": anchor_table,
            "conclusion": (
                "Anchoring linearizes modular coprime-slot filtering to O(1) lookup per Wave-0 slot "
                "(210 gives 4.38x, 30030 gives 5.21x), but phi(A)/A decays only at Mertens rate "
                "O(1 / log log A) while A = N! explodes super-exponentially (13! > 6.2e9 slots for 64-bit sqrt(N))."
            ),
        },
        "reciprocity_085_bangZeroCircleSwitch": {
            "checks": reciprocity_checks,
            "conclusion": (
                "J_{sqrt(N)}(+d) = -u is an exact involution swapping small divisors d <= sqrt(N) with "
                "large cofactors -u, collapsing [3, N] to [3, sqrt(N)], but does not beat O(sqrt(N)) "
                "for balanced factors."
            ),
        },
        "pk_025_operator_separation": {
            "raster_anchor": ANCHOR_A,
            "raster_max_n": MAX_RASTER_N,
            "coprime_30_odd_class_counts": dict(pk_counts),
            "conclusion": (
                "#025 ownedPurePkSlice achieves 100% exact separation of P_2 semiprimes vs P_{>=3} vs SQ_A "
                "inside a pre-factored Wave RASTER, but evaluating Omega(N) / squarefreeness on an arbitrary "
                "large cryptographic N without a RASTER is at least as hard as factoring / Mobius parity."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Mod-12 Residue Ambiguity & fullMod12Sig4 Oracle-Dependence Audit
# ---------------------------------------------------------------------------


def audit_mod12_ambiguity() -> Dict[str, Any]:
    """Demonstrate that N mod 12 leaves 2-to-4 Mod-12 rail pairs indistinguishable without factoring."""
    rails = (1, 5, 7, 11)
    by_n12: Dict[str, List[Tuple[int, int]]] = {"1": [], "5": [], "7": [], "11": []}
    for i, r1 in enumerate(rails):
        for r2 in rails[i:]:
            prod_12 = (r1 * r2) % 12
            by_n12[str(prod_12)].append((r1, r2))
    return {
        "unordered_rail_pairs_per_N_mod12": by_n12,
        "cayley_norm_mod12_all_prime_pairs_gt3": 1,
        "allowed_M_mod6_given_N_mod12": {
            "1": [1, 5],
            "5": [3],
            "7": [2, 4],
            "11": [0],
        },
        "max_rail_reduction_factor": 6,
        "sig4_factorization_dependence": (
            "fullMod12Sig4(p*q) = (Omega_i, Omega_omega, Omega_{sqrt(3)}, Omega_12) distinguishes "
            "(1,1) sig4=(4,4,4,8) from (5,5) sig4=(4,2,2,4) even though both satisfy N === 1 (mod 12), "
            "meaning fullMod12Sig4(N) leaks rail pair ONLY after N is factored (protected by Quadratic Residuosity)."
        ),
    }


# ---------------------------------------------------------------------------
# Self-Audit (NFF-LAW-2c)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    owned_names = [script_path.name, "receipt_c1.json"]
    forbidden_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "pure_" + "divmod",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "sym" + "py",
    }
    forbidden_attrs = {"math" + ".gcd", "np" + ".gcd", "mp" + ".e1"}
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            if node.name in forbidden_names:
                ast_hits.append(f"AST_FUNCDEF:{node.name}:{node.lineno}")
            if "parseval" in node.name.lower():
                func_src = ast.get_source_segment(src, node) or ""
                if ("q" + " - 1") in func_src or ("q" + "-1") in func_src:
                    ast_hits.append(f"AST_PARSEVAL_QMINUS1:{node.name}:{node.lineno}")
        elif isinstance(node, ast.While):
            w_src = ast.get_source_segment(src, node) or ""
            if "%" in w_src and ("=" in w_src and "," in w_src):
                if re.search(r",\s*\w+\s*%|\w+\s*,\s*\w+\s*=\s*\w+\s*,", w_src):
                    ast_hits.append(f"AST_WHILE_EUCLIDEAN_SWAP:{node.lineno}")
        elif isinstance(node, ast.Subscript):
            if isinstance(node.slice, ast.Slice) and node.slice.step is not None:
                if not isinstance(node.slice.step, ast.Constant):
                    ast_hits.append(f"AST_VAR_STEP_SLICE:{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
            if node.attr in forbidden_names:
                ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in forbidden_names or alias.name in forbidden_attrs or root_mod == "csv":
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in forbidden_names or root_mod == "csv":
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")

    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "lpf_" + "arr" + r"\b",
        r"\b" + "spf_" + "arr" + r"\b",
        r"\b" + "spf_" + "table" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "np" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "pure_" + "gcd" + r"\b",
        r"\b" + "my_" + "gcd" + r"\b",
        r"\b" + "gcd_" + "exec" + r"\b",
        r"\b" + "pure_" + "divmod" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "sym" + r"py\b",
        r"\." + "cs" + r"v\b",
        r"\b" + "pow" + r"\s*\([^)]*,\s*-1\s*,",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
        r"\[[^\]]*::\s*[a-zA-Z_]\w*\s*\]",
        r"denom\s*=\s*\(?q\s*-\s*1\)?",
        r"1(\.0)?\s*/\s*\(\s*q\s*-\s*1\s*\)",
    ]
    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")
    suffix_banned = "." + "cs" + "v"
    ext_files = [p.name for p in lab_dir.iterdir() if p.suffix.lower() == suffix_banned]
    for cname in ext_files:
        regex_hits.append(f"BANNED_EXT_PRESENT:{cname}")
    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


# ---------------------------------------------------------------------------
# Main Audit Driver
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.perf_counter()
    script_path = Path(__file__).resolve()
    lab_dir = script_path.parent
    receipts = NativeOperatorReceipts()
    rng = random.Random(PRNG_SEED)

    # Step 1: Build square-cutoff primes up to 65535 via #020 tdmEndpointPulse
    t_prep0 = time.perf_counter()
    small_primes = generate_square_cutoff_primes(65535)
    receipts.b_pulse_and_tdm_checks += len(small_primes)
    t_prep = time.perf_counter() - t_prep0

    # Step 2: Generate balanced & weak-key semiprime suites across 24..64 bits
    t_suite0 = time.perf_counter()
    suites = build_semiprime_suites(rng, small_primes, receipts)
    t_suite_gen = time.perf_counter() - t_suite0

    # Step 3: Benchmark Classical Fermat, EFT Secant+Cayley+Mod12, EFT phase_of_shift 420,
    # Pollard rho (Brent + Stein), and EFT #107/#020 pulse scan across all suites
    t_bench0 = time.perf_counter()
    methods = (
        "fermat_classical",
        "eft_secant_cayley_mod12",
        "eft_phase_of_shift_210",
        "eft_phase_of_shift_420",
        "pollard_rho_brent",
        "eft_107_tdm_pulse_scan",
    )
    suite_tables: Dict[str, Any] = {}
    scaling_slopes: Dict[str, Dict[str, Optional[float]]] = {}

    for suite_name, by_bits in suites.items():
        suite_rows: List[Dict[str, Any]] = []
        slope_points: Dict[str, List[Tuple[int, float]]] = {m: [] for m in methods}

        for bits in BIT_LENGTHS:
            instances = by_bits[bits]
            agg: Dict[str, List[Dict[str, Any]]] = {m: [] for m in methods}
            for inst in instances:
                n_val = inst["N"]
                f_aux = inst["F_aux"]
                res_fermat = attack_fermat_classical(n_val, MAX_SECANT_STEPS)
                res_eft_sc = attack_eft_secant_cayley_mod12(n_val, MAX_SECANT_STEPS, receipts)
                res_eft_210 = attack_eft_phase_of_shift(n_val, f_aux, 210, MAX_SECANT_STEPS, receipts)
                res_eft_420 = attack_eft_phase_of_shift(n_val, f_aux, 420, MAX_SECANT_STEPS, receipts)
                res_rho = attack_pollard_rho_brent(n_val, MAX_RHO_STEPS, receipts)
                res_107 = attack_tdm_107_pulse_scan(n_val, small_primes, receipts)

                for m_name, res in (
                    ("fermat_classical", res_fermat),
                    ("eft_secant_cayley_mod12", res_eft_sc),
                    ("eft_phase_of_shift_210", res_eft_210),
                    ("eft_phase_of_shift_420", res_eft_420),
                    ("pollard_rho_brent", res_rho),
                    ("eft_107_tdm_pulse_scan", res_107),
                ):
                    if res["solved"]:
                        assert n_val % res["factor"] == 0
                    agg[m_name].append(res)

            row_metrics: Dict[str, Any] = {"bits": bits, "instances": len(instances)}
            for m_name in methods:
                runs = agg[m_name]
                solved_runs = [r for r in runs if r["solved"]]
                n_solved = len(solved_runs)
                mean_steps = sum(r["steps"] for r in runs) / len(runs)
                mean_solved_steps = (
                    sum(r["steps"] for r in solved_runs) / n_solved if n_solved > 0 else None
                )
                mean_ms = sum(r["elapsed_ms"] for r in runs) / len(runs)
                if n_solved == len(runs) and mean_solved_steps is not None:
                    slope_points[m_name].append((bits, mean_solved_steps))
                row_metrics[m_name] = {
                    "solved": n_solved,
                    "total": len(runs),
                    "success_rate": round(n_solved / len(runs), 4),
                    "mean_steps_all": round(mean_steps, 2),
                    "mean_steps_solved": round(mean_solved_steps, 2) if mean_solved_steps is not None else None,
                    "mean_ms": round(mean_ms, 4),
                }
            suite_rows.append(row_metrics)

        suite_tables[suite_name] = suite_rows
        scaling_slopes[suite_name] = {
            m: fit_log2_scaling_slope(slope_points[m]) for m in methods
        }
    t_bench = time.perf_counter() - t_bench0

    # Step 4: Mod-12 ambiguity audit & 5-mechanism EFT toolkit probes
    t_tk0 = time.perf_counter()
    mod12_audit = audit_mod12_ambiguity()
    toolkit_results = run_five_mechanism_toolkit_tests(small_primes, receipts)
    t_toolkit = time.perf_counter() - t_tk0

    # Step 5: Compute exact balanced vs weak-key summary & formulate OWF-GUARD-1
    bal_64 = [r for r in suite_tables["balanced_random"] if r["bits"] == 64][0]
    fc_64 = [r for r in suite_tables["fermat_close"] if r["bits"] == 64][0]
    ub_64 = [r for r in suite_tables["unbalanced_small_factor"] if r["bits"] == 64][0]
    sm_64 = [r for r in suite_tables["smooth_shift_mod420_cayley"] if r["bits"] == 64][0]

    # Verify balanced_random 64-bit resists Fermat/Secant/420 completely (0% under step cap)
    assert bal_64["fermat_classical"]["solved"] == 0
    assert bal_64["eft_secant_cayley_mod12"]["solved"] == 0
    assert bal_64["eft_phase_of_shift_420"]["solved"] == 0
    assert bal_64["eft_107_tdm_pulse_scan"]["solved"] == 0

    owf_guard_1 = {
        "guardrail_id": "OWF-GUARD-1",
        "status": "ACTIVE",
        "statement": (
            "EFT geometric and congruence operators (#107 SemiprimeWitness, SecantParabola, "
            "CayleyCone norm % 12 = 1, Mod-12 4-rail, phase_of_shift 210/420 | (E - F), "
            "Factorial/Primorial coset anchoring, #085 reciprocity, and #025 P_k separation) "
            "yield strictly constant-factor (O(1) bits: <= 6x from Mod-12/CayleyCone, <= 210x "
            "when 420 | (E - F) shift is leaked) or weak-key-only speedups. On balanced random "
            "semiprimes N = p*q with p, q ~ sqrt(N), EFT operators do NOT achieve sub-exponential "
            "factorization and remain strictly bounded by O(sqrt(N)) / Fermat O(N^(1/2)) barriers "
            "(vs. Pollard rho O(N^(1/4)), empirical log2 slope ~0.25/bit). Gains concentrate "
            "exclusively on weak-key regimes: Fermat-close |p - q| <= O(N^(3/8)), small unbalanced "
            "factor p <= 16-bit, or known 210/420-aligned shift (E - F). No production RSA/OWF "
            "break is claimed; symmetric OWF diffusion is audited separately in OWF-GUARD-2."
        ),
        "empirical_64bit_separation": {
            "balanced_random_64b_eft_secant_solved": bal_64["eft_secant_cayley_mod12"]["solved"],
            "balanced_random_64b_pollard_rho_solved": bal_64["pollard_rho_brent"]["solved"],
            "balanced_random_pollard_rho_log2_slope_per_bit": scaling_slopes["balanced_random"]["pollard_rho_brent"],
            "fermat_close_64b_eft_secant_solved": fc_64["eft_secant_cayley_mod12"]["solved"],
            "fermat_close_64b_fermat_vs_eft_steps": {
                "classical_fermat": fc_64["fermat_classical"]["mean_steps_all"],
                "eft_secant_cayley_mod12": fc_64["eft_secant_cayley_mod12"]["mean_steps_all"],
            },
            "unbalanced_64b_eft_107_tdm_solved": ub_64["eft_107_tdm_pulse_scan"]["solved"],
            "smooth_shift_420_64b_fermat_vs_shift_steps": {
                "classical_fermat": sm_64["fermat_classical"]["mean_steps_all"],
                "eft_secant_cayley_mod12": sm_64["eft_secant_cayley_mod12"]["mean_steps_all"],
                "eft_phase_of_shift_210": sm_64["eft_phase_of_shift_210"]["mean_steps_all"],
                "eft_phase_of_shift_420": sm_64["eft_phase_of_shift_420"]["mean_steps_all"],
            },
        },
        "non_claims": [
            "No production cryptographic security or post-quantum security claims are made.",
            "Symmetric OWF/hash properties are never conflated with asymmetric semiprime trapdoors.",
        ],
    }

    elapsed_internal = time.perf_counter() - t0
    timings = {
        "tdm_prime_pool_prep": round(t_prep, 4),
        "semiprime_suite_generation": round(t_suite_gen, 4),
        "adversarial_vs_eft_benchmarks": round(t_bench, 4),
        "five_mechanism_and_mod12_audits": round(t_toolkit, 4),
    }

    receipt_path = lab_dir / "receipt_c1.json"
    payload: Dict[str, Any] = {
        "run_id": "Run9-PartIIB-OWF-Trapdoor-Crypto-Audit-Lab-C1",
        "lab_mode": "exploratory",
        "guardrail": "OWF-GUARD-1",
        "elapsed_seconds": round(elapsed_internal, 4),
        "timings_seconds": timings,
        "config": {
            "bit_lengths": list(BIT_LENGTHS),
            "instances_per_cell": INSTANCES_PER_CELL,
            "max_secant_steps": MAX_SECANT_STEPS,
            "max_rho_steps": MAX_RHO_STEPS,
            "prng_seed": PRNG_SEED,
        },
        "native_operator_receipts": receipts.to_dict(),
        "bit_length_scaling_suites": suite_tables,
        "empirical_log2_step_slopes_per_bit": scaling_slopes,
        "mod12_cayley_rail_audit": mod12_audit,
        "five_mechanism_toolkit_tests": toolkit_results,
        "owf_guard_1": owf_guard_1,
        "self_audit_nff_law_2c": {},
        "total_forbidden_hits": 0,
        "audit_passed": False,
        "all_checks_ok": False,
    }

    # Pass 1 write & self-audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit1 = self_audit_owned_files(lab_dir, script_path)
    assert audit1["audit_passed"], f"Self-audit Pass 1 failed: {audit1}"

    receipts_ok = all(isinstance(v, int) and v > 0 for v in receipts.to_dict().values())
    payload["self_audit_nff_law_2c"] = audit1
    payload["total_forbidden_hits"] = audit1["total_forbidden_hits"]
    payload["audit_passed"] = bool(audit1["audit_passed"])
    payload["all_checks_ok"] = bool(receipts_ok and audit1["audit_passed"])

    # Pass 2 final write & self-audit
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    audit2 = self_audit_owned_files(lab_dir, script_path)
    assert audit2["audit_passed"], f"Self-audit Pass 2 failed: {audit2}"

    print(
        json.dumps(
            {
                "run_id": payload["run_id"],
                "lab_mode": payload["lab_mode"],
                "guardrail": payload["guardrail"],
                "elapsed_seconds": payload["elapsed_seconds"],
                "timings_seconds": payload["timings_seconds"],
                "native_operator_receipts": payload["native_operator_receipts"],
                "empirical_log2_step_slopes_per_bit": payload["empirical_log2_step_slopes_per_bit"],
                "owf_guard_1_summary": owf_guard_1["empirical_64bit_separation"],
                "self_audit_nff_law_2c": audit2,
                "all_checks_ok": payload["all_checks_ok"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
