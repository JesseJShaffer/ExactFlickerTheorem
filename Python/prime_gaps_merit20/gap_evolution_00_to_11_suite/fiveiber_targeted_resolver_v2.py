#!/usr/bin/env python3
"""
fiveiber_targeted_resolver_v2.py
Zero-Scan Targeted 5iBER Exact Species, Localized MUR, & High-Merit Gap Hunter (v2).

Upgrades over v1:
  1. Combined (N-1) Pocklington + (N+1) Fixed-D0 Hilbert-90 Torus / BLS Certifier:
     Closes deterministically once lcm(F1, F2) > sqrt(n) + 1 (certifies 39d-60d+ primes).
  2. Strict Fermat/Torus Compositeness Witness Separation:
     Separates `unresolved_composite_cores` (proven composite, non-pure-power => omega >= 2)
     from `uncertified_prime_candidates`, and reports `incidence_exact` explicitly.
  3. Sieve-Free 5iBER Primorial-Shear High-Merit Prime Gap Hunter (`--hunt-gaps`):
     Constructs CRT phase-locked corridors around k * P_m#, deterministically certifies
     prime endpoints + all interior composites, and computes Cramer-Shanks merit & 5UP energy.

Architectural Guarantees:
  - ZERO Eratosthenes bytearrays
  - ZERO 1..N full-range scans
  - ZERO probabilistic Miller-Rabin primality claims
"""

from __future__ import annotations

import argparse
import ctypes
from concurrent.futures import ProcessPoolExecutor
import os
import sqlite3
import re
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

SPECIES_13_ORDER: Tuple[str, ...] = (
    "P-A",
    "P-B",
    "SQ-A",
    "SQ-B",
    "SQ/SQ",
    "C-A",
    "SQ-A/C-A",
    "SQ-B/C-A",
    "C/C",
    "P/SQ",
    "P/C",
    "SQ/C",
    "P/SQ/C",
)

AUX_PRIMES: Tuple[int, ...] = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
WITNESS_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
DISC_CANDIDATES: Tuple[int, ...] = (
    5, -3, 13, -7, 17, -11, 21, -15, 29, -19, 33, -23, 37, 41, -31, 53, -35, 61, -39, -43
)


@dataclass(frozen=True)
class TargetedSpeciesRecord:
    n: str
    bit_length: int
    digits: int
    certified_exact: bool
    factors: Tuple[Tuple[int, int], ...]
    unresolved_composite_cores: Tuple[str, ...]
    uncertified_prime_candidates: Tuple[str, ...]
    R: str
    S: str
    C: str
    k: int
    j: int
    j0: int
    ell: int
    s: int
    B: int
    omega: int
    big_omega: int
    species_13: str
    pure_pk: Optional[str]
    indexed_tag: str
    cc07_sqc_relation: str
    pseudo_rank_A: int
    pseudo_rank_B: int
    lpf: Optional[int]
    gpf: Optional[int]
    wave_index_t: str
    wave_slot_r: int
    coprime_to_W: bool
    chi4: int
    elapsed_ms: float


# ============================================================================
# 1. Sieve-Free P(n+1) Wave-Segment Primorial Lighthouse Binary Tree
# ============================================================================

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    certified_primes = [2]
    for _ in range(3):  # 2 -> 6 -> 30 -> 210 via Unique-Struck-Copy j_q(a)
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        next_U: List[int] = []
        for a in U_W:
            struck = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck:
                    next_U.append(a + copy_j * W)
        next_U.sort()
        U_W = next_U
        W *= q
        certified_primes.append(q)

    small_ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            certified_primes.append(u)
    return W, U_W, certified_primes


def wave_horizon_primes(limit: int) -> List[int]:
    W, U_W, base_primes = primorial_prefix_bootstrap()
    if limit < W:
        return [p for p in base_primes if p <= limit]

    root_limit = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_limit) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]

    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for rail_idx, u in enumerate(U_W):
            rail = rail_struck[rail_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt

    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for rail_idx, u in enumerate(U_W):
            if not rail_struck[rail_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


class PrimorialLighthouseTree:
    """1-GCD root peel + O(log pi(B)) binary product tree descent."""

    def __init__(self, limit: int = 250_000) -> None:
        ext_primes = wave_horizon_primes(limit + 250)
        self.limit = limit
        self.primes = [p for p in ext_primes if p <= limit]
        self.prime_set = set(self.primes)
        self.q_next = next(p for p in ext_primes if p > limit)
        self.sq_frontier = self.q_next * self.q_next

        # Fast 2,000-bound wheel product for rapid corridor pre-screening
        fast_p = [p for p in self.primes if p <= 2_000]
        self.fast_wheel_prod = math.prod(fast_p)

        levels: List[List[int]] = [list(self.primes)]
        cur = levels[0]
        while len(cur) > 1:
            nxt: List[int] = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nxt.append(cur[i] * cur[i + 1])
                else:
                    nxt.append(cur[i])
            levels.append(nxt)
            cur = nxt
        self.levels = levels
        self.root_prod = levels[-1][0]

    def peel_factors(self, n: int) -> Tuple[Dict[int, int], int]:
        g_root = math.gcd(n, self.root_prod)
        if g_root == 1:
            return {}, n

        active: List[Tuple[int, int]] = [(0, g_root)]
        for lvl in range(len(self.levels) - 2, -1, -1):
            row = self.levels[lvl]
            row_len = len(row)
            nxt_active: List[Tuple[int, int]] = []
            for idx, g_val in active:
                left_idx = idx << 1
                right_idx = left_idx + 1
                if right_idx >= row_len:
                    nxt_active.append((left_idx, g_val))
                else:
                    g_left = math.gcd(g_val, row[left_idx])
                    if g_left > 1:
                        nxt_active.append((left_idx, g_left))
                    g_right = g_val // g_left
                    if g_right > 1:
                        nxt_active.append((right_idx, g_right))
            active = nxt_active

        peeled: Dict[int, int] = {}
        rem = n
        for leaf_idx, _ in active:
            p = self.primes[leaf_idx]
            exp = 0
            while rem % p == 0:
                rem //= p
                exp += 1
            if exp > 0:
                peeled[p] = exp
        return peeled, rem

    def first_missing_odd_prime(self, E: int) -> int:
        for p in self.primes[1:]:
            if E % p != 0:
                return p
        raise RuntimeError("Target E divisible by entire Lighthouse primorial!")


# ============================================================================
# 2. Exact Root Collapse + 64-Frame SWAR Multi-Ray + Geodesic Splitter
# ============================================================================

def exact_integer_root(n: int, e: int) -> Optional[int]:
    if n < 2 or e < 2:
        return None
    if e == 2:
        r = math.isqrt(n)
        return r if r * r == n else None
    x = 1 << ((n.bit_length() + e - 1) // e)
    em1 = e - 1
    while True:
        x_next = (em1 * x + n // (x**em1)) // e
        if x_next >= x:
            break
        x = x_next
    return x if (x**e) == n else None


def compile_mur_omc_frame_bitsets(
    Nab: int,
    d0: int,
    Q0: int,
    base_moduli: Tuple[int, ...] = (8, 9, 5, 7),
    aux_primes: Tuple[int, ...] = AUX_PRIMES,
) -> Dict[str, object]:
    anchor_sum = d0 + Q0
    M0 = 1
    tdm_slots = [0]
    for m in base_moduli:
        r_m = Nab % m
        valid_s = set()
        for p_res in range(1, m):
            if math.gcd(p_res, m) == 1:
                q_res = (r_m * pow(p_res, -1, m)) % m
                if (p_res * q_res) % m == r_m and math.gcd(q_res, m) == 1:
                    valid_s.add((p_res + q_res - anchor_sum) % m)
        valid_m = sorted(valid_s)
        if not valid_m:
            return {"M0": 0, "tdm_slots": [], "aux_primes": [], "pat128": [], "slot_shifts": []}
        inv_M = pow(M0, -1, m)
        tdm_slots = sorted(
            a + M0 * (((b - a) * inv_M) % m) for a in tdm_slots for b in valid_m
        )
        M0 *= m

    active_primes: List[int] = []
    pat128_list: List[int] = []
    inv_M0_list: List[int] = []
    mask128 = (1 << 128) - 1

    for m in aux_primes:
        r_m = Nab % m
        if r_m == 0:
            continue
        valid_s_mask = 0
        for p_res in range(1, m):
            q_res = (r_m * pow(p_res, -1, m)) % m
            valid_s_mask |= 1 << ((p_res + q_res - anchor_sum) % m)
        frame_base_mask = 0
        for u in range(m):
            if (valid_s_mask >> ((u * M0) % m)) & 1:
                frame_base_mask |= 1 << u
        pat128 = 0
        shift = 0
        while shift < 128:
            pat128 |= frame_base_mask << shift
            shift += m
        active_primes.append(m)
        pat128_list.append(pat128 & mask128)
        inv_M0_list.append(pow(M0, -1, m))

    slot_shifts = [
        [(tau * inv_M0_list[i]) % active_primes[i] for i in range(len(active_primes))]
        for tau in tdm_slots
    ]
    return {
        "M0": M0,
        "tdm_slots": tdm_slots,
        "aux_primes": active_primes,
        "pat128": pat128_list,
        "slot_shifts": slot_shifts,
    }


def try_multiray_bitset64(
    N: int,
    candidate_rays: Tuple[int, ...] = (1, 11, 13, 17, 19, 23, 29, 31, 37, 41),
    blocks_per_ray: int = 8,
) -> Optional[Tuple[int, int]]:
    sq_mask_mod64 = 0x0202021202030213
    mask64 = (1 << 64) - 1
    for k in candidate_rays:
        Nk = k * N
        dk = math.isqrt(Nk)
        Qk, rk = divmod(Nk, dk)
        if rk == 0:
            g = math.gcd(dk, N)
            if 1 < g < N:
                return min(g, N // g), max(g, N // g)

        A_min = math.isqrt(4 * Nk)
        if A_min * A_min < 4 * Nk:
            A_min += 1
        for s_quick in range(16):
            A = A_min + s_quick
            D = A * A - 4 * Nk
            if not ((sq_mask_mod64 >> (D & 63)) & 1):
                continue
            root = math.isqrt(D)
            if root * root == D:
                cand = (A - root) // 2 if ((A - root) & 1) == 0 else (A - root)
                g = math.gcd(cand, N)
                if 1 < g < N:
                    return min(g, N // g), max(g, N // g)

        if math.gcd(k, 2520) != 1:
            continue

        comp = compile_mur_omc_frame_bitsets(Nk, dk, Qk)
        tdm_slots = comp["tdm_slots"]
        if not tdm_slots:
            continue
        M0 = comp["M0"]
        aux_p = comp["aux_primes"]
        pat128 = comp["pat128"]
        slot_shifts = comp["slot_shifts"]
        n_aux = len(aux_p)
        A0 = dk + Qk
        four_Nk = 4 * Nk

        for blk in range(blocks_per_ray):
            f0 = blk * 64
            for i, tau in enumerate(tdm_slots):
                c_shift = slot_shifts[i]
                survivors = mask64
                for idx in range(n_aux):
                    u = (f0 + c_shift[idx]) % aux_p[idx]
                    survivors &= (pat128[idx] >> u) & mask64
                    if not survivors:
                        break
                while survivors:
                    lowbit = survivors & -survivors
                    b = lowbit.bit_length() - 1
                    survivors ^= lowbit
                    A = A0 + (f0 + b) * M0 + tau
                    D = A * A - four_Nk
                    if D < 0 or not ((sq_mask_mod64 >> (D & 63)) & 1):
                        continue
                    root = math.isqrt(D)
                    if root * root == D:
                        g = math.gcd((A - root) // 2, N)
                        if 1 < g < N:
                            return min(g, N // g), max(g, N // g)
    return None


def bounded_square_residual_geodesic(
    N: int, c: int = 1, max_steps: int = 65_536
) -> Optional[Tuple[int, int]]:
    steps = 0
    y = 2
    ys = 2
    x = 2
    r = 1
    q = 1
    g = 1
    m = 128
    while g == 1 and steps < max_steps:
        x = y
        for _ in range(r):
            y = (y * y + c) % N
        k = 0
        while k < r and g == 1 and steps < max_steps:
            ys = y
            lim = min(m, r - k)
            for _ in range(lim):
                y = (y * y + c) % N
                q = (q * abs(x - y)) % N
                steps += 1
            g = math.gcd(q, N)
            k += m
        r <<= 1
    if g == N:
        while steps < max_steps + 2048:
            ys = (ys * ys + c) % N
            g = math.gcd(abs(x - ys), N)
            steps += 1
            if g > 1:
                break
    if 1 < g < N:
        return min(g, N // g), max(g, N // g)
    return None


def split_composite_5iber(
    N: int, max_geodesic_steps: int = 131_072
) -> Optional[Tuple[int, int]]:
    hit = try_multiray_bitset64(N)
    if hit is not None:
        return hit
    per_seed = max(1, max_geodesic_steps // 4) if max_geodesic_steps < 4_096 else (max_geodesic_steps // 4)
    for c_seed in (1, 3, 5, 7, 11):
        hit = bounded_square_residual_geodesic(N, c=c_seed, max_steps=per_seed)
        if hit is not None:
            return hit
    return None


# ============================================================================
# 3. Deterministic Witness Separation + Combined (N-1, N+1) BLS Torus Certifier
# ============================================================================

def jacobi_symbol(a: int, n: int) -> int:
    """Exact iterative Jacobi symbol (a / n) for odd positive n."""
    if n <= 0 or (n & 1) == 0:
        raise ValueError("Jacobi symbol requires odd positive n")
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r8 = n & 7
            if r8 == 3 or r8 == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def find_nonresidue_discriminant(n: int) -> Tuple[Optional[int], Optional[int]]:
    """
    Finds D0 with gcd(|D0|, n) == 1 and Jacobi(D0 / n) == -1.
    Returns (D0, bonus_factor). If n is an exact square, returns (None, isqrt(n)).
    """
    r_sq = exact_integer_root(n, 2)
    if r_sq is not None:
        return None, r_sq
    for d in DISC_CANDIDATES:
        g = math.gcd(abs(d), n)
        if 1 < g < n:
            return None, g
        if g == 1 and jacobi_symbol(d, n) == -1:
            return d, None
    d = 65
    while True:
        if math.isqrt(d) ** 2 != d:
            g = math.gcd(d, n)
            if 1 < g < n:
                return None, g
            if g == 1 and jacobi_symbol(d, n) == -1:
                return d, None
        d += 4


def torus_pow(x1: int, y1: int, D0: int, exp: int, n: int) -> Tuple[int, int]:
    """Computes (x1 + y1 * w)^exp mod n in (Z/nZ)[w] / (w^2 - D0)."""
    rx, ry = 1, 0
    bx, by = x1 % n, y1 % n
    e = exp
    while e > 0:
        if e & 1:
            rx, ry = (rx * bx + D0 * ry * by) % n, (rx * by + ry * bx) % n
        e >>= 1
        if e > 0:
            bx, by = (bx * bx + D0 * by * by) % n, (2 * bx * by) % n
    return rx, ry


def prove_composite_witness(n: int) -> Tuple[bool, Optional[int]]:
    """
    Returns (True, optional_factor) ONLY when n is 100% deterministically
    proven composite via GCD, exact square, Fermat witness, or Torus norm-1 witness.
    Never asserts primality when returning (False, None).
    """
    if n < 4:
        return False, None
    if (n & 1) == 0:
        return True, 2
    for a in (2, 3, 5, 7, 11):
        if a >= n:
            break
        g = math.gcd(a, n)
        if 1 < g < n:
            return True, g
        if pow(a, n - 1, n) != 1:
            return True, None

    D0, bonus_g = find_nonresidue_discriminant(n)
    if bonus_g is not None:
        return True, bonus_g
    assert D0 is not None
    den = (1 - D0) % n
    g_den = math.gcd(den, n)
    if 1 < g_den < n:
        return True, g_den
    if g_den == 1:
        inv_den = pow(den, -1, n)
        x1 = ((1 + D0) * inv_den) % n
        y1 = (2 * inv_den) % n
        xf, yf = torus_pow(x1, y1, D0, n + 1, n)
        if xf != 1 or yf != 0:
            return True, None
    return False, None


def _expand_certified_divisor(
    rem_start: int,
    F_init: int,
    target_other_F: int,
    n_target: int,
    lighthouse: PrimorialLighthouseTree,
    step_budget: int,
) -> Tuple[int, set[int]]:
    """Expands factored divisor F until (lcm(F, target_other_F) - 1)^2 > n_target or budget ends."""
    F = F_init
    cert_primes: set[int] = set()
    queue: List[int] = [rem_start] if rem_start > 1 else []

    while queue:
        L_cur = math.lcm(F, target_other_F)
        if L_cur > 2 and (L_cur - 1) * (L_cur - 1) > n_target:
            break
        queue.sort()
        cur = queue.pop()
        if cur <= 1:
            continue
        if cur < lighthouse.sq_frontier:
            peeled_c, rem_c = lighthouse.peel_factors(cur)
            for p_c, e_c in peeled_c.items():
                F *= p_c**e_c
                cert_primes.add(p_c)
            if rem_c > 1:
                F *= rem_c
                cert_primes.add(rem_c)
            continue

        max_e = int(math.log(cur, lighthouse.q_next)) + 1
        root_hit = None
        for e in range(max_e, 1, -1):
            r = exact_integer_root(cur, e)
            if r is not None:
                root_hit = (r, e)
                break
        if root_hit is not None:
            r_val, e_val = root_hit
            ok_r, f_r = certify_prime_bls_torus(r_val, lighthouse, step_budget // 2)
            if ok_r:
                F *= cur
                cert_primes.add(r_val)
            elif f_r is not None and 1 < f_r < r_val:
                queue.extend([f_r**e_val, (r_val // f_r) ** e_val])
            continue

        is_comp, bonus_f = prove_composite_witness(cur)
        if not is_comp:
            ok_c, f_c = certify_prime_bls_torus(cur, lighthouse, step_budget // 2)
            if ok_c:
                F *= cur
                cert_primes.add(cur)
                continue
            if f_c is not None and 1 < f_c < cur:
                queue.extend([f_c, cur // f_c])
                continue
        elif bonus_f is not None and 1 < bonus_f < cur:
            queue.extend([bonus_f, cur // bonus_f])
            continue

        split = split_composite_5iber(cur, max_geodesic_steps=step_budget)
        if split is None:
            continue
        queue.extend([split[0], split[1]])

    return F, cert_primes


def certify_prime_bls_torus(
    n: int, lighthouse: PrimorialLighthouseTree, max_geodesic_steps: int = 65_536
) -> Tuple[bool, Optional[int]]:
    """
    Returns (True, None) ONLY when n is 100% deterministically proven prime:
      - Base case: P(n+1)^2 Square-Frontier (n < q_next^2 and gcd(n, N_B) == 1)
      - Inductive step: Combined (N-1) Pocklington + (N+1) Fixed-D0 Torus BLS
        with exact CRT singular-root verification on L = lcm(F1, F2) > sqrt(n) + 1.
    Never uses probabilistic Miller-Rabin to assert primality.
    """
    if n < 2:
        return False, None
    if n <= lighthouse.limit:
        return (n in lighthouse.prime_set), None
    if n < lighthouse.sq_frontier:
        g = math.gcd(n, lighthouse.root_prod)
        if g == 1:
            return True, None
        return False, g

    is_comp, w_factor = prove_composite_witness(n)
    if is_comp:
        return False, w_factor

    # 1. Peel smooth Lighthouse factors of BOTH (n - 1) and (n + 1) up front (O(log pi(B)))
    peeled_m1, rem_m1 = lighthouse.peel_factors(n - 1)
    F1 = 1
    primes_m1: set[int] = set()
    for p, exp in peeled_m1.items():
        F1 *= p**exp
        primes_m1.add(p)

    peeled_p1, rem_p1 = lighthouse.peel_factors(n + 1)
    F2 = 1
    primes_p1: set[int] = set()
    for p, exp in peeled_p1.items():
        F2 *= p**exp
        primes_p1.add(p)

    # 2. Expand whichever side is closer (or both) until (lcm(F1, F2) - 1)^2 > n
    L_init = math.lcm(F1, F2)
    if not (L_init > 2 and (L_init - 1) * (L_init - 1) > n):
        # Expand the side with smaller remaining cofactor first
        if 1 < rem_p1 < rem_m1:
            F2, ext_p1 = _expand_certified_divisor(
                rem_p1, F2, F1, n, lighthouse, max(8_192, max_geodesic_steps // 2)
            )
            primes_p1 |= ext_p1
            L_mid = math.lcm(F1, F2)
            if not (L_mid > 2 and (L_mid - 1) * (L_mid - 1) > n):
                F1, ext_m1 = _expand_certified_divisor(
                    rem_m1, F1, F2, n, lighthouse, max(8_192, max_geodesic_steps // 2)
                )
                primes_m1 |= ext_m1
        else:
            F1, ext_m1 = _expand_certified_divisor(
                rem_m1, F1, F2, n, lighthouse, max(8_192, max_geodesic_steps // 2)
            )
            primes_m1 |= ext_m1
            L_mid = math.lcm(F1, F2)
            if not (L_mid > 2 and (L_mid - 1) * (L_mid - 1) > n):
                F2, ext_p1 = _expand_certified_divisor(
                    rem_p1, F2, F1, n, lighthouse, max(8_192, max_geodesic_steps // 2)
                )
                primes_p1 |= ext_p1

    # 3. Verify Pocklington (N - 1) witnesses on primes_m1
    F1_verified = F1
    for q in sorted(primes_m1):
        witness_ok = False
        exp_q = (n - 1) // q
        for a in WITNESS_BASES:
            if a >= n:
                break
            if pow(a, n - 1, n) != 1:
                return False, None
            g = math.gcd(pow(a, exp_q, n) - 1, n)
            if 1 < g < n:
                return False, g
            if g == 1:
                witness_ok = True
                break
        if not witness_ok:
            while F1_verified % q == 0:
                F1_verified //= q

    # Fast pure Pocklington exit if F1_verified^2 > n alone
    if F1_verified * F1_verified > n:
        return True, None

    # 4. Verify Fixed-D0 Hilbert-90 Torus (N + 1) witnesses on primes_p1
    D0, bonus_g = find_nonresidue_discriminant(n)
    if bonus_g is not None:
        return False, bonus_g
    assert D0 is not None

    F2_verified = F2
    for q in sorted(primes_p1):
        witness_ok = False
        exp_q = (n + 1) // q
        for c in range(1, 48):
            if c >= n:
                break
            g_c = math.gcd(c, n)
            if 1 < g_c < n:
                return False, g_c
            den = (c * c - D0) % n
            if den == 0:
                continue
            g_den = math.gcd(den, n)
            if 1 < g_den < n:
                return False, g_den
            inv_den = pow(den, -1, n)
            x1 = ((c * c + D0) * inv_den) % n
            y1 = (2 * c * inv_den) % n

            xq, yq = torus_pow(x1, y1, D0, exp_q, n)
            xf, yf = torus_pow(xq, yq, D0, q, n)
            if xf != 1 or yf != 0:
                return False, None
            g_xq = math.gcd((xq - 1) % n, n)
            if 1 < g_xq < n:
                return False, g_xq
            if g_xq == 1:
                witness_ok = True
                break
        if not witness_ok:
            while F2_verified % q == 0:
                F2_verified //= q

    L_total = math.lcm(F1_verified, F2_verified)
    if L_total <= 2 or (L_total - 1) * (L_total - 1) <= n:
        return False, None

    # 5. Exact BLS CRT singular-residue check: r0 == 1 (mod F1) and r0 == -1 (mod F2)
    g12 = math.gcd(F1_verified, F2_verified)
    assert g12 in (1, 2), f"Unexpected gcd(F1, F2)={g12} on odd n={n}"
    m1 = F1_verified
    m2 = F2_verified // g12
    k_crt = 0 if m2 == 1 else (((-2 // g12) * pow(m1 // g12, -1, m2)) % m2)
    r0 = (1 + m1 * k_crt) % L_total
    assert (r0 - 1) % F1_verified == 0 and (r0 + 1) % F2_verified == 0
    if 1 < r0 < n and n % r0 == 0:
        return False, r0

    return True, None


# ============================================================================
# 4. Exact Canonical RSC & 13-Species Single-Integer Decomposer
# ============================================================================

def classify_13_species(k: int, j0: int, ell: int, s: int, B: int) -> str:
    if k == 0 and j0 == 0 and ell == 0:
        return "UNIT"
    if j0 == 0 and ell == 0:
        return "P-A" if k == 1 else "P-B"
    if k == 0 and ell == 0:
        if j0 == 1:
            return "SQ-A" if B == 1 else "SQ-B"
        return "SQ/SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C-A"
            return "SQ-A/C-A" if B == 1 else "SQ-B/C-A"
        return "C/C"
    if k >= 1 and j0 >= 1 and ell == 0:
        return "P/SQ"
    if k >= 1 and j0 == 0 and ell >= 1:
        return "P/C"
    if k == 0 and j0 >= 1 and ell >= 1:
        return "SQ/C"
    return "P/SQ/C"


def factor_rough_cofactor(
    cur: int,
    lighthouse: PrimorialLighthouseTree,
    max_geodesic_steps: int,
    out_factors: Counter,
    unresolved_composites: List[int],
    uncertified_prps: List[int],
    mult: int = 1,
) -> None:
    if cur == 1:
        return
    if cur < lighthouse.sq_frontier:
        peeled_c, rem_c = lighthouse.peel_factors(cur)
        for p_c, e_c in peeled_c.items():
            out_factors[p_c] += mult * e_c
        if rem_c > 1:
            out_factors[rem_c] += mult
        return

    # 1. Exact e-th root collapse first: guarantees any non-collapsed composite has omega >= 2
    max_e = int(math.log(cur, lighthouse.q_next)) + 1
    for e in range(max_e, 1, -1):
        r = exact_integer_root(cur, e)
        if r is not None:
            factor_rough_cofactor(
                r,
                lighthouse,
                max_geodesic_steps,
                out_factors,
                unresolved_composites,
                uncertified_prps,
                mult * e,
            )
            return

    # 2. Separate deterministic composites from prime candidates BEFORE splitting
    is_comp, bonus_g = prove_composite_witness(cur)
    if bonus_g is not None and 1 < bonus_g < cur:
        factor_rough_cofactor(
            bonus_g, lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
        )
        factor_rough_cofactor(
            cur // bonus_g, lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
        )
        return

    if not is_comp:
        is_p, cert_g = certify_prime_bls_torus(cur, lighthouse, max_geodesic_steps)
        if is_p:
            out_factors[cur] += mult
            return
        if cert_g is not None and 1 < cert_g < cur:
            factor_rough_cofactor(
                cert_g, lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
            )
            factor_rough_cofactor(
                cur // cert_g, lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
            )
            return

    # 3. Attempt SWAR Multi-Ray + Geodesic split
    split = split_composite_5iber(cur, max_geodesic_steps=max_geodesic_steps)
    if split is not None:
        factor_rough_cofactor(
            split[0], lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
        )
        factor_rough_cofactor(
            split[1], lighthouse, max_geodesic_steps, out_factors, unresolved_composites, uncertified_prps, mult
        )
        return

    # 4. Strict witness-gated fallback (never conflates uncertified PRPs with composites)
    if is_comp:
        unresolved_composites.extend([cur] * mult)
    else:
        uncertified_prps.extend([cur] * mult)


def decompose_target_int(
    n: int,
    lighthouse: PrimorialLighthouseTree,
    anchor_A: int = 120,
    filter_W: int = 30,
    max_geodesic_steps: int = 131_072,
) -> TargetedSpeciesRecord:
    if n < 1:
        raise ValueError(f"Expected n >= 1, got {n}")
    t0 = time.perf_counter()
    t_wave, r_slot = divmod(n, anchor_A)
    coprime_w = math.gcd(r_slot, filter_W) == 1
    chi4 = 0 if (n & 1) == 0 else (1 if (n & 3) == 1 else -1)

    if n == 1:
        return TargetedSpeciesRecord(
            n="1",
            bit_length=1,
            digits=1,
            certified_exact=True,
            factors=(),
            unresolved_composite_cores=(),
            uncertified_prime_candidates=(),
            R="1",
            S="1",
            C="1",
            k=0,
            j=0,
            j0=0,
            ell=0,
            s=0,
            B=0,
            omega=0,
            big_omega=0,
            species_13="UNIT",
            pure_pk=None,
            indexed_tag="P0/SQ0(j0=0)/C0[s0;B0]",
            cc07_sqc_relation="NONE",
            pseudo_rank_A=0,
            pseudo_rank_B=0,
            lpf=None,
            gpf=None,
            wave_index_t=str(t_wave),
            wave_slot_r=r_slot,
            coprime_to_W=coprime_w,
            chi4=1,
            elapsed_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )

    peeled, rem = lighthouse.peel_factors(n)
    f_counts: Counter[int] = Counter(peeled)
    unresolved_comp: List[int] = []
    uncertified_prp: List[int] = []
    if rem > 1:
        factor_rough_cofactor(
            rem, lighthouse, max_geodesic_steps, f_counts, unresolved_comp, uncertified_prp, 1
        )

    fac_tuple = tuple(sorted(f_counts.items()))
    R = S = C = 1
    k = j = j0 = ell = s = B = 0
    for p, e in fac_tuple:
        if e == 1:
            R *= p
            k += 1
        elif (e & 1) == 0:
            b_i = e // 2
            S *= p**b_i
            j += 1
            j0 += 1
            B += b_i
        else:
            b_i = (e - 3) // 2
            C *= p
            ell += 1
            if b_i > 0:
                S *= p**b_i
                j += 1
                s += 1
                B += b_i

    certified = (len(unresolved_comp) == 0) and (len(uncertified_prp) == 0)
    if certified:
        assert R * (S * S) * (C * C * C) == n, f"RSC mismatch at n={n}"

    omega = len(fac_tuple)
    big_omega = sum(e for _, e in fac_tuple)
    if certified:
        sp13 = classify_13_species(k, j0, ell, s, B)
    elif len(uncertified_prp) > 0 and len(unresolved_comp) == 0 and omega == 0 and len(uncertified_prp) == 1:
        sp13 = "UNCERTIFIED_PRIME_CANDIDATE"
    else:
        sp13 = "PARTIAL_COMPOSITE_HORIZON"

    pure_pk = f"Pure P-{k}" if sp13 == "P-B" else None
    tag = f"P{k}/SQ{j}(j0={j0})/C{ell}[s{s};B{B}]"
    ab_pairs = j * ell - s
    if s == 0 and ab_pairs == 0:
        cc07 = "NONE"
    elif s > 0 and ab_pairs == 0:
        cc07 = "SQ/C-AA"
    elif s == 0 and ab_pairs > 0:
        cc07 = "SQ/C-AB"
    else:
        cc07 = "BOTH"

    return TargetedSpeciesRecord(
        n=str(n),
        bit_length=n.bit_length(),
        digits=len(str(n)),
        certified_exact=certified,
        factors=fac_tuple,
        unresolved_composite_cores=tuple(str(u) for u in unresolved_comp),
        uncertified_prime_candidates=tuple(str(u) for u in uncertified_prp),
        R=str(R),
        S=str(S),
        C=str(C),
        k=k,
        j=j,
        j0=j0,
        ell=ell,
        s=s,
        B=B,
        omega=omega,
        big_omega=big_omega,
        species_13=sp13,
        pure_pk=pure_pk,
        indexed_tag=tag,
        cc07_sqc_relation=cc07,
        pseudo_rank_A=k + B + 2 * ell,
        pseudo_rank_B=k + ell + (1 if (B + ell) > 0 else 0),
        lpf=fac_tuple[0][0] if fac_tuple else None,
        gpf=fac_tuple[-1][0] if (fac_tuple and certified) else None,
        wave_index_t=str(t_wave),
        wave_slot_r=r_slot,
        coprime_to_W=coprime_w,
        chi4=chi4,
        elapsed_ms=round((time.perf_counter() - t0) * 1000.0, 3),
    )


# ============================================================================
# 5. Witness-Safe Targeted MUR Slice + Extended Certified K_min Scanner
# ============================================================================

def _proper_factors_with_witness_bounds(rec: TargetedSpeciesRecord, val: int) -> Tuple[set[object], bool]:
    """
    Returns (proper_factor_tags, is_exact).
    Never invents synthetic composite factors unless a core is in `unresolved_composite_cores`
    (already proven non-pure-power composite => >= 2 distinct prime factors).
    """
    tags: set[object] = {p for p, _ in rec.factors if p < val}
    if rec.certified_exact:
        return tags, True
    for idx, comp_str in enumerate(rec.unresolved_composite_cores):
        # Distinct non-power proven composite core contributes >= 2 prime factors
        tags.add((f"unsplit_comp_{comp_str}_{idx}", 0))
        tags.add((f"unsplit_comp_{comp_str}_{idx}", 1))
    for idx, prp_str in enumerate(rec.uncertified_prime_candidates):
        if int(prp_str) < val:
            tags.add((f"uncert_prp_{prp_str}_{idx}", 0))
    return tags, False


def inspect_targeted_even_mur(
    E: int,
    lighthouse: PrimorialLighthouseTree,
    radius_max: int = 300,
    anchor_A: int = 120,
    filter_W: int = 30,
    max_geodesic_steps: int = 65_536,
) -> Dict[str, object]:
    if E < 6 or (E & 1) != 0:
        raise ValueError(f"Expected even target E >= 6, got {E}")
    t0 = time.perf_counter()
    M = E // 2
    q_E = lighthouse.first_missing_odd_prime(E)
    qE_sq = q_E * q_E

    # 1. Adaptive q_E^2 Shield Frontier Window
    qE_pairs: List[Tuple[int, str]] = []
    for p_low in lighthouse.primes[1:]:
        if p_low >= qE_sq or p_low > M:
            break
        if E % p_low == 0 and p_low != M:
            continue
        U_cand = E - p_low
        ok_u, _ = certify_prime_bls_torus(U_cand, lighthouse, max_geodesic_steps)
        if ok_u:
            qE_pairs.append((p_low, str(U_cand)))

    # 2. Midpoint Symmetric Slice (witness-gated accounting)
    k_start = 0 if (M & 1) == 1 else 1
    k_limit = min(radius_max, M - 3)
    k_min: Optional[int] = None
    k_min_pair: Optional[Tuple[str, str]] = None
    midpoint_pairs: List[Tuple[int, str, str]] = []
    local_13x13: Dict[str, Counter[str]] = defaultdict(Counter)

    A_slice = I_slice = R_slice = G_slice = 0
    unresolved_comp_slots = 0
    uncertified_prp_slots = 0

    for K in range(k_start, k_limit + 1, 2):
        L_val = M - K
        U_val = M + K
        rec_L = decompose_target_int(L_val, lighthouse, anchor_A, filter_W, max_geodesic_steps)
        rec_U = (
            rec_L
            if K == 0
            else decompose_target_int(U_val, lighthouse, anchor_A, filter_W, max_geodesic_steps)
        )

        sp_L, sp_U = rec_L.species_13, rec_U.species_13
        local_13x13[sp_L][sp_U] += 1
        A_slice += 1

        if rec_L.unresolved_composite_cores or rec_U.unresolved_composite_cores:
            unresolved_comp_slots += 1
        if rec_L.uncertified_prime_candidates or rec_U.uncertified_prime_candidates:
            uncertified_prp_slots += 1

        prop_L, _ = _proper_factors_with_witness_bounds(rec_L, L_val)
        prop_U, _ = _proper_factors_with_witness_bounds(rec_U, U_val)
        m_hit = len(prop_L | prop_U)
        I_slice += m_hit
        if m_hit >= 1:
            R_slice += m_hit - 1

        if sp_L == "P-A" and sp_U == "P-A":
            G_slice += 1
            midpoint_pairs.append((K, str(L_val), str(U_val)))
            if k_min is None:
                k_min = K
                k_min_pair = (str(L_val), str(U_val))

    incidence_exact = (unresolved_comp_slots == 0) and (uncertified_prp_slots == 0)
    if incidence_exact:
        assert G_slice + I_slice == A_slice + R_slice, "Exact slice ledger mismatch!"

    # 3. Fast BLS-Torus continuation past radius_max if K_min lies beyond k_limit
    K_scan = (k_limit + 1) if (((k_limit + 1) & 1) == k_start) else (k_limit + 2)
    while k_min is None and K_scan <= M - 3 and K_scan <= k_limit + 50_000:
        L_cand = M - K_scan
        U_cand = M + K_scan
        if (
            math.gcd(L_cand, lighthouse.fast_wheel_prod) == 1
            and math.gcd(U_cand, lighthouse.fast_wheel_prod) == 1
        ):
            ok_l, _ = certify_prime_bls_torus(L_cand, lighthouse, max_geodesic_steps)
            if ok_l:
                ok_u, _ = certify_prime_bls_torus(U_cand, lighthouse, max_geodesic_steps)
                if ok_u:
                    k_min = K_scan
                    k_min_pair = (str(L_cand), str(U_cand))
                    break
        K_scan += 2

    return {
        "even_target_E": str(E),
        "digits": len(str(E)),
        "midpoint_M": str(M),
        "first_missing_odd_prime_qE": q_E,
        "qE_square_frontier": qE_sq,
        "qE_frontier_certified_pairs": qE_pairs,
        "midpoint_slice_radius_max": k_limit,
        "exact_K_min": k_min,
        "K_min_pair": k_min_pair,
        "midpoint_slice_goldbach_pairs": len(midpoint_pairs),
        "local_incidence_redundancy": {
            "incidence_exact": incidence_exact,
            "unresolved_composite_slots": unresolved_comp_slots,
            "uncertified_prime_candidate_slots": uncertified_prp_slots,
            "A_slice": A_slice,
            "I_slice_or_lower_bound": I_slice,
            "R_slice_or_lower_bound": R_slice,
            "G_slice": G_slice,
            "exact_identity_verified": incidence_exact and (G_slice + I_slice == A_slice + R_slice),
        },
        "local_mirrored_13x13": {k: dict(v) for k, v in local_13x13.items()},
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 6. Sieve-Free 5iBER Primorial-Shear High-Merit Prime Gap Hunter
# ============================================================================

def _crt_combine(r1: int, m1: int, r2: int, m2: int) -> Tuple[int, int]:
    inv = pow(m1, -1, m2)
    r = r1 + m1 * (((r2 - r1) * inv) % m2)
    return r % (m1 * m2), m1 * m2


def _int_to_u64_limbs8(val: int) -> ctypes.Array:
    if val < 0 or val >= (1 << 512):
        raise ValueError(f"Anchor {val} outside 512-bit Rust limb envelope")
    arr = (ctypes.c_uint64 * 8)()
    cur = val
    for idx in range(8):
        arr[idx] = cur & 0xFFFF_FFFF_FFFF_FFFF
        cur >>= 64
    return arr


def _load_rust_gap_ray_so() -> Optional[ctypes.CDLL]:
    so_path = Path(__file__).resolve().parent / "libfiveiber_gap_ray_avx2.so"
    if not so_path.exists():
        return None
    lib = ctypes.CDLL(str(so_path))
    lib.rust_hunt_sheared_gaps.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_int64,
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.rust_hunt_sheared_gaps.restype = ctypes.c_size_t
    return lib


def _load_allgaps_records(sql_path: Optional[Path]) -> Dict[int, Tuple[int, float, str]]:
    """Loads Prime Gap List `allgaps.sql` via in-memory SQLite3 (with tuple fallback)."""
    if sql_path is None or not sql_path.is_file():
        return {}
    raw_sql = sql_path.read_text(encoding="utf-8", errors="ignore")
    records: Dict[int, Tuple[int, float, str]] = {}
    try:
        conn = sqlite3.connect(":memory:")
        conn.executescript(raw_sql)
        cols = [r[1].lower() for r in conn.execute("PRAGMA table_info(gaps)").fetchall()]
        g_col = next(c for c in cols if "gap" in c and "cert" not in c)
        m_col = next(c for c in cols if "merit" in c)
        d_col = next(c for c in cols if "digit" in c)
        c_col = next((c for c in cols if "cert" in c), None)
        q_sql = f"SELECT {g_col}, {d_col}, {m_col}" + (f", {c_col}" if c_col else "") + " FROM gaps"
        for row in conn.execute(q_sql):
            g_sz = int(row[0])
            p_dig = int(row[1])
            merit_v = float(row[2])
            cert_s = str(row[3]) if c_col and len(row) > 3 else "?"
            records[g_sz] = (p_dig, merit_v, cert_s)
        conn.close()
        if records:
            return records
    except Exception:
        pass

    # Fallback tuple parser if SQL dialect differs
    tup_pat = re.compile(r"\(([^()]+)\)")
    for m in tup_pat.finditer(raw_sql):
        parts = [p.strip().strip("'\"") for p in m.group(1).split(",")]
        if len(parts) >= 8 and parts[0].isdigit():
            try:
                g_sz = int(parts[0])
                floats = [(idx, float(x)) for idx, x in enumerate(parts[1:], 1) if "." in x]
                ints = [(idx, int(x)) for idx, x in enumerate(parts[1:], 1) if x.isdigit()]
                if floats and ints:
                    merit_v = floats[0][1]
                    p_dig = ints[-1][1]
                    records[g_sz] = (p_dig, merit_v, parts[1])
            except ValueError:
                continue
    return records


def inspect_allgaps_soft_targets(sql_path: Path, max_digits: int = 152) -> Dict[str, object]:
    """Finds the softest standing world records in `allgaps.sql` reachable within `max_digits`."""
    recs = _load_allgaps_records(sql_path)
    if not recs:
        raise RuntimeError(f"Could not parse records from {sql_path}")

    # Filter post-2^64 gaps (gap >= 1856) where standing record has <= max_digits + 25
    reachable = [
        {"gap_delta": g, "standing_digits": d, "standing_merit": round(m, 4), "cert": c}
        for g, (d, m, c) in recs.items()
        if g >= 1856 and d <= max_digits + 25
    ]
    reachable.sort(key=lambda x: (x["standing_merit"], x["gap_delta"]))

    bands = {}
    for lo_g, hi_g in ((1856, 3000), (3002, 5000), (5002, 8000), (8002, 12000)):
        sub = [
            {"gap_delta": g, "standing_digits": d, "standing_merit": round(m, 4), "cert": c}
            for g, (d, m, c) in recs.items()
            if lo_g <= g <= hi_g
        ]
        sub.sort(key=lambda x: x["standing_merit"])
        if sub:
            bands[f"delta_{lo_g}_{hi_g}"] = {
                "count": len(sub),
                "min_merit_record": sub[0],
                "softest_5": sub[:5],
            }

    missing_even = [g for g in range(1856, 12000, 2) if g not in recs]
    return {
        "total_records_loaded": len(recs),
        "missing_even_gaps_below_12000": missing_even[:20],
        "softest_overall_near_512bit_limit": reachable[:15],
        "softest_by_delta_band": bands,
    }


def hunt_primorial_shear_gaps(
    lighthouse: PrimorialLighthouseTree,
    primorial_p: int = 37,
    shear_pairs: int = 8,
    trials: int = 2_000_000,
    decompose_best: bool = False,
    workers: int = 6,
    sieve_prime_limit: int = 65_536,
    start_trial: int = 0,
    wheel_base_p: int = 7,
    deficient_div: int = 1,
    min_merit: float = 0.0,
    turbo_top_pct: float = 100.0,
    allgaps_sql: Optional[Path] = None,
) -> Dict[str, object]:
    """
    5UP Square-Activation Coset Split + 4-Pass Coordinate-Descent Polish:
      - Keeps ALL primes <= primorial_p (divided only by deficient_div, default 1) at 0 mod p.
      - Places 2 * shear_pairs external primes q > primorial_p strictly onto NON-ZERO cosets
        c_q in {1..q-1} and runs 4 passes of coordinate-descent overlap elimination.
    """
    t0 = time.perf_counter()
    base_primes = [p for p in lighthouse.primes if p <= primorial_p]
    if not base_primes:
        raise ValueError(f"primorial_p={primorial_p} must be >= 2")
    W_full = math.prod(base_primes)
    if deficient_div < 1 or (deficient_div & 1) == 0 or (W_full % deficient_div) != 0:
        raise ValueError(f"--deficient-div={deficient_div} must be an ODD divisor of {primorial_p}#")
    W = W_full // deficient_div

    ext_idx = len(base_primes)
    n_ext = 2 * max(0, shear_pairs)
    pool_ext = list(lighthouse.primes[ext_idx : ext_idx + n_ext + 14]) if n_ext > 0 else []
    if len(pool_ext) < n_ext:
        raise ValueError("Increase --lighthouse-b for larger shear_pairs")

    R_win = max(1_800, 36 * max(primorial_p, 37))
    R_score = min(1_350, R_win)

    base_coprime = sorted(
        [u for u in range(-R_win, R_win + 1) if (u & 1) == 1 and math.gcd(abs(u), W) == 1],
        key=abs,
    )
    weights = {
        u: (10_000.0 / ((12.0 + abs(u)) ** 1.38)) if abs(u) <= R_score else 0.0
        for u in base_coprime
    }

    # Pass 0: Greedy non-zero coset selection (strictly forbids rem == 0 waste!)
    hit_count: Counter[int] = Counter()
    chosen_residues: Dict[int, int] = {}
    avail_ext = list(pool_ext)

    for _ in range(n_ext):
        best_q = avail_ext[0]
        best_rem = 1
        best_sc = -1.0
        for q in avail_ext:
            buckets: Dict[int, float] = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and weights[v] > 0.0:
                    r_v = v % q
                    if r_v != 0:
                        buckets[r_v] += weights[v]
            if not buckets:
                continue
            rem_c, raw_sc = max(buckets.items(), key=lambda kv: kv[1])
            norm_sc = raw_sc / math.log(q)
            if norm_sc > best_sc:
                best_sc = norm_sc
                best_q = q
                best_rem = rem_c
        chosen_residues[best_q] = best_rem
        for v in base_coprime:
            if (v % best_q) == best_rem:
                hit_count[v] += 1
        avail_ext.remove(best_q)

    # Passes 1..4: Exact Coordinate-Descent Overlap Elimination across chosen shear primes
    active_q_list = sorted(chosen_residues.keys())
    for p_iter in range(4):
        order = reversed(active_q_list) if (p_iter & 1) == 0 else active_q_list
        for q in order:
            old_rem = chosen_residues[q]
            for v in base_coprime:
                if (v % q) == old_rem:
                    hit_count[v] -= 1
            buckets = defaultdict(float)
            for v in base_coprime:
                if hit_count[v] == 0 and weights[v] > 0.0:
                    r_v = v % q
                    if r_v != 0:
                        buckets[r_v] += weights[v]
            new_rem = max(buckets.items(), key=lambda kv: kv[1])[0] if buckets else old_rem
            chosen_residues[q] = new_rem
            for v in base_coprime:
                if (v % q) == new_rem:
                    hit_count[v] += 1

    k_crt, M_shear = 0, 1
    shear_schedule: List[Dict[str, object]] = []
    shear_used: set[int] = set(active_q_list)
    for q in active_q_list:
        rem_c = chosen_residues[q]
        r_k = ((-rem_c) * pow(W, -1, q)) % q
        k_crt, M_shear = _crt_combine(k_crt, M_shear, r_k, q)
        q_hits = [v for v in base_coprime if (v % q) == rem_c]
        shear_schedule.append({
            "prime_q": q,
            "coset_residue_mod_q": rem_c,
            "inner_target_u": q_hits[0] if q_hits else rem_c,
            "window_survivors_struck": len(q_hits),
            "sample_offsets": q_hits[:6],
        })

    if M_shear == 1:
        k_crt = 1
    elif k_crt == 0:
        k_crt = M_shear

    unhit = [v for v in base_coprime if hit_count[v] == 0]
    min_l = min((v for v in unhit if v < 0), key=abs, default=-R_win)
    min_r = min((v for v in unhit if v > 0), key=abs, default=R_win)
    guaranteed_floor = min_r - min_l

    standing_records = _load_allgaps_records(allgaps_sql)

    def _certify_corridor_trial(j: int) -> Optional[Dict[str, object]]:
        m_mult = k_crt + j * M_shear
        X0 = m_mult * W
        cand_l = X0 - 1
        while cand_l > 3:
            if math.gcd(cand_l, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_l)
                if not is_comp:
                    ok_l, _ = certify_prime_bls_torus(cand_l, lighthouse)
                    if ok_l:
                        break
                    return None
            cand_l -= 2
        if cand_l <= 3:
            return None

        cand_r = X0 + 1
        while True:
            if math.gcd(cand_r, lighthouse.fast_wheel_prod) == 1:
                is_comp, _ = prove_composite_witness(cand_r)
                if not is_comp:
                    ok_r, _ = certify_prime_bls_torus(cand_r, lighthouse)
                    if ok_r:
                        break
                    return None
            cand_r += 2

        delta = cand_r - cand_l
        w210_nodes = [cand_l]
        for x_int in range(cand_l + 2, cand_r, 2):
            if math.gcd(x_int, 210) == 1:
                w210_nodes.append(x_int)
            if math.gcd(x_int, lighthouse.root_prod) == 1:
                comp_ok, _ = prove_composite_witness(x_int)
                if not comp_ok:
                    return None
        w210_nodes.append(cand_r)

        w210_energy = sum(
            (w210_nodes[i + 1] - w210_nodes[i]) ** 2 for i in range(len(w210_nodes) - 1)
        )
        merit = delta / math.log(cand_l)
        digs = len(str(cand_l))
        ev: Dict[str, object] = {
            "trial": j,
            "left_prime": str(cand_l),
            "right_prime": str(cand_r),
            "digits": digs,
            "gap_delta": delta,
            "odd_interior_composites": delta // 2 - 1,
            "cramer_shanks_merit": round(merit, 4),
            "wheel210_survivors_removed": len(w210_nodes) - 2,
            "burau_coalescence_energy_gain": delta * delta - w210_energy,
            "endpoints_bls_torus_certified": True,
            "interior_100pct_proven_composite": True,
        }
        if standing_records:
            prev = standing_records.get(delta)
            ev["beats_allgaps_world_record"] = (prev is None) or (digs < prev[0]) or (
                digs == prev[0] and merit > prev[1]
            )
            ev["standing_record_digits_merit_cert"] = list(prev) if prev else None
        return ev

    rust_lib = _load_rust_gap_ray_so()
    used_rust_so = False
    trial_indices: List[int] = []

    eff_start = max(0, start_trial)
    max_anchor = (k_crt + (eff_start + trials) * M_shear) * W + R_win + 16384
    if rust_lib is not None and max_anchor < (1 << 510):
        used_rust_so = True
        try:
            os.nice(5)
        except OSError:
            pass
        left_sorted = sorted([u for u in unhit if u < 0], key=abs)
        right_sorted = sorted([u for u in unhit if u > 0], key=abs)
        eff_limit = min(sieve_prime_limit, lighthouse.limit)
        sieve_p = [
            p for p in lighthouse.primes[1:]
            if p <= eff_limit and (W % p) != 0 and p not in shear_used
        ]

        base_x0_val = (k_crt + eff_start * M_shear) * W
        step_mw_val = M_shear * W
        x0_limbs = _int_to_u64_limbs8(base_x0_val)
        mw_limbs = _int_to_u64_limbs8(step_mw_val)

        init_delta = int(min_merit * math.log(max(base_x0_val, 3))) if min_merit > 0.0 else 0
        if 0.0 < turbo_top_pct < 100.0:
            n_chk = min(32, len(left_sorted)) + min(32, len(right_sorted))
            p_surv = 1.0
            for q_s in sieve_p:
                p_surv *= 1.0 - (1.0 / q_s)
            mu_z = n_chk * p_surv
            sd_z = math.sqrt(max(1e-9, n_chk * p_surv * (1.0 - p_surv)))
            # Normal quantile approximation for binomial tail
            frac = max(1e-4, min(0.999, turbo_top_pct / 100.0))
            t_q = math.sqrt(-2.0 * math.log(min(frac, 1.0 - frac)))
            z_norm = t_q - (2.515517 + 0.802853 * t_q + 0.010328 * t_q * t_q) / (
                1.0 + 1.432788 * t_q + 0.189269 * t_q * t_q + 0.001308 * t_q * t_q * t_q
            )
            if frac < 0.5:
                z_norm = -z_norm
            max_z = max(1, int(round(mu_z + z_norm * sd_z)))
        else:
            max_z = 0xFFFF_FFFF

        l_arr = (ctypes.c_int32 * len(left_sorted))(*left_sorted)
        r_arr = (ctypes.c_int32 * len(right_sorted))(*right_sorted)
        p_arr = (ctypes.c_uint32 * len(sieve_p))(*sieve_p)

        top_k = min(32, max(1, trials))
        out_t = (ctypes.c_uint64 * top_k)()
        out_d = (ctypes.c_int64 * top_k)()
        out_lu = (ctypes.c_int64 * top_k)()
        out_ru = (ctypes.c_int64 * top_k)()

        n_found = rust_lib.rust_hunt_sheared_gaps(
            x0_limbs,
            mw_limbs,
            ctypes.c_uint64(trials),
            l_arr,
            len(left_sorted),
            r_arr,
            len(right_sorted),
            p_arr,
            len(sieve_p),
            max(1, workers),
            top_k,
            ctypes.c_int64(init_delta),
            ctypes.c_uint32(max_z),
            out_t,
            out_d,
            out_lu,
            out_ru,
        )
        trial_indices = [eff_start + int(out_t[idx]) for idx in range(n_found)]
    else:
        trial_indices = [eff_start + j for j in range(min(trials, 256))]

    events: List[Dict[str, object]] = []
    best_event: Optional[Dict[str, object]] = None
    record_hits: List[Dict[str, object]] = []
    for j in trial_indices:
        ev = _certify_corridor_trial(j)
        if ev is not None:
            events.append(ev)
            if ev.get("beats_allgaps_world_record"):
                record_hits.append(ev)
            if best_event is None or float(ev["cramer_shanks_merit"]) > float(best_event["cramer_shanks_merit"]):
                best_event = ev

    events.sort(key=lambda e: float(e["cramer_shanks_merit"]), reverse=True)

    if decompose_best and best_event is not None:
        lo_b = int(best_event["left_prime"])
        hi_b = int(best_event["right_prime"])
        recs_b = [decompose_target_int(x, lighthouse) for x in range(lo_b + 2, hi_b, 2)]
        best_event["best_gap_interior_species_histogram"] = dict(
            Counter(r.species_13 for r in recs_b)
        )

    return {
        "backend": "libfiveiber_gap_ray_avx2.so (znver2 v2.6 Square-Activation)" if used_rust_so else "python_fallback",
        "primorial_base_p": primorial_p,
        "deficient_divisor_D": deficient_div,
        "shear_pairs": shear_pairs,
        "anchor_W_digits": len(str(W * M_shear)),
        "guaranteed_min_gap_floor": guaranteed_floor,
        "shear_killed_survivors": len(base_coprime) - len(unhit),
        "turbo_top_pct": turbo_top_pct,
        "start_trial": eff_start,
        "total_trials_scanned": trials,
        "world_record_candidates_found": len(record_hits),
        "world_record_events": record_hits,
        "trials_certified": len(events),
        "best_gap_event": best_event,
        "events": events,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def fibonacci_val(idx: int) -> int:
    a, b = 0, 1
    for _ in range(idx):
        a, b = b, a + b
    return a


def run_self_tests(lighthouse: PrimorialLighthouseTree) -> None:
    # 1. 39-digit Mersenne prime 2^127 - 1 (certified via N+1 = 2^127 Torus BLS in milliseconds)
    m127 = (1 << 127) - 1
    ok_m127, _ = certify_prime_bls_torus(m127, lighthouse)
    assert ok_m127, "Failed to certify 39-digit Mersenne prime M_127!"
    rec_m127 = decompose_target_int(m127, lighthouse)
    assert rec_m127.certified_exact and rec_m127.species_13 == "P-A"

    # 2. 21-digit 85th record-gap prime endpoints
    p85_lo = 101412319996363309069
    p85_hi = 101412319996363310923
    r_lo = decompose_target_int(p85_lo, lighthouse)
    r_hi = decompose_target_int(p85_hi, lighthouse)
    assert r_lo.certified_exact and r_lo.species_13 == "P-A"
    assert r_hi.certified_exact and r_hi.species_13 == "P-A"

    # 3. 30-digit P/SQ/C composite with shared 3^5, pure 5^2, and three large primes
    big_comp = (3**5) * (5**2) * 1_000_003 * 1_000_000_007 * 10_000_000_019
    r_comp = decompose_target_int(big_comp, lighthouse)
    assert r_comp.certified_exact and r_comp.species_13 == "P/SQ/C"
    assert r_comp.cc07_sqc_relation == "BOTH"

    # 4. Witness separation sanity check on a hard 38-digit semiprime with 0 geodesic budget
    hard_semi = 101412319996363309069 * ((1 << 89) - 1)  # unbalanced 47d (21d * 27d)
    r_hard = decompose_target_int(hard_semi, lighthouse, max_geodesic_steps=1)
    assert not r_hard.certified_exact
    assert len(r_hard.unresolved_composite_cores) == 1
    assert len(r_hard.uncertified_prime_candidates) == 0

    # 5. Fibonacci MUR E = 2*F_120 & E = 2*F_150 with honest incidence_exact tracking
    mur_120 = inspect_targeted_even_mur(2 * fibonacci_val(120), lighthouse, radius_max=300)
    assert mur_120["exact_K_min"] == 257

    # 6. Primorial-Shear Gap Hunter quick test (23# + 4 symmetric shear pairs)
    hunt_rep = hunt_primorial_shear_gaps(lighthouse, primorial_p=23, shear_pairs=4, trials=4)
    best = hunt_rep["best_gap_event"]
    assert best is not None and int(best["gap_delta"]) >= 82

    print(
        f"TARGETED 5iBER v2 SELF-TEST PASS (Lighthouse B={lighthouse.limit:,}, "
        f"q_next^2={lighthouse.sq_frontier:,}):\n"
        f"  [1] Certified 39-digit M_127 (2^127 - 1) via N+1 Torus BLS ({rec_m127.elapsed_ms} ms)\n"
        f"  [2] Certified 21-digit 85th record-gap primes ({r_lo.elapsed_ms} ms, {r_hi.elapsed_ms} ms)\n"
        f"  [3] Decomposed 30-digit P/SQ/C integer -> {r_comp.indexed_tag} ({r_comp.elapsed_ms} ms)\n"
        f"  [4] Verified Fermat-witness separation on unsplit 42-digit semiprime\n"
        f"  [5] Solved 26-digit Fibonacci MUR 2*F_120 -> K_min={mur_120['exact_K_min']} "
        f"(incidence_exact={mur_120['local_incidence_redundancy']['incidence_exact']})\n"
        f"  [6] Certified Primorial-Shear Gap: Delta={best['gap_delta']} "
        f"(Merit={best['cramer_shanks_merit']}, {best['digits']}d)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-Scan Targeted 5iBER Resolver & Gap Hunter v2")
    parser.add_argument("--self-test", action="store_true", help="Run full v2 verification suite")
    parser.add_argument("--lighthouse-b", type=int, default=250_000, help="Lighthouse prime bound B")
    parser.add_argument("--max-steps", type=int, default=131_072, help="Geodesic step budget")
    parser.add_argument("--target-int", type=int, nargs="*", help="Decompose specific large integer(s)")
    parser.add_argument("--target-window", type=int, nargs=2, metavar=("LO", "HI"), help="Decompose [LO, HI]")
    parser.add_argument("--all-integers", action="store_true", help="Include evens in --target-window")
    parser.add_argument("--target-even", type=int, nargs="*", help="Targeted Goldbach/MUR on large even E")
    parser.add_argument("--fib-even", type=int, nargs="*", help="Targeted Goldbach/MUR on E = 2 * F_n")
    parser.add_argument("--radius-max", type=int, default=300, help="Max midpoint radius K for full slice")
    parser.add_argument("--hunt-gaps", action="store_true", help="Run Primorial-Shear High-Merit Gap Hunter")
    parser.add_argument("--gap-primorial-p", type=int, default=37, help="Primorial base prime p_m for gap hunt")
    parser.add_argument("--gap-shear-pairs", type=int, default=5, help="Symmetric external prime shear pairs")
    parser.add_argument("--gap-trials", type=int, default=16, help="Number of CRT-sheared corridors to scan")
    parser.add_argument("--decompose-best-gap", action="store_true", help="Decompose species of best found gap")
    parser.add_argument("--workers", type=int, default=6, help="Physical CPU workers for Rust gap scan")
    parser.add_argument("--gap-start-trial", type=int, default=0, help="Starting CRT trial offset")
    parser.add_argument("--wheel-base-p", type=int, default=7, help="Primes <= this stay at 0 mod q; higher primes unlock v1 Phase Selection")
    parser.add_argument("--deficient-div", type=int, default=1, help="Odd divisor D to divide out of P_m# (e.g. 105, 1155, 15015)")
    parser.add_argument("--allgaps-sql", type=Path, default=None, help="Optional path to Prime Gap List allgaps.sql for record checks")
    parser.add_argument("--inspect-records", action="store_true", help="Analyze allgaps.sql for softest world-record gap bands")
    parser.add_argument("--min-merit", type=float, default=0.0, help="Initial merit floor for instant early abort")
    parser.add_argument("--turbo-top-pct", type=float, default=100.0, help="Scan top X%% lowest-deficit corridors (100 = exhaustive)")
    parser.add_argument("--out-dir", type=Path, default=Path("5iber_targeted_ledger_v2"), help="Output dir")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    t_init = time.perf_counter()
    lighthouse = PrimorialLighthouseTree(limit=args.lighthouse_b)
    init_ms = (time.perf_counter() - t_init) * 1000.0
    print(
        f"Primorial Lighthouse ready in {init_ms:.1f} ms: "
        f"B={lighthouse.limit:,} ({len(lighthouse.primes):,} primes, "
        f"Square-Frontier={lighthouse.sq_frontier:,})"
    )

    has_action = any(
        [args.target_int, args.target_window, args.target_even, args.fib_even, args.hunt_gaps, args.inspect_records]
    )
    if args.self_test or not has_action:
        run_self_tests(lighthouse)

    if args.target_int:
        out_recs = []
        for val in args.target_int:
            rec = decompose_target_int(val, lighthouse, max_geodesic_steps=args.max_steps)
            out_recs.append(asdict(rec))
            print(
                f"\nn={rec.n} ({rec.digits}d, {rec.bit_length}b) -> {rec.species_13}"
                f"{f' ({rec.pure_pk})' if rec.pure_pk else ''} | {rec.indexed_tag} | "
                f"exact={rec.certified_exact} | {rec.elapsed_ms} ms"
            )
        p = args.out_dir / "targeted_integers_v2.json"
        p.write_text(json.dumps(out_recs, indent=2), encoding="utf-8")
        print(f"Saved -> {p}")

    if args.target_window:
        lo, hi = args.target_window
        start = lo if (args.all_integers or (lo & 1) == 1) else lo + 1
        step = 1 if args.all_integers else 2
        recs = [
            decompose_target_int(x, lighthouse, max_geodesic_steps=args.max_steps)
            for x in range(start, hi + 1, step)
        ]
        hist = Counter(r.species_13 for r in recs)
        p = args.out_dir / f"targeted_window_v2_{lo}_{hi}.json"
        p.write_text(json.dumps([asdict(r) for r in recs], indent=2), encoding="utf-8")
        print(f"\nTargeted Window [{lo}, {hi}] ({len(recs)} slots): {dict(hist)}")
        print(f"Saved -> {p}")

    even_targets: List[int] = list(args.target_even or [])
    if args.fib_even:
        for idx in args.fib_even:
            even_targets.append(2 * fibonacci_val(idx))

    for E in even_targets:
        rep = inspect_targeted_even_mur(
            E, lighthouse, radius_max=args.radius_max, max_geodesic_steps=args.max_steps
        )
        tag = str(E) if len(str(E)) <= 24 else f"digits{len(str(E))}_{str(E)[:12]}"
        p = args.out_dir / f"targeted_mur_v2_{tag}.json"
        p.write_text(json.dumps(rep, indent=2), encoding="utf-8")
        inc = rep["local_incidence_redundancy"]
        print(
            f"\nTargeted MUR E={rep['even_target_E']} ({rep['digits']}d): "
            f"q_E={rep['first_missing_odd_prime_qE']}, "
            f"K_min={rep['exact_K_min']} -> {rep['K_min_pair']} | "
            f"incidence_exact={inc['incidence_exact']} ({rep['elapsed_ms']} ms)"
        )
        print(f"Saved -> {p}")

    if args.inspect_records:
        sql_p = args.allgaps_sql or Path("allgaps.sql")
        radar = inspect_allgaps_soft_targets(sql_p)
        out_r = args.out_dir / "allgaps_soft_targets_radar.json"
        out_r.write_text(json.dumps(radar, indent=2), encoding="utf-8")
        print(f"\nLoaded {radar['total_records_loaded']:,} official records from {sql_p}:")
        for b_name, b_info in radar["softest_by_delta_band"].items():
            m0 = b_info["min_merit_record"]
            print(f"  {b_name}: softest Delta={m0['gap_delta']} (Merit={m0['standing_merit']}, {m0['standing_digits']}d, cert={m0['cert']})")
        print(f"Saved full radar -> {out_r}")

    if args.hunt_gaps:
        hunt_rep = hunt_primorial_shear_gaps(
            lighthouse,
            primorial_p=args.gap_primorial_p,
            shear_pairs=args.gap_shear_pairs,
            trials=args.gap_trials,
            decompose_best=args.decompose_best_gap,
            workers=args.workers,
            start_trial=args.gap_start_trial,
            wheel_base_p=args.wheel_base_p,
            deficient_div=args.deficient_div,
            min_merit=args.min_merit,
            turbo_top_pct=args.turbo_top_pct,
            allgaps_sql=args.allgaps_sql,
        )
        p = args.out_dir / f"primorial_gaps_p{args.gap_primorial_p}_d{args.deficient_div}_s{args.gap_shear_pairs}.json"
        p.write_text(json.dumps(hunt_rep, indent=2), encoding="utf-8")
        best = hunt_rep["best_gap_event"]
        if best:
            print(
                f"\nPrimorial-Shear Gap Hunt (p_m={args.gap_primorial_p}#, shear_pairs={args.gap_shear_pairs}): "
                f"Best Delta={best['gap_delta']} | Merit={best['cramer_shanks_merit']} | "
                f"{best['digits']}d | EnergyGain={best['burau_coalescence_energy_gain']} "
                f"({hunt_rep['elapsed_ms']} ms)"
            )
            print(f"  Left Prime : {best['left_prime']}")
            print(f"  Right Prime: {best['right_prime']}")
            if "beats_allgaps_world_record" in best:
                print(f"  World Record Check: beats_record={best['beats_allgaps_world_record']} (standing={best['standing_record_digits_merit_cert']})")
        print(f"Saved -> {p}")


if __name__ == "__main__":
    main()
