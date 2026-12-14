#!/usr/bin/env python3
"""
fiveiber_targeted_resolver.py
Zero-Scan Targeted 5iBER Exact Species & Localized MUR Resolver.

Integrates from run_5up_4096_unified_species_lab.py + 5iBER Wave Engine:
  1. Sieve-Free P(n+1) Wave-Segment Primorial Lighthouse Binary Tree (1-GCD peel)
  2. Exact e-th Root-Shell Fixed-Point Collapse (squares, cubes, 5th/7th powers)
  3. 64-Frame SWAR Bitset AND/XOR Multi-Ray Cut-Line Engine (mod 2520 + AUX_PRIMES)
  4. Bounded Square-Residual Geodesic + Pollard (p-1) + Suyama-Montgomery ECM Splitters
  5. Unconditional P(n+1)^2 Square-Frontier + Recursive Brillhart-Lehmer-Selfridge
     (N-1 Pocklington/Cubic + N+1 Morrison-Lucas/Cubic) Deterministic Certifier
     (ZERO Eratosthenes bytearrays, ZERO 1..N scans, ZERO Miller-Rabin assumptions)
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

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
POCKLINGTON_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
FERMAT_SCREEN_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11)


@dataclass(frozen=True)
class TargetedSpeciesRecord:
    n: str
    bit_length: int
    digits: int
    certified_exact: bool
    factors: Tuple[Tuple[int, int], ...]
    unresolved_rough_cores: Tuple[str, ...]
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


# ---------------------------------------------------------------------------
# 1. Sieve-Free P(n+1) Wave-Segment Primorial Lighthouse Binary Tree
# ---------------------------------------------------------------------------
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
        p1 * p2 for i, p1 in enumerate(small_ext) for p2 in small_ext[i:] if p1 * p2 < W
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
    """
    Replaces flat 22,044-prime loops with 1 root Batch-GCD + O(log pi(B))
    squarefree binary-tree descent (g_right = g_node // g_left).
    """

    def __init__(self, limit: int = 250_000) -> None:
        ext_primes = wave_horizon_primes(limit + 250)
        self.limit = limit
        self.primes = [p for p in ext_primes if p <= limit]
        self.prime_set = set(self.primes)
        self.q_next = next(p for p in ext_primes if p > limit)
        self.sq_frontier = self.q_next * self.q_next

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

        odd_scan_primes = [p for p in self.primes[1:] if p < 1_000]
        self.odd_scan_wheel_max = odd_scan_primes[-1] if odd_scan_primes else 3
        self.odd_scan_wheel = math.prod(odd_scan_primes)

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
        for p in self.primes[1:]:  # starts at 3
            if E % p != 0:
                return p
        raise RuntimeError("Target E divisible by entire Lighthouse primorial!")


# ---------------------------------------------------------------------------
# 2. Exact Root Collapse + 64-Frame SWAR Multi-Ray + Deterministic Splitters
# ---------------------------------------------------------------------------
def exact_integer_root(n: int, e: int) -> Optional[int]:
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


def pollard_pm1_stage1(
    N: int, primes: List[int], b1_limit: int = 25_000
) -> Optional[Tuple[int, int]]:
    for base_a in (2, 3, 5):
        acc = base_a % N
        prod = 1
        cnt = 0
        for p in primes:
            if p > b1_limit:
                break
            pk = p
            while pk * p <= b1_limit:
                pk *= p
            acc = pow(acc, pk, N)
            prod = (prod * (acc - 1)) % N
            cnt += 1
            if (cnt & 63) == 0:
                g = math.gcd(prod, N)
                if 1 < g < N:
                    return min(g, N // g), max(g, N // g)
                if g == N:
                    break
        g = math.gcd(prod, N)
        if 1 < g < N:
            return min(g, N // g), max(g, N // g)
    return None


def ecm_montgomery_stage1(
    N: int,
    primes: List[int],
    curves: int = 16,
    b1_limit: int = 10_000,
    sigma_start: int = 6,
) -> Optional[Tuple[int, int]]:
    """
    Deterministic Suyama-Montgomery elliptic curve algebraic divisor finder.
    Every returned split (g, N // g) is verified by exact integer gcd/division.
    """
    if (N & 1) == 0:
        return 2, N // 2

    def xdbl(X: int, Z: int, A24: int) -> Tuple[int, int]:
        u = (X + Z) % N
        v = (X - Z) % N
        u2 = (u * u) % N
        v2 = (v * v) % N
        diff = (u2 - v2) % N
        return (u2 * v2) % N, (diff * (v2 + A24 * diff)) % N

    def xadd(Xp: int, Zp: int, Xq: int, Zq: int, X0: int, Z0: int) -> Tuple[int, int]:
        u = ((Xp - Zp) * (Xq + Zq)) % N
        v = ((Xp + Zp) * (Xq - Zq)) % N
        add = (u + v) % N
        sub = (u - v) % N
        return (Z0 * add * add) % N, (X0 * sub * sub) % N

    def xmul(k: int, X0: int, Z0: int, A24: int) -> Tuple[int, int]:
        R0x, R0z = X0, Z0
        R1x, R1z = xdbl(X0, Z0, A24)
        for bit in bin(k)[3:]:
            if bit == "0":
                R1x, R1z = xadd(R0x, R0z, R1x, R1z, X0, Z0)
                R0x, R0z = xdbl(R0x, R0z, A24)
            else:
                R0x, R0z = xadd(R0x, R0z, R1x, R1z, X0, Z0)
                R1x, R1z = xdbl(R1x, R1z, A24)
        return R0x, R0z

    for sigma in range(sigma_start, sigma_start + curves):
        u = (sigma * sigma - 5) % N
        v = (4 * sigma) % N
        u3 = (u * u * u) % N
        v3 = (v * v * v) % N
        denom = (4 * u3 * v) % N
        g = math.gcd(denom, N)
        if 1 < g < N:
            return min(g, N // g), max(g, N // g)
        if g == N:
            continue
        inv_denom = pow(denom, -1, N)
        diff_vu = (v - u) % N
        A24 = (pow(diff_vu, 3, N) * ((3 * u + v) % N) * inv_denom) % N
        X, Z = u3, v3
        cnt = 0
        acc_z = 1
        for p in primes:
            if p > b1_limit:
                break
            pk = p
            while pk * p <= b1_limit:
                pk *= p
            X, Z = xmul(pk, X, Z, A24)
            acc_z = (acc_z * Z) % N
            cnt += 1
            if (cnt & 63) == 0:
                g = math.gcd(acc_z, N)
                if 1 < g < N:
                    return min(g, N // g), max(g, N // g)
                if g == N:
                    break
        g = math.gcd(Z, N)
        if 1 < g < N:
            return min(g, N // g), max(g, N // g)
    return None


def split_composite_5iber(
    N: int, max_geodesic_steps: int = 131_072
) -> Optional[Tuple[int, int]]:
    # 1. Try 64-Frame SWAR Bitset Multi-Ray Cut-Line first
    if max_geodesic_steps < 131_072:
        hit = try_multiray_bitset64(N, candidate_rays=(1, 11, 13), blocks_per_ray=2)
        if hit is not None:
            return hit
        for c_seed in (1, 3):
            hit = bounded_square_residual_geodesic(N, c=c_seed, max_steps=max_geodesic_steps)
            if hit is not None:
                return hit
        return None

    hit = try_multiray_bitset64(N)
    if hit is not None:
        return hit
    # 2. Deterministic multi-seed Square-Residual Geodesic walk
    for c_seed in (1, 3, 5, 7, 11):
        hit = bounded_square_residual_geodesic(N, c=c_seed, max_steps=max_geodesic_steps)
        if hit is not None:
            return hit
    return None


# ---------------------------------------------------------------------------
# 3. Unconditional P(n+1)^2 Square-Frontier + BLS75 (N-1 & N+1) Certifier
# ---------------------------------------------------------------------------
def _jacobi_symbol(a: int, n: int) -> int:
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def _lucas_uv_mod(k: int, P: int, N: int) -> Tuple[int, int]:
    """Computes (U_k mod N, V_k mod N) for Lucas parameters (P, Q=1), D = P^2 - 4."""
    if k == 0:
        return 0, 2 % N
    D = (P * P - 4) % N
    inv2 = (N + 1) >> 1
    U, V = 1, P % N
    for bit in bin(k)[3:]:
        U, V = (U * V) % N, (V * V - 2) % N
        if bit == "1":
            U_next = ((P * U + V) * inv2) % N
            V_next = ((D * U + P * V) * inv2) % N
            U, V = U_next, V_next
    return U, V


def _split_for_cert_tier(
    cur: int, lighthouse: PrimorialLighthouseTree, tier: int
) -> Optional[Tuple[int, int]]:
    if tier == 0:
        hit = try_multiray_bitset64(cur, candidate_rays=(1, 11, 13), blocks_per_ray=2)
        if hit is not None:
            return hit
        hit = bounded_square_residual_geodesic(cur, c=1, max_steps=16_384)
        if hit is not None:
            return hit
        return pollard_pm1_stage1(cur, lighthouse.primes, b1_limit=25_000)
    if tier == 1:
        hit = ecm_montgomery_stage1(
            cur, lighthouse.primes, curves=12, b1_limit=5_000, sigma_start=6
        )
        if hit is not None:
            return hit
        return bounded_square_residual_geodesic(cur, c=3, max_steps=65_536)
    if tier == 2:
        hit = pollard_pm1_stage1(cur, lighthouse.primes, b1_limit=150_000)
        if hit is not None:
            return hit
        return ecm_montgomery_stage1(
            cur, lighthouse.primes, curves=36, b1_limit=25_000, sigma_start=18
        )
    if tier == 3:
        return ecm_montgomery_stage1(
            cur, lighthouse.primes, curves=100, b1_limit=75_000, sigma_start=54
        )
    return ecm_montgomery_stage1(
        cur, lighthouse.primes, curves=240, b1_limit=200_000, sigma_start=154
    )


def _nm1_ready(n: int, cert_primes: Set[int], B1: int) -> bool:
    F1, R1 = 1, n - 1
    for q in cert_primes:
        while R1 % q == 0:
            R1 //= q
            F1 *= q
    return F1 >= 2 and (R1 == 1 or F1 * F1 > n or B1 * (F1**3) >= n)


def _np1_ready(n: int, cert_primes: Set[int], B2: int) -> bool:
    F2, R2 = 1, n + 1
    for q in cert_primes:
        while R2 % q == 0:
            R2 //= q
            F2 *= q
    return F2 >= 2 and (
        R2 == 1
        or (F2 - 1) ** 2 > n
        or (B2 * F2 - 1) ** 2 > n
        or (B2 >= 3 and B2 * (F2**3) - F2 * F2 >= 2 * (n + 1))
    )


def _verify_bls_nm1(
    n: int, cert_primes: Set[int], B1: int, witness_bases: List[int]
) -> Tuple[bool, Optional[int]]:
    """
    Unconditional Pocklington + Brillhart-Lehmer-Selfridge Theorem 5 (N-1) certifier.
    Every prime factor of R1 = (n-1)/F1 is >= B1 = lighthouse.q_next and gcd(F1, R1) == 1.
    """
    F1 = 1
    R1 = n - 1
    for q in cert_primes:
        while R1 % q == 0:
            R1 //= q
            F1 *= q
    if F1 < 2:
        return False, None
    if R1 > 1 and F1 * F1 <= n and B1 * (F1**3) < n:
        return False, None

    for q in sorted(cert_primes):
        if F1 % q != 0:
            continue
        witness_ok = False
        exp_q = (n - 1) // q
        for a in witness_bases:
            if a >= n:
                break
            if q == 2 and _jacobi_symbol(a, n) != -1:
                continue
            if pow(a, n - 1, n) != 1:
                return False, None
            g = math.gcd(pow(a, exp_q, n) - 1, n)
            if 1 < g < n:
                return False, g
            if g == 1:
                witness_ok = True
                break
        if not witness_ok:
            return False, None

    if R1 == 1 or F1 * F1 > n:
        return True, None

    cofactor_witness = False
    for a in witness_bases:
        if a >= n:
            break
        if pow(a, n - 1, n) != 1:
            return False, None
        g = math.gcd(pow(a, F1, n) - 1, n)
        if 1 < g < n:
            return False, g
        if g == 1:
            cofactor_witness = True
            break
    if not cofactor_witness:
        return False, None

    if (B1 * F1 + 1) ** 2 > n:
        return True, None

    if B1 * (F1**3) >= n:
        S_sum = 2 * B1 + ((R1 - 2 * B1) % F1)
        if S_sum <= B1 + F1 - 1:
            P_prod = (R1 - S_sum) // F1
            disc = S_sum * S_sum - 4 * P_prod
            if disc >= 0:
                t = math.isqrt(disc)
                if t * t == disc and ((S_sum - t) & 1) == 0:
                    c1 = (S_sum - t) // 2
                    p1 = c1 * F1 + 1
                    if 1 < p1 < n and n % p1 == 0:
                        return False, p1
        return True, None

    return False, None


def _verify_bls_np1(n: int, cert_primes: Set[int], B2: int) -> Tuple[bool, Optional[int]]:
    """
    Unconditional Morrison / Brillhart-Lehmer-Selfridge Theorems 15 & 17 (N+1 Lucas)
    certifier using V_k(P, 1) on a single discriminant D = P^2 - 4 with
    Jacobi(P - 2, n) = +1 and Jacobi(P + 2, n) = -1.
    """
    F2 = 1
    R2 = n + 1
    for q in cert_primes:
        while R2 % q == 0:
            R2 //= q
            F2 *= q
    if F2 < 2 or (F2 & 1) == 1:
        return False, None
    cubic_ok = B2 >= 3 and B2 * (F2**3) - F2 * F2 >= 2 * (n + 1)
    if R2 > 1 and (F2 - 1) ** 2 <= n and (B2 * F2 - 1) ** 2 <= n and not cubic_ok:
        return False, None

    half_np1 = (n + 1) // 2
    odd_q_list = [q for q in sorted(cert_primes) if q > 2 and F2 % q == 0]
    tried = 0
    P = 3
    while tried < 64 and P < n - 2:
        D = P * P - 4
        g_d = math.gcd(D, n)
        if 1 < g_d < n:
            return False, g_d
        if (
            g_d == 1
            and _jacobi_symbol(P - 2, n) == 1
            and _jacobi_symbol(P + 2, n) == -1
        ):
            tried += 1
            _, V_half = _lucas_uv_mod(half_np1, P, n)
            if V_half != n - 2:
                g_split = math.gcd(V_half - 2, n)
                if 1 < g_split < n:
                    return False, g_split
                g_split2 = math.gcd(V_half + 2, n)
                if 1 < g_split2 < n:
                    return False, g_split2
                return False, None

            all_q_ok = True
            for q in odd_q_list:
                _, V_q = _lucas_uv_mod((n + 1) // q, P, n)
                g = math.gcd(V_q - 2, n)
                if 1 < g < n:
                    return False, g
                if g != 1:
                    all_q_ok = False
                    break
            if all_q_ok:
                if R2 == 1 or (F2 - 1) ** 2 > n:
                    return True, None
                _, V_F2 = _lucas_uv_mod(F2, P, n)
                g_r = math.gcd(V_F2 - 2, n)
                if 1 < g_r < n:
                    return False, g_r
                if g_r == 1:
                    if (B2 * F2 - 1) ** 2 > n:
                        return True, None
                    if cubic_ok:
                        half_F2 = F2 // 2
                        D_diff = ((R2 + half_F2) % F2) - half_F2
                        if (R2 - D_diff) % F2 == 0:
                            P_prod = (R2 - D_diff) // F2
                            disc = D_diff * D_diff + 4 * P_prod
                            if disc >= 0:
                                t = math.isqrt(disc)
                                if t * t == disc and ((t - D_diff) & 1) == 0:
                                    c1 = (t - D_diff) // 2
                                    p1 = c1 * F2 + 1
                                    if 1 < p1 < n and n % p1 == 0:
                                        return False, p1
                        return True, None
        P += 1
    return False, None


def certify_prime_pocklington(
    n: int, lighthouse: PrimorialLighthouseTree, max_geodesic_steps: int = 131_072
) -> Tuple[bool, Optional[int]]:
    """
    Returns (True, None) ONLY when n is 100% deterministically proven prime:
      - Base case: P(n+1)^2 Square-Frontier (n < q_next^2 and gcd(n, W_B) == 1)
      - Inductive step: Brillhart-Lehmer-Selfridge (N-1 Pocklington/Cubic) or
        Morrison/BLS75 (N+1 Lucas/Cubic) on recursively certified prime divisors.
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

    # Deterministic Fermat compositeness filter (if != 1, n is 100% composite)
    for a in FERMAT_SCREEN_BASES:
        g = math.gcd(a, n)
        if 1 < g < n:
            return False, g
        if pow(a, n - 1, n) != 1:
            return False, None

    r_sq = exact_integer_root(n, 2)
    if r_sq is not None:
        return False, r_sq

    B_bound = lighthouse.q_next

    def verify_nm1( target_n: int, c_set: Set[int], b_lim: int ) -> Tuple[bool, Optional[int]]:
        return _verify_bls_nm1(target_n, c_set, b_lim, lighthouse.primes)

    peeled_m1, rem_m1 = lighthouse.peel_factors(n - 1)
    cert_m1: Set[int] = set(peeled_m1.keys())
    if _nm1_ready(n, cert_m1, B_bound):
        ok, fg = verify_nm1(n, cert_m1, B_bound)
        if ok or fg is not None:
            return ok, fg

    peeled_p1, rem_p1 = lighthouse.peel_factors(n + 1)
    cert_p1: Set[int] = set(peeled_p1.keys())
    if _np1_ready(n, cert_p1, B_bound):
        ok, fg = _verify_bls_np1(n, cert_p1, B_bound)
        if ok or fg is not None:
            return ok, fg

    q_m1: List[int] = [rem_m1] if rem_m1 > 1 else []
    q_p1: List[int] = [rem_p1] if rem_p1 > 1 else []

    def absorb_queue(
        queue: List[int], cert_set: Set[int], ready_fn, verify_fn
    ) -> Tuple[Optional[bool], Optional[int], List[int]]:
        composites: List[int] = []
        while queue:
            cur = queue.pop()
            if cur <= 1:
                continue
            peeled_c, rem_c = lighthouse.peel_factors(cur)
            if peeled_c:
                cert_set.update(peeled_c.keys())
                if ready_fn(n, cert_set, B_bound):
                    ok_v, fg_v = verify_fn(n, cert_set, B_bound)
                    if ok_v or fg_v is not None:
                        return ok_v, fg_v, []
                if rem_c <= 1:
                    continue
                cur = rem_c
            if cur < lighthouse.sq_frontier:
                assert math.gcd(cur, lighthouse.root_prod) == 1
                cert_set.add(cur)
                if ready_fn(n, cert_set, B_bound):
                    ok_v, fg_v = verify_fn(n, cert_set, B_bound)
                    if ok_v or fg_v is not None:
                        return ok_v, fg_v, []
                continue

            max_e = int(math.log(cur, lighthouse.q_next)) + 1
            root_hit = None
            for e in range(max_e, 1, -1):
                r = exact_integer_root(cur, e)
                if r is not None:
                    root_hit = r
                    break
            if root_hit is not None:
                queue.append(root_hit)
                continue

            if all(pow(a, cur - 1, cur) == 1 for a in (2, 3, 5)):
                ok_c, fg_c = certify_prime_pocklington(cur, lighthouse, max_geodesic_steps)
                if ok_c:
                    cert_set.add(cur)
                    if ready_fn(n, cert_set, B_bound):
                        ok_v, fg_v = verify_fn(n, cert_set, B_bound)
                        if ok_v or fg_v is not None:
                            return ok_v, fg_v, []
                    continue
                if fg_c is not None:
                    queue.extend([fg_c, cur // fg_c])
                    continue

            composites.append(cur)
        return None, None, composites

    for tier in range(5):
        if q_m1:
            res_ok, res_fg, q_m1 = absorb_queue(q_m1, cert_m1, _nm1_ready, verify_nm1)
            if res_ok is not None or res_fg is not None:
                return bool(res_ok), res_fg
        if q_p1:
            res_ok, res_fg, q_p1 = absorb_queue(q_p1, cert_p1, _np1_ready, _verify_bls_np1)
            if res_ok is not None or res_fg is not None:
                return bool(res_ok), res_fg

        if not q_m1 and not q_p1:
            break

        if q_m1:
            q_m1.sort()
            cur = q_m1.pop()
            split = _split_for_cert_tier(cur, lighthouse, tier)
            if split is not None:
                q_m1.extend([split[0], split[1]])
                res_ok, res_fg, q_m1 = absorb_queue(q_m1, cert_m1, _nm1_ready, verify_nm1)
                if res_ok is not None or res_fg is not None:
                    return bool(res_ok), res_fg
            else:
                q_m1.append(cur)

        if q_p1:
            q_p1.sort()
            cur = q_p1.pop()
            split = _split_for_cert_tier(cur, lighthouse, tier)
            if split is not None:
                q_p1.extend([split[0], split[1]])
                res_ok, res_fg, q_p1 = absorb_queue(q_p1, cert_p1, _np1_ready, _verify_bls_np1)
                if res_ok is not None or res_fg is not None:
                    return bool(res_ok), res_fg
            else:
                q_p1.append(cur)

    return False, None


# ---------------------------------------------------------------------------
# 4. Exact Canonical RSC & 13-Species Single-Integer Decomposer
# ---------------------------------------------------------------------------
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
    unresolved: List[int],
    mult: int = 1,
) -> None:
    if cur == 1:
        return
    if cur < lighthouse.sq_frontier:
        out_factors[cur] += mult
        return

    # Exact e-th root collapse (factors root ONCE, scales valuations by e)
    max_e = int(math.log(cur, lighthouse.q_next)) + 1
    for e in range(max_e, 1, -1):
        r = exact_integer_root(cur, e)
        if r is not None:
            factor_rough_cofactor(
                r, lighthouse, max_geodesic_steps, out_factors, unresolved, mult * e
            )
            return

    # Deterministic BLS75/Pocklington/Lucas check if cur passes initial Fermat screen
    passes_fermat = all(pow(a, cur - 1, cur) == 1 for a in FERMAT_SCREEN_BASES)
    if passes_fermat:
        is_p, bonus_g = certify_prime_pocklington(
            cur, lighthouse, max(max_geodesic_steps, 131_072)
        )
        if is_p:
            out_factors[cur] += mult
            return
        if bonus_g is not None:
            factor_rough_cofactor(
                bonus_g, lighthouse, max_geodesic_steps, out_factors, unresolved, mult
            )
            factor_rough_cofactor(
                cur // bonus_g, lighthouse, max_geodesic_steps, out_factors, unresolved, mult
            )
            return

    # Split composite rough cofactor via SWAR Multi-Ray + Geodesic
    split = split_composite_5iber(cur, max_geodesic_steps=max_geodesic_steps)
    if split is None and passes_fermat:
        for tier in range(3):
            split = _split_for_cert_tier(cur, lighthouse, tier)
            if split is not None:
                break
        if split is None:
            raise RuntimeError(
                f"Uncertified Fermat-passing cofactor {cur}: deterministic certifier budget exhausted"
            )
    if split is None:
        # At this point cur is 100% proven composite (failed Fermat) and non-prime-power.
        unresolved.extend([cur] * mult)
        return
    factor_rough_cofactor(
        split[0], lighthouse, max_geodesic_steps, out_factors, unresolved, mult
    )
    factor_rough_cofactor(
        split[1], lighthouse, max_geodesic_steps, out_factors, unresolved, mult
    )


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
            unresolved_rough_cores=(),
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
    unresolved: List[int] = []
    if rem > 1:
        factor_rough_cofactor(rem, lighthouse, max_geodesic_steps, f_counts, unresolved, 1)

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

    certified = len(unresolved) == 0
    if certified:
        assert R * (S * S) * (C * C * C) == n, f"RSC mismatch at n={n}"

    omega = len(fac_tuple)
    big_omega = sum(e for _, e in fac_tuple)
    sp13 = classify_13_species(k, j0, ell, s, B) if certified else "PARTIAL_ROUGH_HORIZON"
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
        unresolved_rough_cores=tuple(str(u) for u in unresolved),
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


# ---------------------------------------------------------------------------
# 5. Zero-Scan Targeted MUR / Goldbach Slice for Massive Even Targets E
# ---------------------------------------------------------------------------
def _add_rough_core_owners(
    prop_L: Set[object],
    prop_U: Set[object],
    cores_L: Tuple[str, ...],
    cores_U: Tuple[str, ...],
    lighthouse: PrimorialLighthouseTree,
) -> None:
    """
    Records proper prime-owner tokens for proven-composite, non-prime-power rough cores
    (> sq_frontier), deduplicating repeated cores (e.g. squares of rough semiprimes or K=0)
    and splitting any shared gcd > 1 between L and U rough cores.
    """
    set_L = {int(u) for u in cores_L}
    set_U = {int(u) for u in cores_U}
    if set_L and set_U and set_L != set_U:
        for u_l in list(set_L):
            for u_u in list(set_U):
                if u_l == u_u:
                    continue
                g = math.gcd(u_l, u_u)
                if 1 < g < min(u_l, u_u):
                    set_L.discard(u_l)
                    set_U.discard(u_u)
                    for part, target_set, target_prop in (
                        (g, set_L, prop_L),
                        (u_l // g, set_L, prop_L),
                        (g, set_U, prop_U),
                        (u_u // g, set_U, prop_U),
                    ):
                        if part < lighthouse.sq_frontier:
                            target_prop.add(part)
                        elif all(pow(a, part - 1, part) == 1 for a in FERMAT_SCREEN_BASES):
                            ok_p, _ = certify_prime_pocklington(part, lighthouse)
                            if ok_p:
                                target_prop.add(part)
                            else:
                                target_set.add(part)
                        else:
                            target_set.add(part)

    for u in set_L:
        prop_L.add(("rough_core", u, 0))
        prop_L.add(("rough_core", u, 1))
    for u in set_U:
        prop_U.add(("rough_core", u, 0))
        prop_U.add(("rough_core", u, 1))


def inspect_targeted_even_mur(
    E: int,
    lighthouse: PrimorialLighthouseTree,
    radius_max: int = 300,
    anchor_A: int = 120,
    filter_W: int = 30,
) -> Dict[str, object]:
    """
    Evaluates a single large even E WITHOUT scanning 1..E:
      1. Finds exact first missing odd prime q_E and certifies q_E^2-frontier pairs.
      2. Scans symmetric radii K <= radius_max around M = E/2 to find K_min(E),
         exact prime pairs, local 13x13 species matrix, and local (G, I, R) ledger.
    """
    if E < 6 or (E & 1) != 0:
        raise ValueError(f"Expected even target E >= 6, got {E}")
    t0 = time.perf_counter()
    M = E // 2
    q_E = lighthouse.first_missing_odd_prime(E)
    qE_sq = q_E * q_E

    # 1. Adaptive q_E^2 Shield Frontier Window: 3 <= L < min(M, q_E^2)
    qE_pairs: List[Tuple[int, str]] = []
    for p_low in lighthouse.primes[1:]:
        if p_low >= qE_sq or p_low > M:
            break
        if E % p_low == 0 and p_low != E // 2:
            continue
        U_cand = E - p_low
        if U_cand > lighthouse.limit and any(
            pow(a, U_cand - 1, U_cand) != 1 for a in FERMAT_SCREEN_BASES
        ):
            continue
        ok_u, bonus_u = certify_prime_pocklington(U_cand, lighthouse)
        if ok_u:
            qE_pairs.append((p_low, str(U_cand)))
        elif bonus_u is None and U_cand > lighthouse.limit:
            raise RuntimeError(
                f"Uncertified Fermat-passing q_E^2 complement U={U_cand} at p_low={p_low}"
            )

    # 2. Midpoint Symmetric Slice: P2 = M - K, P1 = M + K (odd endpoints)
    k_start = 0 if (M & 1) == 1 else 1
    k_limit = min(radius_max, M - 3)
    k_min: Optional[int] = None
    k_min_pair: Optional[Tuple[str, str]] = None
    midpoint_pairs: List[Tuple[int, str, str]] = []
    local_13x13: Dict[str, Counter[str]] = defaultdict(Counter)
    A_slice = I_slice = R_slice = G_slice = 0
    partial_rough_slots = 0
    slice_geodesic_steps = (
        131_072 if E <= lighthouse.sq_frontier * lighthouse.sq_frontier else 4_096
    )

    for K in range(k_start, k_limit + 1, 2):
        L_val = M - K
        U_val = M + K
        rec_L = decompose_target_int(
            L_val, lighthouse, anchor_A, filter_W, max_geodesic_steps=slice_geodesic_steps
        )
        rec_U = (
            rec_L
            if K == 0
            else decompose_target_int(
                U_val, lighthouse, anchor_A, filter_W, max_geodesic_steps=slice_geodesic_steps
            )
        )
        if E <= lighthouse.sq_frontier * lighthouse.sq_frontier:
            assert rec_L.certified_exact and rec_U.certified_exact
        if not (rec_L.certified_exact and rec_U.certified_exact):
            partial_rough_slots += 1
        sp_L, sp_U = rec_L.species_13, rec_U.species_13
        local_13x13[sp_L][sp_U] += 1

        A_slice += 1
        prop_L: Set[object] = {p for p, _ in rec_L.factors if p < L_val}
        prop_U: Set[object] = {p for p, _ in rec_U.factors if p < U_val}
        if rec_L.unresolved_rough_cores or rec_U.unresolved_rough_cores:
            _add_rough_core_owners(
                prop_L,
                prop_U,
                rec_L.unresolved_rough_cores,
                rec_U.unresolved_rough_cores,
                lighthouse,
            )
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

    # If K_min lies beyond radius_max, run a fast BLS75-certified search for exact K_min
    if k_min is None:
        K_scan = k_limit + (2 if ((k_limit - k_start) & 1) == 0 else 1)
        wheel = lighthouse.odd_scan_wheel
        wheel_max = lighthouse.odd_scan_wheel_max
        while K_scan <= M - 3:
            L_val = M - K_scan
            U_val = M + K_scan
            if L_val > wheel_max and math.gcd(L_val * U_val, wheel) != 1:
                K_scan += 2
                continue
            if all(pow(a, L_val - 1, L_val) == 1 for a in FERMAT_SCREEN_BASES) and all(
                pow(a, U_val - 1, U_val) == 1 for a in FERMAT_SCREEN_BASES
            ):
                ok_l, bonus_l = certify_prime_pocklington(L_val, lighthouse)
                if not ok_l and bonus_l is None and L_val > lighthouse.limit:
                    raise RuntimeError(f"Uncertified Fermat-passing L_val={L_val} at K={K_scan}")
                if ok_l:
                    ok_u, bonus_u = certify_prime_pocklington(U_val, lighthouse)
                    if not ok_u and bonus_u is None and U_val > lighthouse.limit:
                        raise RuntimeError(
                            f"Uncertified Fermat-passing U_val={U_val} at K={K_scan}"
                        )
                    if ok_u:
                        k_min = K_scan
                        k_min_pair = (str(L_val), str(U_val))
                        break
            K_scan += 2

    assert G_slice + I_slice == A_slice + R_slice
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
        "partial_rough_horizon_slots": partial_rough_slots,
        "local_incidence_redundancy": {
            "A_slice": A_slice,
            "I_slice": I_slice,
            "R_slice": R_slice,
            "G_slice": G_slice,
            "identity_holds": (G_slice + I_slice == A_slice + R_slice),
        },
        "local_mirrored_13x13": {k: dict(v) for k, v in local_13x13.items()},
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def fibonacci_val(idx: int) -> int:
    a, b = 0, 1
    for _ in range(idx):
        a, b = b, a + b
    return a


def run_self_tests(lighthouse: PrimorialLighthouseTree) -> None:
    # 1. 21-digit 85th record-gap prime endpoints (Delta = 1854 at 1.014e20)
    p85_lo = 101412319996363309069
    p85_hi = 101412319996363310923
    r_lo = decompose_target_int(p85_lo, lighthouse)
    r_hi = decompose_target_int(p85_hi, lighthouse)
    assert r_lo.certified_exact and r_lo.species_13 == "P-A"
    assert r_hi.certified_exact and r_hi.species_13 == "P-A"

    # 2. 30-digit P/SQ/C composite with shared 3^5, pure 5^2, and three large primes
    big_comp = (3**5) * (5**2) * 1_000_003 * 1_000_000_007 * 10_000_000_019
    r_comp = decompose_target_int(big_comp, lighthouse)
    assert r_comp.certified_exact and r_comp.species_13 == "P/SQ/C"
    assert r_comp.cc07_sqc_relation == "BOTH" and r_comp.gpf == 10_000_000_019

    # 3. 21-digit Fibonacci Even Target E = 2 * F_96 (840 | F_96 since 12 | 96)
    E_fib96 = 2 * fibonacci_val(96)
    mur_fib = inspect_targeted_even_mur(E_fib96, lighthouse, radius_max=150)
    assert mur_fib["exact_K_min"] is not None
    assert mur_fib["local_incidence_redundancy"]["identity_holds"]

    print(
        f"TARGETED 5iBER SELF-TEST PASS (Lighthouse B={lighthouse.limit:,}, "
        f"{len(lighthouse.primes):,} primes, q_next^2={lighthouse.sq_frontier:,}):\n"
        f"  - Certified 21-digit record-gap primes ({r_lo.elapsed_ms} ms, {r_hi.elapsed_ms} ms)\n"
        f"  - Decomposed 30-digit P/SQ/C integer -> {r_comp.indexed_tag} ({r_comp.elapsed_ms} ms)\n"
        f"  - Solved 21-digit Fibonacci MUR E=2*F_96 ({E_fib96}): "
        f"K_min={mur_fib['exact_K_min']}, pair={mur_fib['K_min_pair']} ({mur_fib['elapsed_ms']} ms)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-Scan Targeted 5iBER Resolver")
    parser.add_argument("--self-test", action="store_true", help="Run high-digit self-tests")
    parser.add_argument("--lighthouse-b", type=int, default=250_000, help="Lighthouse prime bound B")
    parser.add_argument("--target-int", type=int, nargs="*", help="Decompose specific large integer(s)")
    parser.add_argument("--target-window", type=int, nargs=2, metavar=("LO", "HI"), help="Decompose [LO, HI]")
    parser.add_argument("--all-integers", action="store_true", help="Include evens in --target-window")
    parser.add_argument("--target-even", type=int, nargs="*", help="Targeted Goldbach/MUR on large even E")
    parser.add_argument("--fib-even", type=int, nargs="*", help="Targeted Goldbach/MUR on E = 2 * F_n")
    parser.add_argument("--radius-max", type=int, default=300, help="Max midpoint radius K to scan")
    parser.add_argument("--out-dir", type=Path, default=Path("5iber_targeted_ledger"), help="Output dir")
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

    has_action = any([args.target_int, args.target_window, args.target_even, args.fib_even])
    if args.self_test or not has_action:
        run_self_tests(lighthouse)

    if args.target_int:
        out_recs = []
        for val in args.target_int:
            rec = decompose_target_int(val, lighthouse)
            out_recs.append(asdict(rec))
            print(
                f"\nn={rec.n} ({rec.digits}d, {rec.bit_length}b) -> {rec.species_13}"
                f"{f' ({rec.pure_pk})' if rec.pure_pk else ''} | {rec.indexed_tag} | "
                f"SQ/C={rec.cc07_sqc_relation} | factors={rec.factors} | {rec.elapsed_ms} ms"
            )
        p = args.out_dir / "targeted_integers.json"
        p.write_text(json.dumps(out_recs, indent=2), encoding="utf-8")
        print(f"Saved -> {p}")

    if args.target_window:
        lo, hi = args.target_window
        start = lo if (args.all_integers or (lo & 1) == 1) else lo + 1
        step = 1 if args.all_integers else 2
        recs = [decompose_target_int(x, lighthouse) for x in range(start, hi + 1, step)]
        hist = Counter(r.species_13 for r in recs)
        p = args.out_dir / f"targeted_window_{lo}_{hi}.json"
        p.write_text(json.dumps([asdict(r) for r in recs], indent=2), encoding="utf-8")
        print(f"\nTargeted Window [{lo}, {hi}] ({len(recs)} slots): {dict(hist)}")
        print(f"Saved -> {p}")

    even_targets: List[int] = list(args.target_even or [])
    if args.fib_even:
        for idx in args.fib_even:
            even_targets.append(2 * fibonacci_val(idx))

    for E in even_targets:
        rep = inspect_targeted_even_mur(E, lighthouse, radius_max=args.radius_max)
        tag = str(E) if len(str(E)) <= 24 else f"digits{len(str(E))}_{str(E)[:12]}"
        p = args.out_dir / f"targeted_mur_{tag}.json"
        p.write_text(json.dumps(rep, indent=2), encoding="utf-8")
        print(
            f"\nTargeted MUR E={rep['even_target_E']} ({rep['digits']}d): "
            f"q_E={rep['first_missing_odd_prime_qE']}, "
            f"q_E^2 pairs={len(rep['qE_frontier_certified_pairs'])}, "
            f"K_min={rep['exact_K_min']} -> {rep['K_min_pair']} | "
            f"Slice pairs={rep['midpoint_slice_goldbach_pairs']} ({rep['elapsed_ms']} ms)"
        )
        print(f"Saved -> {p}")


if __name__ == "__main__":
    main()
