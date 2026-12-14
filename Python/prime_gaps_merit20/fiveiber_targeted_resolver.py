#!/usr/bin/env python3
"""
fiveiber_targeted_resolver.py (v2 — Hardened BLS75 + Witness-Separated Edition)
Zero-Scan Targeted 5iBER Exact Species & Localized MUR Resolver.

Architectural Guarantees:
  1. Sieve-Free P(n+1) Wave-Segment Primorial Lighthouse Binary Tree (1-GCD peel)
  2. Exact e-th Root-Shell Fixed-Point Collapse + Pairwise GCD Cross-Refinement
  3. Single-Walk Brent Square-Residual Geodesic + 64-Frame SWAR Bitset Multi-Ray
  4. Unconditional P(n+1)^2 Square-Frontier + Combined BLS75 (N-1 Pocklington +
     Fixed-D N+1 Morrison Torus) Primality Certifier with CRT r0 Verification
  5. Cubic-Frontier (q_next^3) Semiprime RSC Closure + Strict Separation of
     Proven-Composite Cores vs. Uncertified Prime Candidates + [min, max] Incidences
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


@dataclass(frozen=True)
class TargetedSpeciesRecord:
    n: str
    bit_length: int
    digits: int
    certified_exact: bool
    factors_fully_split: bool
    primality_proof_mode: Optional[str]
    factors: Tuple[Tuple[int, int], ...]
    unsplit_cubic_semiprimes: Tuple[Tuple[str, int], ...]
    unresolved_composite_cores: Tuple[Tuple[str, int], ...]
    uncertified_prime_candidates: Tuple[Tuple[str, int], ...]
    R: str
    S: str
    C: str
    k: int
    j: int
    j0: int
    ell: int
    s: int
    B: int
    omega_min: int
    omega_max: int
    big_omega_min: int
    big_omega_max: int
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
    """1-GCD binary product tree over all primes <= limit, plus fast scan wheel."""

    def __init__(self, limit: int = 250_000) -> None:
        ext_primes = wave_horizon_primes(limit + 250)
        self.limit = limit
        self.primes = [p for p in ext_primes if p <= limit]
        self.prime_set = set(self.primes)
        self.q_next = next(p for p in ext_primes if p > limit)
        self.sq_frontier = self.q_next * self.q_next
        self.cubic_frontier = self.sq_frontier * self.q_next
        self.quartic_frontier = self.sq_frontier * self.sq_frontier
        self.fast_odd_wheel = math.prod(p for p in self.primes[1:300])  # 3..1993

        levels: List[List[int]] = [list(self.primes)]
        cur = levels[0]
        while len(cur) > 1:
            nxt: List[int] = [
                cur[i] * cur[i + 1] if i + 1 < len(cur) else cur[i]
                for i in range(0, len(cur), 2)
            ]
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

    def max_rough_omega(self, u: int) -> int:
        """Exact integer floor(log_{q_next}(u)) without float rounding."""
        d = 0
        pwr = 1
        while pwr * self.q_next <= u:
            pwr *= self.q_next
            d += 1
        return max(2, d)


# ---------------------------------------------------------------------------
# 2. Exact Root Collapse + Deterministic Fermat/Frobenius Witness Algebra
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


def exact_max_root_exp(u: int, base: int) -> int:
    e = 1
    pwr = base
    while pwr * base <= u:
        pwr *= base
        e += 1
    return e


def jacobi_symbol(a: int, n: int) -> int:
    if n <= 0 or (n & 1) == 0:
        raise ValueError("Jacobi modulus n must be odd positive")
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


def find_nonresidue_discriminant(n: int) -> Tuple[int, Optional[int]]:
    """Finds smallest positive non-square D with (D/n) == -1 (or returns a factor)."""
    D = 2
    while True:
        r = math.isqrt(D)
        if r * r != D:
            g = math.gcd(D, n)
            if 1 < g < n:
                return 0, g
            if g == 1 and jacobi_symbol(D, n) == -1:
                return D, None
        D += 1


def make_torus_unit(
    c: int, D: int, n: int
) -> Tuple[Optional[Tuple[int, int]], Optional[int]]:
    """Constructs norm-1 element w(c) = (c+T)/(c-T) in (Z/nZ)[T]/(T^2 - D)."""
    denom = (c * c - D) % n
    g = math.gcd(denom, n)
    if g == n:
        return None, None
    if 1 < g < n:
        return None, g
    inv_den = pow(denom, -1, n)
    wx = ((c * c + D) * inv_den) % n
    wy = (2 * c * inv_den) % n
    return (wx, wy), None


def torus_pow(x: int, y: int, D: int, exp: int, mod: int) -> Tuple[int, int]:
    """Computes (x + y*T)^exp mod (mod, T^2 - D)."""
    rx, ry = 1, 0
    bx, by = x % mod, y % mod
    d_mod = D % mod
    e = exp
    while e > 0:
        if e & 1:
            rx, ry = (rx * bx + d_mod * ry * by) % mod, (rx * by + ry * bx) % mod
        bx, by = (bx * bx + d_mod * by * by) % mod, (2 * bx * by) % mod
        e >>= 1
    return rx, ry


def has_compositeness_witness(n: int) -> Tuple[bool, Optional[int], int]:
    """
    Deterministic compositeness screen (NEVER claims primality; only proves
    compositeness when a Fermat, GCD, square, or quadratic Frobenius check fails).
    Returns (is_proven_composite, factor_or_None, certified_nonresidue_D).
    """
    if (n & 1) == 0:
        return (n > 2), (2 if n > 2 else None), 0
    for a in (2, 3, 5, 7):
        if a >= n:
            break
        g = math.gcd(a, n)
        if 1 < g < n:
            return True, g, 0
        if pow(a, n - 1, n) != 1:
            return True, None, 0

    r2 = exact_integer_root(n, 2)
    if r2 is not None:
        return True, r2, 0

    D, g_d = find_nonresidue_discriminant(n)
    if g_d is not None:
        return True, g_d, 0

    for c in range(1, 16):
        unit, g_u = make_torus_unit(c, D, n)
        if g_u is not None:
            return True, g_u, D
        if unit is not None:
            rx, ry = torus_pow(unit[0], unit[1], D, n + 1, n)
            if rx != 1 or ry != 0:
                return True, None, D
            break

    return False, None, D


# ---------------------------------------------------------------------------
# 3. 64-Frame SWAR Multi-Ray + Single-Walk Brent Geodesic Splitter
# ---------------------------------------------------------------------------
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
    candidate_rays: Tuple[int, ...] = (1, 11, 13, 17, 19, 23, 29, 31),
    blocks_per_ray: int = 4,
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
) -> Tuple[Optional[Tuple[int, int]], bool]:
    """Returns ((p, q), hit_equal_cycle) so a second seed runs ONLY on g == N."""
    if max_steps <= 0:
        return None, False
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
        return (min(g, N // g), max(g, N // g)), False
    return None, (g == N)


def split_composite_5iber(
    N: int, max_geodesic_steps: int = 65_536
) -> Optional[Tuple[int, int]]:
    if max_geodesic_steps <= 0:
        return None
    hit = try_multiray_bitset64(N)
    if hit is not None:
        return hit
    for c_seed in (1, 3, 5):
        hit, equal_collision = bounded_square_residual_geodesic(
            N, c=c_seed, max_steps=max_geodesic_steps
        )
        if hit is not None:
            return hit
        if not equal_collision:
            break  # One continuous walk covers 25x deeper factors than 5 restarts
    return None


# ---------------------------------------------------------------------------
# 4. Combined BLS75 (N-1 Pocklington + Fixed-D N+1 Morrison) Prime Certifier
# ---------------------------------------------------------------------------
def _verify_pocklington_witnesses(
    n: int, F1: int, cert_p1: Set[int]
) -> Tuple[bool, Optional[int]]:
    assert (n - 1) % F1 == 0 and math.gcd(F1, (n - 1) // F1) == 1
    for p in sorted(cert_p1):
        exp_p = (n - 1) // p
        ok = False
        for a in POCKLINGTON_BASES:
            if a >= n:
                break
            if pow(a, n - 1, n) != 1:
                return False, None
            g = math.gcd(pow(a, exp_p, n) - 1, n)
            if 1 < g < n:
                return False, g
            if g == 1:
                ok = True
                break
        if not ok:
            return False, None
    return True, None


def _verify_morrison_torus_witnesses(
    n: int, D: int, F2: int, cert_p2: Set[int]
) -> Tuple[bool, Optional[int]]:
    assert (n + 1) % F2 == 0 and math.gcd(F2, (n + 1) // F2) == 1
    assert jacobi_symbol(D, n) == -1
    for q in sorted(cert_p2):
        exp_q = (n + 1) // q
        ok = False
        for c in range(1, 96):
            unit, g_u = make_torus_unit(c, D, n)
            if g_u is not None:
                return False, g_u
            if unit is None:
                continue
            wx, wy = unit
            rx_full, ry_full = torus_pow(wx, wy, D, n + 1, n)
            if rx_full != 1 or ry_full != 0:
                return False, None
            sx, sy = torus_pow(wx, wy, D, exp_q, n)
            g1 = math.gcd((sx - 1) % n, n)
            if 1 < g1 < n:
                return False, g1
            g2 = math.gcd(sy, n)
            if 1 < g2 < n:
                return False, g2
            if g1 == 1 or g2 == 1:
                ok = True
                break
        if not ok:
            return False, None
    return True, None


def certify_prime_bls75(
    n: int, lighthouse: PrimorialLighthouseTree, max_geodesic_steps: int = 131_072
) -> Tuple[bool, Optional[int], str]:
    """
    100% deterministic primality prover (ZERO Miller-Rabin assumptions):
      - SQUARE_FRONTIER: n < q_next^2 and gcd(n, W_B) == 1
      - POCKLINGTON_N_MINUS_1: F1 | (n - 1) with F1^2 > n
      - MORRISON_N_PLUS_1: F2 | (n + 1) with (F2 - 1)^2 > n (fixed nonresidue D)
      - BLS75_COMBINED_N2_MINUS_1: L = lcm(F1, F2) > sqrt(n) + exact CRT r0 check.
    """
    if n < 2:
        return False, None, "LT_2"
    if n <= lighthouse.limit:
        is_p = n in lighthouse.prime_set
        return is_p, None, ("LIGHTHOUSE_TABLE" if is_p else "COMPOSITE_TABLE")
    if n < lighthouse.sq_frontier:
        g = math.gcd(n, lighthouse.root_prod)
        if g == 1:
            return True, None, "SQUARE_FRONTIER"
        return False, g, "LIGHTHOUSE_GCD"

    is_comp, g_wit, D = has_compositeness_witness(n)
    if is_comp:
        return False, g_wit, "COMPOSITE_WITNESS"

    peeled_1, unfac_1 = lighthouse.peel_factors(n - 1)
    peeled_2, unfac_2 = lighthouse.peel_factors(n + 1)
    F1 = math.prod(p**e for p, e in peeled_1.items())
    F2 = math.prod(p**e for p, e in peeled_2.items())
    cert_p1: Set[int] = set(peeled_1.keys())
    cert_p2: Set[int] = set(peeled_2.keys())
    q1: List[int] = [unfac_1] if unfac_1 > 1 else []
    q2: List[int] = [unfac_2] if unfac_2 > 1 else []

    def absorb_prime(p: int, side: int) -> None:
        nonlocal F1, unfac_1, q1, F2, unfac_2, q2
        if side == 1:
            cert_p1.add(p)
            while unfac_1 % p == 0:
                unfac_1 //= p
                F1 *= p
            nxt_q1 = []
            for x in q1:
                while x % p == 0:
                    x //= p
                if x > 1:
                    nxt_q1.append(x)
            q1 = nxt_q1
        else:
            cert_p2.add(p)
            while unfac_2 % p == 0:
                unfac_2 //= p
                F2 *= p
            nxt_q2 = []
            for x in q2:
                while x % p == 0:
                    x //= p
                if x > 1:
                    nxt_q2.append(x)
            q2 = nxt_q2

    def reached_threshold() -> Optional[str]:
        if F1 * F1 > n:
            return "POCKLINGTON_N_MINUS_1"
        if F2 > 1 and (F2 - 1) * (F2 - 1) > n:
            return "MORRISON_N_PLUS_1"
        L = (F1 * F2) // math.gcd(F1, F2)
        if L * L > n:
            return "BLS75_COMBINED_N2_MINUS_1"
        return None

    while reached_threshold() is None and (q1 or q2):
        progressed = False
        # Pass 1: Absorb Square-Frontier leaves, pure roots, and prime cofactors
        for side, q_list in ((1, list(q1)), (2, list(q2))):
            for item in q_list:
                if reached_threshold() is not None:
                    break
                if item < lighthouse.sq_frontier:
                    absorb_prime(item, side)
                    progressed = True
                    continue
                max_e = exact_max_root_exp(item, lighthouse.q_next)
                root_found = False
                for e in range(max_e, 1, -1):
                    r_val = exact_integer_root(item, e)
                    if r_val is not None:
                        ok_r, f_r, _ = certify_prime_bls75(
                            r_val, lighthouse, max_geodesic_steps
                        )
                        if ok_r:
                            absorb_prime(r_val, side)
                            progressed = True
                        elif f_r is not None:
                            target_q = q1 if side == 1 else q2
                            if item in target_q:
                                target_q.remove(item)
                                target_q.extend([f_r, r_val // f_r])
                                progressed = True
                        root_found = True
                        break
                if root_found:
                    continue

                item_comp, item_g, _ = has_compositeness_witness(item)
                if not item_comp:
                    ok_c, f_c, _ = certify_prime_bls75(
                        item, lighthouse, max_geodesic_steps
                    )
                    if ok_c:
                        absorb_prime(item, side)
                        progressed = True
                    elif f_c is not None:
                        target_q = q1 if side == 1 else q2
                        if item in target_q:
                            target_q.remove(item)
                            target_q.extend([f_c, item // f_c])
                            progressed = True
                elif item_g is not None:
                    target_q = q1 if side == 1 else q2
                    if item in target_q:
                        target_q.remove(item)
                        target_q.extend([item_g, item // item_g])
                        progressed = True

        if progressed or reached_threshold() is not None:
            continue

        # Pass 2: Split the smallest remaining composite cofactor across N-1 and N+1
        candidates = [(x, 1) for x in q1] + [(x, 2) for x in q2]
        if not candidates:
            break
        smallest_item, chosen_side = min(candidates, key=lambda pair: pair[0])
        target_q = q1 if chosen_side == 1 else q2
        target_q.remove(smallest_item)
        split = split_composite_5iber(smallest_item, max_geodesic_steps=max_geodesic_steps)
        if split is not None:
            target_q.extend([split[0], split[1]])

    mode = reached_threshold()
    if mode is None:
        return False, None, "HORIZON_EXCEEDED"

    if mode in ("POCKLINGTON_N_MINUS_1", "BLS75_COMBINED_N2_MINUS_1"):
        ok1, g1 = _verify_pocklington_witnesses(n, F1, cert_p1)
        if not ok1:
            return False, g1, "POCKLINGTON_WITNESS_FAIL"

    if mode in ("MORRISON_N_PLUS_1", "BLS75_COMBINED_N2_MINUS_1"):
        ok2, g2 = _verify_morrison_torus_witnesses(n, D, F2, cert_p2)
        if not ok2:
            return False, g2, "MORRISON_WITNESS_FAIL"

    if mode == "BLS75_COMBINED_N2_MINUS_1":
        g12 = math.gcd(F1, F2)
        assert g12 in (1, 2)
        L = (F1 * F2) // g12
        assert L * L > n
        f1_red = F1 // g12
        f2_red = F2 // g12
        rhs = (-2 // g12) % f2_red if f2_red > 1 else 0
        k_crt = (rhs * pow(f1_red, -1, f2_red)) % f2_red if f2_red > 1 else 0
        r0 = (1 + F1 * k_crt) % L
        assert r0 % F1 == 1 and (r0 + 1) % F2 == 0
        if 1 < r0 < n and (n % r0) == 0:
            return False, r0, "BLS75_CRT_FACTOR"

    return True, None, mode


# ---------------------------------------------------------------------------
# 5. Witness-Separated Canonical RSC & Cubic-Frontier Semiprime Decomposer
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
    split_geodesic_steps: int,
    cert_geodesic_steps: int,
    out_factors: Counter,
    unresolved_composites: Counter,
    uncertified_primes: Counter,
    proof_modes: List[str],
    mult: int = 1,
) -> None:
    if cur == 1:
        return
    if cur < lighthouse.sq_frontier:
        out_factors[cur] += mult
        proof_modes.append("SQUARE_FRONTIER")
        return

    # Collapse exact e-th roots before compositeness or prime certification
    max_e = exact_max_root_exp(cur, lighthouse.q_next)
    for e in range(max_e, 1, -1):
        r_val = exact_integer_root(cur, e)
        if r_val is not None:
            factor_rough_cofactor(
                r_val,
                lighthouse,
                split_geodesic_steps,
                cert_geodesic_steps,
                out_factors,
                unresolved_composites,
                uncertified_primes,
                proof_modes,
                mult * e,
            )
            return

    is_comp, bonus_g, _ = has_compositeness_witness(cur)
    if bonus_g is not None and 1 < bonus_g < cur:
        factor_rough_cofactor(
            bonus_g,
            lighthouse,
            split_geodesic_steps,
            cert_geodesic_steps,
            out_factors,
            unresolved_composites,
            uncertified_primes,
            proof_modes,
            mult,
        )
        factor_rough_cofactor(
            cur // bonus_g,
            lighthouse,
            split_geodesic_steps,
            cert_geodesic_steps,
            out_factors,
            unresolved_composites,
            uncertified_primes,
            proof_modes,
            mult,
        )
        return

    if not is_comp:
        # Passes Fermat + Frobenius: invoke full BLS75 (N-1 + N+1) certifier
        ok_p, f_p, mode = certify_prime_bls75(
            cur, lighthouse, max_geodesic_steps=cert_geodesic_steps
        )
        if ok_p:
            out_factors[cur] += mult
            proof_modes.append(mode)
            return
        if f_p is not None and 1 < f_p < cur:
            factor_rough_cofactor(
                f_p,
                lighthouse,
                split_geodesic_steps,
                cert_geodesic_steps,
                out_factors,
                unresolved_composites,
                uncertified_primes,
                proof_modes,
                mult,
            )
            factor_rough_cofactor(
                cur // f_p,
                lighthouse,
                split_geodesic_steps,
                cert_geodesic_steps,
                out_factors,
                unresolved_composites,
                uncertified_primes,
                proof_modes,
                mult,
            )
            return
        # Never misclassify an uncertified prime candidate as composite!
        uncertified_primes[cur] += mult
        return

    # Proven composite by explicit Fermat or Frobenius witness
    split = split_composite_5iber(cur, max_geodesic_steps=split_geodesic_steps)
    if split is None:
        unresolved_composites[cur] += mult
        return
    factor_rough_cofactor(
        split[0],
        lighthouse,
        split_geodesic_steps,
        cert_geodesic_steps,
        out_factors,
        unresolved_composites,
        uncertified_primes,
        proof_modes,
        mult,
    )
    factor_rough_cofactor(
        split[1],
        lighthouse,
        split_geodesic_steps,
        cert_geodesic_steps,
        out_factors,
        unresolved_composites,
        uncertified_primes,
        proof_modes,
        mult,
    )


def _refine_coprime_cores(
    f_counts: Counter,
    unresolved_comp: Counter,
    lighthouse: PrimorialLighthouseTree,
    split_steps: int,
    cert_steps: int,
    uncertified_primes: Counter,
    proof_modes: List[str],
) -> None:
    """Strips known primes and pairwise GCDs from unresolved composite cores."""
    changed = True
    while changed and unresolved_comp:
        changed = False
        for u in list(unresolved_comp.keys()):
            mult = unresolved_comp[u]
            for p in list(f_counts.keys()):
                if u % p == 0:
                    del unresolved_comp[u]
                    cur = u
                    exp_p = 0
                    while cur % p == 0:
                        cur //= p
                        exp_p += 1
                    f_counts[p] += exp_p * mult
                    if cur > 1:
                        factor_rough_cofactor(
                            cur,
                            lighthouse,
                            split_steps,
                            cert_steps,
                            f_counts,
                            unresolved_comp,
                            uncertified_primes,
                            proof_modes,
                            mult,
                        )
                    changed = True
                    break
            if changed:
                break

        keys = list(unresolved_comp.keys())
        for i in range(len(keys)):
            if changed:
                break
            for j_idx in range(i + 1, len(keys)):
                u1, u2 = keys[i], keys[j_idx]
                g = math.gcd(u1, u2)
                if g > 1:
                    m1 = unresolved_comp.pop(u1)
                    m2 = unresolved_comp.pop(u2)
                    for part, m_val in ((g, m1 + m2), (u1 // g, m1), (u2 // g, m2)):
                        if part > 1:
                            factor_rough_cofactor(
                                part,
                                lighthouse,
                                split_steps,
                                cert_steps,
                                f_counts,
                                unresolved_comp,
                                uncertified_primes,
                                proof_modes,
                                m_val,
                            )
                    changed = True
                    break


def decompose_target_int(
    n: int,
    lighthouse: PrimorialLighthouseTree,
    anchor_A: int = 120,
    filter_W: int = 30,
    split_geodesic_steps: int = 65_536,
    cert_geodesic_steps: int = 131_072,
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
            factors_fully_split=True,
            primality_proof_mode=None,
            factors=(),
            unsplit_cubic_semiprimes=(),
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
            omega_min=0,
            omega_max=0,
            big_omega_min=0,
            big_omega_max=0,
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
    unresolved_comp: Counter[int] = Counter()
    uncertified_primes: Counter[int] = Counter()
    proof_modes: List[str] = ["LIGHTHOUSE_TABLE"] if (rem == 1 and len(peeled) == 1) else []

    if rem > 1:
        factor_rough_cofactor(
            rem,
            lighthouse,
            split_geodesic_steps,
            cert_geodesic_steps,
            f_counts,
            unresolved_comp,
            uncertified_primes,
            proof_modes,
            1,
        )
        if unresolved_comp:
            _refine_coprime_cores(
                f_counts,
                unresolved_comp,
                lighthouse,
                split_geodesic_steps,
                cert_geodesic_steps,
                uncertified_primes,
                proof_modes,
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

    omega_min = omega_max = len(fac_tuple)
    big_omega_min = big_omega_max = sum(e for _, e in fac_tuple)

    # Separate Cubic-Frontier semiprimes (u < q_next^3 -> EXACT RSC & species!)
    # from deep composite cores (u >= q_next^3 -> bounded [2, max_d] factors)
    cubic_semiprimes: List[Tuple[str, int]] = []
    deep_composites: List[Tuple[str, int]] = []
    for u, mult in sorted(unresolved_comp.items()):
        if u < lighthouse.cubic_frontier:
            # Proven composite + non-square + all prime factors >= q_next + u < q_next^3
            # => u = p1 * p2 (p1 < p2) with 100% mathematical certainty!
            cubic_semiprimes.append((str(u), mult))
            omega_min += 2
            omega_max += 2
            big_omega_min += 2 * mult
            big_omega_max += 2 * mult
            if mult == 1:
                R *= u
                k += 2
            elif (mult & 1) == 0:
                b_i = mult // 2
                S *= u**b_i
                j += 2
                j0 += 2
                B += 2 * b_i
            else:
                b_i = (mult - 3) // 2
                C *= u
                ell += 2
                if b_i > 0:
                    S *= u**b_i
                    j += 2
                    s += 2
                    B += 2 * b_i
        else:
            deep_composites.append((str(u), mult))
            max_d = lighthouse.max_rough_omega(u)
            omega_min += 2
            omega_max += max_d
            big_omega_min += 2 * mult
            big_omega_max += max_d * mult

    uncert_list: List[Tuple[str, int]] = []
    for u_p, mult in sorted(uncertified_primes.items()):
        uncert_list.append((str(u_p), mult))
        max_d = lighthouse.max_rough_omega(u_p)
        omega_min += 1
        omega_max += max_d
        big_omega_min += mult
        big_omega_max += max_d * mult

    fully_split = not cubic_semiprimes and not deep_composites and not uncert_list
    certified_exact = not deep_composites and not uncert_list
    if certified_exact:
        assert R * (S * S) * (C * C * C) == n, f"RSC mismatch at n={n}"

    if uncert_list:
        sp13 = "UNCERTIFIED_PRIME_HORIZON"
    elif deep_composites:
        sp13 = "PARTIAL_COMPOSITE_HORIZON"
    else:
        sp13 = classify_13_species(k, j0, ell, s, B)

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

    p_mode = proof_modes[-1] if (sp13 == "P-A" and proof_modes) else None
    lpf = fac_tuple[0][0] if (fac_tuple and (fully_split or fac_tuple[0][0] <= lighthouse.limit)) else None
    gpf = fac_tuple[-1][0] if fully_split and fac_tuple else None

    return TargetedSpeciesRecord(
        n=str(n),
        bit_length=n.bit_length(),
        digits=len(str(n)),
        certified_exact=certified_exact,
        factors_fully_split=fully_split,
        primality_proof_mode=p_mode,
        factors=fac_tuple,
        unsplit_cubic_semiprimes=tuple(cubic_semiprimes),
        unresolved_composite_cores=tuple(deep_composites),
        uncertified_prime_candidates=tuple(uncert_list),
        R=str(R),
        S=str(S),
        C=str(C),
        k=k,
        j=j,
        j0=j0,
        ell=ell,
        s=s,
        B=B,
        omega_min=omega_min,
        omega_max=omega_max,
        big_omega_min=big_omega_min,
        big_omega_max=big_omega_max,
        species_13=sp13,
        pure_pk=pure_pk,
        indexed_tag=tag,
        cc07_sqc_relation=cc07,
        pseudo_rank_A=k + B + 2 * ell,
        pseudo_rank_B=k + ell + (1 if (B + ell) > 0 else 0),
        lpf=lpf,
        gpf=gpf,
        wave_index_t=str(t_wave),
        wave_slot_r=r_slot,
        coprime_to_W=coprime_w,
        chi4=chi4,
        elapsed_ms=round((time.perf_counter() - t0) * 1000.0, 3),
    )


# ---------------------------------------------------------------------------
# 6. Zero-Scan Targeted MUR / Goldbach Slice + Wheel-Screened K_min Prover
# ---------------------------------------------------------------------------
def _slot_proper_incidence_bounds(
    L_val: int,
    U_val: int,
    rec_L: TargetedSpeciesRecord,
    rec_U: TargetedSpeciesRecord,
    lighthouse: PrimorialLighthouseTree,
) -> Tuple[int, int]:
    """
    Computes exact [m_min, m_max] proper prime-divisor ray hits on (L, U),
    checking cross-mirror gcd(u_L, u_U) so shared primes dividing E are never
    falsely assumed disjoint.
    """
    prop_known: Set[int] = {p for p, _ in rec_L.factors if p < L_val} | {
        p for p, _ in rec_U.factors if p < U_val
    }
    cores_L = [int(u) for u, _ in rec_L.unsplit_cubic_semiprimes] + [
        int(u) for u, _ in rec_L.unresolved_composite_cores
    ]
    cores_U = [int(u) for u, _ in rec_U.unsplit_cubic_semiprimes] + [
        int(u) for u, _ in rec_U.unresolved_composite_cores
    ]
    uncert_L = [int(u) for u, _ in rec_L.uncertified_prime_candidates]
    uncert_U = [int(u) for u, _ in rec_U.uncertified_prime_candidates]

    add_min = 0
    add_max = 0
    for u in cores_L:
        w_min = 2
        w_max = 2 if u < lighthouse.cubic_frontier else lighthouse.max_rough_omega(u)
        add_min += w_min
        add_max += w_max

    for u_right in cores_U:
        w_min = 2
        w_max = (
            2
            if u_right < lighthouse.cubic_frontier
            else lighthouse.max_rough_omega(u_right)
        )
        # Deduct potential shared prime divisors if gcd(u_left, u_right) > 1
        shared_max = 0
        for u_left in cores_L:
            g = math.gcd(u_left, u_right)
            if g > 1:
                shared_max += (
                    1 if g < lighthouse.sq_frontier else lighthouse.max_rough_omega(g)
                )
        add_min += max(0, w_min - shared_max)
        add_max += w_max

    for u_cand, endpoint_val in [(x, L_val) for x in uncert_L] + [
        (x, U_val) for x in uncert_U
    ]:
        # If u_cand == endpoint_val and happens to be prime, it contributes 0 proper hits;
        # if composite or a proper cofactor, up to max_rough_omega(u_cand) hits.
        if u_cand < endpoint_val:
            add_min += 1
        add_max += lighthouse.max_rough_omega(u_cand)

    base = len(prop_known)
    return base + add_min, base + add_max


def find_certified_k_min_above(
    E: int,
    k_from: int,
    lighthouse: PrimorialLighthouseTree,
    cert_geodesic_steps: int = 131_072,
    max_extra_steps: int = 250_000,
) -> Tuple[Optional[int], Optional[Tuple[str, str]], Optional[Tuple[str, str]]]:
    """Fast wheel + Fermat + BLS75-certified scan when K_min(E) > radius_max."""
    M = E // 2
    wheel = lighthouse.fast_odd_wheel
    K = k_from if ((M - k_from) & 1) == 1 else k_from + 1
    steps = 0
    while K <= M - 3 and steps < max_extra_steps:
        steps += 1
        L_val = M - K
        U_val = M + K
        if (
            (L_val <= 1993 or math.gcd(L_val, wheel) == 1)
            and (U_val <= 1993 or math.gcd(U_val, wheel) == 1)
            and pow(2, L_val - 1, L_val) == 1
            and pow(2, U_val - 1, U_val) == 1
        ):
            ok_L, _, mode_L = certify_prime_bls75(
                L_val, lighthouse, max_geodesic_steps=cert_geodesic_steps
            )
            if ok_L:
                ok_U, _, mode_U = certify_prime_bls75(
                    U_val, lighthouse, max_geodesic_steps=cert_geodesic_steps
                )
                if ok_U:
                    return K, (str(L_val), str(U_val)), (mode_L, mode_U)
        K += 2
    return None, None, None


def inspect_targeted_even_mur(
    E: int,
    lighthouse: PrimorialLighthouseTree,
    radius_max: int = 300,
    anchor_A: int = 120,
    filter_W: int = 30,
    slice_geodesic_steps: int = 32_768,
    cert_geodesic_steps: int = 131_072,
) -> Dict[str, object]:
    if E < 6 or (E & 1) != 0:
        raise ValueError(f"Expected even target E >= 6, got {E}")
    t0 = time.perf_counter()
    M = E // 2
    q_E = lighthouse.first_missing_odd_prime(E)
    qE_sq = q_E * q_E

    # 1. Adaptive q_E^2 Shield Frontier Window
    qE_pairs: List[Tuple[int, str, str]] = []
    for p_low in lighthouse.primes[1:]:
        if p_low >= qE_sq or p_low > M:
            break
        if E % p_low == 0 and p_low != M:
            continue
        U_cand = E - p_low
        if U_cand <= 1993 or math.gcd(U_cand, lighthouse.fast_odd_wheel) == 1:
            ok_u, _, mode_u = certify_prime_bls75(
                U_cand, lighthouse, max_geodesic_steps=cert_geodesic_steps
            )
            if ok_u:
                qE_pairs.append((p_low, str(U_cand), mode_u))

    # 2. Midpoint Symmetric Slice: P2 = M - K, P1 = M + K
    k_start = 0 if (M & 1) == 1 else 1
    k_limit = min(radius_max, M - 3)
    k_min: Optional[int] = None
    k_min_pair: Optional[Tuple[str, str]] = None
    k_min_modes: Optional[Tuple[str, str]] = None
    midpoint_pairs: List[Tuple[int, str, str]] = []
    local_13x13: Dict[str, Counter[str]] = defaultdict(Counter)

    A_slice = G_slice = 0
    I_min = I_max = R_min = R_max = 0
    cubic_semiprime_slots = 0
    partial_composite_slots = 0
    uncertified_prime_slots = 0

    for K in range(k_start, k_limit + 1, 2):
        L_val = M - K
        U_val = M + K
        rec_L = decompose_target_int(
            L_val, lighthouse, anchor_A, filter_W, slice_geodesic_steps, cert_geodesic_steps
        )
        rec_U = (
            rec_L
            if K == 0
            else decompose_target_int(
                U_val, lighthouse, anchor_A, filter_W, slice_geodesic_steps, cert_geodesic_steps
            )
        )
        if E <= lighthouse.quartic_frontier:
            assert rec_L.certified_exact and rec_U.certified_exact

        if rec_L.unsplit_cubic_semiprimes or rec_U.unsplit_cubic_semiprimes:
            cubic_semiprime_slots += 1
        if rec_L.unresolved_composite_cores or rec_U.unresolved_composite_cores:
            partial_composite_slots += 1
        if rec_L.uncertified_prime_candidates or rec_U.uncertified_prime_candidates:
            uncertified_prime_slots += 1

        sp_L, sp_U = rec_L.species_13, rec_U.species_13
        local_13x13[sp_L][sp_U] += 1
        A_slice += 1

        if K == 0:
            m_lo = rec_L.omega_min if sp_L != "P-A" else 0
            m_hi = rec_L.omega_max if sp_L != "P-A" else 0
        else:
            m_lo, m_hi = _slot_proper_incidence_bounds(
                L_val, U_val, rec_L, rec_U, lighthouse
            )

        I_min += m_lo
        I_max += m_hi
        if m_lo >= 1:
            R_min += m_lo - 1
        if m_hi >= 1:
            R_max += m_hi - 1

        if sp_L == "P-A" and sp_U == "P-A":
            G_slice += 1
            midpoint_pairs.append((K, str(L_val), str(U_val)))
            if k_min is None:
                k_min = K
                k_min_pair = (str(L_val), str(U_val))
                k_min_modes = (
                    rec_L.primality_proof_mode or "EXACT",
                    rec_U.primality_proof_mode or "EXACT",
                )

    incidence_exact = (I_min == I_max) and (uncertified_prime_slots == 0)
    if uncertified_prime_slots == 0:
        assert G_slice + I_min == A_slice + R_min
        assert G_slice + I_max == A_slice + R_max

    # 3. Automatic BLS75-certified K_min scan if K_min > radius_max
    if k_min is None and k_limit < M - 3:
        k_min, k_min_pair, k_min_modes = find_certified_k_min_above(
            E, k_limit + 2, lighthouse, cert_geodesic_steps=cert_geodesic_steps
        )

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
        "K_min_proof_modes": k_min_modes,
        "midpoint_slice_goldbach_pairs": len(midpoint_pairs),
        "horizon_diagnostics": {
            "cubic_semiprime_closed_slots": cubic_semiprime_slots,
            "partial_composite_horizon_slots": partial_composite_slots,
            "uncertified_prime_candidate_slots": uncertified_prime_slots,
            "species_100pct_exact_in_slice": (
                partial_composite_slots == 0 and uncertified_prime_slots == 0
            ),
            "incidence_exact": incidence_exact,
        },
        "local_incidence_redundancy": {
            "A_slice": A_slice,
            "G_slice": G_slice,
            "I_slice": I_min,
            "R_slice": R_min,
            "I_slice_bounds": [I_min, I_max],
            "R_slice_bounds": [R_min, R_max],
            "identity_holds_at_bounds": (
                uncertified_prime_slots == 0 and (G_slice + I_min == A_slice + R_min)
            ),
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
    # 1. 21-digit 85th record-gap prime endpoints
    p85_lo = 101412319996363309069
    p85_hi = 101412319996363310923
    r_lo = decompose_target_int(p85_lo, lighthouse)
    r_hi = decompose_target_int(p85_hi, lighthouse)
    assert r_lo.certified_exact and r_lo.species_13 == "P-A"
    assert r_hi.certified_exact and r_hi.species_13 == "P-A"

    # 2. 43-digit Morrison N+1 / BLS75 test: q1 >= 2^74 (~1.89e22), cand >= 2^140 (~1.39e42)
    q1 = 0
    for m_q in range(1, 500):
        cand_q = (1 << 74) * m_q + 1
        if certify_prime_bls75(cand_q, lighthouse)[0]:
            q1 = cand_q
            break
    assert q1 > 10**22
    p_morrison = 0
    mode_morrison = ""
    for k_mul in range(1, 500):
        cand = (1 << 66) * k_mul * q1 - 1
        ok_m, _, m_mode = certify_prime_bls75(cand, lighthouse)
        if ok_m:
            p_morrison, mode_morrison = cand, m_mode
            break
    assert p_morrison > 10**42 and mode_morrison in (
        "MORRISON_N_PLUS_1",
        "BLS75_COMBINED_N2_MINUS_1",
    )

    # 3. Cubic-Frontier Semiprime Closure test (0 geodesic steps -> still 100% exact RSC!)
    u_semi = 1_000_003 * 10_000_019  # ~10^13 < q_next^3 (~1.56e16)
    r_semi = decompose_target_int(u_semi, lighthouse, split_geodesic_steps=0)
    assert r_semi.certified_exact and not r_semi.factors_fully_split
    assert r_semi.species_13 == "P-B" and r_semi.pure_pk == "Pure P-2"

    # 4. Deep Composite Witness-Separation test (>= q_next^3 with 0 geodesic steps)
    u_deep = 1_000_003 * 10_000_019 * 100_000_007  # ~10^21 > q_next^3
    r_deep = decompose_target_int(u_deep, lighthouse, split_geodesic_steps=0)
    assert not r_deep.certified_exact
    assert r_deep.species_13 == "PARTIAL_COMPOSITE_HORIZON"
    assert len(r_deep.uncertified_prime_candidates) == 0
    assert (r_deep.omega_min, r_deep.omega_max) == (2, 3)

    # 5. 21-digit Fibonacci MUR E = 2 * F_96
    E_fib96 = 2 * fibonacci_val(96)
    mur_fib = inspect_targeted_even_mur(E_fib96, lighthouse, radius_max=150)
    assert mur_fib["exact_K_min"] == 109
    assert mur_fib["horizon_diagnostics"]["incidence_exact"]

    print(
        f"HARDENED 5iBER SELF-TEST PASS (B={lighthouse.limit:,}, "
        f"q_next^2={lighthouse.sq_frontier:,}, q_next^3={lighthouse.cubic_frontier:,}):\n"
        f"  - Certified 21d record-gap primes ({r_lo.primality_proof_mode}, {r_lo.elapsed_ms} ms)\n"
        f"  - Certified {len(str(p_morrison))}d prime via {mode_morrison}: {p_morrison}\n"
        f"  - Verified Cubic-Frontier exact closure (u={u_semi} -> {r_semi.species_13}, {r_semi.pure_pk})\n"
        f"  - Verified Witness Separation on deep 3-prime core (omega in [{r_deep.omega_min}, {r_deep.omega_max}])\n"
        f"  - Solved 21d Fibonacci MUR E=2*F_96: K_min={mur_fib['exact_K_min']} ({mur_fib['elapsed_ms']} ms)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Hardened Zero-Scan Targeted 5iBER Resolver (BLS75 + Witness Separation)"
    )
    parser.add_argument("--self-test", action="store_true", help="Run hardened verification suite")
    parser.add_argument("--lighthouse-b", type=int, default=250_000, help="Lighthouse prime bound B")
    parser.add_argument("--geodesic-steps", type=int, default=65_536, help="Geodesic steps for --target-int")
    parser.add_argument("--slice-geodesic-steps", type=int, default=32_768, help="Geodesic steps in MUR slice")
    parser.add_argument("--target-int", type=int, nargs="*", help="Decompose specific large integer(s)")
    parser.add_argument("--target-window", type=int, nargs=2, metavar=("LO", "HI"), help="Decompose [LO, HI]")
    parser.add_argument("--all-integers", action="store_true", help="Include evens in --target-window")
    parser.add_argument("--target-even", type=int, nargs="*", help="Targeted Goldbach/MUR on large even E")
    parser.add_argument("--fib-even", type=int, nargs="*", help="Targeted Goldbach/MUR on E = 2 * F_n")
    parser.add_argument("--radius-max", type=int, default=300, help="Max midpoint radius K in slice")
    parser.add_argument("--out-dir", type=Path, default=Path("5iber_targeted_ledger"), help="Output dir")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    t_init = time.perf_counter()
    lighthouse = PrimorialLighthouseTree(limit=args.lighthouse_b)
    init_ms = (time.perf_counter() - t_init) * 1000.0
    print(
        f"Primorial Lighthouse ready in {init_ms:.1f} ms: "
        f"B={lighthouse.limit:,} ({len(lighthouse.primes):,} primes, "
        f"q_next^2={lighthouse.sq_frontier:,}, q_next^3={lighthouse.cubic_frontier:,})"
    )

    has_action = any([args.target_int, args.target_window, args.target_even, args.fib_even])
    if args.self_test or not has_action:
        run_self_tests(lighthouse)

    if args.target_int:
        out_recs = []
        for val in args.target_int:
            rec = decompose_target_int(
                val, lighthouse, split_geodesic_steps=args.geodesic_steps
            )
            out_recs.append(asdict(rec))
            print(
                f"\nn={rec.n} ({rec.digits}d, {rec.bit_length}b) -> {rec.species_13}"
                f"{f' ({rec.pure_pk})' if rec.pure_pk else ''}"
                f"{f' [{rec.primality_proof_mode}]' if rec.primality_proof_mode else ''} | "
                f"{rec.indexed_tag} | exact={rec.certified_exact} | "
                f"omega=[{rec.omega_min},{rec.omega_max}] | {rec.elapsed_ms} ms"
            )
        p = args.out_dir / "targeted_integers.json"
        p.write_text(json.dumps(out_recs, indent=2), encoding="utf-8")
        print(f"Saved -> {p}")

    if args.target_window:
        lo, hi = args.target_window
        start = lo if (args.all_integers or (lo & 1) == 1) else lo + 1
        step = 1 if args.all_integers else 2
        recs = [
            decompose_target_int(x, lighthouse, split_geodesic_steps=args.geodesic_steps)
            for x in range(start, hi + 1, step)
        ]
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
        rep = inspect_targeted_even_mur(
            E,
            lighthouse,
            radius_max=args.radius_max,
            slice_geodesic_steps=args.slice_geodesic_steps,
        )
        tag = str(E) if len(str(E)) <= 24 else f"digits{len(str(E))}_{str(E)[:12]}"
        p = args.out_dir / f"targeted_mur_{tag}.json"
        p.write_text(json.dumps(rep, indent=2), encoding="utf-8")
        hd = rep["horizon_diagnostics"]
        ir = rep["local_incidence_redundancy"]
        print(
            f"\nTargeted MUR E={rep['even_target_E']} ({rep['digits']}d): "
            f"q_E={rep['first_missing_odd_prime_qE']}, "
            f"q_E^2 pairs={len(rep['qE_frontier_certified_pairs'])}, "
            f"K_min={rep['exact_K_min']} {rep['K_min_proof_modes']} -> {rep['K_min_pair']} | "
            f"I_bounds={ir['I_slice_bounds']}, incidence_exact={hd['incidence_exact']} "
            f"({rep['elapsed_ms']} ms)"
        )
        print(f"Saved -> {p}")


if __name__ == "__main__":
    main()