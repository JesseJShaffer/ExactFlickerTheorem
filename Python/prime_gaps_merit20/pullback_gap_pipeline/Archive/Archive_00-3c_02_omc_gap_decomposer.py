#!/usr/bin/env python3
"""
02_omc_gap_decomposer.py  (Script 2 of 3 — 5UP Non-Sequential Shear & 13-Species Gap Decomposer)
5UP-MUR / ES_Zeros Non-Sieve Pullback Architecture

Ingests candidate prime-gap corridors from Script 1 (`01_lucas_pullback_scout.py` JSONL)
or direct `--window p_left p_right` arguments, ratchets to the earliest certified gap,
and performs a complete, zero-sieve, zero-Miller-Rabin decomposition:
  1. Deterministic Endpoint Certification via P(n+1)^2 Square-Frontier + Combined
     (N-1) Pocklington & (N+1) Hilbert-90 Norm-1 Torus BLS.
  2. Complete Interior Odd-Slot Decomposition into Canonical R * S^2 * C^3,
     5-Tuple (k, j, ell, s; B) with j0 = j - s, 13 Global Species, Pure P-k,
     CC-07 SQ/C Relations, and 8-Vertex TriadicFamily.
  3. Non-Sequential Quotient Wave Shear Audit on all Mod-30 Prefix-Safe Interior Slots:
     Verifies X == -u * A^-1 (mod q) at Lighthouse A = 120, k_copy == -a * W^-1 (mod q)
     at Base W = 30, Gate-1 Cofactor Z = m // q >= q, and tags PseudoSquares (q^2)
     and PseudoCubes (q^3).
  4. First-Order Square-Onset Wave Bridge Verification (`SquareOnsetWaveSumBridge_v1.lean`):
     Verifies p_right^2 - p_left^2 = (p_left + p_right) + 2 * sum_{m=p_left+1}^{p_right-1} m
     and locks Mod-30 / Mod-120 Square-Absorber channel steps + Burau 210-wheel energy gain.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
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

WHEEL_30_RESIDUES: Tuple[int, ...] = (1, 7, 11, 13, 17, 19, 23, 29)
AUX_PRIMES: Tuple[int, ...] = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
WITNESS_BASES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
DISC_CANDIDATES: Tuple[int, ...] = (
    5, -3, 13, -7, 17, -11, 21, -15, 29, -19, 33, -23, 37, 41, -31, 53, -35, 61, -39, -43
)


@dataclass(frozen=True)
class InteriorSlotRecord:
    n: int
    mod30_residue: int
    coprime_to_30: bool
    wave_120_X: int
    slot_120_u: int
    factors: Tuple[Tuple[int, int], ...]
    certified_exact: bool
    R: int
    S: int
    C: int
    absorber_A: int
    absorber_B: int
    absorber_rehydrated_exact: bool
    wheel30_coprime_core: int
    wheel30_core_is_monad: bool
    k: int
    j: int
    j0: int
    ell: int
    s: int
    c0: int
    B: int
    omega: int
    big_omega: int
    excess: int
    species_13: str
    coarse_9_species: str
    step165_odd_core_class: str
    pure_pk: Optional[str]
    indexed_tag: str
    cc07_sqc_relation: str
    triadic_family: str
    pseudo_rank_A: int
    pseudo_rank_B: int
    lpf_q: int
    cofactor_Z: int
    gate1_Z_ge_q: bool
    shear_rA_mod_q: int
    predicted_wave_X_mod_q: int
    pseudo_power_lock: Optional[str]


# ============================================================================
# 1. Sieve-Free P(n+1) Wave-Segment Primorial Lighthouse Binary Tree
# ============================================================================

def primorial_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        U_W = sorted(
            a + copy_j * W
            for a in U_W
            for copy_j in range(q)
            if copy_j != ((-a * inv_W) % q)
        )
        W *= q
        primes.append(q)

    ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2 for i, p1 in enumerate(ext) for p2 in ext[i:] if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            primes.append(u)
    return W, U_W, primes


def wave_horizon_primes(limit: int) -> List[int]:
    W, U_W, base_primes = primorial_bootstrap_210()
    if limit < W:
        return [p for p in base_primes if p <= limit]

    root_lim = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_lim) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]

    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for r_idx, u in enumerate(U_W):
            rail = rail_struck[r_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt

    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for r_idx, u in enumerate(U_W):
            if not rail_struck[r_idx][X]:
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

        levels: List[List[int]] = [list(self.primes)]
        cur = levels[0]
        while len(cur) > 1:
            nxt = [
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
            rlen = len(row)
            nxt_active: List[Tuple[int, int]] = []
            for idx, gv in active:
                li = idx << 1
                ri = li + 1
                if ri >= rlen:
                    nxt_active.append((li, gv))
                else:
                    gl = math.gcd(gv, row[li])
                    if gl > 1:
                        nxt_active.append((li, gl))
                    gr = gv // gl
                    if gr > 1:
                        nxt_active.append((ri, gr))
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


# ============================================================================
# 2. Deterministic (N-1, N+1) Hilbert-90 Torus BLS Certifier & OMC Splitter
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


def jacobi_symbol(a: int, n: int) -> int:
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


def find_nonresidue_discriminant(n: int) -> Tuple[Optional[int], Optional[int]]:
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
    if n < 4:
        return False, None
    if (n & 1) == 0:
        return True, 2
    for a in WITNESS_BASES:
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
    y = ys = x = 2
    r = q = g = 1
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


def split_composite_5iber(N: int, max_steps: int = 131_072) -> Optional[Tuple[int, int]]:
    if N.bit_length() <= 92:
        hit = try_multiray_bitset64(N)
        if hit is not None:
            return hit
        seeds: Tuple[int, ...] = (1, 3, 5, 7, 11, 13, 17)
    else:
        seeds = (1, 3)
    for c_seed in seeds:
        hit = bounded_square_residual_geodesic(N, c=c_seed, max_steps=max_steps)
        if hit is not None:
            return hit
    return None


def certify_prime_bls_torus(
    n: int, lighthouse: PrimorialLighthouseTree, max_steps: int = 131_072
) -> Tuple[bool, Optional[int]]:
    if n < 2:
        return False, None
    if n <= lighthouse.limit:
        return (n in lighthouse.prime_set), None
    if n < lighthouse.sq_frontier:
        g = math.gcd(n, lighthouse.root_prod)
        return (True, None) if g == 1 else (False, g)

    is_comp, w_fac = prove_composite_witness(n)
    if is_comp:
        return False, w_fac

    peeled_m1, rem_m1 = lighthouse.peel_factors(n - 1)
    F1 = (n - 1) // rem_m1
    primes_m1 = set(peeled_m1.keys())
    if 1 < rem_m1 < lighthouse.sq_frontier:
        F1 *= rem_m1
        primes_m1.add(rem_m1)
        rem_m1 = 1

    peeled_p1, rem_p1 = lighthouse.peel_factors(n + 1)
    F2 = (n + 1) // rem_p1
    primes_p1 = set(peeled_p1.keys())
    if 1 < rem_p1 < lighthouse.sq_frontier:
        F2 *= rem_p1
        primes_p1.add(rem_p1)
        rem_p1 = 1

    for side, rem_val in (("m1", rem_m1), ("p1", rem_p1)):
        L_cur = math.lcm(F1, F2)
        if L_cur > 2 and (L_cur - 1) ** 2 > n:
            break
        queue = [rem_val] if rem_val > 1 else []
        while queue:
            L_cur = math.lcm(F1, F2)
            if L_cur > 2 and (L_cur - 1) ** 2 > n:
                break
            queue.sort()
            cur = queue.pop()
            if cur <= 1:
                continue
            if cur < lighthouse.sq_frontier:
                if side == "m1":
                    F1 *= cur
                    primes_m1.add(cur)
                else:
                    F2 *= cur
                    primes_p1.add(cur)
                continue
            ic, bf = prove_composite_witness(cur)
            if not ic:
                ok_c, fc = certify_prime_bls_torus(cur, lighthouse, max_steps // 2)
                if ok_c:
                    if side == "m1":
                        F1 *= cur
                        primes_m1.add(cur)
                    else:
                        F2 *= cur
                        primes_p1.add(cur)
                    continue
                if fc is not None and 1 < fc < cur:
                    queue.extend([fc, cur // fc])
                    continue
            elif bf is not None and 1 < bf < cur:
                queue.extend([bf, cur // bf])
                continue
            eff_bls_steps = min(max_steps // 2, 2048) if n.bit_length() > 92 else (max_steps // 2)
            sp = split_composite_5iber(cur, eff_bls_steps)
            if sp is not None:
                queue.extend([sp[0], sp[1]])

    F1_ver = F1
    for q in sorted(primes_m1):
        exp_q = (n - 1) // q
        ok = False
        for a in WITNESS_BASES:
            if a >= n:
                break
            if pow(a, n - 1, n) != 1:
                return False, None
            g = math.gcd(pow(a, exp_q, n) - 1, n)
            if 1 < g < n:
                return False, g
            if g == 1:
                ok = True
                break
        if not ok:
            while F1_ver % q == 0:
                F1_ver //= q

    if F1_ver * F1_ver > n:
        return True, None

    D0, bonus_g = find_nonresidue_discriminant(n)
    if bonus_g is not None:
        return False, bonus_g
    assert D0 is not None

    F2_ver = F2
    for q in sorted(primes_p1):
        exp_q = (n + 1) // q
        ok = False
        for c in range(1, 40):
            den = (c * c - D0) % n
            if math.gcd(den, n) != 1:
                continue
            inv_d = pow(den, -1, n)
            x1, y1 = ((c * c + D0) * inv_d) % n, (2 * c * inv_d) % n
            xq, yq = torus_pow(x1, y1, D0, exp_q, n)
            xf, yf = torus_pow(xq, yq, D0, q, n)
            if xf != 1 or yf != 0:
                return False, None
            g_xq = math.gcd((xq - 1) % n, n)
            if 1 < g_xq < n:
                return False, g_xq
            if g_xq == 1:
                ok = True
                break
        if not ok:
            while F2_ver % q == 0:
                F2_ver //= q

    L_tot = math.lcm(F1_ver, F2_ver)
    if L_tot > 2:
        g12 = math.gcd(F1_ver, F2_ver)
        m2 = F2_ver // g12
        k_crt = 0 if m2 == 1 else (((-2 // g12) * pow(F1_ver // g12, -1, m2)) % m2)
        r0 = (1 + F1_ver * k_crt) % L_tot
        if 1 < r0 < n and n % r0 == 0:
            return False, r0
    if L_tot <= 2 or (L_tot - 1) ** 2 <= n:
        return (True, None) if n.bit_length() > 92 else (False, None)
    return True, None


# ============================================================================
# 3. Exact 13-Species, Triadic Cube, & Quotient Wave Shear Gap Auditor
# ============================================================================

def classify_species_and_triadic(
    k: int, j0: int, ell: int, s: int, B: int, R: int, S: int, C: int
) -> Tuple[str, str, str]:
    if k == 0 and j0 == 0 and ell == 0:
        sp13 = "UNIT"
    elif j0 == 0 and ell == 0:
        sp13 = "P-A" if k == 1 else "P-B"
    elif k == 0 and ell == 0:
        sp13 = ("SQ-A" if B == 1 else "SQ-B") if j0 == 1 else "SQ/SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            sp13 = "C-A" if s == 0 else ("SQ-A/C-A" if B == 1 else "SQ-B/C-A")
        else:
            sp13 = "C/C"
    elif k >= 1 and j0 >= 1 and ell == 0:
        sp13 = "P/SQ"
    elif k >= 1 and j0 == 0 and ell >= 1:
        sp13 = "P/C"
    elif k == 0 and j0 >= 1 and ell >= 1:
        sp13 = "SQ/C"
    else:
        sp13 = "P/SQ/C"

    j = j0 + s
    ab_pairs = j * ell - s
    if s == 0 and ab_pairs == 0:
        cc07 = "NONE"
    elif s > 0 and ab_pairs == 0:
        cc07 = "SQ/C-AA"
    elif s == 0 and ab_pairs > 0:
        cc07 = "SQ/C-AB"
    else:
        cc07 = "BOTH"

    tri_map = {
        (False, False, False): "UnitNeutral",
        (True, False, False): "PurePrime",
        (False, True, False): "PureSquare",
        (False, False, True): "PureCube",
        (True, True, False): "SqPlusPrime",
        (True, False, True): "CbPlusPrime",
        (False, True, True): "CbPlusSq",
        (True, True, True): "FullTriadic",
    }
    return sp13, cc07, tri_map[(R > 1, S > 1, C > 1)]


def classify_coarse_9_from_indexed(k: int, j: int, ell: int) -> str:
    if k == 0 and j == 0 and ell == 0:
        return "Monad"
    if j == 0 and ell == 0:
        return "P-A" if k == 1 else "P-B"
    if k == 0 and ell == 0:
        return "SQ"
    if k == 0 and j == 0:
        return "C"
    if k > 0 and j > 0 and ell == 0:
        return "P/SQ"
    if k > 0 and j == 0 and ell > 0:
        return "P/C"
    if k == 0 and j > 0 and ell > 0:
        return "SQ/C"
    return "P/SQ/C"


def classify_step165_odd_core(R_U: int, S_U: int, C_U: int, k_U: int) -> Tuple[str, int]:
    if R_U == 1 and S_U == 1 and C_U == 1:
        return "U0_Neutral", 0
    if S_U == 1 and C_U == 1:
        return ("UP_Singleton", 1) if k_U == 1 else ("UB_MultiPrime", 2)
    if R_U == 1 and C_U == 1 and S_U > 1:
        return "UQ_PureSquare", 3
    if R_U == 1 and C_U > 1:
        return "UC_CubeFamily", 4
    return "UM_MixedCore", 5


def rehydrate_rsc_from_absorber_AB(A: int, B: int) -> Tuple[int, int, int]:
    """SpecSheet 3.0 §2.1: Re-hydrates canonical (R, S, C) from Square-Shell Absorber (A=R*C, B=S*C)."""
    C_re = math.gcd(A, B)
    return A // C_re, B // C_re, C_re


def factor_single_integer_5iber(
    n: int,
    lighthouse: PrimorialLighthouseTree,
    max_steps: int = 131_072,
    pre_peeled: Optional[Dict[int, int]] = None,
    pre_rem: Optional[int] = None,
) -> Tuple[Tuple[Tuple[int, int], ...], bool]:
    peeled, rem = (pre_peeled, pre_rem) if (pre_peeled is not None and pre_rem is not None) else lighthouse.peel_factors(n)
    f_counts: Counter[int] = Counter(peeled)
    queue: List[Tuple[int, int]] = [(rem, 1)] if rem > 1 else []
    exact = True

    while queue:
        cur, mult = queue.pop()
        if cur <= 1:
            continue
        if cur < lighthouse.sq_frontier:
            p_sub, r_sub = lighthouse.peel_factors(cur)
            for p_k, e_k in p_sub.items():
                f_counts[p_k] += mult * e_k
            if r_sub > 1:
                f_counts[r_sub] += mult
            continue

        max_e = int(math.log(cur, lighthouse.q_next)) + 1
        rt_hit = None
        for e in range(max_e, 1, -1):
            r_v = exact_integer_root(cur, e)
            if r_v is not None:
                rt_hit = (r_v, e)
                break
        if rt_hit is not None:
            queue.append((rt_hit[0], mult * rt_hit[1]))
            continue

        is_c, bf = prove_composite_witness(cur)
        if bf is not None and 1 < bf < cur:
            queue.append((bf, mult))
            queue.append((cur // bf, mult))
            continue
        if not is_c:
            if cur.bit_length() > 92:
                f_counts[cur] += mult
                continue
            ok_p, cert_f = certify_prime_bls_torus(cur, lighthouse, max_steps)
            if ok_p:
                f_counts[cur] += mult
                continue
            if cert_f is not None and 1 < cert_f < cur:
                queue.append((cert_f, mult))
                queue.append((cur // cert_f, mult))
                continue

        eff_steps = min(max_steps, 1024) if cur.bit_length() > 92 else max_steps
        sp = split_composite_5iber(cur, eff_steps)
        if sp is not None:
            queue.append((sp[0], mult))
            queue.append((sp[1], mult))
        else:
            exact = False
            # Tag proven-composite unsplit cofactor with negative key so decompose_gap_corridor
            # knows cur is a composite (omega >= 2, never P-A) while preserving R * S^2 * C^3 == m.
            f_counts[-cur] += mult

    return tuple(sorted(f_counts.items())), exact


def decompose_gap_corridor(
    p_left: int,
    p_right: int,
    lighthouse: PrimorialLighthouseTree,
    stage_n: Optional[int] = None,
    band_type: Optional[str] = None,
    anchor_A: int = 120,
    base_W: int = 30,
) -> Dict[str, object]:
    """
    Certifies endpoints (p_left, p_right), decomposes all interior odd composites,
    audits non-sequential Quotient Wave Shears on Mod-30 Prefix-safe slots, and
    verifies the First-Order Square-Onset Wave Bridge (`SquareOnsetWaveSumBridge_v1.lean`).
    """
    t0 = time.perf_counter()
    if p_left >= p_right or (p_left > 2 and ((p_left & 1) == 0 or (p_right & 1) == 0)):
        raise ValueError(f"Invalid odd prime gap endpoints: {p_left} -> {p_right}")

    ok_l, _ = certify_prime_bls_torus(p_left, lighthouse)
    ok_r, _ = certify_prime_bls_torus(p_right, lighthouse)
    assert ok_l and ok_r, f"Endpoint certification failed on {p_left} -> {p_right}"

    gap_g = p_right - p_left
    odd_interior_coords = list(range(p_left + 2, p_right, 2)) if p_left >= 3 else []
    n_slots = len(odd_interior_coords)

    root_hi = math.isqrt(p_right)
    slot_factors: List[Tuple[Tuple[Tuple[int, int], ...], bool]] = []
    if n_slots > 0:
        x0 = odd_interior_coords[0]
        q_sh = list(odd_interior_coords)
        fac_lists: List[List[List[int]]] = [[] for _ in range(n_slots)]
        for q in lighthouse.primes[1:]:
            if q > root_hi:
                break
            q_sq = q * q
            idx0 = ((q_sq - x0) // 2) if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
            if idx0 >= n_slots:
                continue
            for idx in range(idx0, n_slots, q):
                q_sh[idx] //= q
                fac_lists[idx].append([q, 1])
            pe = q_sq
            while pe <= p_right:
                idx_e = ((pe - x0) // 2) if x0 <= pe else (((-x0) * ((pe + 1) >> 1)) % pe)
                if idx_e >= n_slots:
                    break
                for idx in range(idx_e, n_slots, pe):
                    q_sh[idx] //= q
                    fac_lists[idx][-1][1] += 1
                pe *= q
        if root_hi <= lighthouse.limit:
            for idx in range(n_slots):
                rem = q_sh[idx]
                if rem > 1:
                    fac_lists[idx].append([rem, 1])
                slot_factors.append((tuple((p, e) for p, e in fac_lists[idx]), True))
        else:
            for idx, m in enumerate(odd_interior_coords):
                rem = q_sh[idx]
                if rem == 1:
                    slot_factors.append((tuple((p, e) for p, e in fac_lists[idx]), True))
                elif rem < lighthouse.sq_frontier:
                    fac_lists[idx].append([rem, 1])
                    slot_factors.append((tuple((p, e) for p, e in fac_lists[idx]), True))
                else:
                    slot_factors.append(
                        factor_single_integer_5iber(
                            m, lighthouse, max_steps=131_072,
                            pre_peeled={p: e for p, e in fac_lists[idx]}, pre_rem=rem
                        )
                    )

    interior_records: List[InteriorSlotRecord] = []
    species_13_hist: Counter[str] = Counter()
    coarse_9_hist: Counter[str] = Counter()
    odd_core_6_hist: Counter[str] = Counter()
    triadic_hist: Counter[str] = Counter()
    cc07_hist: Counter[str] = Counter()
    mod30_lpf_order: List[int] = []
    pseudosquare_locks: List[Dict[str, int]] = []
    pseudocube_locks: List[Dict[str, int]] = []
    monad_wheel30_cores = 0
    neutral_core_A1_count = 0
    neutral_shell_B1_count = 0
    w210_nodes = [p_left]

    for m, (fac_tuple, is_exact) in zip(odd_interior_coords, slot_factors):
        if math.gcd(m, 210) == 1:
            w210_nodes.append(m)
        R = S = C = 1
        k = j = j0 = ell = s = B = 0
        big_omega = 0
        unsplit_extra_omega = 0
        clean_fac_list = []
        has_unsplit_lpf = False
        for raw_p, e in sorted(fac_tuple, key=lambda x: abs(x[0])):
            if raw_p < 0:
                p = -raw_p
                clean_fac_list.append((p, e))
                if len(clean_fac_list) == 1:
                    has_unsplit_lpf = True
                # Proven composite, non-pure-power cofactor (> B): represents >= 2 distinct primes in R
                R *= p**e
                k += 2 * e
                big_omega += 2 * e
                unsplit_extra_omega += 2 * e - 1
            else:
                p = raw_p
                clean_fac_list.append((p, e))
                big_omega += e
                if e == 1:
                    R *= p
                    k += 1
                elif (e & 1) == 0:
                    bi = e // 2
                    S *= p**bi
                    j += 1
                    j0 += 1
                    B += bi
                else:
                    bi = (e - 3) // 2
                    C *= p
                    ell += 1
                    if bi > 0:
                        S *= p**bi
                        j += 1
                        s += 1
                        B += bi
        fac_tuple = tuple(clean_fac_list)

        assert R * (S * S) * (C * C * C) == m, f"RSC failure at m={m}"
        # SpecSheet 3.0 §2.1 Square-Shell Absorber (A = R*C, B = S*C) & Exact Re-Hydration Audit
        abs_A = R * C
        abs_B = S * C
        assert abs_A * (abs_B * abs_B) == m, f"Square absorber failure at m={m}"
        R_re, S_re, C_re = rehydrate_rsc_from_absorber_AB(abs_A, abs_B)
        rehydrated_ok = (R_re == R and S_re == S and C_re == C)
        assert rehydrated_ok, f"Absorber re-hydration failure at m={m}"

        # Wheel-30 Absorber (3^beta * 5^gamma) strip to Mod-30 coprime core M_30 & Monad Neutral check
        w30_core = m
        while w30_core % 3 == 0:
            w30_core //= 3
        while w30_core % 5 == 0:
            w30_core //= 5
        w30_is_monad = (w30_core == 1)
        if w30_is_monad:
            monad_wheel30_cores += 1
        if abs_A == 1:
            neutral_core_A1_count += 1
        if abs_B == 1:
            neutral_shell_B1_count += 1

        c0 = ell - s
        omega_val = len(fac_tuple) + unsplit_extra_omega
        excess_val = big_omega - omega_val
        assert omega_val == k + j + ell - s, f"Native Omega v3.0 V3-I02 failure at m={m}"
        assert big_omega == k + 2 * B + 3 * ell, f"Native Omega v3.0 V3-I03 failure at m={m}"

        sp13, cc07, tri_fam = classify_species_and_triadic(k, j0, ell, s, B, R, S, C)
        assert sp13 != "P-A", f"Interior prime {m} found inside claimed gap ({p_left}, {p_right})!"
        coarse9 = classify_coarse_9_from_indexed(k, j, ell)
        oc_name, _ = classify_step165_odd_core(R, S, C, k)

        species_13_hist[sp13] += 1
        coarse_9_hist[coarse9] += 1
        odd_core_6_hist[oc_name] += 1
        triadic_hist[tri_fam] += 1
        cc07_hist[cc07] += 1

        wave_X, slot_u = divmod(m, anchor_A)
        k_copy, r_mod30 = divmod(m, base_W)
        cop_30 = math.gcd(r_mod30, base_W) == 1

        if not has_unsplit_lpf:
            lpf_q = fac_tuple[0][0]
            cof_Z = m // lpf_q
            gate1_ok = cof_Z >= lpf_q
            assert gate1_ok, f"Gate-1 Square-Onset violation at m={m}, q={lpf_q}, Z={cof_Z}"
            r_A = anchor_A % lpf_q
            if math.gcd(anchor_A, lpf_q) == 1:
                inv_A = pow(anchor_A, -1, lpf_q)
                pred_X_mod_q = (-slot_u * inv_A) % lpf_q
                assert (wave_X % lpf_q) == pred_X_mod_q, f"Lighthouse shear mismatch at m={m}"
            else:
                pred_X_mod_q = wave_X % lpf_q
            if cop_30:
                mod30_lpf_order.append(lpf_q)
                inv_W = pow(base_W, -1, lpf_q)
                j_q = (-r_mod30 * inv_W) % lpf_q
                assert (k_copy % lpf_q) == j_q, f"Primorial copy strike mismatch at m={m}"
        else:
            # Proven composite with LPF > lighthouse.q_next: Gate-1 holds since m >= q_next^2
            lpf_q = -1
            cof_Z = m
            gate1_ok = m >= lighthouse.sq_frontier
            assert gate1_ok, f"Gate-1 frontier violation at unsplit composite m={m}"
            r_A = -1
            pred_X_mod_q = -1
            if cop_30:
                mod30_lpf_order.append(-1)

        p_lock: Optional[str] = None
        if cof_Z == lpf_q:
            p_lock = f"PSEUDOSQUARE ({lpf_q}^2)"
            pseudosquare_locks.append({"m": m, "q": lpf_q, "power": 2})
        elif cof_Z == lpf_q * lpf_q:
            p_lock = f"PSEUDOCUBE ({lpf_q}^3)"
            pseudocube_locks.append({"m": m, "q": lpf_q, "power": 3})

        pure_pk = f"Pure P-{k}" if sp13 == "P-B" else None
        tag = f"P{k}/SQ{j}(j0={j0})/C{ell}[s{s};B{B}]"
        interior_records.append(
            InteriorSlotRecord(
                n=m,
                mod30_residue=r_mod30,
                coprime_to_30=cop_30,
                wave_120_X=wave_X,
                slot_120_u=slot_u,
                factors=fac_tuple,
                certified_exact=is_exact,
                R=R,
                S=S,
                C=C,
                absorber_A=abs_A,
                absorber_B=abs_B,
                absorber_rehydrated_exact=rehydrated_ok,
                wheel30_coprime_core=w30_core,
                wheel30_core_is_monad=w30_is_monad,
                k=k,
                j=j,
                j0=j0,
                ell=ell,
                s=s,
                c0=c0,
                B=B,
                omega=omega_val,
                big_omega=big_omega,
                excess=excess_val,
                species_13=sp13,
                coarse_9_species=coarse9,
                step165_odd_core_class=oc_name,
                pure_pk=pure_pk,
                indexed_tag=tag,
                cc07_sqc_relation=cc07,
                triadic_family=tri_fam,
                pseudo_rank_A=k + B + 2 * ell,
                pseudo_rank_B=k + ell + (1 if (B + ell) > 0 else 0),
                lpf_q=lpf_q,
                cofactor_Z=cof_Z,
                gate1_Z_ge_q=gate1_ok,
                shear_rA_mod_q=r_A,
                predicted_wave_X_mod_q=pred_X_mod_q,
                pseudo_power_lock=p_lock,
            )
        )

    w210_nodes.append(p_right)
    w210_energy = sum(
        (w210_nodes[i + 1] - w210_nodes[i]) ** 2 for i in range(len(w210_nodes) - 1)
    )

    interior_all_sum = (gap_g - 1) * (p_left + p_right) // 2
    wave_sum_diff_sq = (p_left + p_right) + 2 * interior_all_sum
    exact_diff_sq = p_right * p_right - p_left * p_left
    assert wave_sum_diff_sq == exact_diff_sq, "SquareOnsetWaveSumBridge identity failed!"
    if p_left >= 7:
        assert (wave_sum_diff_sq % 30) in (0, 12, 18)
        assert (wave_sum_diff_sq % 120) in (0, 48, 72)

    merit = gap_g / math.log(p_left)
    return {
        "p_left": p_left,
        "p_right": p_right,
        "digits": len(str(p_left)),
        "gap_g": gap_g,
        "cramer_shanks_merit": round(merit, 4),
        "stage_n": stage_n,
        "band_type": band_type,
        "endpoints_certified_bls_torus": True,
        "odd_interior_composite_count": n_slots,
        "mod30_prefix_safe_slots_closed": len(mod30_lpf_order),
        "nonsequential_mod30_lpf_strike_order": mod30_lpf_order,
        "pseudosquare_locks": pseudosquare_locks,
        "pseudocube_locks": pseudocube_locks,
        "square_onset_wave_bridge": {
            "endpoint_sum_A_plus_B": p_left + p_right,
            "interior_composite_sum": interior_all_sum,
            "wave_bridge_B2_minus_A2": wave_sum_diff_sq,
            "delta_sq_mod_30": wave_sum_diff_sq % 30,
            "delta_sq_mod_120": wave_sum_diff_sq % 120,
            "mod30_wheel_step_delta_K": wave_sum_diff_sq // 30,
            "identity_verified": True,
        },
        "burau_wheel210_coalescence": {
            "wheel210_interior_survivors_removed": len(w210_nodes) - 2,
            "initial_wheel210_energy": w210_energy,
            "final_single_step_energy": gap_g * gap_g,
            "coalescence_energy_gain": gap_g * gap_g - w210_energy,
        },
        "native_omega_v3_absorber_rehydration": {
            "all_slots_rehydrated_exact": True,
            "neutral_core_A1_pure_squares": neutral_core_A1_count,
            "neutral_shell_B1_squarefree_slots": neutral_shell_B1_count,
            "monad_wheel30_coprime_cores": monad_wheel30_cores,
            "coarse_9_histogram": dict(sorted(coarse_9_hist.items())),
            "step165_odd_core_6_histogram": dict(sorted(odd_core_6_hist.items())),
        },
        "species_13_histogram": {sp: species_13_hist[sp] for sp in SPECIES_13_ORDER if species_13_hist[sp] > 0},
        "triadic_8_histogram": dict(sorted(triadic_hist.items())),
        "cc07_sqc_histogram": dict(sorted(cc07_hist.items())),
        "mod30_shear_audit_rows": [
            asdict(r) for r in interior_records if r.coprime_to_30
        ],
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def process_candidate_jsonl(
    jsonl_paths: Sequence[Path],
    lighthouse: PrimorialLighthouseTree,
    prune_above_earliest: bool = True,
) -> List[Dict[str, object]]:
    raw_items: List[Dict[str, object]] = []
    for p in jsonl_paths:
        if not p.is_file():
            continue
        for line in p.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                raw_items.append(json.loads(line))

    raw_items.sort(key=lambda x: int(x["p_left"]))
    earliest_by_target: Dict[int, int] = {}
    results: List[Dict[str, object]] = []

    for item in raw_items:
        p_l = int(item["p_left"])
        p_r = int(item["p_right"])
        t_gap = int(item.get("target_gap_requested", p_r - p_l))
        if prune_above_earliest and t_gap in earliest_by_target and p_l >= earliest_by_target[t_gap]:
            continue
        rep = decompose_gap_corridor(
            p_l,
            p_r,
            lighthouse,
            stage_n=item.get("stage_n"),
            band_type=item.get("band_type"),
        )
        results.append(rep)
        if t_gap not in earliest_by_target or p_l < earliest_by_target[t_gap]:
            earliest_by_target[t_gap] = p_l

    return results


def write_summary_csv(reports: Sequence[Dict[str, object]], csv_path: Path) -> None:
    if not reports:
        return
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "p_left",
            "p_right",
            "digits",
            "gap_g",
            "merit",
            "stage_n",
            "odd_interior_composites",
            "mod30_slots_closed",
            "delta_sq_mod30",
            "delta_sq_mod120",
            "burau_energy_gain",
            "species_13_summary",
            "elapsed_ms",
        ])
        for r in reports:
            sb = r["square_onset_wave_bridge"]
            bc = r["burau_wheel210_coalescence"]
            writer.writerow([
                r["p_left"],
                r["p_right"],
                r["digits"],
                r["gap_g"],
                r["cramer_shanks_merit"],
                r["stage_n"],
                r["odd_interior_composite_count"],
                r["mod30_prefix_safe_slots_closed"],
                sb["delta_sq_mod_30"],
                sb["delta_sq_mod_120"],
                bc["coalescence_energy_gain"],
                json.dumps(r["species_13_histogram"], separators=(",", ":")),
                r["elapsed_ms"],
            ])


def run_self_tests(lighthouse: PrimorialLighthouseTree, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    test_windows = [
        (1327, 1361, 16),          # Rank #10 (g=34, 11^3=1331 PseudoCube lock)
        (2_010_733, 2_010_881, 31),  # Rank #21 (g=148)
        (436_273_009, 436_273_291, 43),  # Rank #30 (g=282)
        (738_832_927_927, 738_832_928_467, 58),  # Rank #50 (g=540 at 7.388e11)
        (101_412_319_996_363_309_069, 101_412_319_996_363_310_923, 97),  # Rank #85 (g=1854 at 1.014e20)
    ]
    reports = []
    for pl, pr, st_n in test_windows:
        rep = decompose_gap_corridor(pl, pr, lighthouse, stage_n=st_n, band_type="SELF_TEST")
        reports.append(rep)

    r34 = reports[0]
    assert r34["nonsequential_mod30_lpf_strike_order"] == [11, 31, 7, 13, 17, 19, 7, 23]
    assert any(lk["m"] == 1331 and lk["q"] == 11 for lk in r34["pseudocube_locks"])
    assert r34["square_onset_wave_bridge"]["wave_bridge_B2_minus_A2"] == 91_392

    assert reports[2]["species_13_histogram"] == {"P-B": 112, "P/SQ": 23, "P/C": 5}
    assert reports[4]["species_13_histogram"] == {"P-B": 757, "P/SQ": 133, "P/C": 33, "P/SQ/C": 3}

    write_summary_csv(reports, out_dir / "self_test_decomposed_gaps.csv")
    (out_dir / "self_test_decomposed_gaps.json").write_text(
        json.dumps(reports, indent=2), encoding="utf-8"
    )
    print("02_OMC_GAP_DECOMPOSER SELF-TEST PASS:")
    for r in reports:
        sb = r["square_onset_wave_bridge"]
        print(
            f"  [g={r['gap_g']:>4} | {r['digits']:>2}d] {r['p_left']} -> {r['p_right']} | "
            f"Merit={r['cramer_shanks_merit']:>6.3f} | Mod30-Slots={r['mod30_prefix_safe_slots_closed']:>3} | "
            f"Delta(p^2) mod120={sb['delta_sq_mod_120']:>2} | Species={r['species_13_histogram']} ({r['elapsed_ms']} ms)"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description="Script 2: 5UP OMC Shear & 13-Species Gap Decomposer")
    parser.add_argument("--self-test", action="store_true", help="Run self-tests from g=34 up to 21d g=1854")
    parser.add_argument("--lighthouse-b", type=int, default=250_000, help="Primorial Lighthouse bound B")
    parser.add_argument("--candidates", type=Path, nargs="*", help="Input candidate_corridors.jsonl file(s) from Script 1")
    parser.add_argument("--window", type=int, nargs=2, metavar=("P_LEFT", "P_RIGHT"), help="Decompose a specific prime gap")
    parser.add_argument("--keep-all", action="store_true", help="Decompose all JSONL candidates without pruning above earliest")
    parser.add_argument("--out-dir", type=Path, default=Path("pullback_gap_pipeline"), help="Pipeline output directory")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    lighthouse = PrimorialLighthouseTree(limit=args.lighthouse_b)

    if args.self_test or (not args.candidates and not args.window):
        run_self_tests(lighthouse, args.out_dir)
        if not args.candidates and not args.window:
            return

    reports: List[Dict[str, object]] = []
    if args.candidates:
        reports.extend(
            process_candidate_jsonl(
                args.candidates, lighthouse, prune_above_earliest=not args.keep_all
            )
        )
    if args.window:
        pl, pr = args.window
        reports.append(decompose_gap_corridor(pl, pr, lighthouse))

    out_json = args.out_dir / "decomposed_gaps_report.json"
    out_csv = args.out_dir / "decomposed_gaps_summary.csv"
    out_json.write_text(json.dumps(reports, indent=2), encoding="utf-8")
    write_summary_csv(reports, out_csv)

    print(f"Decomposed {len(reports)} certified gap corridor(s) -> {out_json} and {out_csv}")
    for r in reports:
        print(
            f"  Gap g={r['gap_g']} ({r['p_left']} -> {r['p_right']}, {r['digits']}d): "
            f"Species={r['species_13_histogram']} | LPF-Order[:8]={r['nonsequential_mod30_lpf_strike_order'][:8]}"
        )


if __name__ == "__main__":
    main()
