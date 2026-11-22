#!/usr/bin/env python3
"""
audit_mod12_certificates.py

Exact-integer pre-formalization audit for:
  ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12CertificatePortfolio

Capabilities:
  1. --self-test:
     - Verifies Goldbach radius classification (E = 72..82), A_ge7 closed forms,
       and G(E) = G_ge7(E) + [E-3 prime] + [E>=10 & E-5 prime].
     - Verifies O(1) F37 phase inversion (upperWavePhaseInverted) with zero unfolding.
     - Verifies Lean Nat-safe +T_L shifted bilateralOverlapCountNat (C_{D_L, D_U}).
     - Verifies resonant-merged All-Strike conservation & exact 4-part overlap split
       (R_L_intra + R_U_intra + N_CC - b_res) on E = 30, 60, 2246, 30030.
     - Verifies #140 (v1.13.1) 3-tier mod-30 wheel square extinction (8/8, 7/8, 6/8)
       and E02 (R7, R7) pure-square extinction.
  2. Full Sweep (--sweep-lo .. --sweep-hi, default 14..200000, --workers 6):
     - Evaluates 100% of unordered Goldbach pairs on the full carrier [2, E/2]
       (no truncation), streaming one exact CSV row per even E.
     - Records per-target Mod-12 subfamily (E00..E10), #140 square-immunity tier,
       residual flag, r_min / r_min_ge7 / a_min / a_min_ge7, q_E^2 shield hits,
       adaptive 1-wave / 2-wave primorial hits, enclosing square-shell hits,
       growing quarter-band aligned-child hits, E02 R7-channel hits, centered 10X
       mass vs. CenteredCompetingCap, and Midpoint-vs-Extremis orientation.
     - Aggregates post-hoc summary JSON stratified by Mod-12 rail and split into
       ALL targets vs. RESIDUAL targets only, capturing exact worst-case witnesses
       so bisection thresholds can be tested directly from disk after the sweep.
  3. Deep Phase-Inversion & Disjoint-Matching All-Strike Audit (--deep-targets):
     - Audits resonant-merged All-Strike conservation, 4-part overlap split,
       post-cube-root V_z zero-intra-overlap collapse, and greedy R011 disjoint-
       matching overlap certificates on key targets + worst-case sweep outliers.
"""

from __future__ import annotations

import argparse
import bisect
import csv
import json
import math
import multiprocessing as mp
import os
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Constants aligned to ExactFlickerTheorem Stage 8 / #140 / CenteredCompetingCap
# ---------------------------------------------------------------------------

RAIL_ORDER: Tuple[str, ...] = ("E00", "E02", "E04", "E06", "E08", "E10")

RAIL_NAME_BY_MOD12: Dict[int, str] = {
    0: "E00",
    2: "E02",
    4: "E04",
    6: "E06",
    8: "E08",
    10: "E10",
}

CENTERED_COMPETING_CAP: Dict[str, int] = {
    "E00": 16,
    "E02": 9,
    "E04": 8,
    "E06": 18,
    "E08": 10,
    "E10": 9,
}

# Primorial table (W = p_k#) for adaptive window selection W(E) <= E / 2
PRIMORIALS: Tuple[Tuple[int, int], ...] = (
    (2, 2),
    (3, 6),
    (5, 30),
    (7, 210),
    (11, 2310),
    (13, 30030),
    (17, 510510),
    (19, 9699690),
    (23, 223092870),
    (29, 6469693230),
    (31, 200560490130),
)

MOD30_WHEEL_UNITS: Tuple[int, ...] = (1, 7, 11, 13, 17, 19, 23, 29)

# Shared read-only globals for forked Linux worker processes
_G_IS_PRIME: bytearray = bytearray()
_G_ODD_PRIMES: List[int] = []
_G_ODD_PRIME_RANK: Dict[int, int] = {}


# ---------------------------------------------------------------------------
# 1. Sieve-Free 5iBER Wave-Segment Prime Generator (W = 210 Bootstrap)
# ---------------------------------------------------------------------------

def primorial_prefix_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    """
    P(n+1) Unique-Struck-Copy bootstrap: W = 2 -> 6 -> 30 -> 210,
    then certifies all primes < 210 via the P(n+1)^2 Square-Frontier rule.
    """
    W = 2
    U_W = [1]
    certified = [2]
    for _ in range(3):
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
        certified.append(q)

    small_ext = [u for u in U_W if 1 < u < 20]  # [11, 13, 17, 19]
    u210_comp = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            certified.append(u)
    return W, U_W, certified


def wave_horizon_primes(limit: int) -> List[int]:
    """
    Deterministic 5iBER Wave-Segment prime generator up to `limit`
    via modular-inverse phase projection X == -u * W^-1 (mod q) on W = 210.
    """
    if limit < 2:
        return []
    W, U_W, base_primes = primorial_prefix_bootstrap_210()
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


def build_prime_bitmap(limit: int) -> Tuple[bytearray, List[int]]:
    """Build exact prime indicator bytearray and sorted odd primes <= limit."""
    primes = wave_horizon_primes(limit)
    is_prime = bytearray(limit + 1)
    for p in primes:
        is_prime[p] = 1
    odd_primes = primes[1:] if primes and primes[0] == 2 else primes
    return is_prime, odd_primes


def is_prime_exact_by_horizon(n: int, root_primes: Sequence[int]) -> bool:
    """Exact deterministic primality test for n <= (root_primes[-1] + 1)^2."""
    if n < 2:
        return False
    lim = math.isqrt(n)
    for p in root_primes:
        if p > lim:
            return True
        if n % p == 0:
            return n == p
    return True


# ---------------------------------------------------------------------------
# 2. Core Mod-12, #140 Square-Immunity, Phase-Inversion & Nat-Safe Floor Math
# ---------------------------------------------------------------------------

def classify_even_mod12(E: int) -> str:
    return RAIL_NAME_BY_MOD12[E % 12]


def mod30_square_immunity_tier(E: int) -> int:
    """Deployed v1.13.1 #140 3-tier mod-30 wheel square extinction (8/8, 7/8, 6/8)."""
    if E % 6 == 4:
        return 8
    if E % 5 in (1, 4):
        return 7
    return 6


def closed_form_chord_count_ge7(E: int) -> int:
    """Exact A_ge7(E) from SixRail_EvenSpecies.lean (0 for E < 14)."""
    if E < 14 or (E & 1) != 0:
        return 0
    k, c = divmod(E, 12)
    if c == 0:
        return 2 * (k - 1)
    if c == 2:
        return k
    if c == 4:
        return k - 1
    if c == 6:
        return 2 * k - 1
    if c == 8:
        return k
    return k  # c == 10


def largest_fitting_primorial(M: int) -> Tuple[int, int]:
    """Return (z_prime, W = z#) with W <= M (largest fitting primorial)."""
    best = (2, 2)
    for z_p, W in PRIMORIALS:
        if W <= M:
            best = (z_p, W)
        else:
            break
    return best


def clock_period_and_phase(A: int, m: int, u: int) -> Tuple[bool, int, int]:
    """
    F3 general clock for m | (A * t + u):
    Returns (solvable, T, beta) with 0 <= beta < T.
    """
    g = math.gcd(A, m)
    if u % g != 0:
        return False, m // g, 0
    T = m // g
    if T == 1:
        return True, 1, 0
    inv_a = pow((A // g) % T, -1, T)
    beta = (-(u // g) * inv_a) % T
    return True, T, beta


def upper_wave_phase_inverted(A: int, p: int, e: int, E: int, r: int) -> Tuple[bool, int, int]:
    """
    O(1) F37 phase inversion: beta^+_{p,e}(r) == beta^-_{p,e}(r) + E * A^-1 (mod p^e)
    for external prime powers gcd(A, p^e) == 1 (falls back to F3 when p | A).
    """
    pe = p ** e
    g = math.gcd(A, pe)
    if g == 1:
        inv_a = pow(A % pe, -1, pe)
        beta_lo = (-r * inv_a) % pe
        delta_E = (E * inv_a) % pe
        return True, pe, (beta_lo + delta_E) % pe
    return clock_period_and_phase(A, pe, r - E)


def bilateral_overlap_count_nat(
    A: int, E: int, D_L: int, D_U: int, r: int, t_min: int, J: int
) -> int:
    """
    Lean Nat-safe (+T_L shifted) closed-form count C_{D_L, D_U}:
    counts t in [t_min, t_min + J) such that D_L | (A*t + r) AND D_U | (E - (A*t + r)).
    Zero unfolding of E - a; zero negative subtraction underflow.
    """
    if J <= 0 or A <= 0 or D_L <= 0 or D_U <= 0:
        return 0
    g_lu = math.gcd(D_L, D_U)
    if E % g_lu != 0:
        return 0
    d_l = D_L // g_lu
    d_u = D_U // g_lu
    L = D_L * d_u  # exact lcm(D_L, D_U)

    if d_u == 1:
        alpha = 0
    else:
        e_red = E // g_lu
        k0 = (e_red * pow(d_l % d_u, -1, d_u)) % d_u
        alpha = (D_L * k0) % L

    solvable, T_L, beta = clock_period_and_phase(A, L, r - alpha)
    if not solvable:
        return 0
    hi = (t_min + J + T_L - 1 - beta) // T_L
    lo = (t_min + T_L - 1 - beta) // T_L
    return hi - lo


def first_missing_odd_prime(E: int, odd_primes: Sequence[int]) -> int:
    for p in odd_primes:
        if E % p != 0:
            return p
    raise RuntimeError(f"All supplied odd primes divide E={E}")


# ---------------------------------------------------------------------------
# 3. Exact Resonant-Merged All-Strike + R011 Disjoint-Matching Audit Engine
# ---------------------------------------------------------------------------

def audit_resonant_merged_all_strike(
    E: int,
    carrier: Sequence[int],
    active_primes: Sequence[int],
    is_prime_fn,
    compute_matching: bool = True,
) -> Dict[str, object]:
    """
    Evaluates the exact Resonant-Merged All-Strike Conservation Law on `carrier`:
      |G(C)| + sum_{p} |H_p^pair(C)| == |C| + sum_{a in C} max(m_pair(a) - 1, 0)
    and verifies the exact 4-part overlap decomposition:
      sum max(m_pair - 1, 0) == R_L_intra + R_U_intra + N_CC - b_res
    plus a greedy R011 disjoint-matching overlap lower bound (unfolding-free certificate test).
    """
    C_list = list(carrier)
    C_card = len(C_list)
    if C_card == 0:
        return {
            "carrier_card": 0,
            "winners": 0,
            "sum_merged_hits": 0,
            "overlap_credit": 0,
            "R_L_intra": 0,
            "R_U_intra": 0,
            "N_CC": 0,
            "b_res": 0,
            "matched_pairs_count": 0,
            "matched_credit_floor": 0,
            "r011_certified_floor": 0,
            "identities_ok": True,
        }

    hit_sets: Dict[int, List[int]] = {}
    mult_pair = [0] * C_card
    m_L = [0] * C_card
    m_U = [0] * C_card
    b_res = 0
    winners = 0

    for idx, a in enumerate(C_list):
        if is_prime_fn(a) and is_prime_fn(E - a):
            winners += 1

    for p in active_primes:
        p_sq = p * p
        if p_sq > E - 3:
            break
        res = (E % p == 0)
        hits_p: List[int] = []
        for idx, a in enumerate(C_list):
            u = E - a
            lo_hit = (p_sq <= a) and (a % p == 0)
            hi_hit = (p_sq <= u) and (u % p == 0)
            if lo_hit:
                m_L[idx] += 1
                if res:
                    b_res += 1
            if hi_hit:
                m_U[idx] += 1
            merged_hit = hi_hit if res else (lo_hit or hi_hit)
            if merged_hit:
                mult_pair[idx] += 1
                hits_p.append(idx)
        if hits_p:
            hit_sets[p] = hits_p

    sum_merged_hits = sum(len(v) for v in hit_sets.values())
    overlap_credit = sum(m - 1 for m in mult_pair if m >= 1)
    R_L_intra = sum(m - 1 for m in m_L if m >= 1)
    R_U_intra = sum(m - 1 for m in m_U if m >= 1)
    N_CC = sum(1 for i in range(C_card) if m_L[i] >= 1 and m_U[i] >= 1)

    id1_ok = (winners + sum_merged_hits == C_card + overlap_credit)
    id2_ok = (overlap_credit == R_L_intra + R_U_intra + N_CC - b_res)
    assert id1_ok, f"All-strike conservation failed at E={E}"
    assert id2_ok, f"4-part overlap decomposition failed at E={E}"

    # Greedy R011 disjoint label matching over top active primes for sound lower credit
    matched_pairs_count = 0
    matched_credit_floor = 0
    if compute_matching and len(hit_sets) >= 2:
        # Sort primes by hit-set size descending; restrict greedy search to top 64 heavy primes
        ranked_primes = sorted(hit_sets.keys(), key=lambda p: len(hit_sets[p]), reverse=True)[:64]
        hit_bitsets = {p: set(hit_sets[p]) for p in ranked_primes}
        pair_scores: List[Tuple[int, int, int]] = []
        for i in range(len(ranked_primes)):
            p1 = ranked_primes[i]
            s1 = hit_bitsets[p1]
            for j in range(i + 1, len(ranked_primes)):
                p2 = ranked_primes[j]
                ov = len(s1 & hit_bitsets[p2])
                if ov > 0:
                    pair_scores.append((ov, p1, p2))
        pair_scores.sort(reverse=True)
        used_primes = set()
        for ov, p1, p2 in pair_scores:
            if p1 not in used_primes and p2 not in used_primes:
                used_primes.add(p1)
                used_primes.add(p2)
                matched_pairs_count += 1
                matched_credit_floor += ov

    r011_floor = C_card + matched_credit_floor - sum_merged_hits
    assert r011_floor <= winners, f"R011 soundness violated at E={E}: {r011_floor} > {winners}"

    return {
        "carrier_card": C_card,
        "winners": winners,
        "sum_merged_hits": sum_merged_hits,
        "overlap_credit": overlap_credit,
        "R_L_intra": R_L_intra,
        "R_U_intra": R_U_intra,
        "N_CC": N_CC,
        "b_res": b_res,
        "matched_pairs_count": matched_pairs_count,
        "matched_credit_floor": matched_credit_floor,
        "r011_certified_floor": r011_floor,
        "identities_ok": id1_ok and id2_ok,
    }


# ---------------------------------------------------------------------------
# 4. Full-Carrier Per-Target Worker (Evaluates 100% of Pairs for Even E)
# ---------------------------------------------------------------------------

CSV_FIELDS: Tuple[str, ...] = (
    "E",
    "rail",
    "sq_tier_140",
    "is_residual",
    "M_is_square",
    "A_ge7",
    "G_total",
    "G_ge7",
    "diag_hit",
    "seed3_hit",
    "seed5_hit",
    "qE",
    "qE_shield_hits",
    "r_min",
    "r_min_ge7",
    "a_min",
    "a_min_ge7",
    "r_max",
    "extremis_prime_rank",
    "orientation_phys",
    "W_adapt",
    "hits_1wave",
    "hits_2wave",
    "hits_shell",
    "hits_aligned_child",
    "hits_E02_R7",
    "centered_10X_valid",
    "centered_10X_hits",
    "centered_10X_margin",
)


def _eval_even_chunk(evens: List[int]) -> List[Tuple]:
    is_prime = _G_IS_PRIME
    odd_primes = _G_ODD_PRIMES
    odd_rank = _G_ODD_PRIME_RANK
    rows: List[Tuple] = []

    for E in evens:
        M = E // 2
        rail = RAIL_NAME_BY_MOD12[E % 12]
        sq_tier = mod30_square_immunity_tier(E)
        a_ge7 = closed_form_chord_count_ge7(E)

        diag_hit = 1 if is_prime[M] else 0
        seed3_hit = 1 if (E >= 6 and is_prime[E - 3]) else 0
        seed5_hit = 1 if (E >= 10 and is_prime[E - 5]) else 0
        is_residual = 1 if (E >= 8 and diag_hit == 0 and seed3_hit == 0) else 0

        # First missing odd prime q_E
        qE = 3
        for p in odd_primes:
            if E % p != 0:
                qE = p
                break
        qE_sq = qE * qE

        # Adaptive primorial width W(E) <= M
        _, W_adapt = largest_fitting_primorial(M)
        lo_1wave = max(3, M - W_adapt)
        lo_2wave = max(3, M - 2 * W_adapt)

        # Enclosing open square shell (s^2, (s+1)^2) around M
        s_shell = math.isqrt(M)
        m_is_sq = 1 if (s_shell * s_shell == M) else 0
        shell_lo_strict = s_shell * s_shell
        shell_hi_strict = (s_shell + 1) * (s_shell + 1)

        # Growing quarter-band aligned child [5, A_child) using largest primorial <= (E-5)/4
        q_band = (E - 5) // 4
        if q_band >= 6:
            _, W_child = largest_fitting_primorial(q_band)
            A_child = W_child * (q_band // W_child)
        else:
            A_child = 0

        # Centered 10X windows [X, 2X) x [8X, 9X) at W = 6
        X10 = 6 * (E // 60)
        c10 = E - 10 * X10
        centered_valid = 1 if (X10 > 0 and 2 * c10 < X10) else 0
        c10_lo = max(X10, E - 9 * X10 + 1)
        c10_hi = min(2 * X10 - 1, E - 8 * X10)

        # Single full-carrier exact scan over ALL odd primes 3 <= a <= M
        hi_idx = bisect.bisect_right(odd_primes, M)
        G_total = 0
        G_ge7 = 0
        qE_shield_hits = 0
        a_min = 0
        a_min_ge7 = 0
        r_min = M + 1
        r_min_ge7 = M + 1
        hits_1wave = 0
        hits_2wave = 0
        hits_shell = 0
        hits_aligned_child = 0
        hits_E02_R7 = 0
        centered_hits = 0

        for idx in range(hi_idx):
            a = odd_primes[idx]
            u = E - a
            if is_prime[u]:
                G_total += 1
                r = M - a
                if a_min == 0:
                    a_min = a
                if r < r_min:
                    r_min = r
                if a >= 7:
                    G_ge7 += 1
                    if a_min_ge7 == 0:
                        a_min_ge7 = a
                    if r < r_min_ge7:
                        r_min_ge7 = r
                if a < qE_sq and u <= E - 3:
                    qE_shield_hits += 1
                if a >= lo_1wave:
                    hits_1wave += 1
                if a >= lo_2wave:
                    hits_2wave += 1
                if m_is_sq == 0 and a > shell_lo_strict and u < shell_hi_strict:
                    hits_shell += 1
                if 5 <= a < A_child:
                    hits_aligned_child += 1
                if rail == "E02" and (a % 12) == 7:
                    hits_E02_R7 += 1
                if centered_valid and c10_lo <= a <= c10_hi:
                    centered_hits += 1

        # Exact Goldbach decomposition check from Goldbach radius classification §5
        assert G_total == G_ge7 + seed3_hit + seed5_hit, (
            f"G(E) split mismatch at E={E}: {G_total} != {G_ge7}+{seed3_hit}+{seed5_hit}"
        )

        if G_total == 0:
            r_min_out = -1
            r_max_out = -1
            ext_rank = -1
            orient = "NONE"
        else:
            r_min_out = r_min
            r_max_out = M - a_min
            ext_rank = odd_rank[a_min]
            if r_min < a_min:
                orient = "MIDPOINT"
            elif a_min < r_min:
                orient = "EXTREMIS"
            else:
                orient = "TIE"

        r_min_ge7_out = r_min_ge7 if G_ge7 > 0 else -1
        c10_margin = (centered_hits - CENTERED_COMPETING_CAP[rail]) if centered_valid else -999999

        rows.append((
            E,
            rail,
            sq_tier,
            is_residual,
            m_is_sq,
            a_ge7,
            G_total,
            G_ge7,
            diag_hit,
            seed3_hit,
            seed5_hit,
            qE,
            qE_shield_hits,
            r_min_out,
            r_min_ge7_out,
            a_min,
            a_min_ge7,
            r_max_out,
            ext_rank,
            orient,
            W_adapt,
            hits_1wave,
            hits_2wave,
            hits_shell,
            hits_aligned_child,
            hits_E02_R7,
            centered_valid,
            centered_hits,
            c10_margin,
        ))
    return rows


# ---------------------------------------------------------------------------
# 5. Built-In Exact Self-Tests (Verifying Every Algebraic Lemma Before Sweep)
# ---------------------------------------------------------------------------

def run_self_tests() -> None:
    is_prime, odd_primes = build_prime_bitmap(40_000)

    # 1. Verify Goldbach radius classification §6 exact enumerations (E = 72..82)
    expected_radii = {
        72: [5, 7, 17, 23, 25, 31],
        74: [0, 6, 24, 30, 34],
        76: [9, 15, 21, 33, 35],
        78: [2, 8, 20, 22, 28, 32, 34],
        80: [3, 21, 27, 33],
        82: [0, 12, 18, 30, 38],
    }
    expected_Age7 = {72: 10, 74: 6, 76: 5, 78: 11, 80: 6, 82: 6}
    for E, exp_r in expected_radii.items():
        M = E // 2
        got_r = sorted(M - a for a in odd_primes if a <= M and is_prime[E - a])
        assert got_r == exp_r, f"Radii mismatch at E={E}: got {got_r}, expected {exp_r}"
        assert closed_form_chord_count_ge7(E) == expected_Age7[E]

    # 2. Verify A_ge7 closed form & Threeven doubling identities across [14, 2000]
    for E in range(14, 2002, 2):
        M = E // 2
        direct_Age7 = sum(
            1 for a in range(7, M + 1, 2)
            if math.gcd(a, 6) == 1 and math.gcd(E - a, 6) == 1
        )
        assert closed_form_chord_count_ge7(E) == direct_Age7, f"A_ge7 mismatch at E={E}"
    for k in range(2, 100):
        assert closed_form_chord_count_ge7(12 * k) == 2 * closed_form_chord_count_ge7(12 * k + 4)
        assert closed_form_chord_count_ge7(12 * k + 6) + 1 == 2 * closed_form_chord_count_ge7(12 * k + 8)

    # 3. Verify O(1) F37 phase inversion (zero unfolding) against direct divisibility
    for A in (6, 30, 120):
        for p, e in ((7, 1), (7, 2), (11, 1), (13, 1)):
            pe = p ** e
            for E in (60, 74, 210, 2246, 30030):
                for r in (1, 7, 11, 13, 19):
                    solv, T, beta_up = upper_wave_phase_inverted(A, p, e, E, r)
                    assert solv and T == pe
                    if E % pe == 0:
                        _, _, beta_lo = clock_period_and_phase(A, pe, r)
                        assert beta_up == beta_lo
                    for t in range(0, min(pe + 5, 60)):
                        direct = ((E - (A * t + r)) % pe == 0)
                        pred = (t % T == beta_up)
                        assert direct == pred, f"F37 phase mismatch A={A},p^e={pe},E={E},r={r},t={t}"

    # 4. Verify Lean Nat-safe bilateralOverlapCountNat (C_{D_L, D_U}) against direct scan
    for A in (6, 30, 120):
        for E in (60, 210, 2246, 30030):
            for D_L, D_U in ((5, 7), (7, 11), (5, 5), (3, 9), (7, 7), (25, 5)):
                for r in (1, 5, 7, 11, 15, 25):
                    for t_min, J in ((0, 1), (0, 25), (3, 40)):
                        formula = bilateral_overlap_count_nat(A, E, D_L, D_U, r, t_min, J)
                        direct = sum(
                            1 for t in range(t_min, t_min + J)
                            if (A * t + r) % D_L == 0 and (E - (A * t + r)) % D_U == 0
                        )
                        assert formula == direct, (
                            f"C_{{DL,DU}} mismatch A={A},E={E},DL={D_L},DU={D_U},r={r},t0={t_min},J={J}"
                        )

    # 5. Verify Resonant-Merged All-Strike & 4-part overlap split on E = 30, 60, 2246, 30030
    is_p_fn = lambda n: bool(is_prime[n])
    for E, exp_win in ((30, 3), (60, 6), (2246, 33), (30030, 905)):
        C = list(range(3, E // 2 + 1, 2))
        res = audit_resonant_merged_all_strike(E, C, odd_primes, is_p_fn, compute_matching=True)
        assert res["winners"] == exp_win, f"E={E}: got {res['winners']}, expected {exp_win}"
        assert res["identities_ok"]
        if E == 60:
            assert res["sum_merged_hits"] == 9
            assert res["overlap_credit"] == 1
            assert res["R_L_intra"] == 0 and res["R_U_intra"] == 1
            assert res["N_CC"] == 5 and res["b_res"] == 5

    # 6. Verify #140 3-tier mod-30 wheel square extinction & E02 (R7, R7) pure-square immunity
    for E in range(30, 120, 2):
        struck_lanes = set()
        for T in range(7, 40, 2):
            if math.gcd(T, 30) == 1:
                lane = (E - T * T) % 30
                if lane in MOD30_WHEEL_UNITS:
                    struck_lanes.add(lane)
        immune_cnt = 8 - len(struck_lanes)
        assert immune_cnt == mod30_square_immunity_tier(E), (
            f"#140 tier mismatch at E={E}: got {immune_cnt}, tier={mod30_square_immunity_tier(E)}"
        )
    for T in range(5, 200):
        assert (T * T) % 12 != 7

    print("SELF-TEST PASS: Mod-12 radii, A_ge7, F37 phase inversion, Nat-safe C_{D_L,D_U},")
    print("                Resonant-Merged All-Strike 4-part split, and #140 8/8/7/8/6/8 verified.")


# ---------------------------------------------------------------------------
# 6. Deep Target Audit (Supports Arbitrary Scale E Including 223,092,870+)
# ---------------------------------------------------------------------------

def run_deep_target_audit(
    targets: Sequence[int],
    deep_max_halfwidth: int,
    out_path: Path,
) -> List[Dict[str, object]]:
    if not targets:
        return []
    max_E = max(targets)
    root_primes = wave_horizon_primes(math.isqrt(max_E) + 16)
    odd_root_primes = root_primes[1:] if root_primes and root_primes[0] == 2 else root_primes

    is_p_fn = lambda n: is_prime_exact_by_horizon(n, root_primes)
    reports: List[Dict[str, object]] = []

    for E in targets:
        if E < 14 or (E & 1) != 0:
            continue
        t0 = time.perf_counter()
        M = E // 2
        rail = classify_even_mod12(E)
        sq_tier = mod30_square_immunity_tier(E)
        qE = first_missing_odd_prime(E, odd_root_primes)
        z_adapt, W_adapt = largest_fitting_primorial(M)

        # Build centered adaptive carrier (clipped at deep_max_halfwidth for fast local runtime)
        eff_hw = min(2 * W_adapt, deep_max_halfwidth)
        lo_c = max(3, M - eff_hw)
        if (lo_c & 1) == 0:
            lo_c += 1
        hi_c = M if (M & 1) == 1 else M - 1
        C_mid_all = list(range(lo_c, hi_c + 1, 2))
        C_mid_cop = [a for a in C_mid_all if math.gcd(a, E) == 1]

        # Post-cube-root survivor set V_z inside C_mid_cop (verifies R_L_intra = R_U_intra = 0)
        z_cube = int(round((E - 3) ** (1.0 / 3.0)))
        while (z_cube + 1) ** 3 <= E - 3:
            z_cube += 1
        while z_cube > 2 and z_cube ** 3 > E - 3:
            z_cube -= 1
        cube_head_primes = [p for p in odd_root_primes if p <= z_cube]
        V_z = [
            a for a in C_mid_cop
            if all(
                (a <= p or a % p != 0) and ((E - a) <= p or (E - a) % p != 0)
                for p in cube_head_primes
            )
        ]

        tail_primes_after_cube = [p for p in odd_root_primes if z_cube < p <= math.isqrt(E - 3)]

        all_res = audit_resonant_merged_all_strike(E, C_mid_all, odd_root_primes, is_p_fn, True)
        cop_res = audit_resonant_merged_all_strike(E, C_mid_cop, odd_root_primes, is_p_fn, True)
        vz_res = audit_resonant_merged_all_strike(E, V_z, tail_primes_after_cube, is_p_fn, True)
        assert vz_res["R_L_intra"] == 0 and vz_res["R_U_intra"] == 0, (
            f"Sub-cubic V_z intra-overlap non-zero at E={E}!"
        )

        # Optional E02 square-free R7 sub-channel check
        r7_res = None
        if rail == "E02":
            C_r7 = [a for a in C_mid_cop if a % 12 == 7]
            r7_res = audit_resonant_merged_all_strike(E, C_r7, odd_root_primes, is_p_fn, True)

        # Verify O(1) F37 phase inversion on this exact target E across W = 30
        f37_checks = 0
        for p in odd_root_primes[:12]:
            if p <= 5:
                continue
            for r in (1, 7, 11, 13):
                solv, T, b_up = upper_wave_phase_inverted(30, p, 1, E, r)
                assert solv and T == p
                assert (E - (30 * b_up + r)) % p == 0
                f37_checks += 1

        rep = {
            "E": E,
            "rail": rail,
            "sq_tier_140": sq_tier,
            "qE": qE,
            "W_adapt": W_adapt,
            "z_adapt": z_adapt,
            "effective_halfwidth_audited": eff_hw,
            "clipped_window": [lo_c, hi_c],
            "z_cube": z_cube,
            "f37_phase_inversion_checks": f37_checks,
            "all_odd_window": all_res,
            "coprime_window": cop_res,
            "cube_rough_Vz_window": vz_res,
            "E02_R7_squarefree_window": r7_res,
            "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        }
        reports.append(rep)

    out_path.write_text(json.dumps(reports, indent=2), encoding="utf-8")
    return reports


# ---------------------------------------------------------------------------
# 7. Post-Hoc Rail & Residual Aggregator (All vs. Residual Split)
# ---------------------------------------------------------------------------

def _init_bucket() -> Dict[str, object]:
    return {
        "count": 0,
        "min_G_total": 10**18,
        "min_G_total_E": None,
        "min_G_ge7": 10**18,
        "min_G_ge7_E": None,
        "max_r_min": -1,
        "max_r_min_E": None,
        "max_r_min_ge7": -1,
        "max_r_min_ge7_E": None,
        "max_a_min": -1,
        "max_a_min_E": None,
        "max_a_min_ge7": -1,
        "max_a_min_ge7_E": None,
        "max_extremis_rank": -1,
        "max_extremis_rank_E": None,
        "diag_wins": 0,
        "seed3_wins": 0,
        "seed5_wins": 0,
        "qE_shield_certified": 0,
        "orient_midpoint": 0,
        "orient_extremis": 0,
        "orient_tie": 0,
        "hits_1wave_zero": 0,
        "hits_1wave_zero_first_E": None,
        "hits_2wave_zero": 0,
        "hits_2wave_zero_first_E": None,
        "hits_shell_non_sq_zero": 0,
        "hits_shell_non_sq_zero_first_E": None,
        "hits_aligned_child_pos_band_zero": 0,
        "hits_aligned_child_min": 10**18,
        "hits_E02_R7_zero": 0,
        "centered_10X_valid_count": 0,
        "centered_10X_pass": 0,
        "centered_10X_min_margin": 10**18,
        "centered_10X_min_margin_E": None,
        "sq_tier_counts": Counter(),
    }


def _update_bucket(b: Dict[str, object], row: Tuple) -> None:
    (
        E, rail, sq_tier, is_res, m_is_sq, a_ge7, G_tot, G_ge7,
        diag_h, s3_h, s5_h, qE, qE_sh, r_min, r_min_ge7, a_min, a_min_ge7,
        r_max, ext_rank, orient, W_adapt, h_1w, h_2w, h_sh, h_ch, h_r7,
        c10_v, c10_h, c10_m,
    ) = row

    b["count"] += 1
    b["sq_tier_counts"][str(sq_tier)] += 1

    if G_tot < b["min_G_total"]:
        b["min_G_total"] = G_tot
        b["min_G_total_E"] = E
    if G_ge7 < b["min_G_ge7"]:
        b["min_G_ge7"] = G_ge7
        b["min_G_ge7_E"] = E
    if r_min > b["max_r_min"]:
        b["max_r_min"] = r_min
        b["max_r_min_E"] = E
    if r_min_ge7 > b["max_r_min_ge7"]:
        b["max_r_min_ge7"] = r_min_ge7
        b["max_r_min_ge7_E"] = E
    if a_min > b["max_a_min"]:
        b["max_a_min"] = a_min
        b["max_a_min_E"] = E
    if a_min_ge7 > b["max_a_min_ge7"]:
        b["max_a_min_ge7"] = a_min_ge7
        b["max_a_min_ge7_E"] = E
    if ext_rank > b["max_extremis_rank"]:
        b["max_extremis_rank"] = ext_rank
        b["max_extremis_rank_E"] = E

    b["diag_wins"] += diag_h
    b["seed3_wins"] += s3_h
    b["seed5_wins"] += s5_h
    if qE_sh > 0:
        b["qE_shield_certified"] += 1

    if orient == "MIDPOINT":
        b["orient_midpoint"] += 1
    elif orient == "EXTREMIS":
        b["orient_extremis"] += 1
    elif orient == "TIE":
        b["orient_tie"] += 1

    if h_1w == 0:
        b["hits_1wave_zero"] += 1
        if b["hits_1wave_zero_first_E"] is None:
            b["hits_1wave_zero_first_E"] = E
    if h_2w == 0:
        b["hits_2wave_zero"] += 1
        if b["hits_2wave_zero_first_E"] is None:
            b["hits_2wave_zero_first_E"] = E
    if m_is_sq == 0 and h_sh == 0:
        b["hits_shell_non_sq_zero"] += 1
        if b["hits_shell_non_sq_zero_first_E"] is None:
            b["hits_shell_non_sq_zero_first_E"] = E
    if (E - 5) // 4 >= 6:
        if h_ch == 0:
            b["hits_aligned_child_pos_band_zero"] += 1
        if h_ch < b["hits_aligned_child_min"]:
            b["hits_aligned_child_min"] = h_ch
    if rail == "E02" and h_r7 == 0:
        b["hits_E02_R7_zero"] += 1

    if c10_v:
        b["centered_10X_valid_count"] += 1
        if c10_m > 0:
            b["centered_10X_pass"] += 1
        if c10_m < b["centered_10X_min_margin"]:
            b["centered_10X_min_margin"] = c10_m
            b["centered_10X_min_margin_E"] = E


def _finalize_bucket(b: Dict[str, object]) -> Dict[str, object]:
    out = dict(b)
    out["sq_tier_counts"] = dict(sorted(b["sq_tier_counts"].items()))
    for k in ("min_G_total", "min_G_ge7", "hits_aligned_child_min", "centered_10X_min_margin"):
        if out[k] == 10**18:
            out[k] = None
    return out


# ---------------------------------------------------------------------------
# 8. Main CLI Orchestrator
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Mod-12 Goldbach Certificate Portfolio Full-Sweep & All-Strike Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Run exact algebraic self-tests")
    parser.add_argument("--sweep-lo", type=int, default=14, help="Sweep start even E (default: 14)")
    parser.add_argument("--sweep-hi", type=int, default=200_000, help="Sweep end even E (default: 200000)")
    parser.add_argument("--workers", type=int, default=6, help="Worker processes (default: 6)")
    parser.add_argument("--chunk-size", type=int, default=500, help="Even targets per worker chunk")
    parser.add_argument(
        "--deep-targets",
        type=int,
        nargs="*",
        default=[30_030, 510_510, 60_100, 14_286_828, 223_092_870],
        help="Targets for deep Resonant-Merged All-Strike + R011 matching audit",
    )
    parser.add_argument(
        "--deep-max-halfwidth",
        type=int,
        default=30_030,
        help="Max midpoint half-width materialized in --deep-targets (default: 30030)",
    )
    parser.add_argument(
        "--skip-sweep",
        action="store_true",
        help="Skip full sweep (only run self-tests and/or deep targets)",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research/mod12_certificate_portfolio/logs"),
        help="Output directory for streaming CSV and JSON ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    run_self_tests()
    if args.self_test and args.skip_sweep:
        return

    worst_case_outliers: List[int] = []

    if not args.skip_sweep:
        lo = args.sweep_lo if (args.sweep_lo & 1) == 0 else args.sweep_lo + 1
        lo = max(14, lo)
        hi = args.sweep_hi if (args.sweep_hi & 1) == 0 else args.sweep_hi - 1
        if hi < lo:
            raise ValueError(f"Empty even sweep range [{lo}, {hi}]")

        t_start = time.perf_counter()
        print(f"\n[1/3] Building 5iBER Wave-Segment prime bitmap up to {hi:,}...")
        global _G_IS_PRIME, _G_ODD_PRIMES, _G_ODD_PRIME_RANK
        _G_IS_PRIME, _G_ODD_PRIMES = build_prime_bitmap(hi)
        _G_ODD_PRIME_RANK = {p: i + 1 for i, p in enumerate(_G_ODD_PRIMES)}
        t_prime = time.perf_counter() - t_start
        print(f"      Built {len(_G_ODD_PRIMES) + 1:,} primes in {t_prime:.2f}s.")

        all_evens = list(range(lo, hi + 1, 2))
        chunks = [
            all_evens[i : i + args.chunk_size]
            for i in range(0, len(all_evens), args.chunk_size)
        ]

        csv_path = args.out_dir / f"mod12_full_sweep_{lo}_{hi}.csv"
        all_buckets = {r: _init_bucket() for r in RAIL_ORDER}
        res_buckets = {r: _init_bucket() for r in RAIL_ORDER}

        workers = max(1, min(args.workers, os.cpu_count() or 6))
        print(
            f"[2/3] Running full-carrier sweep on {len(all_evens):,} even targets "
            f"[{lo:,}, {hi:,}] with {workers} workers -> {csv_path}"
        )

        ctx = mp.get_context("fork") if hasattr(os, "fork") else mp.get_context("spawn")
        written = 0
        with csv_path.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.writer(fh)
            writer.writerow(CSV_FIELDS)
            with ctx.Pool(processes=workers) as pool:
                for chunk_rows in pool.imap(_eval_even_chunk, chunks):
                    writer.writerows(chunk_rows)
                    for row in chunk_rows:
                        rail = row[1]
                        is_res = row[3]
                        _update_bucket(all_buckets[rail], row)
                        if is_res:
                            _update_bucket(res_buckets[rail], row)
                    written += len(chunk_rows)

        elapsed_sweep = time.perf_counter() - t_start
        summary = {
            "sweep_range": [lo, hi],
            "total_even_targets": written,
            "workers": workers,
            "elapsed_sec": round(elapsed_sweep, 2),
            "csv_path": str(csv_path),
            "by_rail_all": {r: _finalize_bucket(all_buckets[r]) for r in RAIL_ORDER},
            "by_rail_residual": {r: _finalize_bucket(res_buckets[r]) for r in RAIL_ORDER},
        }
        summary_path = args.out_dir / f"mod12_sweep_summary_{lo}_{hi}.json"
        summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

        # Console summary table for RESIDUAL targets (true certificate frontier)
        print(f"\nSweep complete ({written:,} targets in {elapsed_sweep:.2f}s). Residual Frontier by Mod-12 Rail:")
        hdr = (
            f"{'Rail':<5} {'ResCnt':>7} {'qE_Sh%':>7} {'Mid%':>6} "
            f"{'max_rMin':>9} {'max_aMin':>9} {'2Wave0':>7} {'Shell0':>7} {'10X_minM':>9}"
        )
        print(hdr)
        print("-" * len(hdr))
        for r in RAIL_ORDER:
            b = summary["by_rail_residual"][r]
            cnt = b["count"] or 1
            qe_pct = 100.0 * b["qE_shield_certified"] / cnt
            mid_pct = 100.0 * b["orient_midpoint"] / cnt
            print(
                f"{r:<5} {b['count']:>7,} {qe_pct:>6.1f}% {mid_pct:>5.1f}% "
                f"{str(b['max_r_min']):>9} {str(b['max_a_min']):>9} "
                f"{b['hits_2wave_zero']:>7} {b['hits_shell_non_sq_zero']:>7} "
                f"{str(b['centered_10X_min_margin']):>9}"
            )
            for key in ("max_r_min_E", "max_a_min_E"):
                if b[key] is not None:
                    worst_case_outliers.append(b[key])

        print(f"\nSaved streaming CSV -> {csv_path}")
        print(f"Saved summary JSON  -> {summary_path}")

    # Deep All-Strike + R011 Disjoint-Matching Audit on explicit targets + worst-case outliers
    deep_list = sorted(set(list(args.deep_targets or []) + worst_case_outliers))
    if deep_list:
        print(f"\n[3/3] Running deep Resonant-Merged All-Strike + R011 audit on {len(deep_list)} targets...")
        deep_path = args.out_dir / "mod12_deep_allstrike_audit.json"
        reports = run_deep_target_audit(deep_list, args.deep_max_halfwidth, deep_path)
        for rep in reports:
            c_all = rep["all_odd_window"]
            c_vz = rep["cube_rough_Vz_window"]
            print(
                f"  E={rep['E']:>11,} ({rep['rail']}, #140={rep['sq_tier_140']}/8, qE={rep['qE']:>2}): "
                f"win={c_all['carrier_card']:>6} | G={c_all['winners']:>5} | "
                f"R011_floor={c_all['r011_certified_floor']:>6} | "
                f"Vz(|V|={c_vz['carrier_card']}, N_CC={c_vz['N_CC']}, G={c_vz['winners']}) "
                f"({rep['elapsed_ms']} ms)"
            )
        print(f"Saved deep audit JSON -> {deep_path}")


if __name__ == "__main__":
    main()