#!/usr/bin/env python3
"""
run_5up_nonbinary_test_suite.py
Empirical & Arithmetic Test Suite for Non-Binary 5UP / OMC / MUR Mechanics.

Strict Architectural Guarantees:
  - ZERO Eratosthenes 0/1 byte/bit sieves or SPF arrays
  - ZERO trial-division factorization loops
  - ZERO probabilistic Miller-Rabin / Pollard-Rho tests

Tests Executed & Logged to ./5up_nonbinary_test_results/:
  [Test 1] Step83 1-Bit Borrow Quotient-Complement Shear & Cofactor Separation (Q_U = 1 vs >= 2)
  [Test 2] Cube-Root Binary Sieve Blindness vs. Non-Binary Q_shear + Step90 Omega Excess chi_E(R)
  [Test 3] Top-Down GPF Quotient-Zone Bijection (E // m) vs. Bottom-Up Divisor Overcounting
  [Test 4] Division-Elimination & High-Range Window Benchmark (E = 510,510 & 7.388e11 Gap-540)
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import asdict, dataclass
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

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


@dataclass(frozen=True)
class NonBinaryCoordState:
    n: int
    odd_idx: int
    factors: Tuple[Tuple[int, int], ...]
    R: int
    S: int
    C: int
    k: int
    j: int
    j0: int
    ell: int
    s: int
    B: int
    omega: int
    big_omega: int
    q_shear_terminal: int
    lpf: int
    gpf: int
    quotient_cofactor_m: int
    species_13: str
    triadic_vertex: str


# ============================================================================
# 1. Pure Non-Binary Prime & Coordinate Engine (Step87 Odd-Index + Q_shear)
# ============================================================================

def primorial_bootstrap_primes_210() -> List[int]:
    """
    P(n+1) Unique-Struck-Copy bootstrap (2 -> 6 -> 30 -> 210) + 11^2 Square-Frontier.
    Certifies all 46 primes <= 199 with zero sieves and zero trial division.
    """
    W = 2
    U_W = [1]
    base_primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        nxt_U: List[int] = []
        for a in U_W:
            struck = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck:
                    nxt_U.append(a + copy_j * W)
        nxt_U.sort()
        U_W = nxt_U
        W *= q
        base_primes.append(q)

    # Only products of {11, 13, 17, 19} < 210 in U_210 are composite
    ext_roots = [u for u in U_W if 1 < u < 20]
    u210_composites = {
        p1 * p2
        for i, p1 in enumerate(ext_roots)
        for p2 in ext_roots[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_composites:
            base_primes.append(u)
    return base_primes


def generate_primes_qshear(limit: int) -> List[int]:
    """
    Generates all primes <= limit using non-binary Q_shear quotient registers
    on the Step87 2-absorbed odd-index carrier x_i = 2*i + 3.
    Prime iff terminal Q_shear[i] == x_i (unit self-quotient x_i // Q_shear[i] == 1).
    """
    p210 = primorial_bootstrap_primes_210()
    if limit <= 199:
        return [p for p in p210 if p <= limit]

    root_lim = math.isqrt(limit)
    active_odd_primes = [p for p in generate_primes_qshear(root_lim) if p >= 3]

    n_odd = (limit - 1) // 2  # covers odd x_i = 2*i + 3 <= limit
    q_shear = [2 * i + 3 for i in range(n_odd)]

    for q in active_odd_primes:
        i_sq = (q * q - 3) // 2
        for idx in range(i_sq, n_odd, q):
            q_shear[idx] //= q

    primes = [2]
    for idx, rem in enumerate(q_shear):
        x_val = 2 * idx + 3
        if rem == x_val:
            primes.append(x_val)
    return primes


def classify_13_and_triadic(
    k: int, j0: int, ell: int, s: int, B: int, R: int, S: int, C: int
) -> Tuple[str, str]:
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
    return sp13, tri_map[(R > 1, S > 1, C > 1)]


def precompute_odd_5up_window(
    lo: int, hi: int, active_primes: Optional[List[int]] = None
) -> List[NonBinaryCoordState]:
    """
    Precomputes exact non-binary 5UP state records on odd integers in [lo, hi]
    using Step87 Square-Onset phase rays + Omega-Modular-Complement Q_shear closure.
    """
    x0 = lo if (lo & 1) == 1 else lo + 1
    if x0 < 3:
        x0 = 3
    if x0 > hi:
        return []

    n_slots = (hi - x0) // 2 + 1
    root_hi = math.isqrt(hi)
    primes = active_primes if active_primes is not None else generate_primes_qshear(root_hi)

    q_shear = [x0 + 2 * i for i in range(n_slots)]
    factors: List[List[List[int]]] = [[] for _ in range(n_slots)]

    for q in primes:
        if q < 3:
            continue
        if q > root_hi:
            break

        # Depth e = 1 starts strictly at q^2 (Step87 Square-Activation Law)
        q_sq = q * q
        if x0 <= q_sq:
            idx0 = (q_sq - x0) // 2
        else:
            idx0 = ((-x0) * ((q + 1) >> 1)) % q

        for idx in range(idx0, n_slots, q):
            q_shear[idx] //= q
            factors[idx].append([q, 1])

        # Higher depths e >= 2 refine valuation depth on already-struck slots
        pe = q_sq
        while pe <= hi:
            if x0 <= pe:
                idx_e = (pe - x0) // 2
            else:
                idx_e = ((-x0) * ((pe + 1) >> 1)) % pe
            for idx in range(idx_e, n_slots, pe):
                q_shear[idx] //= q
                factors[idx][-1][1] += 1
            pe *= q

    out: List[NonBinaryCoordState] = []
    for idx in range(n_slots):
        n = x0 + 2 * idx
        rem = q_shear[idx]
        fac_list = factors[idx]
        if rem > 1:
            # Theorem: rem == n => prime PA; 1 < rem < n => singleton GPF > sqrt(n)
            fac_list.append([rem, 1])

        fac_tuple = tuple((p, e) for p, e in fac_list)
        R = S = C = 1
        k = j = j0 = ell = s = B = 0
        big_omega = 0
        for p, e in fac_tuple:
            big_omega += e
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

        assert R * (S * S) * (C * C * C) == n, f"RSC mismatch at n={n}"
        sp13, tri_v = classify_13_and_triadic(k, j0, ell, s, B, R, S, C)
        gpf_val = fac_tuple[-1][0]
        out.append(
            NonBinaryCoordState(
                n=n,
                odd_idx=(n - 3) // 2,
                factors=fac_tuple,
                R=R,
                S=S,
                C=C,
                k=k,
                j=j,
                j0=j0,
                ell=ell,
                s=s,
                B=B,
                omega=len(fac_tuple),
                big_omega=big_omega,
                q_shear_terminal=rem,
                lpf=fac_tuple[0][0],
                gpf=gpf_val,
                quotient_cofactor_m=n // gpf_val,
                species_13=sp13,
                triadic_vertex=tri_v,
            )
        )
    return out


# ============================================================================
# 2. Test 1: Step83 1-Bit Borrow Shear & Non-Binary Cofactor Separation
# ============================================================================

def run_test1_step83_borrow_shear(targets_E: List[int]) -> List[Dict[str, object]]:
    """
    Verifies on reflected MUR coordinates U = E - L across all odd primes d <= sqrt(E):
      1. Carry-stepped Lower (Q_L, r_L) + Step83 1-bit borrow reconstructs (Q_U, r_U)
         with ZERO per-slot divisions and 0 discrepancies vs. divmod(E - L, d).
      2. Non-binary separation on zero-residue hits (r_U == 0 <=> r_L == r_E, b == 0):
         Q_U = Q_E - Q_L equals U // d directly, separating U == d (Q_U == 1, prime)
         from composite strikes U = m * d (Q_U >= 2) without dividing U by d.
    """
    max_e = max(targets_E)
    primes = [p for p in generate_primes_qshear(math.isqrt(max_e)) if p >= 3]
    rows: List[Dict[str, object]] = []

    for E in targets_E:
        t0 = time.perf_counter()
        M = E // 2
        active_d = [p for p in primes if p * p <= E]
        n_lower = (M - 2) // 2  # L in {3, 5, ..., M-1 or M-2}

        baseline_divmods = 2 * len(active_d) * n_lower  # Lower + Upper divmods in naive scan
        step83_divmods = len(active_d)                  # Only 1 header divmod(E, d) per prime!

        checked_pairs = 0
        borrow_zero_events = 0
        borrow_one_events = 0
        prime_self_hits_qu1 = 0
        proper_comp_hits_qu_ge2 = 0

        for d in active_d:
            Q_E, r_E = divmod(E, d)
            # Initialize L_0 = 3 without division (d == 3 -> (1, 0); d >= 5 -> (0, 3))
            Q_L, r_L = (1, 0) if d == 3 else (0, 3)

            for step_i in range(n_lower):
                L = 3 + 2 * step_i
                U = E - L

                # Step83 1-Bit Borrow Quotient-Complement Shear (0 divisions)
                b = 1 if r_L > r_E else 0
                Q_U = Q_E - Q_L - b
                r_U = (r_E - r_L + d) if b else (r_E - r_L)

                # Exact verification against Euclidean division
                assert Q_U * d + r_U == U and 0 <= r_U < d, f"Step83 failed at E={E}, L={L}, d={d}"
                checked_pairs += 1
                if b == 0:
                    borrow_zero_events += 1
                else:
                    borrow_one_events += 1

                # Non-binary cofactor separation at zero residual
                if r_U == 0:
                    assert b == 0 and r_L == r_E, "Zero residual must have borrow=0!"
                    if Q_U == 1:
                        assert U == d
                        prime_self_hits_qu1 += 1
                    else:
                        assert Q_U >= 2 and U == Q_U * d
                        proper_comp_hits_qu_ge2 += 1

                # Advance Lower (Q_L, r_L) for L + 2 via carry addition (0 divisions)
                r_nxt = r_L + 2
                if r_nxt >= d:
                    r_L = r_nxt - d
                    Q_L += 1
                else:
                    r_L = r_nxt

        elim_pct = 100.0 * (1.0 - step83_divmods / max(1, baseline_divmods))
        rows.append({
            "E": E,
            "M": M,
            "active_odd_moduli": len(active_d),
            "aligned_mur_slots": n_lower,
            "verified_QR_reflections": checked_pairs,
            "naive_slot_divmods": baseline_divmods,
            "step83_header_divmods": step83_divmods,
            "divmod_elimination_pct": round(elim_pct, 4),
            "borrow_0_count": borrow_zero_events,
            "borrow_1_count": borrow_one_events,
            "qu_eq_1_prime_self_hits": prime_self_hits_qu1,
            "qu_ge_2_composite_hits": proper_comp_hits_qu_ge2,
            "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        })
    return rows


# ============================================================================
# 3. Test 2: Binary Sieve Ambiguity vs. Non-Binary Species & Step90 chi_E(R)
# ============================================================================

def run_test2_parity_and_step90_excess(targets_E: List[int]) -> List[Dict[str, object]]:
    """
    Compares a binary cube-root congruence filter (z = floor(E^(1/3))) against
    5UP non-binary coordinate registers + Step90 Omega Excess chi_E(R) = Omega(M^2 - R^2) - 2.
    """
    max_e = max(targets_E)
    primes = generate_primes_qshear(math.isqrt(max_e))
    rows: List[Dict[str, object]] = []

    for E in targets_E:
        t0 = time.perf_counter()
        M = E // 2
        # Cube-root cutoff z = floor(E^(1/3))
        z_cube = 1
        while (z_cube + 1) ** 3 <= E:
            z_cube += 1
        W_cube = math.prod(p for p in primes if 3 <= p <= z_cube)

        lower_states = precompute_odd_5up_window(3, M - 1, active_primes=primes)
        upper_states_asc = precompute_odd_5up_window(M + 1, E - 3, active_primes=primes)
        upper_states = list(reversed(upper_states_asc))
        assert len(lower_states) == len(upper_states)

        # 1. Measure Binary Sieve Ambiguity on Upper MUR after screening p <= E^(1/3)
        binary_rough_survivors = 0
        rough_species_split: Counter[str] = Counter()
        for st_u in upper_states:
            if math.gcd(st_u.n, W_cube) == 1:
                binary_rough_survivors += 1
                rough_species_split[st_u.species_13] += 1
                # Theorem check: zero Omega >= 3 species survive cube-root screening!
                assert st_u.big_omega <= 2, f"Omega>=3 leaked past E^(1/3) at n={st_u.n}"

        # 2. Step90 Omega Product Excess chi_E(R) = Omega(L) + Omega(U) - 2 = Omega(M^2 - R^2) - 2
        chi_hist: Counter[int] = Counter()
        pp_pairs = pc_pairs = cp_pairs = cc_pairs = 0
        for st_l, st_u in zip(lower_states, upper_states):
            assert st_l.n + st_u.n == E
            chi_val = st_l.big_omega + st_u.big_omega - 2
            chi_hist[chi_val] += 1
            lp = st_l.species_13 == "P-A"
            up = st_u.species_13 == "P-A"
            if lp and up:
                assert chi_val == 0
                pp_pairs += 1
            elif lp and not up:
                assert chi_val >= 1
                pc_pairs += 1
            elif not lp and up:
                assert chi_val >= 1
                cp_pairs += 1
            else:
                assert chi_val >= 2
                cc_pairs += 1

        # Include midpoint diagonal R = 0 when M is odd
        diag_pp = 0
        n_phys = len(lower_states)
        if (M & 1) == 1:
            mid_st = precompute_odd_5up_window(M, M, active_primes=primes)[0]
            n_phys += 1
            chi_mid = 2 * mid_st.big_omega - 2
            chi_hist[chi_mid] += 1
            if mid_st.species_13 == "P-A":
                assert chi_mid == 0
                diag_pp = 1
            else:
                cc_pairs += 1

        g_total = pp_pairs + diag_pp
        assert chi_hist[0] == g_total, "Step90 chi_E(R)==0 equivalence failed!"
        assert g_total + (pc_pairs + cc_pairs) + (cp_pairs + cc_pairs) == n_phys + cc_pairs

        rows.append({
            "E": E,
            "cube_root_z": z_cube,
            "upper_cube_rough_binary_pool": binary_rough_survivors,
            "nonbinary_resolved_PA_primes": rough_species_split["P-A"],
            "nonbinary_resolved_PB_semiprimes": rough_species_split["P-B"],
            "nonbinary_resolved_SQA_squares": rough_species_split["SQ-A"],
            "binary_false_positive_pct": round(
                100.0 * (binary_rough_survivors - rough_species_split["P-A"]) / max(1, binary_rough_survivors),
                2,
            ),
            "goldbach_G_chi0": g_total,
            "chi1_prime_semiprime_near_misses": chi_hist[1],
            "chi2_count": chi_hist[2],
            "chi_ge3_deep_composites": sum(v for c, v in chi_hist.items() if c >= 3),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        })
    return rows


# ============================================================================
# 4. Test 3: Disjoint Quotient-Zone Bijection (E // m) vs. Divisor Overcount
# ============================================================================

def run_test3_quotient_zones_vs_divisor_sum(E: int) -> Dict[str, object]:
    t0 = time.perf_counter()
    primes = generate_primes_qshear(math.isqrt(E))
    odd_states = precompute_odd_5up_window(3, E, active_primes=primes)

    # 1. Verify unique GPF quotient-zone address (m, p) with GPF(m) <= p <= E // m
    seen_addresses: set[Tuple[int, int]] = set()
    species_13_cnt: Counter[str] = Counter()
    triadic_8_cnt: Counter[str] = Counter()
    zone_k1 = zone_k3 = 0

    for st in odd_states:
        species_13_cnt[st.species_13] += 1
        triadic_8_cnt[st.triadic_vertex] += 1
        if st.species_13 != "P-A":
            addr = (st.quotient_cofactor_m, st.gpf)
            assert addr not in seen_addresses, f"Duplicate quotient-zone address {addr}!"
            seen_addresses.add(addr)
            assert st.quotient_cofactor_m * st.gpf == st.n
            assert st.gpf <= E // st.quotient_cofactor_m
            if E // 2 < st.gpf <= E:
                zone_k1 += 1
            elif E // 4 < st.gpf <= E // 3 and st.quotient_cofactor_m == 3:
                assert st.n > E // 2, "Zone k=3 odd semiprime 3p leaked into Lower MUR!"
                zone_k3 += 1

    assert zone_k1 == 0, "Zone (E/2, E] generated a composite <= E!"
    exact_composites = len(seen_addresses)
    assert exact_composites + species_13_cnt["P-A"] == len(odd_states)

    # 2. Compare against bottom-up raw odd divisor strike sum through sqrt(E)
    odd_primes_root = [p for p in primes if 3 <= p <= math.isqrt(E)]
    raw_divisor_strike_sum = sum(
        ((E + p) // (2 * p)) - ((3 + p - 1) // (2 * p)) - 1  # proper odd multiples in [3, E]
        for p in odd_primes_root
    )

    return {
        "E": E,
        "total_odd_carrier_slots": len(odd_states),
        "exact_PA_primes": species_13_cnt["P-A"],
        "exact_disjoint_quotient_zone_composites": exact_composites,
        "raw_bottom_up_divisor_strike_sum": raw_divisor_strike_sum,
        "sieve_overcount_excess": raw_divisor_strike_sum - exact_composites,
        "sieve_overcount_ratio": round(raw_divisor_strike_sum / max(1, exact_composites), 4),
        "zone_E4_to_E3_upper_mur_3p_semiprimes": zone_k3,
        "species_13_distribution": {sp: species_13_cnt[sp] for sp in SPECIES_13_ORDER},
        "triadic_8_cube_distribution": dict(sorted(triadic_8_cnt.items())),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 5. Test 4: High-Range Non-Binary Scale Check (E = 510,510 & 7.388e11 Gap-540)
# ============================================================================

def run_test4_scale_benchmarks() -> Dict[str, object]:
    # A. Full 7# Primorial MUR (E = 510,510 -> 255,254 odd integers decomposed)
    t0 = time.perf_counter()
    primes_510k = generate_primes_qshear(math.isqrt(510_510))
    low_510k = precompute_odd_5up_window(3, 255_253, active_primes=primes_510k)
    upp_510k = list(reversed(precompute_odd_5up_window(255_257, 510_507, active_primes=primes_510k)))
    g_510k = sum(
        1 for sl, su in zip(low_510k, upp_510k)
        if sl.species_13 == "P-A" and su.species_13 == "P-A"
    )
    ms_510k = round((time.perf_counter() - t0) * 1000.0, 2)
    assert g_510k == 9_493, f"Expected 9,493 Goldbach pairs at 510,510, got {g_510k}"

    # B. 12-Digit Record Prime Gap-540 [738832927927, 738832928467] via pure Q_shear
    t1 = time.perf_counter()
    gap540 = precompute_odd_5up_window(738_832_927_927, 738_832_928_467)
    ms_gap540 = round((time.perf_counter() - t1) * 1000.0, 2)
    assert gap540[0].species_13 == "P-A" and gap540[-1].species_13 == "P-A"
    interior_hist = Counter(r.species_13 for r in gap540[1:-1])
    assert interior_hist["P-A"] == 0 and sum(interior_hist.values()) == 269

    # C. Localized Midpoint MUR Slice around E = 10^12 + 420 (M = 500,000,000,210, radius 2000)
    t2 = time.perf_counter()
    E_tril = 1_000_000_000_420
    M_tril = E_tril // 2
    p_tril = generate_primes_qshear(math.isqrt(E_tril))
    low_tril = precompute_odd_5up_window(M_tril - 1999, M_tril - 1, active_primes=p_tril)
    upp_tril = list(reversed(precompute_odd_5up_window(M_tril + 1, M_tril + 1999, active_primes=p_tril)))
    chi0_tril = [
        (sl.n, su.n)
        for sl, su in zip(low_tril, upp_tril)
        if (sl.big_omega + su.big_omega - 2) == 0
    ]
    ms_tril = round((time.perf_counter() - t2) * 1000.0, 2)
    assert len(chi0_tril) >= 1

    return {
        "mur_510510_full": {
            "integers_decomposed": 2 * len(low_510k),
            "certified_goldbach_pairs": g_510k,
            "elapsed_ms": ms_510k,
        },
        "record_gap_540_at_7_388e11": {
            "endpoints": [gap540[0].n, gap540[-1].n],
            "interior_13_species": dict(interior_hist),
            "sample_12d_qshear_prime": max(r.q_shear_terminal for r in gap540[1:-1]),
            "elapsed_ms": ms_gap540,
        },
        "localized_1e12_plus_420_mur_slice": {
            "E": E_tril,
            "slice_pairs_evaluated": len(low_tril),
            "chi0_goldbach_pairs_found": len(chi0_tril),
            "closest_midpoint_pair_K_min": (M_tril - chi0_tril[-1][0], chi0_tril[-1]),
            "elapsed_ms": ms_tril,
        },
    }


def write_csv_table(rows: List[Dict[str, object]], path: Path) -> None:
    if not rows:
        return
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description="Non-Binary 5UP / OMC / MUR Test Suite")
    parser.add_argument(
        "--out-dir", type=Path, default=Path("5up_nonbinary_test_results"), help="Output directory"
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    print("=== [TEST 1] STEP 83 1-BIT BORROW SHEAR & NON-BINARY COFACTOR SEPARATION ===")
    t1_rows = run_test1_step83_borrow_shear([210, 2246, 2688, 30030, 60060])
    for r in t1_rows:
        print(
            f"  E={r['E']:>6} | QR pairs={r['verified_QR_reflections']:>7} | "
            f"divmods: {r['naive_slot_divmods']:>7} -> {r['step83_header_divmods']:>2} "
            f"(-{r['divmod_elimination_pct']:.3f}%) | "
            f"Q_U==1 (prime)={r['qu_eq_1_prime_self_hits']:>2}, Q_U>=2 (comp)={r['qu_ge_2_composite_hits']:>5} "
            f"({r['elapsed_ms']} ms)"
        )
    write_csv_table(t1_rows, args.out_dir / "test1_step83_borrow_shear.csv")

    print("\n=== [TEST 2] CUBE-ROOT BINARY BLINDNESS VS. NON-BINARY Q_SHEAR & STEP 90 CHI_E ===")
    t2_rows = run_test2_parity_and_step90_excess([2246, 2688, 30030, 60060])
    for r in t2_rows:
        print(
            f"  E={r['E']:>6} (z={r['cube_root_z']:>2}) | Binary rough pool={r['upper_cube_rough_binary_pool']:>5} "
            f"-> PA={r['nonbinary_resolved_PA_primes']:>4}, P-2={r['nonbinary_resolved_PB_semiprimes']:>4}, "
            f"SQA={r['nonbinary_resolved_SQA_squares']:>2} (Binary false-pos={r['binary_false_positive_pct']:>5.2f}%) | "
            f"chi=0 (G)={r['goldbach_G_chi0']:>4}, chi=1={r['chi1_prime_semiprime_near_misses']:>4}"
        )
    write_csv_table(t2_rows, args.out_dir / "test2_nonbinary_parity_and_chiE.csv")

    print("\n=== [TEST 3] DISJOINT QUOTIENT-ZONE BIJECTION (E // m) VS. DIVISOR OVERCOUNT ===")
    t3_rep = run_test3_quotient_zones_vs_divisor_sum(30_030)
    print(
        f"  E={t3_rep['E']} | Exact odd composites={t3_rep['exact_disjoint_quotient_zone_composites']} "
        f"(0 overlaps) vs. Raw divisor strikes={t3_rep['raw_bottom_up_divisor_strike_sum']} "
        f"(+{t3_rep['sieve_overcount_excess']} overcount, {t3_rep['sieve_overcount_ratio']}x) | "
        f"Zone (E/4, E/3] Upper-MUR 3p hits={t3_rep['zone_E4_to_E3_upper_mur_3p_semiprimes']}"
    )

    print("\n=== [TEST 4] HIGH-RANGE Q_SHEAR & LOCALIZED MUR BENCHMARKS ===")
    t4_rep = run_test4_scale_benchmarks()
    m510 = t4_rep["mur_510510_full"]
    g540 = t4_rep["record_gap_540_at_7_388e11"]
    tril = t4_rep["localized_1e12_plus_420_mur_slice"]
    print(
        f"  Full MUR E=510,510 ({m510['integers_decomposed']:,} ints): G_E={m510['certified_goldbach_pairs']} ({m510['elapsed_ms']} ms)\n"
        f"  Gap-540 at 7.388e11: {g540['interior_13_species']} | Max Q_shear prime={g540['sample_12d_qshear_prime']} ({g540['elapsed_ms']} ms)\n"
        f"  MUR E=10^12+420 (1,000 pairs): chi=0 pairs={tril['chi0_goldbach_pairs_found']}, "
        f"K_min={tril['closest_midpoint_pair_K_min'][0]} -> {tril['closest_midpoint_pair_K_min'][1]} ({tril['elapsed_ms']} ms)"
    )

    summary = {
        "test1_step83_borrow_shear": t1_rows,
        "test2_parity_and_step90_chiE": t2_rows,
        "test3_quotient_zones_E30030": t3_rep,
        "test4_scale_benchmarks": t4_rep,
    }
    out_json = args.out_dir / "nonbinary_5up_full_report.json"
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nALL 4 NON-BINARY 5UP TESTS PASSED -> Saved {out_json}")


if __name__ == "__main__":
    main()