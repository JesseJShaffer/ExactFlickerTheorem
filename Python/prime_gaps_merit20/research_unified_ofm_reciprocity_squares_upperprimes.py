#!/usr/bin/env python3
"""
research_unified_ofm_reciprocity_squares_upperprimes.py

Unified 5UP / 5iBER / FiberSpace Prime-Gap Research Engine integrating:
1. Orthogonal Frequency Multiplexer (OFM):
   - Exact truncated-frame slot count C(K, q, c) = floor(K/q) + 1_{c <= K mod q}
   - Separation of Redundant Prefix Shear (LPF <= Q, q | u) vs. True Tail Strikes (LPF > Q)
   - Burau-TDM step coalescence energy (d1 + d2)^2 - (d1^2 + d2^2) = 2*d1*d2
2. Square-Root Quotient Reciprocity (SquareRootReciprocityAndShearWaveMap):
   - Exact natural-number involution for 0 < d and d^2 <= u:
     Q = u // d, R = u % d  ==>  u // Q == d  and  u % Q == R == u % d
3. Procession of Squares & Linear Difference-of-Squares Secants:
   - Y_sq(u) = max{d | u : d <= sqrt(u)}, Z_sq(u) = u // Y_sq(u)
   - Verifies (Y_Unit, Z_Unit) == (Y_sq, Z_sq) on 100% of post-C_3 survivors
   - Linear difference-of-squares u = m^2 - h^2 = 2*sum_{k=h}^m k - (m + h)
4. UpperPrimes & Mirrored MUR Anti-Shield Interior:
   - Upper cofactor pinch p_2 in (sqrt(B), floor(B / q_next)]
   - Mirrored composite-composite MUR pairs (M - k, M + k) across the gap interior
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
import json
import math
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 1. Sieve-Free 5iBER Wave-Horizon Prime Generator & Exact Utilities
# ============================================================================

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    certified_primes = [2]
    for _ in range(3):  # 2 -> 6 -> 30 -> 210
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


def integer_cbrt_floor(n: int) -> int:
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        x_next = (2 * x + n // (x * x)) // 3
        if x_next >= x:
            break
        x = x_next
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def linear_diff_of_squares(m: int, h: int) -> int:
    """
    Lean-compatible degree-1 difference of squares (zero polynomial expansion):
    m^2 - h^2 = 2 * sum_{k=h}^{m} k - (m + h)  for m >= h >= 0.
    """
    assert m >= h >= 0
    val = (m - h + 1) * (m + h) - (m + h)
    assert val == m * m - h * h
    return val


def verify_sqrt_quotient_reciprocity(N: int, d: int) -> Tuple[int, int]:
    """
    Verifies the FiberSpace theorem `sqrt_quotient_reciprocity`:
    For 0 < d and d * d <= N, let Q = N // d and R = N % d.
    Then d <= Q, N // Q == d, and N % Q == R == N % d.
    """
    assert d > 0 and d * d <= N
    Q, R = divmod(N, d)
    assert d <= Q
    assert (N // Q) == d, f"Reciprocity quotient failed for N={N}, d={d}"
    assert (N % Q) == R, f"Reciprocity remainder failed for N={N}, d={d}"
    return Q, R


def ofm_truncated_frame_count(A: int, H: int, q: int) -> Tuple[int, int, int]:
    """
    Exact OFM single-channel slot count on x_j = A + 2*(j-1), 1 <= j <= H:
    Returns (count, canonical_phase_c in 1..q, pulse_stuffing_bit in {0,1}).
    """
    inv2 = (q + 1) >> 1
    # Solve A + 2*(j - 1) == 0 (mod q) => j - 1 == -A * 2^-1 (mod q)
    j0_zero_based = ((-A) * inv2) % q
    c_phase = j0_zero_based + 1  # canonical phase in 1..q
    rem = H % q
    pulse_bit = 1 if c_phase <= rem else 0
    cnt = (H // q) + pulse_bit
    return cnt, c_phase, pulse_bit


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


def all_divisors_from_factors(factors: Tuple[Tuple[int, int], ...]) -> List[int]:
    divs = [1]
    for p, e in factors:
        p_pows = [p ** i for i in range(e + 1)]
        divs = [d * pp for d in divs for pp in p_pows]
    divs.sort()
    return divs


# ============================================================================
# 2. Integrated 4-System Decomposer on an Odd Window J = [A, B]
# ============================================================================

def decompose_odd_window_unified(
    A: int, B: int, primes_up_to_sqrtB: List[int]
) -> List[Dict[str, object]]:
    assert A % 2 == 1 and B % 2 == 1 and A <= B
    H = (B - A) // 2 + 1
    q_shear = [A + 2 * i for i in range(H)]
    factors: List[List[Tuple[int, int]]] = [[] for _ in range(H)]

    for q in primes_up_to_sqrtB:
        if q == 2:
            continue
        pe = q
        e = 1
        while pe <= B:
            i0 = ((-A) * ((pe + 1) >> 1)) % pe
            if e == 1 and pe == q:
                # Verify OFM truncated-frame formula against exact ray hits
                ofm_cnt, _, _ = ofm_truncated_frame_count(A, H, q)
                ray_cnt = len(range(i0, H, q))
                assert ofm_cnt == ray_cnt
            for idx in range(i0, H, pe):
                q_shear[idx] //= q
                if e == 1:
                    factors[idx].append((q, 1))
                else:
                    factors[idx][-1] = (q, e)
            pe *= q
            e += 1

    records: List[Dict[str, object]] = []
    for idx in range(H):
        u = A + 2 * idx
        rem = q_shear[idx]
        if rem > 1:
            factors[idx].append((rem, 1))
        fac = tuple(factors[idx])
        k = j = j0 = ell = s = B_amp = 0
        R = S = C = 1
        for p, e in fac:
            if e == 1:
                R *= p
                k += 1
            elif (e & 1) == 0:
                b_i = e // 2
                S *= p ** b_i
                j += 1
                j0 += 1
                B_amp += b_i
            else:
                b_i = (e - 3) // 2
                C *= p
                ell += 1
                if b_i > 0:
                    S *= p ** b_i
                    j += 1
                    s += 1
                    B_amp += b_i

        assert R * (S * S) * (C * C * C) == u
        omega = len(fac)
        big_omega = sum(e for _, e in fac)
        sp13 = classify_13_species(k, j0, ell, s, B_amp)
        pure_pk = f"Pure P-{k}" if sp13 == "P-B" else None

        # Unit Procession coordinates
        lpf = fac[0][0]
        gpf = fac[-1][0]
        Y_unit = lpf
        Z_unit = u // lpf

        # Procession of Squares coordinates: Y_sq = max{d | u : d <= sqrt(u)}
        sqrt_u = math.isqrt(u)
        divs = all_divisors_from_factors(fac)
        Y_sq = max(d for d in divs if d <= sqrt_u)
        Z_sq = u // Y_sq

        # Verify Square-Root Quotient Reciprocity on (u, lpf) when lpf <= sqrt(u)
        if lpf <= sqrt_u:
            verify_sqrt_quotient_reciprocity(u, lpf)
        verify_sqrt_quotient_reciprocity(u, Y_sq)

        # Difference-of-squares secant representation u = m^2 - h^2 for odd factors
        m_sec = (Z_sq + Y_sq) // 2
        h_sec = (Z_sq - Y_sq) // 2
        assert linear_diff_of_squares(m_sec, h_sec) == u

        records.append({
            "u": u,
            "factors": fac,
            "omega": omega,
            "big_omega": big_omega,
            "species_13": sp13,
            "pure_pk": pure_pk,
            "indexed_tag": f"P{k}/SQ{j}(j0={j0})/C{ell}[s{s};B{B_amp}]",
            "lpf": lpf,
            "gpf": gpf,
            "Y_unit": Y_unit,
            "Z_unit": Z_unit,
            "Y_sq": Y_sq,
            "Z_sq": Z_sq,
            "unit_eq_squares_procession": (Y_unit == Y_sq and Z_unit == Z_sq),
            "secant_m": m_sec,
            "secant_h": h_sec,
            "cofactor_m_of_gpf": u // gpf,
        })
    return records


# ============================================================================
# 3. Complete 4-System Audit on Gap 282 (436,273,009 -> 436,273,291)
# ============================================================================

def audit_gap282_four_systems(out_dir: Path) -> Dict[str, object]:
    p_lo = 436_273_009
    p_hi = 436_273_291
    A = p_lo + 2
    B = p_hi - 2
    H = (B - A) // 2 + 1  # 140 odd interior slots
    Q = 37
    S_sqrt = math.isqrt(B)  # 20,887
    C3_cbrt = integer_cbrt_floor(B)  # 758

    # Linear difference-of-squares verification of single square shell
    shell_span = linear_diff_of_squares(S_sqrt + 1, S_sqrt)
    assert S_sqrt * S_sqrt < A <= B < S_sqrt * S_sqrt + shell_span

    primes_pool = wave_horizon_primes(S_sqrt + 200)
    primes_le_S = [p for p in primes_pool if p <= S_sqrt]
    q_next_C3 = next(p for p in primes_pool if p > C3_cbrt)  # 761

    records = decompose_odd_window_unified(A, B, primes_le_S)
    assert len(records) == 140

    # --- A. Reconcile T_37 = 52 and OFM Redundant Shear vs. True Tail Strikes ---
    # 1) Across all 140 slots of J: raw strikes by primes 37 < q <= S_sqrt
    raw_ofm_strikes_gt37_le_S = 0
    redundant_prefix_shear_gt37_le_S = 0
    true_tail_strikes_gt37_le_S_distinct = 0
    true_tail_strikes_gt37_le_S_with_mult = 0
    all_prime_factors_gt37_on_R37_distinct = 0
    all_prime_factors_gt37_on_R37_with_mult = 0

    survivors_Q37 = [r for r in records if r["lpf"] > Q]
    survivors_C3 = [r for r in records if r["lpf"] > C3_cbrt]
    B_37 = len(survivors_Q37)
    assert B_37 == 43

    prime_hits_on_R37_le_S: Dict[int, List[int]] = defaultdict(list)
    overlap_le_S_by_species: Counter[str] = Counter()

    for r in records:
        u = r["u"]
        fac_gt37_le_S = [(p, e) for p, e in r["factors"] if Q < p <= S_sqrt]
        fac_gt37_all = [(p, e) for p, e in r["factors"] if p > Q]

        raw_ofm_strikes_gt37_le_S += len(fac_gt37_le_S)
        if r["lpf"] <= Q:
            # Slot already owned by prefix prime <= 37: Redundant Prefix Shear!
            redundant_prefix_shear_gt37_le_S += len(fac_gt37_le_S)
        else:
            # Survivor in R_37
            true_tail_strikes_gt37_le_S_distinct += len(fac_gt37_le_S)
            true_tail_strikes_gt37_le_S_with_mult += sum(e for _, e in fac_gt37_le_S)
            all_prime_factors_gt37_on_R37_distinct += len(fac_gt37_all)
            all_prime_factors_gt37_on_R37_with_mult += sum(e for _, e in fac_gt37_all)
            for p, _ in fac_gt37_le_S:
                prime_hits_on_R37_le_S[p].append(u)
            ov = len(fac_gt37_le_S) - 1
            if ov > 0:
                sp_key = r["pure_pk"] or r["species_13"]
                overlap_le_S_by_species[sp_key] += ov

    # Verify exact OFM shear conservation:
    # Raw OFM strikes (37 < q <= S) == Redundant Prefix Shear + True Tail Strikes on R_37
    assert (
        raw_ofm_strikes_gt37_le_S
        == redundant_prefix_shear_gt37_le_S + true_tail_strikes_gt37_le_S_distinct
    )

    # --- B. Verify Two-Sided Survival & Reciprocity Boundary at C_3 = 758 ---
    # Every composite surviving past C_3 = 758 has Omega(u) = 2, so:
    # 1) Species is strictly Pure P-2 (since SQ-A = 0 in single square shell)
    # 2) Unit Procession == Procession of Squares: (Y_unit, Z_unit) == (Y_sq, Z_sq)
    # 3) Zero multi-owner overlap: each slot has exactly 1 prime factor in (758, 20887]
    #    and 1 reflected prime cofactor in (20887, B // 761]
    post_c3_lpf_owners: List[int] = []
    for r in survivors_C3:
        assert r["big_omega"] == 2
        assert r["pure_pk"] == "Pure P-2"
        assert r["unit_eq_squares_procession"] is True
        p1, p2 = r["Y_sq"], r["Z_sq"]
        assert C3_cbrt < p1 <= S_sqrt < p2 <= (B // q_next_C3)
        post_c3_lpf_owners.append(p1)

    B_C3 = len(survivors_C3)
    T_C3_le_S = len(post_c3_lpf_owners)
    assert T_C3_le_S == B_C3  # ZERO overlap above C_3!

    # --- C. Verify Burau Step-Coalescence Energy (2 * d1 * d2) ---
    pts_Q37 = [p_lo] + [r["u"] for r in survivors_Q37] + [p_hi]
    energy_Q37 = sum(
        (pts_Q37[i + 1] - pts_Q37[i]) ** 2 for i in range(len(pts_Q37) - 1)
    )
    pts_C3 = [p_lo] + [r["u"] for r in survivors_C3] + [p_hi]
    energy_C3 = sum(
        (pts_C3[i + 1] - pts_C3[i]) ** 2 for i in range(len(pts_C3) - 1)
    )

    cur_pts = list(pts_Q37)
    coalescence_gain_Q37_to_C3 = 0
    for r in survivors_Q37:
        if r["lpf"] <= C3_cbrt:
            idx = cur_pts.index(r["u"])
            d1 = cur_pts[idx] - cur_pts[idx - 1]
            d2 = cur_pts[idx + 1] - cur_pts[idx]
            coalescence_gain_Q37_to_C3 += 2 * d1 * d2
            cur_pts.pop(idx)
    assert energy_Q37 + coalescence_gain_Q37_to_C3 == energy_C3

    coalescence_gain_C3_to_final = 0
    for r in survivors_C3:
        idx = cur_pts.index(r["u"])
        d1 = cur_pts[idx] - cur_pts[idx - 1]
        d2 = cur_pts[idx + 1] - cur_pts[idx]
        coalescence_gain_C3_to_final += 2 * d1 * d2
        cur_pts.pop(idx)
    assert energy_C3 + coalescence_gain_C3_to_final == (p_hi - p_lo) ** 2

    # --- D. Verify UpperPrimes Mirrored MUR Anti-Shield Interior ---
    M_gap = (p_lo + p_hi) // 2  # 436,273,150
    r_max = (p_hi - p_lo) // 2  # 141
    by_u = {r["u"]: r for r in records}
    mirrored_cc_pairs = 0
    for k_rad in range(1, r_max, 2):
        L_slot = M_gap - k_rad
        U_slot = M_gap + k_rad
        assert by_u[L_slot]["species_13"] != "P-A"
        assert by_u[U_slot]["species_13"] != "P-A"
        # Linear difference of squares on MUR product shell C_k = M^2 - k^2
        assert linear_diff_of_squares(M_gap, k_rad) == L_slot * U_slot
        mirrored_cc_pairs += 1
    assert mirrored_cc_pairs == 70  # All 70 mirrored radii are composite-composite

    # Write CSV slot-by-slot comparison ledger
    csv_path = out_dir / "gap282_unified_4system_slot_ledger.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "u",
            "offset_from_p",
            "species_13",
            "pure_pk",
            "indexed_tag",
            "lpf_Y_unit",
            "Z_unit",
            "Y_sq",
            "Z_sq",
            "unit_eq_squares",
            "secant_m",
            "secant_h",
            "gpf",
            "survives_Q37",
            "survives_C3_758",
        ])
        for r in records:
            writer.writerow([
                r["u"],
                r["u"] - p_lo,
                r["species_13"],
                r["pure_pk"] or "",
                r["indexed_tag"],
                r["Y_unit"],
                r["Z_unit"],
                r["Y_sq"],
                r["Z_sq"],
                r["unit_eq_squares_procession"],
                r["secant_m"],
                r["secant_h"],
                r["gpf"],
                r["lpf"] > Q,
                r["lpf"] > C3_cbrt,
            ])

    summary = {
        "gap_endpoints": [p_lo, p_hi],
        "gap_size_Delta": p_hi - p_lo,
        "odd_interior_slots_H": H,
        "square_shell_S": S_sqrt,
        "cube_root_horizon_C3": C3_cbrt,
        "next_prime_above_C3": q_next_C3,
        "upper_gpf_ceiling_on_RC3": B // q_next_C3,
        "ofm_and_T37_reconciliation": {
            "R_37_survivors_B37": B_37,
            "raw_ofm_strikes_gt37_le_sqrtB_on_full_J": raw_ofm_strikes_gt37_le_S,
            "redundant_prefix_shear_gt37_le_sqrtB_on_LPF_le_37": redundant_prefix_shear_gt37_le_S,
            "true_tail_strikes_gt37_le_sqrtB_on_R37_distinct": true_tail_strikes_gt37_le_S_distinct,
            "true_tail_strikes_gt37_le_sqrtB_on_R37_with_mult": true_tail_strikes_gt37_le_S_with_mult,
            "all_prime_factors_gt37_on_R37_distinct": all_prime_factors_gt37_on_R37_distinct,
            "all_prime_factors_gt37_on_R37_with_mult": all_prime_factors_gt37_on_R37_with_mult,
            "sqrtB_projector_overlaps_on_R37": true_tail_strikes_gt37_le_S_distinct - B_37,
            "overlap_breakdown_by_species": dict(overlap_le_S_by_species),
        },
        "two_sided_boundary_at_C3": {
            "left_side_RC3_survivors": B_C3,
            "right_side_SQ_A_in_RC3": 0,
            "right_side_Pure_P2_in_RC3": T_C3_le_S,
            "post_C3_projector_overlaps": T_C3_le_S - B_C3,
            "unit_eq_squares_procession_on_RC3": True,
            "primes_in_interior": B_C3 - T_C3_le_S,
        },
        "burau_step_coalescence_energy": {
            "E_at_Q37": energy_Q37,
            "coalescence_gain_Q37_to_C3": coalescence_gain_Q37_to_C3,
            "E_at_C3": energy_C3,
            "coalescence_gain_C3_to_final": coalescence_gain_C3_to_final,
            "E_final_Delta_sq": (p_hi - p_lo) ** 2,
        },
        "upperprimes_mirrored_mur_interior": {
            "midpoint_M": M_gap,
            "boundary_radius_r": r_max,
            "mirrored_composite_composite_pairs": mirrored_cc_pairs,
        },
    }

    json_path = out_dir / "gap282_unified_4system_audit.json"
    json_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    return summary


# ============================================================================
# 4. Sweep Local Relative Boundary J(p_n) = [p_n + 2, p_n + 2H]
# ============================================================================

def sweep_two_sided_boundary_windows(out_dir: Path) -> Dict[str, object]:
    test_primes = [101, 503, 1009, 5003, 10007, 50021, 100003, 436_273_009]
    max_B = max(p + 2 * int(math.ceil((math.log(p) ** 2))) + 20 for p in test_primes)
    primes_pool = wave_horizon_primes(math.isqrt(max_B) + 500)

    rows = []
    for p_n in test_primes:
        H = max(4, int(math.ceil(1.0 * (math.log(p_n) ** 2))))
        A = p_n + 2
        B = p_n + 2 * H
        S = math.isqrt(B)
        C3 = integer_cbrt_floor(B)
        primes_le_S = [p for p in primes_pool if p <= S]

        recs = decompose_odd_window_unified(A, B, primes_le_S)
        r_c3 = [r for r in recs if r["lpf"] > C3]

        left_supply = len(r_c3)
        right_sq_a = sum(1 for r in r_c3 if r["species_13"] == "SQ-A")
        right_pure_p2 = sum(1 for r in r_c3 if r["pure_pk"] == "Pure P-2")
        primes_found = sum(1 for r in recs if r["species_13"] == "P-A")

        # Verify that every composite in R_{C3} has Unit == Procession of Squares
        for r in r_c3:
            if r["species_13"] != "P-A":
                assert r["unit_eq_squares_procession"] is True

        # Verify exact Two-Sided Boundary Identity:
        # Left_Supply - (Right_SQ_A + Right_Pure_P2) == Primes_in_J
        assert left_supply - (right_sq_a + right_pure_p2) == primes_found

        rows.append({
            "p_n": p_n,
            "H_odd_slots": H,
            "window": [A, B],
            "C3_cbrt": C3,
            "S_sqrt": S,
            "LEFT_SIDE_RC3_Supply": left_supply,
            "RIGHT_SIDE_SQ_A": right_sq_a,
            "RIGHT_SIDE_Pure_P2": right_pure_p2,
            "NET_MARGIN_Primes_in_J": primes_found,
            "unit_eq_squares_on_all_RC3_composites": True,
        })

    payload = {"two_sided_boundary_sweep": rows}
    out_path = out_dir / "two_sided_boundary_sweep.json"
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Unified 4-System OFM + Reciprocity + Squares + UpperPrimes Research Engine"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("5up_burau_gpf_gap_research"),
        help="Output directory for JSON and CSV ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    rep = audit_gap282_four_systems(args.out_dir)
    sweep = sweep_two_sided_boundary_windows(args.out_dir)

    ofm = rep["ofm_and_T37_reconciliation"]
    bdy = rep["two_sided_boundary_at_C3"]
    nrg = rep["burau_step_coalescence_energy"]

    print("=== UNIFIED 4-SYSTEM RESEARCH VERIFICATION PASS ===")
    print(
        f"1. OFM & Shear (Q=37 -> S={rep['square_shell_S']}): "
        f"Raw OFM strikes on J = {ofm['raw_ofm_strikes_gt37_le_sqrtB_on_full_J']} "
        f"(Redundant Prefix Shear = {ofm['redundant_prefix_shear_gt37_le_sqrtB_on_LPF_le_37']} "
        f"+ True Tail Strikes on R_37 = {ofm['true_tail_strikes_gt37_le_sqrtB_on_R37_distinct']})"
    )
    print(
        f"2. R_37 Overlap Ledger: |R_37|={ofm['R_37_survivors_B37']}, "
        f"True Tail Strikes (<=sqrtB)={ofm['true_tail_strikes_gt37_le_sqrtB_on_R37_distinct']} "
        f"(Overlaps={ofm['sqrtB_projector_overlaps_on_R37']}: {ofm['overlap_breakdown_by_species']}), "
        f"All prime factors >37 on R_37: distinct={ofm['all_prime_factors_gt37_on_R37_distinct']}, "
        f"with_mult={ofm['all_prime_factors_gt37_on_R37_with_mult']}"
    )
    print(
        f"3. Two-Sided Boundary at C_3={rep['cube_root_horizon_C3']}: "
        f"Left Supply |R_C3|={bdy['left_side_RC3_survivors']} vs. "
        f"Right Demand (SQ-A={bdy['right_side_SQ_A_in_RC3']} + Pure P-2={bdy['right_side_Pure_P2_in_RC3']}) "
        f"| Overlaps={bdy['post_C3_projector_overlaps']} | Unit==Squares={bdy['unit_eq_squares_procession_on_RC3']}"
    )
    print(
        f"4. Burau Step Energy: E(Q37)={nrg['E_at_Q37']} + {nrg['coalescence_gain_Q37_to_C3']} "
        f"-> E(C3)={nrg['E_at_C3']} + {nrg['coalescence_gain_C3_to_final']} == {nrg['E_final_Delta_sq']}"
    )
    print(f"Saved ledgers to: {args.out_dir.resolve()}")


if __name__ == "__main__":
    main()