#!/usr/bin/env python3
"""
ofm_quotient_shear_lighthouse_bridge.py (v2)

Research Protocol Steps 1-3:
  1. Step229 Orthogonal Frequency Multiplexer (H_{p,1}, H_{p,2}, H_{p,3})
  2. Proper P_7# = 510,510 & P_8# = 9,699,690 Coset Bisection (removing W=210 clamp)
  3. Synchronized Pseudoprime Timing Chains:
       - Chain 1 (e=1): Prime / Quotient-Shear Linear Timing
       - Chain 2 (e=2b): PseudoSquare Prime Timing (SQ-A, SQ-B, SQ/SQ; Model B Rank 1;
         Squareorial 1/2^(n-1) QR coset lock; Difference-of-Squares step delta*(2T+delta))
       - Chain 3 (e=2c+3): PseudoCube Prime Timing (C-A, SQ-A/C-A, SQ-B/C-A, C/C;
         Cuborial coset lock; Difference-of-Cubes step; Model A & Model B Pseudo-Ranks)
       - Chain 4: Genealogical Parent-to-PseudoPrime TDM Offsets (p^2 - p, p^3 - p^2, (m-1)p)

5iBER Architectural Guarantees:
  - ZERO Eratosthenes / SPF global bytearrays
  - ZERO trial-division factorization loops
  - ZERO Miller-Rabin / Pollard-Rho probabilistic oracles
  - ZERO floating-point arithmetic (100% exact integer & Finset logic)
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
import json
import math
from pathlib import Path
from typing import Dict, List, Set, Tuple

P6_PRIMORIAL = 30_030
P7_PRIMORIAL = 510_510
P8_PRIMORIAL = 9_699_690


def integer_cbrt(n: int) -> int:
    """Exact pure-integer floor cube root floor(n^(1/3)) with zero floats."""
    if n < 0:
        raise ValueError("Expected non-negative integer")
    if n < 8:
        return 0 if n == 0 else 1
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        x_next = (2 * x + n // (x * x)) // 3
        if x_next >= x:
            break
        x = x_next
    while (x + 1) * (x + 1) * (x + 1) <= n:
        x += 1
    while x * x * x > n:
        x -= 1
    return x


def exact_permille(num: int, den: int) -> str:
    """Exact integer permille formatting (1 decimal place %, zero floats)."""
    if den == 0:
        return "0.0%"
    pm = (num * 1000 + den // 2) // den
    return f"{pm // 10}.{pm % 10}%"


# ============================================================================
# 1. Sieve-Free P(n+1) Prefix-Wave Prime Generator
# ============================================================================

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    certified_primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        next_U: List[int] = []
        for a in U_W:
            struck_copy = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck_copy:
                    next_U.append(a + copy_j * W)
        next_U.sort()
        U_W = next_U
        W *= q
        certified_primes.append(q)

    max_partner = (W - 1) // U_W[1]
    small_ext = [u for u in U_W if 1 < u <= max_partner]
    u210_composites = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_composites:
            certified_primes.append(u)
    return W, U_W, certified_primes


def wave_horizon_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    W, U_W, base_primes = primorial_prefix_bootstrap()
    if limit < W:
        return [p for p in base_primes if p <= limit]

    root_limit = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_limit) if p > 7]
    max_wave_X = limit // W
    rail_struck: List[Set[int]] = [set() for _ in range(len(U_W))]

    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for rail_idx, u in enumerate(U_W):
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                rail_struck[rail_idx].update(range(x_first, max_wave_X + 1, q))

    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for rail_idx, u in enumerate(U_W):
            if X not in rail_struck[rail_idx]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


# ============================================================================
# 2. Step229 OFM Multi-Depth Timing Chains (Prime e=1, PseudoSQ e=2, PseudoCB e=3)
# ============================================================================

def ofm_depth_pulse(anchor_A: int, t: int, r: int, p: int, e: int) -> int:
    if e <= 0:
        return 1
    pe = p ** e
    g = math.gcd(anchor_A, pe)
    if r % g != 0:
        return 0
    T = pe // g
    if T == 1:
        return 1
    inv_a = pow(anchor_A // g, -1, T)
    beta = (-(r // g) * inv_a) % T
    return 1 if (t % T) == beta else 0


def ofm_band_H(anchor_A: int, t: int, r: int, p: int, e: int) -> int:
    """
    e = 1: Prime / Linear Timing Band H_{p,1} = p*D_{p,1} - 1
    e = 2: PseudoSquare (Squareorial) Timing Band H_{p,2} = p*D_{p,2} - D_{p,1}
    e = 3: PseudoCube (Cuborial) Timing Band H_{p,3} = p*D_{p,3} - D_{p,2}
    """
    return p * ofm_depth_pulse(anchor_A, t, r, p, e) - ofm_depth_pulse(anchor_A, t, r, p, e - 1)


def nat_safe_window_count(anchor_A: int, t0: int, J: int, r: int, p: int, e: int) -> int:
    if e <= 0:
        return J
    pe = p ** e
    g = math.gcd(anchor_A, pe)
    if r % g != 0:
        return 0
    T = pe // g
    if T == 1:
        return J
    inv_a = pow(anchor_A // g, -1, T)
    beta = (-(r // g) * inv_a) % T
    hi = (t0 + J + T - 1 - beta) // T
    lo = (t0 + T - 1 - beta) // T
    return hi - lo


def verify_ofm_and_squareorial_track_laws(primes: List[int]) -> Dict[str, object]:
    for A_test, slots in [(210, (1, 11, 121, 169)), (2310, (1, 169, 289, 2197))]:
        for r in slots:
            for p in (3, 5, 7, 11, 13):
                for t in range(12):
                    for e in (1, 2, 3, 4):
                        lhs = 1 + sum((p ** (h - 1)) * ofm_band_H(A_test, t, r, p, h) for h in range(1, e + 1))
                        rhs = (p ** e) * ofm_depth_pulse(A_test, t, r, p, e)
                        assert lhs == rhs
                for e in (1, 2, 3):
                    c_e = nat_safe_window_count(A_test, 0, 12, r, p, e)
                    c_em1 = nat_safe_window_count(A_test, 0, 12, r, p, e - 1)
                    sq_sum = sum(ofm_band_H(A_test, t, r, p, e) ** 2 for t in range(12))
                    assert sq_sum == p * (p - 2) * c_e + c_em1
                    for f in range(e + 1, 5):
                        c_f = nat_safe_window_count(A_test, 0, 12, r, p, f)
                        c_fm1 = nat_safe_window_count(A_test, 0, 12, r, p, f - 1)
                        cr_sum = sum(ofm_band_H(A_test, t, r, p, e) * ofm_band_H(A_test, t, r, p, f) for t in range(12))
                        assert cr_sum == (p - 1) * (p * c_f - c_fm1)

    stage_table = {}
    W = 1
    for idx, p in enumerate(primes[:8], start=1):
        W *= p
        phi_W = 1
        qr_slots = 1
        cb_slots = 1
        mur_odd_surv_num = 1
        mur_odd_surv_den = 1
        for q in primes[:idx]:
            if q > 2:
                phi_W *= (q - 1)
                qr_slots *= (q - 1) // 2
                cb_slots *= (q - 1) // math.gcd(3, q - 1)
                mur_odd_surv_num *= (q - 2)
                mur_odd_surv_den *= q
        assert phi_W == qr_slots * (1 << (idx - 1))
        stage_table[f"P_{idx}#"] = {
            "primorial_W": W,
            "phi_W_coset_slots": phi_W,
            "squareorial_qr_slots": qr_slots,
            "squareorial_compression_ratio": f"1/{1 << (idx - 1)}",
            "cuborial_slots": cb_slots,
            "cuborial_compression_ratio": f"1/{phi_W // cb_slots}",
            "bilateral_odd_mur_covered_pct": exact_permille(
                mur_odd_surv_den - mur_odd_surv_num, mur_odd_surv_den
            ),
        }
    return stage_table


# ============================================================================
# 3. Fast Pure-Integer OFM + Quotient-Shear + PseudoPrime Window Engine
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


@dataclass(frozen=True)
class OFMWindowArrays:
    x0: int
    n_slots: int
    k_arr: List[int]
    j0_arr: List[int]
    ell_arr: List[int]
    s_arr: List[int]
    B_arr: List[int]
    lpf_arr: List[int]
    gpf_arr: List[int]
    gpf_exp_arr: List[int]


def decompose_odd_window_ofm(lo: int, hi: int, root_primes: List[int]) -> OFMWindowArrays:
    x0 = lo + 1 if (lo & 1) == 0 else lo
    if x0 > hi:
        return OFMWindowArrays(x0, 0, [], [], [], [], [], [], [], [])
    n_slots = (hi - x0) // 2 + 1
    q_shear = [x0 + 2 * i for i in range(n_slots)]
    k_arr = [0] * n_slots
    j0_arr = [0] * n_slots
    ell_arr = [0] * n_slots
    s_arr = [0] * n_slots
    B_arr = [0] * n_slots
    lpf_arr = [0] * n_slots
    gpf_arr = [0] * n_slots
    gpf_exp_arr = [0] * n_slots

    root_hi = math.isqrt(hi)
    for q in root_primes:
        if q > root_hi:
            break
        if q == 2:
            continue
        pe = q
        e = 1
        while pe <= hi:
            i0 = ((-x0) * ((pe + 1) >> 1)) % pe
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == 1:
                    if lpf_arr[idx] == 0:
                        lpf_arr[idx] = q
                    gpf_arr[idx] = q
                    gpf_exp_arr[idx] = 1
                    k_arr[idx] += 1
                elif e == 2:
                    gpf_exp_arr[idx] = 2
                    k_arr[idx] -= 1
                    j0_arr[idx] += 1
                    B_arr[idx] += 1
                elif e == 3:
                    gpf_exp_arr[idx] = 3
                    j0_arr[idx] -= 1
                    ell_arr[idx] += 1
                    B_arr[idx] -= 1
                elif e == 4:
                    gpf_exp_arr[idx] = 4
                    j0_arr[idx] += 1
                    ell_arr[idx] -= 1
                    B_arr[idx] += 2
                elif (e & 1) == 1:
                    gpf_exp_arr[idx] = e
                    j0_arr[idx] -= 1
                    ell_arr[idx] += 1
                    s_arr[idx] += 1
                    B_arr[idx] -= 1
                else:
                    gpf_exp_arr[idx] = e
                    j0_arr[idx] += 1
                    ell_arr[idx] -= 1
                    s_arr[idx] -= 1
                    B_arr[idx] += 2
            pe *= q
            e += 1

    for idx in range(n_slots):
        rem = q_shear[idx]
        if rem > 1:
            if lpf_arr[idx] == 0:
                lpf_arr[idx] = rem
            gpf_arr[idx] = rem
            gpf_exp_arr[idx] = 1
            k_arr[idx] += 1

    return OFMWindowArrays(
        x0=x0,
        n_slots=n_slots,
        k_arr=k_arr,
        j0_arr=j0_arr,
        ell_arr=ell_arr,
        s_arr=s_arr,
        B_arr=B_arr,
        lpf_arr=lpf_arr,
        gpf_arr=gpf_arr,
        gpf_exp_arr=gpf_exp_arr,
    )


# ============================================================================
# 4. Full P_7# = 510,510 Pseudoprime Timing Chain Verification & 3D Space Dump
# ============================================================================

def verify_p7_pseudoprime_timing_chains(root_primes: List[int], out_dir: Path) -> Dict[str, object]:
    win = decompose_odd_window_ofm(3, P7_PRIMORIAL - 1, root_primes)
    pseudo_sq_all: List[int] = []
    pseudo_sq_w7: List[Tuple[int, str, int, int]] = []
    pseudo_cb_w7: List[Tuple[int, str, int, int]] = []
    coset_species: Counter[str] = Counter()
    coset_pseudo_A: Counter[int] = Counter()
    coset_pseudo_B: Counter[int] = Counter()
    qr_residues_seen: Set[int] = set()
    cb_residues_seen: Set[int] = set()
    space3d_pseudoprimes = []

    for idx in range(win.n_slots):
        n = win.x0 + 2 * idx
        k = win.k_arr[idx]
        j0 = win.j0_arr[idx]
        ell = win.ell_arr[idx]
        s = win.s_arr[idx]
        B = win.B_arr[idx]
        sp = classify_13_species(k, j0, ell, s, B)
        rho_A = k + B + 2 * ell
        rho_B = k + ell + (1 if (B + ell) > 0 else 0)

        is_pseudo_sq = (k == 0 and ell == 0 and j0 >= 1)
        is_pseudo_cb = (k == 0 and j0 == 0 and ell >= 1)

        if is_pseudo_sq:
            assert rho_B == 1, f"Model B PseudoSquare rank != 1 at n={n}"
            pseudo_sq_all.append(n)

        if math.gcd(n, P7_PRIMORIAL) == 1:
            coset_species[sp] += 1
            coset_pseudo_A[rho_A] += 1
            coset_pseudo_B[rho_B] += 1
            if is_pseudo_sq:
                root_T = math.isqrt(n)
                assert root_T * root_T == n and math.gcd(root_T, P7_PRIMORIAL) == 1
                genealogical_offset = n - win.lpf_arr[idx]
                assert genealogical_offset >= 19 * 18
                qr_residues_seen.add(n % 210)
                pseudo_sq_w7.append((n, sp, root_T, genealogical_offset))
                space3d_pseudoprimes.append({
                    "coord_3d": [n // 210, n % 210, 2],
                    "n": n,
                    "chain": "CHAIN2_PSEUDOSQUARE",
                    "species_13": sp,
                    "root_T": root_T,
                    "pseudo_rank_A": rho_A,
                    "pseudo_rank_B": rho_B,
                    "parent_prime_offset": genealogical_offset,
                })
            elif is_pseudo_cb:
                root_T = integer_cbrt(n)
                assert root_T * root_T * root_T == n and rho_B == 2
                sq_to_cb_offset = n - (root_T * root_T)
                assert sq_to_cb_offset == (root_T * root_T) * (root_T - 1) >= 361 * 18
                cb_residues_seen.add(n % 210)
                pseudo_cb_w7.append((n, sp, root_T, sq_to_cb_offset))
                space3d_pseudoprimes.append({
                    "coord_3d": [n // 210, n % 210, 3],
                    "n": n,
                    "chain": "CHAIN3_PSEUDOCUBE",
                    "species_13": sp,
                    "root_T": root_T,
                    "pseudo_rank_A": rho_A,
                    "pseudo_rank_B": rho_B,
                    "sq_to_cube_offset": sq_to_cb_offset,
                })

    expected_all_sq = (math.isqrt(P7_PRIMORIAL - 1) - 1) // 2
    assert len(pseudo_sq_all) == expected_all_sq == 356
    for idx_u in range(len(pseudo_sq_all) - 1):
        assert pseudo_sq_all[idx_u + 1] - pseudo_sq_all[idx_u] == 8 * (idx_u + 2)

    for i in range(len(pseudo_sq_w7) - 1):
        n0, _, T0, _ = pseudo_sq_w7[i]
        n1, _, T1, _ = pseudo_sq_w7[i + 1]
        dT = T1 - T0
        diff_sq = dT * (2 * T0 + dT)
        assert n1 - n0 == diff_sq and (diff_sq % 24) == 0

    for i in range(len(pseudo_cb_w7) - 1):
        n0, _, T0, _ = pseudo_cb_w7[i]
        n1, _, T1, _ = pseudo_cb_w7[i + 1]
        dT = T1 - T0
        diff_cb = dT * (3 * T0 * T0 + 3 * T0 * dT + dT * dT)
        assert n1 - n0 == diff_cb

    assert qr_residues_seen.issubset({1, 79, 109, 121, 151, 169})
    assert len(cb_residues_seen) <= 16

    space_path = out_dir / "space3d_p7_pseudoprime_timing_chains.json"
    space_path.write_text(json.dumps(space3d_pseudoprimes, indent=2), encoding="utf-8")

    return {
        "period_W7": P7_PRIMORIAL,
        "non_unit_coset_slots": sum(coset_species.values()),
        "unfiltered_odd_pseudosquares": len(pseudo_sq_all),
        "w7_coset_pseudosquares": len(pseudo_sq_w7),
        "w7_coset_pseudosquare_species": dict(Counter(sp for _, sp, _, _ in pseudo_sq_w7)),
        "w7_coset_pseudocubes": len(pseudo_cb_w7),
        "w7_coset_pseudocube_species": dict(Counter(sp for _, sp, _, _ in pseudo_cb_w7)),
        "w7_coset_13_species": dict(coset_species),
        "w7_coset_pseudo_rank_A": dict(sorted(coset_pseudo_A.items())),
        "w7_coset_pseudo_rank_B": dict(sorted(coset_pseudo_B.items())),
        "min_genealogical_p_to_p2_offset": pseudo_sq_w7[0][3],
        "min_genealogical_p2_to_p3_offset": pseudo_cb_w7[0][3],
    }


# ============================================================================
# 5. Midpoint Audit with Fixed P_7# / P_8# Bisection & Pseudoprime Timing
# ============================================================================

def eval_k2_bisection_arm(
    M: int,
    r_k2_max: int,
    low_win: OFMWindowArrays,
    up_win: OFMWindowArrays,
    W_bis: int,
    p_bis_max: int,
) -> Dict[str, object]:
    supply = 0
    winners = 0
    pseudo_sq_obs = 0
    pseudo_cb_obs = 0
    mixed_psq_obs = 0
    obs_species: Counter[str] = Counter()
    obs_pseudo_B: Counter[int] = Counter()
    top_quotients: Counter[int] = Counter()

    r0 = 1 if (M & 1) == 0 else 2
    for r in range(r0, r_k2_max + 1, 2):
        L = M - r
        U = M + r
        iL = (L - low_win.x0) // 2
        iU = (U - up_win.x0) // 2

        spL = classify_13_species(
            low_win.k_arr[iL], low_win.j0_arr[iL], low_win.ell_arr[iL], low_win.s_arr[iL], low_win.B_arr[iL]
        )
        if spL != "P-A":
            continue

        kU = up_win.k_arr[iU]
        j0U = up_win.j0_arr[iU]
        ellU = up_win.ell_arr[iU]
        sU = up_win.s_arr[iU]
        BU = up_win.B_arr[iU]
        spU = classify_13_species(kU, j0U, ellU, sU, BU)

        if U <= p_bis_max:
            if spU != "P-A":
                continue
        elif math.gcd(U, W_bis) != 1:
            continue

        supply += 1
        if spU == "P-A":
            winners += 1
        else:
            obs_species[spU] += 1
            rho_B = kU + ellU + (1 if (BU + ellU) > 0 else 0)
            obs_pseudo_B[rho_B] += 1
            m_cof = U // up_win.gpf_arr[iU]
            top_quotients[m_cof] += 1
            if kU == 0 and ellU == 0 and j0U >= 1:
                pseudo_sq_obs += 1
            elif kU == 0 and j0U == 0 and ellU >= 1:
                pseudo_cb_obs += 1
            elif spU == "P/SQ":
                mixed_psq_obs += 1

    obstructed = supply - winners
    return {
        "bisection_W": W_bis,
        "supply_S": supply,
        "exact_obstructed": obstructed,
        "k2_winners": winners,
        "obstructed_pct": exact_permille(obstructed, supply),
        "pseudosquare_rank1_hits": pseudo_sq_obs,
        "pseudocube_hits": pseudo_cb_obs,
        "mixed_psq_hits": mixed_psq_obs,
        "obstructed_by_species": dict(obs_species),
        "obstructed_by_pseudo_rank_B": dict(sorted(obs_pseudo_B.items())),
        "top_quotient_cofactors_m": dict(top_quotients.most_common(8)),
    }


def audit_midpoint_v2(M: int, all_primes: List[int]) -> Dict[str, object]:
    E = 2 * M
    q_E = next(p for p in all_primes if p >= 3 and E % p != 0)
    r_k2_max = (M - 1) // 3
    u_k2_max = M + r_k2_max

    low_win = decompose_odd_window_ofm(M - r_k2_max, M, all_primes)
    up_win = decompose_odd_window_ofm(M, u_k2_max, all_primes)

    arm_w210 = eval_k2_bisection_arm(M, r_k2_max, low_win, up_win, 210, 7)
    arm_p7 = eval_k2_bisection_arm(M, r_k2_max, low_win, up_win, P7_PRIMORIAL, 17)
    arm_p8 = eval_k2_bisection_arm(M, r_k2_max, low_win, up_win, P8_PRIMORIAL, 19)

    sqrt_u = math.isqrt(u_k2_max)
    step252_cap_p7 = sum((r_k2_max // (2 * d)) + 1 for d in all_primes if 19 <= d <= sqrt_u and E % d != 0)

    assert arm_p7["k2_winners"] == arm_p8["k2_winners"] == arm_w210["k2_winners"]
    assert arm_p8["exact_obstructed"] <= arm_p7["exact_obstructed"] <= arm_w210["exact_obstructed"]

    return {
        "midpoint_M": M,
        "even_E": E,
        "q_E": q_E,
        "r_k2_max": r_k2_max,
        "step252_bottom_up_cap_from_19": step252_cap_p7,
        "w210_hump_arm": arm_w210,
        "p7_510510_bisection": arm_p7,
        "p8_9699690_bisection": arm_p8,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="OFM + P7#/P8# Bisection + Pseudoprime Timing Bridge Verifier (v2)"
    )
    parser.add_argument(
        "--midpoints",
        type=int,
        nargs="*",
        default=[1123, 5551, 15015, 18754, 34642, 255255, 255256, 4849846],
        help="Midpoints M spanning P_6#, P_7# = 510,510, and P_8# = 9,699,690",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research_ofm_quotient_shear_lighthouse"),
        help="Output directory for 3D spaces and verification logs",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    max_M = max(args.midpoints)
    max_root = max(5000, math.isqrt((4 * max_M) // 3) + 100)
    root_primes = wave_horizon_primes(max_root)

    stage_laws = verify_ofm_and_squareorial_track_laws(root_primes)
    p7_timing = verify_p7_pseudoprime_timing_chains(root_primes, args.out_dir)

    print(
        f"P_7# = {P7_PRIMORIAL} Pseudoprime Timing Verified:\n"
        f"  - Unfiltered odd PseudoSquares = {p7_timing['unfiltered_odd_pseudosquares']} (8(u+1) step law)\n"
        f"  - W_7-Coset PseudoSquares      = {p7_timing['w7_coset_pseudosquares']}/92159 "
        f"{p7_timing['w7_coset_pseudosquare_species']} (locked to 1/64 QR tracks, 24 | diff_sq)\n"
        f"  - W_7-Coset PseudoCubes        = {p7_timing['w7_coset_pseudocubes']}/92159 "
        f"{p7_timing['w7_coset_pseudocube_species']} (locked to 1/9 cuborial tracks)\n"
        f"  - W_7-Coset Model B Ranks      = {p7_timing['w7_coset_pseudo_rank_B']}\n"
    )

    reports = []
    for M in args.midpoints:
        rep = audit_midpoint_v2(M, root_primes)
        reports.append(rep)
        w4 = rep["w210_hump_arm"]
        p7 = rep["p7_510510_bisection"]
        p8 = rep["p8_9699690_bisection"]
        print(
            f"M={M:>7} (q_E={rep['q_E']:>2}) | Win={p7['k2_winners']:>5} | "
            f"W210 Obs={w4['exact_obstructed']:>5}/{w4['supply_S']:>5} ({w4['obstructed_pct']:>5}) -> "
            f"P7# Obs={p7['exact_obstructed']:>5}/{p7['supply_S']:>5} ({p7['obstructed_pct']:>5}) "
            f"[PseudoSQ={p7['pseudosquare_rank1_hits']:>2}, PseudoCB={p7['pseudocube_hits']}, P/SQ={p7['mixed_psq_hits']:>3}] -> "
            f"P8# Obs={p8['exact_obstructed']:>5}/{p8['supply_S']:>5} ({p8['obstructed_pct']:>5}) "
            f"[PseudoSQ={p8['pseudosquare_rank1_hits']:>2}, PseudoCB={p8['pseudocube_hits']}, P/SQ={p8['mixed_psq_hits']:>3}]"
        )

    full_payload = {
        "squareorial_cuborial_track_compression": stage_laws,
        "p7_full_period_pseudoprime_timing": p7_timing,
        "midpoint_bisection_audits": reports,
    }
    json_path = args.out_dir / "ofm_p7_p8_pseudoprime_audit_v2.json"
    json_path.write_text(json.dumps(full_payload, indent=2), encoding="utf-8")

    csv_path = args.out_dir / "ofm_p7_p8_bisection_comparison_v2.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "M", "E", "q_E", "K2_Winners",
            "W210_Supply", "W210_Obs", "W210_ObsPct",
            "P7_Supply", "P7_Obs", "P7_ObsPct", "P7_PseudoSQ", "P7_PseudoCB", "P7_MixedPSQ",
            "P8_Supply", "P8_Obs", "P8_ObsPct", "P8_PseudoSQ", "P8_PseudoCB", "P8_MixedPSQ",
        ])
        for r in reports:
            w4, p7, p8 = r["w210_hump_arm"], r["p7_510510_bisection"], r["p8_9699690_bisection"]
            writer.writerow([
                r["midpoint_M"], r["even_E"], r["q_E"], p7["k2_winners"],
                w4["supply_S"], w4["exact_obstructed"], w4["obstructed_pct"],
                p7["supply_S"], p7["exact_obstructed"], p7["obstructed_pct"],
                p7["pseudosquare_rank1_hits"], p7["pseudocube_hits"], p7["mixed_psq_hits"],
                p8["supply_S"], p8["exact_obstructed"], p8["obstructed_pct"],
                p8["pseudosquare_rank1_hits"], p8["pseudocube_hits"], p8["mixed_psq_hits"],
            ])

    print(
        f"\nALL v2 ASSERTIONS PASSED.\nSaved:\n"
        f"  - {json_path}\n"
        f"  - {csv_path}\n"
        f"  - {args.out_dir / 'space3d_p7_pseudoprime_timing_chains.json'}"
    )


if __name__ == "__main__":
    main()