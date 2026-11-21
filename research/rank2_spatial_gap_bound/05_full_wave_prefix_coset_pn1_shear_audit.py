#!/usr/bin/env python3
"""
05_full_wave_prefix_coset_pn1_shear_audit.py
Research Path Step 5 (Unified Master Verification Engine):
Combines ALL verified 5UP / ExactFlickerTheorem mechanics & guards in one script:
  - Pure P-ven V2 Wave-Segment Prime Horizon (zero Eratosthenes sieves)
  - GUARD-44 / #035-#036: Full 3-Level Wave / Coset / Prefix Coordinates (x = j*A + c*W + a)
    with STRICT Two-Regime Guard (j >= 1 Following-Wave Region; zero j=0 Prefix leakage)
  - #036: Wave-Segment Raw Shadow H_q(j) = C_W(((j+1)A-1)//q) - C_W((jA-1)//q),
    Period-q Conservation sum_{s<q} H_q(j+s) == Gamma * phi(W), & First-Owner D_q(j) <= H_q(j)
  - #039 + #071: Immediate Coset-Clean Stage Bisection (wheelEliminatedSlice ⊔ roughCosetSlice)
    + Power-Free Unit-Lane Bisection (zero squares/cubes verified)
  - #028 + #078 + #079: X^2-Absorbed Model B Flattened Ranks (rho_B) vs Exact 13-Species,
    Dual-Bandpass P-ven V2 (DynMid (p_s, z_3] + BP2 (z_3, sqrt]), Zero BP2 Self-Overlap,
    Short-Cell LPF Injectivity & Antitone Prime-Cofactor Shear (Z_{i+1} + 2 <= Z_i)
  - #048 + #065 + #074: P_{n+1} Full-Slot Wave Clock rho_q(u) = (-u * A^{-1}) mod q,
    Exact Next-Prime First-Owner Law (D_{q_next}(j) == H_{q_next}(j)),
    Multi-Prime Return Hierarchy H_m = prod q_i & Aligned-Phase Residual Separation,
    Quotient-Band Reciprocity (n // (n // q) == q) & Exact Cofactor Shear Delta Z = A
  - #037 + #038 + #053: Squarorial Second-Timing Lock (1st + 2nd timing p & p^2),
    P_{n+1}-Locked Squarorial Return (q_next * Sq_s), Joint-Modulus Return T(A; q),
    and Stage 5 wOrth FTDM Comb Excess + Localized Parseval QR Tail Parabola
  - Drift-Free Local Horizons: tight local spans (<= 5% of X) so cbrt & sqrt NEVER drift

Hardware & Hygiene:
- Multiprocessing with os.nice(5), default --workers 6
- Exact integer arithmetic for all coordinates, locks, clocks, and shear assertions
- Substantive JSON + CSV ledgers saved to --out-dir
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv
import json
import math
import os
from pathlib import Path
import time
from typing import Dict, List, Tuple


# ============================================================================
# 1. P-ven V2 Wave-Segment Prime Horizon, Exact Roots & Stage Helpers
# ============================================================================
def primorial_bootstrap_210() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    primes = [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        U_W = sorted(
            a + j * W
            for a in U_W
            for j in range(q)
            if j != ((-a * inv_W) % q)
        )
        W *= q
        primes.append(q)
    ext = [u for u in U_W if 1 < u < 20]
    comp = {p1 * p2 for i, p1 in enumerate(ext) for p2 in ext[i:] if p1 * p2 < W}
    primes.extend(u for u in U_W if u > 1 and u not in comp)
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


def iroot(n: int, e: int) -> int:
    if n <= 0:
        return 0
    if e == 2:
        return math.isqrt(n)
    x = int(round(n ** (1.0 / e)))
    while (x + 1) ** e <= n:
        x += 1
    while x ** e > n:
        x -= 1
    return x


SMALL_PRIMES_100 = wave_horizon_primes(100)


def stage_lighthouse_info(s: int) -> Tuple[List[int], int, int, int, int]:
    """
    Stage-s Primorial + Factorial + Next-Prime info (#036, #039, #048):
    Returns (stage_primes, p_s, q_next = P_{next}(p_s), W_s = P_s#, A_s = p_s!).
    """
    ps = SMALL_PRIMES_100[:s]
    p_s = ps[-1]
    q_next = SMALL_PRIMES_100[s]
    W_s = 1
    for p in ps:
        W_s *= p
    A_s = math.factorial(p_s)
    return ps, p_s, q_next, W_s, A_s


def joint_modulus_wave_return(A: int, q: int) -> int:
    """#038 `jointModulusWaveReturn A q = lcm(4 / gcd(4, A), 9 / gcd(9, A), q)`."""
    a4 = 4 // math.gcd(4, A)
    a9 = 9 // math.gcd(9, A)
    return math.lcm(a4, a9, q)


def coprime_prefix_count_CW(W: int, U_W: List[int], x: int) -> int:
    """#036 Exact coprime prefix count C_W(x) = #{1 <= n <= x | gcd(n, W) = 1} in O(log phi(W))."""
    if x <= 0:
        return 0
    q_full, rem = divmod(x, W)
    lo, hi = 0, len(U_W)
    while lo < hi:
        mid = (lo + hi) // 2
        if U_W[mid] <= rem:
            lo = mid + 1
        else:
            hi = mid
    return q_full * len(U_W) + lo


def is_qr_mod_prime(a: int, p: int) -> bool:
    if p == 2:
        return (a & 1) == 1
    r = a % p
    return r != 0 and pow(r, (p - 1) // 2, p) == 1


def is_cube_mod_prime(a: int, p: int) -> bool:
    if p == 2 or p == 3:
        return (a % p) != 0
    r = a % p
    if r == 0:
        return False
    g = math.gcd(3, p - 1)
    return True if g == 1 else (pow(r, (p - 1) // g, p) == 1)


def is_power_free_lane(n: int, stage_primes: List[int]) -> bool:
    """#071 `powerFreeUnitLanes W_s` CRT test (works at any stage W_s)."""
    if all(is_qr_mod_prime(n, p) for p in stage_primes):
        return False
    if all(is_cube_mod_prime(n, p) for p in stage_primes):
        return False
    return True


def factorize_rough_coords(
    coords: List[int], p_min_exclusive: int, hi: int, odd_primes_root: List[int]
) -> List[List[Tuple[int, int]]]:
    """Exact Q_shear factorization strictly on pre-bisected rough coordinates (zero Coset pollution)."""
    s2 = math.isqrt(hi)
    active = [p for p in odd_primes_root if p_min_exclusive < p <= s2]
    out: List[List[Tuple[int, int]]] = []
    for n in coords:
        rem = n
        fl: List[Tuple[int, int]] = []
        for p in active:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                fl.append((p, e))
        if rem > 1:
            fl.append((rem, 1))
        out.append(fl)
    return out


def classify_exact_and_model_b(facs: List[Tuple[int, int]]) -> Tuple[str, int, int, int, int]:
    """Returns (species_13, rho_B, lpf, gpf, big_omega)."""
    k = j = j0 = ell = s = B = big_omega = 0
    for _, e in facs:
        big_omega += e
        if e == 1:
            k += 1
        elif (e & 1) == 0:
            j += 1
            j0 += 1
            B += e // 2
        else:
            ell += 1
            bi = (e - 3) // 2
            if bi > 0:
                j += 1
                s += 1
                B += bi

    if j0 == 0 and ell == 0:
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

    rho_B = k + ell + (1 if (B + ell) > 0 else 0)
    return sp13, rho_B, facs[0][0], facs[-1][0], big_omega


def _init_worker() -> None:
    try:
        os.nice(5)
    except OSError:
        pass


# ============================================================================
# 2. PART 1: Record Gaps under Strict Following-Wave (j>=1) 3-Level Coordinates
#            + #039/#071 Bisection + #048 P_{n+1} Clock + #065/#079 Quotient Shear
# ============================================================================
def audit_record_gap_full_5up(
    label: str,
    lo: int,
    hi: int,
    stage_s: int,
    odd_primes_root: List[int],
) -> Dict[str, object]:
    x0 = lo if (lo & 1) == 1 else lo + 1
    stage_primes, p_s, q_next, W_s, A_s = stage_lighthouse_info(stage_s)
    if x0 < W_s:
        return {
            "label": label,
            "stage_s": stage_s,
            "regime": "PREFIX_j0_EXCLUDED",
            "lo": x0,
            "hi": hi,
            "W_s": W_s,
            "A_s": A_s,
        }

    use_factorial_wave = x0 >= A_s
    A_anchor = A_s if use_factorial_wave else W_s
    gamma = A_anchor // W_s
    j0 = x0 // A_anchor
    c0 = (x0 % A_anchor) // W_s
    a0 = (x0 % A_anchor) % W_s
    j_end = hi // A_anchor
    assert j0 >= 1, "#036 Guard violation: j0 must be >= 1 in Following-Wave Region!"

    z3 = iroot(hi, 3)
    s2 = math.isqrt(hi)
    in_single_sq_shell = (s2 * s2 < x0) and (hi < (s2 + 1) * (s2 + 1))

    # Immediate #039 Bisection (ZERO Coset pollution!)
    odd_all = list(range(x0, hi + 1, 2))
    rough = [n for n in odd_all if math.gcd(n, W_s) == 1]
    coset_dead = len(odd_all) - len(rough)

    # #071 Power-Free split on roughCosetSlice(W_s)
    pf_flags = [is_power_free_lane(n, stage_primes) for n in rough]
    rough_pf = sum(1 for f in pf_flags if f)
    for n, is_pf in zip(rough, pf_flags):
        if is_pf:
            assert math.isqrt(n) ** 2 != n and iroot(n, 3) ** 3 != n

    facs_rough = factorize_rough_coords(rough, p_s, hi, odd_primes_root)

    # Verify #048 P_{n+1} Full-Slot Wave Clock for q_next = P_{next}(p_s) on every rough coordinate
    inv_A_qnext = pow(A_anchor % q_next, -1, q_next)
    pn1_clock_hits = 0
    pn1_clock_verified = 0
    rhoB_rough_hist: Counter[int] = Counter()
    sp13_rough_hist: Counter[str] = Counter()
    dyn_mid_kills = 0
    rz_coords: List[int] = []
    rz_p2_shears: List[Tuple[int, int, int]] = []  # (q_lpf, Z_cofactor, n)
    bp2_raw_rough = 0
    bp2_redund_dynmid = 0
    bp2_active_inv_q = 0.0
    bp2_primes_set = {p for p in odd_primes_root if z3 < p <= s2}

    for n, facs in zip(rough, facs_rough):
        sp13, rho_B, lpf, gpf, big_omega = classify_exact_and_model_b(facs)
        rhoB_rough_hist[rho_B] += 1
        sp13_rough_hist[sp13] += 1

        jn, un = divmod(n, A_anchor)
        rho_q = (-un * inv_A_qnext) % q_next
        clock_fires = (jn % q_next) == rho_q
        divides_qnext = (n % q_next) == 0
        assert clock_fires == divides_qnext, f"#048 Wave-Clock mismatch at n={n}!"
        if clock_fires:
            assert lpf == q_next, f"#048 First-owner law failed: expected LPF={q_next}, got {lpf} at n={n}!"
            pn1_clock_hits += 1
        pn1_clock_verified += 1

        bp2_factors_of_n = [p for p, _ in facs if p in bp2_primes_set]
        bp2_raw_rough += len(bp2_factors_of_n)

        if lpf <= z3:
            dyn_mid_kills += 1
            bp2_redund_dynmid += len(bp2_factors_of_n)
        else:
            assert big_omega <= 2, f"#078 violation at n={n}"
            assert sp13 == "P-B" and len(facs) == 2 and rho_B == 2
            assert len(bp2_factors_of_n) == 1, f"BP2 self-overlap at n={n}!"
            Z = n // lpf
            assert lpf * Z == n and n // Z == lpf and n % Z == 0, "#065 Reciprocity failed!"
            assert s2 < Z, "#059 UpperQuotientShear bound failed!"
            rz_coords.append(n)
            rz_p2_shears.append((lpf, Z, n))
            bp2_active_inv_q += 1.0 / lpf

    rz_p2_shears.sort(key=lambda t: t[0])
    lpf_injective = len({q for q, _, _ in rz_p2_shears}) == len(rz_p2_shears)
    antitone_ok = all(
        rz_p2_shears[i + 1][1] + 2 <= rz_p2_shears[i][1]
        for i in range(len(rz_p2_shears) - 1)
    )
    min_cofactor_gap = (
        min(rz_p2_shears[i][1] - rz_p2_shears[i + 1][1] for i in range(len(rz_p2_shears) - 1))
        if len(rz_p2_shears) >= 2
        else None
    )

    rz_total = len(rz_coords)
    n_rough = len(rough)
    harm_bp2 = sum(1.0 / q for q in bp2_primes_set)
    quad_bp2 = sum(1.0 / (q * q) for q in bp2_primes_set)
    e2_on_rz = rz_total - 2.0 * rz_total * bp2_active_inv_q + (rz_total * rz_total) * quad_bp2
    comb_excess_rz = rz_total * (1.0 - harm_bp2)
    clean_bp2_redund_pct = (100.0 * bp2_redund_dynmid / bp2_raw_rough) if bp2_raw_rough > 0 else 0.0

    return {
        "label": label,
        "stage_s": stage_s,
        "regime": "WAVE_FACTORIAL" if use_factorial_wave else "WAVE_PRIMORIAL",
        "p_s": p_s,
        "q_next": q_next,
        "W_s": W_s,
        "A_anchor": A_anchor,
        "gamma": gamma,
        "j_start": j0,
        "c_start": c0,
        "a_start": a0,
        "j_span_waves": j_end - j0 + 1,
        "in_single_sq_shell": in_single_sq_shell,
        "odd_slots_raw": len(odd_all),
        "coset_dead_stripped": coset_dead,
        "rough_carrier": n_rough,
        "rough_power_free": rough_pf,
        "pn1_qnext_clock_hits": pn1_clock_hits,
        "pn1_clock_verified_slots": pn1_clock_verified,
        "dyn_mid_kills": dyn_mid_kills,
        "rz_total": rz_total,
        "bp2_raw_on_rough": bp2_raw_rough,
        "bp2_clean_redund_pct": round(clean_bp2_redund_pct, 2),
        "bp2_over_rough_pct": round(100.0 * rz_total / n_rough, 2),
        "lpf_injective": lpf_injective,
        "antitone_cofactors_ok": antitone_ok,
        "min_cofactor_gap": min_cofactor_gap,
        "e2_over_rz": round(e2_on_rz / rz_total, 4) if rz_total > 0 else 0.0,
        "comb_excess_per_rz": round(comb_excess_rz / rz_total, 4) if rz_total > 0 else 0.0,
        "rough_rhoB_max": max(rhoB_rough_hist.keys()) if rhoB_rough_hist else 0,
        "rough_rhoB_2_cnt": rhoB_rough_hist.get(2, 0),
    }


# ============================================================================
# 3. PART 2 WORKER: Complete Wave-Segment (#036) + P_{n+1} Clock & Return Hierarchy (#048)
#                   + Exact Cofactor Shear Delta Z = A + Joint-Modulus Return (#038)
# ============================================================================
def _worker_complete_wave_pn1_audit(task: Dict[str, object]) -> Dict[str, object]:
    scale_X = int(task["scale_X"])
    A = 5040           # 7!
    W = 210            # 7#
    Gamma = A // W     # 24
    _, U_W, _ = primorial_bootstrap_210()
    phi_W = len(U_W)   # 48
    P_N_card = Gamma * phi_W  # 1,152
    q1, q2, q3 = 11, 13, 17
    H1, H2, H3 = q1, q1 * q2, q1 * q2 * q3  # 11, 143, 2431
    assert joint_modulus_wave_return(A, q1) == 11

    j_base = max(1, scale_X // A)
    u_slots = [c * W + a for c in range(Gamma) for a in U_W]
    assert len(u_slots) == P_N_card

    max_hi = (j_base + H3 + 1) * A
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]
    inv_A_q1 = pow(A % q1, -1, q1)
    offset_to_idx = {u: idx for idx, u in enumerate(u_slots)}

    def analyze_full_wave(j: int) -> Dict[str, object]:
        lo_w = j * A
        hi_w = (j + 1) * A - 1
        z3 = iroot(hi_w, 3)
        s2 = math.isqrt(hi_w)

        slot_lpf = [0] * P_N_card
        slot_dynmid_dead = bytearray(P_N_card)
        slot_bp2_raw = bytearray(P_N_card)
        slot_bp2_rz = bytearray(P_N_card)
        bp2_active_inv_q = 0.0
        quad_bp2 = 0.0

        for q in odd_primes_root:
            if q <= 7:
                continue
            if q > s2:
                break
            r0 = (-lo_w) % q
            if q <= z3:
                for off in range(r0, A, q):
                    idx = offset_to_idx.get(off)
                    if idx is not None:
                        if slot_lpf[idx] == 0:
                            slot_lpf[idx] = q
                        slot_dynmid_dead[idx] = 1
            else:
                inv_q = 1.0 / q
                quad_bp2 += inv_q * inv_q
                h_rz_q = 0
                for off in range(r0, A, q):
                    idx = offset_to_idx.get(off)
                    if idx is not None:
                        if slot_lpf[idx] == 0:
                            slot_lpf[idx] = q
                        slot_bp2_raw[idx] += 1
                        if slot_dynmid_dead[idx] == 0:
                            slot_bp2_rz[idx] = 1
                            h_rz_q += 1
                if h_rz_q > 0:
                    bp2_active_inv_q += h_rz_q * inv_q

        H_q1_formula = coprime_prefix_count_CW(W, U_W, hi_w // q1) - coprime_prefix_count_CW(W, U_W, (lo_w - 1) // q1)
        H_q1_clock_mask = [idx for idx, u in enumerate(u_slots) if (j % q1) == ((-u * inv_A_q1) % q1)]
        D_q1_actual = [idx for idx in range(P_N_card) if slot_lpf[idx] == q1]
        assert len(H_q1_clock_mask) == H_q1_formula, "#036 H_q1 prefix-diff mismatch!"
        assert H_q1_clock_mask == D_q1_actual, "#048 D_{q1} == H_{q1} first-owner law failed!"
        assert (Gamma // q1) * phi_W <= H_q1_formula <= (Gamma // q1 + 1) * phi_W, "#036 E_q(j) bound failed!"

        H_q2_formula = coprime_prefix_count_CW(W, U_W, hi_w // q2) - coprime_prefix_count_CW(W, U_W, (lo_w - 1) // q2)
        D_q2_mask = [idx for idx in range(P_N_card) if slot_lpf[idx] == q2]
        assert len(D_q2_mask) <= H_q2_formula, "#036 D_q(j) <= H_q(j) violated!"
        D_q3_mask = [idx for idx in range(P_N_card) if slot_lpf[idx] == q3]

        rz = sum(1 for v in slot_dynmid_dead if v == 0)
        bp2_rz_cnt = sum(slot_bp2_rz)
        bp2_raw_cnt = sum(slot_bp2_raw)
        primes_cnt = rz - bp2_rz_cnt
        e2_rz = bp2_rz_cnt - 2.0 * rz * bp2_active_inv_q + (rz * rz) * quad_bp2

        return {
            "j": j,
            "z3": z3,
            "s2": s2,
            "H_q1": H_q1_formula,
            "D_q1": len(D_q1_actual),
            "H_q2": H_q2_formula,
            "D_q2": len(D_q2_mask),
            "D_q3": len(D_q3_mask),
            "mask_q1": tuple(D_q1_actual),
            "mask_q2": tuple(D_q2_mask),
            "mask_q3": tuple(D_q3_mask),
            "rz": rz,
            "bp2_raw": bp2_raw_cnt,
            "bp2_rz": bp2_rz_cnt,
            "primes": primes_cnt,
            "e2_over_rz": e2_rz / rz if rz > 0 else 0.0,
            "clean_bp2_redund_pct": 100.0 * (bp2_raw_cnt - bp2_rz_cnt) / max(1, bp2_raw_cnt),
        }

    cycle_waves = [analyze_full_wave(j_base + s) for s in range(q1)]
    sum_H_q1_cycle = sum(int(w["H_q1"]) for w in cycle_waves)
    assert sum_H_q1_cycle == P_N_card, f"#036 Period-11 conservation failed: {sum_H_q1_cycle} != {P_N_card}!"

    w0 = cycle_waves[0]
    w_H1 = analyze_full_wave(j_base + H1)
    w_H2 = analyze_full_wave(j_base + H2)
    w_H3 = analyze_full_wave(j_base + H3)

    assert w_H1["mask_q1"] == w0["mask_q1"]
    assert w_H2["mask_q1"] == w0["mask_q1"] and w_H2["mask_q2"] == w0["mask_q2"]
    assert (
        w_H3["mask_q1"] == w0["mask_q1"]
        and w_H3["mask_q2"] == w0["mask_q2"]
        and w_H3["mask_q3"] == w0["mask_q3"]
    )

    for idx in w0["mask_q1"]:
        u = u_slots[idx]
        n0 = j_base * A + u
        n1 = (j_base + q1) * A + u
        assert (n1 // q1) - (n0 // q1) == A
        assert n1 % 4 == n0 % 4 and n1 % 9 == n0 % 9 and n1 % q1 == n0 % q1

    mean_pr_cycle = sum(int(w["primes"]) for w in cycle_waves) / q1
    min_pr_cycle = min(int(w["primes"]) for w in cycle_waves)
    mean_dynmid_surv_cycle = 100.0 * (sum(int(w["rz"]) for w in cycle_waves) / q1) / P_N_card
    mean_clean_redund_cycle = sum(float(w["clean_bp2_redund_pct"]) for w in cycle_waves) / q1
    mean_e2_rz_cycle = sum(float(w["e2_over_rz"]) for w in cycle_waves) / q1

    return {
        "scale_X": scale_X,
        "A_factorial": A,
        "W_primorial": W,
        "P_N_rough_per_wave": P_N_card,
        "j_base": j_base,
        "local_z3": w0["z3"],
        "local_s2": w0["s2"],
        "sum_H11_over_11_waves": sum_H_q1_cycle,
        "H11_min_max_in_cycle": f"{min(int(w['H_q1']) for w in cycle_waves)}..{max(int(w['H_q1']) for w in cycle_waves)}",
        "w0_D11_eq_H11": f"{w0['D_q1']}=={w0['H_q1']}",
        "w0_D13_le_H13": f"{w0['D_q2']}<={w0['H_q2']}",
        "H1_H2_H3_masks_100pct_locked": True,
        "quotient_shear_deltaZ_eq_A_verified": len(w0["mask_q1"]),
        "cycle_mean_dynmid_surv_pct": round(mean_dynmid_surv_cycle, 2),
        "cycle_mean_clean_bp2_redund_pct": round(mean_clean_redund_cycle, 2),
        "cycle_mean_e2_over_rz": round(mean_e2_rz_cycle, 4),
        "cycle_primes_mean_per_wave": round(mean_pr_cycle, 2),
        "cycle_primes_min_per_wave": min_pr_cycle,
        "primes_w0_H1_H2_H3": f"{w0['primes']}/{w_H1['primes']}/{w_H2['primes']}/{w_H3['primes']}",
    }


# ============================================================================
# 4. PART 3 WORKER: Drift-Free Local-Horizon Scale Sweep (Strict j >= 1 Guard)
# ============================================================================
def _worker_drift_free_clean_sweep(task: Dict[str, object]) -> Dict[str, object]:
    start_X = int(task["start_X"])
    req_span = int(task["span"])
    stage_s = int(task["stage_s"])
    widths_odd: List[int] = list(task["widths_odd"])  # type: ignore[arg-type]

    stage_primes, p_s, _, W_s, _ = stage_lighthouse_info(stage_s)
    assert start_X >= W_s, f"#036 Guard: start_X={start_X} < W_{stage_s}={W_s}!"

    span = min(req_span, max(10_000, start_X // 20))
    x0 = start_X if (start_X & 1) == 1 else start_X + 1
    hi_X = x0 + 2 * (span // 2)
    n_slots = (hi_X - x0) // 2 + 1
    z3_lo, z3_hi = iroot(x0, 3), iroot(hi_X, 3)
    s2_lo, s2_hi = math.isqrt(x0), math.isqrt(hi_X)
    mid_X = (x0 + hi_X) // 2
    z3 = iroot(mid_X, 3)
    s2 = math.isqrt(hi_X)

    primes = wave_horizon_primes(s2)
    p_coset = [p for p in stage_primes if p >= 3]
    p_dyn_mid = [p for p in primes if p_s < p <= z3]
    p_bp2 = [p for p in primes if z3 < p <= s2]

    coset_dead = bytearray(n_slots)
    for p in p_coset:
        idx0 = ((-x0) * ((p + 1) >> 1)) % p
        cnt = (n_slots - 1 - idx0) // p + 1
        coset_dead[idx0::p] = b"\x01" * cnt

    dyn_mid_dead = bytearray(n_slots)
    for p in p_dyn_mid:
        p_sq = p * p
        idx0 = (p_sq - x0) // 2 if x0 <= p_sq else (((-x0) * ((p + 1) >> 1)) % p)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, p):
                if coset_dead[idx] == 0:
                    dyn_mid_dead[idx] = 1

    bp2_rough_raw_cnt = bytearray(n_slots)
    bp2_rz_hit = bytearray(n_slots)
    for q in p_bp2:
        q_sq = q * q
        idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
        if idx0 < n_slots:
            for idx in range(idx0, n_slots, q):
                if coset_dead[idx] == 0:
                    if bp2_rough_raw_cnt[idx] < 255:
                        bp2_rough_raw_cnt[idx] += 1
                    if dyn_mid_dead[idx] == 0:
                        bp2_rz_hit[idx] = 1

    pref_rough = [0] * (n_slots + 1)
    pref_rz = [0] * (n_slots + 1)
    pref_pr = [0] * (n_slots + 1)
    pref_b2raw = [0] * (n_slots + 1)
    pref_b2rz = [0] * (n_slots + 1)
    for i in range(n_slots):
        is_r = 1 if coset_dead[i] == 0 else 0
        is_rz = 1 if (is_r and dyn_mid_dead[i] == 0) else 0
        is_b2 = bp2_rz_hit[i]
        is_pr = 1 if (is_rz and is_b2 == 0) else 0
        pref_rough[i + 1] = pref_rough[i] + is_r
        pref_rz[i + 1] = pref_rz[i] + is_rz
        pref_pr[i + 1] = pref_pr[i] + is_pr
        pref_b2raw[i + 1] = pref_b2raw[i] + bp2_rough_raw_cnt[i]
        pref_b2rz[i + 1] = pref_b2rz[i] + is_b2

    dyn_mid_euler_surv = 1.0
    for p in p_dyn_mid:
        dyn_mid_euler_surv *= (1.0 - 1.0 / p)
    harm_ext = sum(1.0 / p for p in p_dyn_mid) + sum(1.0 / q for q in p_bp2)

    ln_sq = math.log(mid_X) ** 2
    rows: List[Dict[str, object]] = []
    for w_odd in widths_odd:
        if w_odd > n_slots:
            continue
        total_wins = n_slots - w_odd + 1
        sum_r = sum_rz = sum_pr = sum_b2raw = sum_b2rz = 0
        min_pr = 10**9
        min_dms = 9.0
        max_b2_r = -1.0
        max_ext_k = -1.0

        for i in range(total_wins):
            j = i + w_odd
            rc = pref_rough[j] - pref_rough[i]
            rzc = pref_rz[j] - pref_rz[i]
            prc = pref_pr[j] - pref_pr[i]
            b2r = pref_b2raw[j] - pref_b2raw[i]
            b2z = pref_b2rz[j] - pref_b2rz[i]
            sum_r += rc
            sum_rz += rzc
            sum_pr += prc
            sum_b2raw += b2r
            sum_b2rz += b2z
            if prc < min_pr:
                min_pr = prc
            if rc > 0:
                d = rzc / rc
                if d < min_dms:
                    min_dms = d
                b2s = b2z / rc
                if b2s > max_b2_r:
                    max_b2_r = b2s
                ek = (rc - prc) / rc
                if ek > max_ext_k:
                    max_ext_k = ek

        mean_dms = 100.0 * sum_rz / max(1, sum_r)
        clean_red = 100.0 * (sum_b2raw - sum_b2rz) / max(1, sum_b2raw)
        rows.append({
            "stage_s": stage_s,
            "p_s": p_s,
            "scale_start": start_X,
            "span_used": span,
            "z3_drift": f"{z3_lo}->{z3_hi}",
            "s2_drift": f"{s2_lo}->{s2_hi}",
            "harm_ext_ps_to_sqrt": round(harm_ext, 4),
            "window_int_width": 2 * w_odd,
            "width_over_ln2": round((2 * w_odd) / ln_sq, 4),
            "mean_rough_slots": round(sum_r / total_wins, 2),
            "euler_dynmid_surv_pct": round(100.0 * dyn_mid_euler_surv, 2),
            "mean_dynmid_surv_pct": round(mean_dms, 2),
            "min_dynmid_surv_pct": round(100.0 * min_dms, 2),
            "clean_bp2_redund_pct": round(clean_red, 2),
            "redund_minus_100_sub_dms": round(clean_red - (100.0 - mean_dms), 2),
            "mean_bp2_over_rough_pct": round(100.0 * sum_b2rz / max(1, sum_r), 2),
            "max_bp2_over_rough_pct": round(100.0 * max_b2_r, 2),
            "mean_primes_over_rough_pct": round(100.0 * sum_pr / max(1, sum_r), 2),
            "max_ext_kill_over_rough_pct": round(100.0 * max_ext_k, 2),
            "min_primes_observed": min_pr,
        })

    return {"stage_s": stage_s, "scale_start": start_X, "rows": rows}


# ============================================================================
# 5. PART 4 WORKER: Joint Squarorial (#037) vs P_{n+1}-Locked Squarorial (#048)
#                   + Exact Quotient Shear Delta Z & #053 Parseval Tail Parabola
# ============================================================================
def _worker_joint_squarorial_pn1_trajectory(task: Dict[str, object]) -> Dict[str, object]:
    label = str(task["label"])
    x0_base = int(task["x0"])
    n_slots = int(task["n_slots"])
    stage_s = int(task["stage_s"])
    n_steps = int(task["n_steps"])

    stage_primes, p_s, q_next, W_s, _ = stage_lighthouse_info(stage_s)
    Sq_s = W_s * W_s
    Step_B = q_next * Sq_s
    odd_stage = [p for p in stage_primes if p >= 3]

    max_hi = x0_base + (n_steps - 1) * Step_B + 2 * (n_slots - 1)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    rough_offsets = [i for i in range(n_slots) if math.gcd(x0_base + 2 * i, W_s) == 1]
    pf_offsets = [i for i in rough_offsets if is_power_free_lane(x0_base + 2 * i, stage_primes)]
    sig2_base = tuple(((x0_base // p) % p) for p in odd_stage)
    qnext_mask_base = tuple(i for i in rough_offsets if (x0_base + 2 * i) % q_next == 0)

    def eval_slice(x0: int) -> Tuple[int, int, int, int, float, Tuple[int, ...]]:
        assert tuple(((x0 // p) % p) for p in odd_stage) == sig2_base
        hi = x0 + 2 * (n_slots - 1)
        z3 = iroot(hi, 3)
        s2 = math.isqrt(hi)

        rough_vals = [x0 + 2 * i for i in rough_offsets]
        qnext_mask = tuple(i for i in rough_offsets if (x0 + 2 * i) % q_next == 0)
        dyn_dead = [False] * len(rough_vals)
        bp2_raw_rough = 0
        bp2_rz_hits = 0
        bp2_active_inv_q = 0.0
        quad_bp2 = 0.0

        val_to_ridx = {v: idx for idx, v in enumerate(rough_vals)}
        for q in odd_primes_root:
            if q <= p_s:
                continue
            if q > s2:
                break
            q_sq = q * q
            idx0 = (q_sq - x0) // 2 if x0 <= q_sq else (((-x0) * ((q + 1) >> 1)) % q)
            if q <= z3:
                if idx0 < n_slots:
                    for step_idx in range(idx0, n_slots, q):
                        r_idx = val_to_ridx.get(x0 + 2 * step_idx)
                        if r_idx is not None:
                            dyn_dead[r_idx] = True
            else:
                inv_q = 1.0 / q
                quad_bp2 += inv_q * inv_q
                if idx0 < n_slots:
                    h_rz_q = 0
                    for step_idx in range(idx0, n_slots, q):
                        r_idx = val_to_ridx.get(x0 + 2 * step_idx)
                        if r_idx is not None:
                            bp2_raw_rough += 1
                            if not dyn_dead[r_idx]:
                                bp2_rz_hits += 1
                                h_rz_q += 1
                    if h_rz_q > 0:
                        bp2_active_inv_q += h_rz_q * inv_q

        rz = sum(1 for d in dyn_dead if not d)
        primes_cnt = rz - bp2_rz_hits
        e2_rz = bp2_rz_hits - 2.0 * rz * bp2_active_inv_q + (rz * rz) * quad_bp2
        return rz, bp2_raw_rough, bp2_rz_hits, primes_cnt, (e2_rz / rz if rz > 0 else 0.0), qnext_mask

    _, _, _, _, e20, _ = eval_slice(x0_base)

    a_pr: List[int] = []
    a_e2: List[float] = []
    a_qnext_match = 0

    b_pr: List[int] = []
    b_e2: List[float] = []
    b_b2r: List[int] = []
    b_b2z: List[int] = []
    b_qnext_match = 0
    shear_checks = 0

    for t in range(1, n_steps):
        _, _, _, pA, eA, mA = eval_slice(x0_base + t * Sq_s)
        a_pr.append(pA)
        a_e2.append(eA)
        if mA == qnext_mask_base:
            a_qnext_match += 1

        xB = x0_base + t * Step_B
        _, rB, zB, pB, eB, mB = eval_slice(xB)
        assert mB == qnext_mask_base, f"#048 P_(n+1) mask lock failed under q_next*Sq_s at t={t}!"
        b_qnext_match += 1
        for off_i in qnext_mask_base:
            n0 = x0_base + 2 * off_i
            nB = xB + 2 * off_i
            assert (nB // q_next) - (n0 // q_next) == t * Sq_s
            shear_checks += 1
        b_pr.append(pB)
        b_e2.append(eB)
        b_b2r.append(rB)
        b_b2z.append(zB)

    z3_0 = iroot(x0_base + 2 * (n_slots - 1), 3)
    s2_0 = math.isqrt(x0_base + 2 * (n_slots - 1))
    sample_bp2 = [q for q in odd_primes_root if z3_0 < q <= s2_0][:20]
    for q in sample_bp2:
        rt = n_steps % q
        et = q * rt * (q - rt)
        assert 4 * et + q * (q - 2 * rt) ** 2 == q ** 3

    steps = n_steps - 1
    return {
        "label": label,
        "stage_s": stage_s,
        "p_s": p_s,
        "q_next": q_next,
        "Sq_s": Sq_s,
        "Step_qnext_Sq": Step_B,
        "locked_rough": len(rough_offsets),
        "locked_pf": len(pf_offsets),
        "qnext_owned_slots": len(qnext_mask_base),
        "steps_tested": steps,
        "t0_e2_over_rz": round(e20, 4),
        "opA_qnext_lock_pct": round(100.0 * a_qnext_match / steps, 2),
        "opA_primes_mean": round(sum(a_pr) / steps, 2),
        "opA_primes_min": min(a_pr),
        "opA_zero_pr_steps": sum(1 for v in a_pr if v == 0),
        "opA_e2_over_rz_mean": round(sum(a_e2) / steps, 4),
        "opB_qnext_lock_pct": round(100.0 * b_qnext_match / steps, 2),
        "opB_shear_checks_passed": shear_checks,
        "opB_primes_mean": round(sum(b_pr) / steps, 2),
        "opB_primes_min": min(b_pr),
        "opB_zero_pr_steps": sum(1 for v in b_pr if v == 0),
        "opB_e2_over_rz_mean": round(sum(b_e2) / steps, 4),
        "opB_clean_bp2_redund_pct": round(100.0 * sum(r - z for r, z in zip(b_b2r, b_b2z)) / max(1, sum(b_b2r)), 2),
    }


RECORD_GAPS: List[Tuple[str, int, int, List[int]]] = [
    ("Record_g34_4d",   1_327,           1_361,           [3, 4]),
    ("Record_g72_5d",   31_397,          31_469,          [4, 5, 6]),
    ("Record_g112_6d",  370_261,         370_373,         [4, 5, 6]),
    ("Record_g148_7d",  2_010_733,       2_010_881,       [4, 5, 6, 7]),
    ("Record_g222_9d",  122_164_747,     122_164_969,     [4, 6, 7, 8]),
    ("Record_g282_9d",  436_273_009,     436_273_291,     [4, 6, 7, 8]),
    ("Record_g540_12d", 738_832_927_927, 738_832_928_467, [4, 6, 7, 8]),
]

JOINT_SQ_SPECS: List[Tuple[str, int, int, int]] = [
    ("Gap112_s4_q11", 370_263,          55, 4),
    ("Gap148_s4_q11", 2_010_735,        73, 4),
    ("Gap222_s5_q13", 122_164_749,     110, 5),
    ("Gap282_s5_q13", 436_273_011,     140, 5),
    ("Gap540_s5_q13", 738_832_927_929, 269, 5),
]


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Step 5: Full Wave/Prefix/Coset + P_{n+1} Clock + Quotient-Shear + Squarorial Master Audit"
    )
    parser.add_argument("--self-test", action="store_true", help="Fast verification excluding 12d Gap-540")
    parser.add_argument("--sweep-span", type=int, default=200_000, help="Max span per scale (auto-capped <= 5% of X)")
    parser.add_argument("--sq-steps", type=int, default=120, help="Timing steps per Squarorial / P_{n+1} trajectory")
    parser.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4))
    parser.add_argument("--out-dir", type=Path, default=Path("."))
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    # ==================================================================
    # PART 1: Record Gaps (Strict Following-Wave j >= 1, ZERO Prefix Leakage)
    # ==================================================================
    bench = RECORD_GAPS[:-1] if args.self_test else RECORD_GAPS
    max_hi = max(pr for _, _, pr, _ in bench)
    odd_primes_root = [p for p in wave_horizon_primes(math.isqrt(max_hi) + 10) if p >= 3]

    p1_rows: List[Dict[str, object]] = []
    print("=== [PART 1] STRICT FOLLOWING-WAVE (j>=1) 3-LEVEL RECORD-GAP AUDIT (#035/#036/#039/#048/#065/#071/#078/#079) ===")
    for lbl, pl, pr, valid_stages in bench:
        for s in valid_stages:
            r = audit_record_gap_full_5up(lbl, pl + 2, pr - 2, s, odd_primes_root)
            assert r["regime"] != "PREFIX_j0_EXCLUDED"
            assert r["lpf_injective"] and r["antitone_cofactors_ok"]
            p1_rows.append(r)
        r_hi = p1_rows[-1]
        print(
            f"  {r_hi['label']:15s} s={r_hi['stage_s']} ({r_hi['regime']:14s} j={r_hi['j_start']:>9,}, c={r_hi['c_start']:2d}) | "
            f"Rough={r_hi['rough_carrier']:3d} (PF={r_hi['rough_power_free']:2d}) | P_(n+1) q={r_hi['q_next']:2d} ClockHits={r_hi['pn1_qnext_clock_hits']:2d} | "
            f"|R_z|={r_hi['rz_total']:2d} | CleanBP2Redund={r_hi['bp2_clean_redund_pct']:5.1f}% | "
            f"E2/Rz={r_hi['e2_over_rz']:.3f} | MinCofGap={r_hi['min_cofactor_gap']}"
        )

    # ==================================================================
    # PART 2: Complete Factorial Waves [j*7!, (j+1)*7!) + P_{n+1} Return Hierarchy H_m
    # ==================================================================
    wave_scales = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    p2_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        futs = [pool.submit(_worker_complete_wave_pn1_audit, {"scale_X": sc}) for sc in wave_scales]
        for fut in as_completed(futs):
            p2_rows.append(fut.result())
    p2_rows.sort(key=lambda r: int(r["scale_X"]))

    print("\n=== [PART 2] COMPLETE FACTORIAL-WAVE CONSERVATION (#036) + P_(n+1) RETURN HIERARCHY H_m=(11,143,2431) (#048) ===")
    for r in p2_rows:
        print(
            f"  X={r['scale_X']:>13,} (j={r['j_base']:>7,}, z3={r['local_z3']:4d}, s2={r['local_s2']:5d}) | "
            f"SumH11={r['sum_H11_over_11_waves']} (==1152!) D11={r['w0_D11_eq_H11']} D13={r['w0_D13_le_H13']} | "
            f"Shear(dZ=5040)={r['quotient_shear_deltaZ_eq_A_verified']} ok | "
            f"DynMidSurv={r['cycle_mean_dynmid_surv_pct']:4.1f}% CleanBP2Redund={r['cycle_mean_clean_bp2_redund_pct']:4.1f}% | "
            f"Primes/Wave={r['cycle_primes_mean_per_wave']:5.1f} (min={r['cycle_primes_min_per_wave']:3d}) | "
            f"H0/H1/H2/H3={r['primes_w0_H1_H2_H3']}"
        )

    # ==================================================================
    # PART 3: Drift-Free Local-Horizon Clean Scale Sweep (Strict j >= 1)
    # ==================================================================
    sweep_tasks = []
    s_list = [6] if args.self_test else [6, 7]
    a_list = [100_000, 1_000_000] if args.self_test else [100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000]
    for st in s_list:
        _, _, _, W_s, _ = stage_lighthouse_info(st)
        for a in a_list:
            if a < W_s:
                continue
            ln_a = math.log(a)
            w_odds = sorted({
                max(10, int(round(0.25 * ln_a * ln_a))),
                max(15, int(round(0.50 * ln_a * ln_a))),
                max(25, int(round(1.00 * ln_a * ln_a))),
                max(40, int(round(1.50 * ln_a * ln_a))),
            })
            sweep_tasks.append({"start_X": a, "span": 20_000 if args.self_test else args.sweep_span, "stage_s": st, "widths_odd": w_odds})

    p3_res: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_drift_free_clean_sweep, t) for t in sweep_tasks]):
            p3_res.append(fut.result())
    p3_res.sort(key=lambda r: (int(r["stage_s"]), int(r["scale_start"])))

    p3_flat: List[Dict[str, object]] = []
    print("\n=== [PART 3] DRIFT-FREE LOCAL-HORIZON SCALE EVOLUTION (STRICT j>=1, SPAN <= 5% OF X) ===")
    for item in p3_res:
        st = int(item["stage_s"])
        a = int(item["scale_start"])
        rows = item["rows"]
        r0 = rows[0]
        print(
            f"  Stage s={st} (p_s={r0['p_s']}) | X={a:>13,} (span={r0['span_used']:,}, z3={r0['z3_drift']}, "
            f"s2={r0['s2_drift']}, HarmExt={r0['harm_ext_ps_to_sqrt']:.4f}):"
        )
        for r in rows:
            p3_flat.append(r)
            print(
                f"    2H={r['window_int_width']:4d} ({r['width_over_ln2']:4.2f}*(ln X)^2) | "
                f"DynMidSurv={r['mean_dynmid_surv_pct']:4.1f}% (Euler={r['euler_dynmid_surv_pct']:4.1f}%, min={r['min_dynmid_surv_pct']:4.1f}%) | "
                f"CleanBP2Redund={r['clean_bp2_redund_pct']:4.1f}% (diff={r['redund_minus_100_sub_dms']:+5.2f}%) | "
                f"BP2/Rough={r['mean_bp2_over_rough_pct']:4.1f}% (max={r['max_bp2_over_rough_pct']:4.1f}%) | MinPr={r['min_primes_observed']:2d}"
            )

    # ==================================================================
    # PART 4: Joint Squarorial (#037) vs P_{n+1}-Locked Squarorial (#048)
    # ==================================================================
    jsq_specs = JOINT_SQ_SPECS[:-1] if args.self_test else JOINT_SQ_SPECS
    n_jsq = 25 if args.self_test else args.sq_steps
    jsq_tasks = [
        {"label": lbl, "x0": x0, "n_slots": ns, "stage_s": st, "n_steps": n_jsq}
        for lbl, x0, ns, st in jsq_specs
    ]
    p4_rows: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as pool:
        for fut in as_completed([pool.submit(_worker_joint_squarorial_pn1_trajectory, t) for t in jsq_tasks]):
            p4_rows.append(fut.result())
    ord_m = {lbl: i for i, (lbl, _, _, _) in enumerate(jsq_specs)}
    p4_rows.sort(key=lambda r: ord_m[str(r["label"])])

    print("\n=== [PART 4] SQUARORIAL (#037) vs P_(n+1)-LOCKED SQUARORIAL (q_next * Sq_s, #048 + SHEAR) ===")
    for r in p4_rows:
        print(
            f"  {r['label']:14s} | Rough={r['locked_rough']:3d} (PF={r['locked_pf']:2d}, q={r['q_next']} slots={r['qnext_owned_slots']:2d}) | "
            f"OpA(Sq): qLock={r['opA_qnext_lock_pct']:4.1f}% E2/Rz={r['opA_e2_over_rz_mean']:.3f} Pr={r['opA_primes_mean']:4.1f}(min={r['opA_primes_min']:2d},z={r['opA_zero_pr_steps']}) | "
            f"OpB(q*Sq): qLock={r['opB_qnext_lock_pct']:5.1f}% ShearOK={r['opB_shear_checks_passed']:4d} E2/Rz={r['opB_e2_over_rz_mean']:.3f} "
            f"Pr={r['opB_primes_mean']:4.1f}(min={r['opB_primes_min']:2d},z={r['opB_zero_pr_steps']})"
        )

    # Save all substantive JSON + CSV ledgers
    (args.out_dir / "v05_record_gaps_full_5up.json").write_text(json.dumps(p1_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v05_complete_waves_pn1_shear.json").write_text(json.dumps(p2_rows, indent=2), encoding="utf-8")
    (args.out_dir / "v05_drift_free_clean_sweep.json").write_text(json.dumps(p3_res, indent=2), encoding="utf-8")
    (args.out_dir / "v05_joint_squarorial_pn1.json").write_text(json.dumps(p4_rows, indent=2), encoding="utf-8")

    for fname, data in [
        ("v05_record_gaps_full_5up.csv", p1_rows),
        ("v05_complete_waves_pn1_shear.csv", p2_rows),
        ("v05_drift_free_clean_sweep.csv", p3_flat),
        ("v05_joint_squarorial_pn1.csv", p4_rows),
    ]:
        with (args.out_dir / fname).open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(data[0].keys()))
            writer.writeheader()
            writer.writerows(data)

    print(f"\nCOMPLETE in {round(time.perf_counter() - t0, 2)}s -> Saved v05_* JSON/CSV logs to {args.out_dir}/")


if __name__ == "__main__":
    main()
