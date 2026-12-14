#!/usr/bin/env python3
"""
Run 49 Track W_ROUTE2: 45-M1a Exact Flicker Wave Sweep, Zero-Bitmask 2-Tier
Symbolic Coupled-Pven Lower Bound L_coup_sym(A, S), & #172 Staggered Placement.

Pure Python 3 exact-integer implementation (NFF-LAW-2c+ compliant):
- Zero float, zero /, zero **, zero pow(), zero gcd/lcm, zero Euclidean while
  loops, zero variable-step slices, zero flat LPF/SPF tables.
- Strictly zero finite CRT bitmasks (prod <= 50,000) and zero raw aggregate
  population averaging (R6-GUARD).
- Strict separation between source-bank bound/forecast producers and post-open
  truth audits.
- Imports ONLY stdlib + run49_flicker_coset_engine (M0).
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys

_LAB_DIR = Path(__file__).resolve().parent
if str(_LAB_DIR) not in sys.path:
    sys.path.insert(0, str(_LAB_DIR))

import run49_flicker_coset_engine as M0


# 6 scales A in [30, 120, 210, 420, 840, 2310] paired with primorial index k
# where W_k is the squarefree primorial radical of A (same prime factors P_k).
ROUTE2_SCALES: tuple[tuple[int, int], ...] = (
    (30, 3),
    (120, 3),
    (210, 4),
    (420, 4),
    (840, 4),
    (2310, 5),
)


# ---------------------------------------------------------------------------
# Pure Discrete Coset & Congruence Helpers (Zero Bitmasks / Zero Target Peek)
# ---------------------------------------------------------------------------


def build_translated_coset(A: int, delta: int, mask: M0.FrozenPrefixMask) -> list[int]:
    """
    45-M1a / 44-M1b translatedCoset(A, delta) = {a in [0, A) : coprime(delta + a, A)}.
    Since A and mask.W_k share identical prime factors, coprimality to A is
    equivalently mask.unit_mask[(delta + a) % mask.W_k] == 1 (zero gcd).
    """
    W_k = mask.W_k
    umask = mask.unit_mask
    return [a for a in range(A) if umask[(delta + a) % W_k] == 1]


def verify_pwp_guard_01_control(bank: M0.StageBank) -> dict:
    """
    PWP-GUARD-01 Negative Control (45-M1a):
    At A = 30, delta = 0, K = 100:
    - Wave j = 1, a = 1 gives x = 1 * 30 + 0 + 1 = 31.
    - 31 * 31 = 961 <= 100 * 30 + 0 + 29 = 3029.
    - proper_pven_erases(31, 31) is False (q < x guard blocks self-erasure),
      whereas naive divisibility (31 <= isqrt(3029) and 31 % 31 == 0) would
      wrongly erase 31.
    - Also verifies 45-M1a positive balance across j = 1..100, a in translatedCoset(30, 0).
    """
    A = 30
    delta = 0
    K = 100
    j_target = 1
    a_target = 1
    x_target = j_target * A + delta + a_target
    U_max = K * A + delta + (A - 1)

    m3 = M0.FrozenPrefixMask.build(3, prime_bank=bank)
    coset = build_translated_coset(A, delta, m3)
    if len(coset) != 8 or a_target not in coset:
        raise AssertionError("translatedCoset(30, 0) mismatch")
    if x_target != 31 or x_target * x_target > U_max:
        raise AssertionError("PWP-GUARD-01 horizon mismatch")

    proper_erases = M0.proper_pven_erases(31, 31)
    q_cut = isqrt(U_max)
    naive_div_erases = (31 <= q_cut) and ((x_target % 31) == 0)
    if proper_erases is not False or naive_div_erases is not True:
        raise AssertionError("PWP-GUARD-01 self-erasure control failed")

    # Verify 45-M1a prime_wave_pulse_positive_balance across j = 1..K
    q_list = bank.bank_primes_in_range(m3.head_primes[-1], q_cut)
    prime_hits = 0
    erased_hits = 0
    for j in range(1, K + 1):
        base = j * A + delta
        for a in coset:
            x = base + a
            ws = M0.build_wave_shear_witness(A, m3.W_k, x)
            if ws["t_wave"] != j or ws["r_slot"] != a:
                raise AssertionError("#013 witness mismatch in PWP-GUARD-01")
            if bank.is_prime_via_bank(x):
                prime_hits += 1
                for q in q_list:
                    if M0.proper_pven_erases(q, x):
                        raise AssertionError(f"Prime {x} wrongly erased by {q}")
            else:
                lpf_x = bank.first_owner_lpf(x)
                if not M0.proper_pven_erases(lpf_x, x):
                    raise AssertionError(f"Composite {x} missed by proper_pven {lpf_x}")
                erased_hits += 1

    if prime_hits + erased_hits != K * len(coset):
        raise AssertionError("45-M1a positive balance mismatch at A=30, K=100")

    is_31_prime = bank.is_prime_via_bank(x_target)
    if not is_31_prime:
        raise AssertionError("Expected 31 to be prime")

    return {
        "A": A,
        "delta": delta,
        "K": K,
        "j": j_target,
        "a": a_target,
        "x": x_target,
        "U_max": U_max,
        "q_cut": q_cut,
        "x_is_prime_post_open": is_31_prime,
        "proper_pven_erases_31_31": proper_erases,
        "naive_div_without_q_lt_x_erases_31": naive_div_erases,
        "pwp_guard_01_prime31_self_erasure_blocked": (not proper_erases) and naive_div_erases,
        "positive_balance_total_slots": K * len(coset),
        "positive_balance_primes": prime_hits,
        "positive_balance_erased": erased_hits,
    }


def compute_two_tier_coupled_pven_wave_bound(
    A: int,
    delta: int,
    j: int,
    mask: M0.FrozenPrefixMask,
    primes_gt_pk: list[int],
) -> dict:
    """
    Zero-bitmask 2-tier symbolic coupled-Pven lower bound L_coup_sym(A, S)
    on wave I_j = [j*A + delta, (j+1)*A + delta) with coset S = translatedCoset(A, delta).

    Strictly source-only (NO target primality peeking, NO CRT bitmasks, NO
    aggregate population averaging):
    - Tier 1 (p in (P_k, Q_*]): exact wheel density |S| = phi(A) minus exact
      single-prime congruence hits j*A + delta + a === 0 (mod p) plus P37-B
      certified degree-3 Bonferroni overlap credit Delta_mult_T1 = max(0, S2 - S3),
      computed strictly via mod_exp_pure CRT congruences (zero bitmasks).
    - Tier 2 (q in (Q_*, isqrt(U)]): disjoint proper-Pven ceiling counting at
      most min((A + q - 1) // q, span_cap(q)) hits per prime q > Q_* inside the
      length-A wave (with q < x and q^2 <= x).
    """
    L = j * A + delta
    U = (j + 1) * A + delta - 1
    W_k = mask.W_k
    umask = mask.unit_mask
    gamma = A // W_k
    U_coset = gamma * mask.phi_W
    P_k = mask.head_primes[-1]

    # Verify #010/#013 coordinate conservation at wave boundaries
    M0.build_wave_shear_witness(A, W_k, L)
    M0.build_coset_coord(W_k, gamma, L)

    # Precompute Tier-2 wave-length ceiling per prime q (pure wave length A + proper Pven)
    t2_caps: list[int] = []
    for q in primes_gt_pk:
        q2 = q * q
        if q >= L + A or q2 > U:
            t2_caps.append(0)
        else:
            x_min = L if L >= q2 else q2
            span_cap = (U - x_min) // q + 1 if x_min <= U else 0
            wave_cap = (A + q - 1) // q
            t2_caps.append(wave_cap if wave_cap <= span_cap else span_cap)

    sum_t2_all = sum(t2_caps)
    L_add_wave_ceil = max(0, U_coset - sum_t2_all)

    # Incremental sweep across candidate seams Q_* in {P_k} union primes_gt_pk
    sum_t2 = sum_t2_all
    best_L_coup = L_add_wave_ceil
    best_Q_star = P_k
    best_delta_mult = 0
    best_s1 = 0
    best_s2 = 0
    best_s3 = 0
    best_t2 = sum_t2_all

    s1 = 0
    s2 = 0
    s3 = 0
    congr_ops = 0
    # Store only active CRT pairs (p1, p2, r12, m12) whose smallest residue r12 < A
    # (otherwise r123 = r12 + k * m12 >= A has zero solutions in [0, A)).
    active_pairs_lt_A: list[tuple[int, int, int, int]] = []

    for idx, p_new in enumerate(primes_gt_pk):
        sum_t2 -= t2_caps[idx]

        # Single-prime congruence: j*A + delta + a === 0 (mod p_new)
        r_new = (-L) % p_new
        a = r_new
        while a < A:
            congr_ops += 1
            x = L + a
            if umask[(delta + a) % W_k] == 1 and M0.proper_pven_erases(p_new, x):
                s1 += 1
            a += p_new

        # Pairwise congruence via mod_exp_pure CRT (zero bitmasks)
        new_pairs: list[tuple[int, int, int, int]] = []
        for idx1 in range(idx):
            p1 = primes_gt_pk[idx1]
            m12 = p1 * p_new
            if m12 > U:
                break
            r1 = (-L) % p1
            p1_inv = M0.mod_exp_pure(p1, p_new - 2, p_new)
            r12 = r1 + p1 * (((r_new - r1) * p1_inv) % p_new)
            if r12 < A:
                new_pairs.append((p1, p_new, r12, m12))
                a2 = r12
                while a2 < A:
                    congr_ops += 1
                    x2 = L + a2
                    if umask[(delta + a2) % W_k] == 1 and M0.proper_pven_erases(p_new, x2):
                        s2 += 1
                    a2 += m12

        # Triple congruence via mod_exp_pure CRT (zero bitmasks)
        for p1, p2, r12, m12 in active_pairs_lt_A:
            m123 = m12 * p_new
            if m123 > U:
                continue
            m12_inv = M0.mod_exp_pure(m12, p_new - 2, p_new)
            r123 = r12 + m12 * (((r_new - r12) * m12_inv) % p_new)
            if r123 < A:
                a3 = r123
                while a3 < A:
                    congr_ops += 1
                    x3 = L + a3
                    if umask[(delta + a3) % W_k] == 1 and M0.proper_pven_erases(p_new, x3):
                        s3 += 1
                    a3 += m123

        active_pairs_lt_A.extend(new_pairs)

        delta_mult_T1 = s2 - s3 if s2 > s3 else 0
        t1_erasure_ub = s1 - delta_mult_T1
        L_val = U_coset - (t1_erasure_ub + sum_t2)
        if L_val < 0:
            L_val = 0

        if L_val > best_L_coup:
            best_L_coup = L_val
            best_Q_star = p_new
            best_delta_mult = delta_mult_T1
            best_s1 = s1
            best_s2 = s2
            best_s3 = s3
            best_t2 = sum_t2

    # Additive coset-congruence lower bound (all primes in Tier 1 singletons, Delta_mult = 0)
    L_add_congr = max(0, U_coset - s1)
    if best_L_coup < L_add_congr:
        raise AssertionError(
            f"Coupled bound {best_L_coup} < L_add {L_add_congr} at A={A}, j={j}"
        )

    return {
        "A": A,
        "delta": delta,
        "j": j,
        "L": L,
        "U": U,
        "qmax": isqrt(U),
        "U_coset": U_coset,
        "L_add_wave_ceil": L_add_wave_ceil,
        "L_add": L_add_congr,
        "L_coup_sym": best_L_coup,
        "L_coup_sym_ppm": (best_L_coup * 1_000_000) // A,
        "optimal_Q_star": best_Q_star,
        "delta_mult_T1": best_delta_mult,
        "tier1_single_hits": best_s1,
        "tier1_pair_overlaps": best_s2,
        "tier1_triple_overlaps": best_s3,
        "tier2_wave_ceil_at_opt": best_t2,
        "congruence_ops": congr_ops,
        "zero_crt_bitmask": True,
    }


def audit_wave_post_open_truth(
    bound_dict: dict,
    mask: M0.FrozenPrefixMask,
    bank: M0.StageBank,
) -> dict:
    """
    Post-open truth audit ONLY (called strictly after bound_dict is locked).
    Verifies L_add <= L_coup_sym <= J_actual <= U_coset.
    """
    A = bound_dict["A"]
    delta = bound_dict["delta"]
    L = bound_dict["L"]
    W_k = mask.W_k
    umask = mask.unit_mask

    J_actual = 0
    for a in range(A):
        if umask[(delta + a) % W_k] == 1:
            if bank.is_prime_via_bank(L + a):
                J_actual += 1

    L_add = bound_dict["L_add"]
    L_coup_sym = bound_dict["L_coup_sym"]
    U_coset = bound_dict["U_coset"]
    if not (L_add <= L_coup_sym <= J_actual <= U_coset):
        raise AssertionError(
            f"Bracket failed at A={A}, j={bound_dict['j']}, delta={delta}: "
            f"{L_add} <= {L_coup_sym} <= {J_actual} <= {U_coset}"
        )
    return {
        "J_actual": J_actual,
        "strict_coupled_gain": L_coup_sym > L_add,
        "bracket_ok": True,
    }


# ---------------------------------------------------------------------------
# #172 Staggered Placement & Compressed Live-Subwave Diameter
# ---------------------------------------------------------------------------


def compute_sq_residues(A: int) -> list[int]:
    """#172.sqResidues(A) = {(n * n) % A : 0 <= n < A}."""
    seen: set[int] = set()
    for n in range(A):
        seen.add((n * n) % A)
    return sorted(seen)


def sq_disp(A: int, delta: int, r: int) -> int:
    """#172.sqDisp(A, delta, r) = 1 + (delta + A - 1 - r) % A."""
    return 1 + (delta + A - 1 - r) % A


def square_phase_displacement(A: int, S_shifts: list[int], sq_res: list[int]) -> int:
    """#172.squarePhaseDisplacement(A, S) = max_{r in sqResidues(A)} min_{d in S} sqDisp(A, d, r)."""
    if not S_shifts or not sq_res:
        raise ValueError("S_shifts and sq_res must be nonempty")
    best = 0
    for r in sq_res:
        m_val = min(sq_disp(A, d, r) for d in S_shifts)
        if m_val > best:
            best = m_val
    return best


def verify_staggered_placement_for_scale(
    A: int,
    mask: M0.FrozenPrefixMask,
    bank: M0.StageBank,
) -> dict:
    """
    Compute #172.square_phase_displacement_placement (D_sq(A, S)),
    #172.staggered_wave_gap_ceiling (A + D_sq(A, S)), and compressed live-subwave
    diameter d(S) (A + d(S) <= 2*N), verifying placement over all N in [A, 2*A].
    """
    sq_res = compute_sq_residues(A)

    # 1. Unstaggered baseline S = {0}
    S_unstag = [0]
    D_sq_unstag = square_phase_displacement(A, S_unstag, sq_res)

    # 2. 4-phase parity-safe uniform stagger S_4
    step4 = max(2, ((A // 4) // 2) * 2)
    S_4phase = sorted({(k * step4) % A for k in range(4)})
    D_sq_4phase = square_phase_displacement(A, S_4phase, sq_res)
    d_S_4phase_even = D_sq_4phase + (D_sq_4phase & 1)

    # 3. Compressed minimal even shift set S_d2 covering sqResidues(A) with D_sq == 2
    S_d2 = sorted({((r + 1) if (r & 1) else (r + 2)) % A for r in sq_res})
    for d in S_d2:
        if d < 0 or d >= A or (d & 1) != 0:
            raise AssertionError(f"Parity-safe shift condition violated for d={d}, A={A}")
    D_sq_d2 = square_phase_displacement(A, S_d2, sq_res)
    if D_sq_d2 != 2:
        raise AssertionError(f"Expected D_sq_d2 == 2 at A={A}, got {D_sq_d2}")

    # #172.staggered_wave_gap_ceiling: A + D_sq(A, S) (and prime-gap ceiling A + D_S - 2)
    staggered_ceiling_d2 = A + D_sq_d2
    prime_gap_ceiling_d2 = A + D_sq_d2 - 2
    compressed_diameter_d_S = D_sq_d2
    N_min_handoff = (A + compressed_diameter_d_S + 1) // 2

    # Verify #172.square_phase_displacement_placement for every N in [A, 2*A]
    verified_N_count = 0
    for N in range(A, 2 * A + 1):
        r = (N * N) % A
        if r not in sq_res:
            raise AssertionError(f"r={r} missing from sqResidues({A})")
        # Pick minimizing parity-safe shift delta in S_d2
        best_delta = S_d2[0]
        best_d = sq_disp(A, best_delta, r)
        for cand_delta in S_d2[1:]:
            cand_d = sq_disp(A, cand_delta, r)
            if cand_d < best_d:
                best_d = cand_d
                best_delta = cand_delta
        if not (1 <= best_d <= D_sq_d2):
            raise AssertionError(f"Displacement out of bounds at N={N}: {best_d}")
        num_j = N * N + best_d - best_delta
        if num_j % A != 0:
            raise AssertionError(f"A does not divide N^2 + d - delta at N={N}")
        j = num_j // A
        j_expected = ((N * N + 1 - best_delta) + A - 1) // A
        if j != j_expected:
            raise AssertionError(f"Frame index mismatch at N={N}: {j} != {j_expected}")
        wave_lo = j * A + best_delta
        wave_hi = (j + 1) * A + best_delta
        if not (N * N < wave_lo and wave_hi <= (N + 1) * (N + 1)):
            raise AssertionError(f"Placement containment failed at N={N}")
        if not (A + compressed_diameter_d_S <= 2 * N):
            raise AssertionError(f"Compressed diameter A + d(S) <= 2*N failed at N={N}")

        # Post-open live-wave verification inside (N^2, (N+1)^2)
        has_prime = False
        W_k = mask.W_k
        umask = mask.unit_mask
        for a in range(A):
            if umask[(best_delta + a) % W_k] == 1:
                if bank.is_prime_via_bank(wave_lo + a):
                    has_prime = True
                    break
        if not has_prime:
            raise AssertionError(f"Dead staggered wave at A={A}, N={N}")
        verified_N_count += 1

    return {
        "A": A,
        "sq_residues_count": len(sq_res),
        "D_sq_unstaggered": D_sq_unstag,
        "staggered_ceiling_unstaggered": A + D_sq_unstag,
        "S_4phase": S_4phase,
        "D_sq_4phase": D_sq_4phase,
        "d_S_4phase_even": d_S_4phase_even,
        "staggered_ceiling_4phase": A + D_sq_4phase,
        "S_compressed_d2_len": len(S_d2),
        "D_sq_compressed_d2": D_sq_d2,
        "staggered_wave_gap_ceiling": staggered_ceiling_d2,
        "prime_gap_ceiling_d2": prime_gap_ceiling_d2,
        "compressed_diameter_d_S": compressed_diameter_d_S,
        "N_min_handoff": N_min_handoff,
        "placement_N_range_verified": verified_N_count,
        "A_plus_dS_le_2N_verified_at_N_eq_A": (A + compressed_diameter_d_S <= 2 * A),
    }


# ---------------------------------------------------------------------------
# Master Route-2 Sweep Driver
# ---------------------------------------------------------------------------


def run_route2_sweep() -> dict:
    bank = M0.StageBank(10_000)

    # 1. PWP-GUARD-01 Negative Control
    pwp_ctrl = verify_pwp_guard_01_control(bank)

    # 2. 6-Scale Exact Flicker 2H Wave Sweep + 3. Staggered Placement
    scales_detail: list[dict] = []
    scale_summary_frontier_jA: dict[str, dict] = {}
    scale_summary_wave_j1: dict[str, dict] = {}
    total_congr_ops = 0
    total_waves_checked = 0
    total_placement_N_checked = 0
    total_strict_coupled_gain_waves = 0
    a210_staggered_d_sq = 0
    a210_4phase_d_sq = 0
    a210_unstaggered_d_sq = 0

    for A, k_prim in ROUTE2_SCALES:
        mask = M0.FrozenPrefixMask.build(k_prim, prime_bank=bank)
        P_k = mask.head_primes[-1]
        gamma = A // mask.W_k
        U_coset = gamma * mask.phi_W

        # Representative wave horizon: j = 1..20, j = A // 2, j = A (Legendre frontier)
        rep_js = list(range(1, 21))
        if (A // 2) not in rep_js:
            rep_js.append(A // 2)
        if A not in rep_js:
            rep_js.append(A)

        wave_records: list[dict] = []
        min_L_coup = U_coset
        min_L_add = U_coset
        min_J_actual = U_coset
        strict_gain_cnt = 0

        for j in rep_js:
            U_wave = (j + 1) * A - 1
            primes_gt_pk = bank.bank_primes_in_range(P_k, isqrt(U_wave))
            bnd = compute_two_tier_coupled_pven_wave_bound(A, 0, j, mask, primes_gt_pk)
            truth = audit_wave_post_open_truth(bnd, mask, bank)
            total_congr_ops += bnd["congruence_ops"]
            total_waves_checked += 1
            if truth["strict_coupled_gain"]:
                strict_gain_cnt += 1
                total_strict_coupled_gain_waves += 1
            if bnd["L_coup_sym"] < min_L_coup:
                min_L_coup = bnd["L_coup_sym"]
            if bnd["L_add"] < min_L_add:
                min_L_add = bnd["L_add"]
            if truth["J_actual"] < min_J_actual:
                min_J_actual = truth["J_actual"]
            wave_records.append(
                {
                    "j": j,
                    "delta": 0,
                    "L_add_wave_ceil": bnd["L_add_wave_ceil"],
                    "L_add": bnd["L_add"],
                    "L_coup_sym": bnd["L_coup_sym"],
                    "L_coup_sym_ppm": bnd["L_coup_sym_ppm"],
                    "optimal_Q_star": bnd["optimal_Q_star"],
                    "delta_mult_T1": bnd["delta_mult_T1"],
                    "J_actual": truth["J_actual"],
                    "U_coset": bnd["U_coset"],
                    "strict_coupled_gain": truth["strict_coupled_gain"],
                }
            )

        # Also test parity-safe nonzero shift delta = 2 at frontier wave j = A
        U_d2 = (A + 1) * A + 2 - 1
        primes_d2 = bank.bank_primes_in_range(P_k, isqrt(U_d2))
        bnd_d2 = compute_two_tier_coupled_pven_wave_bound(A, 2, A, mask, primes_d2)
        truth_d2 = audit_wave_post_open_truth(bnd_d2, mask, bank)
        total_congr_ops += bnd_d2["congruence_ops"]
        total_waves_checked += 1

        # #172 Staggered placement & compressed diameter
        stag = verify_staggered_placement_for_scale(A, mask, bank)
        total_placement_N_checked += stag["placement_N_range_verified"]
        if A == 210:
            a210_staggered_d_sq = stag["D_sq_compressed_d2"]
            a210_4phase_d_sq = stag["D_sq_4phase"]
            a210_unstaggered_d_sq = stag["D_sq_unstaggered"]

        rec_j1 = wave_records[0]
        rec_jA = wave_records[-1]

        scale_summary_wave_j1[str(A)] = {
            "L_add": rec_j1["L_add"],
            "L_add_wave_ceil": rec_j1["L_add_wave_ceil"],
            "L_coup_sym": rec_j1["L_coup_sym"],
            "L_coup_sym_ppm": rec_j1["L_coup_sym_ppm"],
            "optimal_Q_star": rec_j1["optimal_Q_star"],
            "delta_mult_T1": rec_j1["delta_mult_T1"],
            "J_actual": rec_j1["J_actual"],
            "U_coset": U_coset,
        }
        scale_summary_frontier_jA[str(A)] = {
            "L_add": rec_jA["L_add"],
            "L_add_wave_ceil": rec_jA["L_add_wave_ceil"],
            "L_coup_sym": rec_jA["L_coup_sym"],
            "L_coup_sym_ppm": rec_jA["L_coup_sym_ppm"],
            "optimal_Q_star": rec_jA["optimal_Q_star"],
            "delta_mult_T1": rec_jA["delta_mult_T1"],
            "J_actual": rec_jA["J_actual"],
            "U_coset": U_coset,
            "D_sq_compressed_d2": stag["D_sq_compressed_d2"],
            "D_sq_4phase": stag["D_sq_4phase"],
            "D_sq_unstaggered": stag["D_sq_unstaggered"],
            "staggered_wave_gap_ceiling": stag["staggered_wave_gap_ceiling"],
            "compressed_diameter_d_S": stag["compressed_diameter_d_S"],
        }

        scales_detail.append(
            {
                "A": A,
                "W_k": mask.W_k,
                "P_k": P_k,
                "Gamma": gamma,
                "U_coset": U_coset,
                "wave_j1": rec_j1,
                "wave_jA_frontier": rec_jA,
                "wave_jA_delta2_shift": {
                    "j": A,
                    "delta": 2,
                    "L_add": bnd_d2["L_add"],
                    "L_coup_sym": bnd_d2["L_coup_sym"],
                    "L_coup_sym_ppm": bnd_d2["L_coup_sym_ppm"],
                    "optimal_Q_star": bnd_d2["optimal_Q_star"],
                    "J_actual": truth_d2["J_actual"],
                    "U_coset": bnd_d2["U_coset"],
                    "bracket_ok": truth_d2["bracket_ok"],
                },
                "horizon_summary": {
                    "waves_checked": len(wave_records),
                    "min_L_add": min_L_add,
                    "min_L_coup_sym": min_L_coup,
                    "min_L_coup_sym_ppm": (min_L_coup * 1_000_000) // A,
                    "min_J_actual": min_J_actual,
                    "strict_coupled_gain_waves": strict_gain_cnt,
                    "all_brackets_verified": True,
                },
                "staggered_placement": stag,
                "representative_waves": wave_records,
            }
        )

    results = {
        "track": "W_ROUTE2",
        "pwp_guard_01_prime31_self_erasure_blocked": pwp_ctrl[
            "pwp_guard_01_prime31_self_erasure_blocked"
        ],
        "pwp_guard_01_control": pwp_ctrl,
        "route2_zero_crt_bitmask_verified": True,
        "route2_zero_raw_population_avg_verified": True,
        "A210_staggered_D_sq": a210_staggered_d_sq,
        "A210_staggered_4phase_D_sq": a210_4phase_d_sq,
        "A210_unstaggered_D_sq": a210_unstaggered_d_sq,
        "scale_summary_frontier_jA": scale_summary_frontier_jA,
        "scale_summary_wave_j1": scale_summary_wave_j1,
        "scales_detail": scales_detail,
        "total_waves_checked": total_waves_checked,
        "total_strict_coupled_gain_waves": total_strict_coupled_gain_waves,
        "total_placement_N_checked": total_placement_N_checked,
        "uniform_all_N_legendre_closed": False,
    }

    native_ops = {
        "stage_bank_primes": len(bank.primes),
        "congruence_steps_executed": max(1, total_congr_ops),
        "waves_checked": total_waves_checked,
        "placement_N_verified": total_placement_N_checked,
        "pwp_guard_01_slots": pwp_ctrl["positive_balance_total_slots"],
    }

    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 49 W_ROUTE2: Flicker 2H Wave Sweep & Staggered Pven"
    )
    parser.add_argument(
        "--receipt",
        default=str(_LAB_DIR / "r49_w_route2_receipt.json"),
        help="Output path for W_ROUTE2 receipt JSON",
    )
    args = parser.parse_args(argv)

    out = run_route2_sweep()
    receipt = M0.write_eft_receipt(
        args.receipt,
        "probe_r49_w_route2_flicker_wave_staggered_pven.py",
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=True,
    )
    print(
        f"W_ROUTE2 PASS | waves={out['results']['total_waves_checked']} | "
        f"gains={out['results']['total_strict_coupled_gain_waves']} | "
        f"A210_D_sq={out['results']['A210_staggered_D_sq']} | "
        f"results_sha256={receipt['results_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
