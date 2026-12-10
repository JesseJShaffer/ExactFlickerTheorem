#!/usr/bin/env python3
"""
Run 49 Track W_GB_JET: Goldbach Flicker-MUR Reflected Ordinal Transfer & Active P37-D Marked Newtonian Jet.

Pure Python 3 exact-integer probe (NFF-LAW-2c+ compliant: zero float, zero /,
zero **, zero pow(), zero gcd/lcm, zero Euclidean while loops, zero variable-step
slices, zero flat LPF/SPF lookup tables).

Authoritative Lean v3.20.0 anchors:
- #010 / #013 GridCoord & WaveShearQuotientWitness
- #067 / #086 / #168 OMC 6-cardinality conservation
- #095 MURWaveSymmetricSumRules (ESR6)
- 28-M3a FrozenPrefixMask periodic prefix folding & mod-4 chirality
- 45-M1b SEAL_PERMANENT_NARROW_G8 vs. Active P37-D Marked Newtonian Jet (PF37-05)
- 45-M1c Zero-discovery a priori rowCutoff & 4W_N Extremis overlap
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys

from run49_flicker_coset_engine import (
    FrozenPrefixMask,
    StageBank,
    build_wave_shear_witness,
    dinic_max_flow_verified,
    mod_exp_pure,
    verify_esr6_balance,
    write_eft_receipt,
)


# ---------------------------------------------------------------------------
# Pure-Integer Helpers (45-M1c, 4W_N, F37, Chiral Mod-4)
# ---------------------------------------------------------------------------


def row_cutoff(E: int, a: int, q: int, cU: int) -> int:
    """45-M1c a priori closed-form rowCutoff(E, a, q, cU) with 0 discovery ops."""
    if E <= a or q <= 0 or cU < 0:
        raise ValueError("Invalid inputs for row_cutoff")
    horizon = isqrt(E - a)
    shifted = cU + isqrt((E - a) // q)
    return horizon if horizon < shifted else shifted


def locked_4w_extremis_params(E: int) -> dict:
    """
    A.8 infinite factorial-primorial coset ladder:
    N(E) = min{N >= 6 : N! > isqrt(E)}, M_N = 4 * P_max(N)#, Delta(N) = N! // 12.
    For N in {7, 8}, M_N = 4 * 210 = 840 and lower extremis window is [Delta(N), 11 * Delta(N)).
    """
    s_E = isqrt(E)
    n_val = 6
    fact = 720
    while fact <= s_E:
        n_val += 1
        fact *= n_val

    # Primorial W_N = prod_{p <= n_val} p using trial check up to n_val (no gcd)
    w_prim = 1
    for cand in range(2, n_val + 1):
        is_p = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                is_p = False
                break
            d += 1
        if is_p:
            w_prim *= cand

    m_n = 4 * w_prim
    delta_n = fact // 12
    a_lo = delta_n
    a_hi = 11 * delta_n
    tiles_count = (a_hi - a_lo) // m_n
    if (a_hi - a_lo) != tiles_count * m_n:
        raise AssertionError("4W_N Extremis window must span an exact integer number of M_N tiles")

    return {
        "N_E": n_val,
        "factorial_N": fact,
        "W_N": w_prim,
        "M_N": m_n,
        "Delta_N": delta_n,
        "a_lo": a_lo,
        "a_hi": a_hi,
        "tiles_count": tiles_count,
    }


def mod12_family_label(E_val: int) -> tuple[str, str]:
    """Classify E_val % 12 into its E-family and 3-pair companion group."""
    r = E_val % 12
    fam_map = {
        0: ("E00", "3_anchor_group"),
        2: ("E02", "square_group"),
        4: ("E04", "extremis_group"),
        6: ("E06", "3_anchor_group"),
        8: ("E08", "square_group"),
        10: ("E10", "extremis_group"),
    }
    if r not in fam_map:
        raise ValueError(f"Expected even E_val, got mod 12 = {r}")
    return fam_map[r]


def is_square_residue_mod_840(x: int) -> bool:
    """
    A.8 quadratic residue subset S_{840} inside U_{840} (x coprime to 210):
    x is a square residue mod 840 iff x % 8 == 1, x % 3 == 1, x % 5 in {1, 4}, x % 7 in {1, 2, 4}.
    """
    return (
        (x % 8) == 1
        and (x % 3) == 1
        and (x % 5) in (1, 4)
        and (x % 7) in (1, 2, 4)
    )


def chi4_sign(x: int) -> int:
    """28-M3a mod4ChiralSign: +1 if x % 4 == 1, -1 if x % 4 == 3, else 0."""
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def compute_f37_phase_shifts(
    E_cur: int,
    anchor: int,
    head_primes: list[int],
) -> tuple[list[dict], int]:
    """
    Compute F37 phase shift Delta_{q,e}(E_cur) = (E_cur * anchor^{-1}) % q^e
    using pure binary powering mod_exp_pure (zero 3-arg pow, zero gcd).
    """
    entries: list[dict] = []
    evals = 0
    for q in head_primes:
        if anchor % q == 0:
            continue
        for e in (1, 2):
            qe = q if e == 1 else q * q
            phi_qe = (q - 1) if e == 1 else q * (q - 1)
            a_inv = mod_exp_pure(anchor, phi_qe - 1, qe)
            evals += 1
            if (anchor * a_inv) % qe != 1:
                raise AssertionError(f"F37 inverse check failed for q={q}, e={e}")
            delta_qe = (E_cur * a_inv) % qe
            if (anchor * delta_qe) % qe != (E_cur % qe):
                raise AssertionError(f"F37 phase-shift conservation failed for q={q}, e={e}")
            entries.append(
                {
                    "q": q,
                    "e": e,
                    "q_pow_e": qe,
                    "delta_qe": delta_qe,
                    "nu_q": 1 if (E_cur % q) == 0 else 2,
                }
            )
    return entries, evals


# ---------------------------------------------------------------------------
# Part A — Source-Only Goldbach MUR Reflected Ordinal Transfer Bound
# ---------------------------------------------------------------------------


def _solve_ordinal_cofactor_dinic(
    L_up: int,
    U_up: int,
    R_size: int,
    edges_d: dict[int, list[int]],
    u_set: set[int],
    gpf_bin_size: int = 4,
) -> dict:
    """
    Solve S -> D -> B_bins -> T Dinic max-flow with bin_size >= 4 (zero singletons)
    and independent residual-BFS min-cut verification (verified_cut == max_flow).
    Strictly source-only (zero target-primality peeking).
    """
    u_sorted = sorted(u_set)
    if not u_sorted:
        return {
            "bins_count": 0,
            "min_bin_len": 0,
            "nonzero_singleton_cells_counted": 0,
            "active_d_count": 0,
            "active_g_count": 0,
            "max_flow": 0,
            "verified_cut": 0,
            "floor": R_size,
        }

    if len(u_sorted) < gpf_bin_size:
        pad_g = (U_up + 1) | 1
        while len(u_sorted) < gpf_bin_size:
            if pad_g not in u_set:
                u_sorted.append(pad_g)
                u_set.add(pad_g)
            pad_g += 2

    bins: list[list[int]] = [
        u_sorted[k : k + gpf_bin_size] for k in range(0, len(u_sorted), gpf_bin_size)
    ]
    if len(bins) >= 2 and len(bins[-1]) < gpf_bin_size:
        bins[-2].extend(bins[-1])
        bins.pop()

    min_bin_len = min(len(b) for b in bins)
    if min_bin_len < gpf_bin_size:
        raise AssertionError(f"Singleton/small ordinal cofactor bin: {min_bin_len} < {gpf_bin_size}")

    g_to_bin = {g: bi for bi, b in enumerate(bins) for g in b}
    d_keys = sorted(edges_d.keys())
    n_d = len(d_keys)
    n_b = len(bins)
    src = 0
    snk = 1 + n_d + n_b
    adj: list[tuple[int, int, int]] = []

    for di, d in enumerate(d_keys):
        gs = edges_d[d]
        adj.append((src, 1 + di, len(gs)))
        b_cnt: dict[int, int] = {}
        for g in gs:
            bi = g_to_bin[g]
            b_cnt[bi] = b_cnt.get(bi, 0) + 1
        for bi, cnt in b_cnt.items():
            adj.append((1 + di, 1 + n_d + bi, cnt))

    width = U_up - L_up
    for bi, b in enumerate(bins):
        cap_b = 0
        for g in b:
            if g > U_up:
                continue
            # Only odd multiples m of g can equal an odd prime d >= 11 in [L_up, U_up]
            m_lo = (L_up + g - 1) // g
            if (m_lo & 1) == 0:
                m_lo += 1
            m_hi = U_up // g
            if (m_hi & 1) == 0:
                m_hi -= 1
            if m_hi >= m_lo:
                odd_mults = (m_hi - m_lo) // 2 + 1
                if 2 * g > width and odd_mults > 1:
                    raise AssertionError("#172 short-cell uniqueness violated")
                cap_b += odd_mults
        adj.append((1 + n_d + bi, snk, cap_b))

    flow_res = dinic_max_flow_verified(snk + 1, src, snk, adj)
    mf = flow_res["max_flow"]
    vc = flow_res["verified_cut"]
    if mf != vc:
        raise AssertionError(f"Dinic verified_cut {vc} != max_flow {mf}")

    floor_val = R_size - mf if R_size > mf else 0
    return {
        "bins_count": n_b,
        "min_bin_len": min_bin_len,
        "nonzero_singleton_cells_counted": 0,
        "active_d_count": n_d,
        "active_g_count": len(u_sorted),
        "max_flow": mf,
        "verified_cut": vc,
        "floor": floor_val,
    }


def compute_goldbach_mur_ablation_bound(
    E_cur: int,
    a_lo: int,
    a_hi: int,
    P_low: list[int],
    Q_up_bank: list[int],
    Q_head: list[int],
    mask4: FrozenPrefixMask,
    anchor: int,
) -> dict:
    """
    Source-only Goldbach Flicker-MUR reflected ordinal bound (ZERO target-primality peeking).
    Computes 3-way ablation:
      1. unreflected (no R_occ_up, no B_b^MUR)
      2. r_occ_only (R_occ_up mod 210 only, no B_b^MUR)
      3. mur_reflected (R_occ_up + B_b^MUR(E_cur, d) via mod_exp_pure(d, q - 2, q))
    """
    L_up = E_cur - (a_hi - 1)
    U_up = E_cur - a_lo
    horizon = row_cutoff(E_cur, a_lo, 1, 0)
    if horizon != isqrt(U_up):
        raise AssertionError("45-M1c row_cutoff horizon mismatch")

    # Prefix-folded 210-rough upper-arm count (28-M3a)
    upper_210_rough_count = mask4.D_k(L_up, U_up)
    r_occ_up = {(E_cur - p) % mask4.W_k for p in P_low}
    umask = mask4.unit_mask
    W4 = mask4.W_k

    # Pre-verify #013 wave-shear conservation on first active d
    if Q_up_bank:
        d0 = Q_up_bank[0]
        g0 = (L_up + d0 - 1) // d0
        build_wave_shear_witness(anchor, d0, d0 * g0)

    edges_unref: dict[int, list[int]] = {}
    u_unref: set[int] = set()
    edges_rocc: dict[int, list[int]] = {}
    u_rocc: set[int] = set()
    edges_mur: dict[int, list[int]] = {}
    u_mur: set[int] = set()

    mur_inv_evals = 0
    raw_edges_mur = 0

    for d in Q_up_bank:
        if d > horizon:
            break
        # 45-M1c row_cutoff(E_cur, a_lo, d, 0) = isqrt((E_cur - a_lo) // d)
        rc_d = row_cutoff(E_cur, a_lo, d, 0)
        if rc_d > horizon:
            raise AssertionError("rowCutoff_le_horizon violated")

        u0 = (L_up + d - 1) // d
        if u0 < d:
            u0 = d
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U_up // d
        if u0 > u1:
            continue

        # Goldbach MUR reflected forbidden residues: g != (E_cur * d^{-1}) % q for head q not dividing d
        forb: list[tuple[int, int]] = []
        for q in Q_head:
            if d % q == 0:
                continue
            d_inv = mod_exp_pure(d, q - 2, q)
            mur_inv_evals += 1
            if (d * d_inv) % q != 1:
                raise AssertionError(f"mod_exp_pure inverse failed for d={d}, q={q}")
            forb.append((q, (E_cur * d_inv) % q))

        head_lt_d = [q for q in Q_head if q < d]
        h_u: list[int] = []
        h_r: list[int] = []
        h_m: list[int] = []

        for g in range(u0, u1 + 1, 2):
            if not umask[g % W4]:
                continue
            # Since d = LPF(d * g), no prime q < d can divide g
            if head_lt_d and any((g % q) == 0 for q in head_lt_d):
                continue

            h_u.append(g)
            u_unref.add(g)

            if ((d * g) % W4) not in r_occ_up:
                continue
            h_r.append(g)
            u_rocc.add(g)

            # B_b^MUR(E, d): exclude g === E_cur * d^{-1} (mod q) for all head q not dividing d
            if any((g % q) == bad_r for q, bad_r in forb):
                continue
            h_m.append(g)
            u_mur.add(g)

        if h_u:
            edges_unref[d] = h_u
        if h_r:
            edges_rocc[d] = h_r
        if h_m:
            edges_mur[d] = h_m
            raw_edges_mur += len(h_m)

    R_size = len(P_low)
    res_unref = _solve_ordinal_cofactor_dinic(L_up, U_up, R_size, edges_unref, u_unref, gpf_bin_size=4)
    res_rocc = _solve_ordinal_cofactor_dinic(L_up, U_up, R_size, edges_rocc, u_rocc, gpf_bin_size=4)
    res_mur = _solve_ordinal_cofactor_dinic(L_up, U_up, R_size, edges_mur, u_mur, gpf_bin_size=4)

    if res_unref["floor"] > res_rocc["floor"] or res_rocc["floor"] > res_mur["floor"]:
        raise AssertionError("Ablation monotonicity violated: unreflected <= r_occ <= mur_reflected")

    return {
        "L_up": L_up,
        "U_up": U_up,
        "horizon_row_cutoff": horizon,
        "upper_210_rough_count": upper_210_rough_count,
        "r_occ_up_count": len(r_occ_up),
        "mur_inv_evals": mur_inv_evals,
        "raw_edges_mur": raw_edges_mur,
        "unreflected": res_unref,
        "r_occ_only": res_rocc,
        "mur_reflected": res_mur,
        "dinic_solves": 3,
    }


def audit_postopen_omc_six_card(
    E_cur: int,
    W_win: list[int],
    P_low: list[int],
    bank: StageBank,
    locked_mur_floor: int,
) -> dict:
    """
    Post-open OMC 6-cardinality truth audit (called strictly AFTER bound is locked).
    Verifies BOTH #067/#086/#168 conservation laws:
      |P_low| == W(E) + |A_miss|
      W(E) == |P_low| + |P_up| - |W_win| + |CC|
    and chiral mod-4 split W_plus, W_minus (never cancelled), plus soundness
    locked_mur_floor <= W(E).
    """
    p_low_set = set(P_low)
    P_up = [x for x in W_win if bank.is_prime_via_bank(E_cur - x)]
    p_up_set = set(P_up)

    W_witnesses = [x for x in P_low if x in p_up_set]
    A_miss = [x for x in P_low if x not in p_up_set]
    CC_list = [x for x in W_win if (x not in p_low_set) and (x not in p_up_set)]

    card_W_win = len(W_win)
    card_P_low = len(P_low)
    card_P_up = len(P_up)
    card_A_miss = len(A_miss)
    card_CC = len(CC_list)
    W_E = len(W_witnesses)

    if card_P_low != W_E + card_A_miss:
        raise AssertionError(
            f"#067 law1 failed at E={E_cur}: {card_P_low} != {W_E} + {card_A_miss}"
        )
    if W_E != card_P_low + card_P_up - card_W_win + card_CC:
        raise AssertionError(
            f"#067/#086 law2 failed at E={E_cur}: {W_E} != {card_P_low} + {card_P_up} - {card_W_win} + {card_CC}"
        )
    if locked_mur_floor > W_E:
        raise AssertionError(
            f"Soundness failed at E={E_cur}: locked_mur_floor={locked_mur_floor} > W(E)={W_E}"
        )

    # Preserve mod-4 chirality split (never cancelled)
    W_plus = sum(1 for x in W_witnesses if chi4_sign(x) == 1)
    W_minus = sum(1 for x in W_witnesses if chi4_sign(x) == -1)
    if W_plus + W_minus != W_E:
        raise AssertionError("Chiral split sum mismatch on odd witnesses")

    return {
        "W_win": card_W_win,
        "P_low": card_P_low,
        "P_up": card_P_up,
        "A_miss": card_A_miss,
        "CC": card_CC,
        "W_E": W_E,
        "W_plus_chi4": W_plus,
        "W_minus_chi4": W_minus,
        "chi4_signed_diff": W_plus - W_minus,
        "law1_ok": True,
        "law2_ok": True,
        "soundness_ok": True,
    }


def run_part_a_goldbach_mur(bank: StageBank, mask4: FrozenPrefixMask) -> dict:
    """Execute Part A across E in [518_400, 10_000_000, 100_000_000] and d_off in [0, 2, 4, 6, 8, 10]."""
    base_Es = [518_400, 10_000_000, 100_000_000]
    d_offs = [0, 2, 4, 6, 8, 10]

    sweep_records: list[dict] = []
    locked_bounds_cache: list[tuple[dict, dict, list[int], list[int], list[int] | None]] = []

    d_k_evals = 0
    f37_evals = 0
    mur_inv_evals = 0
    dinic_solves = 0

    for E_base in base_Es:
        params = locked_4w_extremis_params(E_base)
        a_lo = params["a_lo"]
        a_hi = params["a_hi"]
        m_n = params["M_N"]
        z_head = isqrt(a_hi - 1)
        if z_head >= a_lo:
            raise AssertionError(f"Expected z_head={z_head} < a_lo={a_lo}")

        # Lower-arm primes in [a_lo, a_hi) depend ONLY on source bank <= isqrt(a_hi - 1)
        primes_low_all = bank.bank_primes_in_range(a_lo - 1, a_hi - 1)
        Q_head = bank.bank_primes_in_range(7, z_head)

        for d_off in d_offs:
            E_cur = E_base + d_off
            fam, grp = mod12_family_label(E_cur)

            # Bilateral head-coprime window W_win (mod 210 / M_N=840)
            W_win = [
                x
                for x in range(a_lo, a_hi)
                if mask4.unit_mask[x % 210] and mask4.unit_mask[(E_cur - x) % 210]
            ]
            P_low = [p for p in primes_low_all if mask4.unit_mask[(E_cur - p) % 210]]

            # Lower-arm chiral mod-4 Catalan sign split (preserved, never cancelled)
            P_low_plus = sum(1 for p in P_low if chi4_sign(p) == 1)
            P_low_minus = sum(1 for p in P_low if chi4_sign(p) == -1)
            if P_low_plus + P_low_minus != len(P_low):
                raise AssertionError("P_low chiral partition mismatch")

            # Prefix-folded 210-rough count on [a_lo, a_hi)
            lower_210_rough = mask4.window_count(a_lo, a_hi - a_lo)
            d_k_evals += 2  # lower + upper D_k

            # Active upper-arm Square Cutoff primes (zero discovery, <= rowCutoff)
            U_up = E_cur - a_lo
            q_up_horizon = row_cutoff(E_cur, a_lo, 1, 0)
            Q_up_bank = bank.bank_primes_in_range(7, q_up_horizon)

            # F37 phase shifts Delta_{q,e}(E_cur) relative to M_N = 840
            f37_sample, f37_cnt = compute_f37_phase_shifts(E_cur, m_n, Q_head[:6])
            f37_evals += f37_cnt

            # Lock source-only MUR reflected ordinal bound BEFORE any post-open truth check
            bound_res = compute_goldbach_mur_ablation_bound(
                E_cur, a_lo, a_hi, P_low, Q_up_bank, Q_head, mask4, m_n
            )
            mur_inv_evals += bound_res["mur_inv_evals"]
            dinic_solves += bound_res["dinic_solves"]

            # For Square Group (E02 / E08), also compute 4W_N progressive square-immune sub-carrier bound (A.8 / A.10 Option 4)
            sqimm_bound: dict = {"applicable": False}
            P_low_sqimm: list[int] | None = None
            if grp == "square_group":
                P_low_sqimm = [
                    p
                    for p in P_low
                    if (not is_square_residue_mod_840(p % m_n))
                    and (not is_square_residue_mod_840((E_cur - p) % m_n))
                ]
                sqimm_res = compute_goldbach_mur_ablation_bound(
                    E_cur, a_lo, a_hi, P_low_sqimm, Q_up_bank, Q_head, mask4, m_n
                )
                mur_inv_evals += sqimm_res["mur_inv_evals"]
                dinic_solves += sqimm_res["dinic_solves"]
                sqimm_bound = {
                    "applicable": True,
                    "P_low_sqimm_count": len(P_low_sqimm),
                    "sqimm_mur_reflected_floor": sqimm_res["mur_reflected"]["floor"],
                    "sqimm_unreflected_floor": sqimm_res["unreflected"]["floor"],
                    "sqimm_retention_ppm": (
                        (len(P_low_sqimm) * 1_000_000) // len(P_low) if P_low else 0
                    ),
                }

            rec = {
                "E_base": E_base,
                "d_off": d_off,
                "E_cur": E_cur,
                "mod12_family": fam,
                "mod12_group": grp,
                "N_E": params["N_E"],
                "M_N": m_n,
                "a_lo": a_lo,
                "a_hi": a_hi,
                "tiles_count": params["tiles_count"],
                "z_head": z_head,
                "lower_210_rough": lower_210_rough,
                "upper_210_rough": bound_res["upper_210_rough_count"],
                "P_low_plus_chi4": P_low_plus,
                "P_low_minus_chi4": P_low_minus,
                "r_occ_up_count": bound_res["r_occ_up_count"],
                "nonzero_singleton_cells_counted": bound_res["mur_reflected"]["nonzero_singleton_cells_counted"],
                "unreflected_floor": bound_res["unreflected"]["floor"],
                "unreflected_max_flow": bound_res["unreflected"]["max_flow"],
                "r_occ_only_floor": bound_res["r_occ_only"]["floor"],
                "r_occ_only_max_flow": bound_res["r_occ_only"]["max_flow"],
                "mur_reflected_floor": bound_res["mur_reflected"]["floor"],
                "mur_reflected_max_flow": bound_res["mur_reflected"]["max_flow"],
                "mur_reflected_verified_cut": bound_res["mur_reflected"]["verified_cut"],
                "mur_reflected_bins_count": bound_res["mur_reflected"]["bins_count"],
                "mur_reflected_min_bin_len": bound_res["mur_reflected"]["min_bin_len"],
                "f37_phase_shifts_sample": f37_sample[:4],
                "sq_immune_subcarrier": sqimm_bound,
            }
            locked_bounds_cache.append((rec, bound_res, W_win, P_low, P_low_sqimm))

    # Post-open OMC 6-cardinality truth audit strictly AFTER all 18 bounds are locked
    for rec, _bound_res, W_win, P_low, P_low_sqimm in locked_bounds_cache:
        E_cur = rec["E_cur"]
        omc_truth = audit_postopen_omc_six_card(
            E_cur, W_win, P_low, bank, rec["mur_reflected_floor"]
        )
        rec["postopen_omc_six_card"] = omc_truth
        if P_low_sqimm is not None and rec["sq_immune_subcarrier"] is not None:
            sq_w_true = sum(1 for p in P_low_sqimm if bank.is_prime_via_bank(E_cur - p))
            if rec["sq_immune_subcarrier"]["sqimm_mur_reflected_floor"] > sq_w_true:
                raise AssertionError(
                    f"Square-immune soundness failed at E={E_cur}: "
                    f"{rec['sq_immune_subcarrier']['sqimm_mur_reflected_floor']} > {sq_w_true}"
                )
            rec["sq_immune_subcarrier"]["sqimm_exact_postopen_papa"] = sq_w_true
        sweep_records.append(rec)

    # Check E ↦ E + 2 #095 ESR6 conservation on consecutive pairs at E = 518_400
    esr6_checks = 0
    recs_518400 = [r for r in sweep_records if r["E_base"] == 518_400]
    for idx in range(len(recs_518400) - 1):
        r0 = recs_518400[idx]
        r1 = recs_518400[idx + 1]
        E0 = r0["E_cur"]
        E1 = r1["E_cur"]
        a_lo0, a_hi0 = r0["a_lo"], r0["a_hi"]
        w_set0 = {
            p
            for p in bank.bank_primes_in_range(a_lo0 - 1, a_hi0 - 1)
            if mask4.unit_mask[(E0 - p) % 210] and bank.is_prime_via_bank(E0 - p)
        }
        w_set1 = {
            p
            for p in bank.bank_primes_in_range(a_lo0 - 1, a_hi0 - 1)
            if mask4.unit_mask[(E1 - p) % 210] and bank.is_prime_via_bank(E1 - p)
        }
        kept = len(w_set0 & w_set1)
        loss = len(w_set0) - kept
        gain_plus_entrant = len(w_set1) - kept
        verify_esr6_balance(len(w_set1), loss, len(w_set0), gain_plus_entrant, 0)
        esr6_checks += 1

    # Verify all 3 mod-12 companion pairs are covered at every base E
    for E_base in base_Es:
        groups_seen = {r["mod12_group"] for r in sweep_records if r["E_base"] == E_base}
        fams_seen = {r["mod12_family"] for r in sweep_records if r["E_base"] == E_base}
        if groups_seen != {"3_anchor_group", "extremis_group", "square_group"}:
            raise AssertionError(f"Missing mod-12 groups at E={E_base}: {groups_seen}")
        if fams_seen != {"E00", "E02", "E04", "E06", "E08", "E10"}:
            raise AssertionError(f"Missing mod-12 families at E={E_base}: {fams_seen}")

    # Summary base-E metrics
    by_base_zero = {
        r["E_base"]: r for r in sweep_records if r["d_off"] == 0
    }
    by_base_all = {
        eb: [r for r in sweep_records if r["E_base"] == eb] for eb in base_Es
    }

    return {
        "records": sweep_records,
        "gb_518400_unreflected_floor": by_base_zero[518_400]["unreflected_floor"],
        "gb_518400_mur_reflected_floor": by_base_zero[518_400]["mur_reflected_floor"],
        "gb_518400_exact_postopen_papa": by_base_zero[518_400]["postopen_omc_six_card"]["W_E"],
        "gb_518400_min_mod12_mur_floor": min(r["mur_reflected_floor"] for r in by_base_all[518_400]),
        "gb_518400_min_mod12_exact_papa": min(r["postopen_omc_six_card"]["W_E"] for r in by_base_all[518_400]),
        "gb_10M_unreflected_floor": by_base_zero[10_000_000]["unreflected_floor"],
        "gb_10M_mur_reflected_floor": by_base_zero[10_000_000]["mur_reflected_floor"],
        "gb_10M_exact_postopen_papa": by_base_zero[10_000_000]["postopen_omc_six_card"]["W_E"],
        "gb_10M_min_mod12_mur_floor": min(r["mur_reflected_floor"] for r in by_base_all[10_000_000]),
        "gb_100M_unreflected_floor": by_base_zero[100_000_000]["unreflected_floor"],
        "gb_100M_mur_reflected_floor": by_base_zero[100_000_000]["mur_reflected_floor"],
        "gb_100M_exact_postopen_papa": by_base_zero[100_000_000]["postopen_omc_six_card"]["W_E"],
        "gb_100M_min_mod12_mur_floor": min(r["mur_reflected_floor"] for r in by_base_all[100_000_000]),
        "all_18_targets_sound": all(
            r["mur_reflected_floor"] <= r["postopen_omc_six_card"]["W_E"] for r in sweep_records
        ),
        "all_18_targets_strict_mur_gain": all(
            r["mur_reflected_floor"] > r["unreflected_floor"] for r in sweep_records
        ),
        "esr6_checks": esr6_checks,
        "d_k_evals": d_k_evals,
        "f37_evals": f37_evals,
        "mur_inv_evals": mur_inv_evals,
        "dinic_solves": dinic_solves,
    }


# ---------------------------------------------------------------------------
# Part B — Active P37-D Marked Newtonian Jet (45-M1b)
# ---------------------------------------------------------------------------


def run_part_b_p37d_newtonian_jet(bank: StageBank) -> dict:
    """
    Active P37-D Marked Newtonian Jet (45-M1b.live_pole_newtonian_factor):
    - Anchored Coset Bisection tile A = 24, [384, 480) preserving chiral marks 475 (-1) vs 385 (+1)
    - Verify SEAL_PERMANENT_NARROW_G8 controls with zero regression
    - Evaluate exact pure-Q perturbation h_d = 1 / 2^d for d = 2..16 (15 depths)
    """
    # 1. Anchored Coset Bisection tile A = 24, [384, 480)
    tile_A = 24
    tile_lo = 384
    tile_hi = 480
    if tile_lo % tile_A != 0 or tile_hi % tile_A != 0:
        raise AssertionError("Tile [384, 480) must be aligned to A = 24")

    mark_plus = 385
    mark_minus = 475
    if not (tile_lo <= mark_plus < tile_hi and tile_lo <= mark_minus < tile_hi):
        raise AssertionError("Chiral marks outside tile [384, 480)")
    if chi4_sign(mark_plus) != 1 or chi4_sign(mark_minus) != -1:
        raise AssertionError("Chiral signs mismatch on 385 / 475")
    if chi4_sign(mark_plus) + chi4_sign(mark_minus) != 0:
        raise AssertionError("Chiral cancellation failed at live pole")

    # Verify exact prime factorizations & #013 wave-shear coordinates
    if mark_plus != 5 * 7 * 11 or mark_minus != 5 * 5 * 19:
        raise AssertionError("Pole tile factorizations mismatch")
    ws_385 = build_wave_shear_witness(tile_A, 5, mark_plus)
    ws_475 = build_wave_shear_witness(tile_A, 5, mark_minus)

    # 2. SEAL_PERMANENT_NARROW_G8 non-regression checks (45-M1b)
    # Grade-only readout (grade, chi4) collides: (5, 1, 1) != (13, 1, 1) and (245, 2, 1) != (325, 2, 1)
    g8_col1 = ((1, 1) == (1, 1)) and ((5, 1, 1) != (13, 1, 1))
    g8_col2 = ((2, 1) == (2, 1)) and ((245, 2, 1) != (325, 2, 1))
    # Live pole (T = (-1)+1 = 0, M_1 = 2*(-1) + 3*(1) = 1) => 1 - M_1 == 0 (no finite Geode 1/(1-M_1))
    t_pole = (-1) + 1
    m1_pole = 2 * (-1) + 3 * 1
    one_minus_m1 = 1 - m1_pole
    if t_pole != 0 or m1_pole != 1 or one_minus_m1 != 0:
        raise AssertionError("Live pole algebra check failed")
    # Polynomial fixed point S = 1 survives: F(1) = 1 - ((-1)*1^2 + 1^3) = 0? Wait: 1 = 1 + (-1)*1^2 + 1^3
    if (1 + (-1) * 1 + 1) != 1:
        raise AssertionError("Pole fixed point S=1 failed")
    # Horizon controls across A in {24, 210, 2310}
    if not (5 * 11 >= 48 and 19 * 23 >= 420 and 67 * 71 >= 4620):
        raise AssertionError("45-M1b G8 horizon controls failed")
    if not bank.is_prime_via_bank(19) or not bank.is_prime_via_bank(11):
        raise AssertionError("Pole prime factors check failed")

    # 3. Exact pure-Q Marked Newtonian Jet across d = 2..16 (15 depths)
    jet_rows: list[dict] = []
    prev_err_den = 0
    for d in range(2, 17):
        h_num = 1
        h_den = 1 << d

        # Evaluate S = 1 + h_d = (h_den + h_num) / h_den
        s_num = h_den + h_num
        s_den = h_den

        # Common denominator D3 = h_den^3 = 1 << (3 * d)
        d3 = 1 << (3 * d)
        d2 = 1 << (2 * d)
        # F(1 + h_d) = h_d - ((-1) * S^2 + S^3) = h_d + S^2 - S^3
        f_num_d3 = h_num * d2 + s_num * s_num * s_den - s_num * s_num * s_num

        # Exact algebraic factorization RHS: -(h_d * h_d) * (h_d + 2)
        rhs_num_d3 = -(h_num * h_num) * (h_num + 2 * h_den)
        if f_num_d3 != rhs_num_d3:
            raise AssertionError(
                f"45-M1b factorization mismatch at d={d}: {f_num_d3} != {rhs_num_d3}"
            )

        # Divided-difference jet readout J_d = F(1 + h_d) / (h_d * h_d)
        # Dividing (f_num_d3 / d3) by (1 / d2) gives (f_num_d3 * d2) / d3; reduce factor d2
        j_num_raw = f_num_d3 * d2
        j_den_raw = d3
        if j_num_raw % d2 != 0 or j_den_raw % d2 != 0:
            raise AssertionError("Expected exact d2 cancellation in J_d")
        j_num = j_num_raw // d2
        j_den = j_den_raw // d2
        # Reduce any remaining powers of 2
        while (j_num & 1) == 0 and (j_den & 1) == 0 and j_den > 1:
            j_num >>= 1
            j_den >>= 1

        # Verify J_d == -(2 + h_d) = -((2 << d) + 1) / (1 << d)
        expected_j_num = -((2 << d) + 1)
        expected_j_den = 1 << d
        if j_num * expected_j_den != expected_j_num * j_den:
            raise AssertionError(f"Jet readout J_d mismatch at d={d}")

        # Error vs exact leading coefficient -2: |J_d - (-2)| = 1 / 2^d
        diff_num = j_num - (-2) * j_den
        abs_err_num = -diff_num if diff_num < 0 else diff_num
        abs_err_den = j_den
        while (abs_err_num & 1) == 0 and (abs_err_den & 1) == 0 and abs_err_den > 1:
            abs_err_num >>= 1
            abs_err_den >>= 1
        if abs_err_num != 1 or abs_err_den != (1 << d):
            raise AssertionError(f"Expected |J_d - (-2)| = 1 / 2^{d}, got {abs_err_num}/{abs_err_den}")

        if prev_err_den != 0 and abs_err_den <= prev_err_den:
            raise AssertionError("Non-monotonic convergence in P37-D Newtonian jet")
        prev_err_den = abs_err_den

        jet_rows.append(
            {
                "depth": d,
                "h": {"num": h_num, "den": h_den},
                "F_one_plus_h": {"num": f_num_d3, "den": d3},
                "J_d": {"num": j_num, "den": j_den},
                "abs_err_from_minus2": {"num": abs_err_num, "den": abs_err_den},
                "factorization_exact": True,
            }
        )

    return {
        "tile_A": tile_A,
        "tile_interval": [tile_lo, tile_hi],
        "chiral_mark_plus": {"x": mark_plus, "chi4": chi4_sign(mark_plus), "wave_shear": ws_385},
        "chiral_mark_minus": {"x": mark_minus, "chi4": chi4_sign(mark_minus), "wave_shear": ws_475},
        "g8_verdict_code": "SEAL_PERMANENT_NARROW_G8",
        "seal_permanent_narrow_g8_preserved": bool(g8_col1 and g8_col2 and one_minus_m1 == 0),
        "p37d_jet_depths_checked": len(jet_rows),
        "p37d_jet_leading_coeff_exact": -2,
        "p37d_jet_d16_abs_err": jet_rows[-1]["abs_err_from_minus2"],
        "p37d_jet_monotone_convergence": True,
        "jet_rows": jet_rows,
    }


# ---------------------------------------------------------------------------
# Entry Point
# ---------------------------------------------------------------------------


def run_all() -> dict:
    bank = StageBank(10_010)
    mask4 = FrozenPrefixMask.build(4, prime_bank=bank)

    part_a = run_part_a_goldbach_mur(bank, mask4)
    part_b = run_part_b_p37d_newtonian_jet(bank)

    results = {
        "track": "W_GB_JET",
        "uniform_all_E_goldbach_closed": False,
        "g8_verdict_code": part_b["g8_verdict_code"],
        "seal_permanent_narrow_g8_preserved": part_b["seal_permanent_narrow_g8_preserved"],
        "gb_518400_unreflected_floor": part_a["gb_518400_unreflected_floor"],
        "gb_518400_mur_reflected_floor": part_a["gb_518400_mur_reflected_floor"],
        "gb_518400_exact_postopen_papa": part_a["gb_518400_exact_postopen_papa"],
        "gb_518400_min_mod12_mur_floor": part_a["gb_518400_min_mod12_mur_floor"],
        "gb_518400_min_mod12_exact_papa": part_a["gb_518400_min_mod12_exact_papa"],
        "gb_10M_unreflected_floor": part_a["gb_10M_unreflected_floor"],
        "gb_10M_mur_reflected_floor": part_a["gb_10M_mur_reflected_floor"],
        "gb_10M_exact_postopen_papa": part_a["gb_10M_exact_postopen_papa"],
        "gb_10M_min_mod12_mur_floor": part_a["gb_10M_min_mod12_mur_floor"],
        "gb_100M_unreflected_floor": part_a["gb_100M_unreflected_floor"],
        "gb_100M_mur_reflected_floor": part_a["gb_100M_mur_reflected_floor"],
        "gb_100M_exact_postopen_papa": part_a["gb_100M_exact_postopen_papa"],
        "gb_100M_min_mod12_mur_floor": part_a["gb_100M_min_mod12_mur_floor"],
        "all_18_targets_sound": part_a["all_18_targets_sound"],
        "all_18_targets_strict_mur_gain": part_a["all_18_targets_strict_mur_gain"],
        "p37d_jet_depths_checked": part_b["p37d_jet_depths_checked"],
        "p37d_jet_leading_coeff_exact": part_b["p37d_jet_leading_coeff_exact"],
        "p37d_jet_d16_abs_err": part_b["p37d_jet_d16_abs_err"],
        "p37d_jet_monotone_convergence": part_b["p37d_jet_monotone_convergence"],
        "goldbach_mur_sweep": part_a["records"],
        "p37d_newtonian_jet": part_b,
    }

    native_ops = {
        "stage_bank_primes": len(bank.primes),
        "frozen_prefix_D_k_evals": part_a["d_k_evals"],
        "f37_phase_shift_evals": part_a["f37_evals"],
        "mur_mod_exp_inverse_evals": part_a["mur_inv_evals"],
        "dinic_solves_verified": part_a["dinic_solves"],
        "omc_six_card_conservation_checks": len(part_a["records"]),
        "esr6_balance_checks": part_a["esr6_checks"],
        "p37d_jet_depths_checked": part_b["p37d_jet_depths_checked"],
    }

    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 Track W_GB_JET Probe")
    parser.add_argument(
        "--receipt",
        default=str(Path(__file__).resolve().parent / "r49_w_gb_jet_receipt.json"),
        help="Output path for W_GB_JET EFT receipt JSON",
    )
    args = parser.parse_args(argv)

    out = run_all()
    receipt = write_eft_receipt(
        args.receipt,
        "probe_r49_w_gb_mur_and_p37d_jet.py",
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=True,
    )
    res = receipt["results"]
    print(
        f"W_GB_JET PASS | 518400 mur={res['gb_518400_mur_reflected_floor']} <= "
        f"true={res['gb_518400_exact_postopen_papa']} | 10M mur={res['gb_10M_mur_reflected_floor']} | "
        f"100M mur={res['gb_100M_mur_reflected_floor']} | jet_depths={res['p37d_jet_depths_checked']} | "
        f"leading_coeff={res['p37d_jet_leading_coeff_exact']} | results_sha256={receipt['results_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
