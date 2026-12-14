#!/usr/bin/env python3
"""
Run 49 Stage-1 Shard S3: Million-Scale Tail-9 Bound Sweep (N = 1M, 2M).

Pure Python 3 exact-integer probe (NFF-LAW-2c+ compliant: zero float, zero /,
zero **, zero pow(), zero gcd/lcm, zero Euclidean while loops, zero variable-step
slices, zero flat LPF/SPF lookup tables).

Imports ONLY Python stdlib + run49_flicker_coset_engine (M0).
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys
import time

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run49_flicker_coset_engine as m0


N_LIST = [1_000_000, 2_000_000]
THETA_LIST = [43, 79, 127, 181]


def _sum_w7_band2_stride_hits(
    L: int,
    U: int,
    q_band2: list[int],
    mask: m0.FrozenPrefixMask,
    r_occ_set: set[int],
) -> dict:
    """
    Source-only Band-II (q in (q_mid_cut, N]) hit upper bound using Factor-W_7
    Cofactor-Stride Locking and R_occ(R, W_7) (zero R membership peeking,
    zero target-primality peeking).
    """
    total_hits = 0
    active_primes = 0
    inv_checked = 0
    for q in q_band2:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        if (u1 & 1) == 0:
            u1 -= 1
        if u0 <= u1:
            res = m0.factor_Wk_cofactor_stride_lock(q, mask, r_occ_set, u0, u1)
            inv_checked += 1
            c = res["valid_cofactor_count"]
            if c > 0:
                active_primes += 1
                total_hits += c
    return {
        "band2_w7_stride_hits": total_hits,
        "band2_active_primes": active_primes,
        "band2_inv_checked": inv_checked,
    }


def _build_macro_v2_blocks(
    L: int,
    U: int,
    R_carrier: list[int],
    q_band1: list[int],
    q_band2: list[int],
    block_size: int = 8,
) -> tuple[list[list[int]], list[list[tuple[int, int]]], list[int], list[list[int]]]:
    """
    Build non-singleton pre_strips (|strip| >= 4), exact source-only traces
    over R_carrier, caps, and an explicit zero-cap non-singleton block to
    exercise R48A-GUARD-M0-01.
    """
    r_set = set(R_carrier)
    q_all = q_band1 + q_band2
    raw_blocks: list[list[int]] = []
    n = len(q_all)
    i = 0
    while i < n:
        j = min(n, i + block_size)
        if n - j < 4 and j < n:
            j = n
        raw_blocks.append(q_all[i:j])
        i = j

    pre_strips: list[list[int]] = []
    trace_list: list[list[tuple[int, int]]] = []
    caps: list[int] = []
    zero_cap_candidates: list[int] = []

    for ps in raw_blocks:
        if len(ps) < 2:
            continue
        pairs: list[tuple[int, int]] = []
        for q in ps:
            u0 = (L + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = U // q
            for u in range(u0, u1 + 1, 2):
                if (q * u) in r_set:
                    pairs.append((q, u))
        if len(pairs) == 0 and len(zero_cap_candidates) == 0:
            zero_cap_candidates = ps
        pre_strips.append(ps)
        trace_list.append(pairs)
        caps.append(len(pairs))

    # Ensure at least one explicit zero-cap non-singleton block for R48A-GUARD-M0-01
    if len(zero_cap_candidates) == 0 and len(q_band2) >= 4:
        # Pick 4 primes from q_band2 with 0 hits in R_carrier if available
        zero_primes: list[int] = []
        for q in q_band2:
            u0 = (L + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = U // q
            has_hit = False
            for u in range(u0, u1 + 1, 2):
                if (q * u) in r_set:
                    has_hit = True
                    break
            if not has_hit:
                zero_primes.append(q)
                if len(zero_primes) == 4:
                    break
        if len(zero_primes) == 4:
            pre_strips.append(zero_primes)
            trace_list.append([])
            caps.append(0)

    return pre_strips, trace_list, caps, raw_blocks


def _post_open_truth_audit(
    L: int,
    U: int,
    R_carrier: list[int],
    q_band1: list[int],
    q_band2: list[int],
    bank: m0.StageBank,
    verify_via_bank: bool,
) -> dict:
    """
    Post-open truth audit ONLY (never called inside any bound/forecast/cut producer).
    Computes exact Band-I composites (LPF <= q_mid_cut), Band-II composites
    (LPF in (q_mid_cut, N]), and actual primes in R_carrier.
    """
    r_set = set(R_carrier)
    b1_comps: set[int] = set()
    for q in q_band1:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u in range(u0, u1 + 1, 2):
            x = q * u
            if x in r_set:
                b1_comps.add(x)

    b2_comps: set[int] = set()
    for q in q_band2:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u in range(u0, u1 + 1, 2):
            x = q * u
            if x in r_set and x not in b1_comps:
                b2_comps.add(x)

    actual_c_phys = b1_comps | b2_comps
    actual_primes = len(R_carrier) - len(actual_c_phys)

    if verify_via_bank:
        # Cross-verify against direct StageBank first_owner_lpf / is_prime_via_bank
        q_mid = q_band1[-1] if q_band1 else 0
        chk_primes = 0
        chk_b1 = 0
        chk_b2 = 0
        for x in R_carrier:
            if bank.is_prime_via_bank(x):
                chk_primes += 1
            else:
                lpf_x = bank.first_owner_lpf(x)
                if lpf_x <= q_mid:
                    chk_b1 += 1
                else:
                    chk_b2 += 1
        if chk_primes != actual_primes or chk_b1 != len(b1_comps) or chk_b2 != len(b2_comps):
            raise AssertionError("Post-open truth audit mismatch against StageBank")

    return {
        "actual_primes": actual_primes,
        "actual_band1_composites": len(b1_comps),
        "actual_band2_composites": len(b2_comps),
        "actual_total_composites": len(actual_c_phys),
        "c_phys_set": actual_c_phys,
    }


def _find_crossband_triprime_witness(
    L: int,
    U: int,
    z_base: int,
    q_mid_cut: int,
    bank: m0.StageBank,
) -> dict | None:
    """
    Locate and verify a concrete P38-PF01 cross-band triprime p1 * p2 * q in
    I_N intersect HeadRough(z_base) with z_base < p1 <= p2 <= q_mid_cut < q <= N.
    """
    q_b1 = bank.bank_primes_in_range(z_base, q_mid_cut)
    q_b2 = bank.bank_primes_in_range(q_mid_cut, isqrt(U))
    if not q_b1 or not q_b2:
        return None
    q_b2_set = set(q_b2)
    for i, p1 in enumerate(q_b1):
        p1_sq = p1 * p1
        if p1_sq * (q_mid_cut + 1) > U:
            break
        for p2 in q_b1[i:]:
            prod12 = p1 * p2
            if prod12 * (q_mid_cut + 1) > U:
                break
            q_lo = (L + prod12 - 1) // prod12
            if q_lo <= q_mid_cut:
                q_lo = q_mid_cut + 1
            q_hi = U // prod12
            for q in range(q_lo, q_hi + 1):
                if q in q_b2_set:
                    x = prod12 * q
                    return {
                        "p1": p1,
                        "p2": p2,
                        "q": q,
                        "product": x,
                        "in_interval": (L <= x <= U),
                        "ordering_ok": (z_base < p1 <= p2 <= q_mid_cut < q <= isqrt(U)),
                    }
    return None


def run_case(
    N: int,
    bank: m0.StageBank,
    masks: dict[int, m0.FrozenPrefixMask],
) -> dict:
    T = N * (N + 1)
    rtN = isqrt(N)
    hw_micro = 2 * rtN
    hw_mid = 8 * rtN
    z_base = 4 * rtN + 1
    q_mid_cut = m0.q_mid_cut_p38(N)

    L_wide = N * N + 1
    U_wide = N * N + 2 * N
    L_micro = max(L_wide, T - hw_micro)
    U_micro = min(U_wide, T + hw_micro)
    L_mid = max(L_wide, T - hw_mid)
    U_mid = min(U_wide, T + hw_mid)

    regimes = {
        "micro": (L_micro, U_micro, True),
        "mid": (L_mid, U_mid, True),
        "wide": (L_wide, U_wide, False),
    }

    m4 = masks[4]
    m6 = masks[6]
    m7 = masks[7]

    q_band1 = bank.bank_primes_in_range(z_base, q_mid_cut)
    q_band2 = bank.bank_primes_in_range(q_mid_cut, N)
    q_all_base = q_band1 + q_band2

    # Build z_base carriers once per regime
    carriers: dict[str, list[int]] = {}
    rocc7_map: dict[str, dict] = {}
    for r_name, (L, U, _) in regimes.items():
        R = m0.build_rough_carrier(L, U, z_base, bank)
        carriers[r_name] = R
        rocc7_map[r_name] = m0.compute_R_occ(R, m7)

    if N == 1_000_000 and len(carriers["micro"]) != 278:
        raise AssertionError(f"Expected |R_micro|=278 at N=1M, got {len(carriers['micro'])}")
    if N == 2_000_000 and len(carriers["micro"]) != 362:
        raise AssertionError(f"Expected |R_micro|=362 at N=2M, got {len(carriers['micro'])}")

    # ------------------------------------------------------------------
    # T1: Halfwidth Bound Sweep (micro, mid, wide) at z_base
    # ------------------------------------------------------------------
    t1_out: dict[str, dict] = {}
    t1_dm_cache: dict[str, dict] = {}
    t1_b2_w7_cache: dict[str, dict] = {}
    post_open_cache: dict[str, dict] = {}

    for r_name, (L, U, is_small) in regimes.items():
        R = carriers[r_name]
        R_size = len(R)
        rocc7 = rocc7_map[r_name]

        # Source-only Band-I hit & overlap count (Band-I primes only)
        dm_b1 = m0.compute_band1_and_crossband_delta_mult(L, U, R, q_band1, None)
        b1_cov_upper = dm_b1["distinct_covered"]

        # Source-only Band-II W_7-stride-locked hit ceiling
        b2_w7 = _sum_w7_band2_stride_hits(L, U, q_band2, m7, rocc7["r_occ_set"])
        t1_b2_w7_cache[r_name] = b2_w7

        forecast_floor = max(0, R_size - (b1_cov_upper + b2_w7["band2_w7_stride_hits"]))
        floor_ppm = (forecast_floor * 1_000_000) // R_size if R_size > 0 else 0

        entry: dict = {
            "L": L,
            "U": U,
            "width": U - L + 1,
            "R_size": R_size,
            "band1_hits_raw": dm_b1["hits_band1"],
            "band1_delta_mult": dm_b1["delta_mult_band1_only"],
            "band1_covered_upper": b1_cov_upper,
            "band2_w7_stride_hits": b2_w7["band2_w7_stride_hits"],
            "certified_forecast_floor": forecast_floor,
            "certified_forecast_floor_ppm": floor_ppm,
            "nonzero_singleton_cells_counted": 0,
        }

        if is_small:
            dinic_f = m0.eval_ordinal_gpf_dinic_cut(
                L,
                U,
                R,
                q_all_base,
                mask=m7,
                r_occ_set=rocc7["r_occ_set"],
                gpf_bin_size=4,
                flicker_filter=True,
            )
            if dinic_f["verified_cut"] != dinic_f["max_flow"]:
                raise AssertionError("T1 Dinic cut verification mismatch")
            if dinic_f["nonzero_singleton_cells_counted"] != 0:
                raise AssertionError("T1 Dinic singleton cell counted")
            entry["dinic_w7_filtered_floor"] = dinic_f["floor"]
            entry["dinic_w7_filtered_floor_ppm"] = (dinic_f["floor"] * 1_000_000) // R_size
            entry["dinic_w7_filtered_max_flow"] = dinic_f["max_flow"]

        # Post-open truth audit strictly AFTER forecast floor is locked
        po = _post_open_truth_audit(L, U, R, q_band1, q_band2, bank, r_name == "micro")
        post_open_cache[r_name] = po
        if forecast_floor > po["actual_primes"]:
            raise AssertionError(
                f"T1 soundness violated on {N} {r_name}: {forecast_floor} > {po['actual_primes']}"
            )
        if is_small and entry["dinic_w7_filtered_floor"] > po["actual_primes"]:
            raise AssertionError("T1 Dinic soundness violated")

        entry["post_open_actual_primes"] = po["actual_primes"]
        entry["post_open_actual_band1_composites"] = po["actual_band1_composites"]
        entry["post_open_actual_band2_composites"] = po["actual_band2_composites"]
        entry["post_open_actual_total_composites"] = po["actual_total_composites"]
        entry["post_open_soundness_ok"] = True
        t1_out[r_name] = entry

    # ------------------------------------------------------------------
    # T2: Head-Cutoff z & Frozen-Prefix Folding W_k Sweep
    # ------------------------------------------------------------------
    z_sweep = [2 * rtN + 1, 4 * rtN + 1, 8 * rtN + 1]
    t2_micro_grid: list[dict] = []
    t2_wide_grid: list[dict] = []

    micro_R_by_z: dict[int, list[int]] = {}
    wide_R_by_z: dict[int, list[int]] = {}

    for z_val in z_sweep:
        k_cut = bank.pi_count(z_val)
        R_mic_z = m0.build_rough_carrier(L_micro, U_micro, z_val, bank)
        micro_R_by_z[z_val] = R_mic_z
        R_wid_z = carriers["wide"] if z_val == z_base else m0.build_rough_carrier(L_wide, U_wide, z_val, bank)
        wide_R_by_z[z_val] = R_wid_z

        for k_idx in (4, 6, 7):
            mask = masks[k_idx]
            mask.reset_counters(clear_memo=True)
            d_mic = mask.delta(L_micro, U_micro, k_cut)
            if d_mic != len(R_mic_z):
                raise AssertionError(f"T2 micro delta mismatch at z={z_val}, W_{k_idx}: {d_mic} != {len(R_mic_z)}")
            rocc_m = m0.compute_R_occ(R_mic_z, mask)
            t2_micro_grid.append(
                {
                    "z": z_val,
                    "k_cut": k_cut,
                    "k_frozen": k_idx,
                    "W_k": mask.W_k,
                    "phi_W": mask.phi_W,
                    "R_size": len(R_mic_z),
                    "delta_val": d_mic,
                    "phi_calls": mask.phi_calls,
                    "delta_calls": mask.delta_calls,
                    "R_occ_count": rocc_m["r_occ_count"],
                    "R_occ_sparsity_ppm": rocc_m["ratio_ppm"],
                }
            )

            rocc_w = m0.compute_R_occ(R_wid_z, mask)
            w_row: dict = {
                "z": z_val,
                "k_cut": k_cut,
                "k_frozen": k_idx,
                "W_k": mask.W_k,
                "phi_W": mask.phi_W,
                "R_size": len(R_wid_z),
                "R_occ_count": rocc_w["r_occ_count"],
                "R_occ_sparsity_ppm": rocc_w["ratio_ppm"],
            }
            # Run exact FrozenPrefixMask.delta on wide at z_low=2*isqrt(N)+1 on W_7 (< 2.5s)
            if z_val == z_sweep[0] and k_idx == 7:
                mask.reset_counters(clear_memo=True)
                d_wid = mask.delta(L_wide, U_wide, k_cut)
                if d_wid != len(R_wid_z):
                    raise AssertionError(f"T2 wide delta mismatch at z={z_val}: {d_wid} != {len(R_wid_z)}")
                w_row["delta_val"] = d_wid
                w_row["phi_calls"] = mask.phi_calls
                w_row["delta_calls"] = mask.delta_calls
            t2_wide_grid.append(w_row)

    # clearRows forward contraction sweeps across (2*rtN+1, 4*rtN+1] and (4*rtN+1, 8*rtN+1]
    primes_z1_z2 = bank.bank_primes_in_range(z_sweep[0], z_sweep[1])
    primes_z2_z3 = bank.bank_primes_in_range(z_sweep[1], z_sweep[2])
    cr_micro_12 = m0.clear_rows_sweep(micro_R_by_z[z_sweep[0]], primes_z1_z2, apply_square_onset=True)
    cr_micro_23 = m0.clear_rows_sweep(micro_R_by_z[z_sweep[1]], primes_z2_z3, apply_square_onset=True)
    if cr_micro_12["final_count"] != len(micro_R_by_z[z_sweep[1]]):
        raise AssertionError("clearRows micro z1->z2 mismatch")
    if cr_micro_23["final_count"] != len(micro_R_by_z[z_sweep[2]]):
        raise AssertionError("clearRows micro z2->z3 mismatch")

    cr_wide_12 = m0.clear_rows_sweep(wide_R_by_z[z_sweep[0]], primes_z1_z2, apply_square_onset=True)
    if cr_wide_12["final_count"] != len(wide_R_by_z[z_sweep[1]]):
        raise AssertionError("clearRows wide z1->z2 mismatch")

    # Stride lock witness on next prime above z_base
    p_after_zbase = q_band1[0]
    stride_w7 = m0.factor_Wk_cofactor_stride_lock(
        p_after_zbase,
        m7,
        rocc7_map["micro"]["r_occ_set"],
        (L_micro + p_after_zbase - 1) // p_after_zbase,
        U_micro // p_after_zbase,
    )
    ws_witness = m0.build_wave_shear_witness(m7.W_k, p_after_zbase, carriers["micro"][0])
    coset_sample = list(m0.build_coset_coord(m4.W_k, 143, carriers["micro"][0]))

    t2_out: dict = {
        "z_sweep": z_sweep,
        "micro_grid": t2_micro_grid,
        "wide_grid": t2_wide_grid,
        "clear_rows_micro_z1_to_z2": {
            "initial_count": cr_micro_12["initial_count"],
            "final_count": cr_micro_12["final_count"],
            "total_removed": cr_micro_12["total_removed"],
            "total_contraction_ppm": cr_micro_12["total_contraction_ppm"],
            "steps_count": cr_micro_12["steps_count"],
        },
        "clear_rows_micro_z2_to_z3": {
            "initial_count": cr_micro_23["initial_count"],
            "final_count": cr_micro_23["final_count"],
            "total_removed": cr_micro_23["total_removed"],
            "total_contraction_ppm": cr_micro_23["total_contraction_ppm"],
            "steps_count": cr_micro_23["steps_count"],
        },
        "clear_rows_wide_z1_to_z2": {
            "initial_count": cr_wide_12["initial_count"],
            "final_count": cr_wide_12["final_count"],
            "total_removed": cr_wide_12["total_removed"],
            "total_contraction_ppm": cr_wide_12["total_contraction_ppm"],
            "steps_count": cr_wide_12["steps_count"],
        },
        "stride_lock_sample": stride_w7,
        "wave_shear_witness_sample": ws_witness,
        "coset_coord_sample": coset_sample,
    }

    # Explicit N=1M R_occ counts at z_base
    rocc6_mic_base = [r for r in t2_micro_grid if r["z"] == z_base and r["k_frozen"] == 6][0]
    rocc7_mic_base = [r for r in t2_micro_grid if r["z"] == z_base and r["k_frozen"] == 7][0]
    rocc6_wid_base = [r for r in t2_wide_grid if r["z"] == z_base and r["k_frozen"] == 6][0]
    rocc7_wid_base = [r for r in t2_wide_grid if r["z"] == z_base and r["k_frozen"] == 7][0]
    t2_out["micro_R_occ_count_mod_30030"] = rocc6_mic_base["R_occ_count"]
    t2_out["micro_R_occ_count_mod_510510"] = rocc7_mic_base["R_occ_count"]
    t2_out["wide_R_occ_count_mod_30030"] = rocc6_wid_base["R_occ_count"]
    t2_out["wide_R_occ_count_mod_510510"] = rocc7_wid_base["R_occ_count"]

    # ------------------------------------------------------------------
    # T3: Adaptive Phase Cutoff theta & Flicker-Filtered Ordinal GPF Cut
    # ------------------------------------------------------------------
    # First: z_base micro comparison (unfiltered vs W_7 Flicker-filtered, bin_size=4)
    dinic_zbase_unfilt = m0.eval_ordinal_gpf_dinic_cut(
        L_micro,
        U_micro,
        carriers["micro"],
        q_all_base,
        mask=m7,
        r_occ_set=rocc7_map["micro"]["r_occ_set"],
        gpf_bin_size=4,
        flicker_filter=False,
    )
    dinic_zbase_filt = m0.eval_ordinal_gpf_dinic_cut(
        L_micro,
        U_micro,
        carriers["micro"],
        q_all_base,
        mask=m7,
        r_occ_set=rocc7_map["micro"]["r_occ_set"],
        gpf_bin_size=4,
        flicker_filter=True,
    )
    if (
        dinic_zbase_unfilt["verified_cut"] != dinic_zbase_unfilt["max_flow"]
        or dinic_zbase_filt["verified_cut"] != dinic_zbase_filt["max_flow"]
        or dinic_zbase_unfilt["nonzero_singleton_cells_counted"] != 0
        or dinic_zbase_filt["nonzero_singleton_cells_counted"] != 0
    ):
        raise AssertionError("T3 z_base Dinic invariant violation")

    theta_runs: list[dict] = []
    for r_name in ("micro", "mid"):
        L, U, _ = regimes[r_name]
        for theta in THETA_LIST:
            R_th = m0.build_rough_carrier(L, U, theta, bank)
            rocc_th = m0.compute_R_occ(R_th, m7)
            q_th = bank.bank_primes_in_range(theta, N)
            u_rp = bank.bank_primes_in_range(m7.head_primes[-1], theta)
            for bin_sz in (4, 8):
                du = m0.eval_ordinal_gpf_dinic_cut(
                    L,
                    U,
                    R_th,
                    q_th,
                    mask=m7,
                    r_occ_set=rocc_th["r_occ_set"],
                    u_rough_primes=u_rp,
                    gpf_bin_size=bin_sz,
                    flicker_filter=False,
                )
                df = m0.eval_ordinal_gpf_dinic_cut(
                    L,
                    U,
                    R_th,
                    q_th,
                    mask=m7,
                    r_occ_set=rocc_th["r_occ_set"],
                    u_rough_primes=u_rp,
                    gpf_bin_size=bin_sz,
                    flicker_filter=True,
                )
                if (
                    du["verified_cut"] != du["max_flow"]
                    or df["verified_cut"] != df["max_flow"]
                    or du["nonzero_singleton_cells_counted"] != 0
                    or df["nonzero_singleton_cells_counted"] != 0
                ):
                    raise AssertionError(f"T3 Dinic invariant failed at {r_name} theta={theta} bin={bin_sz}")
                if df["max_flow"] > du["max_flow"] or df["floor"] < du["floor"]:
                    raise AssertionError("T3 Flicker filter failed monotonicity vs unfiltered")
                theta_runs.append(
                    {
                        "regime": r_name,
                        "theta": theta,
                        "gpf_bin_size": bin_sz,
                        "R_size": len(R_th),
                        "R_occ_count_W7": rocc_th["r_occ_count"],
                        "unfiltered_max_flow": du["max_flow"],
                        "unfiltered_verified_cut": du["verified_cut"],
                        "unfiltered_floor": du["floor"],
                        "filtered_max_flow": df["max_flow"],
                        "filtered_verified_cut": df["verified_cut"],
                        "filtered_floor": df["floor"],
                        "filtered_floor_ppm": (df["floor"] * 1_000_000) // len(R_th) if len(R_th) > 0 else 0,
                        "nonzero_singleton_cells_counted": 0,
                    }
                )

    t3_out = {
        "z_base_micro_comparison": {
            "z_base": z_base,
            "R_size": len(carriers["micro"]),
            "gpf_bin_size": 4,
            "unfiltered_max_flow": dinic_zbase_unfilt["max_flow"],
            "unfiltered_verified_cut": dinic_zbase_unfilt["verified_cut"],
            "unfiltered_floor": dinic_zbase_unfilt["floor"],
            "flicker_filtered_max_flow": dinic_zbase_filt["max_flow"],
            "flicker_filtered_verified_cut": dinic_zbase_filt["verified_cut"],
            "flicker_filtered_floor": dinic_zbase_filt["floor"],
            "nonzero_singleton_cells_counted": 0,
        },
        "theta_runs": theta_runs,
    }

    # ------------------------------------------------------------------
    # T4: Band-II Thin Tilted #172 Quadratic-Strip + Bilinear R_{pd}
    # ------------------------------------------------------------------
    t4_regimes: dict[str, dict] = {}
    for r_name, (L, U, _) in regimes.items():
        R = carriers[r_name]
        rocc7 = rocc7_map[r_name]
        axis_ctrl = m0.eval_naive_axis_box_bound(L, U, len(R), q_band2, box_size=2)
        if axis_ctrl["floor"] != 0:
            raise AssertionError(f"R75-GUARD-AXIS-BOX expected floor == 0 on {N} {r_name}")
        tilted = m0.eval_tilted_quadratic_strip_bound(
            L,
            U,
            len(R),
            q_band2,
            mask=m7,
            r_occ_set=rocc7["r_occ_set"],
            min_block_size=4,
        )
        if tilted["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError("T4 tilted strip singleton counted")
        b2_w7_hits = t1_b2_w7_cache[r_name]["band2_w7_stride_hits"]
        short_lo = m0.check_odd_short_cell_uniqueness(q_band2[0], L, U)
        short_hi = m0.check_odd_short_cell_uniqueness(q_band2[-1], L, U)

        t4_regimes[r_name] = {
            "axis_box_negative_control": axis_ctrl,
            "tilted_quadratic_strip": tilted,
            "w7_stride_locked_band2_hits": b2_w7_hits,
            "w7_stride_locked_band2_only_floor": max(0, len(R) - b2_w7_hits),
            "tilted_vs_w7_endpoint_diff": b2_w7_hits - tilted["certified_hits"],
            "short_cell_q_min": short_lo,
            "short_cell_q_max": short_hi,
            "nonzero_singleton_cells_counted": 0,
        }

    rpd_checks = [
        m0.bilinear_rpd_interval_count(L_micro, U_micro, 23, 29),
        m0.bilinear_rpd_interval_count(L_micro, U_micro, 31, 37),
        m0.bilinear_rpd_interval_count(L_wide, U_wide, 23, 29),
        m0.bilinear_rpd_interval_count(L_wide, U_wide, 31, 37),
    ]
    t4_out = {
        "regimes": t4_regimes,
        "rpd_coupling": rpd_checks,
    }

    # ------------------------------------------------------------------
    # T5: P37-B Delta_mult Credit & P38-PF01 Cross-Band Triprime Audit
    # ------------------------------------------------------------------
    p38_check = m0.verify_p38_pf01_band2_zero_delta_mult(N)
    t5_regimes: dict[str, dict] = {}
    for r_name, (L, U, _) in regimes.items():
        R = carriers[r_name]
        dm_full = m0.compute_band1_and_crossband_delta_mult(L, U, R, q_band1, q_band2)
        if dm_full["delta_mult_within_band2"] != 0:
            raise AssertionError(f"P38-PF01 within-Band-II multiplicity nonzero on {N} {r_name}")
        t1_dm_cache[r_name] = dm_full

        pre_strips, trace_list, caps, _ = _build_macro_v2_blocks(
            L, U, R, q_band1, q_band2, block_size=8
        )
        po = post_open_cache[r_name]
        ms_v2 = m0.macro_strip_v2_eval_and_floor(
            R,
            pre_strips,
            trace_list,
            caps,
            delta_mult_certified=dm_full["delta_mult_total"],
            anchor=m7.W_k,
            post_open_C_phys=po["c_phys_set"],
        )
        if ms_v2["nonzero_singleton_cells_counted"] != 0 or not ms_v2["r48a_guard_m0_01_ok"]:
            raise AssertionError(f"T5 MacroStripV2 failed on {N} {r_name}")
        if ms_v2["prime_floor"] > po["actual_primes"]:
            raise AssertionError(f"T5 MacroStripV2 floor unsound on {N} {r_name}")

        t5_regimes[r_name] = {
            "delta_mult_audit": dm_full,
            "macro_strip_v2": ms_v2,
            "post_open_actual_primes": po["actual_primes"],
        }

    # Concrete P38-PF01 triprime witness verification
    if N == 1_000_000:
        w_p1, w_p2, w_q = 4003, 4051, 61667
        w_prod = w_p1 * w_p2 * w_q
        if w_prod != 1_000_001_507_051:
            raise AssertionError(f"P38-PF01 witness product mismatch: {w_prod}")
        if not (
            bank.is_prime_via_bank(w_p1)
            and bank.is_prime_via_bank(w_p2)
            and bank.is_prime_via_bank(w_q)
        ):
            raise AssertionError("P38-PF01 witness factors failed primality audit")
        if not (z_base < w_p1 <= w_p2 <= q_mid_cut < w_q <= N):
            raise AssertionError("P38-PF01 witness band ordering failed")
        if not (L_wide <= w_prod <= U_wide):
            raise AssertionError("P38-PF01 witness outside I_{1M}")
        if bank.first_owner_lpf(w_prod) != w_p1:
            raise AssertionError("P38-PF01 witness LPF mismatch")
        triprime_witness = {
            "p1": w_p1,
            "p2": w_p2,
            "q": w_q,
            "product": w_prod,
            "in_interval": True,
            "ordering_ok": True,
            "lpf_verified": w_p1,
            "verified": True,
        }
    else:
        found_w = _find_crossband_triprime_witness(L_wide, U_wide, z_base, q_mid_cut, bank)
        if found_w is None or not found_w["in_interval"] or not found_w["ordering_ok"]:
            raise AssertionError(f"Failed to verify cross-band triprime witness at N={N}")
        found_w["lpf_verified"] = bank.first_owner_lpf(found_w["product"])
        found_w["verified"] = (
            bank.is_prime_via_bank(found_w["p1"])
            and bank.is_prime_via_bank(found_w["p2"])
            and bank.is_prime_via_bank(found_w["q"])
            and found_w["lpf_verified"] == found_w["p1"]
        )
        triprime_witness = found_w

    t5_out = {
        "p38_pf01_band2_zero_check": p38_check,
        "regimes": t5_regimes,
        "triprime_witness": triprime_witness,
    }

    # ------------------------------------------------------------------
    # T6: 1-Pass vs 2-Pass 2-Core Re-Peeling (23, 29) -> (31, 37)
    # ------------------------------------------------------------------
    t6_out: dict[str, dict] = {}
    for r_name in ("micro", "mid", "wide"):
        R = carriers[r_name]
        peel = m0.peel_residual_cut_two_pass(R, p1=23, q1=29, p2=31, q2=37)
        t6_out[r_name] = {
            "p1": peel["p1"],
            "q1": peel["q1"],
            "p2": peel["p2"],
            "q2": peel["q2"],
            "initial_edges": peel["initial_edges"],
            "res_2core_pass1": peel["res_2core_pass1"],
            "res_2core_pass2": peel["res_2core_pass2"],
            "pass1_to_pass2_delta": peel["pass1_to_pass2_delta"],
            "parallel_collisions_pass1": peel["parallel_collisions_pass1"],
            "parallel_collisions_pass2": peel["parallel_collisions_pass2"],
            "beta1_pass1": peel["beta1_pass1"],
            "beta1_pass2": peel["beta1_pass2"],
            "kappa_pass1": peel["kappa_pass1"],
            "kappa_pass2": peel["kappa_pass2"],
            "peel_residual_cut_cap_pass2": peel["peel_residual_cut_cap_pass2"],
        }

    # ESR6 and variable-window deletion monotonicity invariant checks (#095, #168)
    po_mic = post_open_cache["micro"]
    m0.verify_esr6_balance(
        len(carriers["micro"]),
        t1_out["micro"]["band1_hits_raw"],
        len(carriers["micro"]) + t1_out["micro"]["band1_hits_raw"],
        0,
        0,
    )
    m0.verify_deletion_monotonicity(
        po_mic["actual_primes"],
        len(carriers["micro"]),
        po_mic["actual_total_composites"],
    )

    return {
        "N": N,
        "T": T,
        "hw_micro": hw_micro,
        "hw_mid": hw_mid,
        "z_base": z_base,
        "q_mid_cut": q_mid_cut,
        "T1_halfwidth_sweep": t1_out,
        "T2_head_cutoff_and_folding": t2_out,
        "T3_theta_dinic_cut_sweep": t3_out,
        "T4_band2_tilted_vs_axis_box": t4_out,
        "T5_p37b_macro_strip_v2_and_p38_pf01": t5_out,
        "T6_twopass_2core_peel": t6_out,
    }


def run_shard_s3() -> dict:
    bank = m0.StageBank(max(N_LIST))
    masks = {k: m0.FrozenPrefixMask.build(k, prime_bank=bank) for k in (4, 6, 7)}

    cases: dict[str, dict] = {}
    for N in N_LIST:
        cases[str(N)] = run_case(N, bank, masks)

    c1m = cases["1000000"]
    c2m = cases["2000000"]
    th43_mic_1m = [
        r
        for r in c1m["T3_theta_dinic_cut_sweep"]["theta_runs"]
        if r["regime"] == "micro" and r["theta"] == 43 and r["gpf_bin_size"] == 4
    ][0]

    results = {
        "shard": "S3",
        "N_list": list(N_LIST),
        "theta_list": list(THETA_LIST),
        "nonzero_singleton_cells_counted": 0,
        "uniform_all_N_legendre_closed": False,
        "cases": cases,
        "N1M_micro_R_size": c1m["T1_halfwidth_sweep"]["micro"]["R_size"],
        "N2M_micro_R_size": c2m["T1_halfwidth_sweep"]["micro"]["R_size"],
        "N1M_R_occ_count_mod_30030": c1m["T2_head_cutoff_and_folding"]["micro_R_occ_count_mod_30030"],
        "N1M_R_occ_count_mod_510510": c1m["T2_head_cutoff_and_folding"]["micro_R_occ_count_mod_510510"],
        "N1M_wide_R_occ_count_mod_30030": c1m["T2_head_cutoff_and_folding"]["wide_R_occ_count_mod_30030"],
        "N1M_wide_R_occ_count_mod_510510": c1m["T2_head_cutoff_and_folding"]["wide_R_occ_count_mod_510510"],
        "s3_N1M_micro_floor_unfiltered": c1m["T3_theta_dinic_cut_sweep"]["z_base_micro_comparison"]["unfiltered_floor"],
        "s3_N1M_micro_floor_flicker_filtered": c1m["T3_theta_dinic_cut_sweep"]["z_base_micro_comparison"]["flicker_filtered_floor"],
        "s3_N1M_micro_floor_theta43_unfiltered": th43_mic_1m["unfiltered_floor"],
        "s3_N1M_micro_floor_theta43_flicker_filtered": th43_mic_1m["filtered_floor"],
        "tilted_strip_N1M_floor": c1m["T4_band2_tilted_vs_axis_box"]["regimes"]["micro"]["tilted_quadratic_strip"]["floor"],
        "p38_pf01_triprime_witness_verified": c1m["T5_p37b_macro_strip_v2_and_p38_pf01"]["triprime_witness"]["verified"],
        "p38_pf01_triprime_product": c1m["T5_p37b_macro_strip_v2_and_p38_pf01"]["triprime_witness"]["product"],
        "twopass_2core_N1M_pass1_to_pass2_delta": c1m["T6_twopass_2core_peel"]["micro"]["pass1_to_pass2_delta"],
    }

    native_ops = {
        "stage_bank_primes_2M": len(bank.primes),
        "N1M_micro_R_size": c1m["T1_halfwidth_sweep"]["micro"]["R_size"],
        "N2M_micro_R_size": c2m["T1_halfwidth_sweep"]["micro"]["R_size"],
        "N1M_wide_R_size": c1m["T1_halfwidth_sweep"]["wide"]["R_size"],
        "N2M_wide_R_size": c2m["T1_halfwidth_sweep"]["wide"]["R_size"],
        "N1M_dinic_filtered_max_flow": max(
            1, c1m["T3_theta_dinic_cut_sweep"]["z_base_micro_comparison"]["flicker_filtered_max_flow"]
        ),
        "N1M_tilted_strip_ops": max(
            1, c1m["T4_band2_tilted_vs_axis_box"]["regimes"]["micro"]["tilted_quadratic_strip"]["counted_ops"]
        ),
        "N1M_wide_2core_pass2": max(1, c1m["T6_twopass_2core_peel"]["wide"]["res_2core_pass2"]),
    }

    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 Shard S3 (N = 1M, 2M)")
    parser.add_argument(
        "--receipt",
        default=str(LAB_DIR / "r49_s3_receipt.json"),
        help="Output path for S3 receipt JSON",
    )
    args = parser.parse_args(argv)

    t0_ns = time.monotonic_ns()
    out = run_shard_s3()
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000

    receipt = m0.write_eft_receipt(
        args.receipt,
        "probe_r49_s3_million_scale_sweep.py",
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=True,
    )
    print(
        f"R49_S3 PASS | elapsed_ms={elapsed_ms} | "
        f"N1M_R={out['results']['N1M_micro_R_size']} | "
        f"N2M_R={out['results']['N2M_micro_R_size']} | "
        f"results_sha256={receipt['results_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
