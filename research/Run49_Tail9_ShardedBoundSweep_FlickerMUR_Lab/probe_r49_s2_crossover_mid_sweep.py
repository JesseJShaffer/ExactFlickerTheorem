#!/usr/bin/env python3
"""
Run 49 Stage-1 Shard S2: Crossover & Mid-Scale Sweep (N in [100k, 112707, 262144, 518400]).

Pure Python 3 exact-integer code (NFF-LAW-2c+ compliant: zero float, /, **, pow,
gcd, lcm, Euclidean while loops, variable-step slices, flat LPF/SPF tables).
Imports ONLY stdlib + run49_flicker_coset_engine (M0).
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run49_flicker_coset_engine as M0


N_LIST = [100_000, 112_707, 262_144, 518_400]
THETA_LIST = [43, 79, 127]
Z_K_LIST = [4, 6, 7]
GPF_BIN_SIZES = [4, 8]


def _make_regimes(N: int) -> dict[str, tuple[int, int, int]]:
    """Return {name: (L, U, halfwidth_or_span)} strictly inside I_N = (N^2, N^2 + 2*N]."""
    T = N * (N + 1)
    sN = isqrt(N)
    hw_micro = 2 * sN
    hw_mid = 8 * sN
    lo_I = N * N + 1
    hi_I = N * N + 2 * N
    L_micro = max(lo_I, T - hw_micro)
    U_micro = min(hi_I, T + hw_micro)
    L_mid = max(lo_I, T - hw_mid)
    U_mid = min(hi_I, T + hw_mid)
    return {
        "micro": (L_micro, U_micro, hw_micro),
        "mid": (L_mid, U_mid, hw_mid),
        "wide": (lo_I, hi_I, N),
    }


def _post_open_lpf_audit(
    L: int,
    U: int,
    R_carrier: list[int],
    q_active: list[int],
    q_mid_cut: int,
) -> dict:
    """
    Post-open exact truth audit ONLY (called strictly after bounds/cuts are locked).
    Uses explicit cofactor marking into a sparse dict (no flat lpf/spf tables).
    """
    r_set = set(R_carrier)
    owner_map: dict[int, int] = {}
    for q in q_active:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u_cof in range(u0, u1 + 1, 2):
            x = q * u_cof
            if x in r_set and x not in owner_map:
                owner_map[x] = q

    actual_primes = 0
    band1_composites = 0
    band2_composites = 0
    for x in R_carrier:
        q_own = owner_map.get(x)
        if q_own is None:
            actual_primes += 1
        elif q_own <= q_mid_cut:
            band1_composites += 1
        else:
            band2_composites += 1

    return {
        "actual_primes": actual_primes,
        "band1_lpf_composites": band1_composites,
        "band2_lpf_composites": band2_composites,
        "total_composites": band1_composites + band2_composites,
        "owner_map": owner_map,
    }


def _build_pre_strips_and_traces(
    L: int,
    U: int,
    R_carrier: list[int],
    q_list: list[int],
    block_size: int = 4,
) -> tuple[list[list[int]], list[list[tuple[int, int]]], list[int]]:
    """Partition q_list into non-singleton blocks (>= 4) and build exact source-only traces."""
    n = len(q_list)
    pre_strips: list[list[int]] = []
    idx = 0
    while idx < n:
        end = min(n, idx + block_size)
        if n - end < block_size:
            end = n
        pre_strips.append(q_list[idx:end])
        idx = end

    r_set = set(R_carrier)
    trace_list: list[list[tuple[int, int]]] = []
    caps: list[int] = []
    for ps in pre_strips:
        pairs_ps: list[tuple[int, int]] = []
        for q in ps:
            u0 = (L + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = U // q
            for u_cof in range(u0, u1 + 1, 2):
                if (q * u_cof) in r_set:
                    pairs_ps.append((q, u_cof))
        trace_list.append(pairs_ps)
        caps.append(len(pairs_ps))
    return pre_strips, trace_list, caps


def _find_cross_band_triprime_witness(
    L: int,
    U: int,
    R_carrier: list[int],
    q_b1: list[int],
    q_b2: list[int],
) -> dict | None:
    """Post-open search for an explicit cross-band triprime p1 * p2 * q in I_N."""
    r_set = set(R_carrier)
    b1_hits: dict[int, list[int]] = {}
    for q in q_b1:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u_cof in range(u0, u1 + 1, 2):
            x = q * u_cof
            if x in r_set:
                b1_hits.setdefault(x, []).append(q)

    for q2 in q_b2:
        u0 = (L + q2 - 1) // q2
        if u0 < q2:
            u0 = q2
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q2
        for u_cof in range(u0, u1 + 1, 2):
            x = q2 * u_cof
            if x in b1_hits:
                p1 = b1_hits[x][0]
                rem = x // (p1 * q2)
                if p1 * rem * q2 == x:
                    factors = sorted([p1, rem, q2])
                    return {
                        "x": x,
                        "factors": factors,
                        "p1": factors[0],
                        "p2": factors[1],
                        "q_band2": factors[2],
                    }
    return None


def run_case(
    N: int,
    bank: M0.StageBank,
    masks: dict[int, M0.FrozenPrefixMask],
) -> tuple[dict, dict[str, int]]:
    sN = isqrt(N)
    z_base = 4 * sN + 1
    z_sweep = [2 * sN + 1, 4 * sN + 1, 8 * sN + 1]
    q_mid_cut = M0.q_mid_cut_p38(N)
    regimes = _make_regimes(N)
    m7 = masks[7]

    U_max = regimes["wide"][1]
    isqrt_U = isqrt(U_max)
    if isqrt_U != N:
        raise AssertionError(f"Expected isqrt(N^2 + 2*N) == N at N={N}, got {isqrt_U}")

    q_active_base = bank.bank_primes_in_range(z_base, isqrt_U)
    q_b1_base = bank.bank_primes_in_range(z_base, q_mid_cut)
    q_b2_base = bank.bank_primes_in_range(q_mid_cut, isqrt_U)
    u_primes_base = bank.bank_primes_up_to(z_base)

    # Prebuild base carriers and R_occ under W_7
    carriers_base: dict[str, list[int]] = {}
    rocc_base_w7: dict[str, dict] = {}
    dm_base: dict[str, dict] = {}
    for rname, (L, U, _) in regimes.items():
        R = M0.build_rough_carrier(L, U, z_base, bank)
        carriers_base[rname] = R
        rocc_base_w7[rname] = M0.compute_R_occ(R, m7)
        dm_base[rname] = M0.compute_band1_and_crossband_delta_mult(L, U, R, q_b1_base, q_b2_base)

    # ------------------------------------------------------------------
    # T1: Halfwidth Bound Sweep (micro, mid, wide) at z_base
    # ------------------------------------------------------------------
    t1_out: dict[str, dict] = {}
    post_open_audits: dict[str, dict] = {}
    dinic_ops_total = 0

    for rname, (L, U, hw) in regimes.items():
        R = carriers_base[rname]
        R_size = len(R)
        rocc = rocc_base_w7[rname]
        dm = dm_base[rname]

        d0 = M0.eval_ordinal_gpf_dinic_cut(
            L, U, R, q_active_base,
            mask=m7, r_occ_set=rocc["r_occ_set"], u_rough_primes=u_primes_base,
            gpf_bin_size=4, flicker_filter=True, delta_mult_credit=0,
        )
        d_dm = M0.eval_ordinal_gpf_dinic_cut(
            L, U, R, q_active_base,
            mask=m7, r_occ_set=rocc["r_occ_set"], u_rough_primes=u_primes_base,
            gpf_bin_size=4, flicker_filter=True, delta_mult_credit=dm["delta_mult_total"],
        )
        dinic_ops_total += d0["max_flow"] + d_dm["max_flow"]

        if d0["verified_cut"] != d0["max_flow"] or d0["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError(f"T1 Dinic cut invariant failed on N={N} {rname}")
        if d_dm["verified_cut"] != d_dm["max_flow"] or d_dm["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError(f"T1 Dinic+dm cut invariant failed on N={N} {rname}")

        floor_val = d0["floor"]
        floor_dm_val = d_dm["floor"]

        # Post-open truth audit strictly AFTER bounds are locked
        po = _post_open_lpf_audit(L, U, R, q_active_base, q_mid_cut)
        post_open_audits[rname] = po
        actual_primes = po["actual_primes"]
        if floor_val > actual_primes or floor_dm_val > actual_primes:
            raise AssertionError(
                f"T1 soundness violated at N={N} {rname}: "
                f"fl0={floor_val}, fl_dm={floor_dm_val}, actual={actual_primes}"
            )

        t1_out[rname] = {
            "L": L,
            "U": U,
            "halfwidth": hw,
            "z_base": z_base,
            "R_size": R_size,
            "forecast_floor": floor_val,
            "floor_ppm": (floor_val * 1_000_000) // R_size if R_size > 0 else 0,
            "forecast_floor_with_delta_mult": floor_dm_val,
            "floor_with_delta_mult_ppm": (floor_dm_val * 1_000_000) // R_size if R_size > 0 else 0,
            "dinic_max_flow": d0["max_flow"],
            "dinic_verified_cut": d0["verified_cut"],
            "nonzero_singleton_cells_counted": 0,
            "post_open_actual_primes": actual_primes,
            "post_open_band1_lpf_composites": po["band1_composites"] if "band1_composites" in po else po["band1_lpf_composites"],
            "post_open_band2_lpf_composites": po["band2_lpf_composites"],
            "post_open_cross_band_multi_hit": dm["cross_band_multi_hit_objects"],
            "soundness_ok": floor_val <= actual_primes and floor_dm_val <= actual_primes,
        }

    # ------------------------------------------------------------------
    # T2: Head-Cutoff & Frozen-Prefix Folding Sweep (z & W_k)
    # ------------------------------------------------------------------
    t2_folding: dict[str, dict] = {}
    phi_calls_total = 0
    delta_calls_total = 0

    for z in z_sweep:
        k_cut = bank.pi_count(z)
        z_key = str(z)
        t2_folding[z_key] = {"z": z, "k_cut": k_cut, "by_Wk": {}}

        R_micro_z = carriers_base["micro"] if z == z_base else M0.build_rough_carrier(
            regimes["micro"][0], regimes["micro"][1], z, bank
        )
        R_wide_z = carriers_base["wide"] if z == z_base else M0.build_rough_carrier(
            regimes["wide"][0], regimes["wide"][1], z, bank
        )

        for k_w in Z_K_LIST:
            mk = masks[k_w]
            rocc_m = M0.compute_R_occ(R_micro_z, mk)
            rocc_w = M0.compute_R_occ(R_wide_z, mk)

            mk.reset_counters(clear_memo=True)
            d_micro = mk.delta(regimes["micro"][0], regimes["micro"][1], k_cut)
            micro_delta_calls = mk.delta_calls
            mk.reset_counters(clear_memo=True)
            p_N = mk.phi(N, k_cut)
            phi_calls_N = mk.phi_calls
            if d_micro != len(R_micro_z):
                raise AssertionError(f"T2 micro delta mismatch at N={N} z={z} W_{k_w}")

            mk.reset_counters(clear_memo=True)
            d_wide = mk.delta(regimes["wide"][0], regimes["wide"][1], k_cut)
            wide_delta_calls = mk.delta_calls
            if d_wide != len(R_wide_z):
                raise AssertionError(f"T2 wide delta mismatch at N={N} z={z} W_{k_w}")

            # Verify delta_via_phi consistency on [N + 1, 2 * N] at z_base
            if z == z_base:
                d_N_vp = mk.delta_via_phi(N + 1, 2 * N, k_cut)
                d_N_dir = mk.delta(N + 1, 2 * N, k_cut)
                if d_N_vp != d_N_dir:
                    raise AssertionError(f"delta_via_phi mismatch on [N+1, 2N] N={N} W_{k_w}")

            phi_calls_total += phi_calls_N
            delta_calls_total += micro_delta_calls + wide_delta_calls

            t2_folding[z_key]["by_Wk"][f"W_{k_w}"] = {
                "W_k": mk.W_k,
                "phi_W": mk.phi_W,
                "phi_N_value": p_N,
                "phi_calls_N": phi_calls_N,
                "micro_R_size": d_micro,
                "micro_delta_calls": micro_delta_calls,
                "micro_R_occ_count": rocc_m["r_occ_count"],
                "micro_R_occ_sparsity_ppm": rocc_m["ratio_ppm"],
                "wide_R_size": d_wide,
                "wide_delta_calls": wide_delta_calls,
                "wide_R_occ_count": rocc_w["r_occ_count"],
                "wide_R_occ_sparsity_ppm": rocc_w["ratio_ppm"],
            }

    # clear_rows_sweep from z_lo = 2*sN + 1 to z_hi = 8*sN + 1
    primes_promote = bank.bank_primes_in_range(z_sweep[0], z_sweep[2])
    t2_clear_rows: dict[str, dict] = {}
    for rname in ("micro", "mid", "wide"):
        L, U, _ = regimes[rname]
        R_z0 = M0.build_rough_carrier(L, U, z_sweep[0], bank)
        R_z2_expected = M0.build_rough_carrier(L, U, z_sweep[2], bank)
        sw = M0.clear_rows_sweep(R_z0, primes_promote, apply_square_onset=True)
        if sw["final_count"] != len(R_z2_expected):
            raise AssertionError(f"clear_rows_sweep count mismatch on N={N} {rname}")
        t2_clear_rows[rname] = {
            "z_lo": z_sweep[0],
            "z_hi": z_sweep[2],
            "primes_promoted": sw["steps_count"],
            "initial_count": sw["initial_count"],
            "final_count": sw["final_count"],
            "total_removed": sw["total_removed"],
            "total_contraction_ppm": sw["total_contraction_ppm"],
            "first_3_steps": sw["steps"][:3],
            "last_3_steps": sw["steps"][-3:],
        }

    # W_7 vs W_4 comparison at z_base
    w4_base = t2_folding[str(z_base)]["by_Wk"]["W_4"]
    w7_base = t2_folding[str(z_base)]["by_Wk"]["W_7"]
    t2_out = {
        "z_sweep": z_sweep,
        "W_k_list": [masks[k].W_k for k in Z_K_LIST],
        "folding_by_z": t2_folding,
        "W7_vs_W4_at_z_base": {
            "phi_calls_N_W4": w4_base["phi_calls_N"],
            "phi_calls_N_W7": w7_base["phi_calls_N"],
            "phi_calls_N_saved": w4_base["phi_calls_N"] - w7_base["phi_calls_N"],
            "micro_delta_calls_W4": w4_base["micro_delta_calls"],
            "micro_delta_calls_W7": w7_base["micro_delta_calls"],
            "micro_delta_calls_saved": w4_base["micro_delta_calls"] - w7_base["micro_delta_calls"],
            "wide_delta_calls_W4": w4_base["wide_delta_calls"],
            "wide_delta_calls_W7": w7_base["wide_delta_calls"],
            "wide_delta_calls_saved": w4_base["wide_delta_calls"] - w7_base["wide_delta_calls"],
        },
        "clear_rows_sweep": t2_clear_rows,
    }

    # ------------------------------------------------------------------
    # T3: Adaptive Phase Cutoff theta & W_7 Flicker-Filtered Ordinal GPF Cut
    # ------------------------------------------------------------------
    t3_out: dict[str, dict] = {}
    for rname in ("micro", "mid", "wide"):
        L, U, _ = regimes[rname]
        t3_out[rname] = {}
        for theta in THETA_LIST:
            R_th = M0.build_rough_carrier(L, U, theta, bank)
            rocc_th = M0.compute_R_occ(R_th, m7)
            q_th = bank.bank_primes_in_range(theta, isqrt_U)
            q_b1_th = bank.bank_primes_in_range(theta, q_mid_cut)
            q_b2_th = bank.bank_primes_in_range(q_mid_cut, isqrt_U)
            dm_th = M0.compute_band1_and_crossband_delta_mult(L, U, R_th, q_b1_th, q_b2_th)

            # Post-open prime count in R_th (strictly after carrier build)
            po_th = _post_open_lpf_audit(L, U, R_th, q_th, q_mid_cut)
            actual_primes_th = po_th["actual_primes"]

            by_bin: dict[str, dict] = {}
            for bsz in GPF_BIN_SIZES:
                d_un = M0.eval_ordinal_gpf_dinic_cut(
                    L, U, R_th, q_th,
                    mask=m7, r_occ_set=rocc_th["r_occ_set"],
                    gpf_bin_size=bsz, flicker_filter=False, delta_mult_credit=0,
                )
                d_fi = M0.eval_ordinal_gpf_dinic_cut(
                    L, U, R_th, q_th,
                    mask=m7, r_occ_set=rocc_th["r_occ_set"],
                    gpf_bin_size=bsz, flicker_filter=True, delta_mult_credit=0,
                )
                d_fi_dm = M0.eval_ordinal_gpf_dinic_cut(
                    L, U, R_th, q_th,
                    mask=m7, r_occ_set=rocc_th["r_occ_set"],
                    gpf_bin_size=bsz, flicker_filter=True, delta_mult_credit=dm_th["delta_mult_total"],
                )
                dinic_ops_total += d_un["max_flow"] + d_fi["max_flow"] + d_fi_dm["max_flow"]

                for d_res in (d_un, d_fi, d_fi_dm):
                    if d_res["verified_cut"] != d_res["max_flow"]:
                        raise AssertionError(f"T3 verified_cut != max_flow at N={N} {rname} theta={theta}")
                    if d_res["nonzero_singleton_cells_counted"] != 0:
                        raise AssertionError(f"T3 singleton cell detected at N={N} {rname} theta={theta}")
                    if d_res["floor"] > actual_primes_th:
                        raise AssertionError(
                            f"T3 soundness violated at N={N} {rname} theta={theta}: "
                            f"floor={d_res['floor']} > actual={actual_primes_th}"
                        )
                if d_fi["max_flow"] > d_un["max_flow"]:
                    raise AssertionError("Flicker filter increased max_flow")

                by_bin[str(bsz)] = {
                    "gpf_bin_size": bsz,
                    "unfiltered_max_flow": d_un["max_flow"],
                    "unfiltered_verified_cut": d_un["verified_cut"],
                    "unfiltered_floor": d_un["floor"],
                    "filtered_W7_max_flow": d_fi["max_flow"],
                    "filtered_W7_verified_cut": d_fi["verified_cut"],
                    "filtered_W7_floor": d_fi["floor"],
                    "filtered_W7_flow_reduction": d_un["max_flow"] - d_fi["max_flow"],
                    "filtered_W7_with_delta_mult_floor": d_fi_dm["floor"],
                    "nonzero_singleton_cells_counted": 0,
                }

            t3_out[rname][str(theta)] = {
                "theta": theta,
                "R_theta_size": len(R_th),
                "R_occ_W7_count": rocc_th["r_occ_count"],
                "R_occ_W7_sparsity_ppm": rocc_th["ratio_ppm"],
                "delta_mult_total": dm_th["delta_mult_total"],
                "post_open_actual_primes": actual_primes_th,
                "by_gpf_bin_size": by_bin,
            }

    # ------------------------------------------------------------------
    # T4: Negative Control Axis-Box vs #172 Tilted Quadratic-Strip + R_{pd}
    # ------------------------------------------------------------------
    t4_out: dict[str, dict] = {}
    tilted_ops_total = 0

    for rname, (L, U, _) in regimes.items():
        R = carriers_base[rname]
        rocc = rocc_base_w7[rname]
        axis_res = M0.eval_naive_axis_box_bound(L, U, len(R), q_b2_base, box_size=2)
        if axis_res["floor"] != 0:
            raise AssertionError(f"R75-GUARD-AXIS-BOX expected floor == 0 at N={N} {rname}, got {axis_res['floor']}")

        tilted_res = M0.eval_tilted_quadratic_strip_bound(
            L, U, len(R), q_b2_base,
            mask=m7, r_occ_set=rocc["r_occ_set"], u_rough_primes=u_primes_base,
            min_block_size=4,
        )
        tilted_ops_total += tilted_res["counted_ops"]
        if tilted_res["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError(f"T4 singleton cell detected at N={N} {rname}")

        short_chk = M0.check_odd_short_cell_uniqueness(q_b2_base[0], L, U)
        rpd_23_29 = M0.bilinear_rpd_interval_count(L, U, 23, 29)
        rpd_31_37 = M0.bilinear_rpd_interval_count(L, U, 31, 37)

        # Factor-W_7 cofactor stride lock check on boundary Band-II prime
        q_sample = q_b2_base[0]
        stride_chk = M0.factor_Wk_cofactor_stride_lock(
            q_sample, m7, rocc["r_occ_set"], (L + q_sample - 1) // q_sample, U // q_sample
        )

        # Soundness: tilted Band-II floor <= actual_primes + band1_composites
        po = post_open_audits[rname]
        if tilted_res["floor"] > po["actual_primes"] + po["band1_lpf_composites"]:
            raise AssertionError(f"T4 Band-II tilted floor soundness failed at N={N} {rname}")

        t4_out[rname] = {
            "axis_box_negative_control": axis_res,
            "tilted_quadratic_strip": tilted_res,
            "tilted_floor_ppm": (tilted_res["floor"] * 1_000_000) // len(R) if len(R) > 0 else 0,
            "odd_short_cell_check_q_first": short_chk,
            "bilinear_rpd_23_29": rpd_23_29,
            "bilinear_rpd_31_37": rpd_31_37,
            "stride_lock_sample": stride_chk,
        }

    # ------------------------------------------------------------------
    # T5: P37-B Delta_mult Credit & P38-PF01 Cross-Band Triprime Audit
    # ------------------------------------------------------------------
    p38_check = M0.verify_p38_pf01_band2_zero_delta_mult(N)
    t5_regimes: dict[str, dict] = {}
    for rname, (L, U, _) in regimes.items():
        R = carriers_base[rname]
        dm = dm_base[rname]
        if dm["delta_mult_within_band2"] != 0:
            raise AssertionError(f"P38-PF01 violated at N={N} {rname}: band2 delta_mult != 0")

        pre_strips, trace_list, caps = _build_pre_strips_and_traces(L, U, R, q_active_base, block_size=4)
        po = post_open_audits[rname]
        owner_map = po["owner_map"]
        c_phys = [x for x in R if x in owner_map]

        ms_v2 = M0.macro_strip_v2_eval_and_floor(
            R_carrier=R,
            pre_strips=pre_strips,
            trace_list=trace_list,
            caps=caps,
            delta_mult_certified=dm["delta_mult_total"],
            anchor=masks[4].W_k,
            post_open_C_phys=c_phys,
        )
        if ms_v2["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError(f"T5 singleton cell detected at N={N} {rname}")
        if ms_v2["prime_floor"] > po["actual_primes"]:
            raise AssertionError(f"T5 MacroStripV2 soundness violated at N={N} {rname}")

        t5_regimes[rname] = {
            "delta_mult": dm,
            "macro_strip_v2": ms_v2,
            "post_open_C_phys_count": len(c_phys),
            "post_open_actual_primes": po["actual_primes"],
        }

    # Verify cross-band triprime onset above 65,536 on wide shell I_N
    wide_dm = dm_base["wide"]
    if wide_dm["cross_band_multi_hit_objects"] <= 0:
        raise AssertionError(f"Expected cross-band triprime onset > 0 at N={N} > 65536")
    triprime_witness = _find_cross_band_triprime_witness(
        regimes["wide"][0], regimes["wide"][1], carriers_base["wide"], q_b1_base, q_b2_base
    )
    if triprime_witness is None:
        raise AssertionError(f"Failed to locate explicit cross-band triprime witness at N={N}")

    # Explicit R48A-GUARD-M0-01 zero-cap non-singleton block control (on micro + Band-II head)
    r48a_ctrl = M0.macro_strip_v2_eval_and_floor(
        R_carrier=carriers_base["micro"],
        pre_strips=[q_b2_base[:4]],
        trace_list=[[]],
        caps=[0],
        delta_mult_certified=0,
        anchor=masks[4].W_k,
    )

    t5_out = {
        "p38_pf01_band2_zero": p38_check,
        "regimes": t5_regimes,
        "cross_band_triprime_onset_verified": True,
        "post_open_cross_band_triprime_witness": triprime_witness,
        "r48a_guard_m0_01_zero_cap_control": r48a_ctrl,
    }

    # ------------------------------------------------------------------
    # T6: 1-Pass vs 2-Pass 2-Core Re-Peeling (23, 29) -> (31, 37)
    # ------------------------------------------------------------------
    t6_out: dict[str, dict] = {}
    peel_edges_total = 0
    for rname in ("micro", "wide"):
        R = carriers_base[rname]
        peel_res = M0.peel_residual_cut_two_pass(R, p1=23, q1=29, p2=31, q2=37)
        peel_edges_total += peel_res["initial_edges"]
        t6_out[rname] = {
            "p1": peel_res["p1"],
            "q1": peel_res["q1"],
            "p2": peel_res["p2"],
            "q2": peel_res["q2"],
            "initial_edges": peel_res["initial_edges"],
            "res_2core_pass1": peel_res["res_2core_pass1"],
            "res_2core_pass2": peel_res["res_2core_pass2"],
            "pass1_to_pass2_delta": peel_res["pass1_to_pass2_delta"],
            "parallel_collisions_pass1": peel_res["parallel_collisions_pass1"],
            "parallel_collisions_pass2": peel_res["parallel_collisions_pass2"],
            "beta1_pass1": peel_res["beta1_pass1"],
            "beta1_pass2": peel_res["beta1_pass2"],
            "kappa_pass1": peel_res["kappa_pass1"],
            "kappa_pass2": peel_res["kappa_pass2"],
            "peel_residual_cut_cap_pass2": peel_res["peel_residual_cut_cap_pass2"],
        }

    # 44-M1d {5, 47} parallel-edge preservation control
    par_ctrl = M0.peel_fiber_multigraph_single_pass({5, 47}, 3, 7)
    if par_ctrl["res_2core_edges"] != 2 or par_ctrl["res_2core_beta1"] != 1:
        raise AssertionError("44-M1d {5, 47} parallel-edge 2-cycle control failed")
    t6_out["parallel_edge_control_5_47"] = {
        "res_2core_edges": par_ctrl["res_2core_edges"],
        "res_2core_beta1": par_ctrl["res_2core_beta1"],
        "parallel_edge_collisions": par_ctrl["parallel_edge_collisions"],
    }

    case_dict = {
        "N": N,
        "isqrt_N": sN,
        "T": N * (N + 1),
        "z_base": z_base,
        "q_mid_cut": q_mid_cut,
        "T1": t1_out,
        "T2": t2_out,
        "T3": t3_out,
        "T4": t4_out,
        "T5": t5_out,
        "T6": t6_out,
    }
    case_ops = {
        "dinic_ops": dinic_ops_total,
        "phi_calls": phi_calls_total,
        "delta_calls": delta_calls_total,
        "tilted_ops": tilted_ops_total,
        "peel_edges": peel_edges_total,
    }
    return case_dict, case_ops


def run_s2_sweep() -> tuple[dict, dict[str, int]]:
    max_N = max(N_LIST)
    bank = M0.StageBank(max_N + 100)
    masks = {k: M0.FrozenPrefixMask.build(k, prime_bank=bank) for k in Z_K_LIST}

    cases: dict[str, dict] = {}
    tot_dinic = 0
    tot_phi = 0
    tot_delta = 0
    tot_tilted = 0
    tot_peel = 0

    for N in N_LIST:
        c_dict, c_ops = run_case(N, bank, masks)
        cases[str(N)] = c_dict
        tot_dinic += c_ops["dinic_ops"]
        tot_phi += c_ops["phi_calls"]
        tot_delta += c_ops["delta_calls"]
        tot_tilted += c_ops["tilted_ops"]
        tot_peel += c_ops["peel_edges"]

    c100k = cases["100000"]
    summary = {
        "uniform_all_N_legendre_closed": False,
        "s2_N100k_micro_floor_W7_theta43": c100k["T3"]["micro"]["43"]["by_gpf_bin_size"]["4"]["filtered_W7_floor"],
        "s2_N100k_micro_floor_W7_theta43_with_delta_mult": c100k["T3"]["micro"]["43"]["by_gpf_bin_size"]["4"]["filtered_W7_with_delta_mult_floor"],
        "s2_N100k_micro_floor_W7_theta79": c100k["T3"]["micro"]["79"]["by_gpf_bin_size"]["4"]["filtered_W7_floor"],
        "s2_N100k_micro_floor_W7_theta127": c100k["T3"]["micro"]["127"]["by_gpf_bin_size"]["4"]["filtered_W7_floor"],
        "axis_box_N100k_floor": c100k["T4"]["micro"]["axis_box_negative_control"]["floor"],
        "tilted_strip_N100k_floor": c100k["T4"]["micro"]["tilted_quadratic_strip"]["floor"],
        "twopass_2core_N100k_pass1_to_pass2_delta": c100k["T6"]["micro"]["pass1_to_pass2_delta"],
        "p38_pf01_all_N_verified": all(
            cases[str(N)]["T5"]["p38_pf01_band2_zero"]["p38_pf01_verified"] for N in N_LIST
        ),
        "p38_pf01_cross_band_triprime_onset_all_N": all(
            cases[str(N)]["T5"]["cross_band_triprime_onset_verified"] for N in N_LIST
        ),
        "nonzero_singleton_cells_counted": 0,
        "all_dinic_cuts_verified": True,
        "all_post_open_soundness_ok": True,
    }

    results = {
        "shard": "S2",
        "N_list": list(N_LIST),
        "theta_list": list(THETA_LIST),
        "cases": cases,
        "summary": summary,
    }
    native_ops = {
        "stage_bank_primes": len(bank.primes),
        "frozen_prefix_phi_calls": max(1, tot_phi),
        "frozen_prefix_delta_calls": max(1, tot_delta),
        "dinic_cumulative_max_flow": max(1, tot_dinic),
        "tilted_strip_counted_ops": max(1, tot_tilted),
        "peel_two_pass_initial_edges": max(1, tot_peel),
    }
    return results, native_ops


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 Stage-1 Shard S2 Crossover & Mid-Scale Sweep")
    parser.add_argument(
        "--receipt",
        default=str(LAB_DIR / "r49_s2_receipt.json"),
        help="Output path for S2 receipt JSON",
    )
    args = parser.parse_args(argv)

    results, native_ops = run_s2_sweep()
    receipt = M0.write_eft_receipt(
        out_path=args.receipt,
        script_name="probe_r49_s2_crossover_mid_sweep.py",
        results=results,
        native_operator_receipts=native_ops,
        all_checks_ok=True,
    )
    sm = results["summary"]
    print(
        f"S2_SWEEP PASS | results_sha256={receipt['results_sha256']} | "
        f"s2_N100k_micro_floor_W7_theta43={sm['s2_N100k_micro_floor_W7_theta43']} | "
        f"tilted_strip_N100k_floor={sm['tilted_strip_N100k_floor']} | "
        f"twopass_2core_N100k_pass1_to_pass2_delta={sm['twopass_2core_N100k_pass1_to_pass2_delta']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
