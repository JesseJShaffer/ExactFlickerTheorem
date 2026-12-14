#!/usr/bin/env python3
"""
Run 49 Stage-1 Shard S1: Small Calibration Sweep (N in [10_000, 25_000, 50_000]).

Strictly below N = 65,536 P38-PF01 cross-band triprime onset.
Executes the complete 6-test Tail-9 battery (T1..T6) identically for each N
using ONLY stdlib + run49_flicker_coset_engine (M0), under NFF-LAW-2c+.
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


S1_N_LIST = [10_000, 25_000, 50_000]
S1_THETA_LIST = [19, 43, 79]
S1_WK_LIST = [4, 6, 7]
S1_GPF_BIN_SIZES = [4, 8]
S1_MODULI = (23, 29, 31, 37)


def _chunk_non_singleton(items: list[int], chunk_size: int, min_len: int = 4) -> list[list[int]]:
    """Partition items into blocks of length >= min_len (zero singletons)."""
    if not items:
        return []
    if len(items) < min_len:
        raise ValueError(f"Cannot partition {len(items)} items with min_len={min_len}")
    blocks: list[list[int]] = []
    n = len(items)
    idx = 0
    while idx < n:
        end = idx + chunk_size
        if end > n:
            end = n
        if n - end < min_len:
            end = n
        blocks.append(items[idx:end])
        idx = end
    return blocks


def _eval_trace_checked(native_q_set: set[int], trace_pairs: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Pure trace evaluator for MacroStripCertificateV2."""
    return [(q, u) for (q, u) in trace_pairs if q in native_q_set]


def _run_t1_regime(
    L: int,
    U: int,
    z_base: int,
    q_mid_cut: int,
    isqrt_U: int,
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
    q_b1: list[int],
    q_b2: list[int],
    u_rough_z: list[int],
) -> dict:
    """T1: Source-only Band-I + Band-II Flicker-filtered bound floor + post-open audit."""
    R = m0.build_rough_carrier(L, U, z_base, bank)
    R_size = len(R)
    rocc = m0.compute_R_occ(R, m7)
    dm = m0.compute_band1_and_crossband_delta_mult(L, U, R, q_b1, q_b2)

    if dm["delta_mult_within_band2"] != 0:
        raise AssertionError(f"Expected Band-II delta_mult == 0, got {dm['delta_mult_within_band2']}")
    if dm["cross_band_multi_hit_objects"] != 0:
        raise AssertionError(
            f"Expected 0 cross-band triprimes below N=65536, got {dm['cross_band_multi_hit_objects']}"
        )

    # Band I (T3 + T5): Flicker-filtered ordinal GPF Dinic cut with Band-I delta_mult credit
    b1_dinic = m0.eval_ordinal_gpf_dinic_cut(
        L,
        U,
        R,
        q_b1,
        mask=m7,
        r_occ_set=rocc["r_occ_set"],
        u_rough_primes=u_rough_z,
        gpf_bin_size=4,
        flicker_filter=True,
        delta_mult_credit=dm["delta_mult_band1_only"],
    )
    if b1_dinic["verified_cut"] != b1_dinic["max_flow"]:
        raise AssertionError("T1 Band-I Dinic verified_cut != max_flow")
    if b1_dinic["nonzero_singleton_cells_counted"] != 0:
        raise AssertionError("T1 Band-I nonzero singleton cell detected")

    band1_raw_cap = b1_dinic["max_flow"]
    band1_delta_mult = dm["delta_mult_band1_only"]
    band1_net_cap = b1_dinic["net_cap"]
    band1_floor = b1_dinic["floor"]

    # Band II (T4): #172 tilted quadratic-strip diagonal bound with W_7 Flicker filter
    b2_tilted = m0.eval_tilted_quadratic_strip_bound(
        L,
        U,
        R_size,
        q_b2,
        mask=m7,
        r_occ_set=rocc["r_occ_set"],
        u_rough_primes=u_rough_z,
        min_block_size=4,
    )
    if b2_tilted["nonzero_singleton_cells_counted"] != 0:
        raise AssertionError("T1 Band-II nonzero singleton cell detected")

    band2_cap = b2_tilted["certified_hits"]
    band2_floor = b2_tilted["floor"]

    cross_band_credit = dm["delta_mult_total"] - dm["delta_mult_band1_only"] - dm["delta_mult_within_band2"]
    combined_cap = max(0, band1_net_cap + band2_cap - cross_band_credit)
    combined_floor = max(0, R_size - combined_cap)
    floor_ppm = (combined_floor * 1_000_000) // R_size if R_size > 0 else 0

    # Post-open truth audit ONLY (after all forecast bounds are locked)
    actual_primes = 0
    actual_band1_composites = 0
    actual_band2_composites = 0
    for x in R:
        if bank.is_prime_via_bank(x):
            actual_primes += 1
        else:
            lpf_x = bank.first_owner_lpf(x)
            if lpf_x <= q_mid_cut:
                actual_band1_composites += 1
            else:
                if lpf_x > isqrt_U:
                    raise AssertionError(f"Composite {x} LPF {lpf_x} > isqrt(U)={isqrt_U}")
                actual_band2_composites += 1

    if actual_primes + actual_band1_composites + actual_band2_composites != R_size:
        raise AssertionError("Post-open partition mismatch")
    if actual_band1_composites > band1_net_cap:
        raise AssertionError(f"Band-I bound unsound: {actual_band1_composites} > {band1_net_cap}")
    if actual_band2_composites > band2_cap:
        raise AssertionError(f"Band-II bound unsound: {actual_band2_composites} > {band2_cap}")
    if combined_floor > actual_primes:
        raise AssertionError(f"Combined floor unsound: {combined_floor} > {actual_primes}")

    return {
        "L": L,
        "U": U,
        "R_size": R_size,
        "R_occ_count_W7": rocc["r_occ_count"],
        "R_occ_sparsity_ppm_W7": rocc["ratio_ppm"],
        "band1_raw_cap": band1_raw_cap,
        "band1_delta_mult_credit": band1_delta_mult,
        "band1_net_cap": band1_net_cap,
        "band1_floor": band1_floor,
        "band2_cap": band2_cap,
        "band2_floor": band2_floor,
        "cross_band_credit": cross_band_credit,
        "combined_cap": combined_cap,
        "combined_floor": combined_floor,
        "floor_ppm": floor_ppm,
        "nonzero_singleton_cells_counted": 0,
        "post_open": {
            "actual_primes": actual_primes,
            "actual_band1_composites": actual_band1_composites,
            "actual_band2_composites": actual_band2_composites,
            "actual_primes_ppm": (actual_primes * 1_000_000) // R_size if R_size > 0 else 0,
            "bound_sound": True,
        },
    }


def _run_t2_case(
    N: int,
    regimes: dict[str, tuple[int, int]],
    bank: m0.StageBank,
    masks: dict[int, m0.FrozenPrefixMask],
) -> dict:
    """T2: Head-cutoff z and frozen-prefix W_k folding sweep + clearRows contraction."""
    s_n = isqrt(N)
    z2 = 2 * s_n + 1
    z4 = 4 * s_n + 1
    z8 = 8 * s_n + 1
    z_list = [z2, z4, z8]

    # Prebuild rough carriers once per (z, regime) so R_occ checks match exact delta counts
    carriers_by_zr: dict[tuple[int, str], list[int]] = {}
    for z in z_list:
        for rname, (L, U) in regimes.items():
            carriers_by_zr[(z, rname)] = m0.build_rough_carrier(L, U, z, bank)

    sweep: dict[str, dict] = {}
    total_phi_calls = 0
    total_delta_calls = 0

    for k in S1_WK_LIST:
        mask = masks[k]
        wk_key = f"W{k}"
        sweep[wk_key] = {}
        for z in z_list:
            k_cut = bank.pi_count(z)
            z_key = f"z{z}"
            z_entry: dict = {
                "W_k": mask.W_k,
                "phi_W": mask.phi_W,
                "z": z,
                "k_cut": k_cut,
            }
            for rname, (L, U) in regimes.items():
                R_zr = carriers_by_zr[(z, rname)]
                mask.reset_counters(clear_memo=True)
                delta_cnt = mask.delta(L, U, k_cut)
                if delta_cnt != len(R_zr):
                    raise AssertionError(
                        f"T2 delta mismatch at N={N}, W_{k}, z={z}, {rname}: {delta_cnt} != {len(R_zr)}"
                    )
                phi_calls = mask.phi_calls
                delta_calls = mask.delta_calls
                total_phi_calls += phi_calls
                total_delta_calls += delta_calls

                rocc = m0.compute_R_occ(R_zr, mask)
                z_entry[rname] = {
                    "R_size": len(R_zr),
                    "delta_count": delta_cnt,
                    "phi_calls": phi_calls,
                    "delta_calls": delta_calls,
                    "R_occ_count": rocc["r_occ_count"],
                    "R_occ_sparsity_ppm": rocc["ratio_ppm"],
                }
            sweep[wk_key][z_key] = z_entry

    # clear_rows_sweep contraction across [2*isqrt(N)+1, 4*isqrt(N)+1]
    primes_promote = bank.bank_primes_in_range(z2, z4)
    clear_rows_res: dict = {
        "z_from": z2,
        "z_to": z4,
        "primes_promoted_count": len(primes_promote),
    }
    for rname in ("micro", "mid", "wide"):
        R_from = carriers_by_zr[(z2, rname)]
        R_to = carriers_by_zr[(z4, rname)]
        cr = m0.clear_rows_sweep(R_from, primes_promote, apply_square_onset=True)
        if cr["final_count"] != len(R_to) or cr["remaining"] != R_to:
            raise AssertionError(
                f"clear_rows_sweep mismatch at N={N}, {rname}: {cr['final_count']} != {len(R_to)}"
            )
        clear_rows_res[rname] = {
            "initial_count": cr["initial_count"],
            "final_count": cr["final_count"],
            "total_removed": cr["total_removed"],
            "total_contraction_ppm": cr["total_contraction_ppm"],
            "steps_count": cr["steps_count"],
        }

    return {
        "z_list": z_list,
        "W_k_list": list(S1_WK_LIST),
        "total_phi_calls": total_phi_calls,
        "total_delta_calls": total_delta_calls,
        "sweep": sweep,
        "clear_rows_sweep": clear_rows_res,
    }


def _run_t3_case(
    N: int,
    z_base: int,
    isqrt_U: int,
    regimes: dict[str, tuple[int, int]],
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
) -> dict:
    """T3: Adaptive theta & Flicker-filtered ordinal GPF Dinic cut (W_7 = 510,510)."""
    # Also record T3 on micro at z_base cleanly
    L_micro, U_micro = regimes["micro"]
    R_micro_z = m0.build_rough_carrier(L_micro, U_micro, z_base, bank)
    rocc_micro_z = m0.compute_R_occ(R_micro_z, m7)
    q_micro_z = bank.bank_primes_in_range(z_base, isqrt_U)
    z_unfilt = m0.eval_ordinal_gpf_dinic_cut(
        L_micro,
        U_micro,
        R_micro_z,
        q_micro_z,
        mask=m7,
        r_occ_set=rocc_micro_z["r_occ_set"],
        gpf_bin_size=4,
        flicker_filter=False,
    )
    z_filt = m0.eval_ordinal_gpf_dinic_cut(
        L_micro,
        U_micro,
        R_micro_z,
        q_micro_z,
        mask=m7,
        r_occ_set=rocc_micro_z["r_occ_set"],
        gpf_bin_size=4,
        flicker_filter=True,
    )
    for res in (z_unfilt, z_filt):
        if res["verified_cut"] != res["max_flow"]:
            raise AssertionError("T3 z_base Dinic verified_cut != max_flow")
        if res["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError("T3 z_base singleton cell counted")

    dinic_solves = 2
    theta_sweep: dict[str, dict] = {}
    for theta in S1_THETA_LIST:
        q_theta = bank.bank_primes_in_range(theta, isqrt_U)
        regime_out: dict[str, dict] = {}
        for rname in ("micro", "mid", "wide"):
            L, U = regimes[rname]
            Rt = m0.build_rough_carrier(L, U, theta, bank)
            rocc_t = m0.compute_R_occ(Rt, m7)
            bins_out: dict[str, dict] = {}
            for bs in S1_GPF_BIN_SIZES:
                du = m0.eval_ordinal_gpf_dinic_cut(
                    L,
                    U,
                    Rt,
                    q_theta,
                    mask=m7,
                    r_occ_set=rocc_t["r_occ_set"],
                    gpf_bin_size=bs,
                    flicker_filter=False,
                )
                df = m0.eval_ordinal_gpf_dinic_cut(
                    L,
                    U,
                    Rt,
                    q_theta,
                    mask=m7,
                    r_occ_set=rocc_t["r_occ_set"],
                    gpf_bin_size=bs,
                    flicker_filter=True,
                )
                dinic_solves += 2
                for res in (du, df):
                    if res["verified_cut"] != res["max_flow"]:
                        raise AssertionError(
                            f"T3 Dinic verified_cut != max_flow at N={N}, theta={theta}, {rname}, bs={bs}"
                        )
                    if res["nonzero_singleton_cells_counted"] != 0:
                        raise AssertionError("T3 singleton cell counted")
                if df["max_flow"] > du["max_flow"] or df["floor"] < du["floor"]:
                    raise AssertionError("T3 Flicker filter failed monotonicity")

                bins_out[f"bin{bs}"] = {
                    "gpf_bin_size": bs,
                    "unfiltered": du,
                    "filtered_W7": df,
                    "flow_reduction": du["max_flow"] - df["max_flow"],
                    "floor_gain": df["floor"] - du["floor"],
                    "nonzero_singleton_cells_counted": 0,
                }
            regime_out[rname] = {
                "R_size": len(Rt),
                "R_occ_count_W7": rocc_t["r_occ_count"],
                "R_occ_sparsity_ppm_W7": rocc_t["ratio_ppm"],
                "bins": bins_out,
            }
        theta_sweep[str(theta)] = {
            "theta": theta,
            "active_primes_count": len(q_theta),
            "regimes": regime_out,
        }

    return {
        "dinic_solves_count": dinic_solves,
        "z_base_micro_W7": {
            "z_base": z_base,
            "R_size": len(R_micro_z),
            "R_occ_count_W7": rocc_micro_z["r_occ_count"],
            "R_occ_sparsity_ppm_W7": rocc_micro_z["ratio_ppm"],
            "gpf_bin_size": 4,
            "unfiltered": z_unfilt,
            "filtered_W7": z_filt,
            "flow_reduction": z_unfilt["max_flow"] - z_filt["max_flow"],
            "floor_gain": z_filt["floor"] - z_unfilt["floor"],
            "nonzero_singleton_cells_counted": 0,
        },
        "theta_sweep": theta_sweep,
    }


def _run_t4_case(
    N: int,
    z_base: int,
    q_mid_cut: int,
    isqrt_U: int,
    regimes: dict[str, tuple[int, int]],
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
    q_b2: list[int],
    u_rough_z: list[int],
) -> dict:
    """T4: Negative control axis-box vs #172 tilted quadratic strip + bilinear R_{pd}."""
    out: dict[str, dict] = {}
    total_tilted_ops = 0

    for rname in ("micro", "mid", "wide"):
        L, U = regimes[rname]
        R = m0.build_rough_carrier(L, U, z_base, bank)
        R_size = len(R)
        rocc = m0.compute_R_occ(R, m7)

        axis_box = m0.eval_naive_axis_box_bound(L, U, R_size, q_b2, box_size=2)
        if axis_box["floor"] != 0:
            raise AssertionError(f"R75-GUARD-AXIS-BOX expected floor == 0 at N={N}, {rname}")

        tilted_unfilt = m0.eval_tilted_quadratic_strip_bound(
            L,
            U,
            R_size,
            q_b2,
            mask=None,
            r_occ_set=None,
            min_block_size=4,
        )
        tilted_filt = m0.eval_tilted_quadratic_strip_bound(
            L,
            U,
            R_size,
            q_b2,
            mask=m7,
            r_occ_set=rocc["r_occ_set"],
            u_rough_primes=u_rough_z,
            min_block_size=4,
        )
        if tilted_unfilt["nonzero_singleton_cells_counted"] != 0 or tilted_filt["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError("T4 tilted strip singleton cell counted")

        total_tilted_ops += tilted_unfilt["counted_ops"] + tilted_filt["counted_ops"]

        # Verify #172 short-cell uniqueness, #013 wave shear witness, Factor-W_7 stride lock, and FLK-GUARD-03 R_{pd}
        short_chk = m0.check_odd_short_cell_uniqueness(q_b2[0], L, min(U, L + 2 * q_b2[0] - 1))
        rpd_chk = m0.bilinear_rpd_interval_count(L, U, S1_MODULI[0], S1_MODULI[1])
        ws_chk = m0.build_wave_shear_witness(m7.W_k, q_b2[0], R[0])
        q_test = q_b2[0]
        stride_chk = m0.factor_Wk_cofactor_stride_lock(
            q_test,
            m7,
            rocc["r_occ_set"],
            max(q_test, (L + q_test - 1) // q_test),
            U // q_test,
        )

        out[rname] = {
            "L": L,
            "U": U,
            "R_size": R_size,
            "q_band2_count": len(q_b2),
            "negative_control_axis_box": axis_box,
            "tilted_unfiltered": tilted_unfilt,
            "tilted_W7_filtered": tilted_filt,
            "bilinear_rpd_23_29": rpd_chk,
            "short_cell_check": short_chk,
            "wave_shear_sample": ws_chk,
            "stride_lock_sample": stride_chk,
            "nonzero_singleton_cells_counted": 0,
        }

    out["total_tilted_ops"] = total_tilted_ops
    return out


def _run_t5_case(
    N: int,
    z_base: int,
    q_mid_cut: int,
    regimes: dict[str, tuple[int, int]],
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
    q_b1: list[int],
    q_b2: list[int],
) -> dict:
    """T5: P38-PF01 Band-II zero-delta_mult verification & MacroStripCertificateV2 audit."""
    p38_chk = m0.verify_p38_pf01_band2_zero_delta_mult(N)
    b1_blocks = _chunk_non_singleton(q_b1, chunk_size=8, min_len=4)
    b2_blocks = _chunk_non_singleton(q_b2, chunk_size=16, min_len=4)

    regime_out: dict[str, dict] = {}
    for rname in ("micro", "mid", "wide"):
        L, U = regimes[rname]
        R = m0.build_rough_carrier(L, U, z_base, bank)
        r_set = set(R)
        dm = m0.compute_band1_and_crossband_delta_mult(L, U, R, q_b1, q_b2)
        if dm["delta_mult_within_band2"] != 0 or dm["cross_band_multi_hit_objects"] != 0:
            raise AssertionError(f"T5 unexpected Band-II or cross-band delta_mult at N={N}, {rname}")

        pre_strips: list[list[int]] = []
        trace_list: list[list[tuple[int, int]]] = []
        caps: list[int] = []
        native_inputs: list[set[int]] = []
        has_zero_cap = False

        for ps in b1_blocks + b2_blocks:
            pairs_ps: list[tuple[int, int]] = []
            for q in ps:
                u0 = (L + q - 1) // q
                if u0 < q:
                    u0 = q
                if (u0 & 1) == 0:
                    u0 += 1
                u1 = U // q
                for u in range(u0, u1 + 1, 2):
                    if (q * u) in r_set:
                        pairs_ps.append((q, u))
            cap_ps = len(pairs_ps)
            if cap_ps == 0:
                has_zero_cap = True
            pre_strips.append(ps)
            trace_list.append(pairs_ps)
            caps.append(cap_ps)
            native_inputs.append(set(ps))

        if not has_zero_cap:
            # Explicit zero-cap non-singleton block to exercise R48A-GUARD-M0-01
            z_blk = b2_blocks[0]
            pre_strips.append(z_blk)
            trace_list.append([])
            caps.append(0)
            native_inputs.append(set(z_blk))

        # Post-open composite list strictly after bounds are constructed
        post_open_composites = [x for x in R if not bank.is_prime_via_bank(x)]
        actual_primes = len(R) - len(post_open_composites)

        ms_v2 = m0.macro_strip_v2_eval_and_floor(
            R,
            pre_strips,
            trace_list,
            caps,
            delta_mult_certified=dm["delta_mult_total"],
            anchor=m7.W_k,
            eval_trace_fn=_eval_trace_checked,
            native_inputs=native_inputs,
            post_open_C_phys=post_open_composites,
        )
        if ms_v2["nonzero_singleton_cells_counted"] != 0:
            raise AssertionError("T5 MacroStripV2 nonzero singleton counted")
        if ms_v2["zero_cap_blocks_checked"] < 1:
            raise AssertionError("T5 MacroStripV2 failed to check a zero-cap block")
        if ms_v2["prime_floor"] > actual_primes:
            raise AssertionError("T5 MacroStripV2 prime_floor exceeds actual primes")

        regime_out[rname] = {
            "R_size": len(R),
            "delta_mult": dm,
            "macro_strip_v2": ms_v2,
            "post_open": {
                "actual_primes": actual_primes,
                "actual_composites": len(post_open_composites),
                "post_open_sound": True,
            },
            "nonzero_singleton_cells_counted": 0,
        }

    return {
        "p38_pf01_band2_zero_delta_mult": p38_chk,
        "regimes": regime_out,
    }


def _run_t6_case(
    N: int,
    z_base: int,
    regimes: dict[str, tuple[int, int]],
    bank: m0.StageBank,
) -> dict:
    """T6: 1-pass (23, 29) vs 2-pass (23, 29) -> (31, 37) 2-core re-peeling."""
    p1, q1, p2, q2 = S1_MODULI
    out: dict = {
        "moduli": {"p1": p1, "q1": q1, "p2": p2, "q2": q2},
    }
    total_initial_edges = 0

    for rname in ("micro", "wide"):
        L, U = regimes[rname]
        R = m0.build_rough_carrier(L, U, z_base, bank)
        peel = m0.peel_residual_cut_two_pass(R, p1=p1, q1=q1, p2=p2, q2=q2)
        if peel["pass1_to_pass2_delta"] != peel["res_2core_pass1"] - peel["res_2core_pass2"]:
            raise AssertionError("T6 pass1_to_pass2_delta mismatch")
        if peel["res_2core_pass2"] > peel["res_2core_pass1"] or peel["res_2core_pass1"] > peel["initial_edges"]:
            raise AssertionError("T6 2-core monotonicity violated")
        total_initial_edges += peel["initial_edges"]

        out[rname] = {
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

    out["total_initial_edges"] = total_initial_edges
    return out


def run_s1_sweep() -> dict:
    """Execute full S1 calibration sweep across N = [10_000, 25_000, 50_000]."""
    max_N = max(S1_N_LIST)
    bank = m0.StageBank(max_N + 16)
    masks = {k: m0.FrozenPrefixMask.build(k, prime_bank=bank) for k in S1_WK_LIST}
    m7 = masks[7]

    cases: dict[str, dict] = {}
    total_phi_calls = 0
    total_delta_calls = 0
    total_dinic_solves = 0
    total_tilted_ops = 0
    total_peel_edges = 0

    for N in S1_N_LIST:
        T = N * (N + 1)
        s_n = isqrt(N)
        hw_micro = 2 * s_n
        hw_mid = 8 * s_n
        z_base = 4 * s_n + 1
        q_mid_cut = m0.q_mid_cut_p38(N)

        L_wide = N * N + 1
        U_wide = N * N + 2 * N
        isqrt_U = isqrt(U_wide)
        if isqrt_U != N:
            raise AssertionError(f"Expected isqrt(N^2 + 2N) == N, got {isqrt_U} != {N}")

        regimes = {
            "micro": (max(L_wide, T - hw_micro), min(U_wide, T + hw_micro)),
            "mid": (max(L_wide, T - hw_mid), min(U_wide, T + hw_mid)),
            "wide": (L_wide, U_wide),
        }

        q_b1 = bank.bank_primes_in_range(z_base, q_mid_cut)
        q_b2 = bank.bank_primes_in_range(q_mid_cut, isqrt_U)
        u_rough_z = bank.bank_primes_in_range(m7.head_primes[-1], z_base)

        t1_out = {
            rname: _run_t1_regime(
                L,
                U,
                z_base,
                q_mid_cut,
                isqrt_U,
                bank,
                m7,
                q_b1,
                q_b2,
                u_rough_z,
            )
            for rname, (L, U) in regimes.items()
        }
        t2_out = _run_t2_case(N, regimes, bank, masks)
        t3_out = _run_t3_case(N, z_base, isqrt_U, regimes, bank, m7)
        t4_out = _run_t4_case(N, z_base, q_mid_cut, isqrt_U, regimes, bank, m7, q_b2, u_rough_z)
        t5_out = _run_t5_case(N, z_base, q_mid_cut, regimes, bank, m7, q_b1, q_b2)
        t6_out = _run_t6_case(N, z_base, regimes, bank)

        total_phi_calls += t2_out["total_phi_calls"]
        total_delta_calls += t2_out["total_delta_calls"]
        total_dinic_solves += t3_out["dinic_solves_count"]
        total_tilted_ops += t4_out["total_tilted_ops"]
        total_peel_edges += t6_out["total_initial_edges"]

        cases[str(N)] = {
            "N": N,
            "T": T,
            "hw_micro": hw_micro,
            "hw_mid": hw_mid,
            "z_base": z_base,
            "q_mid_cut": q_mid_cut,
            "isqrt_U": isqrt_U,
            "regimes": {
                rname: {"L": L, "U": U, "width": U - L + 1}
                for rname, (L, U) in regimes.items()
            },
            "T1": t1_out,
            "T2": t2_out,
            "T3": t3_out,
            "T4": t4_out,
            "T5": t5_out,
            "T6": t6_out,
        }

    results = {
        "shard": "S1",
        "N_list": list(S1_N_LIST),
        "theta_list": list(S1_THETA_LIST),
        "cases": cases,
    }

    native_ops = {
        "stage_bank_primes": len(bank.primes),
        "frozen_prefix_phi_calls": total_phi_calls,
        "frozen_prefix_delta_calls": total_delta_calls,
        "dinic_verified_solves": total_dinic_solves,
        "tilted_strip_counted_ops": total_tilted_ops,
        "peel_two_pass_total_edges": total_peel_edges,
    }
    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 Shard S1 Small Calibration Sweep")
    parser.add_argument(
        "--receipt",
        default=str(LAB_DIR / "r49_s1_receipt.json"),
        help="Output path for S1 receipt JSON",
    )
    args = parser.parse_args(argv)

    t0_ns = time.monotonic_ns()
    out = run_s1_sweep()
    dt_ms = (time.monotonic_ns() - t0_ns) // 1_000_000

    receipt = m0.write_eft_receipt(
        args.receipt,
        "probe_r49_s1_small_calibration_sweep.py",
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=True,
    )
    print(
        f"S1_SWEEP PASS | cases={len(S1_N_LIST)} | dt_ms={dt_ms} | "
        f"results_sha256={receipt['results_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
