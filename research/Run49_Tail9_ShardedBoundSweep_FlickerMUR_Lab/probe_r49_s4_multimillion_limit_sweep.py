#!/usr/bin/env python3
"""
Run 49 Stage-1 Shard S4: Multimillion-Scale Tail-9 & W_7 Flicker Bound Sweep (N = 5M, 10M).

Pure Python 3 exact-integer probe (NFF-LAW-2c+ compliant: zero float, zero /,
zero **, zero pow(), zero gcd/lcm, zero Euclidean while loops, zero variable-step
slices, zero flat LPF/SPF tables, pure-ASCII zero-float deterministic JSON).

Imports ONLY stdlib + run49_flicker_coset_engine (M0).
"""
from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run49_flicker_coset_engine as m0


N_LIST = [5_000_000, 10_000_000]
THETA_LIST = [79, 127, 181, 251]
GPF_BIN_SIZES = [4, 8]
S4_REGIME_TAG = "W7_tiled_segmented_wide_I_N_exact_plus_micro_mid_full_T1_to_T6"


def _post_open_composite_partition(
    L: int,
    U: int,
    R_carrier: list[int],
    q_b1: list[int],
    q_b2: list[int],
) -> dict:
    """
    Post-open exact classification of z_base-rough R_carrier into Band-I-only,
    Band-II-only (pure semiprimes under P38-PF01), cross-band triprimes, and
    actual primes (zero O(N) per-element primality trial loop).
    """
    r_set = set(R_carrier)
    m_b1: dict[int, int] = {}
    m_b2: dict[int, int] = {}

    for q in q_b1:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u in range(u0, u1 + 1, 2):
            x = q * u
            if x in r_set:
                m_b1[x] = m_b1.get(x, 0) + 1

    for q in q_b2:
        u0 = (L + q - 1) // q
        if u0 < q:
            u0 = q
        if (u0 & 1) == 0:
            u0 += 1
        u1 = U // q
        for u in range(u0, u1 + 1, 2):
            x = q * u
            if x in r_set:
                m_b2[x] = m_b2.get(x, 0) + 1

    c_phys = set(m_b1.keys()) | set(m_b2.keys())
    cross = sum(1 for x in m_b1 if x in m_b2)
    b1_only = len(m_b1) - cross
    b2_only = len(m_b2) - cross
    actual_primes = len(R_carrier) - len(c_phys)
    return {
        "R_size": len(R_carrier),
        "band1_only_composites": b1_only,
        "band2_only_composites": b2_only,
        "cross_band_triprimes": cross,
        "total_composites": len(c_phys),
        "actual_primes": actual_primes,
        "c_phys": c_phys,
    }


def _wide_w7_segmented_eval(
    N: int,
    z_base: int,
    q_mid_cut: int,
    bank: m0.StageBank,
    m7: m0.FrozenPrefixMask,
) -> dict:
    """
    Exact W_7-tiled segmented Band-I / Band-II evaluation across full I_N = [N^2 + 1, N^2 + 2*N].
    Source-only Band-I / Band-II hit accounting + P37-B multiplicity balance + post-open split.
    """
    L_w = N * N + 1
    U_w = N * N + 2 * N
    W7 = m7.W_k
    w7_comp = bytearray(0 if v == 1 else 1 for v in m7.unit_mask)

    max_head_w7 = m7.head_primes[-1]
    head_rest = bank.bank_primes_in_range(max_head_w7, z_base)
    q_b1 = bank.bank_primes_in_range(z_base, q_mid_cut)
    q_b2 = bank.bank_primes_in_range(q_mid_cut, N)

    chunk = 20 * W7
    r_cnt = 0
    b1_hits = 0
    b2_hits = 0
    b1_only_cnt = 0
    b2_only_cnt = 0
    cross_cnt = 0
    dm_b1_only = 0
    dm_b2_within = 0
    dm_total = 0

    cur = L_w
    while cur <= U_w:
        hi = min(U_w, cur + chunk - 1)
        span = hi - cur + 1
        r0 = cur % W7
        if r0 + span <= W7:
            is_h = bytearray(w7_comp[r0 : r0 + span])
        else:
            tail = W7 - r0
            full_reps = (span - tail) // W7
            rem = (span - tail) % W7
            is_h = bytearray(w7_comp[r0:])
            if full_reps:
                is_h.extend(w7_comp * full_reps)
            if rem:
                is_h.extend(w7_comp[:rem])

        for q in head_rest:
            u0 = (cur + q - 1) // q
            if u0 < 2:
                u0 = 2
            u1 = hi // q
            for u in range(u0, u1 + 1):
                is_h[q * u - cur] = 1

        r_cnt += is_h.count(0)

        b1_m = bytearray(span)
        b2_m = bytearray(span)
        hit_positions: list[int] = []

        for q in q_b1:
            u0 = (cur + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = hi // q
            for u in range(u0, u1 + 1, 2):
                idx = q * u - cur
                if is_h[idx] == 0:
                    if b1_m[idx] == 0 and b2_m[idx] == 0:
                        hit_positions.append(idx)
                    b1_m[idx] += 1
                    b1_hits += 1

        for q in q_b2:
            u0 = (cur + q - 1) // q
            if u0 < q:
                u0 = q
            if (u0 & 1) == 0:
                u0 += 1
            u1 = hi // q
            for u in range(u0, u1 + 1, 2):
                idx = q * u - cur
                if is_h[idx] == 0:
                    if b1_m[idx] == 0 and b2_m[idx] == 0:
                        hit_positions.append(idx)
                    b2_m[idx] += 1
                    b2_hits += 1

        for idx in hit_positions:
            c1 = b1_m[idx]
            c2 = b2_m[idx]
            if c1 > 0 and c2 > 0:
                cross_cnt += 1
            elif c1 > 0:
                b1_only_cnt += 1
            else:
                b2_only_cnt += 1
            if c1 >= 2:
                dm_b1_only += c1 - 1
            if c2 >= 2:
                dm_b2_within += c2 - 1
            if c1 + c2 >= 2:
                dm_total += c1 + c2 - 1

        cur = hi + 1

    if dm_b2_within != 0:
        raise AssertionError(f"P38-PF01 violated on wide I_N at N={N}: dm_b2_within={dm_b2_within}")

    # Prefix-folded W_7 Band-II source cap via O(1) D_k(u0, u1) per Band-II prime
    w7_band2_dk_cap = 0
    for q in q_b2:
        u0 = (L_w + q - 1) // q
        if u0 < q:
            u0 = q
        u1 = U_w // q
        if u0 <= u1:
            w7_band2_dk_cap += m7.D_k(u0, u1)

    total_composites = b1_only_cnt + b2_only_cnt + cross_cnt
    actual_primes = r_cnt - total_composites

    floor_b1_credit_only = max(0, r_cnt - (b1_hits + b2_hits - dm_b1_only))
    floor_full_p37b = max(0, r_cnt - (b1_hits + b2_hits - dm_total))
    if floor_b1_credit_only > actual_primes or floor_full_p37b != actual_primes:
        raise AssertionError(f"Wide I_N floor soundness mismatch at N={N}")

    return {
        "L": L_w,
        "U": U_w,
        "width": U_w - L_w + 1,
        "W_k": W7,
        "R_size": r_cnt,
        "band1_hits": b1_hits,
        "band2_hits": b2_hits,
        "delta_mult_band1_only": dm_b1_only,
        "delta_mult_within_band2": dm_b2_within,
        "delta_mult_total": dm_total,
        "w7_band2_dk_source_cap": w7_band2_dk_cap,
        "forecast_floor_b1_credit_only": floor_b1_credit_only,
        "forecast_floor_b1_credit_ppm": (floor_b1_credit_only * 1_000_000) // r_cnt,
        "forecast_floor_full_p37b": floor_full_p37b,
        "forecast_floor_full_p37b_ppm": (floor_full_p37b * 1_000_000) // r_cnt,
        "post_open": {
            "band1_only_composites": b1_only_cnt,
            "band2_only_composites": b2_only_cnt,
            "cross_band_triprimes": cross_cnt,
            "total_composites": total_composites,
            "actual_primes": actual_primes,
        },
    }


def _build_macro_strip_v2_on_regime(
    L: int,
    U: int,
    R: list[int],
    q_b1: list[int],
    q_b2: list[int],
    dm_info: dict,
    c_phys: set[int],
    anchor_W: int,
) -> dict:
    """Build non-singleton MacroStripCertificateV2 including explicit zero-cap block."""
    r_set = set(R)
    q_all = q_b1 + q_b2
    pre_strips: list[list[int]] = []
    trace_list: list[list[tuple[int, int]]] = []
    caps: list[int] = []

    block_size = 128
    idx = 0
    n_q = len(q_all)
    while idx < n_q:
        nxt = min(n_q, idx + block_size)
        if n_q - nxt < 4:
            nxt = n_q
        ps = q_all[idx:nxt]
        idx = nxt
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
        pre_strips.append(ps)
        trace_list.append(pairs_ps)
        caps.append(len(pairs_ps))

    # Append explicit zero-cap non-singleton block to enforce R48A-GUARD-M0-01
    if len(q_b2) >= 4:
        pre_strips.append(q_b2[:4])
        trace_list.append([])
        caps.append(0)

    res_full = m0.macro_strip_v2_eval_and_floor(
        R,
        pre_strips,
        trace_list,
        caps,
        delta_mult_certified=dm_info["delta_mult_total"],
        anchor=anchor_W,
        post_open_C_phys=c_phys,
    )
    res_b1_only = m0.macro_strip_v2_eval_and_floor(
        R,
        pre_strips,
        trace_list,
        caps,
        delta_mult_certified=dm_info["delta_mult_band1_only"],
        anchor=anchor_W,
        post_open_C_phys=c_phys,
    )
    return {
        "blocks_count": res_full["blocks_count"],
        "min_pre_strip_len": res_full["min_pre_strip_len"],
        "nonzero_singleton_cells_counted": res_full["nonzero_singleton_cells_counted"],
        "zero_cap_blocks_checked": res_full["zero_cap_blocks_checked"],
        "r48a_guard_m0_01_ok": res_full["r48a_guard_m0_01_ok"],
        "wave_shear_conserved": res_full["wave_shear_conserved"],
        "sum_caps": res_full["sum_caps"],
        "delta_mult_band1_only": dm_info["delta_mult_band1_only"],
        "delta_mult_within_band2": dm_info["delta_mult_within_band2"],
        "delta_mult_total": dm_info["delta_mult_total"],
        "cross_band_multi_hit_objects": dm_info["cross_band_multi_hit_objects"],
        "net_cap_b1_credit_only": res_b1_only["net_cap"],
        "prime_floor_b1_credit_only": res_b1_only["prime_floor"],
        "net_cap_full_p37b": res_full["net_cap"],
        "prime_floor_full_p37b": res_full["prime_floor"],
    }


def run_s4_sweep() -> dict:
    bank = m0.StageBank(max(N_LIST))
    masks = {
        4: m0.FrozenPrefixMask.build(4, prime_bank=bank),
        6: m0.FrozenPrefixMask.build(6, prime_bank=bank),
        7: m0.FrozenPrefixMask.build(7, prime_bank=bank),
    }
    m7 = masks[7]

    cases: dict[str, dict] = {}
    native_ops: dict[str, int] = {
        "stage_bank_primes": len(bank.primes),
        "t2_delta_evals_total": 0,
        "t3_dinic_solves_total": 0,
        "t4_tilted_ops_total": 0,
        "t5_macro_v2_blocks_total": 0,
        "t6_two_pass_peels_total": 0,
    }

    expected_micro_R = {5_000_000: 547, 10_000_000: 733}

    for N in N_LIST:
        T = N * (N + 1)
        sN = isqrt(N)
        hw_micro = 2 * sN
        hw_mid = 8 * sN
        z_base = 4 * sN + 1
        q_mid_cut = m0.q_mid_cut_p38(N)

        q_b1 = bank.bank_primes_in_range(z_base, q_mid_cut)
        q_b2 = bank.bank_primes_in_range(q_mid_cut, N)
        q_all = bank.bank_primes_in_range(z_base, N)

        regimes_lu = {
            "micro": (T - hw_micro, T + hw_micro, hw_micro),
            "mid": (T - hw_mid, T + hw_mid, hw_mid),
        }

        carriers: dict[str, list[int]] = {}
        rocc_w7: dict[str, dict] = {}
        post_open_map: dict[str, dict] = {}
        dm_map: dict[str, dict] = {}

        for rname, (L, U, _hw) in regimes_lu.items():
            R = m0.build_rough_carrier(L, U, z_base, bank)
            if rname == "micro" and len(R) != expected_micro_R[N]:
                raise AssertionError(
                    f"Micro |R| mismatch at N={N}: got {len(R)}, expected {expected_micro_R[N]}"
                )
            carriers[rname] = R
            rocc_w7[rname] = m0.compute_R_occ(R, m7)
            dm_map[rname] = m0.compute_band1_and_crossband_delta_mult(L, U, R, q_b1, q_b2)
            if dm_map[rname]["delta_mult_within_band2"] != 0:
                raise AssertionError(f"Non-zero Band-II internal delta_mult at N={N}, {rname}")
            post_open_map[rname] = _post_open_composite_partition(L, U, R, q_b1, q_b2)

        # -------------------------------------------------------------------
        # T1: (micro, mid, wide) bound sweep at z_base = 4*isqrt(N) + 1
        # -------------------------------------------------------------------
        t1_out: dict[str, dict] = {}
        t3_zbase_cache: dict[str, dict] = {}
        t4_out: dict[str, dict] = {}

        for rname, (L, U, hw) in regimes_lu.items():
            R = carriers[rname]
            rocc = rocc_w7[rname]
            dm = dm_map[rname]
            po = post_open_map[rname]

            # Z_base Dinic W_7-filtered (gpf_bin_size in [4, 8])
            zb_bins: dict[str, dict] = {}
            for bs in GPF_BIN_SIZES:
                d_un = m0.eval_ordinal_gpf_dinic_cut(
                    L, U, R, q_all, mask=m7, r_occ_set=rocc["r_occ_set"],
                    gpf_bin_size=bs, flicker_filter=False, delta_mult_credit=0,
                )
                d_fl = m0.eval_ordinal_gpf_dinic_cut(
                    L, U, R, q_all, mask=m7, r_occ_set=rocc["r_occ_set"],
                    gpf_bin_size=bs, flicker_filter=True, delta_mult_credit=0,
                )
                d_fl_p37 = m0.eval_ordinal_gpf_dinic_cut(
                    L, U, R, q_all, mask=m7, r_occ_set=rocc["r_occ_set"],
                    gpf_bin_size=bs, flicker_filter=True, delta_mult_credit=dm["delta_mult_total"],
                )
                native_ops["t3_dinic_solves_total"] += 3
                if d_un["verified_cut"] != d_un["max_flow"] or d_fl["verified_cut"] != d_fl["max_flow"]:
                    raise AssertionError("Dinic verified_cut != max_flow")
                if d_fl["floor"] > po["actual_primes"] or d_fl_p37["floor"] > po["actual_primes"]:
                    raise AssertionError("Dinic floor exceeded post-open actual_primes")
                zb_bins[str(bs)] = {
                    "unfiltered": d_un,
                    "w7_filtered": d_fl,
                    "w7_filtered_p37b_credit": d_fl_p37,
                }
            t3_zbase_cache[rname] = zb_bins

            # T4: Axis-box negative control vs #172 tilted quadratic strip + R_{pd}
            ax = m0.eval_naive_axis_box_bound(L, U, len(R), q_b2, box_size=2)
            if ax["floor"] != 0:
                raise AssertionError(f"R75-GUARD-AXIS-BOX expected floor == 0 at N={N} {rname}")
            til = m0.eval_tilted_quadratic_strip_bound(
                L, U, len(R), q_b2, mask=m7, r_occ_set=rocc["r_occ_set"], min_block_size=4
            )
            if til["floor"] <= 0 or til["nonzero_singleton_cells_counted"] != 0:
                raise AssertionError(f"Tilted strip failed at N={N} {rname}")
            native_ops["t4_tilted_ops_total"] += til["counted_ops"]
            short_chk = m0.check_odd_short_cell_uniqueness(q_b2[0], L, U)
            rpd_23_29 = m0.bilinear_rpd_interval_count(L, U, 23, 29)
            rpd_31_37 = m0.bilinear_rpd_interval_count(L, U, 31, 37)

            t4_out[rname] = {
                "axis_box_negative_control": ax,
                "tilted_quadratic_strip_band2": til,
                "short_cell_uniqueness": short_chk,
                "bilinear_rpd_23_29": rpd_23_29,
                "bilinear_rpd_31_37": rpd_31_37,
            }

            dinic_floor = zb_bins["4"]["w7_filtered"]["floor"]
            dinic_p37_floor = zb_bins["4"]["w7_filtered_p37b_credit"]["floor"]
            t1_out[rname] = {
                "L": L,
                "U": U,
                "halfwidth": hw,
                "R_size": len(R),
                "forecast_floor": dinic_floor,
                "floor_ppm": (dinic_floor * 1_000_000) // len(R),
                "forecast_floor_p37b_credit": dinic_p37_floor,
                "floor_p37b_credit_ppm": (dinic_p37_floor * 1_000_000) // len(R),
                "tilted_band2_floor": til["floor"],
                "tilted_band2_floor_ppm": (til["floor"] * 1_000_000) // len(R),
                "post_open": {
                    "band1_only_composites": po["band1_only_composites"],
                    "band2_only_composites": po["band2_only_composites"],
                    "cross_band_triprimes": po["cross_band_triprimes"],
                    "total_composites": po["total_composites"],
                    "actual_primes": po["actual_primes"],
                },
            }

        t1_out["wide"] = _wide_w7_segmented_eval(N, z_base, q_mid_cut, bank, m7)

        # -------------------------------------------------------------------
        # T2: Head-cutoff z & FrozenPrefixMask W_k sweep on micro & mid
        # -------------------------------------------------------------------
        z_sweep_vals = [2 * sN + 1, 4 * sN + 1, 8 * sN + 1]
        t2_out: dict[str, dict] = {}
        for rname, (L, U, _hw) in regimes_lu.items():
            r_t2: dict[str, dict] = {}
            is_micro = rname == "micro"
            # Pre-build carriers and clearRows sweeps per z
            z_carriers: dict[int, list[int]] = {}
            z_clear_rows: dict[int, dict] = {}
            for z in z_sweep_vals:
                Rz = m0.build_rough_carrier(L, U, z, bank)
                z_carriers[z] = Rz
                next_primes = bank.bank_primes_in_range(z, z + 200)[:5]
                cr_sw = m0.clear_rows_sweep(Rz, next_primes, apply_square_onset=True)
                z_clear_rows[z] = {
                    "primes_promoted": next_primes,
                    "initial_count": cr_sw["initial_count"],
                    "final_count": cr_sw["final_count"],
                    "total_removed": cr_sw["total_removed"],
                    "total_contraction_ppm": cr_sw["total_contraction_ppm"],
                    "steps_count": cr_sw["steps_count"],
                }

            # Evaluate per W_k across z (fresh memo on micro; incremental memo across z on mid)
            wk_grid: dict[str, dict[str, dict]] = {str(k): {} for k in (4, 6, 7)}
            for k in (4, 6, 7):
                mk = masks[k]
                if not is_micro:
                    mk.reset_counters(clear_memo=True)
                for z in z_sweep_vals:
                    if is_micro:
                        mk.reset_counters(clear_memo=True)
                    else:
                        mk.reset_counters(clear_memo=False)
                    k_z = bank.pi_count(z)
                    delta_cnt = mk.delta(L, U, k_z)
                    Rz = z_carriers[z]
                    if delta_cnt != len(Rz):
                        raise AssertionError(
                            f"T2 delta mismatch N={N} {rname} W_{k} z={z}: {delta_cnt} != {len(Rz)}"
                        )
                    rocc_k = m0.compute_R_occ(Rz, mk)
                    native_ops["t2_delta_evals_total"] += 1
                    wk_grid[str(k)][str(z)] = {
                        "R_size": len(Rz),
                        "delta_count": delta_cnt,
                        "phi_calls": mk.phi_calls,
                        "delta_calls": mk.delta_calls,
                        "memo_mode": "fresh_per_z" if is_micro else "incremental_across_z",
                        "W_k": mk.W_k,
                        "phi_W": mk.phi_W,
                        "R_occ_count": rocc_k["r_occ_count"],
                        "R_occ_sparsity_ppm": rocc_k["ratio_ppm"],
                    }

            for z in z_sweep_vals:
                r_t2[str(z)] = {
                    "z": z,
                    "R_size": len(z_carriers[z]),
                    "clear_rows_sweep": z_clear_rows[z],
                    "by_Wk": {str(k): wk_grid[str(k)][str(z)] for k in (4, 6, 7)},
                }
            t2_out[rname] = r_t2

        # -------------------------------------------------------------------
        # T3: Adaptive phase cutoff theta in theta_list & z_base Dinic cuts
        # -------------------------------------------------------------------
        t3_out: dict[str, dict] = {}
        for rname, (L, U, _hw) in regimes_lu.items():
            th_dict: dict[str, dict] = {}
            for th in THETA_LIST:
                R_th = m0.build_rough_carrier(L, U, th, bank)
                rocc_th = m0.compute_R_occ(R_th, m7)
                q_th = bank.bank_primes_in_range(th, N)
                bins_dict: dict[str, dict] = {}
                for bs in GPF_BIN_SIZES:
                    d_un = m0.eval_ordinal_gpf_dinic_cut(
                        L, U, R_th, q_th, mask=m7, r_occ_set=rocc_th["r_occ_set"],
                        gpf_bin_size=bs, flicker_filter=False, delta_mult_credit=0,
                    )
                    d_fl = m0.eval_ordinal_gpf_dinic_cut(
                        L, U, R_th, q_th, mask=m7, r_occ_set=rocc_th["r_occ_set"],
                        gpf_bin_size=bs, flicker_filter=True, delta_mult_credit=0,
                    )
                    native_ops["t3_dinic_solves_total"] += 2
                    if (
                        d_un["verified_cut"] != d_un["max_flow"]
                        or d_fl["verified_cut"] != d_fl["max_flow"]
                        or d_un["nonzero_singleton_cells_counted"] != 0
                        or d_fl["nonzero_singleton_cells_counted"] != 0
                    ):
                        raise AssertionError(f"T3 Dinic invariant failed at N={N} {rname} theta={th}")
                    if d_fl["max_flow"] > d_un["max_flow"] or d_fl["floor"] < d_un["floor"]:
                        raise AssertionError(f"T3 Flicker filter failed to tighten at N={N} {rname} theta={th}")
                    bins_dict[str(bs)] = {
                        "unfiltered": d_un,
                        "w7_filtered": d_fl,
                    }
                th_dict[str(th)] = {
                    "theta": th,
                    "R_theta_size": len(R_th),
                    "R_occ_W7_count": rocc_th["r_occ_count"],
                    "R_occ_W7_sparsity_ppm": rocc_th["ratio_ppm"],
                    "by_gpf_bin_size": bins_dict,
                }
            t3_out[rname] = {
                "by_theta": th_dict,
                "z_base": {
                    "z_base": z_base,
                    "R_size": len(carriers[rname]),
                    "by_gpf_bin_size": t3_zbase_cache[rname],
                },
            }

        # -------------------------------------------------------------------
        # T5: P38-PF01 Band-II zero Delta_mult & P37-B MacroStripCertificateV2
        # -------------------------------------------------------------------
        p38_chk = m0.verify_p38_pf01_band2_zero_delta_mult(N)
        t5_regimes: dict[str, dict] = {}
        for rname, (L, U, _hw) in regimes_lu.items():
            ms_info = _build_macro_strip_v2_on_regime(
                L, U, carriers[rname], q_b1, q_b2, dm_map[rname], post_open_map[rname]["c_phys"], m7.W_k
            )
            native_ops["t5_macro_v2_blocks_total"] += ms_info["blocks_count"]
            t5_regimes[rname] = ms_info

        t5_out = {
            "p38_pf01": p38_chk,
            "micro": t5_regimes["micro"],
            "mid": t5_regimes["mid"],
            "wide_summary": {
                "R_size": t1_out["wide"]["R_size"],
                "band1_hits": t1_out["wide"]["band1_hits"],
                "band2_hits": t1_out["wide"]["band2_hits"],
                "delta_mult_band1_only": t1_out["wide"]["delta_mult_band1_only"],
                "delta_mult_within_band2": t1_out["wide"]["delta_mult_within_band2"],
                "delta_mult_total": t1_out["wide"]["delta_mult_total"],
                "prime_floor_b1_credit_only": t1_out["wide"]["forecast_floor_b1_credit_only"],
                "prime_floor_full_p37b": t1_out["wide"]["forecast_floor_full_p37b"],
            },
        }

        # -------------------------------------------------------------------
        # T6: 1-Pass vs 2-Pass 2-Core Re-Peeling (23, 29) -> (31, 37)
        # -------------------------------------------------------------------
        t6_out: dict[str, dict] = {}
        for rname in ("micro", "mid"):
            peel = m0.peel_residual_cut_two_pass(carriers[rname], p1=23, q1=29, p2=31, q2=37)
            native_ops["t6_two_pass_peels_total"] += 1
            t6_out[rname] = {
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

        cases[str(N)] = {
            "N": N,
            "T": T,
            "isqrt_N": sN,
            "z_base": z_base,
            "q_mid_cut": q_mid_cut,
            "hw_micro": hw_micro,
            "hw_mid": hw_mid,
            "t1": t1_out,
            "t2": t2_out,
            "t3": t3_out,
            "t4": t4_out,
            "t5": t5_out,
            "t6": t6_out,
        }

    # Explicit N=10M summary anchors for Stage-2 synthesis & cross-check
    c5 = cases["5000000"]
    c10 = cases["10000000"]
    results = {
        "shard": "S4",
        "N_list": list(N_LIST),
        "theta_list": list(THETA_LIST),
        "s4_regime_tag": S4_REGIME_TAG,
        "uniform_all_N_legendre_closed": False,
        "nonzero_singleton_cells_counted": 0,
        "s4_N5M_micro_R": c5["t1"]["micro"]["R_size"],
        "s4_N10M_micro_R": c10["t1"]["micro"]["R_size"],
        "s4_N10M_wideshell_or_midband_floor": c10["t1"]["wide"]["forecast_floor_b1_credit_only"],
        "s4_N10M_midband_floor": c10["t1"]["mid"]["forecast_floor"],
        "s4_N10M_wideshell_floor_full_p37b": c10["t1"]["wide"]["forecast_floor_full_p37b"],
        "cases": cases,
    }
    return {"results": results, "native_operator_receipts": native_ops}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run 49 S4 Multimillion Limit Sweep")
    parser.add_argument(
        "--receipt",
        default=str(Path(__file__).resolve().parent / "r49_s4_receipt.json"),
        help="Output receipt JSON path",
    )
    args = parser.parse_args(argv)

    t0_ns = time.monotonic_ns()
    out = run_s4_sweep()
    receipt = m0.write_eft_receipt(
        args.receipt,
        "probe_r49_s4_multimillion_limit_sweep.py",
        out["results"],
        out["native_operator_receipts"],
        all_checks_ok=True,
    )
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    c5 = out["results"]["cases"]["5000000"]
    c10 = out["results"]["cases"]["10000000"]
    print(
        f"S4 PASS | elapsed_ms={elapsed_ms} | "
        f"5M_micro_R={c5['t1']['micro']['R_size']} | "
        f"10M_micro_R={c10['t1']['micro']['R_size']} | "
        f"10M_wide_floor_b1={c10['t1']['wide']['forecast_floor_b1_credit_only']} | "
        f"10M_mid_floor={c10['t1']['mid']['forecast_floor']} | "
        f"results_sha256={receipt['results_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
