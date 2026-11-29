#!/usr/bin/env python3
"""
Probe V4_P4 (Native Prime Source + FPSK Rejection Gates + Full 6-Rail Mixed Burau):
Unified RH/GRH Attack-Plan Countercases & Obstruction Map (`V4-GUARD-1`..`V4-GUARD-9`):
  - `V4-GUARD-1`: Bandwidth vs Prime-Horizon Tradeoff + actual omitted arithmetic tail `1001..4000`.
  - `V4-GUARD-2`: Quarter-Turn Monodromy Local Model `exp(-2*pi)` vs Pythagorean pair (`1.0`)
    + convergent nonvanishing Euler factor `H_reg(s)` at `s = 0.6 + 6.02095i`.
  - `V4-GUARD-3`: Consolidated 2D physical generator locks (`2,460/6,241`, `5` `Q2` `Omega=5`
    leaks rejected, `(3,4)` pulse erasure under `(2,1)->(1,2)`).
  - `V4-GUARD-4`: 2D Band-3 Disjoint LPF Semiprimes (`445 P_B + 17 SQ_A = 462`).
  - `V4-GUARD-5`: Dedekind `s=1/2` pole, `D=23` `(2,0,1)^3=(8,6,1)`, 2D 50-slot toroidal MUR
    (`240 vs 568`), AND **all 6 even rails** of cyclic Lean Burau on `W = 30` (`E = 30..40`,
    shielded `K=8, E_quad=132` + mixed `E=32 -> K=3, E_quad=324`) and `W = 210` (`E = 210..220`,
    shielded `K=48, E_quad=1132` + mixed `E=212 -> K=15, E_quad=3708`)!
  - `V4-GUARD-6`: Astra Decisive Norm-25 Swap Rejection Gate (`(5,0)` P_B <-> `(3,4)` SQ_A):
    radial norm+phase blind, while physical reconstruction, composite `FPSK` species hemisphere
    (`90 deg` jump), AND per-channel `FPSK` clocks at `(5,0)` vs `(3,4)` immediately reject both!
  - `V4-GUARD-9` (NEW): `FPSK` Conjugate Split-Source Swap Rejection Gate (`(1,2)` <-> `(2,1)`):
    real-axis `y = 0` scan is blind, while `y = 1` row-shift phase-keying immediately separates
    `slope = 3` vs `slope = 2` (mod 5) and `18` vs `7` (mod 25)!
"""

from __future__ import annotations

import math
from collections import Counter
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import (
    FPSKRowClock,
    Int2,
    b_pulse_gauss,
    b_pulse_z,
    classify_coarse_9,
    coprime_gauss_by_primes,
    coprime_z_by_primes,
    fpsk_species_hemisphere_coords,
    gauss_add,
    gauss_flat,
    gauss_mul,
    gauss_norm,
    gauss_primary_decompose,
    gauss_quadrant,
    gauss_sub,
    ideal_mul_hnf,
    is_valid_ideal_hnf,
    verify_gauss_physical_reconstruction,
    voronoi_tile_gauss,
)


def _cyclic_gaps_from_indices(span_n: int, indices: List[int]) -> List[int]:
    if not indices:
        return []
    if len(indices) == 1:
        return [span_n]
    gaps = [indices[i + 1] - indices[i] for i in range(len(indices) - 1)]
    gaps.append(span_n + indices[0] - indices[-1])
    return gaps


def _cyclic_burau_escape_loop_check(
    w_prim: int, prim_primes: List[int], e_target: int
) -> Dict[str, object]:
    surv = [
        a
        for a in range(1, w_prim)
        if coprime_z_by_primes(prim_primes, a) and coprime_z_by_primes(prim_primes, e_target - a)
    ]
    k_cnt = len(surv)
    expected_k = math.prod(p - (1 if b_pulse_z(p, e_target) == 1 else 2) for p in prim_primes)
    assert k_cnt == expected_k
    gaps = _cyclic_gaps_from_indices(w_prim, surv)
    assert sum(gaps) == w_prim and len(gaps) == k_cnt
    e_quad = sum(d * d for d in gaps)
    assert w_prim * w_prim <= k_cnt * e_quad
    cs_floor = math.ceil((w_prim * w_prim) / e_quad)
    return {
        "W": w_prim,
        "E": e_target,
        "rail_mod12": e_target % 12,
        "K_cyclic": k_cnt,
        "E_quad_cyclic": e_quad,
        "cs_floor_cyclic": cs_floor,
        "tightness": cs_floor / k_cnt,
        "headroom": 1.0 - e_quad / (w_prim * w_prim),
    }


def _toroidal_mur_50_check() -> Dict[str, object]:
    tile_reim = voronoi_tile_gauss((-5, 5))
    tile_norm = sorted(tile_reim, key=lambda z: (gauss_norm(z), z[0], z[1]))
    ps50: List[Int2] = [(1, 1), (1, 2), (2, 1)]
    out: Dict[str, object] = {}
    for label, anc in (("A_0_0", (0, 0)), ("A_1_2", (1, 2)), ("A_2_1", (2, 1)), ("A_1_0", (1, 0))):
        idx_r = [
            i
            for i, r in enumerate(tile_reim)
            if coprime_gauss_by_primes(ps50, gauss_sub(anc, r))
            and coprime_gauss_by_primes(ps50, gauss_add(anc, r))
        ]
        idx_n = [
            i
            for i, r in enumerate(tile_norm)
            if coprime_gauss_by_primes(ps50, gauss_sub(anc, r))
            and coprime_gauss_by_primes(ps50, gauss_add(anc, r))
        ]
        er = sum(d * d for d in _cyclic_gaps_from_indices(50, idx_r))
        en = sum(d * d for d in _cyclic_gaps_from_indices(50, idx_n))
        out[label] = {"reim_E_quad": er, "norm_E_quad": en}
    assert out["A_0_0"] == {"reim_E_quad": 240, "norm_E_quad": 568}
    assert out["A_1_2"] == {"reim_E_quad": 264, "norm_E_quad": 362}
    assert out["A_2_1"] == {"reim_E_quad": 266, "norm_E_quad": 356}
    assert out["A_1_0"] == {"reim_E_quad": 504, "norm_E_quad": 568}
    return out


def run_v4_p4(rat_data: Dict[str, object], gauss_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]
    species14_map: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # V4-GUARD-1: Bandwidth vs Prime-Horizon Tradeoff + Actual Omitted Arithmetic Tail (1001..4000)
    # -----------------------------------------------------------------------
    ss_flags_1d: List[bool] = rat_data["single_source_flicker"]  # type: ignore[assignment]
    ss_base_1d: List[int] = rat_data["single_source_base"]  # type: ignore[assignment]
    gamma1_zeta = 14.134725141734695
    tradeoff_rows: List[Dict[str, object]] = []
    for sw in (1.0, 0.5, 0.25):
        lx = math.log(1000)
        tail_weight = math.exp(-0.5 * (sw * lx) ** 2)
        scale = (math.sqrt(2.0 * math.pi) * sw) / math.pi
        omitted_signed = 0.0
        omitted_unsigned = 0.0
        for n in range(1001, 4001):
            if ss_flags_1d[n]:
                u = math.log(n)
                term = (
                    -scale
                    * (math.log(ss_base_1d[n]) / math.sqrt(n))
                    * math.exp(-0.5 * (sw * u) ** 2)
                    * math.cos(gamma1_zeta * u)
                )
                omitted_signed += term
                omitted_unsigned += abs(term)
        tradeoff_rows.append(
            {
                "sigma_w": sw,
                "X_cut": 1000,
                "gaussian_weight_at_1000": tail_weight,
                "actual_omitted_arith_signed_1001_to_4000": omitted_signed,
                "actual_omitted_arith_unsigned_1001_to_4000": omitted_unsigned,
            }
        )
    assert tradeoff_rows[2]["actual_omitted_arith_unsigned_1001_to_4000"] > 10.0 * tradeoff_rows[1]["actual_omitted_arith_unsigned_1001_to_4000"]
    assert tradeoff_rows[2]["actual_omitted_arith_unsigned_1001_to_4000"] > 1e6 * tradeoff_rows[0]["actual_omitted_arith_unsigned_1001_to_4000"]

    # -----------------------------------------------------------------------
    # V4-GUARD-2: Quarter-Turn Local Model Monodromy + Convergent Nonvanishing Euler Factor H_reg(s)
    # -----------------------------------------------------------------------
    chi4_seq = [0, 1, 0, -1]
    with mp.workdps(30):
        def k_qi(s):
            return mp.zeta(s) * mp.dirichlet(s, chi4_seq)

        rho1 = mp.findroot(lambda s: mp.dirichlet(s, chi4_seq), mp.mpc("0.5", "6.02095"))
        rad = mp.mpf("1e-3")
        n_loop = 120
        dtheta = (2 * mp.pi) / n_loop
        loop_log_k = mp.mpc(0)
        loop_pair_log = mp.mpc(0)

        for idx in range(n_loop):
            th = idx * dtheta
            ds = rad * mp.j * mp.exp(mp.j * th) * dtheta
            s_pt = rho1 + rad * mp.exp(mp.j * th)
            dk_over_k = mp.diff(k_qi, s_pt) / k_qi(s_pt)
            loop_log_k += dk_over_k * ds

            p_fn = lambda z: k_qi(4 * z) / k_qi(2 * z)
            dp_over_p = mp.diff(p_fn, s_pt) / p_fn(s_pt)
            loop_pair_log += dp_over_p * ds

        winding_k = loop_log_k / (2 * mp.pi * mp.j)
        monodromy_gi_model = mp.exp(mp.j * loop_log_k)
        monodromy_pair = mp.exp(loop_pair_log)
        expected_branch = mp.exp(-2 * mp.pi)
        assert abs(winding_k - 1) < mp.mpf("1e-5")
        assert abs(monodromy_gi_model - expected_branch) < mp.mpf("1e-6")
        assert abs(monodromy_pair - 1) < mp.mpf("1e-6")

        s_bridge = mp.mpc("0.6", "6.02095")
        h_reg_2500 = mp.mpc(1)
        h_reg_10000 = mp.mpc(1)
        for pi in primes:
            np_s = mp.mpf(gauss_norm(pi)) ** (-s_bridge)
            fac_reg = ((1 - np_s) ** mp.j) / (1 - mp.j * np_s)
            h_reg_10000 *= fac_reg
            if gauss_norm(pi) <= 2500:
                h_reg_2500 *= fac_reg
        h_reg_abs_10k = float(abs(h_reg_10000))
        h_reg_cauchy_step = float(abs(h_reg_10000 - h_reg_2500))
        assert h_reg_abs_10k > 0.3 and h_reg_cauchy_step < 0.02

    # -----------------------------------------------------------------------
    # V4-GUARD-3: Consolidated 2D Generator Locks
    # -----------------------------------------------------------------------
    small_100 = [a for a in primaries if gauss_norm(a) <= 100]
    carry_corrupted = 0
    for a in small_100:
        fa = gauss_flat(a, big_om[a])
        for b in small_100:
            fb = gauss_flat(b, big_om[b])
            _, gamma = gauss_primary_decompose(gauss_mul(a, b))
            wrong = gauss_quadrant(gauss_mul(fa, fb)) != (big_om[gamma] % 4)
            assert wrong == (a[0] * b[0] <= a[1] * b[1])
            carry_corrupted += int(wrong)
    assert carry_corrupted == 2460

    q2_sf_om5 = [
        (gauss_norm(a), list(a), big_om[a])
        for a in primaries
        if (big_om[a] % 4 == 1) and (mobius_map[a] != 0) and (big_om[a] > 1)
    ]
    assert len(q2_sf_om5) == 5 and q2_sf_om5[0] == (5850, [15, 75], 5)
    assert all(not (big_om[(a[0], a[1])] == 1) for _, a, _ in q2_sf_om5)

    primes_2000 = [pi for pi in primes if gauss_norm(pi) <= 2000]
    mutant_2000 = [(1, 2) if pi == (2, 1) else pi for pi in primes_2000]
    assert [gauss_norm(pi) for pi in primes_2000] == [gauss_norm(pi) for pi in mutant_2000]
    addr = (3, 4)
    assert any(b_pulse_gauss(pi, addr) == 1 for pi in primes_2000 if gauss_norm(pi) ** 2 <= 25)
    assert not any(b_pulse_gauss(pi, addr) == 1 for pi in mutant_2000 if gauss_norm(pi) ** 2 <= 25)
    assert gauss_flat(addr, big_om[addr]) == (-3, -4) and gauss_flat(addr, 1) == (-4, 3)

    # -----------------------------------------------------------------------
    # V4-GUARD-4: 2D Band-3 Disjoint LPF Semiprimes (`445 P_B + 17 SQ_A = 462`)
    # -----------------------------------------------------------------------
    u_cap: int = gauss_data["u_bound"]  # type: ignore[assignment]
    assert u_cap == 10000
    band3_primes = [pi for pi in primes if 22 <= gauss_norm(pi) <= 100]
    prime_norm_list = [gauss_norm(pi) for pi in primes]

    def pi_g(y: int) -> int:
        cnt = 0
        for np_val in prime_norm_list:
            if np_val > y:
                break
            cnt += 1
        return cnt

    def psi_g(y: int) -> float:
        acc = 0.0
        for np_val in prime_norm_list:
            if np_val > y:
                break
            l_np = math.log(np_val)
            pk = np_val
            while pk <= y:
                acc += l_np
                pk *= np_val
        return acc

    band3_species: Counter = Counter()
    band3_semiprime_formula = 0
    signed_psi_sum = unsigned_psi_sum = 0.0
    signed_pi_minus_li = unsigned_pi_minus_li = 0.0
    pos_psi_fibers = neg_psi_fibers = pos_pi_fibers = neg_pi_fibers = 0
    prime_idx = {pi: idx for idx, pi in enumerate(primes)}

    for pi in band3_primes:
        n_pi = gauss_norm(pi)
        y = u_cap // n_pi
        fiber_elems = [a for a in primaries if factors_map[a] and factors_map[a][0][0] == pi and a != pi]
        expected_semiprimes = pi_g(y) - prime_idx[pi]
        assert len(fiber_elems) == expected_semiprimes
        for a in fiber_elems:
            band3_species[species14_map[a]] += 1
        band3_semiprime_formula += expected_semiprimes

        psi_res = psi_g(y) - y
        signed_psi_sum += psi_res
        unsigned_psi_sum += abs(psi_res)
        if psi_res >= 0:
            pos_psi_fibers += 1
        else:
            neg_psi_fibers += 1
        with mp.workdps(25):
            li_y = float(mp.li(y))
        pi_res = pi_g(y) - li_y
        signed_pi_minus_li += pi_res
        unsigned_pi_minus_li += abs(pi_res)
        if pi_res >= 0:
            pos_pi_fibers += 1
        else:
            neg_pi_fibers += 1

    assert len(band3_primes) == 17 and band3_semiprime_formula == 462
    assert dict(band3_species) == {"P_B": 445, "SQ_A": 17}
    psi_cancel_ratio = unsigned_psi_sum / max(1e-12, abs(signed_psi_sum))

    # -----------------------------------------------------------------------
    # V4-GUARD-5: Dedekind s = 1/2 Pole, D = 23 Norm 2, 6-Rail Cyclic Burau & 2D MUR
    # -----------------------------------------------------------------------
    with mp.workdps(45):
        half = mp.mpf("0.5")
        res_half = mp.pi / (8 * k_qi(half))
        lim_m1 = 2 * mp.diff(k_qi, mp.mpf(-2)) / mp.diff(k_qi, mp.mpf(-1))
        assert abs(float(res_half) - (-0.40274093145296114)) < 1e-12
        assert abs(float(lim_m1) - (-0.6265954722483942)) < 1e-12

    pid_201_cube = ideal_mul_hnf(23, ideal_mul_hnf(23, (2, 0, 1), (2, 0, 1)), (2, 0, 1))
    assert pid_201_cube == (8, 6, 1) and is_valid_ideal_hnf(23, 2, 0, 1)
    assert not any(a * a + a * b + 6 * b * b == 2 for a in range(-40, 41) for b in range(-40, 41))

    burau_30_all_rails = [_cyclic_burau_escape_loop_check(30, [2, 3, 5], e) for e in range(30, 42, 2)]
    burau_210_all_rails = [_cyclic_burau_escape_loop_check(210, [2, 3, 5, 7], e) for e in range(210, 222, 2)]
    assert burau_30_all_rails[0]["K_cyclic"] == 8 and burau_30_all_rails[0]["E_quad_cyclic"] == 132
    assert burau_30_all_rails[1]["K_cyclic"] == 3 and burau_30_all_rails[1]["E_quad_cyclic"] == 324
    assert burau_210_all_rails[0]["K_cyclic"] == 48 and burau_210_all_rails[0]["E_quad_cyclic"] == 1132
    assert burau_210_all_rails[1]["K_cyclic"] == 15 and burau_210_all_rails[1]["E_quad_cyclic"] == 3708
    toroidal_mur_50 = _toroidal_mur_50_check()

    # -----------------------------------------------------------------------
    # V4-GUARD-6: Astra Decisive Norm-25 Swap Rejection Gate (`(5, 0)` <-> `(3, 4)`)
    # -----------------------------------------------------------------------
    a_sw, b_sw = (5, 0), (3, 4)
    mutant_g = dict(gauss_data)
    for k_name in ("factors_map", "species14_map", "coarse9_map", "mobius_map", "small_omega_map", "big_omega_map"):
        d_copy = dict(gauss_data[k_name])  # type: ignore[arg-type]
        d_copy[a_sw], d_copy[b_sw] = d_copy[b_sw], d_copy[a_sw]
        mutant_g[k_name] = d_copy

    radial_clean = Counter((gauss_norm(z), big_om[z] % 4) for z in primaries)
    radial_mut = Counter((gauss_norm(z), mutant_g["big_omega_map"][z] % 4) for z in primaries)  # type: ignore[index]
    assert radial_clean == radial_mut

    swap_recon_failures = verify_gauss_physical_reconstruction(mutant_g)
    assert swap_recon_failures == [
        {"address": [3, 4], "reconstructed": [5, 0]},
        {"address": [5, 0], "reconstructed": [3, 4]},
    ]

    u_true_50 = fpsk_species_hemisphere_coords([e for _, e in factors_map[a_sw]])
    u_mut_50 = fpsk_species_hemisphere_coords([e for _, e in mutant_g["factors_map"][a_sw]])  # type: ignore[index]
    assert u_true_50 == (1.0, 0.0, 0.0) and u_mut_50 == (0.0, 1.0, 0.0)
    assert classify_coarse_9([e for _, e in factors_map[a_sw]]) == "PS_PB"
    assert classify_coarse_9([e for _, e in mutant_g["factors_map"][a_sw]]) == "PS_SQ"  # type: ignore[index]

    # Per-channel FPSK clock check at (5, 0) vs (3, 4): `(2,1)^2 = (3,4)` strikes (3,4) (`slope=7`)
    # and misses (5,0) (`5 != 0 mod 25`), whereas `(1,2)` strikes (5,0) and misses (3,4)!
    clk_12 = FPSKRowClock.from_pulse_scan((1, 2))
    clk_21_sq = FPSKRowClock.from_pulse_scan(gauss_mul((2, 1), (2, 1)))
    assert (5 in clk_12.strikes(0, 0, 25)) and (3 not in clk_12.strikes(4, 0, 25))
    assert (3 in clk_21_sq.strikes(4, 0, 25)) and (5 not in clk_21_sq.strikes(0, 0, 25))

    # -----------------------------------------------------------------------
    # V4-GUARD-9: FPSK Conjugate Split-Source Swap Gate (`(1, 2)` <-> `(2, 1)`)
    # -----------------------------------------------------------------------
    clk_21 = FPSKRowClock.from_pulse_scan((2, 1))
    clk_12_sq = FPSKRowClock.from_pulse_scan(gauss_mul((1, 2), (1, 2)))
    y0_12 = list(clk_12.strikes(0, 0, 24))
    y0_21 = list(clk_21.strikes(0, 0, 24))
    y1_12 = list(clk_12.strikes(1, 0, 24))
    y1_21 = list(clk_21.strikes(1, 0, 24))
    assert y0_12 == y0_21 == [0, 5, 10, 15, 20]
    assert y1_12 == [3, 8, 13, 18, 23] and y1_21 == [2, 7, 12, 17, 22]
    assert clk_12.slope == 3 and clk_21.slope == 2
    assert clk_12_sq.slope == 18 and clk_21_sq.slope == 7

    return {
        "ok": True,
        "v4_guard_1_bandwidth_horizon_and_omitted_tail": tradeoff_rows,
        "v4_guard_2_quarter_turn_monodromy_and_H_reg": {
            "rho1_chi4": float(mp.im(rho1)),
            "winding_number_K": float(mp.re(winding_k)),
            "local_model_monodromy_G_i_abs": float(abs(monodromy_gi_model)),
            "expected_exp_minus_2pi": float(expected_branch),
            "monodromy_pythagorean_pair_abs": float(abs(monodromy_pair)),
            "H_reg_at_0p6_plus_6p02095i_abs_10k": h_reg_abs_10k,
            "H_reg_cauchy_step_2500_to_10k": h_reg_cauchy_step,
        },
        "v4_guard_3_physical_2d_locks": {
            "carry_iff_corrupted_of_6241": carry_corrupted,
            "q2_squarefree_omega5_rejected_by_PA_gate": len(q2_sf_om5),
            "first_omega5_nonprime_in_Q2": q2_sf_om5[0],
            "mutation_3p4i_flip": {"true": [-3, -4], "mutant": [-4, 3]},
        },
        "v4_guard_4_2d_band3_lpf_semiprime_split": {
            "u_bound": u_cap,
            "band3_prime_owners": len(band3_primes),
            "band3_disjoint_semiprimes_total": band3_semiprime_formula,
            "band3_exact_species14_split": dict(band3_species),
            "signed_psi_G_sum": signed_psi_sum,
            "unsigned_psi_G_sum": unsigned_psi_sum,
            "psi_G_cancellation_ratio": psi_cancel_ratio,
            "pos_psi_fibers": pos_psi_fibers,
            "neg_psi_fibers": neg_psi_fibers,
            "signed_pi_G_minus_li_sum": signed_pi_minus_li,
            "unsigned_pi_G_minus_li_sum": unsigned_pi_minus_li,
            "pos_pi_minus_li_fibers": pos_pi_fibers,
            "neg_pi_minus_li_fibers": neg_pi_fibers,
        },
        "v4_guard_5_dedekind_d23_6rail_cyclic_burau_mur": {
            "liouville_2d_residue_at_half": float(res_half),
            "liouville_2d_removable_limit_at_m1": float(lim_m1),
            "d23_201_cube_hnf": list(pid_201_cube),
            "cyclic_burau_W30_all_6_even_rails": burau_30_all_rails,
            "cyclic_burau_W210_all_6_even_rails": burau_210_all_rails,
            "toroidal_mur_50_slot_lean_match": toroidal_mur_50,
        },
        "v4_guard_6_astra_norm25_swap_rejection_gate": {
            "radial_norm_phase_blind_to_swap": True,
            "physical_reconstruction_caught_both_rows": swap_recon_failures,
            "fpsk_composite_hemisphere_jump_at_5_0": {"true": list(u_true_50), "mutated": list(u_mut_50)},
            "fpsk_per_channel_clocks_disagree_at_norm25": True,
        },
        "v4_guard_9_fpsk_conjugate_split_swap_gate": {
            "real_axis_y0_identical": y0_12 == y0_21,
            "row_y1_1p2i_strikes_0_to_24": y1_12,
            "row_y1_2p1i_strikes_0_to_24": y1_21,
            "depth1_slopes_mod5": {"1p2i": clk_12.slope, "2p1i": clk_21.slope},
            "depth2_slopes_mod25": {"1p2i_sq": clk_12_sq.slope, "2p1i_sq": clk_21_sq.slope},
        },
    }
