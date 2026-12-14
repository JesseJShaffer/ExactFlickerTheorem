#!/usr/bin/env python3
"""
Probe V2_P4 (100% Native Prime Source):
Unified RH/GRH Attack-Plan Countercases & Obstruction Map (`V2-GUARD-1`..`V2-GUARD-5`),
including exact cyclic Burau escape-loop energy (`W = 30 -> E_quad = 132`, ZERO `math.gcd`)
and 2D 50-slot toroidal MUR energy (`240` vs `568`) aligned verbatim to
`BilateralBurauMUREnergyBridge.lean`.
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from mpmath import mp

from v2_common import (
    Int2,
    b_pulse_gauss,
    coprime_gauss_by_primes,
    coprime_z_by_primes,
    gauss_add,
    gauss_flat,
    gauss_mul,
    gauss_norm,
    gauss_order_key,
    gauss_primary_decompose,
    gauss_quadrant,
    gauss_sub,
    ideal_mul_hnf,
    is_valid_ideal_hnf,
    voronoi_tile_gauss,
)


def _cyclic_gaps_from_indices(span_n: int, indices: List[int]) -> List[int]:
    """Matches `BilateralBurauMUREnergyBridge.cyclicGapsFromIndices` verbatim."""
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
    """
    Pure-pulse (zero `math.gcd`) cyclic bilateral primorial gap check matching
    `BilateralBurauMUREnergyBridge.lean:133-142` (`W=30, E=30 -> [6,4,2,4,2,4,6,2], E_quad=132`).
    """
    surv = [
        a
        for a in range(1, w_prim)
        if coprime_z_by_primes(prim_primes, a) and coprime_z_by_primes(prim_primes, e_target - a)
    ]
    k_cnt = len(surv)
    gaps = _cyclic_gaps_from_indices(w_prim, surv)
    assert sum(gaps) == w_prim and len(gaps) == k_cnt
    e_quad = sum(d * d for d in gaps)
    # Cyclic Cauchy-Schwarz floor: W^2 <= K * E_quad (`listQuadraticEnergy_cauchy_schwarz_floor`)
    assert w_prim * w_prim <= k_cnt * e_quad
    cs_floor = math.ceil((w_prim * w_prim) / e_quad)
    return {
        "W": w_prim,
        "E": e_target,
        "K_cyclic": k_cnt,
        "E_quad_cyclic": e_quad,
        "cs_floor_cyclic": cs_floor,
        "tightness": cs_floor / k_cnt,
        "headroom": 1.0 - e_quad / (w_prim * w_prim),
    }


def _toroidal_mur_50_check() -> Dict[str, object]:
    """Matches `BilateralBurauMUREnergyBridge.toroidal_mur_50_slot_reim_vs_norm_comparison` verbatim."""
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
    # Verbatim Lean constants from `BilateralBurauMUREnergyBridge.lean:472-477`:
    assert out["A_0_0"] == {"reim_E_quad": 240, "norm_E_quad": 568}
    assert out["A_1_2"] == {"reim_E_quad": 264, "norm_E_quad": 362}
    assert out["A_2_1"] == {"reim_E_quad": 266, "norm_E_quad": 356}
    assert out["A_1_0"] == {"reim_E_quad": 504, "norm_E_quad": 568}
    return out


def run_v2_p4(gauss_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # V2-GUARD-1: Shifted Gaussian-Mellin Bandwidth vs Prime-Horizon Tradeoff
    # -----------------------------------------------------------------------
    tradeoff_rows: List[Dict[str, object]] = []
    for sw, x_cut in [(1.0, 1000), (0.5, 1000), (0.25, 1000), (0.25, 100000)]:
        lx = math.log(x_cut)
        tail_weight = math.exp(-0.5 * (sw * lx) ** 2)
        tradeoff_rows.append({"sigma_w": sw, "X": x_cut, "sigma_w_log_X": sw * lx, "gaussian_tail_at_X": tail_weight})
    assert tradeoff_rows[2]["gaussian_tail_at_X"] > 0.20 and tradeoff_rows[3]["gaussian_tail_at_X"] < 0.02

    # -----------------------------------------------------------------------
    # V2-GUARD-2: Quarter-Turn Monodromy Branch Point (s - rho)^{+i} vs Meromorphic Pair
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
        monodromy_gi = mp.exp(mp.j * loop_log_k)
        monodromy_pair = mp.exp(loop_pair_log)
        expected_branch = mp.exp(-2 * mp.pi)
        assert abs(winding_k - 1) < mp.mpf("1e-5")
        assert abs(monodromy_gi - expected_branch) < mp.mpf("1e-6")
        assert abs(monodromy_pair - 1) < mp.mpf("1e-6")

    # -----------------------------------------------------------------------
    # V2-GUARD-3: Consolidated 2D Generator Locks (Carry Iff, Omega=5 Leak, (3,4) Mutation)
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

    q2_sf_leaks = [
        (gauss_norm(a), list(a), big_om[a])
        for a in primaries
        if (big_om[a] % 4 == 1) and (mobius_map[a] != 0) and (big_om[a] > 1)
    ]
    assert len(q2_sf_leaks) == 5 and q2_sf_leaks[0] == (5850, [15, 75], 5)

    primes_2000 = [pi for pi in primes if gauss_norm(pi) <= 2000]
    mutant_2000 = [(1, 2) if pi == (2, 1) else pi for pi in primes_2000]
    assert [gauss_norm(pi) for pi in primes_2000] == [gauss_norm(pi) for pi in mutant_2000]
    addr = (3, 4)
    assert any(b_pulse_gauss(pi, addr) == 1 for pi in primes_2000 if gauss_norm(pi) ** 2 <= 25)
    assert not any(b_pulse_gauss(pi, addr) == 1 for pi in mutant_2000 if gauss_norm(pi) ** 2 <= 25)
    assert gauss_flat(addr, big_om[addr]) == (-3, -4) and gauss_flat(addr, 1) == (-4, 3)

    # -----------------------------------------------------------------------
    # V2-GUARD-4: 2D Band-3 Disjoint LPF Semiprimes & Signed vs Unsigned Cancellation
    # -----------------------------------------------------------------------
    u_cap = gauss_data["u_bound"]  # 10,000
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

    band3_composites = 0
    band3_semiprime_formula = 0
    signed_psi_sum = 0.0
    unsigned_psi_sum = 0.0
    signed_pi_minus_li = 0.0
    unsigned_pi_minus_li = 0.0
    pos_psi_fibers = 0
    neg_psi_fibers = 0
    pos_pi_fibers = 0
    neg_pi_fibers = 0
    prime_idx = {pi: idx for idx, pi in enumerate(primes)}

    for pi in band3_primes:
        n_pi = gauss_norm(pi)
        y = u_cap // n_pi
        fiber_cnt = sum(
            1
            for a in primaries
            if factors_map[a] and factors_map[a][0][0] == pi and a != pi
        )
        expected_semiprimes = pi_g(y) - prime_idx[pi]
        assert fiber_cnt == expected_semiprimes
        band3_composites += fiber_cnt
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

    psi_cancel_ratio = unsigned_psi_sum / max(1e-12, abs(signed_psi_sum))
    assert len(band3_primes) == 17 and band3_composites == band3_semiprime_formula == 462
    assert pos_psi_fibers > 0 and neg_psi_fibers > 0 and unsigned_psi_sum > abs(signed_psi_sum)

    # -----------------------------------------------------------------------
    # V2-GUARD-5: Dedekind s = 1/2 Pole, D = 23 Norm 2, & Exact Cyclic Lean Burau + 2D MUR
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

    burau_30 = _cyclic_burau_escape_loop_check(30, [2, 3, 5], 30)
    assert burau_30["K_cyclic"] == 8 and burau_30["E_quad_cyclic"] == 132
    burau_210 = _cyclic_burau_escape_loop_check(210, [2, 3, 5, 7], 210)
    toroidal_mur_50 = _toroidal_mur_50_check()

    return {
        "ok": True,
        "v2_guard_1_bandwidth_horizon_tradeoff": tradeoff_rows,
        "v2_guard_2_quarter_turn_monodromy": {
            "rho1_chi4": float(mp.im(rho1)),
            "winding_number_K": float(mp.re(winding_k)),
            "monodromy_G_i_abs": float(abs(monodromy_gi)),
            "expected_exp_minus_2pi": float(expected_branch),
            "monodromy_pythagorean_pair_abs": float(abs(monodromy_pair)),
        },
        "v2_guard_3_physical_2d_locks": {
            "carry_iff_corrupted_of_6241": carry_corrupted,
            "q2_squarefree_omega5_count": len(q2_sf_leaks),
            "first_omega5_leak": q2_sf_leaks[0],
            "mutation_3p4i_flip": {"true": [-3, -4], "mutant": [-4, 3]},
        },
        "v2_guard_4_2d_band3_lpf_cancellation": {
            "u_bound": u_cap,
            "band3_prime_owners": len(band3_primes),
            "band3_disjoint_composites": band3_composites,
            "band3_exact_semiprime_formula": band3_semiprime_formula,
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
        "v2_guard_5_dedekind_d23_cyclic_burau": {
            "liouville_2d_residue_at_half": float(res_half),
            "liouville_2d_removable_limit_at_m1": float(lim_m1),
            "d23_201_cube_hnf": list(pid_201_cube),
            "cyclic_burau_W30_E30": burau_30,
            "cyclic_burau_W210_E210": burau_210,
            "toroidal_mur_50_slot_lean_match": toroidal_mur_50,
        },
    }
