#!/usr/bin/env python3
"""
Probe V4_P2 (Native Prime Source + Exact Integer Cutoffs + Clipped Prime-Step Transfer):
  2A: 2D Infinite Gaussian Trace S_{Z[i]}(R_m) -> -4, Mellin contour lock, & R_*^{Z[i]} crossover.
  2B: Dynamic 2D W_G^2 Gamorial using EXACT integer `iceil_cuberoot(m^7)` (`m = 8 -> P = 128`),
      all 9 sweep radii logged in full, empirical 2D envelope utilization, and `V4-GUARD-7`
      (prefix-local odd at `P = 6`: 2,320 rows include 95 globally square-bearing addresses).
  2C (v4 upgrade):
      - Single-prime trace transfer with physical norm-cap clipping (`500 -> 100 -> 20`,
        `R = 4 -> 4/5 -> 4/25`) verified in exact `Fraction` arithmetic for `v in {-1, 0, +1}`,
        measuring the exact error of omitting physical clipping (`-0.001438915` at `v = -1`)
        and verifying `(R/2)(d/dR) log G = T` to 55 decimal places.
      - `V4-GUARD-8`: Equal-norm conjugate split-source radial blindness — adjoining `(1, 2)` vs
        `(2, 1)` to `{(1, 1)}` produces identical radial traces at `R = 4` (`diff = 0`) while
        differing on **98 of 395** primary addresses (`+1` vs `-1` at `2 + i`).
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import (
    Int2,
    fast_dirichlet_L,
    gauss_local_order_sum,
    gauss_norm,
    iceil_cuberoot,
    r_spine,
)


def _subdivide(a: float, b: float, max_step: float = 3.0) -> List[object]:
    n_seg = max(1, math.ceil((b - a) / max_step))
    return [mp.mpf(a + (b - a) * k / n_seg) for k in range(n_seg + 1)]


def _mellin_2d_dedekind_integral(r_val, chi4_seq: List[int], t_ext: float) -> float:
    with mp.workdps(14):
        r_f = float(r_val)
        sigma_f = 1.0 + 1.0 / math.log(r_f)

        def integrand(t):
            s = complex(sigma_f, float(t))
            z_val = complex(mp.zeta(mp.mpc(s.real, s.imag)))
            l4_val = fast_dirichlet_L(s, chi4_seq, k_blocks=22)
            val = (math.pi * (r_f ** s)) / (2.0 * cmath.sin(0.5 * math.pi * s) * z_val * l4_val)
            return val.real

        pts = _subdivide(0.0, t_ext, max_step=2.5)
        return float(mp.quad(integrand, pts, method="gauss-legendre") / mp.pi)


def _clipped_prime_step_transfer_and_conjugate_blindness(
    gauss_data: Dict[str, object],
) -> Dict[str, object]:
    """
    Exact rational single-prime trace transfer (`500 -> 100 -> 20`, `R = 4 -> 4/5 -> 4/25`)
    + 55-digit log-Gamorial derivative lock + equal-norm conjugate split-source radial blindness
    (`98 / 395` physical differences with `0` radial trace difference).
    """
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    limit = 500
    samples = [z for z in primaries if gauss_norm(z) <= limit]
    assert len(samples) == 395

    ram: Int2 = (1, 1)
    p_a: Int2 = (1, 2)
    p_b: Int2 = (2, 1)
    prefix = [ram, p_a]
    n_p = gauss_norm(p_b)
    assert n_p == 5
    radius = Fraction(4)

    def trace_frac(weights: List[Tuple[int, int]], cap: int, r: Fraction) -> Fraction:
        return sum((w * (r * r) / (k * k + r * r) for k, w in weights if k <= cap), Fraction())

    def valuations_weight(z: Int2, ps: List[Int2], v: int) -> int:
        es = [e for pi, e in factors_map[z] if pi in ps]
        return 0 if any(h >= 2 for h in es) else (v ** len(es))

    channel_rows: List[Dict[str, object]] = []
    for v in (-1, 0, 1):
        base = [(gauss_norm(z), valuations_weight(z, prefix, v)) for z in samples]
        extended = [(gauss_norm(z), gauss_local_order_sum(v, prefix + [p_b], z)) for z in samples]
        assert all(w == valuations_weight(z, prefix + [p_b], v) for z, (_, w) in zip(samples, extended))
        lhs = trace_frac(extended, limit, radius)

        def transferred(cap1: int, cap2: int) -> Fraction:
            return (
                trace_frac(base, limit, radius)
                + (v - 1) * trace_frac(base, cap1, radius / n_p)
                - v * trace_frac(base, cap2, radius / (n_p * n_p))
            )

        assert lhs == transferred(limit // n_p, limit // (n_p * n_p))
        wrong_unclipped = transferred(limit, limit) - lhs
        assert wrong_unclipped != 0
        channel_rows.append(
            {
                "v": v,
                "exact_clipped_transfer_match": True,
                "wrong_unclipped_minus_direct": float(wrong_unclipped),
            }
        )

    # Equal-norm conjugate split-source radial blindness: {1+i, 1+2i} vs {1+i, 2+i} at v = -1
    w_12 = [(gauss_norm(z), valuations_weight(z, [ram, p_a], -1)) for z in samples]
    w_21 = [(gauss_norm(z), valuations_weight(z, [ram, p_b], -1)) for z in samples]
    rad_diff = trace_frac(w_12, limit, radius) - trace_frac(w_21, limit, radius)
    assert rad_diff == 0
    phys_diffs = sum(a != b for a, b in zip(w_12, w_21))
    wt_at_2p1 = [valuations_weight(p_b, [ram, p_a], -1), valuations_weight(p_b, [ram, p_b], -1)]
    assert phys_diffs == 98 and wt_at_2p1 == [1, -1]

    # 55-decimal-place verification of `(R/2) * (d/dR) log G = T` on the finite signed disk
    m1_weights = [(gauss_norm(z), valuations_weight(z, prefix + [p_b], -1)) for z in samples]
    with mp.workdps(60):
        def log_prod(r):
            return mp.fsum(w * mp.log1p((r / k) ** 2) for k, w in m1_weights if w != 0)

        r_hp = mp.mpf(4)
        direct_f = trace_frac(m1_weights, limit, radius)
        direct_hp = mp.mpf(direct_f.numerator) / mp.mpf(direct_f.denominator)
        slope_err = abs((r_hp * mp.diff(log_prod, r_hp) / 2) - direct_hp)
        assert slope_err < mp.mpf("1e-55")

    return {
        "norm_cap": limit,
        "row_count": len(samples),
        "radius": 4,
        "cofactor_norm_caps": [limit // n_p, limit // (n_p * n_p)],
        "channels_v_m1_0_1": channel_rows,
        "finite_signed_log_slope_err": float(slope_err),
        "v4_guard_8_conjugate_split_radial_blindness": {
            "prefix_a": [[1, 1], [1, 2]],
            "prefix_b": [[1, 1], [2, 1]],
            "radial_trace_diff_at_R4": 0,
            "physical_weight_mismatches_of_395": phys_diffs,
            "weights_at_2_plus_i": wt_at_2p1,
        },
    }


def run_v4_p2(gauss_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]
    species14_map: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    chi4_seq = [0, 1, 0, -1]

    # -----------------------------------------------------------------------
    # 2A: 2D Infinite Trace S_{Z[i]}(R_m) -> -4, Mellin Lock & R_*^{Z[i]} Crossover
    # -----------------------------------------------------------------------
    m_grid = [1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 25, 30, 40, 50]
    j_max = 12
    dps_hp = 130

    with mp.workdps(dps_hp):
        z_qi_even = {j: mp.zeta(2 * j) * mp.dirichlet(2 * j, chi4_seq) for j in range(1, j_max + 1)}
        z_qi_recip = {j: 1 / z_qi_even[j] for j in range(1, j_max + 1)}
        r_by_m = {m: r_spine(m) for m in m_grid}

        sf_norms_mu = [(gauss_norm(a), mobius_map[a]) for a in primaries if mobius_map[a] != 0]
        inv_nsq = [mp.mpf(1) / mp.mpf(na * na) for na, _ in sf_norms_mu]
        nsq_hp = [mp.mpf(na * na) for na, _ in sf_norms_mu]

        tail_mu_full: Dict[int, object] = {}
        cur_pows = [mp.mpf(1) for _ in sf_norms_mu]
        for j in range(1, j_max + 1):
            for idx in range(len(sf_norms_mu)):
                cur_pows[idx] *= inv_nsq[idx]
            pref = mp.fsum(mu_a * pv for (_, mu_a), pv in zip(sf_norms_mu, cur_pows))
            tail_mu_full[j] = z_qi_recip[j] - pref

        s_2d_by_m: Dict[int, object] = {}
        two_ell_2d_by_m: Dict[int, object] = {}
        for m in m_grid:
            rm = r_by_m[m]
            r2 = rm * rm
            phys_s = mp.fsum(mu_a * (r2 / (nsq + r2)) for (_, mu_a), nsq in zip(sf_norms_mu, nsq_hp))
            phys_l = mp.fsum(mu_a * mp.log1p(r2 / nsq) for (_, mu_a), nsq in zip(sf_norms_mu, nsq_hp))
            tail_s = mp.mpf(0)
            tail_l = mp.mpf(0)
            r_pow = r2
            sign = mp.mpf(1)
            for j in range(1, j_max + 1):
                term = sign * r_pow * tail_mu_full[j]
                tail_s += term
                tail_l += term / j
                r_pow *= r2
                sign = -sign
            s_2d_by_m[m] = phys_s + tail_s
            two_ell_2d_by_m[m] = phys_l + tail_l

        z0 = mp.zeta(0) * mp.dirichlet(0, chi4_seq)
        res0 = 1 / z0  # Exact -4.0
        assert abs(res0 - (-4)) < mp.mpf("1e-40")

        lp_m1 = mp.diff(lambda s: mp.dirichlet(s, chi4_seq), mp.mpf(-1))
        c_m1 = mp.pi / (2 * mp.sin(-mp.pi / 2) * mp.zeta(-1) * lp_m1)

        rho1_chi4 = mp.findroot(lambda s: mp.dirichlet(s, chi4_seq), mp.mpc("0.5", "6.02095"))
        lp_rho1 = mp.diff(lambda s: mp.dirichlet(s, chi4_seq), rho1_chi4)
        z_rho1 = mp.zeta(rho1_chi4)
        osc1_coeff = mp.pi / (2 * mp.sin(mp.pi * rho1_chi4 / 2) * z_rho1 * lp_rho1)
        amp_chi4_over_sqrtR = abs(2 * osc1_coeff)

        r_star_2d = (abs(c_m1) / amp_chi4_over_sqrtR) ** (mp.mpf(2) / 3)
        assert float(r_star_2d) < 5000.0

        trace_2d_samples: List[Dict[str, object]] = []
        for m in (1, 4, 12, 20, 30, 40, 50):
            rm = r_by_m[m]
            s_plus_4 = s_2d_by_m[m] + 4
            s_minus_pole = s_plus_4 - c_m1 / rm
            zero1_val = 2 * mp.re(osc1_coeff * (rm ** rho1_chi4))
            trace_2d_samples.append(
                {
                    "m": m,
                    "R_m": float(rm),
                    "S_Zi_Rm": float(s_2d_by_m[m]),
                    "S_plus_4": float(s_plus_4),
                    "c_m1_over_R": float(c_m1 / rm),
                    "S_plus_4_minus_sm1": float(s_minus_pole),
                    "chi4_zero1_osc": float(zero1_val),
                }
            )

    contour_2d_checks: List[Dict[str, object]] = []
    max_contour_2d_err = 0.0
    for m in (4, 12, 30):
        rm = r_by_m[m]
        t_star = float((mp.log(rm) + 2 * mp.log(mp.log(rm))) / mp.pi + 1)
        t_ext = t_star + 18.0
        cont_val = _mellin_2d_dedekind_integral(rm, chi4_seq, t_ext)
        err = abs(cont_val - float(s_2d_by_m[m]))
        max_contour_2d_err = max(max_contour_2d_err, err)
        assert err < 1e-10
        contour_2d_checks.append(
            {
                "m": m,
                "R_m": float(rm),
                "S_Zi_exact": float(s_2d_by_m[m]),
                "mellin_contour_val": cont_val,
                "abs_err": err,
            }
        )

    # -----------------------------------------------------------------------
    # 2B: Dynamic 2D W_G^2 Gamorial (Exact Integer `iceil_cuberoot(m^7)` + `V4-GUARD-7`)
    # -----------------------------------------------------------------------
    sweep_ms = [2, 3, 4, 6, 8, 10, 12, 16, 20]
    p73_by_m = {m: iceil_cuberoot(m ** 7) for m in sweep_ms}
    assert p73_by_m[8] == 128 and 128 ** 3 == 8 ** 7
    p_cutoffs = sorted(set(p73_by_m.values()) | {m ** 3 for m in sweep_ms})
    max_p_cut = max(p_cutoffs)
    phys_primes_le_cut: List[Int2] = [pi for pi in primes if gauss_norm(pi) <= max_p_cut]

    p6_odd_rows = 0
    p6_odd_pa = 0
    p6_odd_global_sq_bearing = 0
    for alpha in primaries:
        head_ex = [e for pi, e in factors_map[alpha] if gauss_norm(pi) <= 6]
        if all(e == 1 for e in head_ex) and (len(head_ex) % 2 == 1):
            p6_odd_rows += 1
            if species14_map[alpha] == "P_A":
                p6_odd_pa += 1
            if mobius_map[alpha] == 0:
                p6_odd_global_sq_bearing += 1
    assert p6_odd_rows == 2320 and p6_odd_pa == 3 and p6_odd_global_sq_bearing == 95
    assert factors_map[(9, 9)] == [((1, 1), 1), ((3, 0), 2)] and mobius_map[(9, 9)] == 0

    eul_by_cut: Dict[Tuple[int, int], Dict[int, object]] = {}
    with mp.workdps(dps_hp):
        cur_m1 = {j: z_qi_even[j] for j in range(1, j_max + 1)}
        cur_p1 = {j: z_qi_even[j] for j in range(1, j_max + 1)}
        g_idx = 0
        for p_cut in p_cutoffs:
            while g_idx < len(phys_primes_le_cut) and gauss_norm(phys_primes_le_cut[g_idx]) <= p_cut:
                n_pi = gauss_norm(phys_primes_le_cut[g_idx])
                inv_n2 = mp.mpf(1) / mp.mpf(n_pi * n_pi)
                nj = inv_n2
                for j in range(1, j_max + 1):
                    cur_m1[j] *= (1 - nj) * (1 - nj)
                    cur_p1[j] *= (1 - nj) * (1 + nj)
                    nj *= inv_n2
                g_idx += 1
            eul_by_cut[(p_cut, -1)] = dict(cur_m1)
            eul_by_cut[(p_cut, 1)] = dict(cur_p1)

        all_prim_norms = [gauss_norm(a) for a in primaries]
        all_prim_nsq = [mp.mpf(na * na) for na in all_prim_norms]
        all_prim_inv2 = [mp.mpf(1) / nsq for nsq in all_prim_nsq]
        all_prim_pows: List[List[object]] = []
        cur_all = [mp.mpf(1) for _ in primaries]
        for j in range(1, j_max + 1):
            cur_all = [c * inv for c, inv in zip(cur_all, all_prim_inv2)]
            all_prim_pows.append(cur_all)

        prim_fac_list = [factors_map[a] for a in primaries]
        zeta_qi_2 = z_qi_even[1]
        zeta_qi_4 = z_qi_even[2]
        recip_qi_2 = 1 / zeta_qi_2

        all_2d_dp_pos = True
        all_2d_emp_env_ok = True
        max_2d_emp_ratio = 0.0
        sweep_2d_records: List[Dict[str, object]] = []

        def eval_stage_2d_at_cut(p_cut: int, rm):
            r2 = rm * rm
            w_m1: List[int] = []
            w_p1: List[int] = []
            for fac in prim_fac_list:
                wm = 1
                wp = 1
                for pi, e in fac:
                    if gauss_norm(pi) <= p_cut:
                        if e >= 2:
                            wm = 0
                            wp = 0
                            break
                        wm = -wm
                w_m1.append(wm)
                w_p1.append(wp)

            phys_sm1 = mp.fsum(w * (r2 / (nsq + r2)) for w, nsq in zip(w_m1, all_prim_nsq) if w != 0)
            phys_sp1 = mp.fsum(w * (r2 / (nsq + r2)) for w, nsq in zip(w_p1, all_prim_nsq) if w != 0)
            phys_lg = mp.fsum(w * mp.log1p(r2 / nsq) for w, nsq in zip(w_m1, all_prim_nsq) if w != 0)

            tail_sm1 = mp.mpf(0)
            tail_sp1 = mp.mpf(0)
            tail_lg = mp.mpf(0)
            r_pow = r2
            sign = mp.mpf(1)
            z_m1 = eul_by_cut[(p_cut, -1)]
            z_p1 = eul_by_cut[(p_cut, 1)]
            for j in range(1, j_max + 1):
                pows_j = all_prim_pows[j - 1]
                pref_m1 = mp.fsum(w * pv for w, pv in zip(w_m1, pows_j) if w != 0)
                pref_p1 = mp.fsum(w * pv for w, pv in zip(w_p1, pows_j) if w != 0)
                dm1 = z_m1[j] - pref_m1
                dp1 = z_p1[j] - pref_p1
                tail_sm1 += sign * r_pow * dm1
                tail_sp1 += sign * r_pow * dp1
                tail_lg += (sign / j) * r_pow * dm1
                r_pow *= r2
                sign = -sign
            return phys_sm1 + tail_sm1, phys_sp1 + tail_sp1, phys_lg + tail_lg

        for m in sweep_ms:
            rm = r_by_m[m]
            two_ell_inf = two_ell_2d_by_m[m]
            s_inf = s_2d_by_m[m]
            row: Dict[str, object] = {"m": m, "R_m": float(rm)}
            for tag, p_cut in (("P_exact_m7_3", p73_by_m[m]), ("P_cube", m ** 3)):
                sp_m1, sp_p1, lg_p = eval_stage_2d_at_cut(p_cut, rm)
                dp_2d = eul_by_cut[(p_cut, -1)][1] - recip_qi_2
                if dp_2d <= 0:
                    all_2d_dp_pos = False
                assert dp_2d > 0
                delta_m = lg_p - two_ell_inf
                assert delta_m > 0
                eq7_res = abs(delta_m - (rm ** 2) * dp_2d)
                emp_env_2d = (2 * zeta_qi_4) * (rm ** 4) / (3 * (mp.mpf(p_cut) ** 3))
                ratio = float(eq7_res / emp_env_2d)
                max_2d_emp_ratio = max(max_2d_emp_ratio, ratio)
                if eq7_res > emp_env_2d:
                    all_2d_emp_env_ok = False
                assert eq7_res <= emp_env_2d
                o_2d = (sp_p1 - sp_m1) / 2
                trace_bias_res = abs((sp_m1 - s_inf) - (rm ** 2) * dp_2d)
                row[tag] = {
                    "P": p_cut,
                    "D_P_Zi": float(dp_2d),
                    "eq7_res": float(eq7_res),
                    "empirical_2d_envelope": float(emp_env_2d),
                    "envelope_ratio": ratio,
                    "trace_bias_res": float(trace_bias_res),
                    "O_P_Zi": float(o_2d),
                    "S_m1_minus_R2DP_over_sqrtR": float((sp_m1 - (rm ** 2) * dp_2d) / mp.sqrt(rm)),
                }
            sweep_2d_records.append(row)

    assert all_2d_dp_pos and all_2d_emp_env_ok and len(sweep_2d_records) == 9

    # -----------------------------------------------------------------------
    # 2C: Clipped Single-Prime Transfer & Conjugate Split-Source Radial Blindness
    # -----------------------------------------------------------------------
    clipped_transfer = _clipped_prime_step_transfer_and_conjugate_blindness(gauss_data)

    return {
        "ok": True,
        "res_at_0_exact": float(res0),
        "s_minus_1_simple_pole_coeff": float(c_m1),
        "chi4_gamma1": float(mp.im(rho1_chi4)),
        "chi4_zero1_amp_over_sqrtR": float(amp_chi4_over_sqrtR),
        "crossover_R_star_2d_Zi": float(r_star_2d),
        "speedup_vs_1d_zeta_crossover": 43232.65423865227 / float(r_star_2d),
        "max_mellin_2d_contour_err": max_contour_2d_err,
        "mellin_2d_contour_checks": contour_2d_checks,
        "trace_2d_samples": trace_2d_samples,
        "exact_m8_cutoff_fix": {"m": 8, "exact_P_cube_ge_m7": 128, "v2_float_P": 129},
        "v4_guard_7_prefix_local_odd_vs_global_squarefree": {
            "cutoff_P": 6,
            "local_odd_rows": p6_odd_rows,
            "local_odd_PA": p6_odd_pa,
            "local_odd_global_square_bearing": p6_odd_global_sq_bearing,
            "witness_9p9i": {"address": [9, 9], "factors": [[[1, 1], 1], [[3, 0], 2]], "global_mu": 0},
        },
        "all_2d_dp_strictly_positive": all_2d_dp_pos,
        "all_18_sweeps_within_2d_empirical_envelope": all_2d_emp_env_ok,
        "max_2d_empirical_envelope_utilization": max_2d_emp_ratio,
        "sweep_2d_records_all_9_m": sweep_2d_records,
        "clipped_prime_step_transfer_and_conjugate_check": clipped_transfer,
    }
