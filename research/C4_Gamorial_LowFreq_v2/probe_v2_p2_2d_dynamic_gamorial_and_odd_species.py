#!/usr/bin/env python3
"""
Probe V2_P2: 2D Infinite Gaussian Trace S_{Z[i]}(R_m) -> -4, Mellin Contour Lock,
50x Earlier gamma_1(chi_{-4}) Crossover, and Dynamic 2D W_G^2 Gamorial Eq. (7) + Odd-Species.
"""

from __future__ import annotations

import cmath
import math
from typing import Dict, List, Tuple

from mpmath import mp

from v2_common import (
    Int2,
    b_pulse_gauss,
    fast_dirichlet_L,
    gauss_mul,
    gauss_norm,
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


def run_v2_p2(gauss_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]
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

        # Group primary norms and mu_G up to U = 10,000 once
        sf_norms_mu = [(gauss_norm(a), mobius_map[a]) for a in primaries if mobius_map[a] != 0]
        inv_nsq = [mp.mpf(1) / mp.mpf(na * na) for na, _ in sf_norms_mu]
        nsq_hp = [mp.mpf(na * na) for na, _ in sf_norms_mu]

        # Precompute prefix sums for full U = 10,000 (v_cap = 10,000 for all m -> zero cancellation issues!)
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

        # Exact s = 0, s = -1, and rho_1(chi_-4) residues of pi R^s / (2 sin(pi s/2) zeta(s) L(s, chi4))
        z0 = mp.zeta(0) * mp.dirichlet(0, chi4_seq)
        res0 = 1 / z0  # Exact -4.0
        assert abs(res0 - (-4)) < mp.mpf("1e-40")

        # s = -1 simple pole: L(-1, chi4) = 0, zeta(-1) = -1/12, sin(-pi/2) = -1
        lp_m1 = mp.diff(lambda s: mp.dirichlet(s, chi4_seq), mp.mpf(-1))
        c_m1 = mp.pi / (2 * mp.sin(-mp.pi / 2) * mp.zeta(-1) * lp_m1)

        rho1_chi4 = mp.findroot(lambda s: mp.dirichlet(s, chi4_seq), mp.mpc("0.5", "6.02095"))
        lp_rho1 = mp.diff(lambda s: mp.dirichlet(s, chi4_seq), rho1_chi4)
        z_rho1 = mp.zeta(rho1_chi4)
        osc1_coeff = mp.pi / (2 * mp.sin(mp.pi * rho1_chi4 / 2) * z_rho1 * lp_rho1)
        amp_chi4_over_sqrtR = abs(2 * osc1_coeff)

        # Crossover R_*^{Z[i]} where |2 osc1_coeff| sqrt(R) == |c_{-1}| / R
        r_star_2d = (abs(c_m1) / amp_chi4_over_sqrtR) ** (mp.mpf(2) / 3)
        assert float(r_star_2d) < 5000.0  # Far earlier than 1D zeta's 43,232.65!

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

    # 2D Mellin contour lock at m in (4, 12, 30)
    contour_2d_checks: List[Dict[str, object]] = []
    max_contour_2d_err = 0.0
    for m in (4, 12, 30):
        rm = r_by_m[m]
        t_star = float((mp.log(rm) + 2 * mp.log(mp.log(rm))) / mp.pi + 1)
        t_ext = t_star + 18.0
        cont_val = _mellin_2d_dedekind_integral(rm, chi4_seq, t_ext)
        err = abs(cont_val - float(s_2d_by_m[m]))
        max_contour_2d_err = max(max_contour_2d_err, err)
        assert err < 1e-10, f"2D Mellin contour error at m={m}: {err}"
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
    # 2B: Dynamic 2D W_G^2 Gamorial Eq. (7) & Zero-Flip D_P^{Z[i]} Odd-Species
    # -----------------------------------------------------------------------
    sweep_ms = [2, 3, 4, 6, 8, 10, 12, 16, 20]
    p_cutoffs = sorted(
        {math.ceil(m ** (7.0 / 3.0)) for m in sweep_ms} | {m ** 3 for m in sweep_ms}
    )
    max_p_cut = max(p_cutoffs)  # 8,000 <= U = 10,000
    # Strictly use physical Q1 Gaussian primes generated by `b_pulse_gauss` (ZERO `p % 4 == 1` proxy!)
    phys_primes_le_cut: List[Int2] = [pi for pi in primes if gauss_norm(pi) <= max_p_cut]

    # Precompute cumulative Euler factors Z_{P, Q(i)}^{(v)}(2j) for v in (-1, +1) from physical `primes`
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

        # Precompute norms/powers of ALL 7,854 primaries up to U = 10,000 once for stage traces
        all_prim_norms = [gauss_norm(a) for a in primaries]
        all_prim_nsq = [mp.mpf(na * na) for na in all_prim_norms]
        all_prim_inv2 = [mp.mpf(1) / nsq for nsq in all_prim_nsq]
        all_prim_pows: List[List[object]] = []
        cur_all = [mp.mpf(1) for _ in primaries]
        for j in range(1, j_max + 1):
            cur_all = [c * inv for c, inv in zip(cur_all, all_prim_inv2)]
            all_prim_pows.append(cur_all)

        # Map each primary to its sorted prime-factor exponents for instant local smooth-weight evaluation
        factors_map = gauss_data["factors_map"]
        prim_fac_norms = [
            [(gauss_norm(pi), e) for pi, e in factors_map[a]] for a in primaries
        ]

        zeta_qi_2 = z_qi_even[1]
        zeta_qi_4 = z_qi_even[2]
        recip_qi_2 = 1 / zeta_qi_2

        # Compute stage traces & Eq. (7) checks cleanly
        all_2d_dp_pos = True
        all_2d_eq7_ok = True
        max_2d_eq7_ratio = 0.0
        sweep_2d_records: List[Dict[str, object]] = []

        # Cache weights per p_cut (reuse if shared across tags)
        def eval_stage_2d_at_cut(p_cut: int, rm):
            r2 = rm * rm
            w_m1: List[int] = []
            w_p1: List[int] = []
            for fac_n in prim_fac_norms:
                wm = 1
                wp = 1
                for n_pi, e in fac_n:
                    if n_pi <= p_cut:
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
            for tag, p_cut in (("P_7_3", math.ceil(m ** (7.0 / 3.0))), ("P_cube", m ** 3)):
                sp_m1, sp_p1, lg_p = eval_stage_2d_at_cut(p_cut, rm)
                dp_2d = eul_by_cut[(p_cut, -1)][1] - recip_qi_2
                if dp_2d <= 0:
                    all_2d_dp_pos = False
                assert dp_2d > 0
                delta_m = lg_p - two_ell_inf
                assert delta_m > 0
                eq7_res = abs(delta_m - (rm ** 2) * dp_2d)
                # 2D analytic Eq. (7) envelope: C_2d * zeta_{Q(i)}(4) * R^4 / (3 * P^3)
                # Note split primes can double density vs 1D -> check against (2 * zeta_{Q(i)}(4) / 3) * R^4 / P^3
                eq7_bd_2d = (2 * zeta_qi_4) * (rm ** 4) / (3 * (mp.mpf(p_cut) ** 3))
                ratio = float(eq7_res / eq7_bd_2d)
                max_2d_eq7_ratio = max(max_2d_eq7_ratio, ratio)
                if eq7_res > eq7_bd_2d:
                    all_2d_eq7_ok = False
                assert eq7_res <= eq7_bd_2d
                o_2d = (sp_p1 - sp_m1) / 2
                trace_bias_res = abs((sp_m1 - s_inf) - (rm ** 2) * dp_2d)
                row[tag] = {
                    "P": p_cut,
                    "D_P_Zi": float(dp_2d),
                    "eq7_res": float(eq7_res),
                    "eq7_bd_2d": float(eq7_bd_2d),
                    "eq7_ratio": ratio,
                    "trace_bias_res": float(trace_bias_res),
                    "O_P_Zi": float(o_2d),
                    "S_m1_minus_R2DP_over_sqrtR": float((sp_m1 - (rm ** 2) * dp_2d) / mp.sqrt(rm)),
                }
            if m in (2, 4, 8, 12, 20):
                sweep_2d_records.append(row)

    assert all_2d_dp_pos and all_2d_eq7_ok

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
        "all_2d_dp_strictly_positive": all_2d_dp_pos,
        "all_2d_eq7_passed": all_2d_eq7_ok,
        "max_2d_eq7_utilization": max_2d_eq7_ratio,
        "sweep_2d_records": sweep_2d_records,
    }
