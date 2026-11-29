#!/usr/bin/env python3
"""
Probe P2: Dynamic #07 Gamorial Bias-Corrected Growth & Odd-Species Balance (2 O_W = S^{(1)} - S^{(-1)})
"""

from __future__ import annotations

import math
from typing import Dict, List

from mpmath import mp

from c4_common import (
    base_trace_s1,
    divisor_weights_w2,
    log_sinh_over_x,
    mobius_table,
    pure_pulse_primes_up_to,
    r_spine,
    smooth_local_weights_table,
    svj_trace,
)


def _euler_stage_even_zeta(ps: List[int], v: int, max_j: int, dps: int = 130) -> Dict[int, object]:
    with mp.workdps(dps):
        out: Dict[int, object] = {}
        for j in range(1, max_j + 1):
            val = mp.zeta(2 * j)
            for p in ps:
                pj = mp.mpf(p) ** (-2 * j)
                val *= (1 - pj) * (1 + v * pj)
            out[j] = val
        return out


def _svj_log_gp(
    coeffs_m1: List[int],
    ps: List[int],
    v_cap: int,
    j_max: int,
    r,
    z_m1: Dict[int, object],
    dps: int = 130,
):
    """Evaluate log G_P(R) via fast physical + tail acceleration using `log(1 + R^2/n^2)`."""
    with mp.workdps(dps):
        r = +r
        r2 = r * r
        phys = mp.fsum(
            coeffs_m1[n] * mp.log1p(r2 / (n * n))
            for n in range(1, v_cap + 1)
            if coeffs_m1[n] != 0
        )
        tail_corr = mp.mpf(0)
        r_pow = r2
        sign = mp.mpf(1)
        inv_nsq = [mp.mpf(0)] + [mp.mpf(1) / (n * n) for n in range(1, v_cap + 1)]
        cur_pow = [mp.mpf(1) for _ in range(v_cap + 1)]
        for j in range(1, j_max + 1):
            for n in range(1, v_cap + 1):
                if coeffs_m1[n] != 0:
                    cur_pow[n] *= inv_nsq[n]
            pref_sum = mp.fsum(
                coeffs_m1[n] * cur_pow[n]
                for n in range(1, v_cap + 1)
                if coeffs_m1[n] != 0
            )
            tail_corr += (sign / j) * r_pow * ((+z_m1[j]) - pref_sum)
            r_pow *= r2
            sign = -sign
        return phys + tail_corr


def run_probe_p2() -> Dict[str, object]:
    mp.dps = 40
    j_max = 12
    all_primes = pure_pulse_primes_up_to(30000)

    # Exactness gate against brute-force d | W^2 divisor sum for P in {5, 7, 11}, R in {2, 4}
    exact_gate_max_err = mp.mpf(0)
    v_gate = 200
    for p_thresh in (5, 7, 11):
        ps = [p for p in all_primes if p <= p_thresh]
        for r_val in (mp.mpf(2), mp.mpf(4)):
            for v in (-1, 0, 1):
                z_eul = _euler_stage_even_zeta(ps, v, j_max, dps=130)
                coeffs = smooth_local_weights_table(ps, v, v_gate)
                acc_val = svj_trace(coeffs, v_gate, j_max, r_val, z_eul, dps=130)
                div_val = mp.fsum(c * base_trace_s1(r_val / d) for d, c in divisor_weights_w2(ps, v))
                err = abs(acc_val - div_val)
                exact_gate_max_err = max(exact_gate_max_err, err)
                assert err < mp.mpf("1e-18")
            # log G_P check for v = -1
            z_m1 = _euler_stage_even_zeta(ps, -1, j_max, dps=130)
            coeffs_m1 = smooth_local_weights_table(ps, -1, v_gate)
            lg_acc = _svj_log_gp(coeffs_m1, ps, v_gate, j_max, r_val, z_m1, dps=130)
            lg_div = mp.fsum(c * log_sinh_over_x(mp.pi * r_val / d) for d, c in divisor_weights_w2(ps, -1))
            err_lg = abs(lg_acc - lg_div)
            exact_gate_max_err = max(exact_gate_max_err, err_lg)
            assert err_lg < mp.mpf("1e-18")

    # Sweep m in [2..30] at P = ceil(m^{7/3}) and P = m^3
    m_list = [2, 3, 4, 6, 8, 10, 12, 16, 20, 25, 30]
    v_max = 4 * (30 ** 2)  # 3,600
    mu = mobius_table(v_max)
    with mp.workdps(130):
        z_full = {j: 1 / mp.zeta(2 * j) for j in range(1, j_max + 1)}
    z_full_m1 = z_full
    zeta2 = mp.zeta(2)
    zeta4 = mp.zeta(4)

    sweep_records: List[Dict[str, object]] = []
    all_eq7_ok = True
    max_trace_bias_ratio = 0.0

    for m in m_list:
        with mp.workdps(130):
            rm = r_spine(m)
        v_cap = 4 * m * m
        s_inf = svj_trace(mu, v_cap, j_max, rm, z_full, dps=130)
        two_ell_inf = _svj_log_gp(mu, [], v_cap, j_max, rm, z_full_m1, dps=130)

        row: Dict[str, object] = {"m": m, "R_m": float(rm), "sqrt_R_m": float(mp.sqrt(rm))}
        for tag, p_thresh in (("P_7_3", math.ceil(m ** (7.0 / 3.0))), ("P_cube", m ** 3)):
            ps = [p for p in all_primes if p <= p_thresh]
            coeffs_m1 = smooth_local_weights_table(ps, -1, v_cap)
            coeffs_p1 = smooth_local_weights_table(ps, 1, v_cap)
            z_m1 = _euler_stage_even_zeta(ps, -1, j_max, dps=130)
            z_p1 = _euler_stage_even_zeta(ps, 1, j_max, dps=130)

            sp_m1 = svj_trace(coeffs_m1, v_cap, j_max, rm, z_m1, dps=130)
            sp_p1 = svj_trace(coeffs_p1, v_cap, j_max, rm, z_p1, dps=130)
            lg_p = _svj_log_gp(coeffs_m1, ps, v_cap, j_max, rm, z_m1, dps=130)

            dp = zeta2 * mp.fprod([(1 - mp.mpf(p) ** (-2)) ** 2 for p in ps]) - 1 / zeta2
            delta_m = lg_p - two_ell_inf
            assert delta_m > 0
            eq7_res = abs(delta_m - (rm ** 2) * dp)
            eq7_bd = zeta4 * (rm ** 4) / (3 * (mp.mpf(p_thresh) ** 3))
            if eq7_res > eq7_bd:
                all_eq7_ok = False
            assert eq7_res <= eq7_bd

            # Derivative trace bias law: |S_P^{(-1)}(R) - S(R) - R^2 D_P|
            trace_bias_res = abs((sp_m1 - s_inf) - (rm ** 2) * dp)
            max_trace_bias_ratio = max(max_trace_bias_ratio, float(trace_bias_res / eq7_bd))

            # Bias-corrected log G_P(R_m) - R_m^2 D_P and exact odd-species 2 O_W = S^{(1)} - S^{(-1)}
            corr_log = lg_p - (rm ** 2) * dp
            odd_species_stage = (sp_p1 - sp_m1) / 2
            odd_species_inf_approx = odd_species_stage + ((rm ** 2) * dp) / 2  # leading +R^2 D_P / 2 correction
            target_lead = (3 / (2 * mp.pi)) * rm

            row[tag] = {
                "P": p_thresh,
                "num_primes": len(ps),
                "D_P": float(dp),
                "eq7_res": float(eq7_res),
                "eq7_bound": float(eq7_bd),
                "trace_bias_res": float(trace_bias_res),
                "bias_corrected_log_G": float(corr_log),
                "bias_corrected_log_G_over_sqrtR": float(corr_log / mp.sqrt(rm)),
                "odd_species_O_P": float(odd_species_stage),
                "O_P_minus_3R_over_2pi_over_sqrtR": float((odd_species_stage - target_lead) / mp.sqrt(rm)),
                "trace_minus_R2DP_over_sqrtR": float((sp_m1 - (rm ** 2) * dp) / mp.sqrt(rm)),
                "O_inf_est_minus_3R_over_2pi_over_sqrtR": float((odd_species_inf_approx - target_lead) / mp.sqrt(rm)),
            }
        sweep_records.append(row)

    return {
        "ok": True,
        "exact_gate_max_err": float(exact_gate_max_err),
        "all_eq7_passed": all_eq7_ok,
        "max_trace_bias_res_over_eq7_bd": max_trace_bias_ratio,
        "sweep_m_list": m_list,
        "sweep_records": [r for r in sweep_records if r["m"] in (2, 4, 8, 12, 20, 30)],
    }
