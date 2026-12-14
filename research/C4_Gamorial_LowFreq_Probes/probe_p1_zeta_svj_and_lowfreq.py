#!/usr/bin/env python3
"""
Probe P1: Infinite Zeta Trace S_{V,J}(R_m), Calibration Gate & Low-Frequency Mellin Window
"""

from __future__ import annotations

from typing import Dict, List

from mpmath import mp

from c4_common import (
    low_freq_cutoff_t,
    mobius_table,
    precompute_zeta_even_recip,
    r_spine,
    svj_trace_batch,
)


def mellin_zeta_integral(r, t_hi: float) -> object:
    with mp.workdps(26):
        r_lp = +r
        sigma = 1 + 1 / mp.log(r_lp)

        def integrand(t):
            s = sigma + mp.j * t
            return mp.re((mp.pi * (r_lp ** s)) / (2 * mp.sin(mp.pi * s / 2) * mp.zeta(s)))

        return mp.quad(integrand, [0, mp.mpf(t_hi)]) / mp.pi


def run_probe_p1() -> Dict[str, object]:
    mp.dps = 40
    m_grid = [1, 2, 3, 4, 8, 12, 16, 20, 30, 40, 50, 65, 80, 100, 125, 150]
    v_max = 4 * (150 ** 2)  # 90,000 -> (R_m/V)^2 <= 1/16 for m >= 16
    j_max = 14
    mu = mobius_table(v_max)
    zeta_recip = precompute_zeta_even_recip(j_max, dps=160)

    # Published outward enclosures in complex_gamma_anchor.md:140-145
    published = {
        1: (136592, 136593),
        2: (-541791, -541790),
        3: (-1398659, -1398655),
        4: (-1734614, -1734612),
        8: (-1972561, -1972557),
        12: (-1993380, -1993366),
    }

    with mp.workdps(160):
        r_by_m = {m: r_spine(m) for m in m_grid}
    jobs = [(m, (2 * m * m if m <= 12 else 4 * m * m), r_by_m[m]) for m in m_grid]
    s_by_m = svj_trace_batch(mu, jobs, j_max, zeta_recip, dps=160)

    # Exact first nontrivial zeta zero rho_1 = 1/2 + i*gamma_1
    rho1 = mp.findroot(lambda s: mp.zeta(s), mp.mpf("0.5") + mp.mpf("14.13472514") * mp.j)
    zp1 = mp.diff(mp.zeta, rho1)
    res_rho1_coeff = (mp.pi) / (2 * mp.sin(mp.pi * rho1 / 2) * zp1)
    # Leading s = -2 double-pole residue term: (-2 / zeta'(-2)) * log(R) / R^2
    zp_neg2 = mp.diff(mp.zeta, mp.mpf(-2))
    double_pole_coeff = float(-2 / zp_neg2)

    calibration_results: List[Dict[str, object]] = []
    trace_records: List[Dict[str, object]] = []

    for m in m_grid:
        rm = r_by_m[m]
        v_cap = 2 * m * m if m <= 12 else 4 * m * m
        s_val = s_by_m[m]

        if m in published:
            lo, hi = published[m]
            scaled = float(mp.mpf("1e6") * s_val)
            assert lo <= scaled <= hi, f"Calibration fail at m={m}: {scaled} not in [{lo}, {hi}]"
            calibration_results.append({"m": m, "V": v_cap, "scaled_1e6_S": scaled, "bracket": [lo, hi]})

        s_plus_2 = s_val + 2
        zero1_osc = 2 * mp.re(res_rho1_coeff * (rm ** rho1))
        dp_est = double_pole_coeff * float(mp.log(rm) / (rm * rm))
        trace_records.append(
            {
                "m": m,
                "R_m": float(rm),
                "V": v_cap,
                "S_Rm": float(s_val),
                "S_plus_2": float(s_plus_2),
                "S_plus_2_over_sqrtR": float(s_plus_2 / mp.sqrt(rm)),
                "double_pole_logR_over_R2_est": dp_est,
                "first_zero_osc_amp": float(abs(2 * res_rho1_coeff * mp.sqrt(rm))),
                "first_zero_osc_val": float(zero1_osc),
            }
        )

    # Low-frequency vs extended Mellin contour inversion comparisons
    contour_checks: List[Dict[str, object]] = []
    max_contour_err = 0.0
    for m in (4, 12, 30, 100):
        rm = r_spine(m)
        s_exact = s_by_m[m]
        t_star = low_freq_cutoff_t(rm)
        t_ext = t_star + 18.0
        low_int = mellin_zeta_integral(rm, t_star)
        ext_int = mellin_zeta_integral(rm, t_ext)
        full_err = float(abs(ext_int - s_exact))
        max_contour_err = max(max_contour_err, full_err)
        tol = 1e-9 if m <= 12 else 1e-11
        assert full_err < tol, f"Contour mismatch at m={m}: {full_err}"
        high_tail = float(ext_int - low_int)
        contour_checks.append(
            {
                "m": m,
                "R_m": float(rm),
                "T_star": t_star,
                "S_exact": float(s_exact),
                "low_freq_integral": float(low_int),
                "high_freq_tail": high_tail,
                "high_tail_over_sqrtR": high_tail / float(mp.sqrt(rm)),
                "ext_contour_abs_err": full_err,
            }
        )

    # Crossover radius R_* where first zeta zero amplitude overtakes (-2/zeta'(-2)) * log(R) / R^2
    amp1 = float(abs(2 * res_rho1_coeff))
    r_cross = float(
        mp.findroot(
            lambda r: amp1 * mp.sqrt(r) - abs(double_pole_coeff) * mp.log(r) / (r * r),
            mp.mpf("40000"),
        )
    )

    return {
        "ok": True,
        "calibration_6_of_6_passed": True,
        "calibration_details": calibration_results,
        "double_pole_logR_over_R2_coeff": double_pole_coeff,
        "first_zero_gamma1": float(mp.im(rho1)),
        "first_zero_amp_over_sqrtR": amp1,
        "crossover_R_star_gamma1_gt_double_pole": r_cross,
        "max_mellin_contour_err": max_contour_err,
        "contour_band_checks": contour_checks,
        "trace_samples": [r for r in trace_records if r["m"] in (1, 4, 12, 30, 65, 100, 150)],
    }
