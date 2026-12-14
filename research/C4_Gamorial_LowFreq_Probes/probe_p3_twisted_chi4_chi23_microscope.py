#!/usr/bin/env python3
"""
Probe P3: Pole-Free Twisted chi_{-4} & chi_{-23} Microscope and Conjugate-Pair Bias
"""

from __future__ import annotations

import cmath
import math
from typing import Dict, List, Tuple

from mpmath import mp

from c4_common import (
    fast_dirichlet_L,
    low_freq_cutoff_t,
    mobius_table,
    pure_pulse_primes_up_to,
    r_spine,
    svj_trace_batch,
)


def _char_chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def _build_chi23_table() -> List[int]:
    tbl = [0] * 23
    for n in range(1, 23):
        tbl[n] = 1 if pow(n, 11, 23) == 1 else -1
    return tbl


def _subdivide_interval(a: float, b: float, max_step: float = 3.0) -> List[object]:
    n_seg = max(1, math.ceil((b - a) / max_step))
    return [mp.mpf(a + (b - a) * k / n_seg) for k in range(n_seg + 1)]


def _mellin_dirichlet_split(r, chi_seq: List[int], t_star: float, t_ext: float) -> Tuple[float, float]:
    with mp.workdps(14):
        r_f = float(r)
        sigma_f = 1.0 + 1.0 / math.log(r_f)

        def integrand(t):
            s = complex(sigma_f, float(t))
            val = (math.pi * (r_f ** s)) / (
                2.0 * cmath.sin(0.5 * math.pi * s) * fast_dirichlet_L(s, chi_seq, k_blocks=22)
            )
            return val.real

        low_pts = _subdivide_interval(0.0, t_star, max_step=3.0)
        tail_pts = _subdivide_interval(t_star, t_ext, max_step=3.0)
        low_int = float(mp.quad(integrand, low_pts, method="gauss-legendre") / mp.pi)
        tail_int = float(mp.quad(integrand, tail_pts, method="gauss-legendre") / mp.pi)
        return low_int, tail_int


def _analyze_character(
    label: str,
    chi_seq: List[int],
    zero_guess,
    m_grid: List[int],
    mu: List[int],
) -> Dict[str, object]:
    mod_q = len(chi_seq)
    j_max = 14
    fast_cert_err = abs(
        fast_dirichlet_L(complex(1.12, 23.0), chi_seq, k_blocks=22)
        - complex(mp.dirichlet(mp.mpc("1.12", "23.0"), chi_seq))
    )
    assert fast_cert_err < 1e-12, f"fast_dirichlet_L cert error at {label}: {fast_cert_err}"

    l0 = mp.dirichlet(0, chi_seq)
    res0 = 1 / l0
    rho1 = mp.findroot(lambda s: mp.dirichlet(s, chi_seq), zero_guess)
    l_at_rho1 = abs(mp.dirichlet(rho1, chi_seq))
    assert l_at_rho1 < mp.mpf("1e-25")

    lp1 = mp.diff(lambda s: mp.dirichlet(s, chi_seq), rho1)
    osc1_coeff = mp.pi / (2 * mp.sin(mp.pi * rho1 / 2) * lp1)
    with mp.workdps(145):
        l_even_recip = {j: 1 / mp.dirichlet(2 * j, chi_seq) for j in range(1, j_max + 1)}
        r_by_m = {m: r_spine(m) for m in m_grid}

    coeffs = [0] + [mu[n] * chi_seq[n % mod_q] for n in range(1, len(mu))]
    jobs = [(m, 4 * m * m, r_by_m[m]) for m in m_grid]
    s_by_m = svj_trace_batch(coeffs, jobs, j_max, l_even_recip, dps=145)
    trace_rows: List[Dict[str, object]] = []

    for m in m_grid:
        rm = r_by_m[m]
        s_val = s_by_m[m]
        osc_full = s_val - res0
        zero1_osc = 2 * mp.re(osc1_coeff * (rm ** rho1))
        trace_rows.append(
            {
                "m": m,
                "R_m": float(rm),
                "S_chi_Rm": float(s_val),
                "S_minus_res0": float(osc_full),
                "zero1_osc": float(zero1_osc),
                "ratio_zero1_over_S_minus_res0": float(zero1_osc / osc_full) if abs(osc_full) > 1e-18 else 0.0,
            }
        )

    contour_checks: List[Dict[str, object]] = []
    max_contour_err = 0.0
    for m in (4, 12, 30, 60):
        rm = r_spine(m)
        t_star = low_freq_cutoff_t(rm)
        t_ext = t_star + 18.0
        low_int, tail_int = _mellin_dirichlet_split(rm, chi_seq, t_star, t_ext)
        ext_int = low_int + tail_int
        err = abs(ext_int - float(s_by_m[m]))
        max_contour_err = max(max_contour_err, err)
        assert err < 1e-10, f"Dirichlet contour error at {label}, m={m}: {err}"
        contour_checks.append(
            {
                "m": m,
                "R_m": float(rm),
                "T_star": t_star,
                "S_exact": float(s_by_m[m]),
                "low_freq_integral": low_int,
                "high_freq_tail": tail_int,
                "ext_contour_abs_err": err,
            }
        )

    return {
        "label": label,
        "fast_L_cert_err": fast_cert_err,
        "L_at_0": float(l0),
        "residue_at_0": float(res0),
        "first_zero_gamma1": float(mp.im(rho1)),
        "first_zero_amp_over_sqrtR": float(abs(2 * osc1_coeff)),
        "max_contour_err": max_contour_err,
        "contour_checks": contour_checks,
        "trace_samples": [r for r in trace_rows if r["m"] in (1, 4, 12, 30, 60, 100)],
    }


def run_probe_p3() -> Dict[str, object]:
    mp.dps = 36
    m_grid = [1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 30, 40, 60, 80, 100]
    v_max = 4 * (100 ** 2)  # 40,000
    mu = mobius_table(v_max)

    chi4_seq = [0, 1, 0, -1]
    chi23_seq = _build_chi23_table()

    res_chi4 = _analyze_character("chi_m4", chi4_seq, mp.mpf("0.5") + mp.mpf("6.02") * mp.j, m_grid, mu)
    res_chi23 = _analyze_character("chi_m23", chi23_seq, mp.mpf("0.5") + mp.mpf("2.87") * mp.j, m_grid, mu)

    # C4-GUARD-2: Check sign behavior of twisted chi_{-4} bias D_P^{(chi_{-4})}
    # Using conjugation-stable prime cutoffs P (all rational primes <= P lift cleanly to Re > 0 pairs)
    g_cat = mp.catalan
    primes = pure_pulse_primes_up_to(200)
    dp_chi4_signs: List[Dict[str, object]] = []
    prod_term = mp.mpf(1)
    sign_flips = 0
    prev_sign = 0
    for p in primes:
        c = _char_chi4(p)
        if c != 0:
            prod_term *= (1 - c * (mp.mpf(p) ** (-2))) ** 2
        dp_val = float(g_cat * prod_term - 1 / g_cat)
        cur_sign = 1 if dp_val > 0 else (-1 if dp_val < 0 else 0)
        if prev_sign != 0 and cur_sign != prev_sign:
            sign_flips += 1
        prev_sign = cur_sign
        if p in (3, 5, 7, 11, 13, 17, 19, 41, 43, 197, 199):
            dp_chi4_signs.append({"P": p, "p_mod_4": p % 4, "D_P_chi4": dp_val})

    return {
        "ok": True,
        "chi_m4": res_chi4,
        "chi_m23": res_chi23,
        "c4_guard_2_twisted_bias_chi4": {
            "catalan_G": float(g_cat),
            "primes_scanned_up_to": primes[-1],
            "sign_flips_observed": sign_flips,
            "oscillates_with_p_mod_4": sign_flips > 0,
            "samples": dp_chi4_signs,
        },
    }
