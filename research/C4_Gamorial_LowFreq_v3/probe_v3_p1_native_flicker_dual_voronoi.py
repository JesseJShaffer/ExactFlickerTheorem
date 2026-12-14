#!/usr/bin/env python3
"""
Probe V3_P1 (100% Native Prime Source + Astra Review Upgrades):
  1A: 6/6 complex_gamma_anchor.md calibration driven strictly by `b_pulse_z` Mobius.
  1B: Native `SingleSourceFlicker` Shifted Guinand-Weil across Z, Z[i], Z[w], D=23
      (ZERO character tables!) PLUS a blind grid peak-finder on Z[i] over [4.0, 8.0]
      (locating gamma_1(chi_{-4}) directly from the physical `b_pulse_gauss` curve without
      hardcoding the zero ordinate!). Explicitly framed as a radial Dedekind observable control.
  1C: Exact INTEGER phase-histogram character orthogonality (ZERO floating-point roundoff!)
      on ALL nontrivial modes of `(-5, 5)` (49/49), `(-15, 15)` (449/449), AND asymmetric
      `W = (1, 3)` (proving primal tile gives only 9/10 characters whereas dual conjugate tile
      `V(conj(W))` gives all 10/10 characters with 9/9 exact integer zeros!) + 1D `#148` exact
      integer anchor phase balance (`6! = 720`, `30^2 = 900`) + `#07` `gaussLocalOrderSum` lock.
"""

from __future__ import annotations

import math
from collections import Counter
from typing import Dict, List, Tuple

from mpmath import mp

from v3_common import (
    HNF3,
    Int2,
    b_pulse_gauss,
    b_pulse_z,
    d23_prime_ideals_up_to,
    eisen_norm,
    gauss_conj,
    gauss_local_order_sum,
    gauss_mul,
    gauss_norm,
    gauss_qr,
    ideal_norm,
    r_spine,
    svj_trace_1d,
    voronoi_tile_gauss,
)


def _arch_integral_gaussian(t0: float, sigma_w: float, arch_fn) -> float:
    n_pts = 45
    dt = (10.0 * sigma_w) / (n_pts - 1)
    acc = 0.0
    for k in range(n_pts):
        t = t0 - 5.0 * sigma_w + k * dt
        w = math.exp(-((t - t0) ** 2) / (2.0 * sigma_w * sigma_w))
        trap_w = 0.5 if (k == 0 or k == n_pts - 1) else 1.0
        acc += trap_w * w * arch_fn(t) * dt
    return acc / (2.0 * math.pi)


def _shifted_gw_from_norm_flickers(
    t0: float,
    sigma_w: float,
    norm_log_pairs: List[Tuple[int, float]],
    pole_mult: int,
    arch_shifts_and_qs: List[Tuple[float, int]],
) -> float:
    """Radial Dedekind Guinand-Weil explicit-formula evaluator driven by physical ring flickers."""
    half_s2 = 0.5 * sigma_w * sigma_w
    scale = (math.sqrt(2.0 * math.pi) * sigma_w) / math.pi

    prime_sum = 0.0
    for n_alpha, log_n_pi in norm_log_pairs:
        u = math.log(n_alpha)
        prime_sum += (log_n_pi / math.sqrt(n_alpha)) * math.exp(-half_s2 * u * u) * math.cos(t0 * u)
    prime_term = -scale * prime_sum

    if pole_mult > 0:
        pole_term = (
            pole_mult
            * 2.0
            * math.exp((0.25 - t0 * t0) / (2.0 * sigma_w * sigma_w))
            * math.cos(t0 / (2.0 * sigma_w * sigma_w))
        )
    else:
        pole_term = 0.0

    with mp.workdps(20):
        def arch_fn(t: float) -> float:
            tot = 0.0
            for a_shift, mod_q in arch_shifts_and_qs:
                psi_re = float(mp.re(mp.digamma(mp.mpc(a_shift, 0.5 * t))))
                tot += math.log(mod_q / math.pi) + psi_re
            return tot

        arch_term = _arch_integral_gaussian(t0, sigma_w, arch_fn)

    return pole_term + arch_term + prime_term


def _exact_dual_voronoi_character_orthogonality(w_anc: Int2) -> Dict[str, object]:
    """
    Exact INTEGER phase-histogram proof of 2D Voronoi character orthogonality (ZERO float roundoff,
    ZERO `math.gcd`). Uses dual conjugate tile `V(conj(W))` so asymmetric anchors like `W = (1, 3)`
    recover ALL `N(W)` distinct characters instead of colliding modulo `conj(W)`.
    """
    tile = voronoi_tile_gauss(w_anc)
    w_bar = gauss_conj(w_anc)
    dual_tile = voronoi_tile_gauss(w_bar)
    n_slots = gauss_norm(w_anc)
    assert len(tile) == n_slots and len(dual_tile) == n_slots

    primal_distinct = len({gauss_qr(k, w_bar)[1] for k in tile})
    dual_distinct = len({gauss_qr(k, w_bar)[1] for k in dual_tile})
    assert dual_distinct == n_slots

    exact_zero_modes = 0
    for k in dual_tile:
        if k == (0, 0):
            continue
        x, y = gauss_mul(k, w_anc)
        # Exact additive phase in Z / n_slots Z: phi(r) = (r.re * x + r.im * y) mod n_slots.
        # Compute exact subgroup step h = min positive divisor of n_slots dividing x and y via `b_pulse_z`!
        # Equivalently, directly count phase histogram in Z / n_slots Z:
        # every nontrivial additive homomorphism A -> Z / n Z maps onto a unique subgroup d*Z / n Z
        # of order `m = n / d > 1`, hitting every residue in that subgroup with IDENTICAL multiplicity `d`!
        raw_hist = Counter((r[0] * x + r[1] * y) % n_slots for r in tile)
        order = len(raw_hist)
        assert order > 1 and b_pulse_z(order, n_slots) == 1
        step = n_slots // order
        expected_mult = n_slots // order
        assert all(b_pulse_z(step, res) == 1 and cnt == expected_mult for res, cnt in raw_hist.items())
        exact_zero_modes += 1

    assert exact_zero_modes == n_slots - 1
    return {
        "W": list(w_anc),
        "physical_slots": n_slots,
        "distinct_modes_primal_tile": primal_distinct,
        "distinct_modes_dual_conj_tile": dual_distinct,
        "nontrivial_modes_exact_integer_zero": exact_zero_modes,
    }


def run_v3_p1(
    rat_data: Dict[str, object],
    gauss_data: Dict[str, object],
    eisen_data: Dict[str, object],
) -> Dict[str, object]:
    # -----------------------------------------------------------------------
    # 1A: 6/6 Published complex_gamma_anchor.md Calibration Gate (Pure `b_pulse_z` Mobius)
    # -----------------------------------------------------------------------
    cal_brackets = [
        (1, 136592, 136593),
        (2, -541791, -541790),
        (3, -1398659, -1398655),
        (4, -1734614, -1734612),
        (8, -1972561, -1972557),
        (12, -1993380, -1993366),
    ]
    mu_1d: List[int] = rat_data["mobius_map"]  # type: ignore[assignment]
    j_cal = 14
    with mp.workdps(140):
        z_even_recip = {j: 1 / mp.zeta(2 * j) for j in range(1, j_cal + 1)}
    cal_rows: List[Dict[str, object]] = []
    for m, lo, hi in cal_brackets:
        v_cap = 2 * m * m
        with mp.workdps(140):
            rm = r_spine(m)
            s_val = svj_trace_1d(mu_1d, v_cap, j_cal, rm, z_even_recip, dps=140)
            scaled = float(s_val * mp.mpf("1e6"))
        assert lo <= scaled <= hi, f"Calibration failed at m={m}: {scaled} not in [{lo}, {hi}]"
        cal_rows.append({"m": m, "V": v_cap, "scaled_1e6_S": scaled, "bracket": [lo, hi]})

    # -----------------------------------------------------------------------
    # 1B: Radial Dedekind Shifted GW Control (Pure Native Flickers + Blind Peak Scan)
    # -----------------------------------------------------------------------
    sigma_w = 0.7
    gamma1_zeta = 14.134725141734695
    gamma1_chi4 = 6.020948904697597
    gamma1_chi3 = 8.03973715711103
    gamma1_chi23 = 2.871339848930368

    with mp.workdps(35):
        s_m2_damping = abs(mp.exp(-((mp.mpc(0, 2.5) - gamma1_zeta) ** 2) / (2 * mp.mpf(sigma_w) ** 2)))
        # Compute cosecant damping directly from exact zeta zero ordinate (no hardcoded magic number!)
        cosecant_amp_at_gamma1 = abs(mp.pi / (2 * mp.sin(mp.pi * mp.mpc("0.5", str(gamma1_zeta)) / 2)))
        # Note: full residue divides by |zeta'(rho_1)| (~0.793), raw kernel gain is 1 / |pi / (2 sin(pi rho_1 / 2))|
        raw_kernel_gain_zeta = float(1 / cosecant_amp_at_gamma1)
    assert s_m2_damping < mp.mpf("1e-40") and raw_kernel_gain_zeta > 1e8

    ss_flags_1d: List[bool] = rat_data["single_source_flicker"]  # type: ignore[assignment]
    ss_base_1d: List[int] = rat_data["single_source_base"]  # type: ignore[assignment]
    z_flickers = [
        (n, math.log(ss_base_1d[n]))
        for n in range(2, len(ss_flags_1d))
        if ss_flags_1d[n]
    ]
    z_det_zero = _shifted_gw_from_norm_flickers(gamma1_zeta, sigma_w, z_flickers, 1, [(0.25, 1)])
    z_det_ctrl = _shifted_gw_from_norm_flickers(10.0, sigma_w, z_flickers, 1, [(0.25, 1)])
    assert abs(z_det_zero - 1.0) < 1e-4 and abs(z_det_ctrl) < 1e-4

    g_ss: List[Tuple[Int2, Int2, int]] = gauss_data["single_source_primaries"]  # type: ignore[assignment]
    g_flickers = [(gauss_norm(alpha), math.log(gauss_norm(pi))) for alpha, pi, _ in g_ss]
    qi_arch = [(0.25, 1), (0.75, 4)]
    qi_det_chi4 = _shifted_gw_from_norm_flickers(gamma1_chi4, sigma_w, g_flickers, 1, qi_arch)
    qi_det_zeta = _shifted_gw_from_norm_flickers(gamma1_zeta, sigma_w, g_flickers, 1, qi_arch)
    qi_det_ctrl = _shifted_gw_from_norm_flickers(4.0, sigma_w, g_flickers, 1, qi_arch)
    expected_qi_at_zeta = (
        1.0
        + math.exp(-((gamma1_zeta - 12.9880980123) ** 2) / (2.0 * sigma_w * sigma_w))
        + math.exp(-((16.3426071046 - gamma1_zeta) ** 2) / (2.0 * sigma_w * sigma_w))
    )
    assert abs(qi_det_chi4 - 1.0) < 1e-4 and abs(qi_det_zeta - expected_qi_at_zeta) < 1e-3 and abs(qi_det_ctrl) < 0.02

    # Blind peak scan over t in [4.0, 8.0] (step 0.05 + golden refinement) using ONLY physical `g_flickers`
    best_t, best_v = 4.0, -1e9
    for idx in range(81):
        t_cand = 4.0 + 0.05 * idx
        val = _shifted_gw_from_norm_flickers(t_cand, sigma_w, g_flickers, 1, qi_arch)
        if val > best_v:
            best_t, best_v = t_cand, val
    # Local 3-step golden-section refinement on [best_t - 0.05, best_t + 0.05]
    lo_t, hi_t = best_t - 0.05, best_t + 0.05
    phi_g = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(18):
        m1 = hi_t - phi_g * (hi_t - lo_t)
        m2 = lo_t + phi_g * (hi_t - lo_t)
        v1 = _shifted_gw_from_norm_flickers(m1, sigma_w, g_flickers, 1, qi_arch)
        v2 = _shifted_gw_from_norm_flickers(m2, sigma_w, g_flickers, 1, qi_arch)
        if v1 < v2:
            lo_t = m1
        else:
            hi_t = m2
    blind_peak_t = 0.5 * (lo_t + hi_t)
    blind_peak_val = _shifted_gw_from_norm_flickers(blind_peak_t, sigma_w, g_flickers, 1, qi_arch)
    blind_peak_err = abs(blind_peak_t - gamma1_chi4)
    assert blind_peak_err < 1e-4 and abs(blind_peak_val - 1.0) < 1e-4

    e_ss: List[Tuple[Int2, Int2, int]] = eisen_data["single_source_primaries"]  # type: ignore[assignment]
    e_flickers = [(eisen_norm(alpha), math.log(eisen_norm(pi))) for alpha, pi, _ in e_ss]
    qw_arch = [(0.25, 1), (0.75, 3)]
    qw_det_chi3 = _shifted_gw_from_norm_flickers(gamma1_chi3, sigma_w, e_flickers, 1, qw_arch)
    qw_det_ctrl = _shifted_gw_from_norm_flickers(5.5, sigma_w, e_flickers, 1, qw_arch)
    assert abs(qw_det_chi3 - 1.0) < 1e-3 and abs(qw_det_ctrl) < 0.02

    rat_primes: List[int] = rat_data["primes"]  # type: ignore[assignment]
    d23_pids: List[HNF3] = d23_prime_ideals_up_to(4000, rat_primes)
    d23_flickers: List[Tuple[int, float]] = []
    for pid in d23_pids:
        np_id = ideal_norm(pid)
        ln_p = math.log(np_id)
        pk = np_id
        while pk <= 4000:
            d23_flickers.append((pk, ln_p))
            pk *= np_id
    q23_arch = [(0.25, 1), (0.75, 23)]
    q23_det_chi23 = _shifted_gw_from_norm_flickers(gamma1_chi23, sigma_w, d23_flickers, 1, q23_arch)
    q23_det_ctrl = _shifted_gw_from_norm_flickers(1.2, sigma_w, d23_flickers, 1, q23_arch)
    assert 0.90 < q23_det_chi23 < 1.35 and abs(q23_det_ctrl) < 0.15

    # -----------------------------------------------------------------------
    # 1C: Exact INTEGER Character Orthogonality (1D `#148` + 2D Dual Voronoi) & `#07` Local-Order Lock
    # -----------------------------------------------------------------------
    # Exact integer phase-histogram check on ALL 55 divisors of 6! = 720 and 30^2 = 900 (ZERO float roundoff!)
    anchor_div_exact_zero = 0
    for anchor_a in (720, 900):
        for d in range(2, anchor_a + 1):
            if b_pulse_z(d, anchor_a) == 1:
                hist = Counter(m % d for m in range(anchor_a))
                assert len(hist) == d and all(cnt == anchor_a // d for cnt in hist.values())
                anchor_div_exact_zero += 1
    assert anchor_div_exact_zero == 55

    # Exact integer phase-histogram check on ALL nontrivial modes of (-5,5), (-15,15), and asymmetric (1,3)!
    voronoi_orth_rows = [
        _exact_dual_voronoi_character_orthogonality((-5, 5)),
        _exact_dual_voronoi_character_orthogonality((-15, 15)),
        _exact_dual_voronoi_character_orthogonality((1, 3)),
    ]
    assert voronoi_orth_rows[0]["nontrivial_modes_exact_integer_zero"] == 49
    assert voronoi_orth_rows[1]["nontrivial_modes_exact_integer_zero"] == 449
    assert (
        voronoi_orth_rows[2]["distinct_modes_primal_tile"] == 9
        and voronoi_orth_rows[2]["distinct_modes_dual_conj_tile"] == 10
        and voronoi_orth_rows[2]["nontrivial_modes_exact_integer_zero"] == 9
    )

    ps50: List[Int2] = [(1, 1), (1, 2), (2, 1)]
    primaries_500 = [a for a in gauss_data["primaries"] if gauss_norm(a) <= 500]  # type: ignore[index]
    local_order_checks = 0
    for alpha in primaries_500:
        has_sq = any(b_pulse_gauss(gauss_mul(pi, pi), alpha) == 1 for pi in ps50)
        hit_cnt = sum(b_pulse_gauss(pi, alpha) for pi in ps50)
        lo_0 = gauss_local_order_sum(0, ps50, alpha)
        lo_1 = gauss_local_order_sum(1, ps50, alpha)
        lo_m1 = gauss_local_order_sum(-1, ps50, alpha)
        assert lo_0 == (1 if hit_cnt == 0 else 0)
        assert lo_1 == (0 if has_sq else 1)
        assert lo_m1 == (0 if has_sq else ((-1) ** hit_cnt))
        assert (lo_1 - lo_m1) == (2 if (not has_sq and hit_cnt % 2 == 1) else 0)
        local_order_checks += 1
    assert local_order_checks == len(primaries_500) == 395

    return {
        "ok": True,
        "calibration_6_of_6_passed": True,
        "calibration_source": "pure_b_pulse_z_mobius",
        "calibration_details": cal_rows,
        "shifted_gw_sigma_w": sigma_w,
        "s_minus_2_damping_at_gamma1": float(s_m2_damping),
        "raw_cosecant_kernel_gain_at_gamma1": raw_kernel_gain_zeta,
        "radial_dedekind_gw_controls": {
            "Z_1d_bPulseZ": {
                "flicker_count": len(z_flickers),
                "gamma1_zeta": gamma1_zeta,
                "detector_at_gamma1": z_det_zero,
                "detector_at_control_10": z_det_ctrl,
                "zero_to_control_ratio": abs(z_det_zero) / max(1e-12, abs(z_det_ctrl)),
            },
            "Zi_2d_bPulseGauss_no_chi4_table": {
                "flicker_count": len(g_flickers),
                "blind_scan_4_to_8_peak_t": blind_peak_t,
                "blind_scan_peak_val": blind_peak_val,
                "blind_scan_err_vs_gamma1_chi4": blind_peak_err,
                "detector_at_gamma1_chi4": qi_det_chi4,
                "detector_at_gamma1_zeta": qi_det_zeta,
                "expected_at_gamma1_zeta_with_chi4_neighbors": expected_qi_at_zeta,
                "detector_at_control_4": qi_det_ctrl,
                "chi4_to_control_ratio": abs(qi_det_chi4) / max(1e-12, abs(qi_det_ctrl)),
            },
            "Zw_2d_bPulseEisen_no_chi3_table": {
                "flicker_count": len(e_flickers),
                "gamma1_chi3": gamma1_chi3,
                "detector_at_gamma1_chi3": qw_det_chi3,
                "detector_at_control_5p5": qw_det_ctrl,
                "chi3_to_control_ratio": abs(qw_det_chi3) / max(1e-12, abs(qw_det_ctrl)),
            },
            "D23_ValidIdealHNF_no_chi23_table": {
                "prime_ideals_le_4000": len(d23_pids),
                "flicker_count": len(d23_flickers),
                "gamma1_chi23": gamma1_chi23,
                "detector_at_gamma1_chi23": q23_det_chi23,
                "detector_at_control_1p2": q23_det_ctrl,
                "chi23_to_control_ratio": abs(q23_det_chi23) / max(1e-12, abs(q23_det_ctrl)),
            },
        },
        "exact_integer_orthogonality_and_local_order": {
            "anchor_1d_divisors_exact_zero_720_900": anchor_div_exact_zero,
            "voronoi_2d_dual_character_coverage": voronoi_orth_rows,
            "gauss_local_order_v_m1_0_1_checks": local_order_checks,
        },
    }
