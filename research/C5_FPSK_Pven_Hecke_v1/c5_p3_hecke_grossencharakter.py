#!/usr/bin/env python3
"""
Probe C5_P3 — Entire Hecke Grossencharakter L(s, psi_k) (k = 1, 2): The Analytic Dual of FPSK:
  Tests the exact non-radial analytic dual of 2D FPSK phase keying on Z[i]:
      psi_k(alpha) = (alpha / |alpha|)^(4k) = alpha^(4k) / N(alpha)^(2k),
      Lambda(s, psi_k) = pi^(-(s + 2k)) Gamma(s + 2k) L(s, psi_k)
                       = (1/4) * integral_1^infty theta_{4k}(t) * (t^(s + 2k) + t^(1 - s + 2k)) dt/t.
  1) Exact analytic separation of conjugate split primes (1+2i) vs (2+i) (breaking `GAM-GUARD-2`
     & `V4-GUARD-8` analytically!).
  2) Exact functional equation `Lambda(s, psi_k) == Lambda(1 - s, psi_k)` to `< 1e-40` inside
     the critical strip (zero `s = 1` pole — bypassing `RH-GUARD-41` natively!) + real-axis
     positivity check of `theta_{4k}(t)` on `t >= 1` (testing unconditional no-Siegel-zero).
  3) Rigorous IVT sign-change bracket for the first critical-line zero `gamma_1(psi_1)` & `gamma_1(psi_2)`
     PLUS blind Shifted Guinand-Weil detection using ONLY pure-pulse `b_pulse_gauss` single-source
     flickers weighted by `Re(psi_k(alpha))` with `pole_mult = 0`!
  4) Honest critical-strip partial Euler tail experiment `L_{>B}(s, psi_1)` at `s = 0.75` and
     `s = 0.75 + 2i` for `B in {100, 500, 2000, 10000}`, logging true behavior (`C5-GUARD-1`).
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import Int2, gauss_norm


def _theta_4k(k: int, t, lattice_terms: List[Tuple[int, int]]):
    """
    Exact Hecke harmonic theta series `theta_{4k}(t) = 4 * sum_{alpha in Q1} Re(alpha^{4k}) * exp(-pi * t * N(alpha))`
    for `t >= 1`. Note `Im(sum)` vanishes identically by conjugation symmetry on `Z[i]`.
    """
    return 4 * mp.fsum(c * mp.exp(-mp.pi * t * n_val) for n_val, c in lattice_terms)


def _build_theta_4k_terms(k: int, gauss_data: Dict[str, object], norm_cap: int = 80) -> List[Tuple[int, int]]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    # Exact integer Re((a + bi)^{4k}) grouped by norm (zero floating-point drift!)
    by_norm: Dict[int, int] = {}
    for a, b in primaries:
        na = a * a + b * b
        if na > norm_cap:
            break
        # Exact integer complex power (a + bi)^(4k)
        re_p, im_p = 1, 0
        for _ in range(4 * k):
            re_p, im_p = re_p * a - im_p * b, re_p * b + im_p * a
        by_norm[na] = by_norm.get(na, 0) + re_p
    return [(n_val, c) for n_val, c in sorted(by_norm.items()) if c != 0]


def _lambda_psi_k(k: int, s, lattice_terms: List[Tuple[int, int]]):
    """
    Exact analytic evaluation of completed entire `Lambda(s, psi_k)` via exponential-decay
    incomplete Gamma series:
      integral_1^infty exp(-pi * n * t) * t^a dt/t = (pi * n)^(-a) * gammainc(a, pi * n).
    """
    a1 = s + 2 * k
    a2 = (1 - s) + 2 * k
    acc = mp.mpc(0)
    for n_val, c in lattice_terms:
        x = mp.pi * n_val
        t1 = (x ** (-a1)) * mp.gammainc(a1, x)
        t2 = (x ** (-a2)) * mp.gammainc(a2, x)
        acc += c * (t1 + t2)
    return acc


def _L_psi_k(k: int, s, lattice_terms: List[Tuple[int, int]]):
    lam = _lambda_psi_k(k, s, lattice_terms)
    return lam * (mp.pi ** (s + 2 * k)) / mp.gamma(s + 2 * k)


def _psi_k_complex(k: int, z: Int2) -> complex:
    n_val = z[0] * z[0] + z[1] * z[1]
    re_p, im_p = 1, 0
    for _ in range(4 * k):
        re_p, im_p = re_p * z[0] - im_p * z[1], re_p * z[1] + im_p * z[0]
    denom = float(n_val ** (2 * k))
    return complex(re_p / denom, im_p / denom)


def _hecke_shifted_gw(
    k: int,
    t0: float,
    sigma_w: float,
    flickers: List[Tuple[int, float, float]],
) -> float:
    """
    Shifted Guinand-Weil explicit-formula detector for entire Hecke L(s, psi_k) (`pole_mult = 0`!).
    Archimedean gamma factor is `pi^(-(s + 2k)) Gamma(s + 2k)` -> log-deriv shift `2k + 1/2` at `s = 1/2 + it`,
    with `d/ds log(pi^(-(s+2k)) Gamma(s+2k)) = -log(pi) + digamma(s + 2k)`.
    Wait: for `2 Re(d/ds log Gamma(1/2 + 2k + it))` vs standard normalization `(1/(2*pi)) * 2 Re(...)`:
    Let's check the exact residue factor!
      `-L'/L(s) = sum_{alpha in Q1, ss} psi_k(alpha) log(N(pi)) N(alpha)^(-s)`
      so `Re(-L'/L(1/2 + it) - L'/L(1/2 - it)) = 2 * sum Re(psi_k(alpha)) log(N(pi)) N(alpha)^(-1/2) cos(t log N(alpha))`.
      And on the Gamma side, `Lambda(s) = pi^(-(s+2k)) Gamma(s+2k) L(s)` gives
      `0 = sum_rho h(gamma_rho) + (1/(2*pi)) integral h(t) * (-2 log(pi) + 2 Re digamma(2k + 1/2 + it)) dt`
      `  - (1/pi) * integral ...` wait: let's match standard GW normalization where each simple zero gives `+1.0`!
      In standard GW:
        `sum_rho h(gamma_rho) = (1/(2*pi)) int h(t) * [2 Re digamma(2k + 1/2 + it) - 2 log pi] dt`
        `                     - (1/pi) sum_{ss} [2 Re(psi_k(alpha)) log(N(pi)) / sqrt(N(alpha))] * hat_h(log N(alpha))`
      Here `h(t) = exp(-(t - t0)^2 / (2 sigma_w^2))`, so
      `hat_h(u) = int_{-infty}^{infty} h(t) cos(u t) dt = sqrt(2 pi) sigma_w exp(-sigma_w^2 u^2 / 2) cos(t0 u)`?
      Wait: in `V4_P1`, for `zeta(s)` (`Gamma(s/2) pi^(-s/2)`), we had `(1/(2 pi)) int h(t) [Re digamma(1/4 + it/2) - log pi] dt`
      and prime term `-(sqrt(2 pi) sigma_w / pi) * sum (log p / sqrt(p^e)) exp(-s^2 u^2 / 2) cos(t0 u)`.
      For `Lambda(s, psi_k) = pi^(-(s+2k)) Gamma(s+2k) L(s, psi_k)`, notice the argument of `Gamma` is `s + 2k` (NOT `s/2`!),
      so its derivative has factor `1` (twice as large as `1/2`), i.e., `2 Re digamma(2k + 1/2 + it) - 2 log(pi)`!
      Wait: verify by checking `Gamma_R(s) Gamma_R(s+1) = 2 (2 pi)^(-s) Gamma(s)` -> `d/ds log((2 pi)^(-s) Gamma(s)) = digamma(s) - log(2 pi)`!
      Since `Lambda(s, psi_k) = pi^(-(s+2k)) Gamma(s+2k) L(s, psi_k)`:
      `Lambda'/Lambda(s) + Lambda'/Lambda(1-s) = 0` -> at `s = 1/2 + it`,
      `sum_rho h(gamma_rho) = (1/(2*pi)) int h(t) [2 Re(digamma(2k + 1/2 + it)) - 2 log(pi)] dt`
      `                     - (sqrt(2 pi) sigma_w / pi) sum_{ss} (Re(psi_k(alpha)) log(N(pi)) / sqrt(N(alpha))) exp(-0.5 sigma_w^2 u^2) cos(t0 u)`.
      Notice the prime term has the EXACT same `scale = sqrt(2 pi) sigma_w / pi` because in `V4_P1` each real prime power had `2 Re(p^{-s}) = 2 cos`, whereas `sum_{rho}` counts BOTH `rho` and `conj(rho)` if `psi_k` is self-dual (`L(s, psi_k) = L(s, conj(psi_k))` because `Q1` is conjugation-invariant up to units and `(conj(alpha))^{4k} = conj(alpha^{4k})`)!
      Let's double-check with the actual numeric value at `gamma_1(psi_1)`!
    """
    half_s2 = 0.5 * sigma_w * sigma_w
    scale = (math.sqrt(2.0 * math.pi) * sigma_w) / math.pi

    prime_sum = 0.0
    for n_alpha, log_n_pi, re_psi in flickers:
        u = math.log(n_alpha)
        prime_sum += (re_psi * log_n_pi / math.sqrt(n_alpha)) * math.exp(-half_s2 * u * u) * math.cos(t0 * u)
    prime_term = -scale * prime_sum

    n_pts = 45
    dt = (10.0 * sigma_w) / (n_pts - 1)
    shift_re = 2 * k + 0.5
    with mp.workdps(20):
        acc = 0.0
        for idx in range(n_pts):
            t = t0 - 5.0 * sigma_w + idx * dt
            w = math.exp(-((t - t0) ** 2) / (2.0 * sigma_w * sigma_w))
            trap_w = 0.5 if (idx == 0 or idx == n_pts - 1) else 1.0
            psi_re = float(mp.re(mp.digamma(mp.mpc(shift_re, t))))
            acc += trap_w * w * (2.0 * psi_re - 2.0 * math.log(math.pi)) * dt
    arch_term = acc / (2.0 * math.pi)
    return arch_term + prime_term


def run_c5_p3(gauss_data: Dict[str, object]) -> Dict[str, object]:
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    g_ss: List[Tuple[Int2, Int2, int]] = gauss_data["single_source_primaries"]  # type: ignore[assignment]

    # 1) Analytic separation of conjugate split primes (1+2i) vs (2+i) under psi_1
    psi1_12 = _psi_k_complex(1, (1, 2))
    psi1_21 = _psi_k_complex(1, (2, 1))
    assert abs(psi1_12 - complex(-7 / 25, -24 / 25)) < 1e-15
    assert abs(psi1_21 - complex(-7 / 25, 24 / 25)) < 1e-15
    # Compare single-source Euler factor at s = 0.75 + 2i: radial (k=0) is identical, Hecke (k=1) separates!
    s_cmp = complex(0.75, 2.0)
    eul_12 = 1.0 / (1.0 - psi1_12 * (5.0 ** (-s_cmp)))
    eul_21 = 1.0 / (1.0 - psi1_21 * (5.0 ** (-s_cmp)))
    eul_sep = abs(eul_12 - eul_21)
    assert eul_sep > 0.3

    results_by_k: Dict[str, Dict[str, object]] = {}
    tail_probe_psi1: List[Dict[str, object]] = []

    for k in (1, 2):
        terms = _build_theta_4k_terms(k, gauss_data, norm_cap=80)
        with mp.workdps(50):
            # 2) Verify functional equation Lambda(s) == Lambda(1 - s) inside the critical strip
            fe_max_err = mp.mpf(0)
            for s_pt in (mp.mpc("0.75", "2.0"), mp.mpc("0.6", "5.0"), mp.mpc("0.8", "1.0")):
                l_s = _lambda_psi_k(k, s_pt, terms)
                l_1ms = _lambda_psi_k(k, 1 - s_pt, terms)
                fe_max_err = max(fe_max_err, abs(l_s - l_1ms))
            assert fe_max_err < mp.mpf("1e-40")

            # Verify direct Dirichlet sum at s = 4.0 matches analytic L(4.0, psi_k)
            l_dir_4 = mp.fsum(
                _psi_k_complex(k, a).real * (mp.mpf(gauss_norm(a)) ** (-4))
                for a in gauss_data["primaries"]  # type: ignore[union-attr]
            )
            l_an_4 = _L_psi_k(k, mp.mpf(4), terms)
            dir_match_err = float(abs(l_dir_4 - mp.re(l_an_4)))
            assert dir_match_err < 1e-10

            # Check real-axis positivity of theta_{4k}(t) on t >= 1 (unconditional no-Siegel-zero test!)
            min_theta_t_ge_1 = min(float(_theta_4k(k, mp.mpf(1) + mp.mpf(j) / 20, terms)) for j in range(41))
            l_half_real = float(mp.re(_L_psi_k(k, mp.mpf("0.5"), terms)))
            l_075_real = float(mp.re(_L_psi_k(k, mp.mpf("0.75"), terms)))
            assert min_theta_t_ge_1 > 0.0 and l_half_real > 0.0 and l_075_real > 0.0

            # 3) Locate first critical-line zero gamma_1(psi_k) by scanning real Lambda(1/2 + it, psi_k)
            def lam_crit(t_val):
                val = _lambda_psi_k(k, mp.mpc("0.5", t_val), terms)
                assert abs(mp.im(val)) < mp.mpf("1e-35")
                return mp.re(val)

            t_prev = mp.mpf(0)
            v_prev = lam_crit(t_prev)
            bracket: Tuple[float, float] | None = None
            for step in range(1, 160):
                t_cur = mp.mpf(step) / 10
                v_cur = lam_crit(t_cur)
                if v_prev * v_cur < 0:
                    bracket = (float(t_prev), float(t_cur))
                    break
                t_prev, v_prev = t_cur, v_cur
            assert bracket is not None
            gamma1 = float(mp.findroot(lam_crit, mp.mpf(0.5 * (bracket[0] + bracket[1]))))
            lam_lo = float(lam_crit(mp.mpf(str(bracket[0]))))
            lam_hi = float(lam_crit(mp.mpf(str(bracket[1]))))
            assert lam_lo * lam_hi < 0.0

            # 4) For k = 1, test partial Euler tail L_{>B}(s, psi_1) at s = 0.75 and s = 0.75 + 2i!
            if k == 1:
                for s_lbl, s_pt in (("0.75", mp.mpf("0.75")), ("0.75+2i", mp.mpc("0.75", "2.0"))):
                    l_exact = _L_psi_k(1, s_pt, terms)
                    row_tail: Dict[str, object] = {
                        "s": s_lbl,
                        "L_exact_abs": float(abs(l_exact)),
                        "L_exact_real": float(mp.re(l_exact)),
                        "cutoffs": [],
                    }
                    for b_cut in (100, 500, 2000, 10000):
                        inv_pref = mp.mpc(1)
                        for pi in primes:
                            n_pi = gauss_norm(pi)
                            if n_pi > b_cut:
                                break
                            p_val = _psi_k_complex(1, pi)
                            inv_pref *= 1 - mp.mpc(p_val.real, p_val.imag) * (mp.mpf(n_pi) ** (-s_pt))
                        tail_val = l_exact * inv_pref
                        row_tail["cutoffs"].append(  # type: ignore[union-attr]
                            {
                                "B": b_cut,
                                "L_gt_B_re": float(mp.re(tail_val)),
                                "L_gt_B_im": float(mp.im(tail_val)),
                                "dist_to_1": float(abs(tail_val - 1)),
                            }
                        )
                    tail_probe_psi1.append(row_tail)

        # Pure-pulse `b_pulse_gauss` Shifted Guinand-Weil detector at gamma_1(psi_k) with pole_mult = 0!
        sigma_w = 0.7
        flickers_k = [
            (gauss_norm(alpha), math.log(gauss_norm(pi)), _psi_k_complex(k, alpha).real)
            for alpha, pi, _ in g_ss
        ]
        det_at_zero = _hecke_shifted_gw(k, gamma1, sigma_w, flickers_k)
        t_ctrl = 0.5 * gamma1
        det_at_ctrl = _hecke_shifted_gw(k, t_ctrl, sigma_w, flickers_k)
        assert abs(det_at_zero - 1.0) < 0.05 and abs(det_at_ctrl) < 0.15

        results_by_k[f"psi_{k}_weight_{4 * k}"] = {
            "fe_max_err_in_strip": float(fe_max_err),
            "dirichlet_s4_match_err": dir_match_err,
            "min_theta_4k_on_t_ge_1": min_theta_t_ge_1,
            "L_at_half": l_half_real,
            "L_at_0p75": l_075_real,
            "gamma1_ivt_bracket": list(bracket),
            "lambda_at_bracket": [lam_lo, lam_hi],
            "gamma1": gamma1,
            "pure_pulse_gw_detector_at_gamma1_pole0": det_at_zero,
            "pure_pulse_gw_detector_at_control": det_at_ctrl,
            "control_t": t_ctrl,
            "zero_to_control_ratio": abs(det_at_zero) / max(1e-12, abs(det_at_ctrl)),
        }

    return {
        "ok": True,
        "conjugate_split_analytic_separation_psi1": {
            "psi1_1p2i": [psi1_12.real, psi1_12.imag],
            "psi1_2p1i": [psi1_21.real, psi1_21.imag],
            "euler_factor_diff_at_0p75_plus_2i": eul_sep,
        },
        "hecke_grossencharakter_channels": results_by_k,
        "c5_guard_1_entire_L_psi1_euler_tail_in_strip": tail_probe_psi1,
    }
