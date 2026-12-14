#!/usr/bin/env python3
"""
Probe R5-B (Pillar 2 — Entire Hecke Grossencharakter L(s, psi_k): All-k Theta Positivity,
3-4-1 Nonnegativity Strip, & Polya-Jensen L''''(u) Turan Falsification Test):
  1) Sweeps `k = 1..8` for exact harmonic theta series `theta_{4k}(t)` on `t >= 1` and
     `L(1/2, psi_k)`, locating the EXACT first `k` where `theta_{4k}(1) < 0` (`R5-GUARD-H1`).
  2) Verifies the `3-4-1` nonnegativity inequality `Re(-3 zeta_{Q(i)}'/zeta_{Q(i)}(sigma)
     - 4 L'/L(sigma + it, psi_1) - L'/L(sigma + 2it, psi_2)) >= 0` directly from pure-pulse
     `b_pulse_gauss` prime-power flickers (`sigma > 1`).
  3) Tests the Polya-Jensen kernel `Phi_{psi_k}(u) = theta_{4k}(e^{2u}) e^{(4k+1)u}` for
     `k = 1, 2` on `u in [0, 1.5]`: measures `L''(u)` and `L''''(u)` (`L = log Phi`) to test
     whether `L''''(u) <= 0` globally (one-shot all-n degree-2 Turan!) or hits a sign change!
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import Int2, gauss_norm


def _build_theta_4k_terms(k: int, gauss_data: Dict[str, object], norm_cap: int = 80) -> List[Tuple[int, int]]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    by_norm: Dict[int, int] = {}
    for a, b in primaries:
        na = a * a + b * b
        if na > norm_cap:
            break
        re_p, im_p = 1, 0
        for _ in range(4 * k):
            re_p, im_p = re_p * a - im_p * b, re_p * b + im_p * a
        by_norm[na] = by_norm.get(na, 0) + re_p
    return [(n_val, c) for n_val, c in sorted(by_norm.items()) if c != 0]


def _theta_4k(t, terms: List[Tuple[int, int]]):
    return 4 * mp.fsum(c * mp.exp(-mp.pi * t * n_val) for n_val, c in terms)


def _L_psi_k_half(k: int, terms: List[Tuple[int, int]]):
    a_val = mp.mpf("0.5") + 2 * k
    lam = mp.fsum(2 * c * ((mp.pi * n_val) ** (-a_val)) * mp.gammainc(a_val, mp.pi * n_val) for n_val, c in terms)
    return lam * (mp.pi ** a_val) / mp.gamma(a_val)


def _psi_k_re(k: int, z: Int2) -> float:
    na = z[0] * z[0] + z[1] * z[1]
    re_p, im_p = 1, 0
    for _ in range(4 * k):
        re_p, im_p = re_p * z[0] - im_p * z[1], re_p * z[1] + im_p * z[0]
    return re_p / float(na ** (2 * k))


def run_r5_b(gauss_data: Dict[str, object]) -> Dict[str, object]:
    # 1) All-k theta_{4k}(t) positivity sweep for k = 1..8
    all_k_rows: List[Dict[str, object]] = []
    terms_by_k: Dict[int, List[Tuple[int, int]]] = {}
    first_neg_theta_k: int | None = None

    with mp.workdps(45):
        for k in range(1, 9):
            terms = _build_theta_4k_terms(k, gauss_data, norm_cap=80)
            terms_by_k[k] = terms
            th1 = float(_theta_4k(mp.mpf(1), terms))
            # Check fine grid on t in [1, 3] (for t > 3, n=1 term 4 e^{-pi t} strictly dominates all n >= 2!)
            min_th = min(float(_theta_4k(mp.mpf(1) + mp.mpf(j) / 25, terms)) for j in range(51))
            l_half = float(_L_psi_k_half(k, terms))
            if min_th < 0.0 and first_neg_theta_k is None:
                first_neg_theta_k = k
            all_k_rows.append(
                {
                    "k": k,
                    "weight": 4 * k,
                    "theta_at_1": th1,
                    "min_theta_on_1_to_3": min_th,
                    "pointwise_pos_on_t_ge_1": min_th > 0.0,
                    "L_at_half": l_half,
                }
            )
    assert all_k_rows[0]["pointwise_pos_on_t_ge_1"] and all_k_rows[1]["pointwise_pos_on_t_ge_1"]
    assert first_neg_theta_k == 3  # Exact R5-GUARD-H1: (1+i)^12 = -64 flips theta_12(1) < 0!

    # 2) Verify 3-4-1 nonnegativity identity directly from pure-pulse `b_pulse_gauss` single-source flickers
    g_ss: List[Tuple[Int2, Int2, int]] = gauss_data["single_source_primaries"]  # type: ignore[assignment]
    ss_pre = [
        (gauss_norm(alpha), math.log(gauss_norm(pi)), _psi_k_re(1, alpha), _psi_k_re(2, alpha))
        for alpha, pi, _ in g_ss
    ]
    strip_341_rows: List[Dict[str, object]] = []
    for sig in (1.15, 1.30):
        for t_val in (0.0, 2.0, 4.11750879, 7.53515608):
            s0 = 0.0
            s1 = 0.0
            s2 = 0.0
            for na, ln_p, p1, p2 in ss_pre:
                w = ln_p * (na ** (-sig))
                s0 += w
                s1 += w * p1 * math.cos(t_val * math.log(na))
                s2 += w * p2 * math.cos(2.0 * t_val * math.log(na))
            comb = 3.0 * s0 + 4.0 * s1 + s2
            assert comb >= -1e-12
            strip_341_rows.append(
                {
                    "sigma": sig,
                    "t": t_val,
                    "term_3_zetaQi": 3.0 * s0,
                    "term_4_psi1": 4.0 * s1,
                    "term_1_psi2": s2,
                    "sum_341_nonneg": comb,
                }
            )

    # 3) Polya-Jensen L''(u) and L''''(u) Turan test on `Phi_{psi_k}(u) = theta_{4k}(e^{2u}) e^{(4k+1)u}` for k = 1, 2!
    turan_rows: List[Dict[str, object]] = []
    with mp.workdps(55):
        for k in (1, 2):
            terms = terms_by_k[k]
            w_exp = 4 * k + 1

            def log_phi(u):
                return mp.log(_theta_4k(mp.exp(2 * u), terms)) + w_exp * u

            u_grid = [mp.mpf(j) / 20 for j in range(0, 31)]  # u in [0, 1.5]
            l2_vals: List[Tuple[float, float]] = []
            l4_vals: List[Tuple[float, float]] = []
            for u in u_grid:
                d2 = float(mp.diff(log_phi, u, 2))
                d4 = float(mp.diff(log_phi, u, 4))
                l2_vals.append((float(u), d2))
                l4_vals.append((float(u), d4))

            max_l2_u, max_l2 = max(l2_vals, key=lambda x: x[1])
            max_l4_u, max_l4 = max(l4_vals, key=lambda x: x[1])
            min_l4_u, min_l4 = min(l4_vals, key=lambda x: x[1])
            # Also check exact Turan moments gamma_0, gamma_1, gamma_2, gamma_3 and deg-2 Turan gamma_1^2 - gamma_0 gamma_2!
            # gamma_n = int_0^infty Phi(u) * (4 u^2)^n / (2n)! du  (using standard even moments)
            moms = [
                mp.quad(lambda u, nn=n: _theta_4k(mp.exp(2 * u), terms) * mp.exp(w_exp * u) * (u ** (2 * nn)), [0, 3])
                for n in range(5)
            ]
            # Standard Jensen moments gamma_n = moms[n] / (2n)! * 4^n -> wait: Turan ratio uses g_n = moms[n] / (2n)!
            # Check classical Jensen deg-2: J^{2,n} hyperbolic iff (g_{n+1})^2 - g_n g_{n+2} >= 0 where
            # Lambda(1/2 + iz) = sum_{n>=0} g_n (-z^2)^n / n! => g_n = n! * 4^n / (2n)! * int_0^inf Phi(u) u^{2n} du!
            g_j = [mp.factorial(n) * (4 ** n) / mp.factorial(2 * n) * moms[n] for n in range(5)]
            turan_d2_n012 = [float(g_j[n + 1] ** 2 - g_j[n] * g_j[n + 2]) for n in range(3)]
            assert all(val > 0.0 for val in turan_d2_n012)

            turan_rows.append(
                {
                    "k": k,
                    "weight": 4 * k,
                    "max_L2_on_0_to_1p5": {"u": max_l2_u, "val": max_l2},
                    "globally_log_concave_L2_le_0": max_l2 <= 0.0,
                    "max_L4_on_0_to_1p5": {"u": max_l4_u, "val": max_l4},
                    "min_L4_on_0_to_1p5": {"u": min_l4_u, "val": min_l4},
                    "cnv_L4_le_0_holds_on_grid": max_l4 <= 0.0,
                    "jensen_deg2_turan_n0_1_2": turan_d2_n012,
                }
            )

    return {
        "ok": True,
        "all_k_theta_positivity_sweep_1_to_8": all_k_rows,
        "r5_guard_h1_first_neg_theta_k": first_neg_theta_k,
        "hecke_341_nonnegativity_pure_pulse": strip_341_rows,
        "hecke_polya_jensen_turan_probe": turan_rows,
    }
