#!/usr/bin/env python3
"""
Probe P4: Synthetic Off-Line Zero Detection Radii & Low-Frequency Collar vs Oscillatory Split
"""

from __future__ import annotations

import cmath
import math
from typing import Dict, List

from mpmath import mp

from c4_common import fast_dirichlet_L


def _collar_split_for(label: str, L_fn, r_vals: List[int]) -> List[Dict[str, object]]:
    out: List[Dict[str, object]] = []
    deltas = [0.25, 0.5, 1.0, 2.0]
    for r_num in r_vals:
        with mp.workdps(16):
            r = mp.mpf(r_num)
            sigma = 1 + 1 / mp.log(r)
            t_star = float((mp.log(r) + 2 * mp.log(mp.log(r))) / mp.pi + 1)

            def integrand(t):
                s = sigma + mp.j * t
                return mp.re((mp.pi * (r ** s)) / (2 * mp.sin(mp.pi * s / 2) * L_fn(s)))

            edges = [0.0] + [d for d in deltas if d < t_star] + [t_star]
            cum_at_edge: Dict[float, float] = {}
            cum = 0.0
            for a, b in zip(edges[:-1], edges[1:]):
                n_seg = max(1, math.ceil((b - a) / 2.0))
                seg_pts = [mp.mpf(a + (b - a) * k / n_seg) for k in range(n_seg + 1)]
                seg_val = float(mp.quad(integrand, seg_pts, method="gauss-legendre") / mp.pi)
                cum += seg_val
                cum_at_edge[b] = cum

            low_total = cum
            collars: Dict[str, Dict[str, float]] = {}
            for d in deltas:
                if d > t_star:
                    continue
                c_int = low_total if d == t_star else cum_at_edge[d]
                collars[str(d)] = {"collar": c_int, "osc_rest": low_total - c_int}

            # Locate first sign change of the integrand on (0, T_star]
            first_sign_change_t = None
            steps = 60
            prev_t = 0.02
            prev_val = float(integrand(mp.mpf(prev_t)))
            for idx in range(1, steps + 1):
                cur_t = 0.02 + (t_star - 0.02) * idx / steps
                cur_val = float(integrand(mp.mpf(cur_t)))
                if (prev_val > 0 and cur_val < 0) or (prev_val < 0 and cur_val > 0):
                    root_t = float(
                        mp.findroot(
                            lambda u: integrand(u),
                            (mp.mpf(prev_t), mp.mpf(cur_t)),
                            solver="bisect",
                            tol=mp.mpf("1e-10"),
                        )
                    )
                    first_sign_change_t = root_t
                    break
                prev_t, prev_val = cur_t, cur_val

            out.append(
                {
                    "target": label,
                    "R": r_num,
                    "sigma": float(sigma),
                    "T_star": t_star,
                    "low_freq_total": low_total,
                    "first_integrand_sign_change_t": first_sign_change_t,
                    "collar_splits": collars,
                }
            )
    return out


def run_probe_p4() -> Dict[str, object]:
    mp.dps = 26

    # 1. Synthetic off-line zero detection radii assuming unit-slope |L'(rho_0)| ~ 1
    betas = [0.6, 0.75, 0.9]
    gammas = [0.0, 2.0, 6.02095, 14.13473]
    offline_grid: List[Dict[str, object]] = []
    for beta in betas:
        for gamma in gammas:
            rho = mp.mpf(str(beta)) + mp.mpf(str(gamma)) * mp.j
            mult = 1 if gamma == 0.0 else 2
            amp = float(mult * abs(mp.pi / (2 * mp.sin(mp.pi * rho / 2))))
            # Order-1 threshold: amp * R^beta = 1 -> R = amp^{-1/beta}
            # Critical sqrt(R) overtake threshold: amp * R^{beta - 1/2} = 1 -> R = amp^{-1/(beta - 0.5)}
            log10_r_unit = (-mp.log10(amp)) / beta
            log10_r_sqrt = (-mp.log10(amp)) / (beta - 0.5)
            offline_grid.append(
                {
                    "beta0": beta,
                    "gamma0": gamma,
                    "damped_amp_over_Lp": amp,
                    "log10_R_det_order1": float(log10_r_unit),
                    "log10_R_det_sqrt": float(log10_r_sqrt),
                }
            )

    # 2. Low-frequency collar vs oscillatory strip split on sigma = 1 + 1/log R
    chi4_seq = [0, 1, 0, -1]
    r_vals = [100, 1000, 10000]
    zeta_splits = _collar_split_for("zeta", lambda s: mp.zeta(s), r_vals)
    chi4_splits = _collar_split_for(
        "chi_m4",
        lambda s: fast_dirichlet_L(complex(float(s.real), float(s.imag)), chi4_seq, k_blocks=22),
        r_vals,
    )

    return {
        "ok": True,
        "c4_guard_3_offline_zero_thresholds": offline_grid,
        "zeta_collar_splits": zeta_splits,
        "chi_m4_collar_splits": chi4_splits,
    }
