#!/usr/bin/env python3
"""
Probe R5-A (Pillar 1 — Wall #1 `ContourResidueShiftContract` Finite-Rectangle Cauchy Numerics):
  Directly tests the 2-stage Run-5 discharge strategy for `GuinandWeilContourMellinExplicitBridge.lean`:
    Stage 5A: Exact finite-rectangle Cauchy residue shift on `[1 - sigma, sigma] x [-T, T]` for
              `completedRiemannZeta` (`xi`) and `completedLFunction(chi_{-4})` (`Lambda_4`) paired
              with `gaussianToeplitzWeilKernel` `Phi(z) = (pi / alpha) * exp((z - i*t0)^2 / (2*alpha))`.
    Stage 5B: Super-exponential decay of top/bottom horizontal caps `H_+(T), H_-(T)` as `T` grows
              (`T = 5, 10, 15, 20, 30`), demonstrating that ANY crude polynomial `logDeriv` bound
              on zero-free horizontal heights `T_k in [k, k+1]` kills `H_pm(T_k) -> 0` cleanly!
"""

from __future__ import annotations

import math
from typing import Dict, List

from mpmath import mp


def _phi_weil(z, alpha, t0):
    """Single-point Gaussian-Toeplitz Weil kernel `Phi(z) = (pi / alpha) * exp((z - i t0)^2 / (2 alpha))`."""
    return (mp.pi / alpha) * mp.exp(((z - mp.j * t0) ** 2) / (2 * alpha))


def _logderiv_xi(s):
    """Exact log-derivative of completed entire `xi_0(s) = pi^{-s/2} Gamma(s/2) zeta(s)` (poles at s=0, 1)."""
    # d/ds log(pi^{-s/2} Gamma(s/2) zeta(s)) = -log(pi)/2 + digamma(s/2)/2 + zeta'(s)/zeta(s)
    return -mp.log(mp.pi) / 2 + mp.digamma(s / 2) / 2 + mp.diff(mp.zeta, s) / mp.zeta(s)


def _logderiv_lambda4(s):
    """Exact log-derivative of completed entire `Lambda(s, chi_{-4}) = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi_{-4})`."""
    chi4 = [0, 1, 0, -1]
    l_fn = lambda z: mp.dirichlet(z, chi4)
    return mp.log(4 / mp.pi) / 2 + mp.digamma((s + 1) / 2) / 2 + mp.diff(l_fn, s) / l_fn(s)


def _subdivide(a: float, b: float, step: float = 2.0) -> List[object]:
    n = max(1, math.ceil(abs(b - a) / step))
    return [mp.mpf(a) + (mp.mpf(b) - mp.mpf(a)) * k / n for k in range(n + 1)]


def run_r5_a() -> Dict[str, object]:
    sigma = mp.mpf("1.5")
    left_re = 1 - sigma  # -0.5
    alpha = mp.mpf("1.0")
    t0_zero = mp.mpf("0.0")
    t0_shift = mp.mpf("6.0")

    # 1) Measure horizontal cap decay `|H_+(T)|` at T = 5, 10, 15, 20, 30 for xi (t0=0) and Lambda_4 (t0=6)
    cap_decay_rows: List[Dict[str, object]] = []
    with mp.workdps(35):
        for t_cap in (5, 10, 15, 20, 30):
            t_mp = mp.mpf(t_cap)
            # Top horizontal cap from x = left_re to sigma at y = +T:
            # (1 / (2 pi i)) * int_{left_re}^{sigma} logDeriv(x + i T) * Phi((x - 1/2) + i T) dx
            h_xi = mp.quad(
                lambda x: _logderiv_xi(mp.mpc(x, t_mp)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), t_mp), alpha, t0_zero),
                [left_re, sigma],
                method="gauss-legendre",
            ) / (2 * mp.pi * mp.j)

            h_chi4_sh = mp.quad(
                lambda x: _logderiv_lambda4(mp.mpc(x, t_mp)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), t_mp), alpha, t0_shift),
                [left_re, sigma],
                method="gauss-legendre",
            ) / (2 * mp.pi * mp.j)

            gauss_env_0 = float(mp.exp(-(t_mp ** 2) / (2 * alpha)))
            gauss_env_6 = float(mp.exp(-((t_mp - t0_shift) ** 2) / (2 * alpha)))
            cap_decay_rows.append(
                {
                    "T": t_cap,
                    "abs_H_top_xi_t0_0": float(abs(h_xi)),
                    "gaussian_exp_t0_0": gauss_env_0,
                    "abs_H_top_chi4_t0_6": float(abs(h_chi4_sh)),
                    "gaussian_exp_t0_6": gauss_env_6,
                }
            )
    assert cap_decay_rows[-1]["abs_H_top_xi_t0_0"] < 1e-180
    assert cap_decay_rows[-1]["abs_H_top_chi4_t0_6"] < 1e-120

    # 2) Exact Finite-Rectangle Cauchy Residue Shift Verification on `[-0.5, 1.5] x [-T, T]`:
    #    Test `Lambda(s, chi_{-4})` (entire -> ZERO poles!) at `T = 12.0` (encloses +-gamma_1 = +-6.02095
    #    and +-gamma_2 = +-10.24377; next zero gamma_3 = 12.98810 is strictly outside `[-12, 12]`!)
    #    and `xi_0(s)` at `T = 16.0` (encloses poles s = 0, 1 with residue -1 each + +-gamma_1 = +-14.13473;
    #    next zero gamma_2 = 21.02204 is strictly outside `[-16, 16]`!).
    with mp.workdps(30):
        # 2a) chi_{-4} on [-0.5, 1.5] x [-12, 12] with t0 = 6.0 (high SNR on gamma_1 = 6.02095!)
        t_rect4 = mp.mpf("12.0")
        chi4_seq = [0, 1, 0, -1]
        g1_4 = mp.im(mp.findroot(lambda s: mp.dirichlet(s, chi4_seq), mp.mpc("0.5", "6.02095")))
        g2_4 = mp.im(mp.findroot(lambda s: mp.dirichlet(s, chi4_seq), mp.mpc("0.5", "10.24377")))
        pts_v4 = _subdivide(-12.0, 12.0, step=1.5)
        right4 = mp.quad(
            lambda t: _logderiv_lambda4(mp.mpc(sigma, t)) * _phi_weil(mp.mpc(sigma - mp.mpf("0.5"), t), alpha, t0_shift) * mp.j,
            pts_v4,
            method="gauss-legendre",
        )
        left4 = mp.quad(
            lambda t: _logderiv_lambda4(mp.mpc(left_re, t)) * _phi_weil(mp.mpc(left_re - mp.mpf("0.5"), t), alpha, t0_shift) * mp.j,
            pts_v4,
            method="gauss-legendre",
        )
        top4 = mp.quad(
            lambda x: _logderiv_lambda4(mp.mpc(x, t_rect4)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), t_rect4), alpha, t0_shift),
            [left_re, sigma],
            method="gauss-legendre",
        )
        bot4 = mp.quad(
            lambda x: _logderiv_lambda4(mp.mpc(x, -t_rect4)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), -t_rect4), alpha, t0_shift),
            [left_re, sigma],
            method="gauss-legendre",
        )
        # Counter-clockwise integral = right - top - left + bot; divided by (2 pi i) == sum of residues!
        cauchy_lhs_4 = (right4 - top4 - left4 + bot4) / (2 * mp.pi * mp.j)
        expected_res_4 = (
            _phi_weil(mp.mpc(0, g1_4), alpha, t0_shift)
            + _phi_weil(mp.mpc(0, -g1_4), alpha, t0_shift)
            + _phi_weil(mp.mpc(0, g2_4), alpha, t0_shift)
            + _phi_weil(mp.mpc(0, -g2_4), alpha, t0_shift)
        )
        rect_err_4 = float(abs(cauchy_lhs_4 - expected_res_4))
        assert rect_err_4 < 1e-10

        # 2b) xi_0(s) on [-0.5, 1.5] x [-16, 16] with t0 = 14.0 (encloses poles s = 0, 1 + +-gamma_1(zeta)!)
        t0_z = mp.mpf("14.0")
        t_rect_z = mp.mpf("16.0")
        g1_z = mp.im(mp.zetazero(1))
        pts_vz = _subdivide(-16.0, 16.0, step=1.5)
        right_z = mp.quad(
            lambda t: _logderiv_xi(mp.mpc(sigma, t)) * _phi_weil(mp.mpc(sigma - mp.mpf("0.5"), t), alpha, t0_z) * mp.j,
            pts_vz,
            method="gauss-legendre",
        )
        left_z = mp.quad(
            lambda t: _logderiv_xi(mp.mpc(left_re, t)) * _phi_weil(mp.mpc(left_re - mp.mpf("0.5"), t), alpha, t0_z) * mp.j,
            pts_vz,
            method="gauss-legendre",
        )
        top_z = mp.quad(
            lambda x: _logderiv_xi(mp.mpc(x, t_rect_z)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), t_rect_z), alpha, t0_z),
            [left_re, sigma],
            method="gauss-legendre",
        )
        bot_z = mp.quad(
            lambda x: _logderiv_xi(mp.mpc(x, -t_rect_z)) * _phi_weil(mp.mpc(x - mp.mpf("0.5"), -t_rect_z), alpha, t0_z),
            [left_re, sigma],
            method="gauss-legendre",
        )
        cauchy_lhs_z = (right_z - top_z - left_z + bot_z) / (2 * mp.pi * mp.j)
        # Poles of xi_0(s) at s = 0, 1 have simple-pole residue -1 each in logDeriv(xi_0)!
        expected_res_z = (
            _phi_weil(mp.mpc(0, g1_z), alpha, t0_z)
            + _phi_weil(mp.mpc(0, -g1_z), alpha, t0_z)
            - _phi_weil(mp.mpf("0.5"), alpha, t0_z)
            - _phi_weil(mp.mpf("-0.5"), alpha, t0_z)
        )
        rect_err_z = float(abs(cauchy_lhs_z - expected_res_z))
        assert rect_err_z < 1e-10

    return {
        "ok": True,
        "horizontal_cap_decay": cap_decay_rows,
        "finite_rect_cauchy_chi4_T12_t0_6": {
            "enclosed_zeros": [float(g1_4), float(g2_4)],
            "cauchy_lhs_re": float(mp.re(cauchy_lhs_4)),
            "expected_residue_sum_re": float(mp.re(expected_res_4)),
            "abs_err": rect_err_4,
            "top_cap_abs": float(abs(top4 / (2 * mp.pi * mp.j))),
        },
        "finite_rect_cauchy_xi_T16_t0_14": {
            "enclosed_zero": float(g1_z),
            "cauchy_lhs_re": float(mp.re(cauchy_lhs_z)),
            "expected_residue_sum_re": float(mp.re(expected_res_z)),
            "abs_err": rect_err_z,
            "top_cap_abs": float(abs(top_z / (2 * mp.pi * mp.j))),
        },
    }
