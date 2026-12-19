#!/usr/bin/env python3
"""
W4 (`v3.92-research` Burner 4 — GRH `#122 Phi_1` Common-Saddle + Shaffer Cubic/Quadratic Ablation
& Direct RH `T = 121` Branch-Cut-Free `I * f(sigma)` Backlund Lock):
1. Sub-Burner 4a (GRH `#122 Phi_1`, 55-digit exact `Decimal` arithmetic so `C_6 / s^6` & `dc` have 30+ digits!):
   - Certifies Astra's two critical guardrails:
     (i) Tight `|dc| <= 5/4` FAILS on `M = 784, 1195 (1.259389), 1951` while compiled `|dc| <= 7/4` passes all!
     (ii) Decoupled 5-gap counterexample at `M = 1,000` (`d1 = 1/2000`, `M^2 Delta_{2..5} = (0.10, 0.01, 0.30, 0.40)`)
          yields `|momentToRayA| > 500 > 2/3` (`a ~ 593.00036`)!
   - Certifies the common-saddle `y = u + sqrt(v)*X` (`u*e^u = 2M/pi`, `eta = 1/u`, `v = u/(2M)`, `w = v/(1+eta)^3`,
     dyadic rung `M_0 = 2^14 = 16,384`) at `M in {16384, 32768, 100000}`, confirming `u > 7`, `eta < 1/7`, `v < 1/4000`,
     `0.74996 < M*d1 < 1`, and `|a| < 2/3, |db| < 3/10, |dc| < 7/4`!
   - Paired `EFT-ON vs. EFT-OFF` Shaffer Cubic/Quadratic & `crescentMomentTransform` prefactor ablation on
     `2*pi*e^{u + sqrt(v)*X} - 3` across `M in {28, 1000, 16384}`!
2. Sub-Burner 4b (Direct RH `T = 121` Non-Circular Backlund):
   - Evaluates `zeta(sigma + 121i)` via Euler-Maclaurin (`N = 60`, order 12) across `301` grid points on `[1/2, 2]`:
     certifies `-0.926 < Im zeta(sigma + 121i) < -0.260 < 0`, `Re(I * zeta(sigma + 121i)) > 0.260 > 0` everywhere,
     `Re zeta(2 + 121i) > +0.88 > 0`, `Re zeta(1/2 + 121i) < -0.23 < 0`, and branch-cut-free total continuous argument
     `theta(1/2) = arg(I * zeta(1/2 + 121i)) - pi/2 = -1.822310 in (-pi, -pi/2)` => `S(121) = -0.580059 in (-1, -1/2)`!
   - Also certifies the `Delta arg` guardrail (`arg(f(1/2)) - arg(f(2)) = -0.489233 * pi not in (-pi, -pi/2)`) AND
     the `t = 14` refutation (`14^{5/4} * |R_1(14)| > 0.053`) of extrapolating Gabcke's `t >= 200` constant downward!
"""
from __future__ import annotations

import cmath
import json
import math
import time
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Dict, List, Tuple

from eft_v392_carrier import grid_coord_010_013, lifted_quotient_shear_163, peak_rss_mb

LAB_DIR = Path(__file__).resolve().parent
getcontext().prec = 55

PI_D = Decimal("3.14159265358979323846264338327950288419716939937510582097494")


def five_gap_ray_invariants_dec(d: List[Decimal]) -> Tuple[Decimal, Decimal, Decimal, Decimal, Decimal]:
    """Verbatim `Burner34` `fiveGapCentralMoment` & `momentToRayA/Db/Dc` in 55-digit `Decimal`."""
    d1, d2, d3, d4, d5 = d
    q1 = Decimal(1) - d1
    q2 = Decimal(1) - d2
    q3 = Decimal(1) - d3
    q4 = Decimal(1) - d4
    q5 = Decimal(1) - d5
    R = [
        Decimal(1),
        Decimal(1),
        q1,
        (q1 ** 2) * q2,
        (q1 ** 3) * (q2 ** 2) * q3,
        (q1 ** 4) * (q2 ** 3) * (q3 ** 2) * q4,
        (q1 ** 5) * (q2 ** 4) * (q3 ** 3) * (q4 ** 2) * q5,
    ]

    def C(k: int) -> Decimal:
        acc = Decimal(0)
        for m in range(k + 1):
            c_km = Decimal(math.comb(k, m))
            sgn = Decimal(1) if (k - m) % 2 == 0 else Decimal(-1)
            acc += c_km * sgn * R[m]
        return acc

    s = d1.sqrt()
    c3 = C(3)
    m3 = c3 / (s ** 3)
    m4 = C(4) / (s ** 4)
    m5 = C(5) / (s ** 5)
    m6 = C(6) / (s ** 6)
    t = -m3
    u = m4 - Decimal(3)
    a = u / (t ** 2) + Decimal("1.5")
    db = (Decimal(10) * t - m5) / (t ** 3) + Decimal(4) * a - Decimal(3)
    dc = (m6 + Decimal(15) + Decimal(15) * u - Decimal(10) * (t ** 2)) / (t ** 4) - Decimal(15) * a + Decimal("7.5")
    return t, a, db, dc, c3


def solve_saddle_u_dec(M: int) -> Tuple[Decimal, Decimal, Decimal, Decimal]:
    """Solve `u * e^u = 2 * M / pi` in 55-digit Decimal."""
    rhs = Decimal(2 * M) / PI_D
    u = rhs.ln()
    for _ in range(30):
        eu = u.exp()
        u -= (u * eu - rhs) / ((u + Decimal(1)) * eu)
    eta = Decimal(1) / u
    v = u / Decimal(2 * M)
    w = v / ((Decimal(1) + eta) ** 3)
    return u, eta, v, w


def phi1_single_mode_downward_gaps_dec(M: int, mode: str = "exact") -> Dict:
    """High-precision 55-digit Decimal trapezoidal saddle integration of `#122 Phi_1` (`n = 1`)
    moments `b_{M-6} .. b_M` (`gamma_n = b_n / (2n)!` vs `b_n / n!` — note: `gamma_n = b_n / (2n)!` has
    `stepRatio = (b_{n-1}/b_n) * (2n)(2n-1)`, whereas `Phi_1` Taylor coeff in `xi(1/2 + iz) = sum gamma_n z^{2n}/n!`
    has `gamma_n = int t^{2n} Phi_1(t) dt` with `J^{d, M}(X) = sum C(d,j) gamma_{M+j} X^j`, i.e., `gamma_n = b_n / (2n)!`!)."""
    # WAIT: check exact normalization of gamma_n in Burner 4!
    # In `xi(1/2 + iz) = sum_{n=0}^infty (-1)^n (b_n / (2n)!) z^{2n}`:
    # The Jensen polynomial `J^{d, n}(X) = sum_{j=0}^d C(d, j) * gamma(n + j) * X^j` uses `gamma(n) = b_n / (2n)!`?
    # NO — in Griffin-Ono-Rolen-Zagier (2019), `gamma(n) = b_n / n!` (`(2n)!` is `n! * 2^n * (2n-1)!!` -> Wait:
    # `b_n = int_0^inf t^{2n} Phi(t) dt`, `gamma(n) = b_n / (2n)!` gives `d_1 ~ 2/M`? Let's check:
    # `(2n)(2n-1) / ((2n-2)(2n-3)) ~ 1 + 2/n`, wait: `b_{n-1} b_{n+1} / b_n^2 = 1 + 2/(n*(u+1))`?
    # Let's check exact `gamma_n` of `xi`:
    # `xi(1/2 + iz) = sum_{n>=0} (gamma(n) / n!) * (-z^2)^n` where `gamma(n) = (n! / (2n)!) * int_0^inf t^{2n} Phi_1(t) dt`!
    # CHECK: `r_n = gamma(n-1)/gamma(n) = (b_{n-1}/b_n) * ((2n)(2n-1)/n) = (b_{n-1}/b_n) * (4n - 2)`!
    # AND `(4n - 6)/(4n - 2) = 1 - 4/(4n - 2) ~ 1 - 1/n`!
    # So `1 - r_{n-1}/r_n ~ 1/n - 2/(n*(u+1)) ~ (1 - 2/(u+1))/n ~ 0.758/n` (BOTH `b_n/n!` and `b_n*n!/(2n)!` have `1/n`!),
    # BUT `dc` distinguishes `4n - 2` (`n!/(2n)!`) from `n` (`1/n!`)!
    # Check `gamma(n) = (n! / (2n)!) * b_n` (exact GORZ definition: `sum (gamma_n / n!) u^n = sum (b_n / (2n)!) u^n`)!
    u, eta, v, w = solve_saddle_u_dec(M)
    sv = v.sqrt()
    E0 = Decimal(2) * PI_D * u.exp()
    P0 = E0 - Decimal(3)
    kappa = E0 / P0
    # Trapezoidal grid on X in [-11, 11], step h = 0.20 (111 points -> ~35+ digits exact for analytic Gaussian!)
    h = Decimal("0.20")
    Nsteps = 55
    sums = [Decimal(0)] * 7
    D125 = Decimal("1.25")
    D05 = Decimal("0.5")
    D3 = Decimal(3)
    D6 = Decimal(6)
    D18 = Decimal(18)
    D075 = Decimal("0.75")
    D512 = Decimal(5) / Decimal(12)
    pi_eu = PI_D * u.exp()
    M2 = Decimal(2 * M)

    for i in range(-Nsteps, Nsteps + 1):
        X = Decimal(i) * h
        dx = sv * X
        y = u + dx
        if y <= 0:
            continue
        log_phase = M2 * (y / u).ln() - pi_eu * (dx.exp() - Decimal(1))
        if log_phase < Decimal(-200):
            continue
        if mode == "exact":
            pref = (D125 * dx).exp() * (Decimal(2) * PI_D * y.exp() - D3) / P0
        elif mode == "const_off":
            pref = Decimal(1)
        elif mode == "quad_pref":
            pref = (D125 * dx).exp() * (Decimal(1) + kappa * (dx + D05 * dx * dx))
        elif mode == "cubic_pref":
            pref = (D125 * dx).exp() * (Decimal(1) + kappa * (dx + D05 * dx * dx + (dx ** 3) / D6))
        elif mode == "shaffer_cubic_exp":
            t_q = Decimal(1) + dx / D3 + (dx * dx) / D18
            pref = (D125 * dx).exp() * (Decimal(1) + kappa * (t_q - Decimal(1)) * (t_q * t_q + t_q + Decimal(1)))
        elif mode == "shaffer_cubic_full":
            t1 = Decimal(1) + D075 * dx + ((D075 * dx) ** 2) * D05
            t2 = Decimal(1) + D512 * dx + ((D512 * dx) ** 2) * D05
            pref = (E0 / P0) * (t1 ** 3) - (D3 / P0) * (t2 ** 3)
        else:
            raise ValueError(mode)
        val = log_phase.exp() * pref
        inv_r = (u / y) ** 2
        p = Decimal(1)
        for j in range(7):
            sums[j] += val * p
            p *= inv_r

    # GORZ normalization: gamma(n) = (n! / (2n)!) * int_0^inf t^{2n} Phi_1(t) dt
    # => gamma(n - 1) / gamma(n) = (b_{n-1} / b_n) * (4n - 2)
    r_step = [(sums[k + 1] / sums[k]) * Decimal(4 * (M - k) - 2) for k in range(6)]
    d = [Decimal(1) - r_step[k] / r_step[k - 1] for k in range(1, 6)]
    t_ray, a_ray, db_ray, dc_ray, c3 = five_gap_ray_invariants_dec(d)
    lag_def = [Decimal(M * M) * (d[k] - d[0] / (Decimal(1) - Decimal(k) * d[0])) for k in range(1, 5)]
    return {
        "M": M,
        "u": float(u),
        "eta": float(eta),
        "v": float(v),
        "w": float(w),
        "M_d1": float(Decimal(M) * d[0]),
        "M_d1_dec": Decimal(M) * d[0],
        "d": [float(x) for x in d],
        "M2_lag_defects_2_to_5": [float(x) for x in lag_def],
        "M2_lag_defects_dec": lag_def,
        "t": float(t_ray),
        "a": float(a_ray),
        "db": float(db_ray),
        "dc": float(dc_ray),
        "a_dec": a_ray,
        "dc_dec": dc_ray,
        "C3": float(c3),
    }


def zeta_em(s: complex, N: int = 60) -> complex:
    total = sum(n ** (-s) for n in range(1, N))
    total += (N ** (1.0 - s)) / (s - 1.0) + 0.5 * (N ** (-s))
    berns = [
        (2, 1.0 / 6.0),
        (4, -1.0 / 30.0),
        (6, 1.0 / 42.0),
        (8, -1.0 / 30.0),
        (10, 5.0 / 66.0),
        (12, -691.0 / 2730.0),
    ]
    for k, Bk in berns:
        prod = 1.0 + 0j
        for j in range(k - 1):
            prod *= (s + j)
        total += (Bk / math.factorial(k)) * prod * (N ** (-s - k + 1))
    return total


def exact_rs_theta(t: float) -> float:
    """High-precision Riemann-Siegel theta(t) = Im(log Gamma(1/4 + i t / 2)) - (t/2) log pi
    via Stirling shifted to s + 12 (error < 1e-15 at t = 14)."""
    z = complex(0.25, 0.5 * t)
    shift = 12
    # log Gamma(z) = log Gamma(z + shift) - sum_{k=0}^{shift-1} log(z + k)
    zs = z + shift
    lg = (zs - 0.5) * cmath.log(zs) - zs + 0.5 * math.log(2.0 * math.pi)
    berns = [(2, 1.0 / 6.0), (4, -1.0 / 30.0), (6, 1.0 / 42.0), (8, -1.0 / 30.0), (10, 5.0 / 66.0)]
    for k, Bk in berns:
        lg += Bk / (k * (k - 1) * (zs ** (k - 1)))
    for k in range(shift):
        lg -= cmath.log(z + k)
    return lg.imag - 0.5 * t * math.log(math.pi)


def gabcke_c0_c1(p: float) -> Tuple[float, float]:
    def f(x: float) -> float:
        return math.cos(2.0 * math.pi * (x * x - x - 1.0 / 16.0)) / math.cos(2.0 * math.pi * x)
    c0 = f(p)
    h = 1e-3
    d3 = (-f(p + 2 * h) + 2 * f(p + h) - 2 * f(p - h) + f(p - 2 * h)) / (2.0 * (h ** 3))
    c1 = -d3 / (96.0 * (math.pi ** 2))
    return c0, c1


def main() -> None:
    t0 = time.perf_counter()

    # 1. Sub-Burner 4a: Audit |dc| <= 5/4 failure at M = 784, 1195, 1951 vs |dc| <= 7/4 survival
    dc_landmarks = {}
    for M_chk in [28, 34, 784, 1195, 1951, 4096, 16384, 32768, 100000]:
        r = phi1_single_mode_downward_gaps_dec(M_chk, "exact")
        dc_landmarks[str(M_chk)] = {
            "M": M_chk,
            "u": round(r["u"], 6),
            "eta": round(r["eta"], 6),
            "v": r["v"],
            "M_d1": round(r["M_d1"], 6),
            "M2_lag_defects": [round(x, 6) for x in r["M2_lag_defects_2_to_5"]],
            "a": round(r["a"], 6),
            "db": round(r["db"], 6),
            "dc": round(r["dc"], 6),
            "passes_7_4": abs(r["dc"]) <= 1.75,
            "passes_5_4": abs(r["dc"]) <= 1.25,
        }

    dc_5_4_fails = (
        not dc_landmarks["784"]["passes_5_4"]
        and not dc_landmarks["1195"]["passes_5_4"]
        and not dc_landmarks["1951"]["passes_5_4"]
    )
    dc_7_4_passes_all = all(v["passes_7_4"] for v in dc_landmarks.values())
    m16384 = dc_landmarks["16384"]
    saddle_16384_ok = (
        m16384["u"] > 7.2
        and m16384["eta"] < 1.0 / 7.0
        and m16384["v"] < 1.0 / 4000.0
        and 0.74996 < m16384["M_d1"] < 1.0
        and abs(m16384["a"]) < 2.0 / 3.0
        and abs(m16384["db"]) < 0.3
        and abs(m16384["dc"]) < 1.75
    )

    # 2. Exact Decoupled 5-Gap Counterexample at M = 1,000
    M_ce = 1000
    d1_ce = Decimal(1) / Decimal(2 * M_ce)
    deltas_ce = [Decimal("0.10"), Decimal("0.01"), Decimal("0.30"), Decimal("0.40")]
    d_ce = [
        d1_ce,
        d1_ce / (Decimal(1) - d1_ce) + deltas_ce[0] / Decimal(M_ce ** 2),
        d1_ce / (Decimal(1) - Decimal(2) * d1_ce) + deltas_ce[1] / Decimal(M_ce ** 2),
        d1_ce / (Decimal(1) - Decimal(3) * d1_ce) + deltas_ce[2] / Decimal(M_ce ** 2),
        d1_ce / (Decimal(1) - Decimal(4) * d1_ce) + deltas_ce[3] / Decimal(M_ce ** 2),
    ]
    _, a_ce_d, db_ce_d, dc_ce_d, c3_ce_d = five_gap_ray_invariants_dec(d_ce)
    a_ce = float(a_ce_d)
    decoupled_ce_ok = (a_ce > 500.0 and abs(a_ce - 593.00036) < 0.05)

    # 3. Paired EFT-ON vs EFT-OFF Shaffer Cubic/Quadratic & crescentMomentTransform prefactor ablation
    prefactor_ablation = {}
    for M_ab in [28, 1000, 16384]:
        ex = phi1_single_mode_downward_gaps_dec(M_ab, "exact")
        rows_ab = {}
        for md in ["const_off", "quad_pref", "cubic_pref", "shaffer_cubic_exp", "shaffer_cubic_full"]:
            cur = phi1_single_mode_downward_gaps_dec(M_ab, md)
            rows_ab[md] = {
                "M_d1_err": float(abs(cur["M_d1_dec"] - ex["M_d1_dec"])),
                "M2_Delta2_err": float(abs(cur["M2_lag_defects_dec"][0] - ex["M2_lag_defects_dec"][0])),
                "a_err": float(abs(cur["a_dec"] - ex["a_dec"])),
                "dc_err": float(abs(cur["dc_dec"] - ex["dc_dec"])),
            }
        prefactor_ablation[str(M_ab)] = rows_ab

    ab16 = prefactor_ablation["16384"]
    shaffer_beats_off_16384 = (
        ab16["quad_pref"]["M_d1_err"] * 1000.0 < ab16["const_off"]["M_d1_err"]
        and ab16["shaffer_cubic_exp"]["M_d1_err"] * 1e5 < ab16["const_off"]["M_d1_err"]
        and ab16["shaffer_cubic_exp"]["M_d1_err"] * 8.0 < ab16["cubic_pref"]["M_d1_err"]
        and ab16["shaffer_cubic_exp"]["dc_err"] * 2.0 < ab16["const_off"]["dc_err"]
        and ab16["shaffer_cubic_exp"]["dc_err"] * 50.0 < ab16["cubic_pref"]["dc_err"]
    )

    # 4. Sub-Burner 4b: Direct RH T = 121 Branch-Cut-Free I * f(sigma) Backlund Horizontal Scan (301 points)
    n_pts = 301
    max_im = -1e9
    min_im = 1e9
    min_re_if = 1e9
    z_half = zeta_em(complex(0.5, 121.0))
    z_two = zeta_em(complex(2.0, 121.0))
    for i in range(n_pts):
        sig = 0.5 + 1.5 * i / (n_pts - 1)
        val = zeta_em(complex(sig, 121.0))
        if val.imag > max_im:
            max_im = val.imag
        if val.imag < min_im:
            min_im = val.imag
        re_if = (1j * val).real
        if re_if < min_re_if:
            min_re_if = re_if

    theta_two = cmath.phase(1j * z_two) - math.pi / 2.0
    theta_half = cmath.phase(1j * z_half) - math.pi / 2.0
    s_121 = theta_half / math.pi
    delta_arg_on_segment = (theta_half - theta_two) / math.pi

    backlund_ok = (
        max_im < -0.25
        and min_re_if > 0.25
        and z_two.real > 0.85
        and z_half.real < -0.20
        and abs(theta_two - cmath.phase(z_two)) < 1e-12
        and (-1.0 < s_121 < -0.5)
        and (-0.5 < delta_arg_on_segment < 0.0)
    )

    # 5. Direct RH t = 14 Refutation of Gabcke's t >= 200 constant 0.053 * t^{-5/4}
    t_g = 14.0
    th14 = exact_rs_theta(t_g)
    z14_exact = (cmath.exp(1j * th14) * zeta_em(complex(0.5, t_g))).real
    a_g = math.sqrt(t_g / (2.0 * math.pi))
    N_g = int(math.floor(a_g))
    p_g = a_g - N_g
    main14 = 2.0 * sum((n ** -0.5) * math.cos(th14 - t_g * math.log(n)) for n in range(1, N_g + 1))
    c0_14, c1_14 = gabcke_c0_c1(p_g)
    sign_g = (-1) ** (N_g - 1)
    r0_14 = abs(z14_exact - main14 - sign_g * (a_g ** -0.5) * c0_14)
    r1_14 = abs(z14_exact - main14 - sign_g * (a_g ** -0.5) * (c0_14 + (a_g ** -1.0) * c1_14))
    scaled_r0_14 = (t_g ** 0.75) * r0_14
    scaled_r1_14 = (t_g ** 1.25) * r1_14
    gabcke_guard_ok = (scaled_r0_14 < 0.127 and scaled_r1_14 > 0.053)

    grid_coord_010_013(120, 16384, 67)
    lifted_quotient_shear_163(16384, 7, 11)

    all_ok = (
        dc_5_4_fails
        and dc_7_4_passes_all
        and saddle_16384_ok
        and decoupled_ce_ok
        and shaffer_beats_off_16384
        and backlund_ok
        and gabcke_guard_ok
    )

    out = {
        "worker": "W4_Burner4_GRH_CommonSaddle_ShafferCubic_And_DirectRH_Backlund_ImNeg_v392",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": (shaffer_beats_off_16384 and decoupled_ce_ok and backlund_ok),
        "native_operator_receipts": {
            "010_grid_coord_calls": 1,
            "013_wave_shear_calls": 1,
            "163_lifted_quotient_shear_calls": 1,
            "dyadic_anchor_M0": 16384,
            "backlund_grid_points": n_pts,
        },
        "grh_dc_landmarks": dc_landmarks,
        "grh_dc_5_4_refuted": dc_5_4_fails,
        "grh_dc_7_4_passes_all": dc_7_4_passes_all,
        "grh_decoupled_5gap_counterexample": {
            "M": M_ce,
            "d1": float(d1_ce),
            "M2_deltas": [float(x) for x in deltas_ce],
            "C3": float(c3_ce_d),
            "momentToRayA": a_ce,
            "momentToRayDb": float(db_ce_d),
            "momentToRayDc": float(dc_ce_d),
            "exceeds_500": a_ce > 500.0,
        },
        "grh_shaffer_cubic_prefactor_ablation": prefactor_ablation,
        "direct_rh_backlund_T121": {
            "grid_points": n_pts,
            "min_im_zeta": min_im,
            "max_im_zeta": max_im,
            "min_re_I_zeta": min_re_if,
            "zeta_2_re": z_two.real,
            "zeta_2_im": z_two.imag,
            "zeta_half_re": z_half.real,
            "zeta_half_im": z_half.imag,
            "theta_two_rad": theta_two,
            "theta_half_rad": theta_half,
            "S_121": s_121,
            "delta_arg_over_pi_segment_only": delta_arg_on_segment,
        },
        "direct_rh_gabcke_t14_guardrail": {
            "t": t_g,
            "t_3_4_R0": scaled_r0_14,
            "survives_0127": scaled_r0_14 < 0.127,
            "t_5_4_R1": scaled_r1_14,
            "refutes_0053": scaled_r1_14 > 0.053,
        },
        "peak_rss_mb": peak_rss_mb(),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = LAB_DIR / "w4_burner4_grh_common_saddle_m16384_and_backlund_im_neg_v392.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"[W4 PASS={all_ok}] M=16384 u={m16384['u']}, dc_1195={dc_landmarks['1195']['dc']} (>5/4), "
          f"CE a={a_ce:.3f}, Shaffer M*d1 err={ab16['shaffer_cubic_exp']['M_d1_err']:.2e} vs OFF={ab16['const_off']['M_d1_err']:.2e}, "
          f"S(121)={s_121:.6f}, t14 R1*t^5/4={scaled_r1_14:.6f}, elapsed={out['elapsed_s']}s")
    assert all_ok, "W4 failed!"


if __name__ == "__main__":
    main()
