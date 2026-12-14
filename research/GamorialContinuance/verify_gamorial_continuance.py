#!/usr/bin/env python3
"""
Update #08 Analytic Gamorial Continuance Verification Suite (Stdlib Only)
=========================================================================

Verifies the analytic and boundary properties of Gamorial P_{n+1} & (w, W)
continuance without touching any Lean files or disturbing the active `/teamwork`
build:

  Check 1: Decoupled `(w, W)` Center Axis `A(w) = Gamma(1 + w)` and Gamma-ratio
           sampling spine `R_m = [Gamma(m + 1/2) / Gamma(m)]^4` (rec. + envelope).
  Check 2: Parametric `S_W^{(v)}(R)` prime-step recurrence, exact `v = 0` 2-term
           collapse `S_{Wp}^{(0)}(R) = S_W^{(0)}(R) - S_W^{(0)}(R/p)`, periodic-tail
           series match, and `GAM-GUARD-1` finite-stage asymptotic slope law.
  Check 3: Exact Euler-factor descent on `D_P` (`(1 - q^{-2})^{-2}` peel),
           complex_gamma_anchor.md eq. (7) forced-sign bias `log G_P(R) - 2 ell(R)`,
           and `P = m^3` vs `ceil(m^{7/3})` truncation comparison.
  Check 4: Sharp Square-Frontier (`p_{n+2}^2`) window exactness, exact sign flip
           on `1 <= n < q^2` (`mu(n) = +- mu(n_W)`), and smooth `D_P` bias.
  Check 5: `GAM-GUARD-2` directional 2D analytic lift via Jacobi `theta_1(pi*z; i)`
           vs. norm-only radial `gaussLatticeTheta(A)` (`1+2i` vs. `2+i`).
"""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path
from typing import Dict, List, Tuple


def primes_up_to(limit: int) -> List[int]:
    is_prime = [False, False] + [True] * max(0, limit - 1)
    for p in range(2, math.isqrt(limit) + 1):
        if is_prime[p]:
            for mult in range(p * p, limit + 1, p):
                is_prime[mult] = False
    return [i for i, flag in enumerate(is_prime) if flag]


def mobius_sieve(limit: int) -> List[int]:
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes: List[int] = []
    is_comp = [False] * (limit + 1)
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def gamma_center(w: float) -> float:
    return math.exp(math.lgamma(1.0 + w))


def gamma_spine_r(m: int) -> float:
    return math.exp(4.0 * (math.lgamma(m + 0.5) - math.lgamma(float(m))))


def base_trace_s1(r: float) -> float:
    x = math.pi * r
    if x < 1e-5:
        x2 = x * x
        return (x2 / 6.0) - (x2 * x2 / 90.0)
    if x > 25.0:
        return (x - 1.0) / 2.0
    return (x / math.tanh(x) - 1.0) / 2.0


def log_sinh_over_x(x: float) -> float:
    if x < 1e-4:
        x2 = x * x
        return (x2 / 6.0) - (x2 * x2 / 180.0) + (x2 * x2 * x2 / 2835.0)
    if x > 25.0:
        return x - math.log(2.0 * x)
    return x - math.log(2.0 * x) + math.log1p(-math.exp(-2.0 * x))


def divisor_weights_w2(ps: List[int], v: int) -> List[Tuple[int, int]]:
    """All 3^|ps| pairs `(d, a_v(d))` dividing `W^2` where `a_v(1)=1, a_v(p)=v-1, a_v(p^2)=-v`."""
    entries: List[Tuple[int, int]] = [(1, 1)]
    for p in ps:
        nxt: List[Tuple[int, int]] = []
        p2 = p * p
        w1 = v - 1
        w2 = -v
        for d, c in entries:
            nxt.append((d, c))
            if w1 != 0:
                nxt.append((d * p, c * w1))
            if w2 != 0:
                nxt.append((d * p2, c * w2))
        entries = nxt
    return entries


def divisor_weights_w2_all(ps: List[int], v: int) -> List[Tuple[int, int]]:
    """Unpruned 3^|ps| table including zero-weight terms for sum checks."""
    entries: List[Tuple[int, int]] = [(1, 1)]
    for p in ps:
        nxt: List[Tuple[int, int]] = []
        p2 = p * p
        for d, c in entries:
            nxt.append((d, c))
            nxt.append((d * p, c * (v - 1)))
            nxt.append((d * p2, c * (-v)))
        entries = nxt
    return entries


def divisor_weights_w_v0(ps: List[int]) -> List[Tuple[int, int]]:
    """Exact 2^|ps| squarefree `d | W` terms `(d, mu(d))` for `v = 0`."""
    entries: List[Tuple[int, int]] = [(1, 1)]
    for p in ps:
        nxt: List[Tuple[int, int]] = []
        for d, c in entries:
            nxt.append((d, c))
            nxt.append((d * p, -c))
        entries = nxt
    return entries


def stage_trace_s(ps: List[int], v: int, r: float) -> float:
    return sum(coeff * base_trace_s1(r / d) for d, coeff in divisor_weights_w2(ps, v))


def stage_trace_v0_2term(ps: List[int], r: float) -> float:
    return sum(coeff * base_trace_s1(r / d) for d, coeff in divisor_weights_w_v0(ps))


def smooth_local_weight(ps: List[int], v: int, n: int) -> int:
    """Exact local species weight mu(n_W)^2 * v^{omega(n_W)}."""
    acc = 1
    for p in ps:
        if n % p == 0:
            if n % (p * p) == 0:
                return 0
            acc *= v
    return acc


def smooth_part_mobius(ps: List[int], n: int) -> int:
    return smooth_local_weight(ps, -1, n)


# ---------------------------------------------------------------------------
# Check 1: Decoupled (w, W) Center Axis & Gamma-Ratio Spine
# ---------------------------------------------------------------------------


def run_check_1() -> Dict[str, object]:
    w_samples = [0.5, 1.25, 2.0, 3.0, 3.7, 5.5, 10.0]
    max_center_rel_err = 0.0
    for w in w_samples:
        lhs = gamma_center(w + 1.0)
        rhs = (w + 1.0) * gamma_center(w)
        rel_err = abs(lhs - rhs) / rhs
        max_center_rel_err = max(max_center_rel_err, rel_err)
        assert rel_err < 1e-13

    max_fact_rel_err = 0.0
    for n in range(1, 13):
        val = gamma_center(float(n))
        fac = float(math.factorial(n))
        rel_err = abs(val - fac) / fac
        max_fact_rel_err = max(max_fact_rel_err, rel_err)
        assert rel_err < 1e-13

    r_vals = {m: gamma_spine_r(m) for m in range(1, 202)}
    r_exact_rec = (math.pi ** 2) / 16.0
    max_spine_ratio_rel_err = 0.0
    max_exact_spine_rel_err = 0.0
    for m in range(1, 201):
        max_exact_spine_rel_err = max(max_exact_spine_rel_err, abs(r_vals[m] - r_exact_rec) / r_exact_rec)
        assert abs(r_vals[m] - r_exact_rec) / r_exact_rec < 1e-11

        lhs_ratio = r_vals[m + 1] / r_vals[m]
        rhs_ratio = (1.0 + 1.0 / (2.0 * m)) ** 4
        rel_err = abs(lhs_ratio - rhs_ratio) / rhs_ratio
        max_spine_ratio_rel_err = max(max_spine_ratio_rel_err, rel_err)
        assert rel_err < 1e-11
        r_exact_rec *= rhs_ratio

        low_bound = (float(m) ** 4) / ((m + 0.5) ** 2)
        high_bound = float(m * m)
        assert low_bound <= r_vals[m] <= high_bound + 1e-12

    # Physical-address offset transport: u' = u + A(w) - A(w + 1) = u - w * A(w)
    z_samples = [3.0, 12.5, 42.0]
    offset_checks = 0
    max_offset_rel_err = 0.0
    for w in w_samples:
        a_w = gamma_center(w)
        a_w1 = gamma_center(w + 1.0)
        for z_phys in z_samples:
            u = z_phys - a_w
            u_next = u + a_w - a_w1
            err_addr = abs((a_w1 + u_next) - z_phys) / abs(z_phys)
            err_shift = abs(u_next - (u - w * a_w)) / max(1.0, abs(u_next))
            max_offset_rel_err = max(max_offset_rel_err, err_addr, err_shift)
            assert err_addr < 1e-13 and err_shift < 1e-13
            offset_checks += 1

    return {
        "ok": True,
        "w_samples_checked": len(w_samples),
        "integer_factorials_checked": 12,
        "max_center_rel_err": max_center_rel_err,
        "max_factorial_rel_err": max_fact_rel_err,
        "offset_transport_checks": offset_checks,
        "max_offset_transport_rel_err": max_offset_rel_err,
        "spine_m_max": 200,
        "max_spine_ratio_rel_err": max_spine_ratio_rel_err,
        "max_exact_spine_rel_err": max_exact_spine_rel_err,
        "spine_envelope_all_ok": True,
        "sample_R": {"R_1": r_vals[1], "R_10": r_vals[10], "R_100": r_vals[100]},
    }


# ---------------------------------------------------------------------------
# Check 2: Parametric S_W^{(v)}(R) Recurrence, v = 0 2-Term Collapse & GAM-GUARD-1
# ---------------------------------------------------------------------------


def run_check_2() -> Dict[str, object]:
    step_primes = [2, 3, 5, 7]
    r_grid = [0.5, 1.0, 2.0, 4.0, 8.0, 20.0, 200.0]

    max_step_err = 0.0
    max_v0_collapse_err = 0.0
    step_checks = 0
    ps: List[int] = []

    for p in step_primes:
        ps_next = ps + [p]
        for v in (-1, 0, 1):
            for r in r_grid:
                lhs = stage_trace_s(ps_next, v, r)
                rhs = (
                    stage_trace_s(ps, v, r)
                    + (v - 1) * stage_trace_s(ps, v, r / p)
                    - v * stage_trace_s(ps, v, r / (p * p))
                )
                err = abs(lhs - rhs)
                max_step_err = max(max_step_err, err)
                assert err < 1e-11
                step_checks += 1

                if v == 0:
                    two_term_step = stage_trace_v0_2term(ps, r) - stage_trace_v0_2term(ps, r / p)
                    two_term_direct = stage_trace_v0_2term(ps_next, r)
                    err_v0 = max(abs(lhs - two_term_step), abs(lhs - two_term_direct))
                    max_v0_collapse_err = max(max_v0_collapse_err, err_v0)
                    assert err_v0 < 1e-12
        ps = ps_next

    # GAM-GUARD-1: Finite-stage W > 1 asymptotic linear slope & exact zero constant term
    prefixes = [[2], [2, 3], [2, 3, 5]]
    max_slope_err = 0.0
    guard_checks = 0
    for pref in prefixes:
        for v in (-1, 0, 1):
            zero_sum = sum(c for _, c in divisor_weights_w2_all(pref, v))
            assert zero_sum == 0
            expected_slope = math.pi / 2.0
            for p in pref:
                expected_slope *= (1.0 - 1.0 / p) * (1.0 + float(v) / p)
            r_large = 5000.0
            observed_slope = stage_trace_s(pref, v, r_large) / r_large
            err = abs(observed_slope - expected_slope)
            max_slope_err = max(max_slope_err, err)
            assert err < 1e-11
            guard_checks += 1

    # Series verification at W = 30 (`ps = [2, 3, 5]`), N = 90000 = 100 * W^2
    ps_30 = [2, 3, 5]
    n_cut = 90000
    max_series_err = 0.0
    series_checks = 0
    for v in (-1, 0, 1):
        avg_density = 1.0
        for p in ps_30:
            avg_density *= (1.0 - 1.0 / p) * (1.0 + float(v) / p)
        weights_n = [smooth_local_weight(ps_30, v, n) for n in range(1, n_cut + 1)]
        for r in (1.0, 2.0, 4.0):
            r2 = r * r
            partial = sum(
                w_n * (r2 / (n * n + r2))
                for n, w_n in enumerate(weights_n, start=1)
                if w_n != 0
            )
            tail = avg_density * r * (math.pi / 2.0 - math.atan(n_cut / r))
            exact = stage_trace_s(ps_30, v, r)
            err = abs((partial + tail) - exact)
            max_series_err = max(max_series_err, err)
            assert err < 1e-4
            series_checks += 1

    return {
        "ok": True,
        "step_recurrence_checks": step_checks,
        "max_step_err": max_step_err,
        "max_v0_two_term_collapse_err": max_v0_collapse_err,
        "gam_guard_1_checks": guard_checks,
        "gam_guard_1_max_slope_err": max_slope_err,
        "series_tail_checks": series_checks,
        "max_series_tail_err": max_series_err,
    }


# ---------------------------------------------------------------------------
# Check 3: D_P Euler-Factor Descent & complex_gamma_anchor.md Eq. (7)
# ---------------------------------------------------------------------------


def d_p_value(ps: List[int], zeta2: float) -> float:
    prod_term = 1.0
    for p in ps:
        f = 1.0 - 1.0 / float(p * p)
        prod_term *= f * f
    return zeta2 * prod_term - 1.0 / zeta2


def log_g_p(ps: List[int], r: float) -> float:
    return sum(coeff * log_sinh_over_x(math.pi * r / d) for d, coeff in divisor_weights_w2(ps, -1))


def run_check_3() -> Dict[str, object]:
    zeta2 = (math.pi ** 2) / 6.0
    zeta4 = (math.pi ** 4) / 90.0
    all_primes = primes_up_to(1000)

    # Part A: Exact Euler-factor descent D_{P, q} and factored decrease D_P - D_q > 0
    ps_cur: List[int] = []
    d_prev = d_p_value(ps_cur, zeta2)
    max_descent_err = 0.0
    max_factored_decrease_err = 0.0
    descent_steps = 0
    for q in all_primes:
        if q > 500:
            break
        ps_cur = ps_cur + [q]
        d_next = d_p_value(ps_cur, zeta2)
        q2 = float(q * q)
        q4 = q2 * q2
        factor = (1.0 - 1.0 / q2) ** 2
        rhs = factor * d_prev - (2.0 / q2 - 1.0 / q4) / zeta2
        err = abs(d_next - rhs)
        max_descent_err = max(max_descent_err, err)
        assert err < 1e-15

        dec_rhs = (d_prev + 1.0 / zeta2) * (2.0 / q2 - 1.0 / q4)
        dec_err = abs((d_prev - d_next) - dec_rhs)
        max_factored_decrease_err = max(max_factored_decrease_err, dec_err)
        assert dec_err < 1e-15 and (d_prev - d_next) > 0.0

        assert 0.0 < d_next < d_prev
        d_prev = d_next
        descent_steps += 1

    # Part B: Eq. (7) forced-sign bias verification & direct difference series check
    n_mob = 120000
    mu = mobius_sieve(n_mob)

    p_thresholds = [5, 7, 11, 13]
    r_test_grid = [1.0, 2.0, 3.0, 4.0, 5.0]
    eq7_records: List[Dict[str, object]] = []
    max_eq7_ratio = 0.0
    max_diff_series_err = 0.0

    for r in r_test_grid:
        r2 = r * r
        two_ell = sum(
            mu[n] * math.log1p(r2 / float(n * n))
            for n in range(1, n_mob + 1)
            if mu[n] != 0
        )
        for p_thresh in p_thresholds:
            ps_thresh = [p for p in all_primes if p <= p_thresh]
            dp = d_p_value(ps_thresh, zeta2)
            tail_lb = (2.0 / zeta2) * sum(1.0 / float(p * p) for p in all_primes if p > p_thresh)
            assert dp > tail_lb

            lgp = log_g_p(ps_thresh, r)
            full_diff = lgp - two_ell
            assert full_diff > 0.0  # Forced positive sign for R <= P + 1

            bias_r2 = r2 * dp
            residual = abs(full_diff - bias_r2)
            eq7_bound = zeta4 * (r2 * r2) / (3.0 * float(p_thresh ** 3))
            ratio = residual / eq7_bound
            max_eq7_ratio = max(max_eq7_ratio, ratio)
            assert residual <= eq7_bound

            if p_thresh in (5, 13) and r in (1.0, 5.0):
                diff_series = sum(
                    (smooth_part_mobius(ps_thresh, n) - mu[n]) * math.log1p(r2 / float(n * n))
                    for n in range(1, n_mob + 1)
                )
                ser_err = abs(full_diff - diff_series)
                max_diff_series_err = max(max_diff_series_err, ser_err)
                assert ser_err < 1e-3

            if r == 4.0:
                eq7_records.append(
                    {
                        "P": p_thresh,
                        "R": r,
                        "D_P": dp,
                        "log_G_P_minus_2ell": full_diff,
                        "R2_D_P": bias_r2,
                        "eq7_residual": residual,
                        "eq7_bound": eq7_bound,
                        "bound_utilization_ratio": ratio,
                    }
                )

    # Part C: Horizon comparison at R_m for P = m^3 vs P = ceil(m^{7/3})
    horizon_records: List[Dict[str, object]] = []
    for m in (2, 3, 4, 5, 10):
        rm = gamma_spine_r(m)
        p_cube = m ** 3
        p_73 = math.ceil(m ** (7.0 / 3.0))
        bound_cube = zeta4 * (rm ** 4) / (3.0 * float(p_cube ** 3))
        bound_73 = zeta4 * (rm ** 4) / (3.0 * float(p_73 ** 3))
        assert bound_cube < zeta4 / (3.0 * m) + 1e-15
        assert bound_73 < 1.1 * m
        horizon_records.append(
            {
                "m": m,
                "R_m": rm,
                "P_cube": p_cube,
                "eq7_bound_cube": bound_cube,
                "P_73": p_73,
                "eq7_bound_73": bound_73,
            }
        )

    return {
        "ok": True,
        "euler_descent_steps_verified": descent_steps,
        "max_euler_descent_err": max_descent_err,
        "max_factored_decrease_err": max_factored_decrease_err,
        "eq7_grid_checks": len(p_thresholds) * len(r_test_grid),
        "all_forced_sign_positive": True,
        "max_eq7_bound_utilization": max_eq7_ratio,
        "max_diff_series_err": max_diff_series_err,
        "eq7_samples_at_R4": eq7_records,
        "horizon_comparison": horizon_records,
    }


# ---------------------------------------------------------------------------
# Check 4: Sharp Square-Frontier Window vs Smooth Imaginary-Axis Contrast
# ---------------------------------------------------------------------------


def run_check_4() -> Dict[str, object]:
    ps = [2, 3, 5]
    w_prim = 30
    p_next = 7
    frontier = p_next * p_next  # 49
    prime_set = set(primes_up_to(200))

    window_vals = list(range(p_next, frontier))
    survivors = [n for n in window_vals if math.gcd(n, w_prim) == 1]
    assert survivors == sorted(p for p in prime_set if p_next <= p < frontier)
    assert len(window_vals) == 42 and len(survivors) == 12
    assert math.gcd(frontier, w_prim) == 1 and frontier not in prime_set

    # Smooth imaginary-axis comparison at R = 4.0 <= 5 + 1 with the exact same P = 5 (W = 30)
    zeta2 = (math.pi ** 2) / 6.0
    dp_5 = d_p_value(ps, zeta2)
    r = 4.0
    mu = mobius_sieve(80000)
    two_ell_4 = sum(mu[n] * math.log1p(16.0 / float(n * n)) for n in range(1, 80001) if mu[n] != 0)
    lg_5_4 = log_g_p(ps, r)
    smooth_bias = lg_5_4 - two_ell_4
    assert smooth_bias > 0.0

    # Exact sharp-window sign-flip theorem on 1 <= n < q^2:
    # n / n_W is either 1 (mu(n) = mu(n_W)) or a single prime p >= q (mu(n) = -mu(n_W))
    sign_flip_stages = [
        ([2, 3], 5),
        ([2, 3, 5], 7),
        ([2, 3, 5, 7], 11),
        ([2, 3, 5, 7, 11], 13),
    ]
    total_sign_flip_ints = 0
    total_prime_cofactors = 0
    for stage_ps, q in sign_flip_stages:
        for n in range(1, q * q):
            cof = n
            for p in stage_ps:
                while cof % p == 0:
                    cof //= p
            assert cof == 1 or (cof in prime_set and cof >= q)
            mu_nw = smooth_part_mobius(stage_ps, n)
            expected_mu = mu_nw if cof == 1 else -mu_nw
            assert mu[n] == expected_mu
            total_sign_flip_ints += 1
            if cof != 1:
                total_prime_cofactors += 1

    return {
        "ok": True,
        "W": w_prim,
        "sharp_window": [p_next, frontier],
        "sharp_window_len": len(window_vals),
        "sharp_window_coprime_primes": len(survivors),
        "first_composite_survivor": frontier,
        "sharp_sign_flip_windows": len(sign_flip_stages),
        "sharp_sign_flip_total_integers": total_sign_flip_ints,
        "sharp_sign_flip_prime_cofactors": total_prime_cofactors,
        "smooth_R": r,
        "smooth_D_5": dp_5,
        "smooth_log_G5_minus_2ell": smooth_bias,
        "smooth_R2_D5_estimate": 16.0 * dp_5,
    }


# ---------------------------------------------------------------------------
# Check 5: GAM-GUARD-2 Directional 2D Analytic Lift vs Radial gaussLatticeTheta
# ---------------------------------------------------------------------------


def jacobi_theta1_gauss(z: complex) -> complex:
    """Jacobi theta_1(pi * z | i) whose zeros in C are identically the lattice Z[i]."""
    q = math.exp(-math.pi)
    return 2.0 * sum(
        ((-1) ** n) * (q ** ((n + 0.5) ** 2)) * cmath.sin((2 * n + 1) * math.pi * z)
        for n in range(10)
    )


def radial_gauss_theta(a_re: float) -> float:
    """Run-1 radial Theta_{Z[i]}(A) = (jacobiTheta(i * A))^2 (depends only on norm!)."""
    s = 1.0 + 2.0 * sum(math.exp(-math.pi * (n * n) * a_re) for n in range(1, 15))
    return s * s


def run_check_5() -> Dict[str, object]:
    # 1. Verify simple zeros on Z[i] square [-2..2]^2
    max_lattice_zero_err = 0.0
    lattice_zeros = 0
    for a in range(-2, 3):
        for b in range(-2, 3):
            err = abs(jacobi_theta1_gauss(complex(a, b)))
            max_lattice_zero_err = max(max_lattice_zero_err, err)
            assert err < 1e-10
            lattice_zeros += 1

    # 2. Verify rotation off imaginary axis under pi = 1 + 2i
    pi_rot = complex(1, 2)
    off_axis_samples: List[Dict[str, float]] = []
    for r in (1.0, 4.0, 10.0):
        z_rot = (1j * r) / pi_rot
        expected = complex(2.0 * r / 5.0, r / 5.0)
        assert abs(z_rot - expected) < 1e-14
        assert z_rot.real > 0.0
        off_axis_samples.append({"R": r, "re": z_rot.real, "im": z_rot.imag})

    # 3. 1 + 2i vs 2 + i discrimination under full-address 2D v = 0 ratio
    z_1p2i = complex(1, 2)
    z_2pi = complex(2, 1)
    assert abs(z_1p2i / pi_rot - complex(1, 0)) < 1e-14
    assert abs(z_2pi / pi_rot - complex(0.8, -0.6)) < 1e-14
    assert abs(jacobi_theta1_gauss(z_2pi / pi_rot)) > 0.5

    def h_v0(z: complex) -> complex:
        return jacobi_theta1_gauss(z) / jacobi_theta1_gauss(z / pi_rot)

    eps1, eps2 = 1e-5, 1e-6
    ratio_at_1p2i = abs(h_v0(z_1p2i + eps1)) / abs(h_v0(z_1p2i + eps2))
    ratio_at_2pi = abs(h_v0(z_2pi + eps1)) / abs(h_v0(z_2pi + eps2))
    assert abs(ratio_at_1p2i - 1.0) < 1e-3   # order 0 (canceled!)
    assert abs(ratio_at_2pi - 10.0) < 1e-2    # order 1 (zero preserved!)

    # 4. Contrast against Run-1 radial gaussLatticeTheta (norm-only collapse!)
    a_val = 2.0
    norm_1p2i = 5.0
    norm_2pi = 5.0
    rad_diff = abs(radial_gauss_theta(a_val / norm_1p2i) - radial_gauss_theta(a_val / norm_2pi))
    assert rad_diff == 0.0

    return {
        "ok": True,
        "lattice_zeros_verified": lattice_zeros,
        "max_lattice_zero_err": max_lattice_zero_err,
        "off_axis_rotations": off_axis_samples,
        "directional_v0_ratio_at_1p2i": ratio_at_1p2i,
        "directional_v0_ratio_at_2pi": ratio_at_2pi,
        "radial_theta_conjugate_diff": rad_diff,
    }


def main() -> None:
    receipt = {
        "check_1_decoupled_center_and_spine": run_check_1(),
        "check_2_parametric_trace_and_v0_collapse": run_check_2(),
        "check_3_dp_euler_descent_and_eq7": run_check_3(),
        "check_4_sharp_frontier_vs_smooth_bias": run_check_4(),
        "check_5_gam_guard_2_directional_2d_lift": run_check_5(),
    }
    receipt["all_checks_ok"] = all(sec["ok"] for sec in receipt.values())

    out_path = Path(__file__).resolve().parent / "gamorial_continuance_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": receipt["all_checks_ok"], "receipt_path": str(out_path)}, indent=2))
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
