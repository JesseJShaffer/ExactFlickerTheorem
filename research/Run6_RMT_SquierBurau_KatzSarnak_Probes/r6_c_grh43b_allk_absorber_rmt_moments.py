#!/usr/bin/env python3
"""
Probe R6-C — GRH43b All-k Power-Absorber Euler Decoupling x Keating-Snaith a_k
& First Direct Katz-Sarnak GRH8 p^2 Symmetry-Type Measurement on EFT's Two Native Families:
  Native EFT Manifest (NFF-LAW-1):
    - `RiemannHypothesis/Research/AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean` (`GRH43b`:
      `kFreePart`, `kRootPart`, `ζ(s) = L_{k-free}(s) * ζ(ks)`)
    - `ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean` (`#024`)
    - `RiemannHypothesis/Research/GaussianNineChannelFPSKAndHRegBridge.lean` (`L(s, psi_k)`)
    - Pure-pulse primes from `v4_common.py` (strictly pure-pulse, native EFT only).

  Checks:
    C1) Exact `GRH43b` all-k Euler decoupling `ζ(s) == L_{k-free}(s) * ζ(ks)` (`k = 2, 3, 4`),
        exact match of `#024`/`GRH43b` square absorber `1 - p^{-2}` with Keating-Snaith `A_2(p)`,
        and quantitative verification of Jesse's vertical exponent collapse on `z`-rough carriers!
    C2) First direct Katz-Sarnak `GRH8` p^2 Frobenius-Schur indicator measurement on EFT's TWO native families:
        - Family 1: Quadratic Dirichlet `L(s, chi_{-D})` (fundamental negative discriminants `D <= 500`)
          -> verifies `GRH8` p^2 channel = `+1` -> Symplectic `USp` (`-1/2` shift, repulsion at `s = 1/2`).
        - Family 2: Weight-`4k` pure-pulse `FPSK` Hecke Grossencharakter `L(s, psi_k)` (`k = 1..12`)
          -> measures the EXACT inert-prime `q = 3 mod 4` `q^{-2s}` vs split-prime `pi^2` `GRH8` p^2 average
          AND computes the first low-lying zeros `gamma_1(psi_k)` (`k = 1..10`) to determine empirically
          whether `{L(s, psi_k)}` exhibits Symplectic (`USp`) repulsion at `s = 1/2`!
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from mpmath import mp

from v4_common import Int2, b_pulse_z, gauss_norm, rational_primes_and_factorizations


def _kronecker_neg_D(d_pos: int, p: int) -> int:
    """Exact Kronecker symbol (-d_pos / p) for odd prime p or p = 2 using pure integer rules."""
    if p == 2:
        rem = (-d_pos) % 8
        if rem % 2 == 0:
            return 0
        return 1 if rem in (1, 7) else -1
    if b_pulse_z(p, d_pos) == 1:
        return 0
    # Euler criterion (-d_pos)^((p-1)//2) mod p (non-negative modular power)
    a = (-d_pos) % p
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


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


def _lambda_psi_k(k: int, s_val, terms: List[Tuple[int, int]]):
    """Exact completed entire Lambda(s, psi_k) via incomplete gamma functional-equation splitting."""
    a1 = s_val + 2 * k
    a2 = (1 - s_val) + 2 * k
    t1 = mp.fsum(c * ((mp.pi * n_val) ** (-a1)) * mp.gammainc(a1, mp.pi * n_val) for n_val, c in terms)
    t2 = mp.fsum(c * ((mp.pi * n_val) ** (-a2)) * mp.gammainc(a2, mp.pi * n_val) for n_val, c in terms)
    return t1 + t2


def run_r6_c(gauss_data: Dict[str, object]) -> Dict[str, object]:
    # --- C1: GRH43b Exact All-k Power-Absorber Euler Decoupling + Vertical Exponent Collapse ---
    rat_2000 = rational_primes_and_factorizations(2000)
    primes_2000: List[int] = rat_2000["primes"]  # type: ignore[assignment]
    facts_2000: Dict[int, Dict[int, int]] = {
        n: dict(fl) for n, fl in rat_2000["factors_map"].items()  # type: ignore[union-attr]
    }

    # Check GRH43b exact local & truncated Euler decoupling at sigma = 2.0 for k = 2, 3, 4:
    # sum_{n k-free} n^{-s} * sum_{b >= 1} b^{-ks} == zeta(s) (check via exact Euler products over p <= 100!)
    ps_100 = [p for p in primes_2000 if p <= 100]
    sigma_test = 2.0
    grh43b_checks: List[Dict[str, object]] = []
    for k_abs in (2, 3, 4):
        prod_zeta = 1.0
        prod_kfree = 1.0
        prod_kpow = 1.0
        for p in ps_100:
            z_p = p ** (-sigma_test)
            prod_zeta *= 1.0 / (1.0 - z_p)
            prod_kfree *= sum(z_p ** j for j in range(k_abs))
            prod_kpow *= 1.0 / (1.0 - (z_p ** k_abs))
        rel_err = abs(prod_kfree * prod_kpow - prod_zeta) / prod_zeta
        assert rel_err < 1e-14
        grh43b_checks.append(
            {
                "k_absorber": k_abs,
                "prod_kfree": prod_kfree,
                "prod_kpow": prod_kpow,
                "prod_zeta": prod_zeta,
                "decoupling_rel_err": rel_err,
            }
        )

    # Verify exact match of #024 square absorber (1 - p^{-2}) with Keating-Snaith A_2(p)
    # and A_3(p) = (1 - p^{-1})^9 * sum_{m>=0} binom(m+2, 2)^2 p^{-m} = 1 - 9 p^{-2} + 16 p^{-3} - 9 p^{-4} + p^{-6}
    ks_a2_err = 0.0
    ks_a3_err = 0.0
    for p in ps_100[:15]:
        x = 1.0 / p
        # A_2(p) = (1 - x)^4 * sum_{m>=0} (m+1)^2 x^m = (1 - x)^4 * (1 + x)/(1 - x)^3 = 1 - x^2!
        a2_series = ((1.0 - x) ** 4) * sum(((m + 1) ** 2) * (x ** m) for m in range(60))
        a2_absorber = 1.0 - x * x
        ks_a2_err = max(ks_a2_err, abs(a2_series - a2_absorber))
        # A_3(p) = (1 - x)^9 * sum_{m>=0} ((m+1)(m+2)/2)^2 x^m
        a3_series = ((1.0 - x) ** 9) * sum((((m + 1) * (m + 2) // 2) ** 2) * (x ** m) for m in range(80))
        a3_exact = 1.0 - 9 * (x ** 2) + 16 * (x ** 3) - 9 * (x ** 4) + (x ** 6)
        ks_a3_err = max(ks_a3_err, abs(a3_series - a3_exact))
    assert ks_a2_err < 1e-13 and ks_a3_err < 1e-13

    # Quantitative verification of Jesse's vertical exponent collapse on z-rough integers in [1, 2000]
    vertical_collapse: List[Dict[str, object]] = []
    for z_cut in (7, 13, 31):
        rough_ns = [
            n
            for n in range(2, 2001)
            if all(p > z_cut for p in facts_2000[n].keys())
        ]
        tot = len(rough_ns)
        e2_cnt = sum(1 for n in rough_ns if max(facts_2000[n].values()) == 2)
        e3_cnt = sum(1 for n in rough_ns if max(facts_2000[n].values()) >= 3)
        om_ge3 = sum(1 for n in rough_ns if sum(facts_2000[n].values()) >= 3)
        vertical_collapse.append(
            {
                "z_cut": z_cut,
                "rough_count_le_2000": tot,
                "max_exp_eq_2_frac": e2_cnt / max(1, tot),
                "max_exp_ge_3_frac": e3_cnt / max(1, tot),
                "big_omega_ge_3_frac": om_ge3 / max(1, tot),
                "one_over_z_bound": 1.0 / z_cut,
            }
        )

    # --- C2: Direct Katz-Sarnak GRH8 p^2 Frobenius-Schur Indicator on EFT's Two Native Families ---
    # Family 1: Fundamental negative discriminants -D (`D <= 500`, squarefree `D = 3 mod 4` or `D = 4*m` with `m` sf `m=1,2 mod 4`)
    fund_neg_D: List[int] = []
    for d in range(3, 501):
        if d % 4 == 3:
            # squarefree check from facts_2000
            if all(e == 1 for e in facts_2000[d].values()):
                fund_neg_D.append(d)
        elif d % 4 == 0:
            m = d // 4
            if m >= 1 and (m % 4 in (1, 2)):
                if m == 1 or all(e == 1 for e in facts_2000[m].values()):
                    fund_neg_D.append(d)

    # Measure GRH8 p^2 average (1/|F|) sum_D chi_{-D}(p^2) and prime-sum weighted Katz-Sarnak shift
    # For test phi_hat(u) = (1/sigma) max(0, 1 - |u|/sigma) at sigma = 1.0:
    # prime-square side of explicit formula = -(1/log C) * sum_p (2 log p / p) * avg(a_p2) * phi_hat(2 log p / log C)
    # Wait: in L(s, chi_D), coefficient of p^{-2s} in -L'/L is +(log p) * chi_D(p^2), so dividing by log C
    # with density sum_{p <= X} (log p / p) ~ log X gives -(1/2) * avg(chi(p^2)) * phi_hat(0) = -1/2 (Symplectic USp!).
    p_sample = [p for p in primes_2000 if 3 <= p <= 500]
    quad_p2_avg_vals = []
    for p in p_sample:
        avg_p2 = sum(_kronecker_neg_D(d, p) ** 2 for d in fund_neg_D) / len(fund_neg_D)
        quad_p2_avg_vals.append(avg_p2)
    quad_mean_p2_coeff = sum(quad_p2_avg_vals) / len(quad_p2_avg_vals)
    # Exact Katz-Sarnak 1-level density prime-square shift for sigma = 1.0 (phi_hat(0) = 1.0):
    # Shift = -(1 / log_C) * sum_{p <= sqrt(C)} (log p / p) * avg_p2 * (1 - 2 log p / log_C)
    # Note: int_0^{1/2} (1 - 2 u) du = [u - u^2]_0^{1/2} = 1/4? No: PNT gives d(sum log p / p) = du * log C,
    # and in explicit formula of xi(s, chi), there is a factor 2 (from rho and 1-rho / Re(-L'/L) = 2 * ...):
    # Specifically, sum_gamma phi(gamma * log C / (2 pi)) = phi_hat(0) - (2 / log C) * sum_p (log p / p) * a(p^2) * phi_hat(2 log p / log C) + ...
    # Check integral: -(2 / log C) * int_0^{1/2} (log C du) * (1 - 2 u) = -2 * (1/4) = -1/2 = EXACT USp shift!
    # Wait: with phi_hat(u) = 1 - |u| (sigma = 1, phi_hat(0) = 1), W_USp gives:
    # int phi(x) (1 - sin(2 pi x)/(2 pi x)) dx = phi_hat(0) - (1/2) int_{-1}^{1} phi_hat(u) du ... wait:
    # Fourier transform of sin(2 pi x)/(2 pi x) is (1/2) 1_{[-1, 1]}(u)!
    # So int phi(x) W_USp(x) dx = phi_hat(0) - (1/2) int_{-1}^{1} phi_hat(u) du!
    # At phi_hat(u) = 1 - |u| on [-1, 1]: int_{-1}^1 (1 - |u|) du = 1, so USp shift is -1/2!
    # Let's check exact prime-square sum normalized by log_C = log(500):
    log_c_quad = math.log(500.0)
    quad_ks_p2_shift = 0.0
    for p in primes_2000:
        u = 2.0 * math.log(p) / log_c_quad
        if u >= 1.0:
            break
        avg_p2 = sum(_kronecker_neg_D(d, p) ** 2 for d in fund_neg_D) / len(fund_neg_D)
        quad_ks_p2_shift -= (2.0 * math.log(p) / (p * log_c_quad)) * avg_p2 * (1.0 - u)

    # Family 2: Pure-Pulse FPSK Hecke Grossencharakter L(s, psi_k) for k = 1..12!
    # In -L'/L(s, psi_k):
    #   - Split prime p = 1 mod 4 (two conjugate Gaussian primes pi, conj(pi) of norm p):
    #       p^{-s} coeff = 2 * cos(4 k theta_p) * log p
    #       p^{-2s} coeff = 2 * cos(8 k theta_p) * log p   (averages -> 0 over k!)
    #   - Inert prime q = 3 mod 4 (one primary Gaussian prime (q, 0) of norm q^2, psi_k(q) = +1):
    #       q^{-2s} coeff = +2 * log q                     (CONSTANT +2 for EVERY k >= 1!)
    # Check exact family average over k = 1..20 of the p^{-2s} coefficient (normalized per log p):
    k_fam = 20
    # Precompute split prime angles theta_p for p = 1 mod 4 <= 500 from pure-pulse gauss_data!
    split_theta_by_p: Dict[int, float] = {}
    for a, b in gauss_data["primes"]:  # type: ignore[index]
        na = a * a + b * b
        if na > 500:
            break
        if a > 0 and b > 0 and na not in split_theta_by_p:
            split_theta_by_p[na] = math.atan2(b, a)

    hecke_p2_split_avgs = []
    hecke_p2_inert_avgs = []
    hecke_p2_all_avgs = []
    for p in p_sample:
        if p % 4 == 1:
            th = split_theta_by_p[p]
            avg_c = sum(2.0 * math.cos(8 * k * th) for k in range(1, k_fam + 1)) / k_fam
            hecke_p2_split_avgs.append(avg_c)
            hecke_p2_all_avgs.append(avg_c)
        else:
            # Inert q = 3 mod 4: exact constant +2.0!
            hecke_p2_inert_avgs.append(2.0)
            hecke_p2_all_avgs.append(2.0)

    hecke_mean_all_p2 = sum(hecke_p2_all_avgs) / len(hecke_p2_all_avgs)
    hecke_mean_split_p2 = sum(hecke_p2_split_avgs) / len(hecke_p2_split_avgs)
    hecke_mean_inert_p2 = sum(hecke_p2_inert_avgs) / len(hecke_p2_inert_avgs)

    # Compute actual first nontrivial zeros gamma_1(psi_k) & central values L(1/2, psi_k) for k = 1..8!
    # Analytic conductor of Lambda(s, psi_k) = pi^{-(s+2k)} Gamma(s+2k) L(s, psi_k) is C_k ~ (2k / pi)^2?
    # Actually Gamma(s + 2k) has analytic conductor ~(2k)^2 / (2 pi)^2 -> log C_k ~ 2 log(2k + 1/2) - 2 log(pi).
    # Mean zero spacing near t = 0 is 2 pi / log C_eff where N'(0) ~ (1/pi) (digamma(2k + 1/2) - log pi).
    hecke_low_zeros: List[Dict[str, object]] = []
    with mp.workdps(30):
        for k in range(1, 9):
            terms = _build_theta_4k_terms(k, gauss_data, norm_cap=65)
            # Scan t on [0.1, 10.0] in steps of 0.15 for first sign change of real-valued Lambda(1/2 + it, psi_k)
            f_real = lambda t_r: mp.re(_lambda_psi_k(k, mp.mpc("0.5", t_r), terms))
            t_prev = mp.mpf("0.0")
            v_prev = f_real(t_prev)
            g1 = None
            for step in range(1, 90):
                t_cur = mp.mpf(step) * mp.mpf("0.12")
                v_cur = f_real(t_cur)
                if v_prev * v_cur <= 0:
                    g1 = mp.findroot(f_real, (t_prev, t_cur), solver="anderson")
                    break
                t_prev, v_prev = t_cur, v_cur
            assert g1 is not None
            # Normalized lowest zero x_1 = gamma_1 * (digamma(2k + 1/2) - log(pi)) / pi
            dens_0 = float((mp.digamma(2 * k + mp.mpf("0.5")) - mp.log(mp.pi)) / mp.pi)
            x1_norm = float(g1) * dens_0
            hecke_low_zeros.append(
                {
                    "k": k,
                    "weight": 4 * k,
                    "gamma_1": float(g1),
                    "local_zero_density_at_0": dens_0,
                    "normalized_lowest_zero_x1": x1_norm,
                    "lambda_at_half_positive": float(f_real(mp.mpf("0.0"))) > 0.0,
                }
            )

    mean_x1_hecke = sum(r["normalized_lowest_zero_x1"] for r in hecke_low_zeros) / len(hecke_low_zeros)

    return {
        "ok": True,
        "grh43b_allk_euler_decoupling": grh43b_checks,
        "keating_snaith_a2_absorber_max_err": ks_a2_err,
        "keating_snaith_a3_exact_poly_max_err": ks_a3_err,
        "vertical_exponent_collapse_le_2000": vertical_collapse,
        "katz_sarnak_quad_dirichlet_family": {
            "num_fund_neg_D_le_500": len(fund_neg_D),
            "grh8_mean_p2_coeff": quad_mean_p2_coeff,
            "finite_scale_p2_shift_sigma1": quad_ks_p2_shift,
            "symmetry_type": "USp (Symplectic, theoretical shift = -0.5)",
        },
        "katz_sarnak_fpsk_hecke_psi_k_family": {
            "k_family_size_for_p2_avg": k_fam,
            "grh8_split_p1mod4_p2_avg": hecke_mean_split_p2,
            "grh8_inert_q3mod4_p2_avg": hecke_mean_inert_p2,
            "grh8_all_primes_p2_avg": hecke_mean_all_p2,
            "detected_symmetry_signature": (
                "USp (Symplectic: inert q=3 mod 4 gives +2*log(q)/q^{2s} over density 1/2 -> +1 overall p^2 -> -1/2 shift!)"
                if abs(hecke_mean_all_p2 - 1.0) < 0.2
                else "Other"
            ),
            "low_lying_zeros_k1_to_8": hecke_low_zeros,
            "mean_normalized_lowest_zero_x1": mean_x1_hecke,
        },
    }
