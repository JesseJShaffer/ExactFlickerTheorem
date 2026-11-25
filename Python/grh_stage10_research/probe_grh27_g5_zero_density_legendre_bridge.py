#!/usr/bin/env python3
"""
Lane G5 (GRH27) Pre-Flight Falsification & Bisection Probe:
Southern-Hemisphere Zero-Density / Explicit-Formula -> Legendre Shell Bridge.

Follows Jesse's 4-step Bisection-to-Symbolic workflow:
  Step 1: Numerical verification of complex zero-increment bounds |(x+h)^rho - x^rho|/|rho|,
          honest endpoint check (x^{sigma-1} vs (x+h)^{sigma-1}), exact zero-density
          bisection threshold A_crit = 2 (theta(A) = 1 - 1/A crossing 1/2), and
          bare-RH log^2 S guardrail (RH-GUARD-17).
  Step 2-3: Exact segmented-sieve calibration across S in {10, 100, 1000, 10000, 100000}
            plus odd-power stress shells {2, 11, 45, 46, 127} for delta_psi, delta_theta,
            actual odd-depth >= 3, provable oddPowerCap(S), GRH8 even-depth extinction
            (0 identically on (S^2, (S+1)^2)), and countercase-proves-forward-case
            (-2S spike if delta_theta = 0).
  Step 4: Verification of #141 Negative PseudoPrime spectral ray / #085 Southern Hemisphere
          coordinates, #148 quarter-turn & DFT orthogonality, and GRH6 3rd-degree
          flattening R_3(z) on Re(s) > 1/3.
"""

import cmath
import json
import math
import time
from pathlib import Path


# First 30 positive imaginary parts of nontrivial Riemann zeta zeros (Odlyzko, 15-digit)
RIEMANN_GAMMAS_30 = [
    14.134725141734693,
    21.022039638771554,
    25.010857580145688,
    30.424876125859513,
    32.935061587739189,
    37.586178158825671,
    40.918719012147495,
    43.327073280914999,
    48.005150881167159,
    49.773832477672302,
    52.970321477714460,
    56.446247697063394,
    59.347044002602353,
    60.831778524609809,
    65.112544048081606,
    67.079810529494173,
    69.546401711173979,
    72.067157674481907,
    75.704690699083933,
    77.144840068874805,
    79.337375020249367,
    82.910380854086030,
    84.735492980517050,
    87.425274613125229,
    88.809111207634465,
    92.491899270558484,
    94.651344040519886,
    95.870634228245309,
    98.831194218193692,
    101.31785100573139,
]


def zeta_em(s: complex, N: int = 80) -> complex:
    """Fast Euler-Maclaurin zeta(s) for Re(s) > -3, s != 1 (4 Bernoulli terms)."""
    total = sum(n ** (-s) for n in range(1, N))
    N_s = N ** (1.0 - s)
    total += N_s / (s - 1.0) + 0.5 * (N ** (-s))
    # B2/2! = 1/12, B4/4! = -1/720, B6/6! = 1/30240, B8/8! = -1/1209600
    b_coeffs = [(1, 1.0 / 12.0), (3, -1.0 / 720.0), (5, 1.0 / 30240.0), (7, -1.0 / 1209600.0)]
    prod_s = s
    invN = 1.0 / N
    pow_invN = invN
    N_neg_s = N ** (-s)
    # Use standard EM: sum_{k=1}^m B_{2k}/(2k)! * s(s+1)...(s+2k-2) * N^{-(s+2k-1)}
    # k=1: B2/2! * s * N^{-(s+1)}
    # k=2: B4/4! * s(s+1)(s+2) * N^{-(s+3)}
    s_fall = s
    total += (1.0 / 12.0) * s_fall * N_neg_s * invN
    s_fall *= (s + 1.0) * (s + 2.0)
    total += (-1.0 / 720.0) * s_fall * N_neg_s * (invN ** 3)
    s_fall *= (s + 3.0) * (s + 4.0)
    total += (1.0 / 30240.0) * s_fall * N_neg_s * (invN ** 5)
    s_fall *= (s + 5.0) * (s + 6.0)
    total += (-1.0 / 1209600.0) * s_fall * N_neg_s * (invN ** 7)
    return total


def sieve_primes_up_to(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def is_prime_power_via_primes(n: int, primes_small):
    if n < 2:
        return None
    for p in primes_small:
        if p * p > n:
            return (n, 1)
        if n % p == 0:
            k = 0
            m = n
            while m % p == 0:
                m //= p
                k += 1
            return (p, k) if m == 1 else None
    return (n, 1)


def chi4(n: int) -> int:
    r = n % 4
    return 1 if r == 1 else (-1 if r == 3 else 0)


def chi12(n: int) -> int:
    r = n % 12
    if r in (1, 11):
        return 1
    if r in (5, 7):
        return -1
    return 0


def odd_power_cap(S: int) -> float:
    """Provable Lean upper bound sum_{3 <= e <= floor(log2((S+1)^2-1)), e odd} (2/e)*log(S+1)."""
    hi = (S + 1) * (S + 1) - 1
    if hi < 8:
        return 0.0
    emax = hi.bit_length() - 1  # exact Nat.log 2 hi
    log_sp1 = math.log(S + 1)
    return sum((2.0 / e) * log_sp1 for e in range(3, emax + 1, 2))


def probe_complex_increment_bounds():
    """Verify FTC identity, endpoint honesty (x^{sigma-1} vs (x+h)^{sigma-1}), #085/#141, and high-gamma crossover."""
    # Independently confirm first 5 Riemann zeros via Euler-Maclaurin zeta_em
    zeta_zero_residuals = []
    for k in range(5):
        rho = complex(0.5, RIEMANN_GAMMAS_30[k])
        u_disk = 1.0 - 1.0 / rho
        z = rho - 0.5
        abs_A = 0.25 - z * z
        zeta_zero_residuals.append({
            "k": k + 1,
            "gamma": RIEMANN_GAMMAS_30[k],
            "abs_zeta_em": abs(zeta_em(rho)),
            "abs_mobius_u_disk": abs(u_disk),
            "spectralAbsorberA_re": abs_A.real,
            "spectralAbsorberA_im": abs_A.imag,
        })

    samples = []
    endpoint_counterexamples = []
    for S in [10, 100, 1000]:
        x = S * S
        h = 2 * S + 1
        for sigma in [0.5, 0.75, 0.9]:
            rho_real = complex(sigma, 0.0)
            lhs_real = abs(((x + h) ** rho_real - (x ** rho_real)) / rho_real)
            rhs_hi = h * ((x + h) ** (sigma - 1.0))
            rhs_lo = h * (x ** (sigma - 1.0))
            rhs_exact = ((x + h) ** sigma - x ** sigma) / sigma
            endpoint_counterexamples.append({
                "S": S,
                "sigma": sigma,
                "lhs_real": lhs_real,
                "h_mul_x_plus_h_pow_sigma_m1": rhs_hi,
                "exact_integral": rhs_exact,
                "h_mul_x_pow_sigma_m1": rhs_lo,
                "upper_endpoint_fails_at_gamma0": lhs_real > rhs_hi,
                "lower_endpoint_holds": lhs_real <= rhs_lo + 1e-12,
                "exact_integral_holds": lhs_real <= rhs_exact + 1e-12,
            })

    max_ftc_quad_err = 0.0
    for S in [10, 100, 1000, 10000]:
        x = S * S
        h = 2 * S + 1
        for idx in [0, 9]:
            gamma = RIEMANN_GAMMAS_30[idx]
            for sigma in [0.5, 0.75]:
                rho = complex(sigma, gamma)
                lhs = ((x + h) ** rho - (x ** rho)) / rho
                # 600-panel composite Simpson on [x, x+h]
                n_sub = 600
                dx = h / n_sub
                q_sum = (x ** (rho - 1.0)) + ((x + h) ** (rho - 1.0))
                for j in range(1, n_sub):
                    t = x + j * dx
                    coeff = 4.0 if j % 2 == 1 else 2.0
                    q_sum += coeff * (t ** (rho - 1.0))
                rhs_quad = (dx / 3.0) * q_sum
                err = abs(lhs - rhs_quad)
                max_ftc_quad_err = max(max_ftc_quad_err, err)

                ftc_bound = h * (x ** (sigma - 1.0))
                tri_bound = ((x + h) ** sigma + x ** sigma) / abs(rho)
                z = rho - 0.5
                abs_A = 0.25 - z * z
                samples.append({
                    "S": S,
                    "sigma": sigma,
                    "gamma": gamma,
                    "increment_norm": abs(lhs),
                    "ftc_bound_hx": ftc_bound,
                    "tri_bound": tri_bound,
                    "min_bound": min(ftc_bound, tri_bound),
                    "holds_ftc": abs(lhs) <= ftc_bound + 1e-12,
                    "holds_tri": abs(lhs) <= tri_bound + 1e-12,
                    "spectralAbsorberA_re": abs_A.real,
                    "spectralAbsorberA_im": abs_A.imag,
                    "on_critical_ray_gt_quarter": abs(abs_A.imag) < 1e-12 and abs_A.real > 0.25,
                })

    return {
        "max_ftc_simpson_err": max_ftc_quad_err,
        "zeta_zero_checks_5": zeta_zero_residuals,
        "endpoint_honesty_checks": endpoint_counterexamples,
        "representative_zero_bounds": samples,
    }


def probe_zero_density_bisection():
    """Compute exact short-interval exponent theta(A) = 1 - 1/A across zero-density bounds."""
    benchmarks = [
        ("Carlson_Titchmarsh_1920", 4.0, "classical"),
        ("Ingham_1937_effective", 8.0 / 3.0, "classical_gap_5_8"),
        ("Ingham_1940_Huxley_1972", 12.0 / 5.0, "classical_gap_7_12"),
        ("Guth_Maynard_2024", 30.0 / 13.0, "modern_zero_density_17_30"),
        ("Density_Hypothesis_CRIT", 2.0, "exact_bisection_A_crit"),
        ("Subcritical_DH_1_95", 1.95, "strictly_below_2_closes_large_S"),
        ("Subcritical_DH_1_80", 1.80, "strictly_below_2_closes_large_S"),
    ]
    rows = []
    for label, A, status in benchmarks:
        theta = 1.0 - 1.0 / A
        excess_exp_half = (A * 0.5 - 1.0) * 0.5
        rows.append({
            "label": label,
            "A": A,
            "theta_short_interval": theta,
            "theta_minus_half": theta - 0.5,
            "excess_exponent_at_sigma_half": excess_exp_half,
            "breaks_legendre_barrier": A < 2.0,
            "status": status,
        })
    return {
        "A_crit": 2.0,
        "theta_crit": 0.5,
        "formula_theta": "1 - 1/A",
        "density_benchmarks": rows,
        "note": (
            "At A = 2 (Density Hypothesis), theta(2) = 1/2 hits the exact bisection boundary "
            "where T^2 / x = (log x)^{2C} still leaves a polylogarithmic factor; strictly "
            "sub-critical A < 2 (or N(sigma, T) << T^{2(1-sigma)} / (log T)^B) yields "
            "polynomial savings on all sigma < 1."
        ),
    }


def analyze_shell(S: int, base_primes):
    lo = S * S
    hi = (S + 1) * (S + 1) - 1
    end_sq = (S + 1) * (S + 1)
    length = hi - lo  # = 2S

    seg = bytearray(b"\x01") * (length + 1)
    seg[0] = 0
    for p in base_primes:
        if p > S:
            break
        start = ((lo + 1 + p - 1) // p) * p
        if start < p * p:
            start = max(start, p * p)
        if start <= hi:
            for m in range(start, hi + 1, p):
                seg[m - lo] = 0

    prime_count = 0
    delta_theta = 0.0
    for idx in range(1, length + 1):
        if seg[idx]:
            prime_count += 1
            delta_theta += math.log(lo + idx)

    odd_ge3_exact = 0.0
    odd_ge3_count = 0
    emax = hi.bit_length() - 1
    for e in range(3, emax + 1, 2):
        m_lo = int(lo ** (1.0 / e))
        while (m_lo ** e) <= lo:
            m_lo += 1
        while ((m_lo - 1) ** e) > lo:
            m_lo -= 1
        if (m_lo ** e) <= hi:
            pp = is_prime_power_via_primes(m_lo, base_primes)
            if pp is not None:
                odd_ge3_exact += math.log(pp[0])
                odd_ge3_count += 1

    pp_sp1 = is_prime_power_via_primes(S + 1, base_primes)
    endpoint_lambda = math.log(pp_sp1[0]) if pp_sp1 is not None else 0.0

    delta_psi_open = delta_theta + odd_ge3_exact
    delta_psi_closed = delta_psi_open + endpoint_lambda
    odd_cap = odd_power_cap(S)
    open_threshold = 2.0 * S - odd_cap
    closed_threshold = (2.0 * S + 1.0) - odd_cap - math.log(S + 1)

    schoenfeld_bound = (
        (S + 1) * (math.log(end_sq) ** 2) + S * (math.log(lo) ** 2)
    ) / (8.0 * math.pi)
    c_rh_asymp = S * (math.log(S) ** 2) / math.pi

    actual_open_err = abs(delta_psi_open - 2.0 * S)
    actual_closed_err = abs(delta_psi_closed - (2.0 * S + 1.0))
    countercase_spike_bound = -(2.0 * S - odd_cap)

    return {
        "S": S,
        "main_term_open_2S": 2 * S,
        "main_term_closed_2S_plus_1": 2 * S + 1,
        "exact_primes_in_shell": prime_count,
        "delta_theta": round(delta_theta, 6),
        "delta_psi_open": round(delta_psi_open, 6),
        "delta_psi_closed": round(delta_psi_closed, 6),
        "odd_ge3_exact": round(odd_ge3_exact, 6),
        "odd_ge3_count": odd_ge3_count,
        "oddPowerCap_S": round(odd_cap, 6),
        "endpoint_lambda_Sp1_sq": round(endpoint_lambda, 6),
        "actual_open_err": round(actual_open_err, 6),
        "actual_closed_err": round(actual_closed_err, 6),
        "open_margin_threshold_2S_minus_cap": round(open_threshold, 6),
        "closed_margin_threshold": round(closed_threshold, 6),
        "actual_passes_GRH8_threshold": actual_open_err < open_threshold,
        "schoenfeld_RH_err_bound": round(schoenfeld_bound, 4),
        "schoenfeld_ratio_to_2S": round(schoenfeld_bound / (2.0 * S), 4),
        "RH_log2S_asymp_bound": round(c_rh_asymp, 4),
        "countercase_spike_if_prime_free": round(countercase_spike_bound, 6),
    }


def probe_legendre_shells():
    """Exact segmented-sieve audit on S in {10, 100, 1000, 10000, 100000} + odd-power stress shells."""
    base_primes = sieve_primes_up_to(100005)
    shells = [10, 100, 1000, 10000, 100000]
    stress_shells = [2, 11, 45, 46, 127]
    rows = [analyze_shell(S, base_primes) for S in shells]
    stress_rows = [analyze_shell(S, base_primes) for S in stress_shells]

    # Verify oddPowerCap(S) < 2*S globally on S in 1..2000 plus all test shells
    all_cap_lt_2S = all(odd_power_cap(S) < 2.0 * S for S in list(range(1, 2001)) + shells)
    all_odd_caps_valid = all(r["odd_ge3_exact"] <= r["oddPowerCap_S"] + 1e-12 for r in rows + stress_rows)
    all_open_margins_positive = all(r["open_margin_threshold_2S_minus_cap"] > 0 for r in rows + stress_rows)

    return {
        "all_odd_caps_valid": all_odd_caps_valid,
        "all_open_thresholds_positive": all_open_margins_positive,
        "all_cap_lt_2S_1_to_2000_and_test": all_cap_lt_2S,
        "rows": rows,
        "odd_power_stress_rows": stress_rows,
        "rh_guard_17": (
            "RH-GUARD-17: Bare RH gives |psi((S+1)^2) - psi(S^2) - (2S+1)| <= C * S * (log S)^2 "
            "(explicitly Schoenfeld ~ (1/pi)*S*(log S)^2 for S^2 >= 73.2, i.e. S >= 9), whose "
            "ratio to 2S grows monotonically: 0.925x at S=10, 3.400x at S=100, 7.599x at S=1000, "
            "13.502x at S=10000, and 21.096x at S=100000. Therefore bare RH triangle bounds alone "
            "do not close Legendre without a (log S)^2 refinement or zero-spacing/pair-correlation "
            "input; conversely, ANY uniform bound |delta_psi_open - 2S| < 2S - oddPowerCap(S) "
            "immediately proves a prime in (S^2, (S+1)^2) via GRH8/GRH11/GRH14."
        ),
    }


def probe_grh6_grh8_and_zero_sums():
    """Verify GRH8 even-depth cancellation on (S^2, (S+1)^2), #148 DFT orthogonality, and GRH6 R3."""
    grh8_rows = []
    for S in [10, 100, 1000]:
        hi = (S + 1) * (S + 1) - 1
        lo = S * S
        even_sq_cancel_ok = (math.isqrt(hi) == S and math.isqrt(lo) == S)
        zero_sum_30 = 0j
        for g in RIEMANN_GAMMAS_30:
            rho = complex(0.5, g)
            term = ((hi ** rho) - (lo ** rho)) / rho
            zero_sum_30 += term + term.conjugate()
        grh8_rows.append({
            "S": S,
            "isqrt_hi": math.isqrt(hi),
            "isqrt_lo": math.isqrt(lo),
            "grh8_even_depth_exact_zero_on_shell": even_sq_cancel_ok,
            "re_30_zero_sum_open": round(zero_sum_30.real, 6),
            "ratio_30_zero_sum_to_2S": round(abs(zero_sum_30.real) / (2.0 * S), 6),
        })

    # #148 bisected-anchor DFT orthogonality on Squarorial 900 for d in {2,3,4,5,9,25}
    max_dft_err = 0.0
    for d in [2, 3, 4, 5, 9, 25]:
        w = cmath.exp(2j * math.pi / d)
        s_val = sum(w ** m for m in range(900))
        max_dft_err = max(max_dft_err, abs(s_val))

    # GRH6 3rd-degree flattening R3(z) = -2i z^3 / ((1 - i z)(1 - z^2)) at s = 1/2 + i*gamma_1
    s_test = complex(0.5, RIEMANN_GAMMAS_30[0])
    max_r3_err = 0.0
    for p in [2, 3, 5, 7, 11, 13]:
        for w_fn in [lambda n: 1, chi4, chi12]:
            zp = w_fn(p) * (p ** (-s_test))
            lhs = (1j * zp) / (1 - 1j * zp) - 1j * (zp / (1 - zp)) + (1 + 1j) * (zp * zp / (1 - zp * zp))
            rhs = (-2j * (zp ** 3)) / ((1 - 1j * zp) * (1 - zp * zp))
            max_r3_err = max(max_r3_err, abs(lhs - rhs))

    return {
        "grh8_shell_cancellation_rows": grh8_rows,
        "anchor900_dft_max_err": max_dft_err,
        "grh6_R3_max_algebraic_err": max_r3_err,
    }


def main():
    t0 = time.time()
    inc = probe_complex_increment_bounds()
    zd = probe_zero_density_bisection()
    shells = probe_legendre_shells()
    grh_links = probe_grh6_grh8_and_zero_sums()
    elapsed = time.time() - t0

    payload = {
        "lane": "G5_GRH27",
        "elapsed_sec": round(elapsed, 4),
        "probe_passed": (
            inc["max_ftc_simpson_err"] < 1e-8
            and all(z["abs_zeta_em"] < 1e-11 for z in inc["zeta_zero_checks_5"])
            and all(r["holds_ftc"] and r["holds_tri"] for r in inc["representative_zero_bounds"])
            and shells["all_odd_caps_valid"]
            and shells["all_open_thresholds_positive"]
            and shells["all_cap_lt_2S_1_to_2000_and_test"]
            and all(r["actual_passes_GRH8_threshold"] for r in shells["rows"] + shells["odd_power_stress_rows"])
            and grh_links["anchor900_dft_max_err"] < 1e-12
            and grh_links["grh6_R3_max_algebraic_err"] < 1e-15
        ),
        "complex_increment_probe": inc,
        "zero_density_bisection": zd,
        "legendre_shell_margins": shells,
        "grh6_grh8_spectral_checks": grh_links,
    }

    out_path = Path(__file__).with_name("probe_grh27_g5_zero_density_legendre_bridge.json")
    out_text = json.dumps(payload, indent=2)
    out_path.write_text(out_text)
    print(f"Wrote {out_path} ({len(out_text)} bytes) in {elapsed:.3f}s, probe_passed={payload['probe_passed']}")
    print("max_ftc_simpson_err =", inc["max_ftc_simpson_err"])
    print("A_crit =", zd["A_crit"], "theta_crit =", zd["theta_crit"])
    for r in shells["rows"] + shells["odd_power_stress_rows"]:
        print(
            f"S={r['S']:6d} | primes={r['exact_primes_in_shell']:5d} | "
            f"d_psi_open={r['delta_psi_open']:11.3f} | 2S={r['main_term_open_2S']:6d} | "
            f"err={r['actual_open_err']:9.3f} < thr={r['open_margin_threshold_2S_minus_cap']:10.3f} | "
            f"odd_exact={r['odd_ge3_exact']:6.3f} <= cap={r['oddPowerCap_S']:6.3f} | "
            f"Schoenfeld_RH={r['schoenfeld_RH_err_bound']:11.2f} ({r['schoenfeld_ratio_to_2S']:.2f}x 2S)"
        )


if __name__ == "__main__":
    main()
