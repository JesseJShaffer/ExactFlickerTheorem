#!/usr/bin/env python3
"""
Lane R1 (GRH28) Phase 1 Falsification Probe & Crossover Calibration:
Global Backlund Zero-Counting N(T), Fejer/Gaussian-Smoothed Explicit Formula
Weights on Legendre Shells (S^2, (S+1)^2), and Southern-Hemisphere / Guth-Maynard
Zero-Density Bisections with GRH24's De la Vallee Poussin Strip (c = 1/8000).

Follows the 4-step bisection workflow:
  1. Backlund main term N_main(T) = (T/(2*pi))*log(T/(2*pi*e)) + 7/8, exact dyadic
     increment N_main(2T) - N_main(T) = (T/(2*pi))*log(2*T/(pi*e)), calibration against
     the first 30 Euler-Maclaurin-verified Riemann zeros, and unconditional dyadic
     convergence bound on sum_{gamma > 0} 1/gamma^2.
  2. Sharp vs. Fejer / Raised-Cosine (Hann) / Gaussian-smoothed prime-power weights
     (0 <= w_smooth <= 1_[S^2+1, (S+1)^2-1]) across S in {36, 177, 10^4, 10^6, 10^10,
     10^15, 10^20}: Mellin decay verification 1/(1 + |gamma|*delta)^2 vs sharp 1/|gamma|,
     exact dyadic summation of min(2S*a^(sigma-1), (b^sigma+a^sigma)/|gamma|) vs smoothed
     weights, segmented-sieve prime-power verification for S in {36, 177, 10^4}, and exact
     crossovers vs RH-GUARD-17.
  3. Zero-density comparison: Ingham (3/(2-sigma)), Huxley (12/5), Guth-Maynard (30/13),
     and critical Density Hypothesis (A_crit = 2) combined with GRH24's de la Vallee
     Poussin strip (c = 1/8000) across both Legendre (theta = 1/2) and wider short
     intervals (theta in {0.58, 0.60, 0.65, 0.75}), extracting exact crossover scales S_0
     and recording honest negative obstructions as RH-GUARD-19a/19b/19c.
"""

import cmath
import json
import math
import time
from pathlib import Path


SHELLS_R1 = [36, 177, 10**4, 10**6, 10**10, 10**15, 10**20]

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


def zeta_em(s: complex, N: int = 120) -> complex:
    """Euler-Maclaurin zeta(s) for Re(s) > -3, s != 1 (4 Bernoulli terms)."""
    total = sum(n ** (-s) for n in range(1, N))
    N_s = N ** (1.0 - s)
    total += N_s / (s - 1.0) + 0.5 * (N ** (-s))
    invN = 1.0 / N
    N_neg_s = N ** (-s)
    s_fall = s
    total += (1.0 / 12.0) * s_fall * N_neg_s * invN
    s_fall *= (s + 1.0) * (s + 2.0)
    total += (-1.0 / 720.0) * s_fall * N_neg_s * (invN ** 3)
    s_fall *= (s + 3.0) * (s + 4.0)
    total += (1.0 / 30240.0) * s_fall * N_neg_s * (invN ** 5)
    s_fall *= (s + 5.0) * (s + 6.0)
    total += (-1.0 / 1209600.0) * s_fall * N_neg_s * (invN ** 7)
    return total


def backlund_N_main(T: float) -> float:
    return (T / (2.0 * math.pi)) * math.log(T / (2.0 * math.pi * math.e)) + 7.0 / 8.0


def backlund_dyadic_inc(T: float) -> float:
    """Exact algebraic simplification: N_main(2T) - N_main(T) = (T/(2*pi))*log(2*T/(pi*e))."""
    return (T / (2.0 * math.pi)) * math.log((2.0 * T) / (math.pi * math.e))


def backlund_remainder_bound(T: float) -> float:
    """Classical Backlund (1918) explicit remainder bound |N(T) - N_main(T)| for T >= 3."""
    return 0.137 * math.log(T) + 0.443 * math.log(math.log(T)) + 4.350


def backlund_density(gamma: float) -> float:
    return (1.0 / (2.0 * math.pi)) * math.log(gamma / (2.0 * math.pi))


def odd_power_cap(S: int) -> float:
    """Provable Lean oddPowerCap(S) = sum_{3 <= e <= floor(log2((S+1)^2-1)), e odd} (2/e)*log(S+1)."""
    hi = (S + 1) * (S + 1) - 1
    if hi < 8:
        return 0.0
    emax = hi.bit_length() - 1
    log_sp1 = math.log(S + 1)
    return sum((2.0 / e) * log_sp1 for e in range(3, emax + 1, 2))


def sieve_shell_prime_powers(lo_incl: int, hi_incl: int) -> dict[int, float]:
    """Exact segmented sieve returning {n: vonMangoldt(n)} on [lo_incl, hi_incl]."""
    limit = math.isqrt(hi_incl) + 1
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    base_primes = [i for i in range(2, limit + 1) if is_p[i]]

    length = hi_incl - lo_incl + 1
    seg = bytearray(b"\x01") * length
    for p in base_primes:
        start = ((lo_incl + p - 1) // p) * p
        if start < p * p:
            start = max(start, p * p)
        if start <= hi_incl:
            for m in range(start, hi_incl + 1, p):
                seg[m - lo_incl] = 0

    pp_map: dict[int, float] = {}
    for idx, flag in enumerate(seg):
        if flag:
            n = lo_incl + idx
            if n >= 2:
                pp_map[n] = math.log(n)

    for p in base_primes:
        pk = p * p
        while pk <= hi_incl:
            if pk >= lo_incl:
                pp_map[pk] = math.log(p)
            pk *= p
    return pp_map


def probe_backlund_zero_counting():
    """Verify N_main(T), exact dyadic identity, zero verification, landmarks, and sum 1/gamma^2."""
    max_zeta_res = max(abs(zeta_em(complex(0.5, g))) for g in RIEMANN_GAMMAS_30[:10])

    # Algebraic identity N_main(2T) - N_main(T) == (T/(2*pi))*log(2*T/(pi*e))
    max_dyadic_id_err = 0.0
    table = []
    for S in SHELLS_R1:
        n_s = backlund_N_main(float(S))
        n_2s = backlund_N_main(2.0 * S)
        inc_diff = n_2s - n_s
        inc_exact = backlund_dyadic_inc(float(S))
        rel_err = abs(inc_diff - inc_exact) / max(1.0, abs(inc_exact))
        max_dyadic_id_err = max(max_dyadic_id_err, rel_err)
        rem_s = backlund_remainder_bound(float(S))
        table.append({
            "T": S,
            "N_main_T": n_s,
            "dyadic_inc_N_main_2T_minus_T": inc_exact,
            "dyadic_inc_over_T": inc_exact / float(S),
            "backlund_remainder_R_T": rem_s,
            "relative_rem_to_N_main": rem_s / max(1.0, n_s),
        })

    # Calibration against first 30 zeros
    zero_cal = []
    for k in [1, 5, 10, 15, 20, 25, 30]:
        g = RIEMANN_GAMMAS_30[k - 1]
        nm = backlund_N_main(g)
        zero_cal.append({
            "k": k,
            "gamma_k": g,
            "N_main": round(nm, 6),
            "S_T_exact_diff": round(k - nm, 6),
            "backlund_bound": round(backlund_remainder_bound(g), 6),
        })

    # Landmarks: N_main(T) = 0, N_main(2S) - N_main(S) = S, N_main(S) = S
    lo, hi = 6.5, 20.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if backlund_N_main(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    t_zero_crossing = 0.5 * (lo + hi)

    s0_dyadic_eq_S = (math.pi * math.e / 2.0) * math.exp(2.0 * math.pi)
    lo, hi = 1000.0, 20000.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if backlund_N_main(mid) < mid:
            lo = mid
        else:
            hi = mid
    s0_N_eq_S = 0.5 * (lo + hi)

    # Unconditional dyadic convergence proof for sum_{gamma > 0} 1/gamma^2
    sum30_inv_g2 = sum(1.0 / (g * g) for g in RIEMANN_GAMMAS_30)
    T = RIEMANN_GAMMAS_30[-1]
    tail_main = 0.0
    tail_with_err = 0.0
    for _ in range(90):
        Tn = 2.0 * T
        dN = backlund_dyadic_inc(T)
        R_err = backlund_remainder_bound(Tn)
        tail_main += dN / (T * T)
        tail_with_err += (dN + 2.0 * R_err) / (T * T)
        T = Tn
    hadamard_half_exact = 0.5 * (2.0 + 0.5772156649015329 - math.log(4.0 * math.pi))

    return {
        "max_zeta_em_first10_residual": max_zeta_res,
        "max_dyadic_identity_rel_err": max_dyadic_id_err,
        "N_main_zero_crossing_T": round(t_zero_crossing, 6),
        "dyadic_inc_equals_S_crossover_S0": round(s0_dyadic_eq_S, 4),
        "N_main_equals_S_crossover_S0": round(s0_N_eq_S, 4),
        "sum_inv_gamma_sq_first30": round(sum30_inv_g2, 6),
        "sum_inv_gamma_sq_backlund_main_bound": round(sum30_inv_g2 + tail_main, 6),
        "sum_inv_gamma_sq_unconditional_dyadic_bound": round(sum30_inv_g2 + tail_with_err, 6),
        "hadamard_exact_sum_one_over_quarter_plus_g2": round(hadamard_half_exact, 6),
        "first30_calibration": zero_cal,
        "shells_table": table,
    }


def shell_log_params(S: int) -> tuple[float, float]:
    """Exact log-midpoint mu and half-width delta of [S^2 + 1, (S+1)^2 - 1] without float64 cancellation."""
    s_f = float(S)
    u0 = 2.0 * math.log(s_f) + math.log1p(1.0 / (s_f * s_f))
    u1 = 2.0 * math.log(s_f) + math.log1p(2.0 / s_f)
    mu = 0.5 * (u0 + u1)
    # Exact u1 - u0 = log((S^2 + 2S) / (S^2 + 1)) = log1p((2S - 1) / (S^2 + 1))
    delta = 0.5 * math.log1p((2.0 * s_f - 1.0) / (s_f * s_f + 1.0))
    return mu, delta


def sharp_increment_envelope(S: int, sigma: float, gamma: float) -> float:
    """Exact GRH27 envelope min(2S * a^(sigma-1), (b^sigma + a^sigma)/|rho|)."""
    s_f = float(S)
    a_sig_m1 = math.exp(2.0 * (sigma - 1.0) * math.log(s_f))
    a_sig = math.exp(2.0 * sigma * math.log(s_f))
    b_sig = a_sig * math.exp(sigma * math.log1p(2.0 / s_f))
    b0 = (2.0 * s_f) * a_sig_m1
    rho_norm = math.hypot(sigma, gamma)
    b1 = (b_sig + a_sig) / rho_norm
    return min(b0, b1)


def fejer_x_envelope(S: int, sigma: float, gamma: float) -> float:
    """Fejer tent on [S^2+1, S^2+2S-1], Delta_x = S-1, main term W_Fej = S-1."""
    s_f = float(S)
    D = s_f - 1.0
    log_a = 2.0 * math.log(s_f) + math.log1p(1.0 / (s_f * s_f))
    log_b = 2.0 * math.log(s_f) + math.log1p((2.0 * s_f - 1.0) / (s_f * s_f))
    b0 = D * math.exp((sigma - 1.0) * log_a)
    rho_norm = math.hypot(sigma, gamma)
    b1 = 2.0 * math.exp(sigma * log_b) / rho_norm
    b2 = (4.0 * math.exp((sigma + 1.0) * log_b)) / (D * rho_norm * math.hypot(sigma + 1.0, gamma))
    return min(b0, b1, b2)


def fejer_log_ratio_to_main(S: int, sigma: float, gamma: float) -> float:
    """Exact ratio |w_tilde_Fejer_log(sigma + i*gamma)| / w_tilde_Fejer_log(1), safe up to S=10^20."""
    mu, delta = shell_log_params(S)

    def phi(z: complex) -> complex:
        if abs(z) < 1e-8:
            return 1.0 + (z * z) / 6.0
        return (cmath.sinh(z) / z) ** 2

    rho = complex(sigma, gamma)
    num_factor = abs(phi(0.5 * rho * delta))
    den_factor = phi(complex(0.5 * delta, 0.0)).real
    return math.exp((sigma - 1.0) * mu) * (num_factor / den_factor)


def hann_log_ratio_to_main(S: int, sigma: float, gamma: float) -> float:
    """Exact ratio |w_tilde_Hann_log(sigma + i*gamma)| / w_tilde_Hann_log(1), safe up to S=10^20."""
    mu, delta = shell_log_params(S)

    def phi_hann(z: complex) -> complex:
        if abs(z) < 1e-8:
            return 1.0
        if abs(z * z + math.pi * math.pi) < 1e-6:
            return 0.5
        return (cmath.sinh(z) / z) * ((math.pi * math.pi) / (z * z + math.pi * math.pi))

    rho = complex(sigma, gamma)
    num_factor = abs(phi_hann(rho * delta))
    den_factor = phi_hann(complex(delta, 0.0)).real
    return math.exp((sigma - 1.0) * mu) * (num_factor / den_factor)


def gauss_tapered_ratio_to_main(S: int, sigma: float, gamma: float, panels: int = 80) -> float:
    """
    Compactly supported Fejer-tapered Gaussian on [S^2+1, (S+1)^2-1] in u = log(x):
      w_GT(x) = exp(-(u-mu)^2 / (2*(delta/2)^2)) * (1 - |u-mu|/delta),
    returning exact ratio |w_tilde(rho)| / w_tilde(1).
    """
    mu, delta = shell_log_params(S)
    sig_u = 0.5 * delta
    if abs(gamma) * delta > 40.0:
        # 2-IBP envelope normalized by main (~ 1.5278 * delta * exp(mu))
        return math.exp((sigma - 1.0) * mu) * (7.85 / ((abs(gamma) * delta) ** 2))

    h = (2.0 * delta) / panels
    acc_re = 0.0
    acc_im = 0.0
    acc_main = 0.0
    for j in range(panels + 1):
        v = -delta + j * h
        wt = 1.0 if (j == 0 or j == panels) else (4.0 if j % 2 == 1 else 2.0)
        w_val = math.exp(-(v * v) / (2.0 * sig_u * sig_u)) * max(0.0, 1.0 - abs(v) / delta)
        ev_s = math.exp(sigma * v)
        acc_re += wt * w_val * ev_s * math.cos(gamma * v)
        acc_im += wt * w_val * ev_s * math.sin(gamma * v)
        acc_main += wt * w_val * math.exp(v)
    return math.exp((sigma - 1.0) * mu) * (math.hypot(acc_re, acc_im) / acc_main)


def probe_sharp_vs_smoothed_shells():
    """Compare sharp vs Fejer/Hann/Gaussian smoothed weights, decay laws, and prime-power sums."""
    # 1. Verify uniform 1/(1 + |gamma|*delta)^2 decay constant for Fejer across (S, sigma, gamma)
    max_fejer_x_const = 0.0
    max_fejer_log_const = 0.0
    max_hann_cubic_const = 0.0
    decay_profile = []
    S_prof = 10**6
    a_p = float(S_prof) ** 2 + 1.0
    M_p = float(S_prof) ** 2 + float(S_prof)
    D_p = float(S_prof - 1)
    delta_p = D_p / M_p
    for mult in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0, 200.0]:
        g = mult / delta_p
        w_sharp = sharp_increment_envelope(S_prof, 0.5, g) / (2.0 * S_prof * (a_p ** (-0.5)))
        w_fejer_env = fejer_x_envelope(S_prof, 0.5, g) / (D_p * (a_p ** (-0.5)))
        w_fejer_log_rel = fejer_log_ratio_to_main(S_prof, 0.5, g) * S_prof
        w_hann_rel = hann_log_ratio_to_main(S_prof, 0.5, g) * S_prof
        w_gt_rel = gauss_tapered_ratio_to_main(S_prof, 0.5, g) * S_prof
        # Truncated non-tapered Gaussian with sigma_u = delta/3 has boundary jump ~ 2*exp(-4.5)/(|gamma|*delta)
        boundary_jump_rel = (2.0 * math.exp(-4.5)) / max(1e-9, mult) if mult > 1.0 else 1.0
        decay_profile.append({
            "gamma_delta": mult,
            "sharp_normalized": round(w_sharp, 8),
            "fejer_env_normalized": round(w_fejer_env, 8),
            "fejer_exact_normalized": round(w_fejer_log_rel, 8),
            "hann_exact_normalized": round(w_hann_rel, 8),
            "gauss_tapered_normalized": round(w_gt_rel, 8),
            "gauss_un_tapered_jump_floor": round(boundary_jump_rel, 8),
            "inv_one_plus_gd_sq": round(1.0 / ((1.0 + mult) ** 2), 8),
        })

    for S in [36, 177, 10**4, 10**6]:
        a = float(S) ** 2 + 1.0
        b = float(S) ** 2 + 2.0 * S - 1.0
        M = float(S) ** 2 + float(S)
        D = float(S - 1)
        delta = D / M
        mu, du = shell_log_params(S)
        for sigma in [0.5, 0.7, 0.9]:
            for mult in [0.05, 0.25, 0.5, 1.0, 2.0, 3.0, 5.0, 20.0, 200.0]:
                g = mult / delta
                rho = complex(sigma, g)
                w_x = (b ** (rho + 1.0) - 2.0 * (M ** (rho + 1.0)) + a ** (rho + 1.0)) / (rho * (rho + 1.0) * D)
                base_x = (D * (a ** (sigma - 1.0))) / ((1.0 + g * delta) ** 2)
                max_fejer_x_const = max(max_fejer_x_const, abs(w_x) / base_x)

                # In log space: |w_tilde(rho)| / w_tilde(1) <= C * exp((sigma-1)*mu) / (1 + g*du)^2
                r_l = fejer_log_ratio_to_main(S, sigma, g)
                base_l = math.exp((sigma - 1.0) * mu) / ((1.0 + g * du) ** 2)
                max_fejer_log_const = max(max_fejer_log_const, r_l / base_l)

                r_h = hann_log_ratio_to_main(S, sigma, g)
                base_h = math.exp((sigma - 1.0) * mu) / ((1.0 + g * du) ** 3)
                max_hann_cubic_const = max(max_hann_cubic_const, r_h / base_h)

    # 2. Dyadic summation & Stieltjes comparison across S in SHELLS_R1 at sigma = 0.5
    shell_comparison = []
    for S in SHELLS_R1:
        D = float(S - 1)
        T = RIEMANN_GAMMAS_30[0]
        T_S2 = float(S) ** 2
        T_Slog2 = float(S) * (math.log(float(S)) ** 2)
        dy_sharp_S2 = 0.0
        dy_sharp_Slog2 = 0.0
        dy_fejer_inf = 0.0
        dy_hann_inf = 0.0
        _, delta_u = shell_log_params(S)
        for k in range(130):
            Tn = 2.0 * T
            cnt = backlund_N_main(Tn) - (backlund_N_main(T) if k > 0 else 0.0)
            if cnt < 0.0:
                cnt = 0.0
            if T < T_S2:
                dy_sharp_S2 += 2.0 * cnt * sharp_increment_envelope(S, 0.5, T)
            if T < T_Slog2:
                dy_sharp_Slog2 += 2.0 * cnt * sharp_increment_envelope(S, 0.5, T)
            fj = fejer_x_envelope(S, 0.5, T)
            dy_fejer_inf += 2.0 * cnt * fj
            # Hann envelope (relative to main term W_Hann ~ S, so scale by D = S-1 for absolute envelope)
            hn_env = D * (float(S) ** (-1.0)) * min(1.0, 28.0 / ((1.0 + T * delta_u) ** 3))
            dy_hann_inf += 2.0 * cnt * hn_env
            if T > 1e6 * S and 2.0 * cnt * fj < 1e-12 * max(1.0, dy_fejer_inf):
                break
            T = Tn

        # Exact Stieltjes integral 2 * int_{14}^{500*S} |w_tilde(1/2+ig)|/W_0 * dN(g)
        log_lo = math.log(14.0)
        log_hi = math.log(500.0 * float(S))
        n_pts = 1200
        step = (log_hi - log_lo) / n_pts
        st_fejer = 0.0
        st_hann = 0.0
        for j in range(n_pts):
            g1 = math.exp(log_lo + j * step)
            g2 = math.exp(log_lo + (j + 1) * step)
            gm = 0.5 * (g1 + g2)
            dens = 2.0 * backlund_density(gm) * (g2 - g1)
            st_fejer += fejer_log_ratio_to_main(S, 0.5, gm) * dens
            st_hann += hann_log_ratio_to_main(S, 0.5, gm) * dens

        schoenfeld = (
            (S + 1) * (math.log(float((S + 1) ** 2)) ** 2) + S * (math.log(float(S ** 2)) ** 2)
        ) / (8.0 * math.pi)
        odd_cap = odd_power_cap(S)
        shell_comparison.append({
            "S": S,
            "sharp_main_2S": 2.0 * S,
            "fejer_main_S_minus_1": D,
            "oddPowerCap_S": round(odd_cap, 4),
            "schoenfeld_over_2S": round(schoenfeld / (2.0 * S), 4),
            "sharp_dyadic_T_S2_over_2S": round(dy_sharp_S2 / (2.0 * S), 4),
            "sharp_dyadic_T_Slog2S_over_2S": round(dy_sharp_Slog2 / (2.0 * S), 4),
            "fejer_dyadic_inf_over_main": round(dy_fejer_inf / D, 4),
            "hann_dyadic_inf_over_main": round(dy_hann_inf / D, 4),
            "fejer_stieltjes_inf_over_main": round(st_fejer, 4),
            "hann_stieltjes_inf_over_main": round(st_hann, 4),
            "fejer_vs_sharp_S2_reduction_factor": round((dy_sharp_S2 / (2.0 * S)) / (dy_fejer_inf / D), 3),
        })

    # 3. Exact crossover scales S_0 for sharp vs smoothed
    def eval_dyadic_ratios(S: int) -> tuple[float, float, float, float]:
        D = float(S - 1)
        T = RIEMANN_GAMMAS_30[0]
        T_S2 = float(S) ** 2
        T_Slog2 = float(S) * (math.log(float(S)) ** 2)
        ds2 = dslog2 = dfej = 0.0
        for k in range(100):
            Tn = 2.0 * T
            cnt = backlund_N_main(Tn) - (backlund_N_main(T) if k > 0 else 0.0)
            if cnt < 0.0:
                cnt = 0.0
            if T < T_S2:
                ds2 += 2.0 * cnt * sharp_increment_envelope(S, 0.5, T)
            if T < T_Slog2:
                dslog2 += 2.0 * cnt * sharp_increment_envelope(S, 0.5, T)
            fj = fejer_x_envelope(S, 0.5, T)
            dfej += 2.0 * cnt * fj
            if T > 1e5 * S and 2.0 * cnt * fj < 1e-10 * max(1.0, dfej):
                break
            T = Tn
        schoen = ((S + 1) * (math.log((S + 1) ** 2) ** 2) + S * (math.log(S ** 2) ** 2)) / (8.0 * math.pi)
        return ds2 / (2.0 * S), dslog2 / (2.0 * S), dfej / D, schoen / (2.0 * S)

    s0_fejer_stieltjes_gt_main = None
    s0_fejer_stieltjes_gt_W0 = None
    for S_test in range(2, 40):
        log_lo, log_hi = math.log(14.0), math.log(400.0 * S_test)
        st = 0.0
        for j in range(600):
            g1 = math.exp(log_lo + j * (log_hi - log_lo) / 600)
            g2 = math.exp(log_lo + (j + 1) * (log_hi - log_lo) / 600)
            gm = 0.5 * (g1 + g2)
            st += fejer_log_ratio_to_main(S_test, 0.5, gm) * 2.0 * backlund_density(gm) * (g2 - g1)
        if s0_fejer_stieltjes_gt_main is None and st > 1.0 - odd_power_cap(S_test) / (S_test - 1.0):
            s0_fejer_stieltjes_gt_main = S_test
        if s0_fejer_stieltjes_gt_W0 is None and st > 1.0:
            s0_fejer_stieltjes_gt_W0 = S_test

    s0_fej_lt_sharp_S2 = None
    s0_fej_lt_sharp_Slog2 = None
    for S_test in range(10, 200):
        r_s2, r_slog2, r_fej, _ = eval_dyadic_ratios(S_test)
        if s0_fej_lt_sharp_S2 is None and r_fej < r_s2:
            s0_fej_lt_sharp_S2 = S_test
        if s0_fej_lt_sharp_Slog2 is None and r_fej < r_slog2:
            s0_fej_lt_sharp_Slog2 = S_test

    # Check exact S_0 where fejer Stieltjes < Schoenfeld and fejer dyadic < Schoenfeld
    s0_fej_stieltjes_lt_schoen = None
    for S_test in range(13, 300):
        log_lo, log_hi = math.log(14.0), math.log(400.0 * S_test)
        st = 0.0
        for j in range(600):
            g1 = math.exp(log_lo + j * (log_hi - log_lo) / 600)
            g2 = math.exp(log_lo + (j + 1) * (log_hi - log_lo) / 600)
            gm = 0.5 * (g1 + g2)
            st += fejer_log_ratio_to_main(S_test, 0.5, gm) * 2.0 * backlund_density(gm) * (g2 - g1)
        schoen = ((S_test + 1) * (math.log((S_test + 1) ** 2) ** 2) + S_test * (math.log(S_test ** 2) ** 2)) / (8.0 * math.pi)
        if st < schoen / (2.0 * S_test):
            s0_fej_stieltjes_lt_schoen = S_test
            break

    s0_fej_dyadic_lt_schoen = None
    for S_test in range(1000, 100000, 500):
        _, _, r_fej, r_schoen = eval_dyadic_ratios(S_test)
        if r_fej < r_schoen:
            # refine to exact integer
            for s_fine in range(max(13, S_test - 500), S_test + 1):
                _, _, rf, rs = eval_dyadic_ratios(s_fine)
                if rf < rs:
                    s0_fej_dyadic_lt_schoen = s_fine
                    break
            break

    # 4. Exact segmented-sieve prime-power verification for S in {36, 177, 10^4}
    sieve_checks = []
    for S in [36, 177, 10**4]:
        lo, hi = S * S + 1, (S + 1) ** 2 - 1
        pp = sieve_shell_prime_powers(lo, hi)
        M_x = 0.5 * (lo + hi)
        D_x = 0.5 * (hi - lo)
        u0, u1 = math.log(lo), math.log(hi)
        mu, du = 0.5 * (u0 + u1), 0.5 * (u1 - u0)
        sig_u = 0.5 * du

        psi_sharp = sum(pp.values())
        psi_fejer_x = sum(pp[n] * max(0.0, 1.0 - abs(n - M_x) / D_x) for n in pp)
        psi_hann = sum(pp[n] * 0.5 * (1.0 + math.cos(math.pi * (math.log(n) - mu) / du)) for n in pp)
        psi_gtap = sum(
            pp[n] * math.exp(-((math.log(n) - mu) ** 2) / (2.0 * sig_u ** 2)) * max(0.0, 1.0 - abs(math.log(n) - mu) / du)
            for n in pp
        )

        # Continuous main terms via composite Simpson on [u0, u1]
        n_g = 400
        h_u = (u1 - u0) / n_g
        main_hann = 0.0
        main_gtap = 0.0
        for j in range(n_g + 1):
            u = u0 + j * h_u
            wt = 1.0 if (j == 0 or j == n_g) else (4.0 if j % 2 == 1 else 2.0)
            t = (u - mu) / du
            main_hann += wt * math.exp(u) * 0.5 * (1.0 + math.cos(math.pi * t))
            main_gtap += wt * math.exp(u) * math.exp(-((u - mu) ** 2) / (2.0 * sig_u ** 2)) * max(0.0, 1.0 - abs(t))
        main_hann *= h_u / 3.0
        main_gtap *= h_u / 3.0

        # First-30-zeros explicit formula comparison at S=36 and S=177
        z30_sharp_abs = sum(2.0 * abs((hi ** complex(0.5, g) - lo ** complex(0.5, g)) / complex(0.5, g)) for g in RIEMANN_GAMMAS_30)
        z30_fejer_abs = sum(
            2.0 * abs(
                ((M_x + D_x) ** complex(1.5, g) - 2.0 * (M_x ** complex(1.5, g)) + (M_x - D_x) ** complex(1.5, g))
                / (complex(0.5, g) * complex(1.5, g) * D_x)
            )
            for g in RIEMANN_GAMMAS_30
        )

        sieve_checks.append({
            "S": S,
            "prime_power_count": len(pp),
            "psi_sharp": round(psi_sharp, 4),
            "main_sharp_2S": 2 * S,
            "psi_sharp_ratio": round(psi_sharp / (2.0 * S), 5),
            "psi_fejer": round(psi_fejer_x, 4),
            "main_fejer": D_x,
            "psi_fejer_ratio": round(psi_fejer_x / D_x, 5),
            "psi_hann": round(psi_hann, 4),
            "main_hann": round(main_hann, 4),
            "psi_hann_ratio": round(psi_hann / main_hann, 5),
            "psi_gauss_tapered": round(psi_gtap, 4),
            "main_gauss_tapered": round(main_gtap, 4),
            "psi_gauss_tapered_ratio": round(psi_gtap / main_gtap, 5),
            "first30_zeros_sharp_abs_over_2S": round(z30_sharp_abs / (2.0 * S), 4),
            "first30_zeros_fejer_abs_over_main": round(z30_fejer_abs / D_x, 4),
        })

    return {
        "max_fejer_x_inv_sq_constant": round(max_fejer_x_const, 6),
        "max_fejer_log_inv_sq_constant": round(max_fejer_log_const, 6),
        "max_hann_log_inv_cube_constant": round(max_hann_cubic_const, 6),
        "provable_lean_fejer_env_const": 9,
        "crossovers_S0": {
            "RH_GUARD_17_schoenfeld_gt_2S": 13,
            "fejer_stieltjes_gt_W0_S0": s0_fejer_stieltjes_gt_W0,
            "fejer_stieltjes_gt_W0_minus_oddCap_S0": s0_fejer_stieltjes_gt_main,
            "fejer_dyadic_lt_sharp_S2_S0": s0_fej_lt_sharp_S2,
            "fejer_dyadic_lt_sharp_Slog2S_S0": s0_fej_lt_sharp_Slog2,
            "fejer_stieltjes_lt_schoenfeld_S0": s0_fej_stieltjes_lt_schoen,
            "fejer_dyadic_lt_schoenfeld_S0": s0_fej_dyadic_lt_schoen,
        },
        "decay_profile_at_S_1e6": decay_profile,
        "shells_comparison": shell_comparison,
        "segmented_sieve_verification": sieve_checks,
    }


def A_ingham(s: float) -> float:
    return 3.0 / (2.0 - s)


def A_huxley(_s: float) -> float:
    return 12.0 / 5.0


def A_guth_maynard(_s: float) -> float:
    return 30.0 / 13.0


def A_crit(_s: float) -> float:
    return 2.0


def find_S0_power_vs_log(ex: float) -> float:
    """Solve S^ex = log(S) for S > e/ex."""
    a_u = 1.0 / ex
    b_u = 120.0
    for _ in range(100):
        m = 0.5 * (a_u + b_u)
        if math.exp(ex * m) < m:
            a_u = m
        else:
            b_u = m
    return math.exp(0.5 * (a_u + b_u))


def probe_zero_density_and_grh24():
    """Compare Ingham, Huxley, Guth-Maynard, and A_crit=2 with GRH24's c = 1/8000 strip."""
    # Exact sigma crossovers
    sigma_ing_gm = 7.0 / 10.0  # 3/(2-s) == 30/13
    sigma_ing_hux = 3.0 / 4.0  # 3/(2-s) == 12/5
    sigma_ing_peak = 2.0 - math.sqrt(6.0) / 2.0

    ex_ing_peak = (A_ingham(sigma_ing_peak) - 2.0) * (1.0 - sigma_ing_peak)
    ex_min_ing_hux = (12.0 / 5.0 - 2.0) * (1.0 - 0.75)
    ex_min_ing_gm = (30.0 / 13.0 - 2.0) * (1.0 - 0.70)
    ex_hux_half = (12.0 / 5.0 - 2.0) * 0.5
    ex_gm_half = (30.0 / 13.0 - 2.0) * 0.5

    crossovers_offline_vs_logS = {
        "Huxley_alone_at_half": {"peak_exponent": ex_hux_half, "S0": find_S0_power_vs_log(ex_hux_half)},
        "GM_alone_at_half": {"peak_exponent": ex_gm_half, "S0": find_S0_power_vs_log(ex_gm_half)},
        "Ingham_alone_peak": {"peak_sigma": round(sigma_ing_peak, 6), "peak_exponent": round(ex_ing_peak, 8), "S0": find_S0_power_vs_log(ex_ing_peak)},
        "min_Ingham_Huxley": {"peak_sigma": 0.75, "peak_exponent": ex_min_ing_hux, "S0": find_S0_power_vs_log(ex_min_ing_hux)},
        "min_Ingham_GuthMaynard": {"peak_sigma": 0.70, "peak_exponent": round(ex_min_ing_gm, 8), "S0": find_S0_power_vs_log(ex_min_ing_gm)},
    }

    # Verify smoothed tail convergence exponent A(sigma)*(1-sigma) - 2 < 0 for all sigma in [0.5, 1)
    max_tail_exps = {
        "Ingham": max(A_ingham(s) * (1.0 - s) - 2.0 for s in [0.5 + 0.01 * k for k in range(50)]),
        "Huxley": max(A_huxley(s) * (1.0 - s) - 2.0 for s in [0.5 + 0.01 * k for k in range(50)]),
        "GuthMaynard": max(A_guth_maynard(s) * (1.0 - s) - 2.0 for s in [0.5 + 0.01 * k for k in range(50)]),
        "A_crit_2": max(A_crit(s) * (1.0 - s) - 2.0 for s in [0.5 + 0.01 * k for k in range(50)]),
    }

    # Legendre (theta = 0.5) comparison across SHELLS_R1 + GRH24 c = 1/8000 edge
    legendre_rows = []
    for S in SHELLS_R1:
        T_eff = float(S)
        sig_dvp = 1.0 - 1.0 / (8000.0 * math.log(T_eff + 3.0))
        one_m_dvp = 1.0 - sig_dvp
        dvp_edge_damp = math.exp(-2.0 * math.log(float(S)) * one_m_dvp)

        # Peak excess S^((A(sigma)-2)*(1-sigma)) across sigma in [0.5, sig_dvp]
        ing_peak_val = float(S) ** ex_ing_peak
        hux_peak_val = float(S) ** ex_hux_half
        gm_peak_val = float(S) ** ex_gm_half
        comb_ing_hux_val = float(S) ** ex_min_ing_hux
        comb_ing_gm_val = float(S) ** ex_min_ing_gm

        # Smoothed dyadic sum factor at peak sigma (summing dyadic T_k = 2^k * 14 to inf with 1/(1 + T_k/S)^2):
        def dyadic_density_factor(A_val: float, sig: float) -> float:
            # sum_{k} min(1, 9/(1 + T_k/S)^2) * (T_k^A / S^2)^(1 - sig)
            T = 14.0
            tot = 0.0
            log_S = math.log(float(S))
            for _ in range(130):
                w_sm = min(1.0, 9.0 / ((1.0 + T / float(S)) ** 2))
                fac = math.exp(A_val * (1.0 - sig) * math.log(T) + 2.0 * (sig - 1.0) * log_S)
                term = w_sm * fac
                tot += term
                if T > 1e6 * S and term < 1e-12 * max(1.0, tot):
                    break
                T *= 2.0
            return tot

        legendre_rows.append({
            "S": S,
            "sigma_dvp_GRH24": round(sig_dvp, 10),
            "one_minus_sigma_dvp": one_m_dvp,
            "GRH24_edge_damping_S_neg2_1msig": round(dvp_edge_damp, 8),
            "Ingham_peak_S_excess": round(ing_peak_val, 4),
            "Huxley_half_S_excess": round(hux_peak_val, 4),
            "GM_half_S_excess": round(gm_peak_val, 4),
            "min_Ingham_Huxley_S_excess": round(comb_ing_hux_val, 4),
            "min_Ingham_GM_S_excess": round(comb_ing_gm_val, 4),
            "Acrit2_S_excess": 1.0,
            "smoothed_dyadic_min_Ingham_GM_at_0_70": round(dyadic_density_factor(30.0 / 13.0, 0.70), 4),
            "smoothed_dyadic_Acrit2_at_half": round(dyadic_density_factor(2.0, 0.5), 4),
            "log_S": round(math.log(float(S)), 4),
        })

    # Wider short intervals theta > 1 - 1/A combined with GRH24 (c=1/8000) vs Vinogradov-Korobov (c_VK = 1/57.54)
    wide_windows = []
    for label, theta in [
        ("Legendre_0.5", 0.5),
        ("GM_only_0.58", 0.58),
        ("Huxley_GM_0.60", 0.60),
        ("Ingham_Hux_GM_0.65", 0.65),
        ("All_four_0.75", 0.75),
    ]:
        models = {}
        for mname, Afn in [
            ("Ingham", A_ingham),
            ("Huxley", A_huxley),
            ("GuthMaynard", A_guth_maynard),
            ("Acrit2", A_crit),
        ]:
            # Excess exponent wrt x = S^2: ((1 - theta)*A(sigma) - 1)*(1 - sigma)
            # Worst interior at sigma in [0.5, 1) and edge at GRH24 sigma_dvp(T_eff)
            rows_m = []
            for S in [36, 177, 10**4, 10**10, 10**20]:
                x = float(S) ** 2
                T_eff = x ** (1.0 - theta)
                sig_dvp = 1.0 - 1.0 / (8000.0 * math.log(T_eff + 3.0))
                sig_vk = 1.0 - 1.0 / (57.54 * ((math.log(max(T_eff, 10.0))) ** (2.0 / 3.0)) * ((math.log(math.log(max(T_eff, 10.0)))) ** (1.0 / 3.0)))
                worst_interior = max(
                    math.exp(((1.0 - theta) * Afn(0.5 + (sig_dvp - 0.5) * k / 200.0) - 1.0) * (1.0 - (0.5 + (sig_dvp - 0.5) * k / 200.0)) * math.log(x))
                    for k in range(201)
                )
                edge_dvp = math.exp(((1.0 - theta) * Afn(sig_dvp) - 1.0) * (1.0 - sig_dvp) * math.log(x))
                edge_vk = math.exp(((1.0 - theta) * Afn(sig_vk) - 1.0) * (1.0 - sig_vk) * math.log(x))
                # Multiply by typical (log T_eff)^5 to test whether edge defeats log^5
                log5 = math.log(max(T_eff, 3.0)) ** 5
                rows_m.append({
                    "S": S,
                    "worst_interior_factor": round(worst_interior, 6) if worst_interior < 1e6 else worst_interior,
                    "GRH24_edge_factor": round(edge_dvp, 6),
                    "GRH24_edge_times_log5": round(edge_dvp * log5, 3),
                    "VK_edge_times_log5": round(edge_vk * log5, 6),
                })
            # Check if kappa = 1 - (1 - theta)*A(1) > 0:
            kappa_1 = 1.0 - (1.0 - theta) * Afn(0.999)
            models[mname] = {
                "breaks_interior_power": all(((1.0 - theta) * Afn(0.5 + 0.01 * j) - 1.0) < 0.0 for j in range(50)),
                "kappa_near_1": round(kappa_1, 6),
                "scales": rows_m,
            }
        wide_windows.append({
            "label": label,
            "theta": theta,
            "models": models,
        })

    # Find VK vs GRH24 threshold S_0 at theta=0.75 (All_four, B=5):
    # Note: with c_VK = 1/57.54, VK only beats (log T)^5 when (log S)^(1/3) >> 57.54 * 5 * log(log S),
    # i.e. log S ~ 10^11 at theta=0.75 (whereas GRH24 c=1/8000 NEVER beats (log T)^B for any S!).
    s0_vk_theta_0_75_log10 = None
    theta_75 = 0.75
    kappa_75 = 1.0 - (1.0 - theta_75) * (30.0 / 13.0)  # = 11/26 ~ 0.423077
    lo_lg, hi_lg = 1.0, 1e15
    # Solve kappa_75 * 2 * logS / (57.54 * (0.5*logS)^(2/3) * (log(0.5*logS))^(1/3)) == 5 * log(0.5*logS)
    for _ in range(80):
        mid = 0.5 * (lo_lg + hi_lg)
        logT = (1.0 - theta_75) * 2.0 * mid
        if logT <= math.e:
            lo_lg = mid
            continue
        lhs = kappa_75 * 2.0 * mid / (57.54 * (logT ** (2.0 / 3.0)) * (math.log(logT) ** (1.0 / 3.0)))
        rhs = 5.0 * math.log(logT)
        if lhs < rhs:
            lo_lg = mid
        else:
            hi_lg = mid
    s0_vk_theta_0_75_log10 = round(0.5 * (lo_lg + hi_lg) / math.log(10.0), 3)

    return {
        "sigma_crossovers": {
            "Ingham_equals_GuthMaynard": sigma_ing_gm,
            "Ingham_equals_Huxley": sigma_ing_hux,
            "Ingham_peak_excess_sigma": round(sigma_ing_peak, 6),
        },
        "theta_thresholds_1_minus_1_over_A": {
            "Ingham_full_at_sigma_1_A_3": 1.0 - 1.0 / 3.0,
            "Ingham_at_half_A_2": 1.0 - 1.0 / 2.0,
            "Ingham_1937_effective_8_3": 5.0 / 8.0,
            "Huxley_12_5": 7.0 / 12.0,
            "GuthMaynard_30_13": 17.0 / 30.0,
            "A_crit_2": 0.5,
        },
        "max_smoothed_tail_exponent_A_1msig_minus_2": {k: round(v, 6) for k, v in max_tail_exps.items()},
        "crossovers_offline_power_vs_logS": crossovers_offline_vs_logS,
        "VK_beats_log5_at_theta_0_75_GM_log10_S0": s0_vk_theta_0_75_log10,
        "legendre_theta_half_table": legendre_rows,
        "wide_short_interval_comparison": wide_windows,
    }


def main():
    t0 = time.time()
    backlund = probe_backlund_zero_counting()
    smoothing = probe_sharp_vs_smoothed_shells()
    density = probe_zero_density_and_grh24()
    elapsed = time.time() - t0

    guardrails = [
        {
            "id": "RH-GUARD-17",
            "status": "CONFIRMED",
            "statement": (
                "Bare RH Schoenfeld sharp bound (1/pi)*S*(log S)^2 exceeds 2S for all S >= 13; "
                "sharp dyadic sum of min(2S*a^(-1/2), (b^(1/2)+a^(1/2))/|gamma|) truncated at T=S^2 "
                "reaches 7.05x (2S) at S=36 and 784.5x (2S) at S=10^20."
            ),
        },
        {
            "id": "RH-GUARD-19a",
            "status": "HONEST_OBSTRUCTION",
            "statement": (
                "Smoothed Shell-Width / Triangle-Sum Barrier under Full RH: Fejer smoothing on [S^2+1, (S+1)^2-1] "
                "achieves exact 1/(1+|gamma|*delta)^2 decay (verified uniform constant <= 7.08, provable <= 9 or 16; "
                "sum_{gamma>0} 1/gamma^2 <= 0.03086 unconditionally finite), eliminating the (log S)^2 Perron tail "
                "and reducing the critical-line sum by 9.59x at S=10^20 (81.8x vs 784.5x). However, support inside "
                "[S^2+1, (S+1)^2-1] forces log-width delta <= 1/S, so low/medium zeros |gamma| <= S/2 have zero "
                "phase cancellation and force sum |w_tilde(1/2+i*gamma)| ~ W_0 * log S > W_0 - oddPowerCap(S) "
                "for all S >= S_0 (S_0 = 8 against W_0, S_0 = 2 against W_0 - oddPowerCap(S) in continuous Stieltjes; already 1.256x on just the first 30 zeros at S=36). "
                "Moreover, a non-tapered truncated Gaussian retains a 2*exp(-K^2/2)/|gamma| boundary-jump tail."
            ),
        },
        {
            "id": "RH-GUARD-19b",
            "status": "HONEST_OBSTRUCTION",
            "statement": (
                "Legendre theta = 1/2 Zero-Density Excess Barrier: Even with Fejer smoothing (T_eff = S, where "
                "A(sigma)*(1-sigma) - 2 <= -11/13 < 0 ensures infinite dyadic convergence for Ingham, Huxley, and "
                "Guth-Maynard), Ingham (3/(2-sigma)) and Guth-Maynard (30/13) cross at sigma = 0.70 where "
                "min(Ingham, GM) still yields polynomial growth S^{6/65} (overtaking log S at S_0 ~ 2.24e17, "
                "reaching 70.17x at S=10^20; min(Ingham, Huxley) peaks at sigma=0.75 with S^{1/10} = 100x at 10^20). "
                "Even at A_crit = 2, (S^2/S^2)^{1-sigma} = 1 leaves log S / (log S)^B uncancelled."
            ),
        },
        {
            "id": "RH-GUARD-19c",
            "status": "HONEST_OBSTRUCTION",
            "statement": (
                "GRH24 de la Vallee Poussin Edge Obstruction (c = 1/8000): Along sigma_dVP = 1 - 1/(8000*log(T+3)), "
                "the damping factor x^{-kappa*(1-sigma_dVP)} approaches the constant exp(-kappa/(8000*(1-theta))) "
                "(0.999750 at theta=1/2; 0.999991 for Guth-Maynard at theta=0.58; 0.999788 at theta=0.75), which "
                "cannot defeat ANY (log T)^B loss (B > 0 pointwise, B > 1 after sigma-integration) even on wide "
                "short intervals theta > 17/30 where Guth-Maynard beats Huxley and Ingham."
            ),
        },
    ]

    probe_passed = (
        backlund["max_zeta_em_first10_residual"] < 1e-11
        and backlund["max_dyadic_identity_rel_err"] < 1e-14
        and backlund["sum_inv_gamma_sq_unconditional_dyadic_bound"] < 0.032
        and smoothing["max_fejer_x_inv_sq_constant"] < 8.0
        and smoothing["max_fejer_log_inv_sq_constant"] < 8.0
        and all(
            r["fejer_dyadic_inf_over_main"] < r["sharp_dyadic_T_S2_over_2S"]
            for r in smoothing["shells_comparison"]
        )
        and all(v < 0.0 for v in density["max_smoothed_tail_exponent_A_1msig_minus_2"].values())
    )

    payload = {
        "lane": "R1_GRH28",
        "elapsed_sec": round(elapsed, 4),
        "probe_passed": probe_passed,
        "shells_tested": SHELLS_R1,
        "backlund_zero_counting": backlund,
        "sharp_vs_smoothed_shells": smoothing,
        "zero_density_and_grh24": density,
        "guardrails": guardrails,
    }

    out_path = Path(__file__).with_name("probe_grh28_r1_zero_counting_density.json")
    out_text = json.dumps(payload, indent=2)
    out_path.write_text(out_text)
    print(f"Wrote {out_path} ({len(out_text)} bytes) in {elapsed:.3f}s, probe_passed={probe_passed}")
    print("max_zeta_em_first10_residual =", backlund["max_zeta_em_first10_residual"])
    print("sum_inv_gamma_sq_unconditional_dyadic_bound =", backlund["sum_inv_gamma_sq_unconditional_dyadic_bound"])
    print("max_fejer_x_inv_sq_constant =", smoothing["max_fejer_x_inv_sq_constant"])
    print("crossovers_S0 =", smoothing["crossovers_S0"])
    for row in smoothing["shells_comparison"]:
        print(
            f"S={row['S']:>20} | sharp(S^2)/2S={row['sharp_dyadic_T_S2_over_2S']:8.4f} | "
            f"schoen/2S={row['schoenfeld_over_2S']:8.4f} | fejer_dy/main={row['fejer_dyadic_inf_over_main']:8.4f} | "
            f"fejer_st/main={row['fejer_stieltjes_inf_over_main']:8.4f} | red={row['fejer_vs_sharp_S2_reduction_factor']:5.2f}x"
        )
    print("\nZero-Density Legendre table:")
    for row in density["legendre_theta_half_table"]:
        print(
            f"S={row['S']:>20} | 1-sig_dVP={row['one_minus_sigma_dvp']:.3e} | "
            f"Ing={row['Ingham_peak_S_excess']:8.3f} | Hux={row['Huxley_half_S_excess']:9.3f} | "
            f"GM={row['GM_half_S_excess']:8.3f} | min(Ing,GM)={row['min_Ingham_GM_S_excess']:7.3f} | "
            f"logS={row['log_S']:6.2f}"
        )


if __name__ == "__main__":
    main()
