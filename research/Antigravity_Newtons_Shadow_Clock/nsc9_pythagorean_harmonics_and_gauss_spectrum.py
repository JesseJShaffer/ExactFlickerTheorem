#!/usr/bin/env python3
"""
Track NSC-9: Pythagorean Harmonics, Musical-Proportion Means (A, G, H, C),
Quadratic Gauss-Sum Spectrum & Factorial-Harmonic Energy Audit (Goldbach vs. Legendre).

Investigates ALL FOUR rigorous mathematical connections of Pythagorean Harmonics:
  1. Exact Pythagorean Musical Proportion (Arithmetic A, Geometric G, Harmonic H, Contraharmonic C)
     on every Goldbach pair a + b = 2M = E (r = (b - a)/2):
       A = M,  G = sqrt(a*b),  H = 2ab/(a+b) = M - r^2/M,  C = (a^2+b^2)/(a+b) = M + r^2/M,
       A * H = G^2 = a*b,   H^2 + (b - a)^2 = C^2,
       (M*H,  M*(b-a),  M*C) == (a*b,  12*(P(b) - P(a)),  12*(P(a) + P(b)) + 1)!
  2. Exact Harmonic DFT Energy Concentration of Goldbach W(E) vs. Bipartite L_bip(E):
     On L = 720 = 6! consecutive even targets (E = 722 .. 2160 and E = 40322 .. 41760),
     measures exact Parseval AC energy fraction inside:
       - Pythagorean 3-smooth harmonics (q | 2^a 3^b, i.e., octave & fifth ratios!)
       - Just-Intonation 5-smooth harmonics (q | 5! = 120, q | 6! = 720, q | 30^2 = 900)
       - 7-smooth harmonics (q | 7! = 5040)
       - Remaining higher-prime harmonics!
  3. Exact Quadratic Legendre Shell Harmonic DFT Spectrum (L = 720 consecutive shells S = 10,000..10,719):
     Measures the exact Parseval AC energy fraction of pi(I_S), |T_z(S)|, S_1(S), |E_bip(S)|,
     and raw quadratic sawtooths eps_p(S) = A_p(S) - 2S/p across 3-smooth, 5-smooth (q | 720),
     and higher-prime frequencies — directly comparing linear-clock harmonic concentration (Goldbach)
     against quadratic-clock Gauss-sum spectrum (Legendre)!
  4. Exact Quadratic Gauss-Sum Amplitude & Pythagorean Prime Parity Law:
     Verifies |G(k, p)| = sqrt(p) for all 1 <= k < p, and G(1, p) pure REAL for Pythagorean primes
     p == 1 (mod 4) (p = x^2 + y^2) vs. pure IMAGINARY for inert primes p == 3 (mod 4), plus
     exact periodic sawtooth spectrum of eps_p(S) for p = 3, 5, 7, 11, 13!
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np


def sieve(n: int) -> np.ndarray:
    a = np.ones(n + 1, dtype=bool)
    a[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if a[p]:
            a[p * p :: p] = False
    return a


def icbrt(n: int) -> int:
    c = int(round(n ** (1.0 / 3.0)))
    while (c + 1) ** 3 <= n:
        c += 1
    while c ** 3 > n:
        c -= 1
    return c


def is_smooth(n: int, B: int) -> bool:
    if n <= 1:
        return True
    for p in (2, 3, 5, 7, 11, 13):
        if p > B:
            break
        while n % p == 0:
            n //= p
    return n == 1


def verify_pythagorean_harmonic_means(all_primes: list[int]) -> dict:
    """Exact rational (Fraction) verification of A, G, H, C musical proportion & Pentagonal triangle."""
    ps = [p for p in all_primes if 5 <= p <= 200]
    checks = 0
    for i, a in enumerate(ps):
        for b in ps[i + 1 :]:
            M = Fraction(a + b, 2)
            r = Fraction(b - a, 2)
            g = Fraction(b - a, 1)
            H_mean = Fraction(2 * a * b, a + b)
            C_mean = Fraction(a * a + b * b, a + b)
            assert M * H_mean == a * b  # A * H = G^2 = a*b
            assert H_mean * H_mean + g * g == C_mean * C_mean  # Exact Pythagorean right triangle!
            assert M - H_mean == (r * r) / M
            assert C_mean - M == (r * r) / M
            Pa = (a * a - 1) // 24
            Pb = (b * b - 1) // 24
            assert M * H_mean == a * b
            assert M * g == 12 * (Pb - Pa)
            assert M * C_mean == 12 * (Pa + Pb) + 1
            checks += 1
    return {"exact_rational_AHC_pentagonal_checks": checks, "all_100pct_exact": True}


def euler_phi(n: int) -> int:
    res = n
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            while x % d == 0:
                x //= d
            res -= res // d
        d += 1
    if x > 1:
        res -= res // x
    return res


def harmonic_band_breakdown(signal: np.ndarray) -> dict:
    """Exact Parseval AC energy breakdown by reduced denominator q = L / gcd(L, k) of frequency k/L."""
    L = len(signal)
    x = signal.astype(np.float64) - float(np.mean(signal))
    fft = np.fft.rfft(x)
    # Full two-sided energy: for k = 1 .. L//2-1 weight 2, for k = L//2 (even L) weight 1
    total_ac = 0.0
    by_smooth = {"3_smooth_pythagorean": 0.0, "5_smooth_just_intonation": 0.0, "7_smooth": 0.0, "other_higher": 0.0}
    low_q15 = 0.0
    low_q30 = 0.0
    by_denom = {}
    for k in range(1, len(fft)):
        w = 1.0 if (L % 2 == 0 and k == L // 2) else 2.0
        e = w * float(abs(fft[k]) ** 2) / (L * L)
        total_ac += e
        q = L // math.gcd(L, k)
        by_denom[q] = by_denom.get(q, 0.0) + e
        if q <= 15:
            low_q15 += e
        if q <= 30:
            low_q30 += e
        if is_smooth(q, 3):
            by_smooth["3_smooth_pythagorean"] += e
        if is_smooth(q, 5):
            by_smooth["5_smooth_just_intonation"] += e
        if is_smooth(q, 7):
            by_smooth["7_smooth"] += e
        else:
            by_smooth["other_higher"] += e

    # White-noise expected fraction of bins (out of L - 1 AC bins) in each band
    wn_q15 = sum(euler_phi(q) for q in by_denom if q <= 15) / (L - 1)
    wn_q30 = sum(euler_phi(q) for q in by_denom if q <= 30) / (L - 1)
    wn_5sm = sum(euler_phi(q) for q in by_denom if is_smooth(q, 5)) / (L - 1)

    top_denoms = sorted(by_denom.items(), key=lambda kv: -kv[1])[:10]
    pct = lambda v: round(100.0 * v / total_ac, 2) if total_ac > 0 else 0.0
    return {
        "L": L,
        "total_ac_var": round(total_ac, 3),
        "pct_low_order_q_le_15": pct(low_q15),
        "white_noise_pct_q_le_15": round(100.0 * wn_q15, 2),
        "pct_low_order_q_le_30": pct(low_q30),
        "white_noise_pct_q_le_30": round(100.0 * wn_q30, 2),
        "pct_3_smooth_pythagorean": pct(by_smooth["3_smooth_pythagorean"]),
        "pct_5_smooth_just_intonation": pct(by_smooth["5_smooth_just_intonation"]),
        "white_noise_pct_5_smooth": round(100.0 * wn_5sm, 2),
        "pct_7_smooth": pct(by_smooth["7_smooth"]),
        "pct_higher_primes": pct(by_smooth["other_higher"]),
        "top_10_denominators": [(q, pct(v)) for q, v in top_denoms],
    }


def goldbach_harmonic_spectrum(H_anchor: int, L: int, p_mask: np.ndarray, all_primes: list[int]) -> dict:
    """Compute W(E) and fourth-root Bipartite L_bip(E) on L consecutive even targets E = H+2 .. H+2L."""
    # Fixed lower bank B = odd primes in [H/10, H/2]
    B_lo = max(3, H_anchor // 10)
    B_hi = H_anchor // 2
    F = np.flatnonzero(p_mask[B_lo : B_hi + 1]) + B_lo
    F = F[F % 2 == 1].astype(np.int64)
    E_max = H_anchor + 2 * L
    B_max = E_max - int(F[0])
    z = math.isqrt(math.isqrt(B_max))
    c = icbrt(B_max)
    sq = math.isqrt(B_max)

    rough = np.ones(B_max + 1, dtype=bool)
    rough[:2] = False
    for p in all_primes:
        if p > z:
            break
        rough[p * p :: p] = False
    nA = np.zeros(B_max + 1, dtype=np.int16)
    nB = np.zeros(B_max + 1, dtype=np.int16)
    for p in all_primes:
        if p <= z:
            continue
        if p > sq:
            break
        if p <= c:
            nA[p * p :: p] += 1
        else:
            nB[p * p :: p] += 1

    W_arr = np.empty(L, dtype=np.int64)
    bip_arr = np.empty(L, dtype=np.int64)
    for i in range(L):
        E = H_anchor + 2 * (i + 1)
        m = E - F
        W_arr[i] = int(np.count_nonzero(p_mask[m]))
        rm = m[rough[m]]
        a = nA[rm].astype(np.int64)
        b = nB[rm].astype(np.int64)
        bip_arr[i] = len(rm) - int((a + b).sum()) + int((a * b).sum())

    return {
        "H_anchor": H_anchor,
        "L": L,
        "bank_size": len(F),
        "W_spectrum": harmonic_band_breakdown(W_arr),
        "Bip_spectrum": harmonic_band_breakdown(bip_arr),
    }


def legendre_harmonic_spectrum(S0: int, L: int, all_primes: list[int]) -> dict:
    """Compute exact pi(I_S), |T_z(S)|, S_1(S), |E_bip(S)| and quadratic sawtooths eps_p(S) over L shells."""
    pi_arr = np.empty(L, dtype=np.int64)
    T_arr = np.empty(L, dtype=np.int64)
    S1_arr = np.empty(L, dtype=np.int64)
    bip_arr = np.empty(L, dtype=np.int64)
    # Also exact quadratic sawtooth eps_p(S) = A_p(S) - 2S/p for p = 3, 5, 7, 11, 13
    saw_ps = (3, 5, 7, 11, 13)
    saws = {p: np.empty(L, dtype=np.float64) for p in saw_ps}

    for idx in range(L):
        S = S0 + idx
        A = S * S + 1
        B = (S + 1) * (S + 1) - 1
        W = B - A + 1
        z = math.isqrt(S)
        c = icbrt(B)

        for p in saw_ps:
            ap = B // p - (A - 1) // p
            saws[p][idx] = ap - (2.0 * S) / p

        rough = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z:
                break
            rough[(-A) % p :: p] = False
        nA = np.zeros(W, dtype=np.int16)
        nB = np.zeros(W, dtype=np.int16)
        for p in all_primes:
            if p <= z:
                continue
            if p > S:
                break
            start = (-A) % p
            if p <= c:
                nA[start::p] += 1
            else:
                nB[start::p] += 1
        r_nA = nA[rough]
        r_nB = nB[rough]
        k = r_nA + r_nB
        T_arr[idx] = len(k)
        pi_arr[idx] = int(np.count_nonzero(k == 0))
        S1_arr[idx] = int(k.sum())
        bip_arr[idx] = int((r_nA.astype(np.int64) * r_nB.astype(np.int64)).sum())

    # Detrend linear drift (~ 2 / log S per shell) before DFT so pure periodic harmonic energy is isolated!
    t_idx = np.arange(L, dtype=np.float64)
    def detrend(arr):
        slope, intercept = np.polyfit(t_idx, arr.astype(np.float64), 1)
        return arr.astype(np.float64) - (slope * t_idx + intercept)

    # Also check exact period-p sawtooth amplitudes (energy at fundamental frequency 1/p..((p-1)/2)/p!)
    saw_summary = {}
    for p in saw_ps:
        # Exact cycle S = 0..p-1 of sawtooth eps_p(S) = ((S+1)^2 - 1)//p - (S^2)//p - 2S/p
        cyc = np.array([(((s + 1) ** 2 - 1) // p - (s * s) // p) - (2.0 * s) / p for s in range(p)], dtype=np.float64)
        # Note: exact periodic part over S mod p! Wait: 2S/p isn't periodic, so compute exact fractional part!
        # Let f_p(S) = A_p(S) - 2S/p = {S^2/p} - {(S+1)^2 - 1 / p} + (2S mod p? No: exact = ((S^2)%p - ((S+1)^2-1)%p)/p!)
        # Wait: A_p(S) = (B - B%p - (A-1 - (A-1)%p)) / p = (2S - (B%p - (A-1)%p)) / p!!
        # OH!! THAT'S EXACTLY PERIODIC MOD p!!
        cyc_exact = np.array([((s * s) % p - (((s + 1) ** 2 - 1) % p)) / p for s in range(p)], dtype=np.float64)
        assert np.allclose(saws[p][:p], np.array([cyc_exact[(S0 + i) % p] for i in range(p)]))
        dft_p = np.fft.fft(cyc_exact)
        mags = [round(float(abs(dft_p[k])), 4) for k in range(1, p)]
        saw_summary[str(p)] = {
            "exact_cycle_mean": round(float(cyc_exact.mean()), 6),
            "exact_cycle_var": round(float(np.var(cyc_exact)), 5),
            "dft_magnitudes_k1_to_p_minus_1": mags,
            "is_pythagorean_1mod4": (p % 4 == 1),
        }

    return {
        "S0": S0, "L": L,
        "pi_detrended_spectrum": harmonic_band_breakdown(detrend(pi_arr)),
        "T_z_detrended_spectrum": harmonic_band_breakdown(detrend(T_arr)),
        "S1_detrended_spectrum": harmonic_band_breakdown(detrend(S1_arr)),
        "bip_E_detrended_spectrum": harmonic_band_breakdown(detrend(bip_arr)),
        "exact_quadratic_sawtooth_cycles": saw_summary,
    }


def verify_gauss_sum_pythagorean_parity() -> list[dict]:
    """Verify exact |G(k, p)| = sqrt(p) and real/imaginary split for p == 1 vs 3 (mod 4)."""
    out = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        s = np.arange(p, dtype=np.float64)
        g1 = np.sum(np.exp(2j * math.pi * (s * s) / p))
        mags = [abs(np.sum(np.exp(2j * math.pi * k * (s * s) / p))) for k in range(1, p)]
        max_err = max(abs(m - math.sqrt(p)) for m in mags)
        assert max_err < 1e-10
        if p % 4 == 1:
            assert abs(g1.imag) < 1e-10 and g1.real > 0
        else:
            assert abs(g1.real) < 1e-10 and g1.imag > 0
        out.append({
            "p": p,
            "mod4": p % 4,
            "pythagorean_split": (p % 4 == 1),
            "G1_real": round(float(g1.real), 4),
            "G1_imag": round(float(g1.imag), 4),
            "max_amp_err_vs_sqrt_p": float(f"{max_err:.2e}"),
        })
    return out


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    p_mask = sieve(100000)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("=== Part 1: Exact Pythagorean Musical-Proportion (A, G, H, C) & Pentagonal Triangle ===", flush=True)
    ahc = verify_pythagorean_harmonic_means(all_primes)
    print(f"VERIFIED 100% EXACT: {ahc}", flush=True)

    print("\n=== Part 2: Goldbach Linear-Clock Harmonic Energy Spectrum (L = 720 = 6! and L = 2310 = 11#) ===", flush=True)
    gb720 = goldbach_harmonic_spectrum(720, 720, p_mask, all_primes)
    gb8f_720 = goldbach_harmonic_spectrum(40320, 720, p_mask, all_primes)
    gb8f_2310 = goldbach_harmonic_spectrum(40320, 2310, p_mask, all_primes)
    for g in (gb720, gb8f_720, gb8f_2310):
        ws, bs = g["W_spectrum"], g["Bip_spectrum"]
        print(
            f"GB H={g['H_anchor']:5d} L={g['L']:4d} | "
            f"W  : q<=15={ws['pct_low_order_q_le_15']:5.2f}% (WN={ws['white_noise_pct_q_le_15']:4.2f}%) "
            f"5-sm={ws['pct_5_smooth_just_intonation']:5.2f}% (WN={ws['white_noise_pct_5_smooth']:5.2f}%) | top={ws['top_10_denominators'][:5]}",
            flush=True,
        )
        print(
            f"GB H={g['H_anchor']:5d} L={g['L']:4d} | "
            f"Bip: q<=15={bs['pct_low_order_q_le_15']:5.2f}% (WN={bs['white_noise_pct_q_le_15']:4.2f}%) "
            f"5-sm={bs['pct_5_smooth_just_intonation']:5.2f}% (WN={bs['white_noise_pct_5_smooth']:5.2f}%) | top={bs['top_10_denominators'][:5]}",
            flush=True,
        )

    print("\n=== Part 3: Legendre Quadratic-Clock Harmonic Spectrum (L = 720 and L = 2310 shells from S=10,000) ===", flush=True)
    leg_720 = legendre_harmonic_spectrum(10000, 720, all_primes)
    leg_2310 = legendre_harmonic_spectrum(10000, 2310, all_primes)
    for lbl, leg_spec in (("L=720", leg_720), ("L=2310", leg_2310)):
        print(f"  -- Legendre {lbl} --", flush=True)
        for k in ("pi_detrended_spectrum", "T_z_detrended_spectrum", "S1_detrended_spectrum", "bip_E_detrended_spectrum"):
            sp = leg_spec[k]
            print(
                f"  LEG {k:24s} | q<=15={sp['pct_low_order_q_le_15']:5.2f}% (WN={sp['white_noise_pct_q_le_15']:4.2f}%) "
                f"5-sm={sp['pct_5_smooth_just_intonation']:5.2f}% (WN={sp['white_noise_pct_5_smooth']:5.2f}%) "
                f"hi={sp['pct_higher_primes']:5.2f}% | top={sp['top_10_denominators'][:5]}",
                flush=True,
            )

    # Pure-N/Z exact quadratic sawtooth verification: p * A_p(S) == 2*S + (S^2 mod p) - (((S+1)^2 - 1) mod p)
    saw_int_checks = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for S in range(1, 1001):
            A = S * S + 1
            B = (S + 1) * (S + 1) - 1
            ap = B // p - (A - 1) // p
            assert p * ap == 2 * S + (S * S) % p - (((S + 1) * (S + 1) - 1) % p)
            saw_int_checks += 1
    print(f"  Exact Pure-Z Quadratic Sawtooth Identity p*A_p(S) = 2S + (S^2 mod p) - (((S+1)^2-1) mod p): {saw_int_checks}/{saw_int_checks} EXACT!", flush=True)
    for p_str, info in leg_720["exact_quadratic_sawtooth_cycles"].items():
        print(f"    p={p_str:2s} (1mod4={str(info['is_pythagorean_1mod4']):5s}): var={info['exact_cycle_var']:.5f}, |DFT|={info['dft_magnitudes_k1_to_p_minus_1'][:6]}", flush=True)

    print("\n=== Part 4: Quadratic Gauss Sum Pythagorean Parity Law ===", flush=True)
    gs = verify_gauss_sum_pythagorean_parity()
    print("  100% verified |G(k,p)| = sqrt(p), real iff p==1(4), imag iff p==3(4) for p=3..31", flush=True)

    out_path = out_dir / "nsc9_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "pythagorean_AHC_means": ahc,
        "exact_int_quadratic_sawtooth_checks": saw_int_checks,
        "goldbach_720": gb720,
        "goldbach_40320_L720": gb8f_720,
        "goldbach_40320_L2310": gb8f_2310,
        "legendre_10000_L720": leg_720,
        "legendre_10000_L2310": leg_2310,
        "gauss_sums": gs,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
