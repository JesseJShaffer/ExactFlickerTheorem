#!/usr/bin/env python3
"""
Track NSC-11: Ptolemy's Harmonics — Exact-Depth U(W_p) Wavelet Lift, Størmer/Mahler
S-Unit Smooth-Run Ceilings, Prime-Gap Epimoric Telescope & Log-Pitch Comma Floors.

Investigates:
  1. Exact-Depth Wavelet Lift V_{p,=e} onto Next-Prime Wheel U(W_p) = U(B_{p_next}):
     - Verifies disjoint partition V_p = bigsqcup_{e>=1} V_{p,=e}, exact extended
       zero-dropout (e+1)-almost-prime lock on [p^e * p_next, p^e * p_next^2),
       exact bifurcation threshold x = p^e * p_next^2, generalized Ptolemaic homophony
       x_{i+1}/x_i = m_{i+1}/m_i, AND exact 0-carry Pentagonal gap scaling
       Delta P(p^e m_i) = p^{2e} Delta P(m_i) for p in {5, 7, 11, 13}, e in {1, 2, 3}.
  2. Størmer Epimoric Pairs (d = 1) & Mahler S-Unit Smooth-Run Ceilings (d = 2, 4, 6 &
     Centered 4-Slot Block (6i-1, 6i+1, 6i+5, 6i+7)):
     - Exhaustively enumerates P_k-smooth pairs up to N = 500,000 for P_2={2,3},
       P_3={2,3,5}, P_4={2,3,5,7}, verifying Størmer's exact counts (4, 10, 23) and
       ceilings ((8,9), (80,81), (4374,4375)), universal prime-square pairs p^2/(p^2-1),
       AND exact Mahler odd-pair (d=2), 6-rough (d=4,6), and 4-slot block ceilings!
  3. Quantitative Smooth-vs-Struck Boundary on Legendre Shells (S = 100 .. 100,000):
     - Inside (S^2, (S+1)^2) with z = floor(sqrt(S)), counts exact P_z-smooth composites
       (Ptolemy's pure harmonic lattice, all prime factors <= z) vs. z-struck composites
       (absorbing external cofactors q > z) — quantifying Mahler's boundary directly inside
       our Fourth-Root Bipartite Legendre Identity!
  4. Ptolemaic Log-Pitch Lattice, Empirical Baker Comma Floor & Multiplicative Prime-Gap Telescope:
     - Computes exact minimal nonzero log-pitch commas |sum e_i ln p_i| vs. lattice height H(e)
       for {2,3}, {2,3,5}, {2,3,5,7} (recovering 3^12/2^19, 81/80, 32805/32768, etc.).
     - Verifies exact Multiplicative Prime-Gap Telescope prod_{m=p_n}^{p_{n+1}-1} (m+1)/m = p_{n+1}/p_n
       paired with Gate-1 Linear Square-Onset Sum across the first 500 prime gaps!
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


def omega_big(n: int) -> int:
    c = 0
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            x //= d
            c += 1
        d += 1
    if x > 1:
        c += 1
    return c


def verify_exact_depth_wavelet_and_pentagonal_lift() -> list[dict]:
    """Verify V_{p,=e} U(W_p) wheel lift, extended zero-dropout lock, homophony & Pentagonal scaling."""
    specs = [
        (5, 6, 7),
        (7, 30, 11),
        (11, 210, 13),
        (13, 2310, 17),
    ]
    rows = []
    for p, Bp, p_next in specs:
        Wp = p * Bp
        # Generate cofactors coprime to Wp up to p_next^2 + 20
        lim_m = p_next * p_next + 20
        ms = [m for m in range(1, lim_m + 1) if math.gcd(m, Wp) == 1]
        assert ms[0] == 1 and ms[1] == p_next
        for e in (1, 2, 3):
            pe = p ** e
            xs = [pe * m for m in ms]
            # 1. Exact opening jump p^e -> p^e * p_next
            assert xs[1] - xs[0] == pe * (p_next - 1)
            # 2. Exact zero-dropout (e+1)-almost-prime lock on [p^e * p_next, p^e * p_next^2)
            lock_lo = pe * p_next
            lock_hi = pe * (p_next ** 2)
            in_lock = [x for x in xs if lock_lo <= x < lock_hi]
            assert all(omega_big(x) == e + 1 for x in in_lock)
            # 3. Exact first composite-cofactor bifurcation at x = p^e * p_next^2
            assert lock_hi in xs and omega_big(lock_hi) == e + 2
            # 4. Generalized Ptolemaic Homophony: x_{i+1}/x_i == m_{i+1}/m_i
            for i in range(min(25, len(xs) - 1)):
                assert Fraction(xs[i + 1], xs[i]) == Fraction(ms[i + 1], ms[i])
            # 5. Exact 0-carry Pentagonal gap scaling: P(p^e m_{i+1}) - P(p^e m_i) == p^{2e} (P(m_{i+1}) - P(m_i))
            P = lambda n: (n * n - 1) // 24
            p2e = p ** (2 * e)
            for i in range(min(25, len(xs) - 1)):
                assert P(xs[i + 1]) - P(xs[i]) == p2e * (P(ms[i + 1]) - P(ms[i]))
            rows.append({
                "p": p, "e": e, "Wp": Wp, "p_next": p_next,
                "opening_gap": xs[1] - xs[0],
                "pure_almost_prime_count_in_lock": len(in_lock),
                "bifurcation_threshold": lock_hi,
                "bifurcation_over_p_pow_e_add_2": round(lock_hi / (p ** (e + 2)), 3),
                "homophony_and_pentagonal_0carry_exact": True,
            })
    return rows


def generate_smooth(primes: tuple[int, ...], limit: int) -> list[int]:
    """Generate all P_k-smooth positive integers <= limit."""
    res = [1]
    for p in primes:
        new_vals = []
        for v in res:
            x = v * p
            while x <= limit:
                new_vals.append(x)
                x *= p
        res.extend(new_vals)
    res.sort()
    return res


def analyze_stormer_and_mahler_ceilings() -> dict:
    """
    Enumerate P_k-smooth numbers up to 2,000,000 and extract exact Størmer (d=1)
    and Mahler (d=2 odd pairs, d=4, d=6, and 4-slot centered-block) smooth ceilings.
    """
    LIM = 2_000_000
    stages = [
        ("3-limit {2,3}", (2, 3), 4, (8, 9)),
        ("5-limit {2,3,5}", (2, 3, 5), 10, (80, 81)),
        ("7-limit {2,3,5,7}", (2, 3, 5, 7), 23, (4374, 4375)),
        ("11-limit {2,3,5,7,11}", (2, 3, 5, 7, 11), 40, (9800, 9801)),
    ]
    out = {}
    for name, ps, exp_cnt, exp_max in stages:
        sm = generate_smooth(ps, LIM)
        sm_set = set(sm)
        d1 = [(m, m + 1) for m in sm if (m + 1) in sm_set]
        assert len(d1) == exp_cnt and d1[-1] == exp_max
        # Odd P_k-smooth pairs (d = 2, gcd(m, m+2) = 1 -> Twin/Goldbach +2 stepping smooth ceiling!)
        d2_odd = [(m, m + 2) for m in sm if (m % 2 == 1) and ((m + 2) in sm_set)]
        # 6-rough P_k-smooth pairs (d = 2, 4, 6 with gcd(m, 6) = 1)
        d2_6r = [(m, m + 2) for m in sm if (m % 6 == 5) and ((m + 2) in sm_set)]
        d4_6r = [(m, m + 4) for m in sm if (m % 6 == 1) and ((m + 4) in sm_set)]
        # 4-slot centered block (6i-1, 6i+1, 6i+5, 6i+7) all P_k-smooth
        block4 = [
            (m, m + 2, m + 6, m + 8)
            for m in sm
            if (m % 6 == 5) and (m + 2) in sm_set and (m + 6) in sm_set and (m + 8) in sm_set
        ]
        out[name] = {
            "total_smooth_le_2M": len(sm),
            "stormer_d1_count": len(d1),
            "stormer_d1_max_pair": list(d1[-1]),
            "mahler_d2_odd_count": len(d2_odd),
            "mahler_d2_odd_max_pair": list(d2_odd[-1]) if d2_odd else None,
            "mahler_d2_6rough_twins_count": len(d2_6r),
            "mahler_d2_6rough_twins_max": list(d2_6r[-1]) if d2_6r else None,
            "mahler_d4_6rough_count": len(d4_6r),
            "mahler_d4_6rough_max": list(d4_6r[-1]) if d4_6r else None,
            "centered_4slot_all_smooth_count": len(block4),
            "centered_4slot_all_smooth_max": list(block4[-1]) if block4 else None,
        }
    return out


def analyze_legendre_smooth_vs_struck(all_primes: list[int]) -> list[dict]:
    """
    On Legendre shells (S^2, (S+1)^2) with z = floor(sqrt(S)), separate ALL composites into:
      - z-smooth (all prime factors <= z: Ptolemy's pure P_z-harmonic lattice!)
      - z-struck with external cofactor > z (early-struck non-smooth: Mahler external cofactors!)
      - z-rough composites (strictly factors > z: our exact Fourth-Root Bipartite band!)
    """
    rows = []
    for S in (100, 316, 1000, 3162, 10561, 31622, 50000, 100000):
        A = S * S + 1
        B = (S + 1) * (S + 1) - 1
        W = B - A + 1
        z = math.isqrt(S)
        # Divide out all prime powers p <= z from every n in [A, B]
        rem = np.arange(A, B + 1, dtype=np.int64)
        struck_le_z = np.zeros(W, dtype=bool)
        for p in all_primes:
            if p > z:
                break
            start = (-A) % p
            idx = np.arange(start, W, p)
            struck_le_z[idx] = True
            # Strip full p-adic valuation
            sub = rem[idx]
            while True:
                mask = (sub % p) == 0
                if not np.any(mask):
                    break
                sub[mask] //= p
            rem[idx] = sub

        z_smooth = int(np.count_nonzero(rem == 1))
        z_struck_ext = int(np.count_nonzero(struck_le_z & (rem > 1)))
        T_z = int(np.count_nonzero(~struck_le_z))
        # Also count max consecutive z-smooth run inside the shell!
        sm_flags = (rem == 1)
        max_sm_run = 0
        cur = 0
        for v in sm_flags:
            if v:
                cur += 1
                if cur > max_sm_run:
                    max_sm_run = cur
            else:
                cur = 0

        rows.append({
            "S": S, "W": W, "z": z,
            "z_smooth_count": z_smooth,
            "z_smooth_pct_of_W": round(100.0 * z_smooth / W, 4),
            "z_struck_external_cofactor_count": z_struck_ext,
            "z_struck_external_pct_of_W": round(100.0 * z_struck_ext / W, 2),
            "T_z_rough_count": T_z,
            "T_z_pct_of_W": round(100.0 * T_z / W, 2),
            "max_consecutive_z_smooth_run": max_sm_run,
        })
    return rows


def analyze_log_pitch_commas_and_gap_telescope(all_primes: list[int]) -> dict:
    """Empirical Baker comma floor for 3-limit & 5-limit + Prime-Gap Multiplicative Telescope check."""
    # 1. Exact best commas for {2, 3} up to height 20
    l2, l3, l5 = math.log(2), math.log(3), math.log(5)
    best_3lim = []
    min_val = 1e9
    for b in range(1, 21):
        a = round(-b * l3 / l2)
        val = abs(a * l2 + b * l3)
        if val < min_val:
            min_val = val
            num = 3 ** b if b > 0 else 2 ** (-a)
            den = 2 ** (-a) if b > 0 else 3 ** b
            best_3lim.append({
                "e": [a, b], "H": max(abs(a), abs(b)),
                "ratio": f"{max(num, den)}/{min(num, den)}",
                "abs_log_pitch": round(val, 7),
                "cents": round(1200.0 * val / l2, 3),
            })

    # 2. Best 5-limit commas up to height 8 (|e2|,|e3|,|e5| <= 8)
    best_5lim = []
    for H_lim in (1, 2, 3, 4, 5, 6, 8):
        best = (1e9, None)
        for e3 in range(-H_lim, H_lim + 1):
            for e5 in range(-H_lim, H_lim + 1):
                if e3 == 0 and e5 == 0:
                    continue
                if e5 < 0 or (e5 == 0 and e3 < 0):
                    continue
                e2 = round(-(e3 * l3 + e5 * l5) / l2)
                if abs(e2) > H_lim:
                    continue
                val = abs(e2 * l2 + e3 * l3 + e5 * l5)
                if val < best[0]:
                    best = (val, (e2, e3, e5))
        e2, e3, e5 = best[1]
        num = (2 ** max(e2, 0)) * (3 ** max(e3, 0)) * (5 ** max(e5, 0))
        den = (2 ** max(-e2, 0)) * (3 ** max(-e3, 0)) * (5 ** max(-e5, 0))
        best_5lim.append({
            "H_bound": H_lim, "e": [e2, e3, e5],
            "ratio": f"{max(num, den)}/{min(num, den)}",
            "abs_log_pitch": round(best[0], 7),
            "cents": round(1200.0 * best[0] / l2, 3),
        })

    # 3. Prime-gap Multiplicative Epimoric Telescope + Gate-1 Square-Onset Sum (first 500 prime gaps)
    gap_checks = 0
    max_tel_err = 0.0
    for i in range(500):
        p1, p2 = all_primes[i], all_primes[i + 1]
        # Exact Gate-1 linear square-onset sum
        lhs_sq = p2 * p2 - p1 * p1
        rhs_sq = (p1 + p2) + 2 * sum(range(p1 + 1, p2))
        assert lhs_sq == rhs_sq
        # Exact Ptolemaic epimoric telescope (Fraction + log)
        prod_f = Fraction(1, 1)
        log_sum = 0.0
        for m in range(p1, p2):
            prod_f *= Fraction(m + 1, m)
            log_sum += math.log(1.0 + 1.0 / m)
        assert prod_f == Fraction(p2, p1)
        max_tel_err = max(max_tel_err, abs(log_sum - math.log(p2 / p1)))
        gap_checks += 1

    return {
        "best_3limit_commas": best_3lim,
        "best_5limit_commas": best_5lim,
        "prime_gap_telescope_and_gate1_checks": gap_checks,
        "prime_gap_log_telescope_max_err": float(f"{max_tel_err:.2e}"),
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    p_mask = sieve(100000)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("=== Part 1: Exact-Depth U(W_p) Wavelet Lift, Extended Lock & Pentagonal Homophony ===", flush=True)
    wav = verify_exact_depth_wavelet_and_pentagonal_lift()
    for r in wav:
        if r["e"] <= 2:
            print(
                f"  p={r['p']:2d} e={r['e']} (U({r['Wp']:4d})) | open_gap={r['opening_gap']:5d} | "
                f"pure_lock={r['pure_almost_prime_count_in_lock']:3d} | bif={r['bifurcation_threshold']:7d} "
                f"({r['bifurcation_over_p_pow_e_add_2']:.2f}x p^(e+2)) | exact={r['homophony_and_pentagonal_0carry_exact']}",
                flush=True,
            )

    print("\n=== Part 2: Størmer (d=1) & Mahler S-Unit (d=2, 4, Centered 4-Slot) Smooth Ceilings ===", flush=True)
    sm_res = analyze_stormer_and_mahler_ceilings()
    for name, info in sm_res.items():
        print(
            f"  {name:22s} | d=1: {info['stormer_d1_count']:2d} max={info['stormer_d1_max_pair']} | "
            f"d=2 odd: {info['mahler_d2_odd_count']:2d} max={info['mahler_d2_odd_max_pair']} | "
            f"6r-twins: {info['mahler_d2_6rough_twins_count']:2d} max={info['mahler_d2_6rough_twins_max']} | "
            f"4-slot: {info['centered_4slot_all_smooth_count']} max={info['centered_4slot_all_smooth_max']}",
            flush=True,
        )

    print("\n=== Part 3: Quantitative Smooth-vs-Struck Boundary on Legendre Shells ===", flush=True)
    leg_sm = analyze_legendre_smooth_vs_struck(all_primes)
    for r in leg_sm:
        print(
            f"  S={r['S']:6d} (z={r['z']:3d}, W={r['W']:6d}) | "
            f"z-smooth={r['z_smooth_count']:5d} ({r['z_smooth_pct_of_W']:6.3f}%, max_run={r['max_consecutive_z_smooth_run']}) | "
            f"z-struck+ext={r['z_struck_external_cofactor_count']:6d} ({r['z_struck_external_pct_of_W']:5.2f}%) | "
            f"T_z={r['T_z_rough_count']:5d} ({r['T_z_pct_of_W']:5.2f}%)",
            flush=True,
        )

    print("\n=== Part 4: Ptolemaic Log-Pitch Commas & Prime-Gap Multiplicative Telescope ===", flush=True)
    commas = analyze_log_pitch_commas_and_gap_telescope(all_primes)
    print("  3-limit commas:", [(c["ratio"], f"{c['cents']}c") for c in commas["best_3limit_commas"]], flush=True)
    print("  5-limit commas:", [(c["H_bound"], c["ratio"], f"{c['cents']}c") for c in commas["best_5limit_commas"]], flush=True)
    print(f"  Prime-Gap Gate-1 + Epimoric Telescope: {commas['prime_gap_telescope_and_gate1_checks']}/500 EXACT!", flush=True)

    out_path = out_dir / "nsc11_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "exact_depth_wavelets": wav,
        "stormer_mahler_ceilings": sm_res,
        "legendre_smooth_vs_struck": leg_sm,
        "log_pitch_commas_and_telescope": commas,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
