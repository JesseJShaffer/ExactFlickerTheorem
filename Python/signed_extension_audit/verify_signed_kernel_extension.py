#!/usr/bin/env python3
"""
Gate G0: Pre-Formalization Verification Audit for the ExactFlickerTheorem
Carrier-Preserving Integer & Gaussian-Integer Extension (N -> Z -> Z[i] -> C).
Obeys Rule 6: --workers <= 6, exact native integer/rational arithmetic for Suites 1-3,
high-precision decimal/mpmath-free verification for Suite 4.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import time


# ============================================================================
# Suite 1: Signed QR Signatures & First/Second Timing Chain Projection
# ============================================================================

def signed_qr(x: int, F: int) -> tuple[int, int]:
    """Canonical Euclidean decomposition x = Q * F + r with 0 <= r < F (matches Lean Int.ediv/emod)."""
    q, r = divmod(x, F)
    return q, r


def _check_suite1_prime(p: int) -> dict:
    p2 = p * p
    checked = 0
    pure_sqa_hits = []
    for x in range(-50_000, 50_001):
        q1, r1 = signed_qr(x, p)
        q2, r2 = signed_qr(x, p2)
        assert q1 * p + r1 == x and 0 <= r1 < p
        assert q2 * p2 + r2 == x and 0 <= r2 < p2
        # Projection mod p^2 -> mod p
        assert r2 % p == r1
        assert q1 == q2 * p + (r2 // p)
        # Signed negation carry law
        qn, rn = signed_qr(-x, p)
        if r1 == 0:
            assert qn == -q1 and rn == 0
        else:
            assert qn == -q1 - 1 and rn == p - r1
        # Pure SQ-A isolation
        is_pure_sqa = (abs(x) == p2)
        is_clock_sqa = (r2 == 0 and abs(q2) == 1)
        assert is_pure_sqa == is_clock_sqa
        if is_pure_sqa:
            pure_sqa_hits.append(x)
        checked += 1
    assert pure_sqa_hits == [-p2, p2]
    return {"prime": p, "checked": checked, "pure_sqa_hits": pure_sqa_hits}


def run_suite1(workers: int) -> dict:
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(_check_suite1_prime, primes))
    return {
        "suite": "signed_qr_and_dual_clocks",
        "passed": True,
        "primes_checked": len(primes),
        "total_checks": sum(r["checked"] for r in results),
    }


# ============================================================================
# Suite 2: Mod-30 OMC Bitwise Prime Generator & First-Order Square-Onset Wave Sum
# ============================================================================

WHEEL_RESIDUES = (1, 7, 11, 13, 17, 19, 23, 29)
HALF_WHEEL = (1, 7, 11, 13)
RES_TO_BIT = {r: b for b, r in enumerate(WHEEL_RESIDUES)}


def first_n_primes_omc_mod30(n_target: int) -> list[int]:
    """Generate at least n_target primes using the Mod-30 OMC bitwise sieve."""
    num_wheels = 4_000  # 120,000 integers (> 11,300 primes)
    limit = 30 * num_wheels
    half = (limit // 2) + 1
    s = bytearray(half)
    for i in range(1, (math.isqrt(limit) - 1) // 2 + 1):
        if not s[i]:
            p = 2 * i + 1
            start = (p * p) // 2
            s[start::p] = b"\x01" * ((half - 1 - start) // p + 1)
    base_primes = [2 * i + 1 for i in range(3, half) if not s[i]]

    omc = bytearray(num_wheels)
    omc[0] |= 1  # 1 is not prime
    for q in base_primes:
        if q * q >= limit:
            break
        for r in HALF_WHEEL:
            prod = q * r
            c = prod // 30
            b = RES_TO_BIT[prod % 30]
            t_min = (q - r + 29) // 30 if q > r else 0
            k_start = c + t_min * q
            mask = 1 << b
            for idx in range(k_start, num_wheels, q):
                omc[idx] |= mask
            r_m = 30 - r
            c_m = q - 1 - c
            b_m = 7 - b
            t_min_m = (q - r_m + 29) // 30 if q > r_m else 0
            k_start_m = c_m + t_min_m * q
            mask_m = 1 << b_m
            for idx in range(k_start_m, num_wheels, q):
                omc[idx] |= mask_m

    primes = [2, 3, 5]
    for k, bv in enumerate(omc):
        if bv == 0xFF:
            continue
        base = 30 * k
        for b in range(8):
            if not ((bv >> b) & 1):
                primes.append(base + WHEEL_RESIDUES[b])
                if len(primes) >= n_target:
                    return primes
    return primes[:n_target]


def run_suite2() -> dict:
    primes = first_n_primes_omc_mod30(10_001)
    assert len(primes) == 10_001
    for i in range(10_000):
        a, b = primes[i], primes[i + 1]
        lhs = b * b - a * a
        full_sum = (b - a + 1) * (a + b) // 2
        interior_sum = full_sum - (a + b)
        assert lhs == 2 * full_sum - (a + b)
        assert lhs == (a + b) + 2 * interior_sum
    return {
        "suite": "wave_sum_sq_onset",
        "passed": True,
        "prime_pairs_verified": 10_000,
        "max_prime": primes[-1],
    }


# ============================================================================
# Suite 3: GaussInt (Z[i]) 4-Step Burau Cycle & Yang-Baxter Verification
# ============================================================================

def g_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def g_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[0], -a[1])


def g_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def g_conj(a: tuple[int, int]) -> tuple[int, int]:
    return (a[0], -a[1])


def burau3(t: tuple[int, int], d: tuple[tuple[int, int], tuple[int, int], tuple[int, int]]):
    d1, d2, d3 = d
    return (g_add(d1, d2), g_mul(g_neg(t), d2), g_add(g_mul(t, d2), d3))


def burau4_b1(t, d):
    d1, d2, d3, d4 = d
    return (g_add(d1, d2), g_mul(g_neg(t), d2), g_add(g_mul(t, d2), d3), d4)


def burau4_b2(t, d):
    d1, d2, d3, d4 = d
    return (d1, g_add(d2, d3), g_mul(g_neg(t), d3), g_add(g_mul(t, d3), d4))


def run_suite3() -> dict:
    # All odd primes p < 10,000
    odd_primes = [p for p in first_n_primes_omc_mod30(1_300) if 3 <= p < 10_000]
    basis = [
        ((1, 0), (0, 0), (0, 0)),
        ((0, 0), (1, 0), (0, 0)),
        ((0, 0), (0, 0), (1, 0)),
        ((3, -2), (5, 7), (-11, 4)),
    ]
    basis4 = [
        ((1, 0), (0, 0), (0, 0), (0, 0)),
        ((0, 0), (1, 0), (0, 0), (0, 0)),
        ((0, 0), (0, 0), (1, 0), (0, 0)),
        ((0, 0), (0, 0), (0, 0), (1, 0)),
        ((2, -3), (5, 1), (-7, 4), (11, -2)),
    ]
    for p in odd_primes:
        chi4 = 1 if p % 4 == 1 else -1
        t = (1, 0) if p % 4 == 1 else (0, 1)
        assert g_mul(t, t) == (chi4, 0)
        for d in basis:
            d1 = burau3(t, d)
            d2 = burau3(t, d1)
            d3 = burau3(t, d2)
            d4 = burau3(t, d3)
            assert d4 == d
            # Step-2 middle strand carries chi4(p) * d2
            assert d2[1] == g_mul((chi4, 0), d[1])
            # Conjugation law: conj(B_t(d)) == B_{conj(t)}(conj(d))
            lhs_conj = tuple(g_conj(v) for v in d1)
            rhs_conj = burau3(g_conj(t), tuple(g_conj(v) for v in d))
            assert lhs_conj == rhs_conj
        # Yang-Baxter on 4 strands: B1 B2 B1 == B2 B1 B2
        for d4 in basis4:
            lhs_yb = burau4_b1(t, burau4_b2(t, burau4_b1(t, d4)))
            rhs_yb = burau4_b2(t, burau4_b1(t, burau4_b2(t, d4)))
            assert lhs_yb == rhs_yb
    return {
        "suite": "gauss_burau_four_cycle",
        "passed": True,
        "odd_primes_verified": len(odd_primes),
        "max_odd_prime": odd_primes[-1],
    }


# ============================================================================
# Suite 4: Clock-to-Theta Absorber (Non-Cancellation, Reciprocal Law, z <-> -z)
# ============================================================================

def chi4_int(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if (n % 4 == 1) else -1


def theta_chi4(t: float, N: int = 80) -> float:
    total = 0.0
    for n in range(-N, N + 1):
        c = chi4_int(n)
        if c != 0:
            total += n * c * math.exp(-math.pi * n * n * t / 4.0)
    return total


def run_suite4() -> dict:
    # 1. Exact q1Sign pair reinforcement
    for n in range(1, 200, 2):
        assert (-n) * chi4_int(-n) == n * chi4_int(n)
        assert n * chi4_int(n) + (-n) * chi4_int(-n) == 2 * n * chi4_int(n)

    # 2. Reciprocal scaling Theta_{chi4}(t) = t^(-3/2) Theta_{chi4}(1/t) to < 1e-14
    max_rel_err = 0.0
    for t in [0.25, 0.4, 0.7, 1.0, 1.5, 2.3, 4.0]:
        lhs = theta_chi4(t)
        rhs = (t ** -1.5) * theta_chi4(1.0 / t)
        rel = abs(lhs - rhs) / max(abs(lhs), 1e-30)
        max_rel_err = max(max_rel_err, rel)
    assert max_rel_err < 1e-14, f"Reciprocal scaling error too large: {max_rel_err}"

    # 3. Exact invariance of cosh((z/2) log t) under z <-> -z as function of A = z^2
    from decimal import Decimal, getcontext
    getcontext().prec = 50
    max_even_err = 0.0
    for z in [complex(0.2, 1.7), complex(-0.3, 4.5), complex(0.0, 14.134725)]:
        for t in [1.0, 1.5, 3.0, 7.0]:
            u = 0.5 * math.log(t)
            c_pos = math.cosh(z.real * u) * math.cos(z.imag * u) + 1j * math.sinh(z.real * u) * math.sin(z.imag * u)
            c_neg = math.cosh(-z.real * u) * math.cos(-z.imag * u) + 1j * math.sinh(-z.real * u) * math.sin(-z.imag * u)
            # High-precision Decimal complex series in A = z^2 (avoids float cancellation)
            zr, zi = Decimal(str(z.real)), Decimal(str(z.imag))
            ar, ai = zr * zr - zi * zi, Decimal(2) * zr * zi
            ud = Decimal(str(u))
            u2 = ud * ud
            pr, pi = Decimal(1), Decimal(0)
            sr, si = Decimal(1), Decimal(0)
            fact = Decimal(1)
            for k in range(1, 50):
                pr, pi = (pr * ar - pi * ai) * u2, (pr * ai + pi * ar) * u2
                fact *= Decimal(2 * k - 1) * Decimal(2 * k)
                sr += pr / fact
                si += pi / fact
            series = complex(float(sr), float(si))
            max_even_err = max(max_even_err, abs(c_pos - c_neg), abs(c_pos - series))
    assert max_even_err < 1e-13, f"Absorber evenness error too large: {max_even_err}"

    return {
        "suite": "clock_to_theta_absorber",
        "passed": True,
        "max_reciprocal_rel_err": max_rel_err,
        "max_even_series_err": max_even_err,
    }


# ============================================================================
# Suite 5: !0 Coordinate Grid, Signed OMC Defect, Modulo Polarization & Circle Switch
# ============================================================================

def bang0_signed_divmod(x: int, F: int) -> tuple[int, int]:
    """!0-anchored signed QR signature: if F == 0, returns (0, 0) (!0 absorber)."""
    if F == 0:
        return (0, 0)
    return divmod(x, F)


def run_suite5() -> dict:
    from fractions import Fraction

    # 1. Exact OMC defect match (-c) % q == (q - c % q) % q across 1 <= c <= 10,000, 1 <= q <= 120
    #    plus !0 absorber lock at q = 0 and x = 0.
    omc_checks = 0
    assert bang0_signed_divmod(0, 0) == (0, 0)
    for x in (-120, -1, 0, 1, 120):
        assert bang0_signed_divmod(x, 0) == (0, 0)
    for q in range(1, 121):
        assert bang0_signed_divmod(0, q) == (0, 0)
        for c in range(1, 10_001):
            qn, rn = bang0_signed_divmod(-c, q)
            defect = (q - (c % q)) % q
            assert rn == defect
            if c % q == 0:
                assert qn == -(c // q) and rn == 0
            else:
                assert qn == -(c // q) - 1 and rn == q - (c % q)
            omc_checks += 1

    # 2. Modulo polarization across 1 <= m <= 10,000
    for m in range(1, 10_001):
        nsq = -(m * m)
        assert (nsq % 4) in (0, 3)
        assert (nsq % 12) in (0, 3, 8, 11)
        if m % 2 == 1:
            assert nsq % 4 == 3
        if m % 2 != 0 and m % 3 != 0:
            assert nsq % 6 == 5
            assert nsq % 12 == 11
            assert nsq % 24 == 23
        if m % 2 != 0 and m % 3 != 0 and m % 5 != 0:
            assert (nsq % 30) in (11, 29)
            assert (nsq % 120) in (71, 119)

    # 3. Exact bangZeroCircleSwitch J_R(z) = -R^2 / z (rational/complex) & GaussInt unitCircleRotor
    #    Exact rational test for N = d * q: J_{sqrt(N)}(+d) = -N / d = -q, J_{sqrt(N)}(-q) = -N / (-q) = +d
    for d in range(1, 51):
        for q in range(1, 51):
            N = Fraction(d * q, 1)
            j_d = -N / Fraction(d, 1)
            j_neg_q = -N / Fraction(-q, 1)
            assert j_d == Fraction(-q, 1) and j_neg_q == Fraction(d, 1)
    # !0 origin lock and +-i*R fixed points in exact GaussInt/Q(i) arithmetic:
    # z = (0, R) => z * z = (-R^2, 0) => -R^2 / z = z
    for R in range(1, 50):
        assert g_mul((0, R), (0, R)) == (-(R * R), 0)
        assert g_mul((0, -R), (0, -R)) == (-(R * R), 0)
    # unitCircleRotor(k) = i^k on GaussInt
    I_G = (0, 1)
    u2 = g_mul(I_G, I_G)
    assert u2 == (-1, 0)
    for x in range(-200, 201):
        assert g_mul(I_G, (x, 0)) == (0, x)
        assert g_mul(u2, (x, 0)) == (-x, 0)
        assert g_mul(u2, (-x, 0)) == (x, 0)

    return {
        "suite": "omc_bang0_and_circle_switch",
        "passed": True,
        "omc_defect_checks": omc_checks,
        "polarization_m_max": 10_000,
        "factor_pairs_verified": 2_500,
    }


# ============================================================================
# Suite 6: Signed P-ven Crosswalk, !0 Base-Slot Invariance, Sync/Desync & RSC i-Cofactor
# ============================================================================

def min_fac_nat(n: int) -> int:
    if n == 0:
        return 2
    if n == 1:
        return 1
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def classify_signed_pven_strike(d: int, x: int) -> str:
    if x == 0:
        return "bangZeroAbsorber"
    if abs(x) == 1:
        return "unitHyperplane"
    qz, rem = bang0_signed_divmod(x, d)
    if rem != 0:
        return "offRayNonMultiple"
    if abs(qz) == 1:
        return "signedPrimeSeed"
    if abs(qz) < d:
        return "preOnsetRedundant"
    return "candidateTailHit"


def classify_mod30_slot(r: int) -> str:
    if r % 2 == 0:
        return "twoVenSlot"
    if r % 3 == 0:
        return "threeVenSlot"
    if r % 5 == 0:
        return "fiveVenSlot"
    return "openWheelSlot"


def _check_suite6_chunk(args: tuple[int, int, tuple[int, ...]]) -> int:
    from fractions import Fraction
    x_lo, x_hi, pven_primes = args
    checks = 0
    for x in range(x_lo, x_hi):
        mag = abs(x)
        true_owner = min_fac_nat(mag) if mag >= 2 else 0
        owners = 0
        for d in pven_primes:
            cls = classify_signed_pven_strike(d, x)
            in_comp = (mag > d) and (true_owner == d)
            if x == 0:
                assert cls == "bangZeroAbsorber" and not in_comp
            elif mag == 1:
                assert cls == "unitHyperplane" and not in_comp
            elif cls == "signedPrimeSeed":
                assert mag == d and not in_comp
            elif cls == "preOnsetRedundant":
                assert 1 < true_owner < d and not in_comp
            elif cls == "candidateTailHit":
                assert mag >= d * d
                if in_comp:
                    owners += 1
                    assert g_mul((-1, 0), (x, 0))[0] == -x
                    u = mag // d
                    assert -Fraction(mag, 1) / Fraction(d, 1) == Fraction(-u, 1)
                    assert -Fraction(mag, 1) / Fraction(-u, 1) == Fraction(d, 1)
            else:
                assert cls == "offRayNonMultiple" and not in_comp
            checks += 1
        assert owners <= 1
    return checks


def run_suite6(workers: int) -> dict:
    pven_primes = (2, 3, 5, 7, 11, 13, 17, 19)
    x_min, x_max = -25_000, 25_001
    step = (x_max - x_min + workers - 1) // workers
    tasks = [(lo, min(lo + step, x_max), pven_primes) for lo in range(x_min, x_max, step)]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        pven_checks = sum(ex.map(_check_suite6_chunk, tasks))

    # Mod-30 base P-ven slot partition (15 + 5 + 2 + 8 = 30) & !0 invariance
    slot_counts = {"twoVenSlot": 0, "threeVenSlot": 0, "fiveVenSlot": 0, "openWheelSlot": 0}
    for r in range(30):
        cat = classify_mod30_slot(r)
        slot_counts[cat] += 1
        assert classify_mod30_slot((30 - r) % 30) == cat
    assert slot_counts == {"twoVenSlot": 15, "threeVenSlot": 5, "fiveVenSlot": 2, "openWheelSlot": 8}

    # 7-ven period-30 multiplier conservation: phi(30) = 8 per 30 steps on both rays
    assert sum(1 for k in range(7, 37) if min_fac_nat(7 * k) == 7) == 8
    assert sum(1 for k in range(-36, -6) if min_fac_nat(abs(7 * k)) == 7) == 8

    # Synchronized (d | E, incl. E = 0) vs. Desynchronized (d not | E) OMC fold law
    for E in (0, 30, 210, 30_030, 32, 128, 214, 60_064):
        for d in (2, 3, 5, 7, 11, 13):
            for k in range(-40, 41):
                assert ((E - d * k) % d == 0) == (E % d == 0)

    # Negative RSC square-contributor i-cofactor identity: R * (i * S)^2 * C^3 == -(R * S^2 * C^3)
    for R in (1, 2, 3, 5, 7):
        for S in (1, 2, 3, 5, 7, 11):
            for C in (1, 2, 3, 5):
                s_imag = g_mul((0, 1), (S, 0))
                s_sq = g_mul(s_imag, s_imag)
                prod = g_mul(g_mul((R, 0), s_sq), (C ** 3, 0))
                assert prod == (-(R * S * S * C ** 3), 0)

    # Dual-Bandpass BP1/BP2 sign-free conservation on [-10,000, 10,000]
    horizon = 10_000
    cube_cut = 21
    sqrt_cut = math.isqrt(horizon)
    b0 = u_cnt = pr_cnt = bp1_cnt = bp2_cnt = 0
    for x in range(-horizon, horizon + 1):
        mag = abs(x)
        if mag == 0:
            b0 += 1
        elif mag == 1:
            u_cnt += 1
        else:
            ow = min_fac_nat(mag)
            if ow == mag:
                pr_cnt += 1
            elif ow <= cube_cut:
                bp1_cnt += 1
            else:
                assert cube_cut < ow <= sqrt_cut
                bp2_cnt += 1
    assert b0 + u_cnt + pr_cnt + bp1_cnt + bp2_cnt == 2 * horizon + 1

    return {
        "suite": "signed_pven_crosswalk",
        "passed": True,
        "signed_pven_pairs_verified": pven_checks,
        "mod30_base_pven_slots": slot_counts,
        "seven_ven_owned_per_30": 8,
        "bp_conservation_X10000": {
            "carrier_card": 2 * horizon + 1,
            "bang0": b0,
            "units": u_cnt,
            "signed_primes": pr_cnt,
            "bp1_owned": bp1_cnt,
            "bp2_true_tail": bp2_cnt,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Gate G0 Signed Integer & Gaussian-Integer Extension Audit")
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()
    workers = max(1, min(6, args.workers))

    t0 = time.perf_counter()
    s1 = run_suite1(workers)
    s2 = run_suite2()
    s3 = run_suite3()
    s4 = run_suite4()
    s5 = run_suite5()
    s6 = run_suite6(workers)
    elapsed = round(time.perf_counter() - t0, 3)

    receipt = {
        "gate": "G0",
        "spec_version": "v1.2",
        "passed": all(s["passed"] for s in (s1, s2, s3, s4, s5, s6)),
        "workers_used": workers,
        "elapsed_sec": elapsed,
        "suites": [s1, s2, s3, s4, s5, s6],
    }
    out_path = Path(__file__).resolve().parent / "audit_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
