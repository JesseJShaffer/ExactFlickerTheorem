#!/usr/bin/env python3
"""
MUR / OMC Bitwise Maximal Prime Gap Engine (v2 - W30030 Template Accelerated)
5UP-MUR / ES_Zeros Research Path
- 1 Byte = 1 Mod-30 Wheel (8 Prefix-safe slots: 1, 7, 11, 13, 17, 19, 23, 29)
- Pre-stamps the 1,001-byte W_30030 (7*11*13) coset template at C-memcpy speed
- Zero gcd(), zero mod_inverse(), zero trial division in the sieve
- MUR Mirror-Pair Reflection cuts per-prime phase setup in half for q >= 17
- Includes Quotient Wave Shear non-sequential slot audit for discovered gaps
"""

import time
from math import isqrt

# 8 Prefix-safe residues mod 30 (4 MUR Mirror Pairs: a_b + a_{7-b} = 30)
WHEEL_RESIDUES = (1, 7, 11, 13, 17, 19, 23, 29)
HALF_WHEEL = (1, 7, 11, 13)

# Fast O(1) lookup from residue (mod 30) -> bit index (0..7)
RES_TO_BIT = {r: b for b, r in enumerate(WHEEL_RESIDUES)}

# Precompute 256-entry L1 Lookup Tables for OMC bytes (0 = prime survivor, 1 = composite)
FIRST_SURVIVOR_RES = [0] * 256
LAST_SURVIVOR_RES = [0] * 256
INTERNAL_MAX_GAP = [0] * 256

for byte_val in range(255):  # 0xFF (255) has no survivors
    survivors = [WHEEL_RESIDUES[b] for b in range(8) if not ((byte_val >> b) & 1)]
    FIRST_SURVIVOR_RES[byte_val] = survivors[0]
    LAST_SURVIVOR_RES[byte_val] = survivors[-1]
    if len(survivors) > 1:
        INTERNAL_MAX_GAP[byte_val] = max(
            survivors[i + 1] - survivors[i] for i in range(len(survivors) - 1)
        )


def build_w30030_template() -> bytearray:
    """
    Build the exact 1,001-byte periodic OMC coset mask for q in {7, 11, 13}.
    1,001 wheels = 30,030 integers (Step178 cosetW30030: 5,760 open bits / 8,008 total).
    """
    period = 7 * 11 * 13  # 1,001 bytes
    tpl = bytearray(period)
    for q in (7, 11, 13):
        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]
            mask1 = 1 << b_s
            for idx in range(c_s % q, period, q):
                tpl[idx] |= mask1

            c_mir = q - 1 - c_s
            b_mir = 7 - b_s
            mask2 = 1 << b_mir
            for idx in range(c_mir % q, period, q):
                tpl[idx] |= mask2
    return tpl


W30030_PERIOD = 1001
W30030_TEMPLATE = build_w30030_template()


def bootstrap_base_primes(limit: int) -> list[int]:
    """Generate active owner primes 7 <= q <= limit using a compact odd-only sieve."""
    if limit < 7:
        return []
    half = (limit // 2) + 1
    sieve = bytearray(half)
    for i in range(1, (isqrt(limit) - 1) // 2 + 1):
        if not sieve[i]:
            p = 2 * i + 1
            start = (p * p) // 2
            count = (half - 1 - start) // p + 1
            sieve[start::p] = b"\x01" * count
    # Keep primes >= 7 (index i >= 3 corresponds to 2*i + 1 >= 7)
    return [2 * i + 1 for i in range(3, half) if not sieve[i]]


def sieve_omc_window(K0: int, num_wheels: int, base_primes: list[int]) -> bytearray:
    """
    Sieve [30*K0, 30*(K0 + num_wheels)) in OMC byte-space.
    1. Pre-fills the 1,001-byte W_30030 template for {7, 11, 13} at C-memcpy speed.
    2. Sweeps q >= 17 using MUR Mirror-Pair reflection on {1, 7, 11, 13}.
    """
    # Phase-aligned tiling of the 1,001-byte W_30030 template
    phase = K0 % W30030_PERIOD
    repeats = (num_wheels + phase + W30030_PERIOD - 1) // W30030_PERIOD
    omc_buf = bytearray((W30030_TEMPLATE * repeats)[phase : phase + num_wheels])

    if K0 == 0 and num_wheels > 0:
        # In Wheel 0 [0..29], 1 is the unit (bit 0 = 1) and 7,11,13,17,19,23,29 are prime (0)
        omc_buf[0] = 0x01
    elif K0 == 1 and num_wheels > 0:
        pass

    K_end = K0 + num_wheels
    max_val = 30 * K_end

    for q in base_primes:
        if q < 17:
            continue  # 7, 11, 13 already stamped by W30030_TEMPLATE
        if q * q >= max_val:
            break

        # 4 half-wheel multipliers + automatic MUR mirror reflection
        for s in HALF_WHEEL:
            prod = q * s
            c_s = prod // 30
            b_s = RES_TO_BIT[prod % 30]

            # Pair 1: Multiplier s -> strikes bit b_s at wheel K = c_s + t*q
            # Gate 1 (Square-Onset): require 30*t + s >= q  =>  t_min = (q - s + 29) // 30
            t_min1 = (q - s + 29) // 30
            K_min1 = c_s + t_min1 * q
            idx1 = (c_s - K0) % q if K_min1 < K0 else K_min1 - K0

            mask1 = 1 << b_s
            for idx in range(idx1, num_wheels, q):
                omc_buf[idx] |= mask1

            # Pair 2 (MUR Mirror): s_mirror = 30 - s -> c' = q - 1 - c_s, bit' = 7 - b_s
            s_mir = 30 - s
            c_mir = q - 1 - c_s
            b_mir = 7 - b_s
            t_min2 = (q - s_mir + 29) // 30 if q > s_mir else 0
            K_min2 = c_mir + t_min2 * q
            idx2 = (c_mir - K0) % q if K_min2 < K0 else K_min2 - K0

            mask2 = 1 << b_mir
            for idx in range(idx2, num_wheels, q):
                omc_buf[idx] |= mask2

    return omc_buf


def scan_maximal_gaps_from_zero(num_wheels: int) -> tuple[list[tuple[int, int, int, int]], list[int]]:
    """
    Scan from 0 up to 30*num_wheels and return all first-incidence maximal prime gaps.
    """
    limit_n = 30 * num_wheels
    base_primes = bootstrap_base_primes(isqrt(limit_n))
    omc_buf = sieve_omc_window(0, num_wheels, base_primes)

    # Seed the initial sub-wheel maximal gaps (2->3: g=1, 3->5: g=2)
    records = [
        (1, 2, 3, 1),
        (2, 3, 5, 2),
    ]
    max_gap = 2
    prev_prime = 5

    for k, byte_val in enumerate(omc_buf):
        if byte_val == 0xFF:
            continue  # Entire 30-number wheel is zeroed out!

        base_30 = 30 * k
        # 1. Gap from previous wheel's last prime to this wheel's first prime
        first_p = base_30 + FIRST_SURVIVOR_RES[byte_val]
        cross_gap = first_p - prev_prime
        if cross_gap > max_gap:
            max_gap = cross_gap
            records.append((len(records) + 1, prev_prime, first_p, cross_gap))

        # 2. Internal gaps inside this wheel (only possible if max_gap < 28)
        if max_gap < 28 and INTERNAL_MAX_GAP[byte_val] > max_gap:
            for b in range(8):
                if not ((byte_val >> b) & 1):
                    p = base_30 + WHEEL_RESIDUES[b]
                    if p > first_p:
                        g = p - prev_prime
                        if g > max_gap:
                            max_gap = g
                            records.append((len(records) + 1, prev_prime, p, g))
                    prev_prime = p
        else:
            prev_prime = base_30 + LAST_SURVIVOR_RES[byte_val]

    return records, base_primes


def audit_single_gap_shears(p1: int, p2: int, base_primes: list[int]) -> list[tuple[int, int, int, int]]:
    """
    Reconstruct the non-sequential Quotient Wave Shear strikes ONLY for the
    Prefix-safe slots inside a discovered gap (p1, p2).
    Returns list of (m, a_mod_30, lpf_q, cofactor_Z).
    """
    k_start = p1 // 30
    k_end = p2 // 30 + 1
    audit_hits = []
    for k in range(k_start, k_end):
        base_30 = 30 * k
        for r in WHEEL_RESIDUES:
            m = base_30 + r
            if p1 < m < p2:
                lpf = m
                for q in base_primes:
                    if q * q > m:
                        break
                    if m % q == 0:
                        lpf = q
                        break
                audit_hits.append((m, r, lpf, m // lpf))
    return audit_hits


if __name__ == "__main__":
    t0 = time.perf_counter()
    # 66,000 wheels = 1,980,000 integers in 66 KB of L1/L2 cache
    NUM_WHEELS = 66_000
    records, base_primes = scan_maximal_gaps_from_zero(NUM_WHEELS)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    print("=" * 90)
    print(
        f"MUR/OMC BITWISE MAXIMAL GAP SCAN | {NUM_WHEELS:,} Wheels ({30*NUM_WHEELS:,} ints) "
        f"| RAM: {NUM_WHEELS/1024:.1f} KB | Time: {elapsed_ms:.2f} ms"
    )
    print("=" * 90)
    print(f"{'Rank':<6} {'p_n':<12} {'p_{n+1}':<12} {'Gap g':<8} {'0xFF Wheels':<14} {'Mod-30 Transition'}")
    print("-" * 90)

    for rank, p1, p2, g in records:
        full_ff_wheels = max(0, (p2 // 30) - (p1 // 30) - 1)
        print(
            f"#{rank:<5d} {p1:<12,d} {p2:<12,d} {g:<8d} {full_ff_wheels:<14d} "
            f"30*{p1//30}+{p1%30:02d} -> 30*{p2//30}+{p2%30:02d}"
        )

    print("\n" + "=" * 90)
    print("NON-SEQUENTIAL QUOTIENT WAVE SHEAR AUDIT (FIRST 10 MAXIMAL GAPS)")
    print("=" * 90)
    for rank, p1, p2, g in records[:10]:
        hits = audit_single_gap_shears(p1, p2, base_primes)
        lpf_order = [q for (_, _, q, _) in hits]
        print(f"#{rank:02d} [{p1:4d} -> {p2:4d}] (g={g:2d}): {len(hits)} Mod-30 slots closed | LPF strike order: {lpf_order}")
        for m, r, q, Z in hits:
            tag = " <-- PSEUDOSQUARE (q^2)" if Z == q else (" <-- PSEUDOCUBE (q^3)" if Z == q * q else "")
            print(f"    m = {m:4d} (30*{m//30:2d} + {r:2d}) = {q:2d} * {Z:3d}{tag}")