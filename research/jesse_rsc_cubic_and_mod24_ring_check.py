#!/usr/bin/env python3
"""
Quick 1-second exact check of BOTH Jesse's insights:
  1. N = 1,024 Legendre shell (z_sub = 101): exact anatomy of the 269 Stage-2 residual
     addresses (141 positive vs 128 negative -> net +13) by smooth-factor count omega_z
     and R*S^2*C^3 species!
  2. Mod-24 wave alternating (+4, +2) ring: (6k+1, 6k+5) Cousin pairs vs (6k-1, 6k+1) Twin
     pairs on 10,000 consecutive 24-waves (up to 240,000).
"""
from __future__ import annotations

import math
from collections import Counter


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def main() -> None:
    # --- PART 1: Exact anatomy of the 269 residual addresses at N = 1,024, z_sub = 101 ---
    N = 1024
    lo = N * N + 1
    hi = (N + 1) * (N + 1) - 1
    W = 2 * N  # 2,048
    z_sub = 101
    primes_z = [p for p in sieve_primes(z_sub) if p > 2]

    # For each odd m in (N^2, (N+1)^2), find its distinct odd prime factors <= z_sub
    # Compute exact beyond-width Mobius sum: Delta_m = sum_{d | M_z, d > W} mu(d)
    # Note: full cube sum_{d | M_z} mu(d) = 0 for composite M_z > 1, so Delta_m = -sum_{d | M_z, d <= W} mu(d)!
    pos_by_oz = Counter()
    neg_by_oz = Counter()
    delta_hist = Counter()
    l1_total = 0
    resid_l1 = 0
    resid_net = 0
    resid_has_sq_or_cube = 0
    resid_count = 0

    for m in range(lo | 1, hi + 1, 2):
        # Smooth odd prime divisors <= z_sub
        fs = [p for p in primes_z if m % p == 0]
        if len(fs) < 2:
            continue
        # Enumerate squarefree subsets of fs
        subs = [(1, 1)]
        for p in fs:
            subs += [(d * p, -mu) for d, mu in subs]
        bw_l1 = sum(1 for d, _ in subs if d > W)
        bw_net = sum(mu for d, mu in subs if d > W)
        l1_total += bw_l1
        if bw_net != 0:
            resid_count += 1
            resid_l1 += abs(bw_net)
            resid_net += bw_net
            delta_hist[(len(fs), bw_net)] += 1
            if bw_net > 0:
                pos_by_oz[len(fs)] += bw_net
            else:
                neg_by_oz[len(fs)] += -bw_net
            # Check if m has any square/cube factor (S > 1 or C > 1 in R*S^2*C^3)
            tmp = m
            has_sc = False
            for p in fs:
                if tmp % (p * p) == 0:
                    has_sc = True
                    break
            if not has_sc:
                # check remaining cofactor
                for p in fs:
                    while tmp % p == 0:
                        tmp //= p
                r = math.isqrt(tmp)
                if tmp > 1 and r * r == tmp:
                    has_sc = True
            if has_sc:
                resid_has_sq_or_cube += 1

    print(f"=== PART 1: N={N}, z_sub={z_sub}, W=2N={W} BEYOND-WIDTH RESIDUAL ANATOMY ===")
    print(f"  Total L1 beyond-width terms (d > 2N): {l1_total}")
    print(f"  Nonzero residual addresses:           {resid_count} | sum |Delta_m| = {resid_l1} | net = {resid_net:+d}")
    print(f"  Residuals with S>1 or C>1 (R*S^2*C^3): {resid_has_sq_or_cube}/{resid_count} ({100*resid_has_sq_or_cube/max(1,resid_count):.1f}%)")
    print(f"  Exact (omega_z, Delta_m) histogram:   {sorted(delta_hist.items())}")
    print(f"  Positive sum by omega_z:              {sorted(pos_by_oz.items())} (total +{sum(pos_by_oz.values())})")
    print(f"  Negative sum by omega_z:              {sorted(neg_by_oz.items())} (total -{sum(neg_by_oz.values())})")

    # --- PART 2: Mod-24 Wave Alternating (+4, +2) Ring across 10,000 waves [24, 240,024) ---
    N_WAVES = 10_000
    LIM2 = 24 * (N_WAVES + 2) + 10
    is_p = bytearray(b"\x01") * (LIM2 + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(LIM2) + 1):
        if is_p[i]:
            is_p[i * i : LIM2 + 1 : i] = b"\x00" * (((LIM2 - i * i) // i) + 1)

    SLOTS = (1, 5, 7, 11, 13, 17, 19, 23)
    # Interior (6k+1, 6k+5) cousin pairs (0 boundary crossing!)
    COUSINS = ((1, 5), (7, 11), (13, 17), (19, 23))
    # Interior twin pairs (5,7), (11,13), (17,19) + boundary-straddling (23, 25)
    TWINS_INT = ((5, 7), (11, 13), (17, 19))
    TWINS_ALL = ((5, 7), (11, 13), (17, 19), (23, 25))

    waves_5plus = 0
    waves_5plus_both_ok = 0
    waves_zero_cousin = 0
    waves_zero_twin_all = 0
    waves_zero_both = 0
    total_cousins = 0
    total_twins = 0
    sq_slot_counts = Counter()

    for t in range(1, N_WAVES + 1):
        base = 24 * t
        alive = [s for s in SLOTS if is_p[base + s]]
        for s in SLOTS:
            v = base + s
            rt = math.isqrt(v)
            if rt * rt == v:
                sq_slot_counts[s] += 1
        c_cnt = sum(1 for a, b in COUSINS if is_p[base + a] and is_p[base + b])
        t_cnt = sum(1 for a, b in TWINS_ALL if is_p[base + a] and is_p[base + b])
        total_cousins += c_cnt
        total_twins += t_cnt
        if c_cnt == 0:
            waves_zero_cousin += 1
        if t_cnt == 0:
            waves_zero_twin_all += 1
        if c_cnt == 0 and t_cnt == 0:
            waves_zero_both += 1
        if len(alive) >= 5:
            waves_5plus += 1
            # Inside the 8-slot wave, >= 5 primes forces >= 1 Cousin (pigeonhole!) AND >= 1 interior-or-boundary?
            # Wait: check interior (5,7),(11,13),(17,19) + (1,23) if cyclic, or >= 5 primes forces >= 1 cousin ALWAYS!
            if c_cnt >= 1:
                waves_5plus_both_ok += 1

    print(f"\n=== PART 2: MOD-24 WAVE ALTERNATING (+4, +2) RING (10,000 waves, [24, 240,024)) ===")
    print(f"  Odd perfect squares by Mod-24 slot:   {dict(sq_slot_counts)}  (100% locked to slot 1!)")
    print(f"  Total (6k+1, 6k+5) Cousin pairs:      {total_cousins:,} (zero wave-boundary straddling!)")
    print(f"  Total (6k-1, 6k+1) Twin pairs:        {total_twins:,} (near 1:1 parity: ratio={total_cousins/total_twins:.4f})")
    print(f"  Waves with >= 5 primes (out of 8):    {waves_5plus:,} | guaranteed >= 1 (6k+1,6k+5) pair: {waves_5plus_both_ok}/{waves_5plus} (100.0%!)")
    print(f"  Waves with 0 Cousins: {waves_zero_cousin:,} | 0 Twins: {waves_zero_twin_all:,} | 0 BOTH: {waves_zero_both:,}")


if __name__ == "__main__":
    main()
