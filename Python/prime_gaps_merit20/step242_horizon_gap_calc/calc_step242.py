#!/usr/bin/env python3
"""Exact-integer verification of Step242 calculations through M = 100,000."""
from bisect import bisect_right
from math import gcd, isqrt
import json


def build_sieve(limit: int) -> tuple[list[int], list[int]]:
    mf = list(range(limit + 1))
    mf[0] = 0
    mf[1] = 1
    for d in range(2, isqrt(limit) + 1):
        if mf[d] == d:
            for mult in range(d * d, limit + 1, d):
                if mf[mult] == mult:
                    mf[mult] = d
    primes = [x for x in range(2, limit + 1) if mf[x] == x]
    return mf, primes


def main() -> None:
    max_m = 25000
    mf, primes = build_sieve(2 * 100000 + 500)

    # 1. Check Next-Prime Horizon Singleton Law up to M = 100,000
    res_100k = 0
    q0q1_witness_hits = 0
    q0q1_exceptions = []
    for M in range(4, 100001):
        if mf[M] == M or mf[2 * M - 3] == (2 * M - 3):
            continue
        res_100k += 1
        s = isqrt(M)
        idx0 = bisect_right(primes, s)
        q0, q1 = primes[idx0], primes[idx0 + 1]
        # Any r in [1, min(M - 3, q0*q1 - M - 1)] with M-r prime, coprime(M,r), M+r >= q0-rough
        r_lim = min(M - 3, q0 * q1 - M - 1)
        obs = []
        wit = 0
        for r in range(1, r_lim + 1):
            if mf[M - r] == (M - r) and gcd(M, r) == 1 and (mf[M + r] == (M + r) or mf[M + r] >= q0):
                if mf[M + r] == (M + r):
                    wit += 1
                else:
                    obs.append(r)
        assert len(obs) <= 1 and (not obs or obs[0] == q0 * q0 - M)
        if wit > 0:
            q0q1_witness_hits += 1
        else:
            q0q1_exceptions.append({"M": M, "q0": q0, "q1": q1, "q0_sq_minus_M": q0 * q0 - M})

    # 2. Check K_2 quotient shear == 2 and K_2 anchored-gap criterion up to M = 25,000
    res_25k = 0
    k2_gap_hits = 0
    for M in range(4, max_m + 1):
        k2_hi = (M - 1) // 3
        if M <= 500:
            for r in range(1, k2_hi + 1):
                assert (2 * M) // (M - r) == 2
        if mf[M] == M or mf[2 * M - 3] == (2 * M - 3):
            continue
        res_25k += 1
        q_cut = isqrt(M) + 1
        w_k2 = [
            r for r in range(1, k2_hi + 1)
            if mf[M - r] == (M - r) and (mf[M + r] == (M + r) or mf[M + r] >= q_cut)
        ]
        o_k2 = [r for r in w_k2 if mf[M + r] != (M + r)]
        H = k2_hi + 1
        pts = [0] + w_k2 + [H]
        max_step = max(pts[i + 1] - pts[i] for i in range(len(pts) - 1))
        blk = [0] + o_k2 + [H]
        max_clear = max(blk[i + 1] - blk[i] for i in range(len(blk) - 1))
        if max_clear > max_step:
            k2_gap_hits += 1

    print(json.dumps({
        "residual_midpoints_4_to_100000": res_100k,
        "q0_q1_next_prime_horizon_hits": q0q1_witness_hits,
        "q0_q1_exceptions": q0q1_exceptions,
        "residual_midpoints_4_to_25000": res_25k,
        "k2_subcubic_anchored_gap_hits_25k": k2_gap_hits,
    }, indent=2))


if __name__ == "__main__":
    main()
