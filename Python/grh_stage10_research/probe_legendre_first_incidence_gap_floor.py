#!/usr/bin/env python3
"""
Exact First-Incidence-of-a-Gap & Shadow-Run Probe for Legendre (N^2, (N+1)^2).

Tests:
  1. Actual longest composite shadow run (max prime gap) inside (N^2, (N+1)^2)
     for N from 30 through 510510, compared against 2N, 2*sqrt(p) (Legendre),
     and (ln(N^2))^2 (Cramer).
  2. Full exact LPF/Species/Band breakdown of the ACTUAL longest composite run
     inside (30030^2, 30031^2) and (510510^2, 510511^2) (how much is B1<=13,
     Mid 13<p<=z3, BP2 z3<p<=N, and what is the max LPF inside the run?).
  3. Exact Combinatorial First-Incidence Floor L_first(g) for a shadow run of
     width g = 2N using:
     (a) Exact complete-block primorial rough survivor count R_W = floor(g/W)*phi(W)
         paired with MaxPrimeGapGenerator's exact ceiling cap:
           sum_{p_s < q <= q_max} ceil(g / (2q)) >= R_W   =>  p_1 >= q_max^2  (or q_max*q_next).
     (b) Tighter rough-cofactor cap: each prime q > p_s can hit AT MOST the
         number of W_s-rough odd multiples of q in [x_0, x_0 + g], roughly
         <= (phi(W_s)/W_s) * (g / q) + boundary  (actually exact max over residues!).
     (c) Compare q_max^2 vs the Legendre winning threshold N^2 = (g/2)^2!
  4. Global record prime-gap table vs First-Incidence floors and Legendre line (g/2)^2.
"""

import math
import time


def sieve_primes(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def segment_lpf(lo: int, hi: int, primes):
    length = hi - lo + 1
    lpf = [0] * length
    lim = math.isqrt(hi)
    for p in primes:
        if p > lim:
            break
        start = ((lo + p - 1) // p) * p
        if start < p * p:
            start = p * p
        idx = start - lo
        while idx < length:
            if lpf[idx] == 0:
                lpf[idx] = p
            idx += p
    return lpf


def max_gap_in_shell(N: int, primes):
    lo = N * N + 1
    hi = (N + 1) * (N + 1) - 1
    lpf = segment_lpf(lo, hi, primes)
    z3 = int(round(hi ** (1.0 / 3.0)))
    while (z3 + 1) ** 3 <= hi:
        z3 += 1
    while z3 ** 3 > hi:
        z3 -= 1

    prime_pos = [lo + i for i, v in enumerate(lpf) if v == 0]
    best_gap = 0
    best_p1 = 0
    best_p2 = 0
    for a, b in zip(prime_pos, prime_pos[1:]):
        if b - a > best_gap:
            best_gap = b - a
            best_p1, best_p2 = a, b
    # Also check left edge (lo-1 .. first prime) and right edge (last prime .. hi+1)
    left_run = (prime_pos[0] - lo) if prime_pos else (hi - lo + 1)
    right_run = (hi - prime_pos[-1]) if prime_pos else (hi - lo + 1)

    # Analyze the interior of the longest prime-to-prime gap in this shell
    odd_int = 0
    b1_cnt = 0
    mid_cnt = 0
    bp2_cnt = 0
    max_lpf_in_gap = 0
    distinct_lpfs_gt13 = set()
    if best_gap >= 2:
        for n in range(best_p1 + 1, best_p2):
            if n & 1:
                odd_int += 1
                p = lpf[n - lo]
                if p > max_lpf_in_gap:
                    max_lpf_in_gap = p
                if p <= 13:
                    b1_cnt += 1
                elif p <= z3:
                    mid_cnt += 1
                    distinct_lpfs_gt13.add(p)
                else:
                    bp2_cnt += 1
                    distinct_lpfs_gt13.add(p)

    return {
        "N": N,
        "z3": z3,
        "shell_len": 2 * N,
        "n_primes": len(prime_pos),
        "best_gap": best_gap,
        "best_p1": best_p1,
        "best_p2": best_p2,
        "left_run": left_run,
        "right_run": right_run,
        "odd_int": odd_int,
        "b1_cnt": b1_cnt,
        "mid_cnt": mid_cnt,
        "bp2_cnt": bp2_cnt,
        "max_lpf_in_gap": max_lpf_in_gap,
        "n_distinct_lpfs_gt13": len(distinct_lpfs_gt13),
    }


def first_incidence_floor_exact_primorial(g: int, stage_primes, primes):
    """
    Given a gap of width g (meaning g - 1 consecutive composites, >= floor((g-1)/2) odd composites),
    choose primorial W_s = prod(stage_primes) <= g.
    Every complete block of W_s contains EXACTLY phi(W_s) rough odd integers.
    So R_min = (g // W_s) * phi(W_s) is a 100% UNCONDITIONAL lower bound on W_s-rough
    odd slots inside ANY interval of length g (ZERO Jacobsthal vulnerability!).

    Two rigorous upper caps on how many W_s-rough odd slots a prime q > p_s can hit in length g:
      (A) Raw odd-hit cap:   H_raw(q)   = ceil(g / (2q))   (100% elementary, MaxPrimeGapGenerator)
      (B) Rough-hit cap:     H_rough(q) = exact max count of W_s-coprime odd integers in any
                             arithmetic progression of step 2q with span g:
                             bounded rigorously by ceil((g / (2q)) / W_s_odd) * phi(W_s) ... wait:
                             if m = ceil(g / (2q)) steps of 2q (gcd(2q, W_s_odd) = 1),
                             then m consecutive terms of a progression mod W_s_odd hit
                             <= floor(m / W_s_odd)*phi(W_s_odd) + min(m % W_s_odd, phi(W_s_odd))
                             (even sharper: exact max over residue classes!).
                             Wait: for m >= W_s_odd, fraction is phi(W_s_odd)/W_s_odd = 2*phi(W_s)/W_s!
                             For m < W_s_odd, trivially <= m = ceil(g / (2q)).
    Find the MINIMUM q_max needed so sum_{p_s < q <= q_max} H(q) >= R_min.
    Then ANY such gap MUST have a composite with LPF >= q_max, hence x >= q_max^2!
    (Even sharper: if q_max is forced by >= 1 hit, x >= q_max^2.)
    """
    W = 1
    phiW = 1
    for p in stage_primes:
        W *= p
        phiW *= (p - 1)
    W_odd = W // 2
    phi_odd = phiW  # since phi(2) = 1
    p_s = stage_primes[-1]

    R_min = (g // W) * phiW
    if R_min <= 0:
        return None

    # (A) Raw cap: H_raw(q) = ceil(g / (2q))
    acc_raw = 0
    q_raw = 0
    for q in primes:
        if q <= p_s:
            continue
        m = (g + 2 * q - 1) // (2 * q)
        acc_raw += m
        if acc_raw >= R_min:
            q_raw = q
            break

    # (B) Rough-progression cap: m = ceil(g / (2q)) terms of AP mod W_odd
    # Rigorous upper bound: (m // W_odd) * phi_odd + min(m % W_odd, phi_odd)
    # (and for a sharper benchmark, ideal rough density m * phi_odd / W_odd + 1)
    acc_rough_rig = 0
    q_rough_rig = 0
    acc_rough_ideal = 0.0
    q_rough_ideal = 0
    for q in primes:
        if q <= p_s:
            continue
        m = (g + 2 * q - 1) // (2 * q)
        if q_rough_rig == 0:
            h_rig = (m // W_odd) * phi_odd + min(m % W_odd, phi_odd)
            acc_rough_rig += h_rig
            if acc_rough_rig >= R_min:
                q_rough_rig = q
        if q_rough_ideal == 0:
            # Idealized rough hit count (g / (2q)) * (phi_odd / W_odd) + 1
            h_id = (g / (2.0 * q)) * (phi_odd / W_odd) + 1.0
            acc_rough_ideal += h_id
            if acc_rough_ideal >= R_min:
                q_rough_ideal = q
        if q_rough_rig and q_rough_ideal:
            break

    return {
        "p_s": p_s,
        "W": W,
        "R_min": R_min,
        "q_raw": q_raw,
        "q_rough_rig": q_rough_rig,
        "q_rough_ideal": q_rough_ideal,
    }


def main():
    t0 = time.time()
    max_P = 600000
    primes = sieve_primes(max_P)
    print(f"Sieved {len(primes)} primes <= {max_P} in {time.time()-t0:.2f}s.\n")

    # =========================================================================
    # SECTION 1: ACTUAL MAX PRIME GAP (LONGEST SHADOW RUN) INSIDE LEGENDRE 2N SHELLS
    # =========================================================================
    print("=" * 124)
    print("SECTION 1: ACTUAL LONGEST COMPOSITE SHADOW RUN (MAX PRIME GAP) INSIDE LEGENDRE SHELL (N^2, (N+1)^2)")
    print("=" * 124)
    print(
        f"{'N':>8} | {'2N':>7} | {'MaxGap':>6} | {'2N/Gap':>8} | {'Gap/(ln N^2)^2':>14} | "
        f"{'OddInt':>6} | {'B1<=13':>6} | {'Mid':>4} | {'BP2':>3} | {'MaxLPF':>6} | {'N/MaxLPF':>8} | {'DistLPF>13':>10}"
    )
    print("-" * 124)

    test_Ns = [30, 43, 210, 2310, 30030, 30031, 30032, 60060, 90090, 150150, 300300, 510510]
    for N in test_Ns:
        res = max_gap_in_shell(N, primes)
        ln2 = (math.log(N * N)) ** 2
        cramer = res["best_gap"] / ln2
        ratio = (2 * N) / res["best_gap"] if res["best_gap"] > 0 else float("inf")
        lpf_ratio = N / res["max_lpf_in_gap"] if res["max_lpf_in_gap"] > 0 else float("inf")
        print(
            f"{N:8d} | {2*N:7d} | {res['best_gap']:6d} | {ratio:8.1f} | {cramer:14.4f} | "
            f"{res['odd_int']:6d} | {res['b1_cnt']:6d} | {res['mid_cnt']:4d} | {res['bp2_cnt']:3d} | "
            f"{res['max_lpf_in_gap']:6d} | {lpf_ratio:8.2f} | {res['n_distinct_lpfs_gt13']:10d}"
        )

    # =========================================================================
    # SECTION 2: COMBINATORIAL FIRST-INCIDENCE FLOOR q_max^2 vs LEGENDRE TARGET N^2 = (g/2)^2
    # =========================================================================
    print("\n" + "=" * 124)
    print("SECTION 2: EXACT FIRST-INCIDENCE FLOOR FOR A HYPOTHETICAL ZERO-PRIME LEGENDRE SHELL (GAP g = 2N)")
    print("  Goal to PROVE Legendre via First-Incidence Floor: need forced q_max > N  (so q_max^2 > N^2)!")
    print("  Compare forced q_max (raw cap, rigorous rough cap, idealized rough cap) against N!")
    print("=" * 124)
    print(
        f"{'N':>8} | {'g=2N':>7} | {'Stage p_s':>9} | {'W_s':>7} | {'R_min':>7} | "
        f"{'q_raw':>7} | {'q_raw/N':>8} | {'q_rig':>7} | {'q_rig/N':>8} | {'q_ideal':>7} | {'q_id/N':>8}"
    )
    print("-" * 124)

    stages = [
        [2, 3, 5],
        [2, 3, 5, 7],
        [2, 3, 5, 7, 11],
        [2, 3, 5, 7, 11, 13],
        [2, 3, 5, 7, 11, 13, 17],
    ]
    for N in [30, 210, 2310, 30030, 60060, 150150, 300300, 510510]:
        g = 2 * N
        # pick largest stage with W_s <= g
        chosen = None
        for st in stages:
            W = 1
            for p in st:
                W *= p
            if W <= g:
                chosen = st
        out = first_incidence_floor_exact_primorial(g, chosen, primes)
        print(
            f"{N:8d} | {g:7d} | {out['p_s']:9d} | {out['W']:7d} | {out['R_min']:7d} | "
            f"{out['q_raw']:7d} | {out['q_raw']/N:8.4f} | {out['q_rough_rig']:7d} | {out['q_rough_rig']/N:8.4f} | "
            f"{out['q_rough_ideal']:7d} | {out['q_rough_ideal']/N:8.4f}"
        )

    # =========================================================================
    # SECTION 3: WHAT IF WE USE ALL PRIMES UP TO N (NO DOUBLE COUNT, IDEAL ROUGH DENSITY)?
    #   Check the EXACT Buchstab/Mertens gap between total rough slots and upper-prime capacity!
    # =========================================================================
    print("\n" + "=" * 124)
    print("SECTION 3: EXACT CAPACITY AUDIT — HOW MANY TOTAL HITS CAN PRIMES IN (p_s, N] MAKE IN LENGTH g = 2N?")
    print("  Compare R_min (exact W_s-rough odd slots in length 2N) against:")
    print("    (1) Raw sum_{p_s < q <= N} ceil(2N/(2q))     [raw un-deduplicated ceiling]")
    print("    (2) Exact expected 1st-owner rough hits      [sum_{p_s < q <= N} (N/q) * prod_{3<=r<q}(1-1/r)]")
    print("    (3) Actual exact zero-ghost hits on (N^2, (N+1)^2)  [= R_actual - pi_shell]")
    print("=" * 124)
    print(
        f"{'N':>8} | {'p_s':>4} | {'R_min':>8} | {'RawSum(p_s,N]':>13} | {'Raw/R_min':>9} | "
        f"{'Mertens1stOwn':>13} | {'Mert/R_min':>10} | {'Actual(R-pi)':>12} | {'Surplus pi':>10}"
    )
    print("-" * 124)
    for N in [30030, 60060, 150150, 300300, 510510]:
        g = 2 * N
        # Stage 6: W_6 = 30030, p_s = 13
        p_s = 13
        W = 30030
        phiW = 5760
        R_min = (g // W) * phiW
        raw_sum = 0
        mert_sum = 0.0
        # prod_{3<=r<=13}(1-1/r) = 5760 / 15015
        surv_prod = 5760.0 / 15015.0
        for q in primes:
            if q <= p_s:
                continue
            if q > N:
                break
            raw_sum += (g + 2 * q - 1) // (2 * q)
            # exact Mertens expected first-owner hits among N odd integers: (N/q) * prod_{3<=r<q}(1-1/r)
            mert_sum += (N / float(q)) * surv_prod
            surv_prod *= (q - 1.0) / float(q)
        # Actual counts on (N^2, (N+1)^2)
        lo = N * N + 1
        hi = (N + 1) * (N + 1) - 1
        lpf = segment_lpf(lo, hi, primes)
        actual_pi = sum(1 for v in lpf if v == 0)
        actual_rough_comp = R_min - actual_pi  # exact since N is multiple of 30030!
        print(
            f"{N:8d} | {p_s:4d} | {R_min:8d} | {raw_sum:13d} | {raw_sum/R_min:9.4f} | "
            f"{mert_sum:13.1f} | {mert_sum/R_min:10.6f} | {actual_rough_comp:12d} | {actual_pi:10d}"
        )

    # =========================================================================
    # SECTION 4: KNOWN RECORD PRIME GAPS vs LEGENDRE BOUND (g/2)^2 & FIRST-INCIDENCE SCALING
    # =========================================================================
    print("\n" + "=" * 124)
    print("SECTION 4: SELECTED REAL RECORD PRIME GAPS p1 -> p1+g vs LEGENDRE FAILURE THRESHOLD (g/2)^2")
    print("=" * 124)
    # Well-known verified prime gap records (gap, first_prime p1)
    records = [
        (6, 23),
        (14, 113),
        (20, 887),
        (34, 1327),
        (52, 19609),
        (72, 31397),
        (86, 155921),
        (112, 370261),
        (148, 2010733),
        (210, 20831323),
        (282, 436273009),
        (382, 42842283925351),
        (532, 303371455241),
        (778, 42842283925351),
        (1132, 1693182318746371),
        (1476, 1425172824437699411),
    ]
    # Remove duplicate/mistyped 382 row; use exact classic records
    records = [
        (6, 23),
        (14, 113),
        (20, 887),
        (34, 1327),
        (52, 19609),
        (72, 31397),
        (86, 155921),
        (112, 370261),
        (148, 2010733),
        (210, 20831323),
        (282, 436273009),
        (336, 3842610773),
        (464, 25056082087),
        (532, 303371455241),
        (778, 42842283925351),
        (1132, 1693182318746371),
        (1476, 1425172824437699411),
    ]
    print(f"{'Gap g':>6} | {'First p1':>22} | {'2*sqrt(p1)':>14} | {'(g/2)^2':>10} | {'Safety p1/(g/2)^2':>18} | {'g/(ln p1)^2':>11}")
    print("-" * 96)
    for g, p1 in records:
        leg_lim = 2.0 * math.sqrt(p1)
        leg_p_thresh = (g / 2.0) ** 2
        safety = p1 / leg_p_thresh
        cramer = g / (math.log(p1) ** 2)
        print(f"{g:6d} | {p1:22d} | {leg_lim:14.1f} | {leg_p_thresh:10.1f} | {safety:18.2e} | {cramer:11.4f}")

    print(f"\nCompleted in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
