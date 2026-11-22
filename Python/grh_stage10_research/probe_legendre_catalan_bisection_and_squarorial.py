#!/usr/bin/env python3
"""
Exact pre-flight probe for Legendre 2N shells (N^2, (N+1)^2) starting at N = 30030 (13#)
and moving outward:
  1. Exact zero-ghost LPF/RSC composite vs prime counts, ExactSpecies14 (verifying SQ=0).
  2. Canonical Catalan weights:
     - Signed Catalan:   c(n) = chi_4(n) / n^2  (CatalanWeightingFunctions.catalanWeightQ)
     - Unsigned Catalan: a(n) = 1_{n odd} / n^2 (5UP_Catalan_Weights Section 5, A_tau = W^+ + W^-)
     - Mod-4 split:      W^+(N) (n = 1 mod 4) and W^-(N) (n = 3 mod 4)
     - Full 1/n^2 (all integers in (N^2, (N+1)^2))
  3. Bisection for convergence:
     - Stage-6 (W_6 = 30030, primes <= 13) vs Mid (13 < p <= z3) vs BP2 (z3 < p <= N, zero self-overlap)
     - LPF-cutoff convergence curve F_A(B; N) for B in {3, 5, 7, 11, 13, 19, 31, 100, N^{1/4}, N^{1/3}, N^{1/2}, N^{2/3}, N}
     - Outward cumulative Catalan mass starting at N_0 = 30030
  4. Squarorial translation applied to channels of N:
     - Exact p | N => p^2 | N^2 dual-band & carry lock: (N^2 + t) % p^2 = t % p^2
     - Exact 2*phi(N) survivor count from N's own prime channels
     - Shell translation N -> N + W and N -> N + W^2 phase lock
     - Comparison across N = k*30030 (exact Squarorial anchor) vs N = 30030 + m (moving outward)
"""

import math
import time
from collections import defaultdict


def sieve_primes(limit: int):
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def segment_lpf(lo: int, hi: int, primes):
    """
    Exact least prime factor (minFac) for every integer n in [lo, hi].
    Assumes primes contains all primes <= isqrt(hi).
    For prime n, lpf[n - lo] == 0 (meaning n itself is prime, since n >= 2).
    """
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


def classify_exact_species_odd(n: int, lpf_val: int, primes):
    """Classify odd integer n >= 3 into canonical ExactSpecies14 (13 non-unit species)."""
    if lpf_val == 0:
        return "P_A"
    # Factor completely starting from known lpf
    m = n
    k = j = j0 = ell = s = B = 0
    p = lpf_val
    # peel p
    e = 0
    while m % p == 0:
        m //= p
        e += 1
    exps = [e]
    # trial divide remaining small factors up to sqrt(m) using prime table
    for q in primes:
        if q <= p:
            continue
        if q * q > m:
            break
        if m % q == 0:
            e = 0
            while m % q == 0:
                m //= q
                e += 1
            exps.append(e)
    if m > 1:
        exps.append(1)

    for e in exps:
        if e == 1:
            k += 1
        elif e % 2 == 0:
            j += 1
            j0 += 1
            B += e // 2
        elif e == 3:
            ell += 1
        else:
            # odd e >= 5: shared SQ/C -> e = 3 + 2*((e-3)//2)
            j += 1
            ell += 1
            s += 1
            B += (e - 3) // 2

    # Canonical classify5Tuple
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if B == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def analyze_shell(N: int, primes, do_species: bool = False):
    lo = N * N + 1
    hi = (N + 1) * (N + 1) - 1  # = N^2 + 2N; length = 2N
    assert hi - lo + 1 == 2 * N
    lpf = segment_lpf(lo, hi, primes)

    # Cube-root horizon z3 for BP2 zero-overlap boundary: hi < (z3 + 1)^3
    z3 = int(round(hi ** (1.0 / 3.0)))
    while (z3 + 1) ** 3 <= hi:
        z3 += 1
    while z3 ** 3 > hi:
        z3 -= 1

    # Totals
    odd_total = 0
    odd_primes = 0
    odd_comp = 0
    all_comp = 0

    A_all = 0.0
    A_prime = 0.0
    A_comp = 0.0
    A_full_all = 0.0
    A_full_comp = 0.0

    W_all = 0.0
    W_prime = 0.0
    W_comp = 0.0
    Wp_all = 0.0
    Wp_prime = 0.0
    Wm_all = 0.0
    Wm_prime = 0.0

    # Bisection bands on odd integers:
    # B1_13: odd LPF in {3,5,7,11,13} (Stage 6, W_6 = 30030)
    # B2_mid: 13 < LPF <= z3
    # B2_bp2: z3 < LPF <= N (pure zero-overlap semiprimes)
    A_b1 = 0.0
    A_mid = 0.0
    A_bp2 = 0.0
    c_b1 = 0
    c_mid = 0
    c_bp2 = 0
    W_b1 = 0.0
    W_mid = 0.0
    W_bp2 = 0.0

    # Cutoffs for convergence curve
    cutoffs = sorted(
        set(
            c
            for c in [
                3,
                5,
                7,
                11,
                13,
                19,
                31,
                100,
                int(round(N ** 0.25)),
                int(round(N ** (1.0 / 3.0))),
                math.isqrt(N),
                z3,
                N // 2,
                N,
            ]
            if 3 <= c <= N
        )
    )
    lpf_A_by_cutoff = {c: 0.0 for c in cutoffs}
    lpf_cnt_by_cutoff = {c: 0 for c in cutoffs}

    # Channels of N (prime divisors of N)
    N_ch_all_elim = 0
    N_ch_odd_elim = 0
    N_ch_A_elim = 0.0

    species_cnt = defaultdict(int)
    species_A = defaultdict(float)
    species_W = defaultdict(float)

    for idx, p in enumerate(lpf):
        n = lo + idx
        inv_n2 = 1.0 / (float(n) * float(n))
        A_full_all += inv_n2
        if math.gcd(n, N) > 1:
            N_ch_all_elim += 1
        if p != 0:
            all_comp += 1
            A_full_comp += inv_n2
        if n & 1:
            odd_total += 1
            A_all += inv_n2
            sgn = 1.0 if (n & 3) == 1 else -1.0
            w = sgn * inv_n2
            W_all += w
            if sgn > 0:
                Wp_all += inv_n2
            else:
                Wm_all += inv_n2
            if math.gcd(n, N) > 1:
                N_ch_odd_elim += 1
                N_ch_A_elim += inv_n2

            if p == 0:
                odd_primes += 1
                A_prime += inv_n2
                W_prime += w
                if sgn > 0:
                    Wp_prime += inv_n2
                else:
                    Wm_prime += inv_n2
                if do_species:
                    species_cnt["P_A"] += 1
                    species_A["P_A"] += inv_n2
                    species_W["P_A"] += w
            else:
                odd_comp += 1
                A_comp += inv_n2
                W_comp += w
                if p <= 13:
                    A_b1 += inv_n2
                    c_b1 += 1
                    W_b1 += w
                elif p <= z3:
                    A_mid += inv_n2
                    c_mid += 1
                    W_mid += w
                else:
                    A_bp2 += inv_n2
                    c_bp2 += 1
                    W_bp2 += w
                for c in cutoffs:
                    if p <= c:
                        lpf_A_by_cutoff[c] += inv_n2
                        lpf_cnt_by_cutoff[c] += 1
                if do_species:
                    sp = classify_exact_species_odd(n, p, primes)
                    species_cnt[sp] += 1
                    species_A[sp] += inv_n2
                    species_W[sp] += w

    return {
        "N": N,
        "z3": z3,
        "odd_total": odd_total,
        "odd_primes": odd_primes,
        "odd_comp": odd_comp,
        "all_comp": all_comp,
        "A_all": A_all,
        "A_prime": A_prime,
        "A_comp": A_comp,
        "A_full_all": A_full_all,
        "A_full_comp": A_full_comp,
        "W_all": W_all,
        "W_prime": W_prime,
        "W_comp": W_comp,
        "Wp_all": Wp_all,
        "Wp_prime": Wp_prime,
        "Wm_all": Wm_all,
        "Wm_prime": Wm_prime,
        "A_b1": A_b1,
        "A_mid": A_mid,
        "A_bp2": A_bp2,
        "c_b1": c_b1,
        "c_mid": c_mid,
        "c_bp2": c_bp2,
        "W_b1": W_b1,
        "W_mid": W_mid,
        "W_bp2": W_bp2,
        "cutoffs": cutoffs,
        "lpf_A_by_cutoff": lpf_A_by_cutoff,
        "lpf_cnt_by_cutoff": lpf_cnt_by_cutoff,
        "N_ch_all_elim": N_ch_all_elim,
        "N_ch_odd_elim": N_ch_odd_elim,
        "N_ch_A_elim": N_ch_A_elim,
        "species_cnt": dict(species_cnt),
        "species_A": dict(species_A),
        "species_W": dict(species_W),
    }


def euler_phi(n: int) -> int:
    res = n
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            res = res // d * (d - 1)
        d += 1 if d == 2 else 2
    if m > 1:
        res = res // m * (m - 1)
    return res


def prime_factors(n: int):
    facs = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        facs.append(m)
    return facs


def main():
    t0 = time.time()
    max_N = 510510
    print(f"Sieving base primes up to {max_N}...")
    primes = sieve_primes(max_N)
    print(f"Found {len(primes)} primes in {time.time() - t0:.2f}s.\n")

    # =========================================================================
    # SECTION 1: MULTI-SCALE LEGENDRE 2N SHELLS (PRIMORIAL ANCHORS & OUTWARD)
    # =========================================================================
    print("=" * 118)
    print("SECTION 1: LEGENDRE 2N SHELL (N^2, (N+1)^2) — EXACT COUNTS, UNSIGNED CATALAN A(n)=1_odd/n^2, SIGNED W(n)=chi4(n)/n^2")
    print("=" * 118)
    header = (
        f"{'N':>8} | {'2N':>7} | {'pi_sh':>6} | {'C_odd/N':>9} | {'A_comp/A':>9} | "
        f"{'A_pr/A':>9} | {'1/ln(N)':>9} | {'A_pr/A*lnN':>10} | {'N^3*A_all':>9} | {'sgn(W_pr)':>9} | {'W_pr/A_pr':>9}"
    )
    print(header)
    print("-" * len(header))

    anchors = [30, 43, 210, 2310, 30030, 30031, 30032, 30033, 30035, 30060, 60060, 90090, 150150, 300300, 510510]
    results = {}
    for N in anchors:
        r = analyze_shell(N, primes, do_species=(N == 30030))
        results[N] = r
        rho_cnt = r["odd_comp"] / r["odd_total"]
        rho_A = r["A_comp"] / r["A_all"]
        pr_A = r["A_prime"] / r["A_all"]
        inv_ln = 1.0 / math.log(N)
        scaled_gap = pr_A * math.log(N)
        n3A = (N ** 3) * r["A_all"]
        w_ratio = r["W_prime"] / r["A_prime"] if r["A_prime"] > 0 else 0.0
        sgn_str = "+" if r["W_prime"] > 0 else ("-" if r["W_prime"] < 0 else "0")
        print(
            f"{N:8d} | {2*N:7d} | {r['odd_primes']:6d} | {rho_cnt:9.6f} | {rho_A:9.6f} | "
            f"{pr_A:9.6f} | {inv_ln:9.6f} | {scaled_gap:10.6f} | {n3A:9.6f} | {sgn_str:>9} | {w_ratio:+9.5f}"
        )

    # =========================================================================
    # SECTION 2: MOD-4 POSITIVE/NEGATIVE CATALAN SPLIT (W^+ AND W^-)
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 2: SIGNED CATALAN W(N) = W^+(N) - W^-(N) vs UNSIGNED A(N) = W^+(N) + W^-(N)")
    print("=" * 118)
    print(
        f"{'N':>8} | {'N%4':>3} | {'W_all':>13} | {'W_comp':>13} | {'W_prime':>13} | "
        f"{'Wp_pr/Wp_all':>12} | {'Wm_pr/Wm_all':>12}"
    )
    print("-" * 92)
    for N in [30030, 30031, 30032, 30033, 30035, 30060, 60060, 90090, 150150, 300300, 510510]:
        r = results[N]
        print(
            f"{N:8d} | {N%4:3d} | {r['W_all']:+13.5e} | {r['W_comp']:+13.5e} | {r['W_prime']:+13.5e} | "
            f"{r['Wp_prime']/r['Wp_all']:12.6f} | {r['Wm_prime']/r['Wm_all']:12.6f}"
        )

    # =========================================================================
    # SECTION 3: STAGE-6 (W_6 = 30030) THREE-BAND BISECTION (B1 <= 13, MID, BP2)
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 3: EXACT ZERO-GHOST STAGE-6 (W_6=30030, p<=13) + CUBE-ROOT (z3) THREE-BAND BISECTION")
    print("  Exact theoretical B1 odd-fraction on complete 30030-blocks = 9255 / 15015 = 0.616383616...")
    print("=" * 118)
    print(
        f"{'N':>8} | {'z3':>5} | {'A_B1/A':>9} | {'A_mid/A':>9} | {'A_BP2/A':>9} | {'A_pr/A':>9} | "
        f"{'BP2/(BP2+pr)':>12} | {'|A_B1/A - 9255/15015|':>21}"
    )
    print("-" * 102)
    b1_exact = 9255.0 / 15015.0
    for N in [30030, 30031, 30032, 30035, 30060, 60060, 90090, 150150, 300300, 510510]:
        r = results[N]
        fb1 = r["A_b1"] / r["A_all"]
        fmid = r["A_mid"] / r["A_all"]
        fbp2 = r["A_bp2"] / r["A_all"]
        fpr = r["A_prime"] / r["A_all"]
        bp2_share = r["A_bp2"] / (r["A_bp2"] + r["A_prime"])
        print(
            f"{N:8d} | {r['z3']:5d} | {fb1:9.6f} | {fmid:9.6f} | {fbp2:9.6f} | {fpr:9.6f} | "
            f"{bp2_share:12.6f} | {abs(fb1 - b1_exact):21.3e}"
        )

    # =========================================================================
    # SECTION 4: LPF BISECTION CONVERGENCE CURVE F_A(B; N) = (1/A_all) * sum_{3<=p<=B} A_p(N)
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 4: EXACT ZERO-GHOST LPF-CHANNEL BISECTION CONVERGENCE CURVE F_A(B; N) AT N = 30030 & 300300")
    print("=" * 118)
    for N in [30030, 300300]:
        r = results[N]
        print(f"\n  --- N = {N} (z3 = {r['z3']}, total odd = {r['odd_total']}, primes = {r['odd_primes']}) ---")
        print(f"  {'Cutoff B':>10} | {'Cnt<=B':>8} | {'F_A(B;N)':>10} | {'1-F_A(B;N)':>10} | {'RemComp(B<p<=N)':>15} | {'ExactWheel 1-prod(1-1/p)':>24}")
        # exact odd wheel fraction 1 - prod_{3<=p<=B}(1-1/p)
        for c in r["cutoffs"]:
            fa = r["lpf_A_by_cutoff"][c] / r["A_all"]
            rem_total = 1.0 - fa
            rem_comp = (r["A_comp"] - r["lpf_A_by_cutoff"][c]) / r["A_all"]
            wheel_surv = 1.0
            for p in primes:
                if p == 2:
                    continue
                if p > c:
                    break
                wheel_surv *= (p - 1.0) / p
            print(
                f"  {c:10d} | {r['lpf_cnt_by_cutoff'][c]:8d} | {fa:10.6f} | {rem_total:10.6f} | "
                f"{rem_comp:15.6f} | {1.0 - wheel_surv:24.6f}"
            )

    # =========================================================================
    # SECTION 5: SQUARORIAL LOCK ON CHANNELS OF N (p | N => p^2 | N^2)
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 5: SQUARORIAL TRANSLATION & CHANNELS OF N (p | N => (N^2 + t) % p^2 = t % p^2)")
    print("=" * 118)
    print(
        f"{'N':>8} | {'prime facs(N)':>22} | {'2*phi(N)':>8} | {'ExactSurv_N':>11} | "
        f"{'Match?':>6} | {'SqLock_p^2?':>11} | {'N_ch_odd_A/A':>12}"
    )
    print("-" * 98)
    for N in [30, 43, 210, 2310, 30030, 30031, 30032, 30060, 60060, 300300, 510510]:
        r = results[N]
        pf = prime_factors(N)
        phi2 = 2 * euler_phi(N)
        exact_surv = 2 * N - r["N_ch_all_elim"]
        # Verify p^2 | N^2 lock for every p | N on sample offsets
        sq_lock_ok = all(
            ((N * N + t) % (p * p) == t % (p * p)) and (((N * N + t) // p) % p == (t // p) % p)
            for p in pf
            for t in (1, p, p * p, 2 * p + 1, 2 * N)
        )
        pf_str = "*".join(str(x) for x in pf)
        print(
            f"{N:8d} | {pf_str:>22} | {phi2:8d} | {exact_surv:11d} | "
            f"{str(phi2 == exact_surv):>6} | {str(sq_lock_ok):>11} | {r['N_ch_A_elim']/r['A_all']:12.6f}"
        )

    # =========================================================================
    # SECTION 6: OUTWARD CUMULATIVE CONVERGENCE STARTING AT N_0 = 30030
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 6: OUTWARD CUMULATIVE CATALAN CONVERGENCE STARTING AT N_0 = 30030 (CONSECUTIVE SHELLS N = 30030..30079)")
    print("=" * 118)
    cum_A_all = 0.0
    cum_A_comp = 0.0
    cum_A_pr = 0.0
    cum_W_all = 0.0
    cum_W_comp = 0.0
    cum_W_pr = 0.0
    print(f"{'K shells':>8} | {'N_end':>6} | {'cum_A_all':>13} | {'cum_A_comp':>13} | {'cum_A_pr':>13} | {'cum_A_comp/all':>14} | {'cum_W_pr':>13}")
    print("-" * 98)
    for k in range(1, 51):
        N_cur = 30030 + k - 1
        r = results[N_cur] if N_cur in results else analyze_shell(N_cur, primes, do_species=False)
        cum_A_all += r["A_all"]
        cum_A_comp += r["A_comp"]
        cum_A_pr += r["A_prime"]
        cum_W_all += r["W_all"]
        cum_W_comp += r["W_comp"]
        cum_W_pr += r["W_prime"]
        if k in (1, 2, 3, 5, 10, 20, 30, 50):
            print(
                f"{k:8d} | {N_cur:6d} | {cum_A_all:13.6e} | {cum_A_comp:13.6e} | {cum_A_pr:13.6e} | "
                f"{cum_A_comp/cum_A_all:14.8f} | {cum_W_pr:+13.5e}"
            )

    # =========================================================================
    # SECTION 7: EXACT 13-SPECIES CATALAN LEDGER ON (30030^2, 30031^2)
    # =========================================================================
    print("\n" + "=" * 118)
    print("SECTION 7: EXACT 13-SPECIES (ZERO-GHOST) CATALAN LEDGER ON (30030^2, 30031^2) — VERIFYING SQ_A = SQ_B = SQ_SQ = 0")
    print("=" * 118)
    r30 = results[30030]
    order = ["P_A", "P_B", "SQ_A", "SQ_B", "SQ_SQ", "C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "P_SQ", "P_C", "SQ_C", "P_SQ_C"]
    print(f"{'Species':>10} | {'Count':>7} | {'% of odd':>9} | {'A_sp':>13} | {'A_sp/A_all':>10} | {'W_sp':>13}")
    print("-" * 78)
    tot_cnt = 0
    tot_A = 0.0
    tot_W = 0.0
    for sp in order:
        c = r30["species_cnt"].get(sp, 0)
        a = r30["species_A"].get(sp, 0.0)
        w = r30["species_W"].get(sp, 0.0)
        tot_cnt += c
        tot_A += a
        tot_W += w
        print(f"{sp:>10} | {c:7d} | {100.0*c/r30['odd_total']:8.4f}% | {a:13.6e} | {a/r30['A_all']:10.6f} | {w:+13.5e}")
    print("-" * 78)
    print(f"{'TOTAL':>10} | {tot_cnt:7d} | {100.0*tot_cnt/r30['odd_total']:8.4f}% | {tot_A:13.6e} | {tot_A/r30['A_all']:10.6f} | {tot_W:+13.5e}")
    print(f"Reconciliation diff: |tot_cnt - odd_total| = {abs(tot_cnt - r30['odd_total'])}, |tot_A - A_all| = {abs(tot_A - r30['A_all']):.3e}")

    print(f"\nCompleted in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
