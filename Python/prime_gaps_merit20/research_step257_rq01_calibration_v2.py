#!/usr/bin/env python3
"""
Stage 3 RQ-01 & RQ-02 Exact Kernel Diagnostic Suite (v2)
Compliance:
  - GUARD-17: 100% exact-integer arithmetic (math.isqrt, bit-shifts, Fraction; ZERO floats).
  - GUARD-37 / KF-02: Separates zero-slack (z_low = isqrt(M)) from pkg-independent z_low screens.
  - Self-verifies Step255a.erdosDyadicPrimeFloor, Step253a zero-slack BijOn,
    Step248 sqaFreeLanes210 3-way partition, and Step253c Peano turnover identities.
"""

from array import array
from fractions import Fraction
import json
import math


def build_spf_table(limit: int) -> array:
    """Exact smallest-prime-factor table up to `limit` (~8 MB RAM for limit = 2,000,010)."""
    spf = array("I", range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 0
    root = math.isqrt(limit)
    for i in range(2, root + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def icbrt(n: int) -> int:
    """Exact integer floor cube root: largest x >= 0 with x^3 <= n."""
    if n <= 0:
        return 0
    lo, hi = 0, math.isqrt(n) + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def erdos_dyadic_prime_floor_exact(M: int) -> int:
    """
    Bit-for-bit match of ESZeros.Step255a.erdosDyadicPrimeFloor M:
      n := M / 2
      k_sq := (Nat.sqrt (2*n) + 1) / 2
      D_alg := (2*n + 1) * (2*n)^k_sq
      Nat.clog (2*n) ((4^(n - (2*n)/3) + D_alg - 1) / D_alg)
    Uses exact equivalence: ceil(A / D_alg) <= (2n)^k  <=>  A <= D_alg * (2n)^k.
    """
    n = M // 2
    if n < 2:
        return 0
    two_n = 2 * n
    k_sq = (math.isqrt(two_n) + 1) // 2
    exp4 = n - (two_n // 3)
    target = 1 << (2 * exp4)
    d_alg = (two_n + 1) * pow(two_n, k_sq)
    if target <= d_alg:
        return 0
    lo, hi = 0, 2 * exp4
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if target <= d_alg * pow(two_n, mid):
            hi = mid
        else:
            lo = mid
    return hi


def audit_midpoint_exact(M: int, spf: array, qr210: set[int], peano_win: int = 30) -> dict:
    two_m = 2 * M
    sqrt_m = math.isqrt(M)
    cbrt_m = icbrt(M)

    # 1. Carrier 2A: S_sub = {r = M - p : p in [M//2 + 1, M - 1] prime} (Step253d / Step253a)
    b_hi = (M - 1) // 2
    s_sub = [M - p for p in range(M // 2 + 1, M) if spf[p] == p]
    s_card = len(s_sub)
    erdos_flr = erdos_dyadic_prime_floor_exact(M)
    assert erdos_flr <= s_card, f"Step255a floor violated at M={M}"

    w_sub = sum(1 for r in s_sub if spf[M + r] == M + r)
    occ_sub = s_card - w_sub

    # Occupied 2*q_up = 6-width common-target cells of S_sub (Step250 / Step253a Option 1B)
    k_sel_card = len({(r - 1) // 6 for r in s_sub})

    # Decoupled cofactor envelopes with full upper roughness L_up*(d) = [3, d)
    # and pkg-independent lower-screen cutoffs z_low in {13, 47, icbrt(M)} vs zero-slack isqrt(M).
    env_z13 = 0
    env_z47 = 0
    env_zcbrt = 0
    env_zsqrt_zero_slack = 0
    per_owner_z47: dict[int, int] = {}

    u_start = (M + 1) if (M + 1) % 2 == 1 else (M + 2)
    for u in range(u_start, M + b_hi + 1, 2):
        d = spf[u]
        if d == u or two_m % d == 0:
            continue  # Skip primes and resonant owners d | 2M (Step253a Check 3)
        low_partner = two_m - u
        spf_low = spf[low_partner]  # For prime low_partner > M/2, spf_low == low_partner
        if spf_low > (d if d > 13 else 13):
            env_z13 += 1
        if spf_low > (d if d > 47 else 47):
            env_z47 += 1
            per_owner_z47[d] = per_owner_z47.get(d, 0) + 1
        if spf_low > (d if d > cbrt_m else cbrt_m):
            env_zcbrt += 1
        if spf_low > (d if d > sqrt_m else sqrt_m):
            env_zsqrt_zero_slack += 1

    # Verify Step253a.canonical_full_decoupled_screen_zero_slack_bijOn (slack = 0 at sqrt_m)
    assert env_zsqrt_zero_slack == occ_sub, (
        f"Zero-slack mismatch at M={M}: {env_zsqrt_zero_slack} != {occ_sub}"
    )

    # Option 1B cell-minimum cap at z_low = 47: sum_d min(|K_sel|, |Env(d; 47)|)
    cell_min_z47 = sum(min(k_sel_card, cnt) for cnt in per_owner_z47.values())

    # 2. Carrier 2B: Linear Wheel Carrier A_B = selectedRawLaneUnion M (sqaFreeLanes210 M) (Step248)
    sqa_lanes = [
        b for b in range(210)
        if math.gcd(M - b, 210) == 1
        and math.gcd(M + b, 210) == 1
        and ((M + b) % 210) not in qr210
    ]
    b_set = set(sqa_lanes)
    k2_cut = (M - 1) // 3

    # Exact closed-form linear supply sum (Step248.k2W210LaneSlice_card_exact_clipped)
    ab_closed_form = 0
    for b in sqa_lanes:
        if b == 0:
            ab_closed_form += k2_cut // 210
        elif b <= k2_cut:
            ab_closed_form += (k2_cut - b) // 210 + 1

    ab_tail_strikes = 0
    ab_pure_p2 = 0
    ab_escape = 0
    ab_iter_count = 0
    for r in range(1, k2_cut + 1):
        if (r % 210) not in b_set:
            continue
        ab_iter_count += 1
        lo_ep = M - r
        hi_ep = M + r
        # Proper tail strike <= sqrt_m on either rail (Step250.selectedTailStrikeUnion)
        lo_hit = (spf[lo_ep] < lo_ep and spf[lo_ep] <= sqrt_m)
        hi_hit = (spf[hi_ep] < hi_ep and spf[hi_ep] <= sqrt_m)
        if lo_hit or hi_hit:
            ab_tail_strikes += 1
        elif spf[hi_ep] < hi_ep:
            ab_pure_p2 += 1
        else:
            ab_escape += 1

    assert ab_iter_count == ab_closed_form, f"Step248 clipped count mismatch at M={M}"
    assert ab_tail_strikes + ab_pure_p2 + ab_escape == ab_closed_form

    # 3. Option 1A: Step236 + Step253c Peano Turnover & Odd-Owner Coprime Release on [M - W, M]
    start_m = max(6, M - peano_win)
    win_counts = []
    coprime_release_violations = 0
    prev_goldbach: set[int] | None = None

    for m in range(start_m, M + 1):
        g_m = {p for p in range(2, m + 1) if spf[p] == p and spf[2 * m - p] == 2 * m - p}
        win_counts.append(len(g_m))
        if prev_goldbach is not None:
            m_prev = m - 1
            retained = prev_goldbach & g_m
            lost = prev_goldbach - g_m
            gained = g_m - prev_goldbach
            # Verify Step253c.target_advance_witness_turnover_and_step_reserve
            assert len(g_m) + len(lost) == len(prev_goldbach) + len(gained)
            # Verify Step253c.peano_single_step_odd_owner_coprime_escape on odd lower primes
            for p in lost:
                if p % 2 == 1:
                    if math.gcd(2 * m_prev - p, 2 * m - p) != 1:
                        coprime_release_violations += 1
        prev_goldbach = g_m

    ratio_z47 = Fraction(env_z47, s_card)
    ratio_ab_occ = Fraction(ab_tail_strikes + ab_pure_p2, ab_closed_form)

    return {
        "M": M,
        "S_sub_card": s_card,
        "Erdos_Floor_Step255a": erdos_flr,
        "W_sub_winners": w_sub,
        "Occ_sub_exact": occ_sub,
        "Env_z13_pkg_indep": env_z13,
        "Env_z47_pkg_indep": env_z47,
        "CellMin_z47_pkg_indep": cell_min_z47,
        "Env_zcbrt_pkg_indep": env_zcbrt,
        "Env_z47_over_S_sub_num_den": [ratio_z47.numerator, ratio_z47.denominator],
        "SQA_Free_Lanes_210": len(sqa_lanes),
        "A_B_linear_supply": ab_closed_form,
        "A_B_tail_strikes": ab_tail_strikes,
        "A_B_pure_p2": ab_pure_p2,
        "A_B_escape_winners": ab_escape,
        "A_B_occ_ratio_num_den": [ratio_ab_occ.numerator, ratio_ab_occ.denominator],
        "Peano_30step_min_winners": min(win_counts),
        "Peano_coprime_release_violations": coprime_release_violations,
    }


def main() -> None:
    # Self-check exact Step255a benchmarks from Repair_Build_Spec_Step255_ProofIntegrity_v8.md
    assert erdos_dyadic_prime_floor_exact(200) == 1
    assert erdos_dyadic_prime_floor_exact(1000) == 17
    assert erdos_dyadic_prime_floor_exact(5550) == 111
    assert erdos_dyadic_prime_floor_exact(100000) == 1848

    benchmarks = [5550, 18754, 34642, 100000, 255256, 994009, 1000000]
    spf = build_spf_table(2 * max(benchmarks) + 10)
    qr210 = {(x * x) % 210 for x in range(210)}

    results = [audit_midpoint_exact(M, spf, qr210) for M in benchmarks]

    hdr = (
        f"{'M':>8} | {'|S_sub|':>7} | {'ErdFlr':>6} | {'OccSub':>6} | "
        f"{'Env(z47)':>8} | {'Env(M^1/3)':>10} | {'|A_B|':>6} | {'Occ(A_B)':>8} | {'MinWin30':>8}"
    )
    print("=" * len(hdr))
    print(hdr)
    print("=" * len(hdr))
    for r in results:
        occ_ab = r["A_B_tail_strikes"] + r["A_B_pure_p2"]
        print(
            f"{r['M']:>8} | {r['S_sub_card']:>7} | {r['Erdos_Floor_Step255a']:>6} | "
            f"{r['Occ_sub_exact']:>6} | {r['Env_z47_pkg_indep']:>8} | "
            f"{r['Env_zcbrt_pkg_indep']:>10} | {r['A_B_linear_supply']:>6} | "
            f"{occ_ab:>8} | {r['Peano_30step_min_winners']:>8}"
        )
    print("=" * len(hdr))

    out_path = "research_step257_rq01_calibration_v2_report.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"[OK] Exact-integer kernel calibration written to {out_path}")


if __name__ == "__main__":
    main()