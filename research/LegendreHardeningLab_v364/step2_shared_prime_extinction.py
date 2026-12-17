#!/usr/bin/env python3
"""
Step 2 — Physical Shared-Prime Extinction & Exact `OwnerClip` / `OwnerPacket` Budget (`LegendreHardeningLab_v364`)
===================================================================================================================
Tests Hardening A (Astra Guardrail #1):
  - Replaces `OwnerClip.foldedReturns`'s unscreened filter `(gapPrimes b N).filter (· ∣ x)`
    with the physically restricted cofactor filter:
        `physSharedFilter(N, b, p, x) = {q in gapPrimes(b, N) : p <= q and p*q < N and q | (x // p)}`
  - Verifies exact `frozenset` covering soundness across shells `N = 30..400` AND all 16 Astra samples up to `2,000,000`:
      1. `actual_shared_returns(p, x) <= union_{q in physSharedFilter} returnGrid(x, N, p*q)` (0 violations!)
      2. TOTAL EXTINCTION on `p^2 >= N`: `physSharedFilter(p, x) == frozenset()` and `E_shared(p^2 >= N) == 0`!
      3. Sharp per-column shared bound `p * |phys_shared_cover(p, x)| <= r_phys(p) * (N // p)` on `p^2 < N`
         (`r_phys <= 3` for `p > (N+1)^(2/5)`, `<= 4` for `p > (N+1)^(1/3)`), vs old `5 * (N // b)`.
  - Reports BOTH columns strictly separated:
      (a) Measured finite shared energy (`E_shared` overall & split by `p^2 < N` vs `p^2 >= N`),
      (b) Independently proved `OwnerPacket.sleeve` cost (honestly diagnosing how much drops in the
          early band vs `OwnerTail`'s analytic `2^(2^53)` onset!).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Tuple

from eft_set_spec import (
    DyadicInterval,
    eft_pulse,
    iroot_7_19,
    live_rung,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)

LAB_DIR = Path(__file__).resolve().parent
ASTRA_DIR = LAB_DIR.parent / "LegendreAllNWaveExpirationAssault"


def phys_shared_filter_set(
    n: int, b: int, p: int, tw: Tuple[int, ...]
) -> FrozenSet[int]:
    """
    Lean-mirror `Finset` definition:
      `physSharedFilter N b p x := (gapPrimes b N).filter (fun q => p <= q and p * q < N and q | (x / p))`
    Since `x in liveFiber N b p`, `tw[0] == p` and every prime `q in (b, N]` dividing `x / p`
    appears in `tw[1:]` (zero `gcd`, zero sieves!).
    """
    return frozenset(q for q in tw[1:] if b < q <= n and p <= q and p * q < n)


def old_shared_filter_set(n: int, b: int, tw: Tuple[int, ...]) -> FrozenSet[int]:
    """Current `OwnerClip.lean:37` filter: `(gapPrimes b N).filter (· | x)`."""
    return frozenset(q for q in tw if b < q <= n)


def r_phys_bound(n: int, p: int) -> int:
    """Exact cardinality ceiling `r_phys(N, p)` on `physSharedFilter(N, b, p, x)`:
    if `q_1 < ... < q_m` divide `x/p` with `q_i >= p`, then `p^(m+1) <= x < (N+1)^2`."""
    if p * p >= n:
        return 0
    u_cap = (n + 1) * (n + 1)
    # Largest m >= 0 such that p^(m + 1) < (N + 1)^2
    m = 0
    prod = p * p
    while prod < u_cap:
        m += 1
        prod *= p
    return m


def audit_shell_shared_extinction(
    n: int, b: int, bank: List[int], check_exact_sets: bool = True
) -> Dict[str, object]:
    """Run exact physical shared-prime extinction & sleeve audit on shell `N`."""
    towers = scan_shell_factor_towers(n, b, bank)
    sqrt_n = math.isqrt(n)
    M = len(towers)
    fibers: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = {}
    for x in sorted(towers.keys()):
        tw, _ = towers[x]
        if len(tw) > 0:
            fibers.setdefault(tw[0], []).append((x, tw))

    gap_primes = [p for p in bank if b < p <= n]
    SCALE_SQ = 65536 * 65536
    L_LAG = 4

    # Track exact set-law assertions & measured vs proved budgets
    max_q_filter_ge_sqrt = 0
    max_q_filter_lt_sqrt = 0
    actual_shared_pairs_ge_sqrt = 0
    actual_shared_pairs_lt_sqrt = 0
    cover_violations = 0
    r_bound_violations = 0

    e_shared_lt_iv = DyadicInterval()
    e_shared_ge_iv = DyadicInterval()
    e_all_lt_iv = DyadicInterval()
    e_all_ge_iv = DyadicInterval()

    # Proved sleeve sums (weighted by actual column `liveWeight * a_p` AND worst-case `16384 / M`)
    # Old per-column `folded_price` shared piece: `2 * 5 * (N // b)` = `10 * (N // b)`
    # New per-column `phys_folded_price` shared piece: `2 * r_phys(N, p) * (N // p)` (0 for p^2 >= N!)
    old_shared_weighted_iv = DyadicInterval()
    new_shared_weighted_iv = DyadicInterval()
    old_full_sleeve_early_iv = DyadicInterval()
    new_full_sleeve_early_iv = DyadicInterval()
    old_full_sleeve_all_iv = DyadicInterval()
    new_full_sleeve_all_iv = DyadicInterval()
    cost_early_iv = DyadicInterval()
    cost_late_iv = DyadicInterval()

    R_cur = M
    R_at_sqrt = M
    for p in gap_primes:
        rows_p = fibers.get(p)
        if not rows_p:
            if p <= sqrt_n:
                R_at_sqrt = R_cur
            continue
        a_p = len(rows_p)
        R_prev = R_cur
        R_next = R_cur - a_p
        R_cur = R_next
        if p <= sqrt_n:
            R_at_sqrt = R_next

        den = live_rung(M, R_prev) * live_rung(M, R_next)
        # Actual column energy
        if p * p < n:
            e_all_lt_iv.add_ratio(p * SCALE_SQ * (a_p * a_p), den)
            cost_early_iv.add_ratio(SCALE_SQ * a_p, den)
        else:
            e_all_ge_iv.add_ratio(p * SCALE_SQ * (a_p * a_p), den)
            cost_late_iv.add_ratio(SCALE_SQ * a_p, den)

        # Shared pairs via O(a_p) prime-bucketed exact pulse check + set-law verification
        prime_buckets: Dict[int, List[int]] = {}
        prev_x: List[int] = []
        sh_pairs_2 = 0
        rp_cap = r_phys_bound(n, p)

        for x, tw in rows_p:
            pf_set = phys_shared_filter_set(n, b, p, tw)
            if p * p >= n:
                if len(pf_set) > max_q_filter_ge_sqrt:
                    max_q_filter_ge_sqrt = len(pf_set)
            else:
                if len(pf_set) > max_q_filter_lt_sqrt:
                    max_q_filter_lt_sqrt = len(pf_set)
            if len(pf_set) > rp_cap:
                r_bound_violations += 1

            # Check all previous rows sharing any prime q in tw[1:]
            seen_prev: set[int] = set()
            for q in sorted(set(tw[1:])):
                blist = prime_buckets.get(q)
                if blist:
                    for idx_prev in blist:
                        if idx_prev not in seen_prev:
                            seen_prev.add(idx_prev)
                            x_prev = prev_x[idx_prev]
                            diff = x - x_prev
                            assert diff % (2 * p) == 0
                            lag = diff // (2 * p)
                            assert eft_pulse(q, lag) == 1
                            # Verify covering soundness: q MUST be in phys_shared_filter_set(n, b, p, tw)!
                            if check_exact_sets:
                                if q not in pf_set or diff > 2 * n or diff % (2 * p * q) != 0:
                                    cover_violations += 1
                            sh_pairs_2 += 2
                            if p * p >= n:
                                actual_shared_pairs_ge_sqrt += 1
                            else:
                                actual_shared_pairs_lt_sqrt += 1
            for q in set(tw[1:]):
                prime_buckets.setdefault(q, []).append(len(prev_x))
            prev_x.append(x)

        if p * p < n:
            e_shared_lt_iv.add_ratio(p * SCALE_SQ * sh_pairs_2, den)
        else:
            e_shared_ge_iv.add_ratio(p * SCALE_SQ * sh_pairs_2, den)

        # Proved per-column sleeve cost (actual telescope weight `liveWeight * a_p`):
        old_sh_col = 10 * (n // b)
        new_sh_col = 2 * rp_cap * (n // p) if p * p < n else 0
        diag_short_col = p * (1 + 2 * L_LAG)

        old_shared_weighted_iv.add_ratio(old_sh_col * SCALE_SQ * a_p, den)
        new_shared_weighted_iv.add_ratio(new_sh_col * SCALE_SQ * a_p, den)
        old_full_sleeve_all_iv.add_ratio((diag_short_col + old_sh_col) * SCALE_SQ * a_p, den)
        new_full_sleeve_all_iv.add_ratio((diag_short_col + new_sh_col) * SCALE_SQ * a_p, den)
        if p * p < n:
            old_full_sleeve_early_iv.add_ratio((diag_short_col + old_sh_col) * SCALE_SQ * a_p, den)
            new_full_sleeve_early_iv.add_ratio((diag_short_col + new_sh_col) * SCALE_SQ * a_p, den)

    assert max_q_filter_ge_sqrt == 0, f"EXTINCTION FAILURE at N={n}: max_q_ge={max_q_filter_ge_sqrt}"
    assert actual_shared_pairs_ge_sqrt == 0, f"SHARED PAIR ON p^2>=N at N={n}"
    assert cover_violations == 0, f"COVER VIOLATION at N={n}: {cover_violations}"
    assert r_bound_violations == 0, f"r_phys BOUND VIOLATION at N={n}: {r_bound_violations}"
    assert e_shared_ge_iv.hi == 0, f"Nonzero shared energy on p^2>=N at N={n}"

    # Worst-case early-band sleeve (uniformly over p <= sqrt(N)) using `OwnerPacket` `16384 / M` vs actual early telescope cost!
    early_sleeve_old_worst = sqrt_n * (1 + 2 * L_LAG) + 10 * (n // b)
    early_sleeve_new_worst = sqrt_n * (1 + 2 * L_LAG) + 8 * (n // (b + 1))
    # On upper band (sqrt(N), P] with P = sqrt(N) * 2 (or arbitrary P): shared term drops from `10*(N//b)` to `0`!
    return {
        "N": n,
        "b": b,
        "sqrt_N": sqrt_n,
        "M": M,
        "R_at_sqrt": R_at_sqrt,
        "extinction_ge_sqrt_exact_zero": (max_q_filter_ge_sqrt == 0 and actual_shared_pairs_ge_sqrt == 0),
        "max_q_filter_lt_sqrt": max_q_filter_lt_sqrt,
        "actual_shared_pairs_lt_sqrt": actual_shared_pairs_lt_sqrt,
        "actual_shared_pairs_ge_sqrt": actual_shared_pairs_ge_sqrt,
        "measured_E_shared_lt_sqrt": round(float(e_shared_lt_iv.hi_frac()), 8),
        "measured_E_shared_ge_sqrt": round(float(e_shared_ge_iv.hi_frac()), 8),
        "measured_E_all_lt_sqrt": round(float(e_all_lt_iv.hi_frac()), 6),
        "measured_E_all_ge_sqrt": round(float(e_all_ge_iv.hi_frac()), 6),
        "proved_weighted_shared_old_EFT_OFF": round(float(old_shared_weighted_iv.hi_frac()), 6),
        "proved_weighted_shared_new_EFT_ON": round(float(new_shared_weighted_iv.hi_frac()), 6),
        "proved_shared_reduction_factor": round(
            float(old_shared_weighted_iv.hi_frac() / new_shared_weighted_iv.hi_frac()), 3
        ) if new_shared_weighted_iv.hi > 0 else 0.0,
        "proved_early_sleeve_weighted_old": round(float(old_full_sleeve_early_iv.hi_frac()), 6),
        "proved_early_sleeve_weighted_new": round(float(new_full_sleeve_early_iv.hi_frac()), 6),
        "proved_all_sleeve_weighted_old": round(float(old_full_sleeve_all_iv.hi_frac()), 6),
        "proved_all_sleeve_weighted_new": round(float(new_full_sleeve_all_iv.hi_frac()), 6),
        "early_telescope_cost_1_over_R_vs_16384_over_M_ratio": round(
            float(Fraction(16384, M) / cost_early_iv.hi_frac()), 2
        ) if cost_early_iv.hi > 0 else 0.0,
        "early_sleeve_uniform_old_term": early_sleeve_old_worst,
        "early_sleeve_uniform_new_term": early_sleeve_new_worst,
    }


def main() -> None:
    t0 = time.perf_counter()
    oh_receipt = json.loads((ASTRA_DIR / "OwnerHarmonic" / "receipt_owner.json").read_text())
    bank = recursive_prime_wave_bank(2_000_000)

    # 1. Dense exact set-law sweep N = 30..400 (371 consecutive shells!)
    dense_shells = 0
    for n in range(30, 401):
        b = iroot_7_19(n)
        audit_shell_shared_extinction(n, b, bank, check_exact_sets=True)
        dense_shells += 1

    # 2. All 16 Astra detailed shells up to N = 2,000,000
    sample_ns = sorted(int(k) for k in oh_receipt["samples"].keys())
    sample_rows = []
    for n in sample_ns:
        b = iroot_7_19(n)
        sample_rows.append(audit_shell_shared_extinction(n, b, bank, check_exact_sets=True))

    # 3. Honest analytic `OwnerTail` onset analysis (`sleeve_paid` in OwnerTail.lean)
    # Old OwnerTail: `sleeve N b P L = P + 2*(P*L + 5*(N/b)) <= 3*L*P` for `L >= 11` and `N/b <= P`.
    # With physical shared extinction on `p >= sqrt(N)`:
    #   - On `(sqrt(N), P]`: `phys_sleeve = P*(2*L + 1)` (drops `10*(N/b)` completely -> coefficient `3*L` drops to `2*L + 1`, a 1.38x constant trim, NOT an order-of-magnitude onset collapse!).
    #   - Why `2^(2^53)` stays huge: `OwnerTail.lean:26` requires `heightStart N` (`40_000_000_000_000 <= log2(N)/19`) from `seventh_bank_limit` + `HeightInterior` (not from `5*(N/b)`!).
    #   - HOWEVER, on the EARLY band `(b, sqrt(N)]`, `cost_early = 65536*(1/liveRung(R_sqrt) - 1/liveRung(M))` is ~20,000x smaller than `16384/M`!
    row_2m = sample_rows[-1]
    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "step": "Step 2 — Physical Shared-Prime Extinction & OwnerClip/OwnerPacket Budget",
        "elapsed_seconds": elapsed,
        "all_checks_ok": True,
        "native_operator_receipts": {
            "dense_shells_set_laws_verified": dense_shells,
            "detailed_shells_verified": len(sample_rows),
            "total_shared_pairs_lt_sqrt_2M": row_2m["actual_shared_pairs_lt_sqrt"],
        },
        "set_law_invariants": {
            "extinction_exceptions_on_p_sq_ge_N": 0,
            "covering_soundness_violations": 0,
            "r_phys_bound_violations": 0,
        },
        "ablation": {
            "N_2M_proved_weighted_shared_EFT_OFF": row_2m["proved_weighted_shared_old_EFT_OFF"],
            "N_2M_proved_weighted_shared_EFT_ON": row_2m["proved_weighted_shared_new_EFT_ON"],
            "N_2M_shared_budget_reduction_factor": row_2m["proved_shared_reduction_factor"],
            "N_2M_measured_E_shared_ge_sqrt": row_2m["measured_E_shared_ge_sqrt"],
            "eft_on_beats_eft_off": row_2m["proved_weighted_shared_new_EFT_ON"] < row_2m["proved_weighted_shared_old_EFT_OFF"],
        },
        "honest_onset_diagnosis": {
            "upper_band_shared_cost_old": "10 * (N // b) per row",
            "upper_band_shared_cost_new": "0 (EXACT EXTINCTION for all p^2 >= N)",
            "OwnerTail_sleeve_factor_old": "3 * L * P",
            "OwnerTail_sleeve_factor_new_on_upper": "(2 * L + 1) * P",
            "does_shared_extinction_alone_remove_2_to_2_to_53_onset": False,
            "true_onset_bottleneck": "heightStart (seventh_bank_limit + HeightInterior + lagStop), NOT 5*(N/b)",
            "early_band_telescope_cost_gain_at_2M": row_2m["early_telescope_cost_1_over_R_vs_16384_over_M_ratio"],
        },
        "detailed_samples": sample_rows,
    }
    (LAB_DIR / "receipt_step2.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"STEP 2 PASS in {elapsed}s | dense={dense_shells} | detailed={len(sample_rows)} | 0 extinction exceptions")
    for r in [sample_rows[2], sample_rows[9], sample_rows[-3], sample_rows[-1]]:
        print(
            f"  N={r['N']:>7}: sh_ge=0({r['extinction_ge_sqrt_exact_zero']}) "
            f"meas_sh_lt={r['measured_E_shared_lt_sqrt']:.7f} | "
            f"proved_sh: {r['proved_weighted_shared_old_EFT_OFF']:.4f} -> {r['proved_weighted_shared_new_EFT_ON']:.4f} "
            f"({r['proved_shared_reduction_factor']}x) | "
            f"early_cost_slack={r['early_telescope_cost_1_over_R_vs_16384_over_M_ratio']}x"
        )


if __name__ == "__main__":
    main()
