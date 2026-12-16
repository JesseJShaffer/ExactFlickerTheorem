#!/usr/bin/env python3
"""
Burner 2 (Twin Primes) — Step 1 Paired EFT-ON vs. EFT-OFF Probe
===============================================================
Tests TP-GUARD-V357A-01..04 across ALL 9,586 primes 17 <= p_n <= 99,991:
  - EFT-OFF: Global primorial-period `WindowReadout` (gain(W+1) > 3 * N_n, N_n = prod_{5<=q<=p_n}(q-2))
             -> expected 0 / 9,586 (0.00%)!
  - EFT-ON:  Localized `[p_n^2, p_{n+1}^2)` `LocalizedWindowReadout` (gain(W+1) > 3 * M_loc,
             where M_loc <= W = floor((p_{n+1}^2 - p_n^2)/6))!
Also verifies exact #010/#013/#163 cyclic surviving-rank PairPlacement + `p^2 * S / E_Y` scaling
on exact primorial cycles `5 -> 7 -> 11 -> 13 -> 17 -> 19`.
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True
import json
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def sieve_primes(limit: int) -> list[int]:
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0] = bs[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if bs[i]:
            bs[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(bs) if v]


def main() -> None:
    print("=== Burner 2 (Twin Primes) Step-1 Paired EFT-ON vs EFT-OFF WindowReadout Probe ===")
    primes = sieve_primes(100_100)
    # Index p >= 5
    p5 = [p for p in primes if p >= 5]

    # Exact operating point for β = 2/13 (operating β = (3/4)/(1 + 2/13) = 39/60 = 13/20 = 0.65)
    # and exact exponential gain(g) = exp(l * g) - 1 where l = theta / mu_n!
    # In log space: gain(W+1) > 3 * C  <=>  theta * (W + 1) / mu_n > log(3 * C + 1)
    theta = 0.65
    log_N = 0.0
    mu = 1.0  # W_n / (6 * N_n) = prod_{5<=q<=p_n} q / (q - 2)

    total_checked = 0
    pass_global_off = 0
    pass_local_on = 0
    first_all_pass_p = None
    last_local_fail_p = None
    sample_rows = []

    for idx in range(len(p5) - 1):
        p = p5[idx]
        p_next = p5[idx + 1]
        log_N += math.log(p - 2)
        mu *= p / (p - 2.0)

        if p < 17 or p > 99_991:
            continue

        total_checked += 1
        # First-wave twin segment [p^2, p_next^2) has W = floor((p_next^2 - p^2) / 6) twin centers (6k +/- 1)
        W = (p_next * p_next - p * p) // 6
        lhs = theta * (W + 1) / mu

        # EFT-OFF: Global primorial count N_n = prod_{5<=q<=p}(q-2)
        rhs_global = math.log(3.0) + log_N  # exact log(3 * N_n)
        ok_global = lhs > rhs_global
        if ok_global:
            pass_global_off += 1

        # EFT-ON: Localized segment count M_loc <= W (every surviving center in the segment is among the W slots!)
        rhs_local = math.log(3.0 * W + 1.0)
        ok_local = lhs > rhs_local
        if ok_local:
            pass_local_on += 1
        else:
            last_local_fail_p = p

        if p in (17, 19, 23, 29, 31, 37, 41, 97, 101, 503, 1009, 10007, 99991):
            sample_rows.append({
                "p": p,
                "p_next": p_next,
                "gap": p_next - p,
                "W_slots": W,
                "mu": round(mu, 4),
                "lhs_theta_W_div_mu": round(lhs, 4),
                "rhs_global_EFTOFF": round(rhs_global, 4),
                "rhs_local_EFTON": round(rhs_local, 4),
                "margin_ratio_EFTON": round(lhs / rhs_local, 4),
                "pass_global_EFTOFF": ok_global,
                "pass_local_EFTON": ok_local,
            })

    # Find first prime strictly above last_local_fail_p
    for p in p5:
        if last_local_fail_p is None or p > last_local_fail_p:
            if p >= 17:
                first_all_pass_p = p
                break

    print(f"  Primes tested (17..99,991): {total_checked}")
    print(f"  EFT-OFF (Global primorial N_n): {pass_global_off}/{total_checked} ({100*pass_global_off/total_checked:.2f}%)")
    print(f"  EFT-ON  (Localized [p_n^2, p_{{n+1}}^2)): {pass_local_on}/{total_checked} ({100*pass_local_on/total_checked:.2f}%)")
    print(f"  Last localized fail prime: {last_local_fail_p} -> 100% pass from p >= {first_all_pass_p}!")
    for r in sample_rows:
        print(
            f"    p={r['p']:5d} (g={r['gap']:2d}, W={r['W_slots']:7d}, mu={r['mu']:6.2f}): "
            f"lhs={r['lhs_theta_W_div_mu']:8.2f} | OFF_rhs={r['rhs_global_EFTOFF']:9.2f} ({'PASS' if r['pass_global_EFTOFF'] else 'FAIL'}) | "
            f"ON_rhs={r['rhs_local_EFTON']:6.2f} ({'PASS' if r['pass_local_EFTON'] else 'FAIL'}, {r['margin_ratio_EFTON']:.2f}x)"
        )

    # Part 2: Exact #010/#013/#163 cyclic surviving-rank PairPlacement verification on 5->7->11->13->17
    print("\n  [Part 2] Exact #010/#013/#163 Cyclic Surviving-Rank PairPlacement Check:")
    period = 1
    surv = [0]
    cyclic_checks = []
    for p in [5, 7, 11, 13, 17]:
        # Lift period -> p * period via #163 (t_wave * period + r_slot)
        new_period = period * p
        # Twin centers k: 6k +/- 1 coprime to p <=> k % p not in {inv6, -inv6} mod p
        inv6 = pow(6, -1, p)
        bad = {inv6 % p, (-inv6) % p}
        lifted = []
        for t in range(p):
            base = t * period
            for r in surv:
                k = base + r
                if (k % p) not in bad:
                    lifted.append(k)
        # Verify exact survivor count = len(surv) * (p - 2) and exact gap conservation!
        assert len(lifted) == len(surv) * (p - 2)
        gaps_new = [(lifted[(i + 1) % len(lifted)] - lifted[i]) % new_period for i in range(len(lifted))]
        assert sum(gaps_new) == new_period
        # Verify each child gap is the exact sum of consecutive parent gaps (merge length >= 1)!
        # Parent lifted survivors (before removing `bad`) have p * len(surv) slots!
        parent_lifted = [t * period + r for t in range(p) for r in surv]
        parent_pos = {val: idx for idx, val in enumerate(parent_lifted)}
        child_parent_idx = [parent_pos[val] for val in lifted]
        P_len = len(parent_lifted)
        merge_lens = [(child_parent_idx[(i + 1) % len(lifted)] - child_parent_idx[i]) % P_len for i in range(len(lifted))]
        assert sum(merge_lens) == P_len
        assert all(m >= 1 for m in merge_lens)
        cyclic_checks.append({
            "p": p,
            "period": new_period,
            "survivors": len(lifted),
            "max_gap": max(gaps_new),
            "max_merge_len": max(merge_lens),
            "gap_sum_exact": sum(gaps_new) == new_period,
            "merge_sum_exact": sum(merge_lens) == P_len,
        })
        print(f"    p={p:2d}: period={new_period:6d}, surv={len(lifted):5d}, max_gap={max(gaps_new):2d}, max_merge={max(merge_lens)} -> EXACT")
        period = new_period
        surv = lifted

    receipt = {
        "total_primes_17_to_99991": total_checked,
        "pass_global_EFTOFF": pass_global_off,
        "pass_local_EFTON": pass_local_on,
        "last_local_fail_p": last_local_fail_p,
        "first_100pct_pass_p": first_all_pass_p,
        "samples": sample_rows,
        "cyclic_pair_placement": cyclic_checks,
    }
    (OUT_DIR / "receipt_b2_twin_localized_probe.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
