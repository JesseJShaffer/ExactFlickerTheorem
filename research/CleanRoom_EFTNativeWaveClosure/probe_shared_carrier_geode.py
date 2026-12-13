#!/usr/bin/env python3
"""Shared K-rough shell, exact first-owner Buchstab slice, and Geode moments."""

from __future__ import annotations

from collections import Counter
from bisect import bisect_right
from math import comb
import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank
from probe_minimal_cofactor_frontier import least_source


ROOT = Path(__file__).resolve().parent
SHELLS = (29, 100, 210, 436, 498, 1000, 3000, 10000, 50000)


def clear(x: int, sources: list[int]) -> bool:
    return all(pulse(d, x) == 0 for d in sources)


def rank(x: int, sources: list[int]) -> int:
    total = 0
    for d in sources:
        if d * d > x:
            break
        total += pulse(d, x)
    return total


def factor_count(x: int, bank: list[int]) -> int:
    count = 0
    while x > 1:
        d = least_source(x, bank)
        x //= d
        count += 1
    return count


def double_late_catalog(low: int, high: int, k: int, z: int,
                        n: int, bank: list[int]) -> int:
    late = [p for p in bank if z < p <= n]
    count = 0
    for q in bank:
        if q <= k:
            continue
        if q > z:
            break
        for p in late:
            d = q * p
            first = max(p, low // d)
            last = high // d
            if first < last:
                count += bisect_right(late, last) - bisect_right(late, first)
    return count


def shell(n: int, bank: list[int], k_override: int | None = None) -> dict[str, object]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    k = cube_floor(n) if k_override is None else k_override
    assert 2 <= k <= z
    small = [d for d in bank if d <= k]
    cube = [d for d in bank if d <= z]
    proper = [d for d in bank if k < d <= n]
    rk = {x for x in range(low + 1, high + 1) if clear(x, small)}
    rz = {x for x in rk if clear(x, cube)}
    owned_lower = set()
    for q in cube:
        if q <= k:
            continue
        below_q = [d for d in cube if d < q]
        for u in range(low // q + 1, high // q + 1):
            if clear(u, below_q):
                x = q * u
                assert x in rk and x not in owned_lower
                owned_lower.add(x)
    assert rk == rz | owned_lower and not rz & owned_lower
    late_counts = Counter()
    cofactor_factors = Counter()
    near_count = far_count = 0
    for p in bank:
        if p <= z:
            continue
        if p > n:
            break
        for u in range(low // p + 1, high // p + 1):
            if clear(u, small):
                cofactor_factors[factor_count(u, bank)] += 1
                x = p * u
                assert x in rk
                late_counts[x] += 1
                if 2 * p > n:
                    near_count += 1
                else:
                    far_count += 1
    late_pairs = near_count + far_count
    assert late_pairs == sum(late_counts.values())
    assert sum(cofactor_factors.values()) == late_pairs
    assert max(cofactor_factors, default=0) <= 3
    duplicate_credit = sum(v - 1 for v in late_counts.values())
    assert len(late_counts) + duplicate_credit == late_pairs
    duplicate_rows = {x: v for x, v in late_counts.items() if v > 1}
    assert len(duplicate_rows) == duplicate_credit
    assert all(v == 2 for v in duplicate_rows.values())
    assert all(factor_count(x, bank) == 3 and
               k < least_source(x, bank) <= z and x in owned_lower
               for x in duplicate_rows)
    independent_double_late = double_late_catalog(low, high, k, z, n, bank)
    assert independent_double_late == duplicate_credit
    assert all((v == 1 and factor_count(x, bank) == 2) if x in rz
               else (x in owned_lower and factor_count(x, bank) in (3, 4))
               for x, v in late_counts.items())
    corrected_cap = late_pairs - duplicate_credit
    assert corrected_cap == len(late_counts)
    late_owner_overlap = len(late_counts.keys() & owned_lower)
    assert late_owner_overlap + len(late_counts.keys() & rz) == corrected_cap
    assert len(late_counts.keys() & rz) == cofactor_factors[1]
    ranks = Counter(rank(x, proper) for x in rk)
    assert (k + 1) * (k + 1) * (k + 1) * (k + 1) * (k + 1) * (k + 1) > high
    assert max(ranks) <= 5
    moments = [sum(comb(r, j) * count for r, count in ranks.items())
               for j in range(6)]
    b3 = moments[0] - moments[1] + moments[2] - moments[3]
    b5 = b3 + moments[4] - moments[5]
    primes = ranks[0]
    assert b5 == primes
    if k_override is not None:
        assert (z + 1) * (k + 1) ** 3 > high
        assert cofactor_factors[3] == 0 and ranks[5] == 0
        assert b3 == primes - ranks[4]
    assert len(rz) - primes <= late_pairs
    assert len(rz) - primes <= corrected_cap
    return {
        "N": n, "K": k, "z": z,
        "R_K": len(rk), "first_owner_K_to_z": len(owned_lower),
        "R_z": len(rz), "late_pair_cap_C_K": late_pairs,
        "late_union": len(late_counts), "late_duplicate_credit": duplicate_credit,
        "double_late_triprime_rows": len(duplicate_rows),
        "independent_double_late_catalog": independent_double_late,
        "duplicate_corrected_cap": corrected_cap,
        "duplicate_corrected_margin": len(rz) - corrected_cap,
        "late_owner_physical_overlap": late_owner_overlap,
        "late_near_p_gt_N_half": near_count, "late_far_p_le_N_half": far_count,
        "cofactor_bigOmega_histogram": {str(j): v for j, v in sorted(cofactor_factors.items())},
        "rank_histogram": {str(r): count for r, count in sorted(ranks.items())},
        "moments_0_to_5": moments, "B3_lower": b3, "B5_exact": b5,
        "prime_count": primes, "B3_positive": b3 > 0,
        "shared_cap_positive": len(rz) > late_pairs,
    }


def main() -> None:
    bank = source_bank(max(SHELLS))
    rows = [shell(n, bank) for n in SHELLS]
    adaptive_rows = []
    for n in (100, 1000, 3000, 10000, 50000):
        high = (n + 1) * (n + 1) - 1
        z = cube_floor(high)
        k = cube_floor(high // (z + 1))
        adaptive_rows.append(shell(n, bank, k_override=k))
    receipt = {
        "all_checks_ok": True,
        "carrier": "physical (N^2,(N+1)^2), K=floor(cuberoot(N))",
        "lower_slice": "unique LPF q in (K,z], cofactor clears prime d<q (q-powers retained)",
        "scope": "finite exact first-owner and Bonferroni tests; no all-N inference",
        "shells": rows,
        "adaptive_triprime_only_shells": adaptive_rows,
    }
    (ROOT / "shared_carrier_geode_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["K"], row["R_K"], row["R_z"],
              row["late_pair_cap_C_K"], row["B3_lower"], row["prime_count"])


if __name__ == "__main__":
    main()
