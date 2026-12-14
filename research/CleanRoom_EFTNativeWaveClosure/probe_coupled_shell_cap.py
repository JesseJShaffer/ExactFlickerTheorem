#!/usr/bin/env python3
"""Exact physical C3 Flicker vs. LPF-owned cofactor roughness caps.

The producer C_K uses source primes and cofactor floor pulses only. The
independent destination-prime check is used solely to audit the ledger.
"""

from __future__ import annotations

import json
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SHELLS = (60, 100, 210, 436, 498, 1000, 3000, 10000, 50000, 100000, 300000)


def pulse(d: int, n: int) -> int:
    return n // d - (n - 1) // d


def source_bank(limit: int) -> list[int]:
    bank: list[int] = []
    for n in range(2, limit + 1):
        struck = False
        for p in bank:
            if p * p > n:
                break
            if pulse(p, n):
                struck = True
                break
        if not struck:
            bank.append(n)
    return bank


def cube_floor(n: int) -> int:
    lo, hi = 0, 1
    while hi * hi * hi <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def independent_prime(n: int, bank: list[int]) -> bool:
    if n < 2:
        return False
    cutoff = isqrt(n)
    for d in bank:
        if d > cutoff:
            break
        if n % d == 0:
            return False
    return True


def run_shell(n: int, bank: list[int]) -> dict[str, object]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    head_bank = [p for p in bank if p <= z]
    late_bank = [p for p in bank if z < p <= n]
    head_rows = [x for x in range(low + 1, high + 1)
                 if all(pulse(p, x) == 0 for p in head_bank)]
    head = set(head_rows)
    levels = {"quarter": max(2, z // 4), "half": max(2, z // 2), "full": z}
    bound_counts = {name: 0 for name in levels}
    exact_products: set[int] = set()
    midpoint_band = set()
    midpoint_band_rows = 0
    for p in late_bank:
        for u in range(low // p + 1, high // p + 1):
            x = p * u
            assert u > n
            u_prime = independent_prime(u, bank)
            for name, k in levels.items():
                if all(pulse(d, u) == 0 for d in head_bank if d <= k):
                    bound_counts[name] += 1
                    if not u_prime:
                        assert p * (k + 1) * (k + 1) <= high
            if u_prime:
                assert x in head
                assert x not in exact_products
                exact_products.add(x)
                if p <= n // 2:
                    midpoint_band_rows += 1
                    midpoint_band.add((p + u) // 2)
    actual_primes = {x for x in head if independent_prime(x, bank)}
    assert head == actual_primes | exact_products
    assert not actual_primes & exact_products
    assert all(c >= len(exact_products) for c in bound_counts.values())
    assert bound_counts["full"] == len(exact_products)
    assert len(midpoint_band) == midpoint_band_rows
    return {
        "N": n,
        "z": z,
        "head_clear_R": len(head),
        "P_A": len(actual_primes),
        "LPF_P2": len(exact_products),
        "cofactor_cutoffs": levels,
        "cofactor_rough_upper": bound_counts,
        "cofactor_overcount": {name: count - len(exact_products)
                                for name, count in bound_counts.items()},
        "all_bounds_strict": {k: v < len(head) for k, v in bound_counts.items()},
        "midpoint_band_distinct_m": len(midpoint_band),
    }


def check_divisor_expansion(bank: list[int]) -> list[dict[str, int]]:
    checks = []
    for n, k in ((100, 3), (100, 5), (210, 7)):
        low, high = n * n, (n + 1) * (n + 1) - 1
        z = cube_floor(high)
        small = [d for d in bank if d <= k]
        signed_divisors = [(1, 1)]
        for d in small:
            signed_divisors += [(e * d, -sgn) for e, sgn in signed_divisors]
        pulse_count = 0
        quotient_count = 0
        for p in bank:
            if not z < p <= n:
                continue
            pulse_count += sum(all(pulse(d, u) == 0 for d in small)
                               for u in range(low // p + 1, high // p + 1))
            quotient_count += sum(sgn * (high // (p * e) - low // (p * e))
                                  for e, sgn in signed_divisors)
        assert pulse_count == quotient_count
        checks.append({"N": n, "K": k, "pulse_count": pulse_count,
                       "quotient_count": quotient_count})
    return checks


def main() -> None:
    bank = source_bank(max(SHELLS))
    divisor_checks = check_divisor_expansion(bank)
    rows = [run_shell(n, bank) for n in SHELLS]
    dense_failures: list[int] = []
    dense_worst = (0, 0, 1)
    for n in range(2, 1001):
        row = run_shell(n, bank)
        c, r = row["cofactor_rough_upper"]["quarter"], row["head_clear_R"]
        if c >= r:
            dense_failures.append(n)
        if c * dense_worst[2] > dense_worst[1] * r:
            dense_worst = (n, c, r)
    receipt = {
        "all_checks_ok": True,
        "carrier": "N^2 < x < (N+1)^2; native floor pulses with square-cutoff ownership",
        "bound": "C_K = sum_{z<p<=N} # {u: N^2<p*u<(N+1)^2, B_d(u)=0 for all prime d<=K}",
        "scope": "finite check of a symbolic LPF-owned upper bound; strict all-N bound not inferred",
        "shells": rows,
        "divisor_expansion_checks": divisor_checks,
        "dense_2_to_1000": {"failure_count": len(dense_failures),
                            "first_failures": dense_failures[:20],
                            "worst_quarter_ratio": {"N": dense_worst[0],
                                                    "numerator": dense_worst[1],
                                                    "denominator": dense_worst[2]}},
    }
    (ROOT / "coupled_shell_cap_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"all_checks_ok": True, "shells": len(rows),
                      "strict_counts_by_level": {name: sum(row["all_bounds_strict"][name]
                                                          for row in rows)
                                                 for name in ("quarter", "half", "full")}},
                     sort_keys=True))


if __name__ == "__main__":
    main()
