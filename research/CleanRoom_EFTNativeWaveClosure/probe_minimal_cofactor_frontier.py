#!/usr/bin/env python3
"""Find the least exact cofactor Flicker bank with a strict full-shell cap."""

from __future__ import annotations

from collections import Counter
import json
from math import isqrt
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank


ROOT = Path(__file__).resolve().parent
SHELLS = (29, 100, 210, 436, 498, 1000, 3000, 10000, 50000, 100000, 300000)


def least_source(n: int, bank: list[int]) -> int:
    for d in bank:
        if d * d > n:
            break
        if pulse(d, n):
            return d
    return n


def inspect_shell(n: int, bank: list[int]) -> dict[str, int | bool]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    head_bank = [d for d in bank if d <= z]
    head = sum(all(pulse(d, x) == 0 for d in head_bank)
               for x in range(low + 1, high + 1))
    owners = Counter()
    for p in bank:
        if p <= z:
            continue
        if p > n:
            break
        for u in range(low // p + 1, high // p + 1):
            owners[least_source(u, bank)] += 1
    count = sum(owners.values())
    k_min = None
    c_min = None
    for k in head_bank:
        count -= owners[k]
        if count < head:
            k_min, c_min = k, count
            break
    assert k_min is not None and c_min is not None
    direct = sum(1 for p in bank if z < p <= n
                 for u in range(low // p + 1, high // p + 1)
                 if all(pulse(d, u) == 0 for d in head_bank if d <= k_min))
    assert c_min == direct
    return {"N": n, "z": z, "R_z": head, "K_min": k_min, "C_K_min": c_min,
            "K_min_sq_lt_N": k_min * k_min < n,
            "K_min_le_sqrt_N": k_min <= isqrt(n),
            "K_min_cubed_lt_N_squared": k_min * k_min * k_min < n * n}


def main() -> None:
    bank = source_bank(max(SHELLS))
    rows = [inspect_shell(n, bank) for n in SHELLS]
    dense_failures = []
    dense_worst = (0, 0, 1)
    for n in range(30, 3001):
        row = inspect_shell(n, bank)
        k = row["K_min"]
        if not row["K_min_sq_lt_N"]:
            dense_failures.append(n)
        if k * k * dense_worst[2] > dense_worst[1] * n:
            dense_worst = (n, k * k, n)
    receipt = {"all_checks_ok": True,
               "carrier": "same physical open square shell and #016 floor pulse",
               "scope": "finite minimal-K search; no all-N existence claim",
               "shells": rows,
               "dense_30_to_3000": {
                   "K_min_sq_not_lt_N_count": len(dense_failures),
                   "first_failures": dense_failures[:20],
                   "worst_K_min_sq_over_N": {"N": dense_worst[0],
                                               "numerator": dense_worst[1],
                                               "denominator": dense_worst[2]}}}
    (ROOT / "minimal_cofactor_frontier_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["R_z"], row["K_min"], row["C_K_min"],
              row["K_min_sq_lt_N"])


if __name__ == "__main__":
    main()
