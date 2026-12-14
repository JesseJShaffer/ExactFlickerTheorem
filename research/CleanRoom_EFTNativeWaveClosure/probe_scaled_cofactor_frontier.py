#!/usr/bin/env python3
"""Exact physical cap at cube-root and 7/20 cofactor frontiers."""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank
from probe_minimal_cofactor_frontier import least_source


ROOT = Path(__file__).resolve().parent
SHELLS = (29, 100, 210, 436, 498, 1000, 3000, 10000, 50000,
          100000, 300000)


def integer_root(n: int, degree: int) -> int:
    lo, hi = 0, 1
    while hi ** degree <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def shell(n: int, bank: list[int]) -> dict[str, object]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    head_bank = [d for d in bank if d <= z]
    r_z = sum(all(pulse(d, x) == 0 for d in head_bank)
              for x in range(low + 1, high + 1))
    owners = Counter()
    split = {"p_le_N_half": Counter(), "p_gt_N_half": Counter()}
    near_widths = Counter()
    near_buckets = {2: Counter(), 3: Counter(), 4: Counter()}
    for p in bank:
        if p <= z:
            continue
        if p > n:
            break
        side = "p_gt_N_half" if 2 * p > n else "p_le_N_half"
        if side == "p_gt_N_half":
            s = n - p
            assert 0 <= s < p
            start = p + 2 * s + (s * s) // p
            width = 2 + ((s * s + 2 * s) // p) - ((s * s) // p)
            assert low // p == start
            assert high // p - low // p == width
            assert width in near_buckets
            near_widths[width] += 1
        for u in range(low // p + 1, high // p + 1):
            d = least_source(u, bank)
            owners[d] += 1
            split[side][d] += 1
            if side == "p_gt_N_half":
                near_buckets[width][d] += 1
    frontiers = {
        "cube_N": max(2, cube_floor(n)),
        "seven_twentieths_N": max(2, integer_root(n ** 7, 20)),
        "sqrt_z": max(2, integer_root(z, 2)),
        "quarter_z": max(2, z // 4),
        "adaptive_triprime_only": max(2, cube_floor(high // (z + 1))),
    }
    assert (z + 1) * (frontiers["adaptive_triprime_only"] + 1) ** 3 > high
    caps = {key: sum(count for d, count in owners.items() if d > k)
            for key, k in frontiers.items()}
    split_caps = {
        key: {side: sum(count for d, count in bucket.items() if d > k)
              for side, bucket in split.items()}
        for key, k in frontiers.items()}
    assert all(sum(parts.values()) == caps[key]
               for key, parts in split_caps.items())
    near_cube_by_width = {
        str(width): sum(count for d, count in bucket.items()
                        if d > frontiers["cube_N"])
        for width, bucket in near_buckets.items()
    }
    assert sum(near_cube_by_width.values()) == split_caps["cube_N"]["p_gt_N_half"]
    return {"N": n, "z": z, "R_z": r_z, "frontiers": frontiers,
            "caps": caps,
            "strict": {key: cap < r_z for key, cap in caps.items()},
            "split_caps": split_caps,
            "near_source_width_counts": {str(w): near_widths[w] for w in (2, 3, 4)},
            "near_cube_survivors_by_width": near_cube_by_width}


def main() -> None:
    bank = source_bank(max(SHELLS))
    rows = [shell(n, bank) for n in SHELLS]
    failed = {key: [] for key in rows[0]["frontiers"]}
    tight = {key: None for key in failed}
    for n in range(2, 3001):
        row = shell(n, bank)
        for key, cap in row["caps"].items():
            if cap >= row["R_z"]:
                failed[key].append(n)
            margin = row["R_z"] - cap
            if tight[key] is None or margin < tight[key][1]:
                tight[key] = (n, margin)
    receipt = {
        "all_checks_ok": True,
        "carrier": "physical N^2<x<(N+1)^2, source p in (z,N]",
        "cutoffs": "integer root N^(1/3), integer root N^(7/20), integer sqrt(z)",
        "scope": "finite exact floor-pulse cap, not a uniform proof",
        "shells": rows,
        "dense_2_to_3000": {
            "failure_counts": {key: len(v) for key, v in failed.items()},
            "first_failures": {key: v[:20] for key, v in failed.items()},
            "tightest_integer_margins": {key: {"N": v[0], "margin": v[1]}
                                         for key, v in tight.items()},
        },
    }
    (ROOT / "scaled_cofactor_frontier_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["R_z"], row["frontiers"], row["caps"])
    print(receipt["dense_2_to_3000"])


if __name__ == "__main__":
    main()
