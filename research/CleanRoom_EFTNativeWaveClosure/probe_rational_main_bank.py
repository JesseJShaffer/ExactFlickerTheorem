#!/usr/bin/env python3
"""Integer-rational enclosure of the uncoupled main bracket at shell cutoffs."""

from __future__ import annotations

from bisect import bisect_right
import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, source_bank
from probe_scaled_cofactor_frontier import integer_root


ROOT = Path(__file__).resolve().parent
SCALE = 1_000_000_000_000_000
CHECKPOINTS = (29, 100, 210, 436, 498, 1000, 3000, 10000,
               50000, 100000, 300000)


def prefixes(bank: list[int]) -> tuple[list[int], list[int]]:
    waves, residues = [1], [1]
    for p in bank:
        waves.append(waves[-1] * p)
        residues.append(residues[-1] * (p - 1))
    return waves, residues


def shell(n: int, bank: list[int], waves: list[int],
          residues: list[int]) -> dict[str, object]:
    high = (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    zi = bisect_right(bank, z)
    ni = bisect_right(bank, n)
    cutoffs = {
        "cube_N": max(2, cube_floor(n)),
        "seven_twentieths_N": max(2, integer_root(n ** 7, 20)),
        "adaptive_triprime_only": max(2, cube_floor(high // (z + 1))),
        "quarter_z": max(2, z // 4),
    }
    tail_upper = sum((SCALE + p - 1) // p for p in bank[zi:ni])
    rows = {}
    for name, k in cutoffs.items():
        ki = bisect_right(bank, k)
        # P(K,z) = (phi(W_z)/W_z)/(phi(W_K)/W_K).
        numerator = residues[zi] * waves[ki]
        denominator = waves[zi] * residues[ki]
        p_floor = SCALE * numerator // denominator
        assert denominator > 0
        certified = p_floor > tail_upper
        total_upper = sum((SCALE + p - 1) // p for p in bank[ki:ni])
        simple_sufficient = total_upper < SCALE
        if simple_sufficient:
            assert certified
        rows[name] = {
            "K": k, "product_lower_scaled": p_floor,
            "tail_upper_scaled": tail_upper,
            "certified_main_positive": certified,
            "scaled_lower_gap": p_floor - tail_upper,
            "reciprocal_K_to_N_upper_scaled": total_upper,
            "simple_union_bound_sufficient": simple_sufficient,
        }
    return {"N": n, "z": z, "levels": rows}


def main() -> None:
    bank = source_bank(max(CHECKPOINTS))
    waves, residues = prefixes(bank)
    checkpoints = [shell(n, bank, waves, residues) for n in CHECKPOINTS]
    names = tuple(checkpoints[0]["levels"])
    failures = {name: [] for name in names}
    simple_failures = {name: [] for name in names}
    worst = {name: None for name in names}
    for n in range(2, 3001):
        row = shell(n, bank, waves, residues)
        for name in names:
            result = row["levels"][name]
            if not result["certified_main_positive"]:
                failures[name].append(n)
            if not result["simple_union_bound_sufficient"]:
                simple_failures[name].append(n)
            gap = result["scaled_lower_gap"]
            if worst[name] is None or gap < worst[name]["scaled_lower_gap"]:
                worst[name] = {"N": n, "scaled_lower_gap": gap}
    receipt = {
        "all_checks_ok": True,
        "arithmetic": "integer floors and ceilings at common denominator 10^15",
        "claim_certified_when_positive": "product_{K<q<=z}(1-1/q) > sum_{z<p<=N}1/p",
        "scope": "finite exact rational signs; no uniform all-N result",
        "checkpoints": checkpoints,
        "dense_2_to_3000": {
            "failure_counts": {name: len(v) for name, v in failures.items()},
            "first_failures": {name: v[:20] for name, v in failures.items()},
            "simple_union_sufficient_failure_counts":
                {name: len(v) for name, v in simple_failures.items()},
            "simple_union_sufficient_first_failures":
                {name: v[:20] for name, v in simple_failures.items()},
            "smallest_scaled_lower_gaps": worst,
        },
    }
    (ROOT / "rational_main_bank_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(receipt["dense_2_to_3000"])
    for row in checkpoints:
        print(row["N"], row["levels"]["adaptive_triprime_only"]["scaled_lower_gap"])


if __name__ == "__main__":
    main()
