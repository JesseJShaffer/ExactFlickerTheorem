#!/usr/bin/env python3
"""Exact quadratic-residue carry and cofactor-pulse error on late near sources."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank


ROOT = Path(__file__).resolve().parent
SHELLS = (100, 1000, 3000, 10000, 50000)


def product(values: list[int]) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def floor_sign(value: int, denominator: int) -> dict[str, int]:
    return {"floor": value // denominator,
            "sign": (value > 0) - (value < 0)}


def shell(n: int, bank: list[int], reference: dict[str, object]) -> dict[str, object]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    k = cube_floor(high // (z + 1))
    small = [d for d in bank if d <= k]
    near = [p for p in bank if z < p <= n and 2 * p > n]
    width_hist = {2: 0, 3: 0, 4: 0}
    clear_hist = {2: 0, 3: 0, 4: 0}
    phase_examples = {}
    total_width = total_clear = 0
    grid_checks = {30: 0, 210: 0}
    grid_carry_hist = {30: {0: 0}, 210: {0: 0}}
    pven_rail_pairs = {}
    for p in near:
        s = n - p
        rem = (s * s) % p
        carry = (rem + 2 * s) // p
        width = 2 + carry
        assert 0 <= rem < p and 0 <= carry <= 2
        assert carry == int(p <= rem + 2 * s) + int(2 * p <= rem + 2 * s)
        assert width == high // p - low // p
        assert width in width_hist
        clear = 0
        for u in range(low // p + 1, high // p + 1):
            x = p * u
            for anchor in grid_checks:
                tp, rp = divmod(p, anchor)
                tu, ru = divmod(u, anchor)
                grid_carry = (rp * ru) // anchor
                predicted = (anchor * tp * tu + tp * ru + rp * tu + grid_carry,
                             (rp * ru) % anchor)
                assert divmod(x, anchor) == predicted
                assert anchor * predicted[0] + predicted[1] == p * u
                grid_checks[anchor] += 1
                grid_carry_hist[anchor][grid_carry] = (
                    grid_carry_hist[anchor].get(grid_carry, 0) + 1)
            if all(pulse(d, u) == 0 for d in small):
                assert u % 12 in (1, 5, 7, 11)
                rail = f"{p % 12}:{u % 12}"
                pven_rail_pairs[rail] = pven_rail_pairs.get(rail, 0) + 1
                clear += 1
        width_hist[width] += 1
        clear_hist[width] += clear
        total_width += width
        total_clear += clear
        phase_examples.setdefault(width, {"p": p, "s": s, "square_rem": rem,
                                          "carry": carry, "clear_cofactors": clear})
        assert phase_examples[width]["carry"] == width - 2
    assert total_clear == reference["split_caps"]["adaptive_triprime_only"]["p_gt_N_half"]
    a = product([d - 1 for d in small])
    w = product(small)
    den = product(near)
    harmonic_num = sum(den // p for p in near)
    # C - H*(A/W)*sum 1/p = (C - (A/W)*sum Delta_p)
    #                         + (A/W)*(sum Delta_p - H*sum 1/p).
    common = w * den
    occupancy_num = (total_clear * w - a * total_width) * den
    square_phase_num = a * (total_width * den - 2 * n * harmonic_num)
    combined_num = total_clear * common - 2 * n * a * harmonic_num
    assert occupancy_num + square_phase_num == combined_num
    return {
        "N": n, "K": k, "z": z, "near_source_count": len(near),
        "width_histogram": {str(d): v for d, v in width_hist.items()},
        "clear_cofactor_histogram": {str(d): v for d, v in clear_hist.items()},
        "representative_quadratic_residues": phase_examples,
        "coordinate_grid_checks": {str(a): v for a, v in grid_checks.items()},
        "wave_shear_carry_histogram": {
            str(a): {str(c): v for c, v in hist.items()}
            for a, hist in grid_carry_hist.items()},
        "pven_mod12_source_cofactor_rails": pven_rail_pairs,
        "near_pair_cap": total_clear,
        "occupancy_error": floor_sign(occupancy_num, common),
        "square_phase_error": floor_sign(square_phase_num, common),
        "combined_near_error": floor_sign(combined_num, common),
    }


def main() -> None:
    bank = source_bank(max(SHELLS))
    reference = json.loads((ROOT / "scaled_cofactor_frontier_receipt.json").read_text())
    by_n = {row["N"]: row for row in reference["shells"]}
    rows = [shell(n, bank, by_n[n]) for n in SHELLS]
    receipt = {
        "all_checks_ok": True,
        "scope": "finite exact square-phase and cofactor-pulse split; no uniform error bound",
        "identity": "E_near = [C_near - density_K*sum width_p] + density_K*[sum width_p - 2N*sum 1/p]",
        "shells": rows,
    }
    (ROOT / "near_square_phase_coupling_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["near_pair_cap"], row["occupancy_error"],
              row["square_phase_error"], row["combined_near_error"])


if __name__ == "__main__":
    main()
