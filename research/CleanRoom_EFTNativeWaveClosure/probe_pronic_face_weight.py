#!/usr/bin/env python3
"""Test the corrected endpoint-zero shell face on physical Flicker rows."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank


ROOT = Path(__file__).resolve().parent
SHELLS = (100, 1000, 3000, 10000, 50000)
SCALE = 1_000_000_000


def product(values: list[int]) -> int:
    result = 1
    for x in values:
        result *= x
    return result


def shell(n: int, bank: list[int], squared: bool) -> dict[str, object]:
    low, top = n * n, (n + 1) * (n + 1)
    high = top - 1
    z = cube_floor(high)
    k = cube_floor(high // (z + 1))
    head = [p for p in bank if p <= z]
    small = [p for p in head if p <= k]
    late = [p for p in bank if z < p <= n]
    def weight(x: int) -> int:
        face = (x - low) * (top - x)
        return face * face if squared else face
    assert weight(low) == 0 and weight(top) == 0
    assert all(weight(x) > 0 for x in range(low + 1, top))
    h = 2 * n + 1
    total_weight = sum(weight(x) for x in range(low + 1, top))
    if not squared:
        assert total_weight == h * (h * h - 1) // 6
    head_rows = [x for x in range(low + 1, top)
                 if all(pulse(p, x) == 0 for p in head)]
    head_weight = sum(weight(x) for x in head_rows)
    cap_weight = 0
    cap_count = 0
    late_slot_weight = 0
    for p in late:
        for u in range(low // p + 1, high // p + 1):
            w = weight(p * u)
            late_slot_weight += w
            if all(pulse(d, u) == 0 for d in small):
                cap_weight += w
                cap_count += 1
    margin = head_weight - cap_weight
    wz = product(head)
    az = product([p - 1 for p in head])
    wk = product(small)
    ak = product([p - 1 for p in small])
    denominator = wz * wk
    main_num = az * wk * total_weight - ak * wz * late_slot_weight
    error_num = margin * denominator - main_num
    late_den = product(late)
    late_harmonic_num = sum(late_den // p for p in late)
    unweighted_margin = len(head_rows) - cap_count
    unweighted_den = denominator * late_den
    unweighted_main_num = 2 * n * (
        az * wk * late_den - ak * wz * late_harmonic_num)
    unweighted_error_num = (
        unweighted_margin * unweighted_den - unweighted_main_num)
    weighted_error_improves = (
        abs(error_num) * late_den * (2 * n) <
        abs(unweighted_error_num) * total_weight)
    assert denominator > 0
    return {
        "N": n, "K": k, "z": z,
        "face": "quartic" if squared else "quadratic",
        "total_face_weight": total_weight,
        "head_face_weight": head_weight,
        "late_slot_face_weight": late_slot_weight,
        "cap_face_weight": cap_weight,
        "weighted_margin": margin,
        "weighted_main_sign": (main_num > 0) - (main_num < 0),
        "weighted_error_sign": (error_num > 0) - (error_num < 0),
        "normalized_margin_scaled": margin * SCALE // total_weight,
        "normalized_main_scaled": main_num * SCALE // (denominator * total_weight),
        "normalized_error_scaled": error_num * SCALE // (denominator * total_weight),
        "unweighted_margin": unweighted_margin,
        "unweighted_normalized_error_scaled":
            unweighted_error_num * SCALE // (unweighted_den * 2 * n),
        "weighted_error_improves_absolute_normalized": weighted_error_improves,
    }


def main() -> None:
    bank = source_bank(max(SHELLS))
    rows = [shell(n, bank, squared) for n in SHELLS for squared in (False, True)]
    receipt = {
        "all_checks_ok": all(r["weighted_margin"] > 0 for r in rows),
        "scope": "finite physical Flicker test; no all-N weighted inequality",
        "weight": "quadratic (x-L)*(top-x) and its square, positive on every interior row",
        "model": "rho_z*sum_face_weight - rho_K*sum_{late p, cofactor u}face_weight(p*u)",
        "rows": rows,
    }
    (ROOT / "pronic_face_weight_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["face"], row["normalized_margin_scaled"],
              row["normalized_error_scaled"],
              row["weighted_error_improves_absolute_normalized"])


if __name__ == "__main__":
    main()
