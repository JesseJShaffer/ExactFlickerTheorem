#!/usr/bin/env python3
"""Test low-degree signed divisor terms on one shared physical shell."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, source_bank


ROOT = Path(__file__).resolve().parent
SHELLS = (100, 1000, 3000, 10000)
MAX_DEGREE = 3


def product(values: list[int]) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def test_shell(n: int, bank: list[int], full: dict[str, object]) -> dict[str, object]:
    low, high = n * n, (n + 1) * (n + 1) - 1
    z = cube_floor(high)
    k = cube_floor(high // (z + 1))
    assert k == full["levels"]["adaptive_triprime_only"]["K"]
    head = [p for p in bank if p <= z]
    late = [p for p in bank if z < p <= n]
    wave_z = product(head)
    late_den = product(late)
    late_num = sum(late_den // p for p in late)
    denominator = wave_z * late_den
    terms = [(1, 1, 0)]
    terms_k = None
    owner_count = [0] * (MAX_DEGREE + 1)
    owner_weight = [0] * (MAX_DEGREE + 1)
    for q in head:
        if q > k:
            if terms_k is None:
                terms_k = list(terms)
            for e, sign, degree in terms:
                divisor = q * e
                owner_count[degree] += sign * (high // divisor - low // divisor)
                owner_weight[degree] += sign * (wave_z // divisor)
        new_terms = [(e * q, -sign, degree + 1)
                     for e, sign, degree in terms if degree < MAX_DEGREE]
        terms.extend(new_terms)
    if terms_k is None:
        terms_k = list(terms)
    rk_count = [0] * (MAX_DEGREE + 1)
    rk_weight = [0] * (MAX_DEGREE + 1)
    cap_count = [0] * (MAX_DEGREE + 1)
    for e, sign, degree in terms_k:
        rk_count[degree] += sign * (high // e - low // e)
        rk_weight[degree] += sign * (wave_z // e)
        cap_count[degree] += sign * sum(
            high // (p * e) - low // (p * e) for p in late)
    rows = []
    for degree in range(MAX_DEGREE + 1):
        rk = sum(rk_count[:degree + 1])
        owner = sum(owner_count[:degree + 1])
        cap = sum(cap_count[:degree + 1])
        rw = sum(rk_weight[:degree + 1])
        ow = sum(owner_weight[:degree + 1])
        count = rk - owner - cap
        main_num = 2 * n * ((rw - ow) * late_den - rw * late_num)
        err_num = count * denominator - main_num
        assert denominator > 0
        rows.append({
            "degree": degree, "R_K_truncated": rk,
            "first_owner_truncated": owner,
            "C_K_truncated": cap, "margin_truncated": count,
            "main_floor": main_num // denominator,
            "signed_error_floor": err_num // denominator,
            "signed_error_sign": (err_num > 0) - (err_num < 0),
        })
    return {
        "N": n, "K": k, "z": z, "rows": rows,
        "full_margin": full["levels"]["adaptive_triprime_only"]["physical_margin"],
        "full_signed_error_floor":
            full["levels"]["adaptive_triprime_only"]["signed_error_floor"],
    }


def main() -> None:
    bank = source_bank(max(SHELLS))
    full_receipt = json.loads((ROOT / "coupled_signed_error_receipt.json").read_text())
    full = {row["N"]: row for row in full_receipt["shells"]}
    rows = [test_shell(n, bank, full[n]) for n in SHELLS]
    receipt = {
        "all_checks_ok": True,
        "scope": "exact finite low-degree signed divisor test; no truncation error bound",
        "rule": "same degree cutoff on R_K, first-owner K-to-z, and late C_K expansions",
        "shells": rows,
    }
    (ROOT / "degree_truncated_shared_error_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], "full", row["full_margin"],
              "full-error", row["full_signed_error_floor"],
              "truncated", [(r["degree"], r["margin_truncated"],
                             r["signed_error_floor"]) for r in row["rows"]])


if __name__ == "__main__":
    main()
