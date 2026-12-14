#!/usr/bin/env python3
"""Exact integer cross-products for the coupled shell quotient remainder."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import source_bank
from probe_scaled_cofactor_frontier import shell


ROOT = Path(__file__).resolve().parent
SHELLS = (29, 100, 210, 436, 498, 1000, 3000, 10000, 50000)


def product(values: list[int]) -> int:
    result = 1
    for value in values:
        result *= value
    return result


def coupled_row(n: int, bank: list[int], shared: dict[str, object]) -> dict[str, object]:
    row = shell(n, bank)
    z = row["z"]
    kz = [p for p in bank if p <= z]
    late = [p for p in bank if z < p <= n]
    wave_z = product(kz)
    residue_z = product([p - 1 for p in kz])
    late_den = product(late)
    late_sum_num = sum(late_den // p for p in late)
    width = 2 * n
    levels = {}
    for key, k in row["frontiers"].items():
        kk = [p for p in kz if p <= k]
        wave_k = product(kk)
        residue_k = product([p - 1 for p in kk])
        common_den = wave_z * late_den
        main_num = width * (
            residue_z * late_den -
            residue_k * (wave_z // wave_k) * late_sum_num)
        margin = row["R_z"] - row["caps"][key]
        err_num = margin * common_den - main_num
        assert common_den > 0
        assert margin * common_den == main_num + err_num
        levels[key] = {
            "K": k, "physical_margin": margin,
            "main_floor": main_num // common_den,
            "main_sign": (main_num > 0) - (main_num < 0),
            "signed_error_floor": err_num // common_den,
            "signed_error_sign": (err_num > 0) - (err_num < 0),
            "signed_error_below_zero": err_num < 0,
        }
        if key == "cube_N":
            assert shared["N"] == n and shared["K"] == k
            assert shared["R_z"] == row["R_z"]
            assert shared["late_pair_cap_C_K"] == row["caps"][key]
            assert (shared["R_K"] - shared["first_owner_K_to_z"]
                    == row["R_z"])
            main_rk_num = width * residue_k * (wave_z // wave_k) * late_den
            main_owner_num = main_rk_num - width * residue_z * late_den
            main_c_num = width * residue_k * (wave_z // wave_k) * late_sum_num
            err_rk = shared["R_K"] * common_den - main_rk_num
            err_owner = shared["first_owner_K_to_z"] * common_den - main_owner_num
            err_c = row["caps"][key] * common_den - main_c_num
            assert err_num == err_rk - err_owner - err_c
            levels[key]["shared_error_components_floor"] = {
                "R_K": err_rk // common_den,
                "first_owner_K_to_z": err_owner // common_den,
                "C_K": err_c // common_den,
            }
            levels[key]["absolute_uncoupled_error_floor"] = (
                abs(err_rk) + abs(err_owner) + abs(err_c)) // common_den
    return {"N": n, "z": z, "levels": levels}


def main() -> None:
    bank = source_bank(max(SHELLS))
    shared_receipt = json.loads((ROOT / "shared_carrier_geode_receipt.json").read_text())
    shared_by_n = {row["N"]: row for row in shared_receipt["shells"]}
    rows = [coupled_row(n, bank, shared_by_n[n]) for n in SHELLS]
    receipt = {
        "all_checks_ok": True,
        "identity": "R_z-C_K = H(phi(W_z)/W_z - phi(W_K)/W_K * sum_{z<p<=N}1/p) + signed endpoint error",
        "arithmetic": "all signs, floors and margins from integer cross-products",
        "scope": "finite exact error measurement; no all-N lower bound",
        "shells": rows,
    }
    (ROOT / "coupled_signed_error_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["levels"]["cube_N"])


if __name__ == "__main__":
    main()
