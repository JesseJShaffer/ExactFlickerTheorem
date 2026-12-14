#!/usr/bin/env python3
"""Exact EFT short-source reflection and small-wave covariance audit."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import cube_floor, pulse, source_bank


ROOT = Path(__file__).resolve().parent
SHELLS = (21, 1000, 10000, 50000)


def product(values: list[int]) -> int:
    out = 1
    for value in values:
        out *= value
    return out


def clear(bank: list[int], u: int) -> int:
    return int(all(pulse(d, u) == 0 for d in bank))


def shell(n: int, primes: list[int]) -> dict[str, object]:
    low, high = n * n, n * n + 2 * n
    z = cube_floor(high)
    k = cube_floor(high // (z + 1))
    active = [p for p in primes if p <= k]
    late = [p for p in primes if z < p <= n and 2 * p > n]
    weight = [0] * (n + 1)
    raw_pairs = 0
    bank_pairs = 0
    last_address_pairs: list[list[int]] = []
    for p in late:
        for u in range(low // p + 1, high // p + 1):
            assert n < u <= 2 * n + 1
            assert low < p * u <= high
            raw_pairs += 1
            weight[u - n - 1] += 1
            bank_pairs += clear(active, u)
            if u == 2 * n + 1:
                last_address_pairs.append([p, u, clear(active, u)])
    assert max(weight, default=0) <= 1
    assert raw_pairs == sum(weight)
    reflected_bank_pairs = sum(
        weight[i] * clear(active, n + 1 + i) for i in range(n + 1)
    )
    assert bank_pairs == reflected_bank_pairs

    charts = {}
    for m in (5, 7):
        base = [d for d in active if d <= m]
        residual = [d for d in active if d > m]
        wave = product(base)
        phi = product([d - 1 for d in base])
        selected_residual = 0
        selected_full = 0
        for i, w in enumerate(weight):
            if not w:
                continue
            u = n + 1 + i
            base_pulse = clear(base, u)
            residual_pulse = clear(residual, u)
            assert clear(active, u) == base_pulse * residual_pulse
            selected_residual += residual_pulse
            selected_full += base_pulse * residual_pulse
        assert selected_full == bank_pairs
        covariance_numerator = wave * selected_full - phi * selected_residual
        # Full unweighted periods have exactly phi clear slots. The selected
        # source mask is sparse, so this does not force zero covariance.
        complete_periods = 0
        for start in range(n + 1, 2 * n + 3 - wave, wave):
            assert sum(clear(base, start + j) for j in range(wave)) == phi
            complete_periods += 1
        assert complete_periods == (n + 1) // wave
        charts[str(wave)] = {
            "base_sources": base,
            "residual_sources": len(residual),
            "complete_unweighted_waves": complete_periods,
            "selected_residual_rows": selected_residual,
            "selected_full_rows": selected_full,
            "covariance_numerator": covariance_numerator,
            "covariance_denominator": wave,
            "exact_identity": f"{wave}*{selected_full}={phi}*{selected_residual}+{covariance_numerator}",
        }
    return {
        "N": n,
        "z": z,
        "K_ad": k,
        "late_prime_sources": len(late),
        "raw_pairs": raw_pairs,
        "reflected_bank_pairs": reflected_bank_pairs,
        "max_source_multiplicity_per_cofactor": max(weight, default=0),
        "upper_edge_cofactors": last_address_pairs,
        "small_wave_charts": charts,
    }


def main() -> None:
    primes = source_bank(max(SHELLS))
    rows = [shell(n, primes) for n in SHELLS]
    assert [11, 43, 1] in rows[0]["upper_edge_cofactors"]
    receipt = {
        "all_checks_ok": True,
        "scope": "finite exact product/quotient reflection, pointwise source uniqueness, and small-wave decomposition",
        "logical_limit": "unweighted complete-wave cancellation does not bound the sparse source-mask covariance",
        "shells": rows,
    }
    (ROOT / "short_reflection_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    )
    for row in rows:
        print(row["N"], row["late_prime_sources"], row["reflected_bank_pairs"],
              {k: v["covariance_numerator"] for k, v in row["small_wave_charts"].items()})


if __name__ == "__main__":
    main()
