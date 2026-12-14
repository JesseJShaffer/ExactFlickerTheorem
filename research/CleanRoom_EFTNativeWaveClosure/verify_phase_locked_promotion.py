#!/usr/bin/env python3
"""Finite floor-pulse replay of the phase-locked width-doubling handoff."""

from __future__ import annotations

import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ANCHORS = ((6, 5), (30, 7), (210, 11))


def pulse(d: int, x: int) -> int:
    assert d >= 1 and x >= 1
    return x // d - (x - 1) // d


def prime_addresses(top: int) -> set[int]:
    bank: list[int] = []
    for x in range(2, top + 1):
        if all(pulse(p, x) == 0 for p in bank if p * p <= x):
            bank.append(x)
    return set(bank)


def wave_dead(primes: set[int], A: int, phase: int, j: int) -> bool:
    return not any(x in primes for x in range(j * A + phase, (j + 1) * A + phase))


def main() -> None:
    top = max(2 * A * A + 2 * A for A, _ in ANCHORS)
    primes = prime_addresses(top)
    records = []
    total_double_checks = 0
    for A, q in ANCHORS:
        horizon = 2 * A * A
        last_old_j = (horizon - 1 - A) // A
        old_dead = [j for j in range(1, last_old_j + 1) if wave_dead(primes, A, 1, j)]
        last_double_j = (horizon - 1 - 2 * A) // (2 * A)
        for j in range(1, last_double_j + 1):
            macro = wave_dead(primes, 2 * A, 1, j)
            pair = wave_dead(primes, A, 1, 2 * j) and wave_dead(primes, A, 1, 2 * j + 1)
            assert macro == pair
            total_double_checks += 1
        next_width = q * A
        # Every contained full next-width wave needs 2N >= next_width.
        first_single_shell_width = (next_width + 1) // 2
        first_pair_shell_width = next_width
        assert first_single_shell_width * first_single_shell_width >= 2 * A * A
        assert first_pair_shell_width * first_pair_shell_width >= 2 * A * A
        records.append({
            "A": A,
            "next_prime_multiplier": q,
            "next_width": next_width,
            "old_physical_horizon": horizon,
            "checked_old_wave_count": last_old_j,
            "old_dead_wave_indices": old_dead,
            "checked_doubled_wave_count": last_double_j,
            "first_shell_index_where_single_next_width_can_fit": first_single_shell_width,
            "first_shell_index_where_pair_next_width_can_fit": first_pair_shell_width,
            "old_horizon_before_new_single_width":
                horizon < first_single_shell_width * first_single_shell_width,
        })
    receipt = {
        "carrier": "phase-1 physical wave [j*A+1,(j+1)*A+1)",
        "source_pulse": "B_p(x)=floor(x/p)-floor((x-1)/p), bank built recursively",
        "lean_declarations": [
            "PhaseLockedWavePromotion.phase_locked_double_wave",
            "PhaseLockedWavePromotion.double_wave_dead_iff_adjacent_dead",
            "PhaseLockedWavePromotion.next_width_exceeds_old_two_square_horizon",
        ],
        "anchors": records,
        "checked_double_wave_equalities": total_double_checks,
        "all_checks_ok": True,
        "scope": "finite controls only; no all-stage first-expiration theorem",
    }
    (HERE / "phase_locked_promotion_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({"all_checks_ok": True,
                      "checked_double_wave_equalities": total_double_checks}, sort_keys=True))


if __name__ == "__main__":
    main()
