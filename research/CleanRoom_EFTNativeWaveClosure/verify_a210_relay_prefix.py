#!/usr/bin/env python3
"""Native floor-pulse finite prefix for the 210-to-2310 shell relay."""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
A = 210
B = 2310
PHASE = 1
J = 57141
H = 3 * B // 2
LAST_ADDRESS = (J + 1) * A + PHASE - 1


def pulse(p: int, n: int) -> int:
    return n // p - (n - 1) // p


def complete_prime_bank(limit: int) -> list[int]:
    bank: list[int] = []
    for n in range(2, limit + 1):
        if all(pulse(p, n) == 0 for p in bank if p * p <= n):
            bank.append(n)
    return bank


def prime_by_square_pulses(n: int, bank: list[int]) -> bool:
    return n >= 2 and all(pulse(p, n) == 0 for p in bank if p * p <= n)


def main() -> None:
    assert (H - 1) * (H - 1) + A < J * A + PHASE
    bank = complete_prime_bank(math.isqrt(LAST_ADDRESS))
    assert bank and bank[0] == 2
    witnesses: list[int] = []
    dead: list[int] = []
    largest_offset = 0
    for j in range(1, J + 1):
        start = j * A + PHASE
        end = (j + 1) * A + PHASE
        witness = next((n for n in range(start, end)
                        if prime_by_square_pulses(n, bank)), None)
        if witness is None:
            dead.append(j)
            witnesses.append(0)
        else:
            witnesses.append(witness)
            largest_offset = max(largest_offset, witness - start)
    dead_set = set(dead)
    double_dead = [j for j in range(1, J) if j in dead_set and j + 1 in dead_set]
    assert not double_dead
    # Recheck every supplied witness through an independent divisor loop.
    for p in witnesses:
        if p:
            assert all(p % d != 0 for d in range(2, math.isqrt(p) + 1))
    shell_count = 0
    last_j = 0
    for N in range(315, H):
        # First phase-1 wave whose start is strictly after the lower square.
        j = (N * N + 1 - PHASE + A - 1) // A
        start = j * A + PHASE
        end_pair = (j + 2) * A + PHASE
        assert N * N < start <= N * N + A
        assert end_pair <= (N + 1) * (N + 1)
        assert 1 <= j < J
        assert j not in dead_set or j + 1 not in dead_set
        shell_count += 1
        last_j = max(last_j, j)

    # Exact phase-locked promotion: every new-width wave starting below
    # 2*B^2 contains an independently checked prime from its first A-subwave.
    assert B % A == 0
    assert 2 * B * B <= J * A + PHASE
    promoted_count = 0
    for j in range(1, 2 * B):
        old_j = (B // A) * j
        start = j * B + PHASE
        witness = witnesses[old_j - 1]
        assert start < 2 * B * B
        assert old_j < J
        assert witness != 0
        assert start <= witness < (j + 1) * B + PHASE
        promoted_count += 1

    packed = ",".join(map(str, witnesses)).encode("ascii")
    receipt = {
        "A": A, "phase": PHASE, "next_width": B,
        "required_prefix_index_J": J,
        "next_pair_takeover_shell_H": H,
        "threshold_left": (H - 1) * (H - 1) + A,
        "threshold_right": J * A + PHASE,
        "highest_checked_address": LAST_ADDRESS,
        "complete_source_bank_size": len(bank),
        "checked_waves": J,
        "dead_wave_indices": dead,
        "double_dead_starts": double_dead,
        "largest_first_prime_offset": largest_offset,
        "witnesses_sha256": hashlib.sha256(packed).hexdigest(),
        "covered_shells_N_315_to_3464": shell_count,
        "largest_selected_pair_index": last_j,
        "promoted_next_width_waves_below_two_square_base": promoted_count,
        "promoted_next_width_first_unchecked_index": 2 * B,
        "method": "recursive prime bank and physical B_p(n) floor pulses through square cutoff; independent divisor recheck of every witness",
        "all_checks_ok": True,
        "scope": "finite 210-to-2310 handoff only; not all-stage survival",
    }
    (HERE / "a210_relay_prefix_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({"all_checks_ok": True, "checked_waves": J,
                      "dead_waves": len(dead), "covered_shells": shell_count}, sort_keys=True))


if __name__ == "__main__":
    main()
