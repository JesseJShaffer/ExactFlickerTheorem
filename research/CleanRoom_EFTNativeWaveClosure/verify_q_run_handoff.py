#!/usr/bin/env python3
"""Exact physical q-subwave relay and hybrid handoff thresholds.

The interval rule and horizon arithmetic hold symbolically in Lean. This
finite pulse replay checks fully addressed controls; it does not establish
the required uniform prime-survival premise.
"""

from __future__ import annotations

import json
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
TRANSITIONS = ((6, 5), (30, 7), (210, 11), (2310, 13))
CONTROLS = ((6, 5, 1, 360), (30, 7, 1, 640),
            (30, 7, 0, 640), (30, 7, 17, 640))


def pulse(p: int, x: int) -> int:
    assert p >= 1 and x >= 1
    return x // p - (x - 1) // p


def prime_sources(limit: int) -> list[int]:
    bank: list[int] = []
    for n in range(2, limit + 1):
        if all(pulse(p, n) == 0 for p in bank if p * p <= n):
            bank.append(n)
    return bank


def independent_prime(x: int) -> bool:
    return x >= 2 and all(x % d != 0 for d in range(2, isqrt(x) + 1))


def pulse_prime(x: int, bank: list[int]) -> bool:
    assert x >= 2
    answer = all(pulse(p, x) == 0 for p in bank if p * p <= x)
    assert answer == independent_prime(x)
    return answer


def wave_rows(A: int, phase: int, j: int) -> range:
    return range(j * A + phase, (j + 1) * A + phase)


def ceil_div(x: int, y: int) -> int:
    assert y > 0
    return -(-x // y)


def transition(A: int, q: int) -> dict:
    B, phase = q * A, 1
    H = 3 * B // 2
    old_pair_to_B = ((B - 1) ** 2 + A - phase) // A + 1
    old_pair_to_generic_entry = ((H - 1) ** 2 + A - phase) // A + 1
    old_q_run_at_B = ceil_div(B * B + 2 * B - phase, A)
    assert (B - 1) ** 2 + A < old_pair_to_B * A + phase
    assert not ((B - 1) ** 2 + A < (old_pair_to_B - 1) * A + phase)
    assert B * B + 2 * B <= old_q_run_at_B * A + phase
    assert not (B * B + 2 * B <= (old_q_run_at_B - 1) * A + phase)
    return {"old_A": A, "q": q, "new_B": B,
            "old_pair_prefix_J_to_N_lt_B": old_pair_to_B,
            "old_q_run_prefix_J_at_N_eq_B": old_q_run_at_B,
            "old_pair_prefix_J_to_generic_pair_entry": old_pair_to_generic_entry,
            "old_pair_J_reduction": old_pair_to_generic_entry - old_pair_to_B,
            "first_new_single_wave_shell_N": B,
            "physical_old_pair_horizon": old_pair_to_B * A + phase,
            "physical_q_run_horizon": old_q_run_at_B * A + phase}


def control(A: int, q: int, phase: int, j: int, bank: list[int]) -> dict:
    B = q * A
    macro = list(wave_rows(B, phase, j))
    subwaves = [list(wave_rows(A, phase, q * j + k)) for k in range(q)]
    assert [x for rows in subwaves for x in rows] == macro
    macro_primes = [x for x in macro if pulse_prime(x, bank)]
    sub_counts = [sum(pulse_prime(x, bank) for x in rows) for rows in subwaves]
    assert len(macro_primes) == sum(sub_counts)
    assert (len(macro_primes) == 0) == all(n == 0 for n in sub_counts)
    t_wave, r_slot = divmod(macro[0], A)
    assert A * t_wave + r_slot == macro[0]
    return {"old_A": A, "q": q, "phase": phase, "macro_j": j,
            "physical_start": macro[0], "physical_stop_exclusive": macro[-1] + 1,
            "old_t_wave_at_start": t_wave, "old_r_slot_at_start": r_slot,
            "prime_counts_by_old_subwave": sub_counts,
            "macro_prime_count": len(macro_primes),
            "selected_prime": macro_primes[0] if macro_primes else None,
            "macro_dead": not macro_primes}


def main() -> None:
    top = max((j + 1) * q * A + phase - 1 for A, q, phase, j in CONTROLS)
    bank = prime_sources(isqrt(top))
    rows = [control(*c, bank) for c in CONTROLS]
    assert rows[0]["macro_dead"] and rows[0]["prime_counts_by_old_subwave"] == [0] * 5
    assert not rows[1]["macro_dead"] and rows[1]["prime_counts_by_old_subwave"][4:6] == [0, 0]
    receipt = {
        "lean_declarations": [
            "PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator",
            "CleanRoom.EFTNativeWaveClosure.full_subwave_dead_iff",
            "CleanRoom.EFTNativeWaveClosure.q_run_prefix_promotes_live",
            "CleanRoom.EFTNativeWaveClosure.q_run_single_wave_stage_handoff",
        ],
        "carrier": "phase-locked physical waves Ico(j*A+phase,(j+1)*A+phase)",
        "pulse": "B_p(x)=floor(x/p)-floor((x-1)/p)",
        "transitions": [transition(*t) for t in TRANSITIONS],
        "physical_controls": rows,
        "scope": "finite pulse replay of symbolic partition and exact threshold arithmetic; no all-stage q-run claim",
        "all_checks_ok": True,
    }
    (HERE / "q_run_handoff_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": True, "transitions": len(TRANSITIONS),
                      "physical_controls": len(rows)}, sort_keys=True))


if __name__ == "__main__":
    main()
