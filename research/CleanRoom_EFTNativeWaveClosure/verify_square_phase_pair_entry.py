#!/usr/bin/env python3
"""Exact physical entry audit for phase-locked adjacent primorial waves.

This checks geometry only. It reads no prime labels or composite bitmap.
"""

from __future__ import annotations

import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
STAGES = ((6, 30), (30, 210), (210, 2310), (2310, 30030))
PHASE_PORTFOLIOS = ((1,), (0, 1), (0, 1, 2), (0, 1, 2, 5))


def first_start(N: int, B: int, phase: int) -> tuple[int, int]:
    assert B > 0 and 0 <= phase < B and N >= B
    m = N * N + 1 - phase
    j = (m + B - 1) // B
    start = j * B + phase
    assert j >= 1 and N * N < start <= N * N + B
    return j, start


def pair_fits(N: int, B: int, phases: tuple[int, ...]) -> bool:
    return any(start + 2 * B <= (N + 1) * (N + 1)
               for _, start in (first_start(N, B, phase) for phase in phases))


def prefix_threshold(A: int, phase: int, H: int) -> int:
    """Smallest J with (H-1)^2+A < J*A+phase."""
    target = (H - 1) * (H - 1) + A
    return (target - phase) // A + 1


def main() -> None:
    stages = []
    for A, B in STAGES:
        generic = (3 * B + 1) // 2
        rows = []
        for phases in PHASE_PORTFOLIOS:
            bad = [N for N in range(B, generic + 1) if not pair_fits(N, B, phases)]
            entry = max(bad, default=B - 1) + 1
            assert all(pair_fits(N, B, phases) for N in range(entry, generic + 1))
            row = {"phases": list(phases), "last_bad_shell": max(bad, default=None),
                   "bad_shell_count": len(bad), "guaranteed_suffix_entry": entry}
            if phases == (1,):
                row["generic_old_prefix_J"] = prefix_threshold(A, 1, generic)
                row["phase1_old_prefix_J"] = prefix_threshold(A, 1, entry)
                row["old_waves_saved"] = (row["generic_old_prefix_J"]
                                         - row["phase1_old_prefix_J"])
            rows.append(row)
        stages.append({"old_A": A, "next_B": B, "generic_pair_entry": generic,
                       "phase_results": rows})
    receipt = {"schema": "EFT_SQUARE_PHASE_PAIR_ENTRY_V1",
               "carrier": "waveInterval B phase j union its adjacent successor",
               "coordinate": "j=ceil((N*N+1-phase)/B), start=j*B+phase",
               "criterion": "start+2*B <= (N+1)*(N+1)",
               "scope": "finite geometric stage audit; no prime-survival conclusion",
               "stages": stages, "all_checks_ok": True}
    (HERE / "square_phase_pair_entry_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": True, "stages": len(stages)}, sort_keys=True))


if __name__ == "__main__":
    main()
