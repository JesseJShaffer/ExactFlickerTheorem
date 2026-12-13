#!/usr/bin/env python3
"""Exact floor-pulse replay of the clean-room FTDM source/quotient lemma."""

from __future__ import annotations

import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
SHELLS = (1, 2, 3, 10, 30, 100, 366, 1000)
ANCHORS = (30, 210)


def pulse(d: int, n: int) -> int:
    assert d >= 1 and n >= 1
    return n // d - (n - 1) // d


def prime_bank(top: int) -> list[int]:
    bank: list[int] = []
    for n in range(2, top + 1):
        if all(pulse(p, n) == 0 for p in bank if p * p <= n):
            bank.append(n)
    return bank


def cube_floor(n: int) -> int:
    lo, hi = 0, n + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m * m * m <= n:
            lo = m
        else:
            hi = m
    return lo


def source_pairs(n: int, N: int, z: int, bank: list[int], A: int) -> list[tuple[int, int]]:
    t, r = divmod(n, A)
    assert A * t + r == n
    out = []
    for p in bank:
        if not (z < p <= N):
            continue
        if p * p <= n and pulse(p, A * t + r) == 1:
            u = n // p
            if u > 1 and all(pulse(h, u) == 0 for h in bank if h <= z):
                out.append((p, u))
    return out


def main() -> None:
    max_top = (max(SHELLS) + 1) ** 2 - 1
    bank = prime_bank(math.isqrt(max_top))
    records = []
    rows_tested = 0
    for N in SHELLS:
        L, U = N * N, (N + 1) * (N + 1) - 1
        z = cube_floor(U)
        assert U < (z + 1) ** 3 and z <= N
        head = prime = debit = 0
        upper_cofactors: set[int] = set()
        wave_counts: dict[str, dict[str, int]] = {}
        for n in range(L + 1, U + 1):
            clear = all(pulse(p, n) == 0 for p in bank if p <= z)
            actual_prime = all(pulse(p, n) == 0 for p in bank if p * p <= n)
            head += clear
            prime += actual_prime
            source_by_anchor = [source_pairs(n, N, z, bank, A) for A in ANCHORS]
            assert all(pairs == source_by_anchor[0] for pairs in source_by_anchor)
            pairs = source_by_anchor[0]
            assert len(pairs) <= 1
            assert bool(pairs) == (clear and not actual_prime)
            if pairs:
                upper = pairs[0][1]
                assert upper > N and upper not in upper_cofactors
                upper_cofactors.add(upper)
            debit += bool(pairs)
            for A in ANCHORS:
                j = n // A
                key = f"{A}:{j}"
                counts = wave_counts.setdefault(key, {"head": 0, "prime": 0, "source": 0})
                counts["head"] += clear
                counts["prime"] += actual_prime
                counts["source"] += bool(pairs)
            rows_tested += 1
        assert head == prime + debit
        assert len(upper_cofactors) == debit
        assert all(c["head"] == c["prime"] + c["source"] for c in wave_counts.values())
        records.append({"N": N, "head_z": z, "rows": U - L,
                        "head": head, "prime": prime, "source": debit,
                        "distinct_upper_cofactors": len(upper_cofactors),
                        "clipped_wave_segments": len(wave_counts)})

    N = 366
    z = cube_floor((N + 1) * (N + 1) - 1)
    dead_pair = []
    for j in (4484, 4485):
        rows = range(j * 30 + 1, (j + 1) * 30 + 1)
        assert all(N * N < x < (N + 1) * (N + 1) for x in rows)
        h = sum(all(pulse(p, x) == 0 for p in bank if p <= z) for x in rows)
        d = sum(bool(source_pairs(x, N, z, bank, 30)) for x in rows)
        p = sum(all(pulse(q, x) == 0 for q in bank if q * q <= x) for x in rows)
        assert h == d and p == 0
        dead_pair.append({"N": N, "A": 30, "phase": 1, "j": j,
                          "start": j * 30 + 1, "head": h, "prime": p, "source": d})

    pair_controls = []
    for j in (4466, 4484):
        wave_primes = []
        head_pair = source_pair = prime_pair = 0
        for i in (j, j + 1):
            rows = range(i * 30 + 1, (i + 1) * 30 + 1)
            assert all(N * N < x < (N + 1) * (N + 1) for x in rows)
            h = sum(all(pulse(p, x) == 0 for p in bank if p <= z) for x in rows)
            d = sum(bool(source_pairs(x, N, z, bank, 30)) for x in rows)
            p = sum(all(pulse(q, x) == 0 for q in bank if q * q <= x) for x in rows)
            assert h == p + d
            head_pair += h
            source_pair += d
            prime_pair += p
            wave_primes.append(p)
        assert head_pair == source_pair + prime_pair
        assert (head_pair == source_pair) == all(p == 0 for p in wave_primes)
        pair_controls.append({"N": N, "A": 30, "phase": 1, "j": j,
                              "head": head_pair, "prime": prime_pair,
                              "source": source_pair, "wave_primes": wave_primes})

    receipt = {
        "lean_declarations": [
            "FlickerWaveform.PrimeFlicker_Definitions.wavesetDepthPulse_eq_dvd_indicator",
            "LegendrePhaseTwoSpeciesAndUnitaryMomentBridge.proper_strike_cofactor_spec",
            "CleanRoom.EFTNativeWaveClosure.ftdmSourceCofactor_iff_straddling",
            "CleanRoom.EFTNativeWaveClosure.clipped_source_species_balance",
            "CleanRoom.EFTNativeWaveClosure.adjacent_double_dead_iff_source_saturation",
            "CleanRoom.EFTNativeWaveClosure.same_upper_cofactor_forces_same_source",
        ],
        "carrier": "physical x in (N*N,(N+1)*(N+1)); t=x//A, r=x%A",
        "pulse": "B_d(x)=floor(x/d)-floor((x-1)/d)",
        "rows_tested": rows_tested,
        "shells": records,
        "fully_addressed_example": {
            "N": 10, "z": 4, "A": 30, "t_wave": 3, "r_slot": 25,
            "physical_x": 115, "source_p": 5, "u_cof": 23, "rem": 0,
            "source_pulse": pulse(5, 115), "head_clear_quotient": True,
        },
        "dead_pair_control": dead_pair,
        "paired_saturation_controls": pair_controls,
        "all_checks_ok": True,
        "scope": "finite regression only; no all-N survival inference",
    }
    (HERE / "source_cofactor_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({"all_checks_ok": True, "rows_tested": rows_tested,
                      "shells": len(records)}, sort_keys=True))


if __name__ == "__main__":
    main()
