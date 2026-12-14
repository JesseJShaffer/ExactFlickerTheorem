#!/usr/bin/env python3
"""Replay the Lean q-subwave collision capacity on physical Flicker rows."""

import json
from pathlib import Path

from probe_native_wave_turnover import (
    first_incidence_bank, independently_prime, profile, pulse,
)

HERE = Path(__file__).resolve().parent
STAGES = ((6, 5), (30, 7), (210, 11))


def check_stage(W, q):
    bank = first_incidence_bank(W)
    assert q in bank
    W_sources = [p for p in bank if pulse(p, W)]
    unit_lanes = [r for r in range(W) if all(not pulse(p, r) for p in W_sources)]
    physical_blocks = 0
    old_deficit_blocks = 0
    collision_rescued_blocks = 0
    max_collision_credit = 0
    examples = []
    for t in range(1, W - q + 1):
        for r in unit_lanes:
            horizon = W * (t + q - 1) + r
            eligible = {p for p in bank if q <= p < W and p * p <= horizon}
            observed = set()
            counts = []
            prime_count = 0
            for i in range(q):
                x = W * (t + i) + r
                proper = {p for p, _ in profile(x, bank) if p * p <= x}
                assert not (observed & proper)
                observed.update(proper)
                counts.append(len(proper))
                prime_count += not proper
                assert (not proper) == independently_prime(x)
            collision_credit = sum(max(m - 1, 0) for m in counts)
            assert observed <= eligible
            assert sum(counts) == len(observed)
            assert q + collision_credit == prime_count + len(observed)
            assert q + collision_credit <= prime_count + len(eligible)
            physical_blocks += 1
            max_collision_credit = max(max_collision_credit, collision_credit)
            if len(eligible) < q:
                old_deficit_blocks += 1
                assert prime_count > 0
            if q <= len(eligible) < q + collision_credit:
                collision_rescued_blocks += 1
                assert prime_count > 0
                if len(examples) < 6:
                    examples.append({"t_wave": t, "r_slot": r,
                                     "eligible_bank": sorted(eligible),
                                     "shadow_multiplicities": counts,
                                     "collision_credit": collision_credit,
                                     "certified_prime_count": prime_count})
    return {"W": W, "q": q, "unit_lanes": len(unit_lanes),
            "early_physical_blocks": physical_blocks,
            "old_deficit_blocks": old_deficit_blocks,
            "collision_rescued_blocks": collision_rescued_blocks,
            "max_collision_credit": max_collision_credit,
            "examples": examples}


def main():
    out = {"lean_theorem": "native_early_q_run_survives_of_shadow_collision",
           "flicker_operator": "floor(x/p)-floor((x-1)/p), with complete source-depth rows",
           "carrier": "all q-copy unit-lane blocks in 1 <= t and t+q <= W",
           "universal_logic": "if bank cardinality < q + sum collision excess, then a physical prime occurs",
           "finite_checks": [check_stage(W, q) for W, q in STAGES],
           "all_checks_ok": True}
    payload = json.dumps(out, sort_keys=True, indent=2) + "\n"
    (HERE / "shadow_collision_capacity_receipt.json").write_text(payload)
    print(json.dumps({"all_checks_ok": True,
                      "rescued": [x["collision_rescued_blocks"] for x in out["finite_checks"]]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
