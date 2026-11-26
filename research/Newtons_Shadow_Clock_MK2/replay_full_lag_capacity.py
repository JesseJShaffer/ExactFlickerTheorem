#!/usr/bin/env python3
"""Compare matched finite capacity floors on binding phases and a full A.7 clip."""

import csv
import json
from itertools import combinations
from math import factorial, isqrt
from pathlib import Path
from runpy import run_path

import numpy as np

from replay_tiled_forest import partition, strike_arrays, summary


WHEELS = (2310, 30030, 510510)
TILE_WIDTH = 2310


def upper_fields(anchor, sources, cutoff):
    early = np.zeros(anchor, dtype=bool)
    late = np.zeros(anchor, dtype=np.int16)
    for q in sources:
        ray = slice(q * q, anchor, q)
        if q <= cutoff:
            early[ray] = True
        else:
            late[ray] += 1
    raw, path, star = strike_arrays(anchor, [q for q in sources if q > 11])
    return ~early, late, raw, path, star


def tile_reducer(bank):
    order, offsets, _ = partition(bank, TILE_WIDTH)

    def sum_tiles(values):
        return np.add.reduceat(values[order], offsets, dtype=np.int64)

    return sum_tiles


def gear_packets(bank):
    # F_3, F_3^2, F_7, F_7^2 translated to start at zero on one mod-12 rail.
    offsets = tuple(420 * n for n in (0, 2, 11, 167))
    index = {int(a): i for i, a in enumerate(bank)}
    candidates = [
        tuple(index[int(a) + d] for d in offsets)
        for a in bank
        if all(int(a) + d in index for d in offsets)
    ]
    used = set()
    packets = []
    for packet in candidates:
        if not used.intersection(packet):
            packets.append(packet)
            used.update(packet)
    assert packets and len(used) == 4 * len(packets)

    # A triple hit would force a common external divisor of two differences.
    for a, b, c in combinations(offsets, 3):
        assert np.gcd(b - a, c - a) in (420, 1260)
    remainder = np.array([i for i in range(len(bank)) if i not in used])
    sum_remainder_tiles = tile_reducer(bank[remainder])
    packet_indices = np.asarray(packets)

    def sum_sectors(values):
        return np.r_[values[packet_indices].sum(axis=1), sum_remainder_tiles(values[remainder])]

    return sum_sectors, {
        "scale": 420, "indices": [3, 7], "offsets": offsets,
        "available_packets": len(candidates), "disjoint_packets": len(packets),
        "packet_donors": len(used), "first_packet": bank[packet_indices[0]].tolist(),
    }


def moment_certificate(values):
    count = len(values)
    total = sum(values)
    squares = sum(value * value for value in values)
    radius = isqrt((count - 1) * (count * squares - total * total))
    floor = -((radius - total) // count)
    assert floor <= min(values)
    return {"count": count, "sum": total, "square_sum": squares, "floor": floor}


def check_bank(bank, targets, fields, wheels, prime, sectors=None):
    rough_at, late_at, raw_at, path_at, star_at = fields
    assert 3 <= targets[0] - bank[-1] and targets[-1] - bank[0] < len(rough_at)
    assert np.all(bank % 2 == 1) and np.all(targets % 2 == 0)
    sum_tiles = tile_reducer(bank)
    records = {}

    def append(name, value):
        records.setdefault(name, []).append(int(value))

    for target in targets:
        mirrors = target - bank
        base = wheels[WHEELS[0]][mirrors % WHEELS[0]]
        path, star = path_at[mirrors] * base, star_at[mirrors] * base
        signed = base.astype(np.int16) - raw_at[mirrors] * base
        address_forest = signed + np.maximum(path, star)
        append("global_forest", signed.sum() + max(path.sum(), star.sum()))
        forest_tiles = sum_tiles(address_forest)
        append("tiled_forest", np.maximum(forest_tiles, 0).sum())
        rough, late = rough_at[mirrors], late_at[mirrors]
        for w, wheel in wheels.items():
            candidates = late * wheel[mirrors % w]
            # Above the cube cutoff q is coprime to W, so wheel membership
            # of the product is equivalent to wheel membership of its cofactor.
            cofactor = rough.astype(np.int16) - candidates
            append(f"cofactor_{w}", cofactor.sum())
            cofactor_tiles = sum_tiles(cofactor)
            append(f"tiled_cofactor_{w}", np.maximum(cofactor_tiles, 0).sum())
            append(f"tile_portfolio_{w}", np.maximum(0, np.maximum(forest_tiles, cofactor_tiles)).sum())
            if sectors:
                append(f"packet_portfolio_{w}", np.maximum(
                    0, np.maximum(sectors(address_forest), sectors(cofactor)),
                ).sum())

    # Independent validation only after every candidate floor is computed.
    actual = [int(prime[target - bank].sum()) for target in targets]
    assert all(np.all(np.asarray(values) <= actual) for values in records.values())
    records["actual_audit"] = actual
    families = {}
    moments = {}
    for residue in sorted(set(targets % 12)):
        indices = np.flatnonzero(targets % 12 == residue)
        family = f"E{int(residue):02d}"
        families[family] = {
            name: summary([values[i] for i in indices], targets[indices])
            for name, values in records.items()
        }
        moments[family] = {f"cofactor_{w}": moment_certificate(
            [records[f"cofactor_{w}"][i] for i in indices],
        ) for w in wheels}
    return {"donors_before_absorption": len(bank), "targets": len(targets),
            "first_target": int(targets[0]), "last_target": int(targets[-1]),
            "bounds": {key: summary(values, targets) for key, values in records.items()},
            "families": families, "moments_by_family": moments}


def run():
    research = Path(__file__).resolve().parents[1]
    wave = run_path(str(research / "5UP_FirstIncidence_ExactOwner_Research_v1.py"))["wave_primes_through"]
    previous = research / "5UP_Newtons_Shadow_Clock_v2"
    with (previous / "NewtonsShadow_10" / "phase_branches.csv").open() as file:
        branches = [row for row in csv.DictReader(file) if row["status"] == "certified"]
    anchor = factorial(10)
    A, delta = factorial(9), factorial(5)
    assert 6 * A <= anchor and anchor + delta < 4 * anchor
    width = A // 4
    cutoff = 1
    while (cutoff + 1) ** 3 < anchor:
        cutoff += 1
    assert anchor - 1 < (cutoff + 1) ** 3
    fields = upper_fields(anchor, [q for q in wave(isqrt(anchor - 1)) if q > 2], cutoff)
    wheels = {w: np.gcd(np.arange(w), w) == 1 for w in WHEELS}
    prime = run_path(str(previous / "shadow_clock_v2.py"))["sieve"](anchor)

    archived_bank = np.array([a for a in wave((anchor + 2) // 2) if a > anchor // 10 and a % 2])
    archived = {}
    for mod6 in (0, 2, 4):
        row = min((r for r in branches if int(r["phase"]) % 6 == mod6),
                  key=lambda r: int(r["forest_margin"]))
        first, last, h = (int(row[key]) for key in ("E0", "E1", "stride"))
        targets = np.arange(first, last + 1, h)
        assert len(targets) == int(row["lags"])
        bank = archived_bank[wheels[2310][(first - archived_bank) % 2310]]
        assert h % 2310 == 0 and len(bank) == int(row["bank"])
        case = check_bank(bank, targets, fields, wheels, prime)
        assert case["bounds"]["global_forest"]["minimum"] == int(row["forest_margin"])
        archived[int(row["phase"])] = case

    # This common lower clip keeps the entire reflection within both strict
    # A.7 repeating-middle clips, including the final even of the reset.
    bank = np.array([a for a in wave(width - delta - 1) if a > 2 * delta])
    assert anchor - width + delta <= anchor + 2 - bank[-1]
    assert anchor + delta - bank[0] < anchor - delta
    targets = np.arange(anchor + 2, anchor + delta + 1, 2)
    sectors, packets = gear_packets(bank)
    extremis = check_bank(bank, targets, fields, wheels, prime, sectors)
    return {
        "anchor": anchor, "early_owner_cutoff": cutoff, "source_horizon": isqrt(anchor - 1),
        "archived_branches": archived,
        "strict_extremis": {
            "factorial_stepOMC_anchor": A, "reset_width": delta, "extremis_width": width,
            "lower_clip": [2 * delta + 1, width - delta - 1],
            "upper_clip": [anchor - width + delta, anchor - delta - 1],
            "gear_packets": packets, **extremis,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
