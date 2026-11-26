#!/usr/bin/env python3
"""Audit physical-tile forest margins on the archived weakest 10! branch."""

import csv
import json
from math import isqrt
from pathlib import Path
from runpy import run_path

import numpy as np


def archived_branch(research):
    previous = research / "5UP_Newtons_Shadow_Clock_v2"
    with (previous / "NewtonsShadow_10" / "phase_branches.csv").open() as file:
        rows = csv.DictReader(file)
        return min(
            (row for row in rows if row["status"] == "certified"),
            key=lambda row: int(row["forest_margin"]),
        )


def strike_arrays(anchor, sources):
    raw = np.zeros(anchor, dtype=np.int16)
    path = np.zeros_like(raw)
    star = np.zeros_like(raw)

    def ray(step, onset):
        first = -(-onset // step) * step
        return slice(first, anchor, step)

    for q in sources:
        raw[ray(q, q * q)] += 1
    for p, q in zip(sources, sources[1:]):
        path[ray(p * q, q * q)] += 1
    for q in sources[1:]:
        star[ray(sources[0] * q, q * q)] += 1
    return raw, path, star


def partition(bank, width):
    # Each group has one physical half-open tile and one exact mod-12 rail.
    keys = 12 * (bank // width) + bank % 12
    order = np.argsort(keys, kind="stable")
    offsets = np.r_[0, np.flatnonzero(np.diff(keys[order])) + 1]
    sizes = np.diff(np.r_[offsets, len(bank)])
    return order, offsets, sizes


def tile_signed_margins(raw, path, star, groups):
    order, offsets, sizes = groups
    raw_by_tile = np.add.reduceat(raw[order], offsets, dtype=np.int64)
    signed = sizes - raw_by_tile
    path_by_tile = np.add.reduceat(path[order], offsets, dtype=np.int64)
    star_by_tile = np.add.reduceat(star[order], offsets, dtype=np.int64)
    per_address = np.add.reduceat(np.maximum(path, star)[order], offsets, dtype=np.int64)
    return signed + np.maximum(path_by_tile, star_by_tile), signed + per_address


def summary(values, targets):
    index = int(np.argmin(values))
    return {
        "minimum": min(values),
        "maximum": max(values),
        "first_binding_target": int(targets[index]),
        "binding_target_mod_12": int(targets[index] % 12),
    }


def run():
    research = Path(__file__).resolve().parents[1]
    branch = archived_branch(research)
    anchor, stride, phase, first, last, frozen = (
        int(branch[key]) for key in ("H", "stride", "phase", "E0", "E1", "frozen_through")
    )
    targets = np.arange(first, last + 1, stride)
    assert len(targets) == int(branch["lags"]) and np.all(targets % stride == phase)
    wave_primes = run_path(str(research / "5UP_FirstIncidence_ExactOwner_Research_v1.py"))["wave_primes_through"]
    bank = np.array([a for a in wave_primes((anchor + 2) // 2) if a > anchor // 10 and a % 2], dtype=np.int64)
    roots = wave_primes(isqrt(anchor - 1))
    frozen_owners = [q for q in roots if 2 < q <= frozen]
    for q in frozen_owners:
        assert stride % q == 0 and first - bank[-1] >= q * q
        bank = bank[(first - bank) % q != 0]
    assert len(bank) == int(branch["bank"])
    assert 3 <= first - bank[-1] and last - bank[0] < anchor

    raw_at, path_at, star_at = strike_arrays(anchor, [q for q in roots if q > frozen])
    partitions = {width: partition(bank, width) for width in (stride, 4 * stride, 16 * stride)}
    records = {"raw": [], "forest": [], "address_forest": []}
    for width in partitions:
        records[f"tile_forest_{width}"] = []
        records[f"tile_address_forest_{width}"] = []
    for target in targets:
        mirrors = target - bank
        raw, path, star = raw_at[mirrors], path_at[mirrors], star_at[mirrors]
        raw_margin = len(bank) - int(raw.sum())
        forest = raw_margin + int(max(path.sum(), star.sum()))
        address_forest = raw_margin + int(np.maximum(path, star).sum())
        records["raw"].append(raw_margin)
        records["forest"].append(forest)
        records["address_forest"].append(address_forest)
        for width, groups in partitions.items():
            tile_signed, address_signed = tile_signed_margins(raw, path, star, groups)
            tiled = int(np.maximum(tile_signed, 0).sum())
            tiled_address = int(np.maximum(address_signed, 0).sum())
            assert tiled >= max(0, forest) and tiled_address >= max(tiled, address_forest)
            records[f"tile_forest_{width}"].append(tiled)
            records[f"tile_address_forest_{width}"].append(tiled_address)

    assert min(records["raw"]) == int(branch["synchronized_margin"])
    assert min(records["forest"]) == int(branch["forest_margin"])

    # Upper-arm labels enter only here, after all capacity margins are recorded.
    sieve = run_path(str(research / "5UP_Newtons_Shadow_Clock_v2" / "shadow_clock_v2.py"))["sieve"]
    verification = sieve(anchor)
    actual = [int(verification[target - bank].sum()) for target in targets]
    assert all(np.all(np.asarray(values) <= actual) for values in records.values())
    binding = int(np.argmin(records["forest"]))
    mirrors = targets[binding] - bank
    raw, path, star = raw_at[mirrors], path_at[mirrors], star_at[mirrors]
    improvements = {}
    for width, groups in partitions.items():
        tile_signed, address_signed = tile_signed_margins(raw, path, star, groups)
        improvements[width] = {
            "local_forest_choice_gain": int(tile_signed.sum()) - records["forest"][binding],
            "local_clipping_gain": int(np.maximum(-tile_signed, 0).sum()),
            "address_clipping_gain": int(np.maximum(-address_signed, 0).sum()),
        }
        assert sum(improvements[width][key] for key in ("local_forest_choice_gain", "local_clipping_gain")) == (
            records[f"tile_forest_{width}"][binding] - records["forest"][binding]
        )
    by_family = {}
    for residue in sorted(set(targets % 12)):
        member_indices = np.flatnonzero(targets % 12 == residue)
        by_family[f"E{int(residue):02d}"] = {
            key: summary([values[i] for i in member_indices], targets[member_indices])
            for key, values in records.items()
        }
    return {
        "archived_branch": branch,
        "lower_bank_endpoints": [int(bank[0]), int(bank[-1])],
        "absorbed_owners": frozen_owners,
        "source_horizon": isqrt(anchor - 1),
        "families": sorted({f"E{int(target % 12):02d}" for target in targets}),
        "tile_counts": {width: len(groups[1]) for width, groups in partitions.items()},
        "bounds": {key: summary(values, targets) for key, values in records.items()},
        "bounds_by_family": by_family,
        "gains_at_archived_binding_target": improvements,
        "independent_audit": summary(actual, targets),
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
