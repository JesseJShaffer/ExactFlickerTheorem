#!/usr/bin/env python3
"""Reconstruct twelve finite Pven pair partitions against the archived V12 diagnostic."""
import argparse
import hashlib
import importlib.util
import json
import math
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

SCRIPT_HASH = "6d0423b8a673be9e8a8955e54aabd7de9de930629c21870e6936c75ea84a4825"
ROWS_HASH = "88523ff131626543ec769299bbae952991adfdaec91b905c87f5e6822ce7f12e"
# Independently recorded in the November handoff: occupied owner pairs,
# pairs with at least two physical cofactors, and largest such cell.
HANDOFF = {
    (2097153, 1451): (163, 48, 47), (2097153, 1453): (176, 51, 47),
    (2097153, 1459): (172, 52, 44), (2097154, 1451): (159, 44, 48),
    (2097154, 1453): (163, 42, 48), (2097154, 1459): (143, 41, 47),
    (111546646, 10567): (824, 233, 352), (111546646, 10589): (816, 231, 350),
    (111546646, 10597): (799, 223, 349), (111546648, 10567): (928, 248, 271),
    (111546648, 10589): (916, 258, 268), (111546648, 10597): (920, 248, 271),
}


def checked_file(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"V12 source identity mismatch for {path.name}")
    return data


def native_row(module, row, primorial_below):
    M, ell = row["M"], row["upper_owner_ell"]
    E = 2 * M
    canonical = math.isqrt(M - 1)
    while not module.prime_by_trial(canonical):
        canonical -= 1
    q = canonical + 1
    lo, hi = max(ell, M // ell + 1), (E - 3) // ell
    assert module.prime_by_trial(ell) and ell * ell > M - 1 >= hi
    assert [lo, hi, q] == [row["window"]["lower"], row["window"]["upper"],
                           row["selected_lower_owner_cutoff_q"]]
    generators = module.primes_le_sieve(math.isqrt(hi))
    support, selected = [], []
    full_keys, pairs = defaultdict(list), defaultdict(list)
    selected_pairs = defaultdict(list)
    other_upper_owners = 0
    examples = []
    for k in range(lo, hi + 1):
        x, y = E - ell * k, ell * k
        fx = module.factor(x)
        p, g = fx[0][0], fx[-1][0]
        lower_registers = module.rsc(x)
        height = lower_registers[0] + 2 * lower_registers[6] + 3 * lower_registers[3]
        if not (5 <= p < q and height >= 2):
            continue
        lower_species = module.classify(lower_registers)
        nxt = module.next_prime(p)
        next2 = module.next_prime(nxt)
        global_birth = module.first_birth(lower_species, 5, 7, 11)
        owner_birth = module.first_birth(lower_species, p, nxt, next2)
        lower_clip = max(lo - 1, module.nat_sub(module.nat_sub(E, g ** height), 1) // ell)
        upper_clip = min(hi, *(module.nat_sub(E, v) // ell
                              for v in (global_birth, owner_birth, p ** height)))
        gpf_cap = min(module.gpf_cap(lower_species, 5, 7, 11, M - 1),
                      module.gpf_cap(lower_species, p, nxt, next2, M - 1))
        if not (lower_clip < k <= upper_clip and g <= gpf_cap):
            continue

        upper_registers = module.rsc(y)
        fy = module.factor(y)
        s = fy[0][0]
        t, u = x // p, y // s
        assert x == p * t and y == s * u and E == p * t + s * u
        assert 1 < t and 1 < u and p * p <= x and s * s <= y
        assert math.gcd(t, primorial_below(p)) == math.gcd(u, primorial_below(s)) == 1
        assert p ** height <= x <= g ** height
        assert s <= math.isqrt(E - 3)
        support.append(k)
        full_keys[p, g, lower_registers, upper_registers].append(k)
        pairs[p, s].append(k)
        other_upper_owners += s != ell
        hit = module.pulse(math.isqrt(hi), k, generators)
        assert hit == module.prime_by_trial(k)
        assert bool(hit) == (s == ell), (M, ell, k, s)
        if hit:
            selected.append(k)
            selected_pairs[p, s].append(k)
            assert s == ell and sum(e for _, e in fy) == 2
        if (M, ell) == (2097153, 1451) and k in (1451, 1457):
            examples.append(dict(k=k, x=x, y=y, lower_owner=p, upper_owner=s,
                                 t=t, u=u, cofactor_pulse=hit,
                                 lower_GPF=g, lower_species=lower_species,
                                 upper_species=module.classify(upper_registers),
                                 lower_RSC=lower_registers, upper_RSC=upper_registers))

    for values, key in [(support, "support_sha256"), (selected, "selected_sha256"),
                        (sorted(full_keys.items()), "full_keyed_cell_catalog_sha256")]:
        assert module.digest_value(values) == row[key], (M, ell, key)
    assert len(support) == row["support_count"] == sum(map(len, pairs.values()))
    assert len(selected) == row["selected_tail_count"] == row["pulse_tally"]
    assert len(selected) == sum(map(len, selected_pairs.values()))
    statistics = (len(pairs), sum(len(v) > 1 for v in pairs.values()),
                  max(map(len, pairs.values())))
    assert statistics == HANDOFF[M, ell], (M, ell, statistics)
    return dict(M=M, ell=ell, physical=hi-lo+1, support=len(support), selected=len(selected),
                full_keys=len(full_keys), full_support_pair_cells=statistics[0],
                pair_cells_with_multiple_addresses=statistics[1], largest_pair_cell=statistics[2],
                supported_addresses_with_upper_owner_different_from_ell=other_upper_owners,
                selected_pair_cells=len(selected_pairs), support_sha256=row["support_sha256"],
                selected_sha256=row["selected_sha256"],
                full_keyed_cell_catalog_sha256=row["full_keyed_cell_catalog_sha256"],
                pair_catalog_sha256=module.digest_value(sorted(pairs.items())), examples=examples)


def main():
    if not __debug__:
        sys.exit("Run without Python optimization so every check is active.")
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v12-dir", required=True, type=Path,
                        help="directory containing both archived native_species_owner_quota files")
    parser.add_argument("--output", required=True, type=Path)
    options = parser.parse_args()
    source = options.v12_dir / "native_species_owner_quota.py"
    checked_file(source, SCRIPT_HASH)
    baseline = json.loads(checked_file(source.with_suffix(".json"), ROWS_HASH))
    spec = importlib.util.spec_from_file_location("v12_quota", source)
    native = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(native)

    @lru_cache(maxsize=None)
    def primorial_below(p):
        return math.prod(native.primes_le_sieve(p - 1))

    rows = [native_row(native, r, primorial_below) for r in baseline["rows"]]
    assert len(rows) == len(HANDOFF) and {(r["M"], r["ell"]) for r in rows} == HANDOFF.keys()
    summed = ("physical", "support", "selected", "full_keys", "full_support_pair_cells",
              "supported_addresses_with_upper_owner_different_from_ell")
    totals = {key: sum(r[key] for r in rows) for key in summed}
    output = {"scope": "5 December 2026 reconstruction of the bounded twelve-row Pven check",
              "evidence": "Finite Python checks against V12; no V13 Lean compilation",
              "input_sha256": {source.name: SCRIPT_HASH, source.with_suffix(".json").name: ROWS_HASH},
              "row_hashes_matched": ["support", "selected", "full_keyed_cell_catalog"],
              "upper_owner_selector": "At every supported address, LPF(ell*k) = ell iff the cofactor pulse is 1, with ell <= k < ell^2.",
              "historical_row_counts_matched": ["full_support_pair_cells",
                  "pair_cells_with_multiple_addresses", "largest_pair_cell"],
              "units": "Totals count (M, ell, k) row addresses or row-local occupied cells.",
              "totals": totals, "rows": rows}
    options.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
