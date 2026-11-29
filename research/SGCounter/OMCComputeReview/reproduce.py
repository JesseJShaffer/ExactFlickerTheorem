"""Run the deterministic finite audit or collect local CPU medians with --bench."""

import argparse
from collections import Counter
from functools import cache
import json
from math import isqrt
from pathlib import Path
import platform
from statistics import median
import sys
from time import perf_counter_ns
from types import SimpleNamespace
from unittest.mock import patch

from packed_rows import PairRow, RowLattice, RowTemplates, divisor_lattice, eft, paired_ledger
import species_pairs

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "C5_FPSK_Pven_Hecke_v1"))
import c5_p2_fpsk_row_pven_gaps as c5
import probe_v4_p4_countercases_and_fpsk_gates as c4


def endpoints(row, i):
    x, y = row.lo + i, row.y
    a, b = row.anchor
    return ((a - x, b - y), (a + x, b + y))


def ring_ops(ring):
    if ring == "gauss":
        return (eft.gauss_norm, eft.b_pulse_gauss, eft.gauss_pow,
                eft.gauss_primary_decompose, eft.gauss_primes_and_factorizations)
    return (eft.eisen_norm, eft.b_pulse_eisen, eft.eisen_pow,
            eft.eisen_primary_decompose, eft.eisen_primes_and_factorizations)


def source_table(ring, primes):
    norm = ring_ops(ring)[0]
    return [(p, norm(p), divisor_lattice(ring, p)) for p in primes]


def ring_audit(ring):
    bound = 1600
    norm, pulse, power, primary, generate = ring_ops(ring)
    data = generate(bound)
    primes = [p for p in data["primes"] if norm(p) <= isqrt(bound)]
    sources = source_table(ring, primes)
    powers = [(power(p, e), divisor_lattice(ring, power(p, e)))
              for p in primes[:4] for e in (1, 2, 3)]
    totals = Counter()
    cell_counts = [0] * 4
    for anchor in ((0, 0), (3, -2), (-4, 7), (12, 0)):
        for y in (-19, -3, -1, 0, 1, 4, 18):
            for lo, width in ((-4, 0), (3, 1), (-35, 63), (-29, 64), (-36, 65),
                              (-73, 129), (10**25 + 2, 9)):
                row = PairRow(anchor, y, lo, width)
                valid, cells, planes = paired_ledger(row, int(ring == "eisen"), bound, sources)
                assert sum(m.bit_count() for m in cells) == valid.bit_count()
                tot_slots = (1 << width) - 1
                assert all((m & ~tot_slots) == 0 for m in cells)
                templates = RowTemplates(width, [lattice for _, lattice in powers])
                for divisor, lattice in powers:
                    for side, arm in enumerate((-1, 1)):
                        bits = row.hits(lattice, arm)
                        expected = sum(pulse(divisor, endpoints(row, i)[side]) << i for i in range(width))
                        assert expected == bits == row.hits(lattice, arm, templates)
                        totals["depth_arm_slot_comparisons"] += width
                for i in range(width):
                    bit = 1 << i
                    z_pair = endpoints(row, i)
                    norms = [norm(z) for z in z_pair]
                    assert bool(valid & bit) == all(2 <= n <= bound for n in norms)
                    if not valid & bit:
                        continue
                    factors = [data["factors_map"][primary(z)[-1]] for z in z_pair]
                    composite = [sum(e for _, e in f) >= 2 for f in factors]
                    cell = int(composite[0]) + 2 * int(composite[1])
                    assert cells[cell] & bit
                    cell_counts[cell] += 1
                    first_pair = None
                    for p, np, _ in sources:
                        bucket = planes[p]
                        stage = False
                        for side, z in enumerate(z_pair):
                            raw = bool(pulse(p, z))
                            proper = raw and np < norms[side]
                            onset = raw and np * np <= norms[side]
                            owner = composite[side] and factors[side][0][0] == p
                            for name, flag in (("raw", raw), ("proper", proper),
                                               ("onset", onset), ("owner", owner)):
                                assert bool(bucket[name][side] & bit) == flag
                            totals["prime_self_arm_labels"] += raw and not proper
                            totals["proper_above_square_cutoff_arm_labels"] += proper and not onset
                            stage |= proper
                        if stage and first_pair is None:
                            first_pair = p
                        assert bool(bucket["pair_first"] & bit) == (first_pair == p)
                totals["signed_slots"] += width
                totals["rows"] += 1
    assert all(cell_counts) and totals["proper_above_square_cutoff_arm_labels"] > 0
    return dict(totals, primality_bound=bound, source_count=len(sources),
                pair_cells_PP_CP_PC_CC=cell_counts)


def ideal_and_carry():
    ideals = {i for p in (2, 3, 5, 7, 13, 23) for i in eft.d23_prime_ideals_of_p(p)}
    ideals.add((8, 6, 1))
    total = 0
    for a, b, c in sorted(ideals):
        assert eft.is_valid_ideal_hnf(23, a, b, c)
        lattice = RowLattice(a, b, c)
        for y in range(-9, 10):
            row = PairRow((-3, 2), y, -33, 67)
            for side, arm in enumerate((-1, 1)):
                bits = row.hits(lattice, arm)
                for i in range(row.width):
                    x, ey = endpoints(row, i)[side]
                    # Cramer's rule on the two HNF basis columns.
                    expected = eft.b_pulse_z(a*c, c*x-b*ey) * eft.b_pulse_z(a*c, a*ey)
                    assert bool(bits & (1 << i)) == bool(expected)
                    total += 1
    assert RowLattice(2, 0, 1).phase(1) != RowLattice(2, 1, 1).phase(1)
    count = 0
    for target in range(-24, 25):
        for d in range(1, 16):
            qt, rt = divmod(target, d)
            for x in range(-33, 34):
                qx, rx = divmod(x, d)
                borrow = rx > rt
                assert (qt-qx-borrow, rt-rx+d*borrow) == divmod(target-x, d)
                count += 1
    return dict(valid_D23_ideals=len(ideals), ideal_arm_slot_comparisons=total,
                signed_mirror_comparisons=count, mirror_30_7_1=list(divmod(30-1, 7)))


def replay_torus():
    tile = eft.voronoi_tile_gauss((-5, 5))
    tile_norm = sorted(tile, key=eft.gauss_order_key)
    lattices = [divisor_lattice("gauss", p) for p in ((1,1), (1,2), (2,1))]
    result = {}
    for anchor in ((0, 0), (1, 2), (2, 1), (1, 0)):
        winning = set()
        for y in sorted({z[1] for z in tile}):
            xs = [x for x, yy in tile if y == yy]
            lo = min(xs)
            row = PairRow(anchor, y, lo, max(xs) - lo + 1)
            active = sum(1 << (x-lo) for x in xs)
            for lattice in lattices:
                active &= ~(row.hits(lattice, -1) | row.hits(lattice, 1))
            winning.update((x, y) for x in xs if active & (1 << (x-lo)))
        energy = []
        for ordering in (tile, tile_norm):
            indices = [i for i, z in enumerate(ordering) if z in winning]
            energy.append(sum(d*d for d in c4._cyclic_gaps_from_indices(50, indices)))
        result["A_%d_%d" % anchor] = dict(zip(("reim_E_quad", "norm_E_quad"), energy))
    assert result == c4._toroidal_mur_50_check()
    return result


def grid_replay(ring):
    qr, mul, wave, split = ((eft.gauss_qr, eft.gauss_mul, (-5, 5), (1, 2)) if ring == "gauss"
                            else (eft.eisen_hex_qr, eft.eisen_mul, (3, -2), (3, 1)))
    norm, pulse, power, _, _ = ring_ops(ring)
    checked = 0
    for source, depth in ((split, 1), (split, 2), ((2, 0), 1)):
        divisor = power(source, depth)
        lattice = divisor_lattice(ring, divisor)
        for y in (-3, 0, 4):
            row = PairRow((3, -2), y, -37, 75)
            for side, arm in enumerate((-1, 1)):
                bits = row.hits(lattice, arm)
                for i in range(row.width):
                    z = endpoints(row, i)[side]
                    t, slot = qr(z, wave)
                    u, rem = qr(z, divisor)
                    assert eft.gauss_add(mul(wave, t), slot) == z
                    assert eft.gauss_add(mul(divisor, u), rem) == z
                    assert bool(bits & (1 << i)) == (rem == (0, 0)) == bool(pulse(divisor, z))
                    assert norm(rem) < norm(divisor)
                    checked += 1
    return checked


def timed(fn, repeat=7):
    expected = fn()
    samples = []
    for _ in range(repeat):
        t = perf_counter_ns()
        result = fn()
        samples.append(perf_counter_ns() - t)
        assert result == expected
    return round(median(samples) / 1e6, 4)


def raw_query(ring, width):
    _, pulse, _, _, generate = ring_ops(ring)
    primes = generate(80)["primes"]
    sources = source_table(ring, primes)
    lattices = [lattice for _, _, lattice in sources]
    templates = RowTemplates(width, lattices)
    rows = [PairRow((13, -2), y, -width // 2, width) for y in range(-5, 6)]

    def packed(plan):
        counts = []
        for row in rows:
            mask = plan.clip
            for lattice in lattices:
                mask &= ~(row.hits(lattice, -1, plan) | row.hits(lattice, 1, plan))
            counts.append(mask.bit_count())
        return counts

    def strided():
        counts = []
        for row in rows:
            bits = bytearray(b"\x01") * width
            for lattice in lattices:
                for arm in (-1, 1):
                    first = row.strike_start(lattice, arm)
                    if first is not None and first < width:
                        count = 1 + (width-1-first) // lattice.period
                        bits[first::lattice.period] = bytes(count)
            counts.append(bits.count(1))
        return counts

    def scalar():
        counts = []
        for row in rows:
            survivors = 0
            for i in range(width):
                left, right = endpoints(row, i)
                survivors += all(not pulse(p, left) and not pulse(p, right) for p in primes)
            counts.append(survivors)
        return counts

    expected = scalar()
    assert expected == strided() == packed(templates)
    return dict(width=width, rows=len(rows), source_count=len(primes), prefix_clear=sum(expected),
                directed_pulse_ms=timed(scalar, 3), strided_bytearray_ms=timed(strided),
                packed_ms=timed(lambda: packed(templates)),
                packed_including_templates_ms=timed(lambda: packed(RowTemplates(width, lattices))))


def measure_c5():
    data = (eft.gauss_primes_and_factorizations(10000), eft.eisen_primes_and_factorizations(10000))
    reference = c5.run_c5_p2(*data)

    def fast():
        # Cache lifetime is one three-row C5 call. Only replace the clock constructor.
        factory = SimpleNamespace(from_pulse_scan=cache(eft.FPSKRowClock.from_divisor))
        with patch.object(c5, "FPSKRowClock", factory):
            return c5.run_c5_p2(*data)

    assert reference == fast()
    return dict(rows=3, original_c5_ms=timed(lambda: c5.run_c5_p2(*data)),
                cached_native_clock_c5_ms=timed(fast))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    if args.bench:
        result = {"python": platform.python_version(), "machine": platform.machine(),
                  "c5_existing_three_row_consumer": measure_c5(),
                  "raw_prefix_queries": {
                      ring: [raw_query(ring, w) for w in (64, 512, 4096)]
                      for ring in ("gauss", "eisen")}}
    else:
        result = {"ring_checks": {ring: ring_audit(ring) for ring in ("gauss", "eisen")},
                  "dual_grid_endpoint_checks": {r: grid_replay(r) for r in ("gauss", "eisen")},
                  "ideal_and_signed_checks": ideal_and_carry(), "existing_c4": replay_torus()}
    result["species_phase_pairs"] = {
        ring: species_pairs.measure(ring, ring_ops(ring)[-1](10000), timed if args.bench else None)
        for ring in ("gauss", "eisen")}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
