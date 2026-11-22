"""Measure both Goldbach clocks on every physical copy in a primorial stage."""

import argparse
import csv
from itertools import pairwise
from math import isqrt
from pathlib import Path

import numpy as np


def odd_prime_sieve(limit):
    """Index t represents 2t+1. The square pulse preserves its prime seed."""
    flags = np.ones((limit + 1) // 2, dtype=np.bool_)
    flags[0] = False
    for p in range(3, isqrt(limit) + 1, 2):
        if flags[p // 2]:
            flags[p * p // 2 :: p] = False
    return flags


def bits(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")


def primes_in(flags, lo, hi):
    """Odd primes in the half-open interval, in increasing order."""
    return 2 * (np.flatnonzero(flags[lo // 2 : hi // 2]) + lo // 2) + 1


def masks_for_residues(width):
    t = np.arange(width // 2, dtype=np.int32)
    return [bits(t % 6 == i) for i in range(6)]


def trial_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def check_small_copy(row):
    base, width = row["B"], row["W"]
    bank = [g for g in range(base - 1, max(base - width, 3) - 1, -2) if trial_prime(g)]
    direct = resets = largest = 0
    missed = [0] * 6
    for target in range(base, base + width, 2):
        p = next(n for n in range(target - 3, 1, -2) if trial_prime(n))
        easy = trial_prime(target - p)
        resets += target == p + 3
        direct += easy
        rank = next(i for i, g in enumerate(bank, 1) if trial_prime(target - g))
        largest = max(rank, largest)
        if not easy and rank > 8:
            missed[target % 12 // 2] += 1
    assert (resets, direct, largest) == (row["resets"], row["direct"], row["seam_rank"])
    assert missed == [row[f"either8_miss_r{r}"] for r in range(0, 12, 2)]


def anchor_rows(flags, base, width, phase_floor):
    """Read E-3 in increasing order. Independently count primes in each clipped gap."""
    end = base + width
    pred = base - 3
    while not flags[pred // 2]:
        pred -= 2
    after = end - 3
    while not flags[after // 2]:
        after += 2
    anchors = primes_in(flags, pred, after + 1)
    p, q = anchors[:-1], anchors[1:]
    lo = np.maximum(3, base - p)
    hi = np.minimum(q + 2 - p, end - p)
    assert np.all(lo < hi)
    # Count all primes strictly below each upper or lower bound.
    bound = int(hi.max())
    integers = np.arange(bound, dtype=np.int32)
    is_prime = (integers % 2 == 1) & flags[integers // 2]
    is_prime[2] = True
    rank = np.concatenate(([0], np.cumsum(is_prime)))
    count_from_offsets = int((rank[hi] - rank[lo]).sum())
    starts = primes_in(flags, base - 3, end - 3)
    physical_count = int(np.count_nonzero(flags[base // 2 : end // 2]))
    assert starts.size == physical_count + int(flags[(base - 1) // 2]) - int(flags[(end - 1) // 2])
    assert np.all((starts + 3) % 3 != 0)
    assert p.size == starts.size + (pred + 3 < base)

    direct = np.empty(width // 2, dtype=np.bool_)
    retained = pred
    forced = 0
    for first in range(0, width // 2, 131072):
        last = min(first + 131072, width // 2)
        targets = base + 2 * np.arange(first, last, dtype=np.int64)
        possible = targets - 3
        running = np.where(flags[possible // 2], possible, retained)
        np.maximum.accumulate(running, out=running)
        retained = running[-1]
        offset = targets - running
        direct[first:last] = flags[offset // 2]
        protected = offset < phase_floor[first:last]
        assert np.all(direct[first:last][protected])
        forced += int(np.count_nonzero(protected))
        threeven_five = (targets % 3 == 0) & flags[(targets - 5) // 2]
        assert np.all(running[threeven_five] == targets[threeven_five] - 5)
    direct_bits = bits(direct)
    assert direct_bits.bit_count() == count_from_offsets
    assert pred + 3 < base and base - pred < phase_floor[0]
    return direct_bits, forced, physical_count, starts.size, pred, int(np.max(q - p))


def boundary_rows(flags, base, width, direct, lower_signal, distance_limit):
    """Retain odd primes from the preceding wave, ordered by distance to its end."""
    all_even = (1 << (width // 2)) - 1
    bank = primes_in(flags, max(3, base - min(width, distance_limit)), base)[::-1]
    boundary = 0
    eight = None
    combined_rank = 0 if direct == all_even else None
    seam_rank = None
    last_target = None
    last_distance = None
    for rank, g in enumerate(bank, 1):
        distance = base - int(g)
        live = all_even ^ (direct | boundary)
        prior_missing = all_even ^ boundary
        boundary |= (lower_signal >> (distance // 2)) & all_even
        if combined_rank is None and direct | boundary == all_even:
            combined_rank = rank
            last_target = base + 2 * ((live & -live).bit_length() - 1)
        if rank == 8:
            eight = boundary
        if boundary == all_even and seam_rank is None:
            seam_rank = rank
            last_distance = distance
            phase = 2 * ((prior_missing & -prior_missing).bit_length() - 1)
            assert flags[(phase + distance) // 2]
        if seam_rank is not None and rank >= 8:
            break
    if eight is None:
        eight = boundary
    return eight, boundary, seam_rank, last_distance, combined_rank, last_target


def audit(max_source):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    stages = []
    width = 1
    phi = 1
    for p, q in pairwise(primes):
        width *= p
        phi *= p - 1
        if 5 <= p <= max_source:
            stages.append((p, q, width, phi))
    limit = stages[-1][1] * stages[-1][2] + 10000
    flags = odd_prime_sieve(limit)
    rows = []
    for p, q, width, phi in stages:
        rail_masks = masks_for_residues(width)
        phases = 2 * np.arange(width // 2, dtype=np.int32)
        phase_floor = np.full(width // 2, q * q, dtype=np.uint16)
        for source in reversed([s for s in primes if 2 < s <= p]):
            phase_floor[phases % source != 0] = source * source
        distance_limit = 12000
        lower_signal = bits(flags[: (width + min(width, distance_limit)) // 2 + 1])
        for j in range(1, q):
            base = j * width
            direct, forced, num_primes, resets, pred, max_gap = anchor_rows(flags, base, width, phase_floor)
            eight, covered, seam_rank, distance, combined_rank, last = boundary_rows(
                flags, base, width, direct, lower_signal, distance_limit
            )
            # Unit slots of the unreflected head repeat exactly in every complete copy.
            assert num_primes <= phi
            row = dict(p=p, q=q, W=width, j=j, B=base, even_slots=width // 2,
                       head_units=phi, primes=num_primes, resets=resets,
                       entering_anchor=pred, entering_shift=(base - pred - 3) // 2,
                       max_gap_touching=max_gap, phase_forced=forced, direct=direct.bit_count(),
                       seam8=eight.bit_count(), either8=(direct | eight).bit_count(),
                       seam_misses=width // 2 - covered.bit_count(),
                       either_misses=width // 2 - (direct | covered).bit_count(),
                       seam_rank=seam_rank, seam_distance=distance,
                       either_rank=combined_rank, last_either_target=last)
            for rail in range(0, 12, 2):
                mask = rail_masks[((rail - base) % 12) // 2]
                row[f"either8_miss_r{rail}"] = (mask & ~(direct | eight)).bit_count()
            assert sum(row[f"either8_miss_r{r}"] for r in range(0, 12, 2)) == width // 2 - row["either8"]
            if p <= 11:
                check_small_copy(row)
            rows.append(row)
        current = rows[-(q - 1):]
        worst = max(current, key=lambda x: x["either_rank"] or 0)
        print(f"{p}# W={width:,}, {q-1} copies, "
              f"{min(r['primes'] for r in current):,}..{max(r['primes'] for r in current):,} primes, "
              f"{sum(r['direct'] for r in current):,} anchor hits, "
              f"{sum(r['either_misses'] for r in current):,} combined misses, "
              f"largest successful combined rank {worst['either_rank']} at copy {worst['j']}",
              flush=True)
    return rows


def next_copy_check():
    """Freeze the preceding stage's physical depth and try the first 23# copy."""
    width = 223092870
    old_depth = 4003
    search_depth = 12000
    flags = odd_prime_sieve(width + search_depth)
    signal = bits(flags)
    all_even = (1 << (width // 2)) - 1
    covered = 0
    old_missing = None
    last_rank = None
    for rank, g in enumerate(primes_in(flags, width - search_depth, width)[::-1], 1):
        distance = width - int(g)
        if old_missing is None and distance > old_depth:
            old_missing = all_even ^ covered
        previous = covered
        covered |= (signal >> (distance // 2)) & all_even
        if covered == all_even and last_rank is None:
            remaining = all_even ^ previous
            phase = 2 * ((remaining & -remaining).bit_length() - 1)
            last_rank = rank
            print(f"23# first copy complete at rank {rank}, depth {distance}, "
                  f"last example {width + phase} = {g} + {phase + distance}")
        if old_missing is not None and last_rank is not None:
            break
    assert old_missing is not None
    print(f"23# first copy, {width // 2:,} even targets, "
          f"{old_missing.bit_count()} misses at frozen depth {old_depth}")
    while old_missing:
        bit = old_missing & -old_missing
        print("missed target", width + 2 * (bit.bit_length() - 1))
        old_missing ^= bit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-source", type=int, choices=(5, 7, 11, 13, 17, 19), default=19)
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--next-copy", action="store_true", help="also test the frozen depth on the first 23# copy")
    args = parser.parse_args()
    records = audit(args.max_source)
    if args.csv is not None:
        with args.csv.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=records[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(records)
    if args.next_copy:
        next_copy_check()
