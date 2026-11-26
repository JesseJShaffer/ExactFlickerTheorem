"""Bisect the signed Goldbach FTDM rows at primorial multiples on the physical number line."""

import argparse
from bisect import bisect_left, bisect_right
import csv
from math import isqrt, prod
from pathlib import Path

import numpy as np

from audit_goldbach_half_root_family import (
    BASE, STEP, audit_direction, head_mask, odd_prime_oracle, prime, primes_through,
    unordered_oracle_count, write_csv,
)


class PrimorialPartition:
    def __init__(self, target, stage):
        self.target = target
        self.midpoint = target // 2
        self.primes = primes_through(stage)
        self.width = prod(self.primes)
        self.blocks = (self.midpoint - 1) // self.width + 1
        self.bounds = [(max(5, h*self.width), min((h+1)*self.width, self.midpoint))
                       for h in range(self.blocks)]
        self.charges = {name: np.zeros(self.blocks, dtype=np.int64)
                        for name in ("lower_products", "upper_products", "partner7_products", "shared_owner")}

    def row_slice(self, lo, hi):
        """j with lo <= a0-6j < hi. The lower address decreases as j grows."""
        stop = self.lower.slots
        start = min(stop, max(0, (self.lower.first - hi) // 6 + 1))
        end = min(stop, max(0, (self.lower.first - lo) // 6 + 1))
        return slice(start, end)

    def mask_counts(self, mask):
        return [int(np.count_nonzero(mask[rows])) for rows in self.slices]

    def histogram(self, indices):
        addresses = self.lower.first - 6*indices
        return np.bincount(addresses // self.width, minlength=self.blocks)

    def read_head(self, lower, upper, clear):
        self.lower = lower
        assert lower.stride == -6 and upper.stride == 6
        self.slices = [self.row_slice(lo, hi) for lo, hi in self.bounds]
        self.supply = self.mask_counts(clear)
        w = self.width
        target = self.target
        # These are physical lower-address residues on the given signed mod-6 ray.
        residues = np.arange(lower.first % 6, w, 6, dtype=np.int64)
        allowed = np.ones(len(residues), dtype=np.bool_)
        sources = [p for p in self.primes if p > 3]
        for p in sources:
            allowed &= (residues % p != 0) & ((target-residues) % p != 0)
        admitted = residues[allowed]
        self.crt_mass = prod(p - (1 if target % p == 0 else 2) for p in sources)
        assert len(admitted) == self.crt_mass

        def raw_prefix(x):
            cycles, phase = divmod(x, w)
            return cycles*self.crt_mass + int(admitted.searchsorted(phase))

        self.raw = [raw_prefix(hi) - raw_prefix(lo) for lo, hi in self.bounds]
        # A proper-pulse survivor removed by raw divisibility must have a prime self.
        seeds = {a for p in sources for a in (p, target-p)
                 if 5 <= a < self.midpoint and a % 6 == lower.first % 6
                 and all(n < q*q or n % q for n in (a, target-a) for q in sources)}
        self.seeds = [0]*self.blocks
        for a in seeds:
            self.seeds[a // w] += 1
        stage_head = head_mask((lower, upper), self.primes, self.primes[-1])
        assert self.mask_counts(stage_head) == [r+s for r, s in zip(self.raw, self.seeds)]

    def read_products(self, label, indices, partner7):
        if len(indices):
            self.charges[label + "_products"] += self.histogram(indices)
            self.charges["partner7_products"] += self.histogram(indices[partner7])

    def read_shared(self, positions):
        if len(positions):
            self.charges["shared_owner"] += self.histogram(positions)

    def read_winners(self, left, right, both, clear):
        self.lower_hits = self.histogram(left)
        self.upper_hits = self.histogram(right)
        self.double_hits = self.histogram(both)
        self.winners = self.mask_counts(clear)

    def rows(self, metadata):
        eq, er = divmod(self.target, self.width)
        for h, ((lo, hi), rows) in enumerate(zip(self.bounds, self.slices)):
            slots = rows.stop - rows.start
            borrow_rows = self.row_slice(max(lo, min(hi, h*self.width + er + 1)), hi)
            borrows = borrow_rows.stop - borrow_rows.start
            for j in (rows.start, rows.stop-1) if slots else ():
                a = self.lower.value(j)
                aq, ar = divmod(a, self.width)
                assert aq == h and lo <= a < hi
                assert (eq-aq-int(er < ar), (er-ar) % self.width) == divmod(self.target-a, self.width)
            charges = {key: int(v[h]) for key, v in self.charges.items()}
            products = charges["lower_products"] + charges["upper_products"]
            placed = int(self.lower_hits[h] + self.upper_hits[h]) - charges["shared_owner"]
            distinct = int(self.double_hits[h]) - charges["shared_owner"]
            raw_floor = self.supply[h] - products
            partner7_floor = self.supply[h] - charges["partner7_products"]
            placed_floor = self.supply[h] - placed
            stage_supply = self.raw[h] + self.seeds[h]
            assert self.supply[h] <= stage_supply <= slots
            assert raw_floor <= partner7_floor <= placed_floor <= self.winners[h]
            assert placed_floor + distinct == self.winners[h]
            yield {
                **metadata, "target_q": eq, "target_r": er, "block_q": h,
                "a_lo": lo, "a_hi_exclusive": hi, "u_min": self.target-hi+1, "u_max": self.target-lo,
                "slots": slots, "borrow_slots": borrows, "raw_stage": self.raw[h],
                "prime_self_rows": self.seeds[h], "stage_supply": stage_supply, "supply": self.supply[h],
                **charges, "lower_hits": int(self.lower_hits[h]), "upper_hits": int(self.upper_hits[h]),
                "distinct_owners": distinct, "raw_floor": raw_floor, "partner7_floor": partner7_floor,
                "placed_floor": placed_floor, "pairs": self.winners[h],
            }


def summarize(rows, stats, crt_mass):
    def total(key):
        return sum(row[key] for row in rows)

    for block_key, ray_key in (
        ("slots", "slots"), ("supply", "supply"), ("lower_hits", "lower_hits"),
        ("upper_hits", "upper_hits"), ("shared_owner", "shared_owner"),
        ("distinct_owners", "distinct_owners"), ("raw_floor", "all_product_floor"),
        ("partner7_floor", "partner7_floor"), ("placed_floor", "signed_floor"), ("pairs", "ray_pairs"),
    ):
        assert total(block_key) == stats[ray_key], (block_key, stats)
    raw = total("raw_floor")
    width, midpoint = rows[0]["W"], rows[0]["E"] // 2
    cut_positions = [row["a_lo"] for row in rows[1:]]
    # Ties select the smaller physical address. The left and right intervals are nonempty.
    nearest = min(cut_positions, key=lambda c: (abs(2*c-midpoint-5), c), default=None)

    def split(cut):
        if cut is None:
            return "", "", max(0, raw)
        left = sum(row["raw_floor"] for row in rows if row["a_hi_exclusive"] <= cut)
        right = raw-left
        return left, right, max(0, left) + max(0, right)

    first = width if width in cut_positions else None
    first_left, first_right, first_floor = split(first)
    near_left, near_right, near_floor = split(nearest)
    # Rounding the lower-half midpoint down keeps the left child below the first possible late square.
    square_cut = min(midpoint // 2, (stats["head"]+1)**2) // width * width
    square_left = [r for r in rows if r["a_hi_exclusive"] <= square_cut]
    assert all(r["lower_products"] == 0 and r["placed_floor"] == r["pairs"] for r in square_left)
    result = {
        "blocks": len(rows), "crt_per_full_block": crt_mass, "raw_stage": total("raw_stage"),
        "prime_self_rows": total("prime_self_rows"), "stage_supply": total("stage_supply"),
        "supply": total("supply"), "all_products": total("lower_products") + total("upper_products"),
        "raw_floor": raw, "first_cut": first or "", "first_left_raw": first_left,
        "first_right_raw": first_right, "first_floor": first_floor, "nearest_cut": nearest or "",
        "nearest_left_raw": near_left, "nearest_right_raw": near_right, "nearest_floor": near_floor,
        "negative_raw_blocks": sum(row["raw_floor"] < 0 for row in rows),
        "zero_raw_blocks": sum(row["raw_floor"] == 0 for row in rows),
        "raw_floor_all_blocks": sum(max(0, row["raw_floor"]) for row in rows),
        "partner7_floor": total("partner7_floor"),
        "partner7_floor_all_blocks": sum(max(0, row["partner7_floor"]) for row in rows),
        "placed_floor": total("placed_floor"),
        "placed_floor_all_blocks": sum(max(0, row["placed_floor"]) for row in rows), "pairs": total("pairs"),
        "square_cut": square_cut or "", "square_left_slots": sum(r["slots"] for r in square_left),
        "square_left_stage": sum(r["stage_supply"] for r in square_left),
        "square_left_supply": sum(r["supply"] for r in square_left),
        "square_left_upper_products": sum(r["upper_products"] for r in square_left),
        "square_left_raw_floor": sum(r["raw_floor"] for r in square_left),
        "square_left_pairs": sum(r["pairs"] for r in square_left),
    }
    assert max(first_floor, near_floor) <= result["raw_floor_all_blocks"] <= result["pairs"]
    return result


def fixed_first_block_obstruction():
    """Construct a member of the progression whose first W-block has no prime pair."""
    width = prod(primes_through(17))
    primes = primes_through(2*width)
    lower_primes = [a for a in primes if 5 <= a < width and a % 6 == 1]
    owners = [q for q in primes if q > width][:len(lower_primes)]
    assert len(owners) == len(lower_primes)
    index, modulus = 0, 1
    for a, q in zip(lower_primes, owners):
        residue = (a-BASE) * pow(STEP, -1, q) % q
        digit = (residue-index) * pow(modulus, -1, q) % q
        index += modulus*digit
        modulus *= q
    assert 0 <= index < modulus
    target = BASE + STEP*(index+modulus)
    for a, q in zip(lower_primes, owners):
        assert target-a > q and (target-a) % q == 0
    print(f"Fixed first block CRT: {len(owners)} lower primes, owners {owners[0]}..{owners[-1]}, "
          f"index modulus {modulus.bit_length()} bits, target {target.bit_length()} bits", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-t", type=int, default=32)
    parser.add_argument("--summary", type=Path, required=True)
    parser.add_argument("--blocks", type=Path, required=True)
    parser.add_argument("--reference", type=Path, help="Previous unsplit CSV to check the family rays")
    args = parser.parse_args()
    if args.last_t < 0 or len({p.resolve() for p in (args.summary, args.blocks, args.reference) if p}) != (
        2 + int(args.reference is not None)
    ):
        parser.error("Choose a nonnegative last t and distinct input and output paths.")
    fixed_first_block_obstruction()
    targets = [(BASE + STEP*t, 17, "family", t) for t in range(args.last_t + 1)]
    for stage in (13, 17, 19):
        w = prod(primes_through(stage))
        targets.extend([(2*w, stage, "center_W", ""), (4*w, stage, "center_2W", ""),
                        (2*w+4, stage, "offset_W_plus_2", "")])
    oracle = odd_prime_oracle(max(e for e, _, _, _ in targets))
    reference = {}
    if args.reference:
        with args.reference.open() as file:
            reference = {(int(row["E"]), int(row["delta"])): row for row in csv.DictReader(file)}
    summary, ledger = [], []
    family_base = None
    for target, stage, selection, index in targets:
        head = isqrt(target-5) // 2
        assert stage <= head
        small = primes_through((target-5) // (head+1))
        classes = {r: np.array([q for q in small if q % 6 == r], dtype=np.int64) for r in (1, 5)}
        directions = {0: (2, -2), 1: (2,), 2: (-2,)}[target % 3]
        target_summaries = []
        for delta in directions:
            partition = PrimorialPartition(target, stage)
            w = partition.width
            stats, _ = audit_direction(target, delta, small, classes, oracle, partition)
            if args.reference and selection == "family":
                old = reference[(target, delta)]
                assert all(value == int(old[key]) for key, value in stats.items())
            meta = {"selection": selection, "t": index, "E": target, "delta": delta,
                    "stage": stage, "W": w, "head": head}
            rows = list(partition.rows(meta))
            result = summarize(rows, stats, partition.crt_mass)
            if selection == "family":
                assert STEP == 74*w and divmod(target // 2, w) == (37*index, BASE // 2)
                if index == 0:
                    family_base = result["stage_supply"]
                assert result["stage_supply"] == family_base + 37*partition.crt_mass*index
                cut = result["square_cut"] or 0
                assert cut == w*(37*index // 2)
                assert result["square_left_stage"] == partition.crt_mass*(37*index // 2)
                quotient_count = 0
                for q in small[bisect_right(small, head):bisect_right(small, stats["sqrt_horizon"])]:
                    cofactors = classes[q % 6]
                    first = max(q, (target-cut) // q + 1)
                    last = (target-5) // q
                    quotient_count += max(0, bisect_right(cofactors, last) - bisect_left(cofactors, first))
                assert quotient_count == result["square_left_upper_products"]
            ledger.extend(rows)
            target_summaries.append({**meta, **result})
        seed3 = int(prime(target-3))
        diagonal = int(prime(target // 2))
        actual = unordered_oracle_count(target, oracle)
        assert actual == sum(r["pairs"] for r in target_summaries) + seed3 + diagonal
        for row in target_summaries:
            row.update(seed3=seed3, diagonal=diagonal, total_pairs=actual)
        summary.extend(target_summaries)
        print(f"{selection:>15} {target:>12}  pairs {actual:>9}  raw gain after all cuts "
              f"{sum(r['raw_floor_all_blocks']-r['raw_floor'] for r in target_summaries):>8}", flush=True)
    write_csv(args.summary, summary)
    write_csv(args.blocks, ledger)


if __name__ == "__main__":
    main()
