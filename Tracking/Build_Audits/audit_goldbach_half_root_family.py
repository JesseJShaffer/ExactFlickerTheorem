"""Test the half-square-root owner-3 certificate and independently count physical prime pairs."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
import csv
from dataclasses import dataclass
from math import isqrt, prod
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np

from audit_goldbach_offset_cofactors import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_signed_owner_rows import prime


BASE = 7292
STEP = 37_777_740
BLOCK = 1 << 20
PERIOD = 2 * 5 * 7 * 11 * 13 * 17


@dataclass(frozen=True)
class Endpoint:
    first: int
    stride: int
    slots: int

    def value(self, j):
        return self.first + self.stride * j

    def pulse(self, q):
        """Square-onset positions for one source on this physical address progression."""
        if self.stride > 0:
            lo, stop = max(0, (q*q - self.first + 5) // 6), self.slots
        else:
            lo, stop = 0, min(self.slots, 1 + (self.first - q*q) // 6)
        residue = -self.first * pow(self.stride, -1, q) % q
        return slice(lo + (residue - lo) % q, max(0, stop), q)

    def prime_cofactors(self, q, classes):
        """Return all prime r >= q for which qr is on this endpoint interval."""
        last = self.value(self.slots - 1)
        lo, hi = sorted((self.first, last))
        # Every prime q > 3 is its own inverse modulo 6.
        possible = classes[(self.first * q) % 6]
        left = bisect_left(possible, max(q, (lo + q - 1) // q))
        right = bisect_right(possible, hi // q)
        return possible[left:right]


def head_mask(endpoints, primes, head):
    slots = endpoints[0].slots
    clear = np.ones(slots, dtype=np.bool_)
    pulses = [end.pulse(q) for q in primes if 3 < q <= head for end in endpoints]
    for start in range(0, slots, BLOCK):
        stop = min(start + BLOCK, slots)
        for pulse in pulses:
            lo = max(start, pulse.start)
            first = lo + (pulse.start - lo) % pulse.step
            clear[first:min(stop, pulse.stop):pulse.step] = False
    return clear


def odd_prime_oracle(maximum):
    """Segmented ordinary Eratosthenes on odd integers. Index i represents 2i+1."""
    flags = np.ones((maximum + 1) // 2, dtype=np.bool_)
    flags[0] = False
    # Independent small-prime table, built in natural coordinates.
    small = [q for q in range(3, isqrt(maximum) + 1, 2) if prime(q)]
    for lo in range(0, len(flags), BLOCK):
        hi = min(lo + BLOCK, len(flags))
        for q in small:
            onset = q*q // 2
            if onset >= hi:
                break
            first = max(lo, onset)
            flags[first + (onset - first) % q:hi:q] = False
    return flags


def unordered_oracle_count(target, flags):
    midpoint = target // 2
    count = int(target == 4)
    # Odd lower endpoints from 3 to M inclusive, across every residue class.
    stop = (midpoint + 1) // 2
    for lo in range(1, stop, BLOCK):
        hi = min(stop, lo + BLOCK)
        count += int(np.count_nonzero(flags[lo:hi] & flags[midpoint-hi:midpoint-lo][::-1]))
    return count


def endpoint_oracle_view(end, lo, hi, flags):
    first, last = end.value(lo) // 2, end.value(hi - 1) // 2
    if first <= last:
        return flags[first:last+1:3]
    return flags[last:first+1:3][::-1]


def audit_direction(target, delta, small, classes, oracle, partition=None):
    midpoint = target // 2
    ceiling = isqrt(target - 5)
    head = ceiling // 2
    assert target - 5 < (head + 1)**3 and head >= 3
    first_upper = midpoint + 1 + (3 + delta - (midpoint + 1)) % 6
    slots = 1 + (target - 5 - first_upper) // 6
    upper = Endpoint(first_upper, 6, slots)
    lower = Endpoint(target - first_upper, -6, slots)
    assert slots > 0 and lower.first % 6 in (1, 5)
    clear = head_mask((lower, upper), small, head)
    supply = int(np.count_nonzero(clear))
    if partition is not None:
        partition.read_head(lower, upper, clear)
    totals = Counter()
    positions = {"lower": [], "upper": []}
    samples = {}

    for q in small[bisect_right(small, head):bisect_right(small, ceiling)]:
        hits = {}
        for label, end in (("lower", lower), ("upper", upper)):
            cofs = end.prime_cofactors(q, classes)
            n = q * cofs
            indices = (n - end.first) // end.stride
            totals["all_products"] += len(indices)
            partner = target - n
            admits = np.ones(len(n), dtype=np.bool_)
            for p in (5, 7):
                if p <= head:
                    admits &= (partner < p*p) | (partner % p != 0)
            totals["partner7_products"] += int(np.count_nonzero(admits))
            if partition is not None:
                partition.read_products(label, indices, admits)
            keep = clear[indices]
            placed = indices[keep]
            if end.stride < 0:
                placed = placed[::-1]
            # Compare the actual addresses, not just the count of factor products.
            pulse = end.pulse(q)
            expected = pulse.start + q * np.flatnonzero(clear[pulse])
            assert np.array_equal(placed, expected), (target, delta, label, q)
            hits[label] = placed
            if len(placed):
                positions[label].append(placed)
                square = int(len(cofs) > 0 and cofs[0] == q and keep[0])
                totals[label + "_squares"] += square
                if square:
                    samples.setdefault(label + "_square", int(indices[0]))
                if len(placed) > square:
                    mixed = indices[keep & (cofs != q)]
                    samples.setdefault(label + "_mixed", int(mixed[0]))
        if target % q == 0:
            shared = np.intersect1d(hits["lower"], hits["upper"], assume_unique=True)
            totals["shared_owner"] += len(shared)
            if partition is not None:
                partition.read_shared(shared)
            if len(shared):
                samples.setdefault("shared_owner", int(shared[0]))

    def ordered(label):
        parts = positions[label]
        hits = np.sort(np.concatenate(parts)) if parts else np.empty(0, dtype=np.int64)
        assert np.all(hits[1:] != hits[:-1]), (target, label, "duplicate endpoint owner")
        return hits

    left, right = ordered("lower"), ordered("upper")
    both = np.intersect1d(left, right, assume_unique=True)
    distinct = len(both) - totals["shared_owner"]
    if distinct:
        # Mixed owners cannot divide both endpoints at the same cofactor.
        for j in both:
            if min(trial_factors(lower.value(int(j)))) != min(trial_factors(upper.value(int(j)))):
                samples["distinct_owners"] = int(j)
                break
        assert "distinct_owners" in samples
    incidences = len(left) + len(right) - totals["shared_owner"]
    floor = supply - incidences
    clear[left] = False
    clear[right] = False
    count = int(np.count_nonzero(clear))
    if partition is not None:
        partition.read_winners(left, right, both, clear)
    assert count == floor + distinct
    assert len(left) + len(right) <= totals["partner7_products"] <= totals["all_products"]
    # Compare every winning coordinate against independently generated prime flags.
    for lo in range(0, slots, BLOCK):
        hi = min(lo + BLOCK, slots)
        expected = endpoint_oracle_view(lower, lo, hi, oracle) & endpoint_oracle_view(upper, lo, hi, oracle)
        assert np.array_equal(clear[lo:hi], expected), (target, delta, lo)
    if count:
        samples["winner"] = int(np.argmax(clear))

    if target % 12 == 8:
        # Standalone quotient-interval count. The even midpoint contributes no odd product.
        raw_by_quotient = sum(
            bisect_right(classes[q % 6], (target - 5) // q) - bisect_left(classes[q % 6], q)
            for q in small[bisect_right(small, head):bisect_right(small, ceiling)]
        )
        assert raw_by_quotient == totals["all_products"], target
    return {
        "delta": delta, "slots": slots, "head": head, "sqrt_horizon": ceiling, "supply": supply,
        "all_products": totals["all_products"], "all_product_floor": supply - totals["all_products"],
        "partner7_products": totals["partner7_products"], "partner7_floor": supply - totals["partner7_products"],
        "lower_hits": len(left), "lower_squares": totals["lower_squares"],
        "upper_hits": len(right), "upper_squares": totals["upper_squares"],
        "shared_owner": totals["shared_owner"], "distinct_owners": distinct,
        "late_incidences": incidences, "signed_floor": floor, "ray_pairs": count,
    }, [(why, lower.value(j), upper.value(j)) for why, j in samples.items()]


def trace_rows(target, delta, samples):
    for why, lower, upper in samples:
        k = (upper - delta) // 3
        assert k % 2 == 1 and 3*k + delta == upper
        for width in (12, 30):
            eq, er = divmod(target, width)
            aq, ar = divmod(lower, width)
            assert (eq - aq - int(er < ar), (er - ar) % width) == divmod(upper, width)
        for role, n in (("adjacent_source", 3*k), ("lower", lower), ("upper", upper)):
            factors = trial_factors(n)
            exact, pseudo = species(factors)
            R = prod(p for p, e in factors.items() if e == 1)
            C = prod(p for p, e in factors.items() if e >= 3 and e % 2)
            S = isqrt(n // (R * C**3))
            assert R*S**2*C**3 == n
            lpf, gpf = min(factors), max(factors)
            if role == "adjacent_source":
                assert (lpf, n // lpf) == (3, k)
            yield {
                "E": target, "delta": delta, "case": why, "k": k, "role": role, "n": n,
                "quot12": n // 12, "slot12": n % 12, "quot30": n // 30, "slot30": n % 30,
                "lpf": lpf, "lpf_cofactor": n // lpf, "gpf": gpf, "gpf_cofactor": n // gpf,
                "factorization": " ".join(f"{p}^{e}" for p, e in factors.items()),
                "omega": len(factors), "big_omega": sum(factors.values()),
                "R": R, "S": S, "C": C, "exact14": exact, "pseudo9": pseudo,
            }


def chosen_targets(last_t):
    targets = {}
    for t in range(last_t + 1):
        targets[BASE + STEP*t] = [f"family_{t}"]
    for t in (0, 1, 8):
        if t > last_t:
            continue
        anchor = BASE + STEP*t
        for rail in range(0, 12, 2):
            e = anchor + (rail - anchor) % 12
            while prime(e // 2) or prime(e - 3):
                e += 12
            targets.setdefault(e, []).append(f"control_{t}")
    for e in (50, 52, 68, 98, 4_214_816):
        targets.setdefault(e, []).append("boundary")
    return targets


def interior_label_residues():
    k = np.arange(1, PERIOD, 2, dtype=np.int64)
    upper = 3*k - 2
    def hit(q):
        return (upper % q == 0) | ((BASE-upper) % q == 0)
    keep = ~hit(5) & ~hit(7) & hit(13) & (hit(11) | hit(17))
    result = k[keep]
    assert len(result) == 1560
    return result


def label_credit(target, residues):
    """Full-period counting on the central interval, direct proper pulses at the edge."""
    lo = (target // 2 + 2) // 3 + 1
    hi = (target - 3) // 3
    bulk = (target + 2 - 17**2) // 3
    def count_before(k):
        blocks, rest = divmod(k, PERIOD)
        return blocks * len(residues) + bisect_left(residues, rest)
    result = count_before(bulk + 1) - count_before(lo)
    for k in range(bulk + 1, hi + 1):
        if k % 2 == 0:
            continue
        upper = 3*k - 2
        lower = target - upper
        def hit(q):
            return any(n >= q*q and n % q == 0 for n in (lower, upper))
        result += not hit(5) and not hit(7) and hit(13) and (hit(11) or hit(17))
    return result


def boundary_and_replay_checks():
    for n, head, expected in ((5, 7, True), (7, 7, True), (49, 6, True), (49, 7, False)):
        endpoints = (Endpoint(n, -6, 1), Endpoint(n, 6, 1))
        assert bool(head_mask(endpoints, [5, 7], head)[0]) == expected
    assert 4_214_816 - 7 == 2053**2
    assert len(range(1)[Endpoint(2053**2, 6, 1).pulse(2053)]) == 1
    assert len(range(1)[Endpoint(7, -6, 1).pulse(7)]) == 0
    p, q = 436_273_009, 436_273_291
    assert prime(p) and prime(q) and not any(prime(n) for n in range(p + 2, q, 2))
    backwards = [24, 33, 49, 76, 103, 105, 139]
    assert all(prime(p - 2*j) for j in backwards)
    small = primes_through(isqrt(561))
    counts = []
    for s in range((q-p) // 2):
        hits = 0
        for j in backwards:
            a, u = 3 + 2*(s + j), p - 2*j
            assert a <= u and a + u == p + 3 + 2*s
            clear = all(r*r > a or a % r for r in small)
            assert clear == prime(a)
            hits += clear
        counts.append(hits)
    assert len(counts) == 141 and min(counts) >= 1
    print("282-gap shifts, selected pairs, min and max per shift:",
          len(counts), sum(counts), min(counts), max(counts), flush=True)


def write_csv(path, rows):
    with NamedTemporaryFile("w", dir=path.parent, newline="", delete=False) as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    Path(out.name).replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last-t", type=int, default=32)
    parser.add_argument("--ledger", type=Path)
    parser.add_argument("--traces", type=Path)
    args = parser.parse_args()
    if args.last_t < 0 or args.ledger and args.traces and args.ledger.resolve() == args.traces.resolve():
        parser.error("Specify a nonnegative last t and separate ledger and trace paths.")
    boundary_and_replay_checks()
    targets = chosen_targets(args.last_t)
    residues = interior_label_residues()
    maximum = max(targets)
    oracle = odd_prime_oracle(maximum)
    ledger, traces = [], []
    for target in sorted(targets):
        head = isqrt(target - 5) // 2
        small = primes_through((target - 5) // (head + 1))
        classes = {r: np.array([q for q in small if q % 6 == r], dtype=np.int64) for r in (1, 5)}
        directions = {0: (2, -2), 1: (2,), 2: (-2,)}[target % 3]
        seed3 = int(prime(target - 3))
        diagonal = int(prime(target // 2))
        actual = unordered_oracle_count(target, oracle)
        bits = (target & -target).bit_length() - 1
        odd_core = target >> bits
        odd_factors = trial_factors(odd_core)
        two_label_rows = ""
        if (target - BASE) % STEP == 0:
            t = (target - BASE) // STEP
            two_label_rows = label_credit(target, residues)
            assert two_label_rows == 11 + 57_720*t, target
        rows = []
        for delta in directions:
            stats, examples = audit_direction(target, delta, small, classes, oracle)
            row = {"selection": "+".join(targets[target]), "E": target, "M": target // 2,
                   "rail": target % 12, "v2": bits, "odd_core": odd_core,
                   "odd_core_factors": " ".join(f"{p}^{e}" for p, e in odd_factors.items()),
                   **stats, "head7_two_label_rows": two_label_rows,
                   "seed3": seed3, "diagonal": diagonal, "total_pairs": actual}
            rows.append(row)
            traces.extend(trace_rows(target, delta, examples))
        assert sum(row["ray_pairs"] for row in rows) + seed3 + diagonal == actual, target
        ledger.extend(rows)
        print(f"{target:>12}  {','.join(targets[target]):<25}  pairs {actual:>9}  "
              f"placed floor {sum(r['signed_floor'] for r in rows) + seed3 + diagonal:>9}  "
              f"all-product floor {sum(r['all_product_floor'] for r in rows) + seed3 + diagonal:>9}",
              flush=True)
    if args.ledger:
        write_csv(args.ledger, ledger)
    if args.traces:
        write_csv(args.traces, traces)


if __name__ == "__main__":
    main()
