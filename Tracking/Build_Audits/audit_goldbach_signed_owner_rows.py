"""Replay the finite baseline in Goldbach_Proof_Path_Scoreboard.md with trial division."""

from functools import cache
from math import isqrt


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@cache
def square_sources(n):
    return frozenset(q for q in range(2, isqrt(n) + 1) if prime(q) and n % q == 0)


def ray(target, delta):
    """Map a physical cofactor to its two endpoints before reading primality."""
    rows = {}
    for k in range(3, (target + 2) // 3 + 1, 2):
        upper = 3 * k + delta
        lower = target - upper
        if 5 <= lower < target // 2 < upper:
            rows[k] = (lower, upper)
    return rows


def tail_after_head(rows, head):
    tail = {}
    for k, (lower, upper) in rows.items():
        sources = square_sources(lower) | square_sources(upper)
        if all(q > head for q in sources):
            tail[k] = sources
    return tail


def winners(target):
    return {a for a in range(2, target // 2 + 1) if prime(a) and prime(target - a)}


def sieve_pair_count(target):
    flags = bytearray([1]) * (target + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(target) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes(1 + (target - start) // p)
    return sum(flags[target - a] for a in range(2, target // 2 + 1) if flags[a])


def baseline():
    heads = (2, 5, 7)
    totals = dict.fromkeys(heads, 0)
    rail_counts = {r: [0, 0, 0] for r in range(0, 12, 2)}
    for target in range(12, 301, 2):
        if prime(target // 2) or prime(target - 3):
            continue
        actual = winners(target)
        rail = rail_counts[target % 12]
        rail[0] += 1
        signed_sets = []
        floors = dict.fromkeys(heads, 0)
        for column, delta in enumerate((2, -2), start=1):
            rows = ray(target, delta)
            signed = {a for a, u in rows.values() if prime(a) and prime(u)}
            old = {a for a in actual if 3 in square_sources(target - a - delta)}
            assert signed == old
            signed_sets.append(signed)
            rail[column] += len(signed)
            for z in heads:
                tail = tail_after_head(rows, z)
                floor = max(0, len(tail) - sum(map(len, tail.values())))
                assert floor <= len(signed)
                floors[z] += floor
        assert signed_sets[0].isdisjoint(signed_sets[1])
        assert signed_sets[0] | signed_sets[1] == actual
        assert all(floors.values())
        for z in heads:
            totals[z] += floors[z]
    assert list(rail_counts.values()) == [
        [25, 128, 144], [2, 0, 13], [12, 71, 0],
        [24, 126, 134], [8, 0, 38], [3, 26, 0],
    ]
    assert totals == {2: 544, 5: 665, 7: 679}
    print("rail  targets  from_below  from_above")
    for rail, counts in rail_counts.items():
        print(rail, *counts)
    print("sum of floors by head", totals)


def overlap_fixtures():
    print("target  head  candidates  head_survivors  incidences  credits  floor  pairs")
    for target, head, labels, expected in (
        (428, 2, [(5, 7)], (35, 35, 35, 4, 4, 9)),
        (1832, 5, [(7, 11)], (152, 91, 91, 5, 5, 25)),
        (7292, 7, [(11, 13), (13, 17)], (607, 259, 266, 11, 4, 67)),
    ):
        rows = ray(target, -2)
        tail = tail_after_head(rows, head)
        credited = {
            k for k, sources in tail.items()
            if any(p in sources and q in sources for p, q in labels)
        }
        incidences = sum(map(len, tail.values()))
        floor = len(tail) + len(credited) - incidences
        result = (len(rows), len(tail), incidences, len(credited), floor, len(winners(target)))
        assert result == expected
        assert {rows[k][0] for k, sources in tail.items() if not sources} == winners(target)
        print(target, head, *result)


def source_mask(target, first_upper, slots, q):
    """One bit per physical slot, for this source striking either endpoint after square onset."""
    first_lower = target - first_upper
    inverse = pow(6, -1, q)
    mask = bytearray(slots)
    # The upper endpoint increases by six. The lower endpoint decreases by six.
    for lo, hi, residue in (
        (max(0, (q * q - first_upper + 5) // 6), slots - 1, -first_upper * inverse),
        (0, min(slots - 1, (first_lower - q * q) // 6), first_lower * inverse),
    ):
        start = lo + (residue - lo) % q
        if start <= hi:
            mask[start : hi + 1 : q] = bytes([1]) * (1 + (hi - start) // q)
    return int.from_bytes(mask, "little")


def period_and_first_larger_member():
    base = 7292
    period = 2 * 5 * 7 * 11 * 13 * 17

    def raw_hit(k, q):
        upper = 3 * k - 2
        return upper % q == 0 or (base - upper) % q == 0

    interior_credit = sum(
        not raw_hit(k, 5) and not raw_hit(k, 7)
        and raw_hit(k, 13) and (raw_hit(k, 11) or raw_hit(k, 17))
        for k in range(1, period, 2)
    )
    assert interior_credit == 1560

    # Direct physical masks give an independent check on the period calculation.
    # Keep both the complete tail and the tail restricted after raising the head.
    target = base + 6 * 37 * period
    midpoint = target // 2
    first_upper = midpoint + 1 + (-midpoint) % 6
    slots = 1 + (target - 5 - first_upper) // 6
    available = int.from_bytes(bytes([1]) * slots, "little")
    for q in (5, 7):
        available &= ~source_mask(target, first_upper, slots, q)
    horizon = isqrt(target - 5)
    new_head = horizon // 2
    incidence = 0
    partial = {}
    labelled = {}
    tail_union = 0
    head_union = 0
    head_incidence = 0
    later_incidence = 0
    later_union = 0
    later_overlap = 0
    for q in range(11, horizon + 1):
        if prime(q):
            hits = available & source_mask(target, first_upper, slots, q)
            incidence += hits.bit_count()
            tail_union |= hits
            if q <= new_head:
                head_incidence += hits.bit_count()
                head_union |= hits
            else:
                remaining_hits = hits & ~head_union
                later_incidence += remaining_hits.bit_count()
                later_overlap |= remaining_hits & later_union
                later_union |= remaining_hits
            if q in (11, 13, 17):
                labelled[q] = hits
            if q in (61, 997):
                partial[q] = incidence
    credits = (labelled[13] & (labelled[11] | labelled[17])).bit_count()
    survivors = available.bit_count()
    assert credits == 11 + 37 * interior_credit
    assert (survivors, partial[61], credits) == (1_349_464, 1_407_571, 57_731)
    assert partial[997] == 2_700_215 and partial[997] > 2 * survivors
    weighted_credit = head_incidence - head_union.bit_count()
    weighted_floor = survivors + weighted_credit - incidence
    new_survivors = survivors - head_union.bit_count()
    raised_head_floor = new_survivors - later_incidence
    count = survivors - tail_union.bit_count()
    assert (horizon, new_head, incidence, weighted_credit, weighted_floor) == (
        6146, 3073, 3_164_638, 1_823_890, 8_716,
    )
    assert (new_survivors, later_incidence, raised_head_floor, later_overlap.bit_count(), count) == (
        111_223, 14_734, 96_489, 209, 96_698,
    )
    assert count == sieve_pair_count(target)
    print("period, eligible double strikes", period, interior_credit)
    print("first larger target, V, I through 61, selected C, signed upper bound",
          target, survivors, partial[61], credits, survivors + credits - partial[61])
    print("I through 997, complete I, weighted floor, raised-head floor, pairs",
          partial[997], incidence, weighted_floor, raised_head_floor, count)


if __name__ == "__main__":
    baseline()
    overlap_fixtures()
    period_and_first_larger_member()
