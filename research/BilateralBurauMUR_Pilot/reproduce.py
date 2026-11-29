"""Replay mirrored physical copy phases. Run with python3 -B reproduce.py."""

import json
from bisect import bisect_left
from collections import Counter
from itertools import pairwise
from math import factorial, isqrt


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def source_primes(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n // q == (n - 1) // q for q in primes if q * q <= n):
            primes.append(n)
    return primes


def source_residues(target, wave, q, left, right):
    """Both arms share the lower physical copy j at a = x + wave*j."""
    lower, upper = set(), set()
    inv = pow(wave, -1, q) if wave % q else None
    for x in range(wave):
        start = (left - x) // wave + 1
        stop = (right - 1 - x) // wave + 1
        for residue, hits, upper_arm in ((-x, lower, False), (target - x, upper, True)):
            if inv is None:
                copies = range(start, stop) if residue % q == 0 else ()
            else:
                first = start + (residue * inv - start) % q
                copies = range(first, stop, q)
            for j in copies:
                a = x + wave * j
                n = target - a if upper_arm else a
                if q * q <= n:
                    hits.add(a)
    return lower, upper


def stage_profile(target, wave, sources, left, right):
    hits = {}
    lower_owners, upper_owners = {}, {}
    for q in sources:
        lower, upper = source_residues(target, wave, q, left, right)
        # Independent check of each labeled arm, including every square onset.
        assert lower == {a for a in range(left + 1, right) if a % q == 0 and q * q <= a}
        assert upper == {a for a in range(left + 1, right)
                         if (target - a) % q == 0 and q * q <= target - a}
        for a in lower:
            lower_owners.setdefault(a, q)
        for a in upper:
            upper_owners.setdefault(a, q)
        hits[q] = lower | upper
    return hits, lower_owners, upper_owners


def measure_tile(left, right, head, hits):
    candidates = set(range(left + 1, right))
    for q in head:
        candidates.difference_update(hits[q])
    # Computable from the head and individual source rows. Cross-source unions
    # and final winners are unnecessary inputs to this certificate.
    future_event_count = sum(len(candidates & rows) for q, rows in hits.items() if q not in head)
    raw_balance = len(candidates) - future_event_count

    points = list(range(left, right + 1))
    spent = 0
    for rows in hits.values():
        for a in sorted(rows):
            if not left < a < right:
                continue
            k = bisect_left(points, a)
            if points[k] == a:
                spent += 2 * (a - points[k - 1]) * (points[k + 1] - a)
                points.pop(k)
    length = right - left
    energy = sum((y - x) ** 2 for x, y in pairwise(points))
    winners = points[1:-1]
    moment_floor = (length * length + energy - 1) // energy - 1
    assert energy == length + spent
    assert (energy < length * length) == bool(winners)
    assert 0 <= moment_floor <= len(winners) and raw_balance <= len(winners)
    return winners, energy, moment_floor, raw_balance


def record(stats, result):
    winners, _, moment, raw = result
    stats.update(tiles=1, winners=len(winners), moment_floor_sum=moment,
                 source_floor_sum=max(raw, 0), empty=int(not winners),
                 positive_source_floor=int(raw > 0))


def linear_braid_example():
    def cross(v, k):
        a, b, c = v[k:k + 3]
        return v[:k] + [a + b, -b, b + c] + v[k + 3:]

    v = [1] * 4
    lr, rl = cross(cross(v, 0), 1), cross(cross(v, 1), 0)
    assert lr != rl and cross(lr, 0) == cross(rl, 1)
    return {"input": v, "left_then_right": lr, "right_then_left": rl}


def main():
    left, right = 210, 420
    targets = range(840, 1680, 2)
    sources = source_primes(isqrt(targets[-1] - left - 1))
    stats = {}
    examples = {}
    promotion = []
    ledger = {}
    for target in targets:
        rail = f"E{target % 12:02d}"
        reference = [a for a in range(left + 1, right) if trial_prime(a) and trial_prime(target - a)]
        for wave in (30, 210):
            hits, lower_owners, upper_owners = stage_profile(target, wave, sources, left, right)
            head = [q for q in sources if wave % q == 0]
            for lo, hi in [(left, right)] + (
                [(lo, lo + wave) for lo in range(left, right, wave)] if wave == 30 else []
            ):
                result = measure_tile(lo, hi, head, hits)
                winners, energy, _, balance = result
                assert winners == [a for a in reference if lo < a < hi]
                key = f"wave_{wave}_width_{hi - lo}"
                record(stats.setdefault(key, {}).setdefault(rail, Counter()), result)
                if len(winners) == 1 and "one_winner" not in examples:
                    examples["one_winner"] = dict(target=target, bounds=[lo, hi],
                                                   lower=winners[0], energy=energy)
                if not winners and "disjoint_arms" not in examples:
                    lpr = [a for a in range(lo + 1, hi) if trial_prime(a)]
                    upr = [a for a in range(lo + 1, hi) if trial_prime(target - a)]
                    if lpr and upr:
                        examples["disjoint_arms"] = dict(target=target, bounds=[lo, hi],
                                                         lower_prime_slots=lpr, upper_prime_slots=upr)
                if (lo, hi) == (left, right):
                    if wave == 30:
                        balance_30 = balance
                        head_clear = set(range(lo + 1, hi)).difference(*(hits[q] for q in head))
                        credit = sum(len(head_clear & hits[7] & hits[q]) for q in sources if q > 7)
                    else:
                        assert balance - balance_30 == credit
                        promotion.append((balance, target, balance_30, credit))
                        rows = hi - lo - 1
                        low, up = rows - len(lower_owners), rows - len(upper_owners)
                        cc = len(lower_owners.keys() & upper_owners.keys())
                        miss = len(upper_owners.keys() - lower_owners.keys())
                        assert low == len(winners) + miss and len(winners) == low + up - rows + cc
                        plus = sum(a % 4 == 1 for a in winners)
                        ledger.setdefault(rail, Counter()).update(
                            rows=rows, prime_lower=low, prime_upper=up, missed_lower_primes=miss,
                            both_composite=cc, winners=len(winners), W_plus=plus, W_minus=len(winners)-plus)
    totals = {k: sum(v.values(), Counter()) for k, v in stats.items()}
    least, binding_target, before, gain = min(promotion)
    upgrade = dict(minimum_210_balance=least, first_target_at_minimum=binding_target,
                   balance_30_at_that_target=before, overlap_credit_at_that_target=gain,
                   nonpositive_to_positive=sum(b30 <= 0 < b210 for b210, _, b30, _ in promotion))
    anchor = factorial(right)
    for a in range(left + 1, right):
        multiplier, rem = divmod(anchor, a)
        assert rem == 0 and multiplier - 1 > 1 and anchor - a == a * (multiplier - 1)
    examples["factorial_exhaustion"] = dict(target="420!", bounds=[left, right],
                                            composite_upper_slots=right-left-1, winners=0)
    print(json.dumps(dict(target_range=[targets[0], targets[-1], 2], open_parent=[left, right],
                          per_rail=stats, totals=totals, parent_ledger=ledger, examples=examples,
                          promotion_of_7=upgrade, braid=linear_braid_example()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
