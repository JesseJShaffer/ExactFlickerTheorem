"""Replay one-sided MUR block sums and fixed-target prime-track moment bounds."""

from collections import Counter, defaultdict
from functools import cache
from math import isqrt


def prime_table(ceiling):
    flags = bytearray([1]) * (ceiling + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(ceiling) + 1):
        if flags[d]:
            flags[d*d::d] = bytes(len(range(d*d, ceiling + 1, d)))
    return flags


def cube_tables(ceiling):
    """Mark rough endpoints, then enumerate their composites by smaller prime products."""
    small = prime_table(isqrt(ceiling))
    first_owner = next(p for p in range(2, len(small)) if small[p] and p**3 > ceiling)
    rough = bytearray([1]) * (ceiling + 1)
    rough[:2] = bytes(2)
    for p in range(2, first_owner):
        if small[p]:
            rough[p::p] = bytes(len(range(p, ceiling + 1, p)))
    composite = bytearray(ceiling + 1)
    cofactor_flags = prime_table(ceiling // first_owner)
    cofactors = [p for p in range(first_owner, len(cofactor_flags)) if cofactor_flags[p]]
    for i, p in enumerate(cofactors):
        if p*p > ceiling:
            break
        for j in range(i, len(cofactors)):
            n = p * cofactors[j]
            if n > ceiling:
                break
            assert rough[n] and not composite[n]
            composite[n] = 1
    return rough, composite


def audit_block():
    start, stop, modulus = 100000, 110000, 60
    rough, comp = cube_tables(stop)
    A, B = ([x for x in range(start, stop) if x % modulus == r and rough[x]] for r in (7, 1))
    U, V = ([x for x in side if comp[x]] for side in (A, B))
    total = len(A)*len(B) - len(U)*len(B) - len(A)*len(V)
    by_sum = Counter()
    for left, right, sign in ((A, B, 1), (U, B, -1), (A, V, -1)):
        for x in left:
            for y in right:
                by_sum[x+y] += sign
    targets = [e for e in range(2*start, 2*stop-1) if e % modulus == 8]
    assert total == sum(by_sum[e] for e in targets)
    top = max(targets, key=by_sum.__getitem__)
    print(f"block R=({len(A)},{len(B)}) C=({len(U)},{len(V)}) total={total} "
          f"positive={sum(by_sum[e] > 0 for e in targets)}/{len(targets)} "
          f"maximum={by_sum[top]} at {top}")


def track_tables(target, first, end, wheel, periods, reflected, rough, comp):
    """Subtract square and distinct-prime product moments from each rough track."""
    rows = defaultdict(lambda: [0, 0, 0])
    physical = range(target-end+1, target-first+1) if reflected else range(first, end)
    for n in physical:
        if not rough[n]:
            continue
        offset = (target-n if reflected else n) - first
        turn, residue = divmod(offset, wheel)
        block, i = divmod(turn, periods)
        weight = rough[n] - comp[n]
        row = rows[block, residue]
        row[0] += weight
        row[1] += weight*i
        row[2] += weight*i*i
    return rows


@cache
def placements(periods):
    masks = defaultdict(list)
    for mask in range(1 << periods):
        slots = [j for j in range(periods) if mask & (1 << j)]
        totals = len(slots), sum(slots), sum(j*j for j in slots)
        masks[totals].append(mask)
    return masks


@cache
def profile_floor(periods, lower, upper):
    masks = placements(periods)
    return min((a & b).bit_count() for a in masks[lower] for b in masks[upper])


def audit_tracks(target, wheel, periods):
    first = isqrt(target) + 1
    width = wheel * periods
    end = first + (target//2-first+1)//width*width
    if end == first:
        raise ValueError("at least one full block is needed")
    rough, comp = cube_tables(target-first)
    lower, upper = (track_tables(target, first, end, wheel, periods, reflected, rough, comp)
                    for reflected in (False, True))
    forced = moment = combined = optimal = ambiguous = 0
    example = None
    masks = placements(periods)
    for key, (n, s, q) in lower.items():
        m, t, u = upper.get(key, (0, 0, 0))
        coarse = max(0, n+m-periods)
        floor = max(0, n*m-q*m-n*u+2*s*t)
        left, right = (n, s, q), (m, t, u)
        best = profile_floor(periods, left, right)
        assert max(coarse, floor) <= best
        optimal += best
        if len(masks[left]) > 1 and len(masks[right]) > 1:
            ambiguous += best
            if best > max(coarse, floor) and example is None:
                block, residue = key
                example = first + block*width + residue, left, right, best
        forced += coarse
        moment += floor
        combined += max(coarse, floor)
    # Validate only after collecting the independent endpoint summaries.
    primes = prime_table(target)
    actual = sum(primes[a] and primes[target-a] for a in range(first, end))
    assert 0 < combined <= optimal <= actual and max(forced, moment) <= combined
    print(f"E={target} W={wheel} periods={periods} lower=[{first},{end}) "
          f"count_floor={forced} moment_floor={moment} combined={combined} "
          f"optimal={optimal} both_ambiguous={ambiguous} pairs={actual}")
    if example is not None:
        start, left, right, best = example
        print(f"  ambiguous track starts at {start} totals={left},{right} floor={best}")


def audit_turnover():
    for m, step in ((30184, 30), (630634, 30030)):
        flags = prime_table(2*(m+step))
        def count(M):
            return sum(flags[p] and flags[2*M-p] for p in range(7, M+1))
        old, new = count(m), count(m+step)
        assert new < old and all(not flags[x] and not flags[2*x-3] for x in (m, m+step))
        print(f"midpoints={m},{m+step} step={step} high MUR counts={old},{new}")


if __name__ == "__main__":
    audit_block()
    audit_turnover()
    for target in (60068, 740648, 2090584):
        for periods in (4, 8, 12):
            audit_tracks(target, 2310, periods)
