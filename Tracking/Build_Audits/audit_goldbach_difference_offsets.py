"""Check residue-sieve bounds and finite signed offsets on physical FTDM tiles."""

from functools import cache

from audit_goldbach_signed_track_regression import prime_interval
from audit_goldbach_spatial_shadow import WHEEL, load_field_engine


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
ORDER = (2, 3, 5, 7, 37, 41, 43, 23, 17, 13, 31, 47, 29, 19, 11)
WAVES = ((2, 152), (6, 102), (12, 102), (30, 82), (210, 71), (420, 71),
         (614889782588491410, 50))


def remaining_supply(n, wave, order):
    for p in order:
        if wave % p:
            n -= n // p
    return n


def least_start_over_orders(wave):
    """Reverse the one-residue guarantee, taking the best order on each subset."""
    rows = tuple(p for p in PRIMES if wave % p)

    @cache
    def minimum(mask):
        if mask == 0:
            return 50
        starts = []
        for i, p in enumerate(rows):
            if mask & (1 << i):
                needed = minimum(mask ^ (1 << i))
                starts.append(needed + (needed-1) // (p-1))
        return min(starts)

    return minimum((1 << len(rows))-1)


def extract_tuple(indices, wave):
    surviving = [wave*i for i in indices]
    for p in ORDER:
        if wave % p == 0:
            continue
        counts = [0]*p
        for n in surviving:
            counts[n % p] += 1
        omit = counts.index(min(counts))
        surviving = [n for n in surviving if n % p != omit]
    chosen = surviving[:50]
    assert len(set(chosen)) == 50
    assert all(len({n % p for n in chosen}) < p for p in PRIMES)
    return chosen


def check_arithmetic():
    assert sorted(ORDER) == list(PRIMES)
    for wave, needed in WAVES:
        assert remaining_supply(needed, wave, ORDER) == 50
        assert remaining_supply(needed-1, wave, ORDER) < 50
        assert least_start_over_orders(wave) == needed
        for steps in (range(needed), [3*i*i+5*i+93 for i in range(needed)]):
            extract_tuple(steps, wave)
        print(f'wave={wave} start={needed} maximum_offsets={needed-1}')


def check_physical_tile(field, width):
    middle = field.S*(field.S+1)
    base = middle // width * width
    lo, hi = max(base, field.A), min(base+width-1, field.B)
    oracle = prime_interval(lo, hi)
    primes = [n for n in range(lo, hi+1)
              if field.rough[n-field.A] and field.pressure[WHEEL][n-field.A] == 0]
    assert primes == [n for n in range(lo, hi+1) if oracle(n)]
    prime_set = set(primes)
    assert primes and all(n % 2 == 1 for n in primes)
    pairs = {}
    for p in primes:
        for q in primes:
            if q > p:
                break
            pairs.setdefault(p-q, (p, q))

    # These differences have witnesses only in this tile. Their recurrence
    # is an analytic property and is never inferred from a finite sample.
    offsets = []
    span = hi-lo
    for target in range(0, span+1, 2):
        if not any(target-x in pairs for x in offsets):
            assert all(target-x not in pairs for x in offsets)
            offsets.append(target)
        x = next(x for x in offsets if target-x in pairs)
        p, q = pairs[target-x]
        assert x <= target and target == p-q+x and p in prime_set and q in prime_set
        assert lo <= p <= hi and lo <= q <= hi and oracle(p) and oracle(q)

    # Check the count on every prefix, with zero counted exactly once.
    prefix_count = 0
    for n in range(span//2+1):
        prefix_count += 2*n in pairs
        assert n+1 <= len(offsets)*prefix_count
    print(f'S={field.S} width={width} interval=[{lo},{hi}] primes={len(primes)} '
          f'even_targets={span//2+1} realized_differences={len(pairs)} '
          f'finite_offsets={offsets}')


def main():
    check_arithmetic()
    engine = load_field_engine()
    shells = (177, 9489, 1000000)
    sources = engine.prime_sources(2*max(shells))
    for s in shells:
        field = engine.build_field(s, sources, (WHEEL,))
        for width in (210, 420, 2310):
            check_physical_tile(field, width)


if __name__ == '__main__':
    main()
