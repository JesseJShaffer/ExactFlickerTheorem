"""Check the physical three-source species on the two extremal pronic sections."""
from collections import defaultdict
from math import isqrt, prod


def primes_to(limit):
    marked = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not marked[p]:
            marked[p * p :: p] = bytes([1]) * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if not marked[p]]


def priced_triples(n):
    L = min(2 * n, 4 * isqrt(n) + 1)
    h = isqrt(isqrt(isqrt(n ** 3)))
    a = max(n * n + 1, n * (n + 1) - 2 * isqrt(n))
    bank = primes_to(n)
    head = [p for p in bank if p <= h]
    hits = defaultdict(list)
    for q in bank:
        if q <= L:
            continue
        u = (a - 1) // q + 1
        if q * u < a + L and all(u % p for p in head):
            hits[q * u].append(q)
    assert all(len(qs) <= 3 for qs in hits.values())
    triples = {x: qs for x, qs in hits.items() if len(qs) == 3}
    assert all(prod(qs) == x for x, qs in triples.items())
    return triples


if __name__ == '__main__':
    limit = 10 ** 6
    assert 6 ** 8 > limit and 27 * 4 > 6 * 9
    assert 1999 ** 3 * limit ** 2 > 63 * 500 ** 3 * (limit + 1) ** 2
    for n in range(2, limit + 1):
        L = min(2 * n, 4 * isqrt(n) + 1)
        h = isqrt(isqrt(isqrt(n ** 3)))
        assert (L + 1) ** 3 * (h + 1) >= (n + 1) ** 2
    for n, expected in ((133364, 2), (846564, 10)):
        triples = priced_triples(n)
        assert len(triples) == expected
        print(n, len(triples), sorted(triples.items()))
    print('999999 integer product thresholds passed. Analytic three-prime species range:', 63 ** 8)
