"""Replay Gaussian Exact Species by physical division and independent rational norm factors."""

from collections import Counter
from itertools import product
from math import gcd, isqrt


SPECIES = (
    "UNIT", "P_A", "P_B", "SQ_A", "SQ_B", "SQ_SQ", "C_A", "SQ_A_C_A",
    "SQ_B_C_A", "C_C", "P_SQ", "P_C", "SQ_C", "P_SQ_C",
)


def norm(z):
    a, b = z
    return a * a + b * b


def canonical(z):
    """The single unit associate with strictly positive real and nonnegative imaginary part."""
    a, b = z
    for x, y in ((a, b), (-b, a), (-a, -b), (b, -a)):
        if x > 0 and y >= 0:
            return x, y
    raise ValueError("the zero address has no nonzero unit orbit")


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def quotient(z, source):
    """Compute z*conj(source)/N(source) if both physical coordinates are integral."""
    a, b = z
    u, v = source
    den = norm(source)
    x, rx = divmod(a * u + b * v, den)
    y, ry = divmod(b * u - a * v, den)
    if rx == ry == 0:
        return x, y
    return None


def representatives(limit):
    for a in range(1, isqrt(limit) + 1):
        for b in range(isqrt(limit - a*a) + 1):
            yield a, b


def prime_sources(limit):
    """Build the source alphabet by Gaussian trial division in increasing norm order."""
    sources = []
    for z in sorted(representatives(limit), key=norm):
        size = norm(z)
        if size == 1:
            continue
        is_prime = True
        for source in sources:
            if norm(source)**2 > size:
                break
            if quotient(z, source) is not None:
                is_prime = False
                break
        if is_prime:
            sources.append(z)
    return sources


def gaussian_factors(z, sources):
    remaining = z
    factors = {}
    for source in sources:
        if norm(source)**2 > norm(remaining):
            break
        while (next_value := quotient(remaining, source)) is not None:
            factors[source] = factors.get(source, 0) + 1
            remaining = next_value
    if norm(remaining) > 1:
        final = canonical(remaining)
        assert final not in factors
        factors[final] = 1
    check = (1, 0)
    for source, depth in factors.items():
        for _ in range(depth):
            check = multiply(check, source)
    assert canonical(check) == canonical(z)
    return factors


def classify(depths):
    """The branches of classify5Tuple using the three disjoint primary exponent supports."""
    singles = sum(e == 1 for e in depths)
    even = sum(e % 2 == 0 for e in depths)
    cubes = sum(e >= 3 and e % 2 == 1 for e in depths)
    if not cubes:
        if not even:
            if singles == 0:
                return "UNIT"
            return "P_A" if singles == 1 else "P_B"
        if singles:
            return "P_SQ"
        if even > 1:
            return "SQ_SQ"
        return "SQ_A" if depths[0] == 2 else "SQ_B"
    if singles:
        return "P_SQ_C" if even else "P_C"
    if even:
        return "SQ_C"
    if cubes > 1:
        return "C_C"
    e = depths[0]
    if e == 3:
        return "C_A"
    return "SQ_A_C_A" if e == 5 else "SQ_B_C_A"


def rational_factors(n):
    factors = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = 1
    return factors


def norm_profiles(factors):
    """Independently enumerate ideal exponents above each rational prime dividing the norm."""
    choices = []
    for p, e in factors.items():
        if p == 2:
            choices.append([(e,)])
        elif p % 4 == 3:
            if e % 2:
                return
            choices.append([(e//2,)])
        else:
            choices.append([tuple(v for v in (j, e-j) if v) for j in range(e+1)])
    for packet in product(*choices):
        yield tuple(v for local in packet for v in local)


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d


def chi4(n):
    return (0, 1, 0, -1)[n % 4]


def moebius(depths):
    return 0 if any(e > 1 for e in depths) else (-1)**len(depths)


def project_mertens(x, signed_prefix):
    """The prefix of chi4 is one on quotient residues 1 and 2 and zero otherwise."""
    total = 0
    left = 1
    while left <= x:
        quotient_value = x // left
        right = x // quotient_value
        if quotient_value % 4 in (1, 2):
            total += signed_prefix[right] - signed_prefix[left-1]
        left = right + 1
    return total


def content_sum(y, m, nat_mu):
    """Sum the coprime content character on h²k≤y by h=d²j and a cube-root split."""
    mu_divisors = [(v, nat_mu[v]*chi4(v)) for v in divisors(m)]

    def prefix(bound):
        return sum(coeff for v, coeff in mu_divisors if (bound//v) % 4 in (1, 2))

    total = 0
    for d in range(1, isqrt(isqrt(y)) + 1):
        if gcd(d, m) != 1 or chi4(d) == 0 or nat_mu[d] == 0:
            continue
        scale = y // d**4
        split = 1
        while (split + 1)**3 <= scale:
            split += 1
        inner = 0
        for j in range(1, split+1):
            if gcd(j, m) == 1 and (scale//(j*j)) % 4 in (1, 2):
                inner += chi4(j)
        for k in range(1, scale//(split+1)**2+1):
            inner += chi4(k) * (prefix(isqrt(scale//k)) - prefix(split))
        total += nat_mu[d] * inner
    return total


def clipped_prefix_divisors(sources, bound):
    """Keep squarefree prefix divisors with d≤bound and signed primitive multiplicities."""
    terms = [(1, 1)]
    for p in sources:
        local_weight = -1 if p == 2 else -2
        terms.extend([(d*p, weight*local_weight) for d, weight in terms if d <= bound//p])
    return sorted(terms)


def prefix_mask(k, h, terms):
    total = 0
    for d, weight in terms:
        if d > k:
            break
        if gcd(d, h) == 1 and (k//d) % 4 in (1, 2):
            total += weight
    return total


def prefix_projection(x, sources, primitive_weights, nat_mu, physical_prefix=None):
    terms = clipped_prefix_divisors(sources, x)
    head = tail = 0
    for v, weight in primitive_weights.items():
        if v > x:
            break
        if any(v % p == 0 for p in sources):
            continue
        if physical_prefix is not None and v > 1:
            assert v > isqrt(x) and v % 4 == 1 and rational_factors(v) == {v: 1}
        subtotal = 0
        for h in range(1, isqrt(x//v) + 1, 2):
            if nat_mu[h] and gcd(h, v) == 1:
                subtotal += chi4(h) * prefix_mask(x//(h*h*v), h, terms)
        if v == 1:
            head = subtotal
        else:
            if physical_prefix is not None:
                assert weight * subtotal == -2 * project_mertens(x//v, physical_prefix)
            tail += weight * subtotal
    return head, tail


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for replay")
    limit = 10000
    sources = prime_sources(isqrt(limit))
    by_norm = [Counter() for _ in range(limit + 1)]
    signed = [0] * (limit+1)
    primitive_squarefree = [0] * (limit+1)
    signed_orbits = []
    for z in representatives(limit):
        depths = tuple(gaussian_factors(z, sources).values())
        n = norm(z)
        by_norm[n][classify(depths)] += 1
        signed[n] += moebius(depths)
        if gcd(*z) == 1 and all(e == 1 for e in depths):
            primitive_squarefree[n] += 1
        if moebius(depths):
            h = gcd(*z)
            m = n // (h*h)
            assert gcd(h, m) == 1 and h % 2
            assert all(e == 1 for e in rational_factors(h).values())
            assert moebius(depths) == chi4(h) * moebius(rational_factors(m).values())
            signed_orbits.append((n, m, moebius(depths)))

    nat_mu = [0] + [moebius(rational_factors(n).values()) for n in range(1, limit+1)]
    signed_prefix = [0]
    primitive_weights = {}
    rational_sum = 0
    for n in range(1, limit+1):
        factors = rational_factors(n)
        expected = Counter(classify(ds) for ds in norm_profiles(factors))
        assert by_norm[n] == expected, (n, by_norm[n], expected)
        assert sum(expected.values()) == sum(chi4(d) for d in divisors(n))
        inverse = sum(nat_mu[n//d] * nat_mu[d] * chi4(d) for d in divisors(n))
        assert signed[n] == inverse, (n, signed[n], inverse)
        allowed = all(e == 1 and p % 4 != 3 for p, e in factors.items())
        primitive_count = 2**sum(p % 4 == 1 for p in factors) if allowed else 0
        assert primitive_squarefree[n] == primitive_count
        if primitive_count:
            primitive_weights[n] = primitive_count * nat_mu[n]
        rational_sum += nat_mu[n]
        signed_prefix.append(signed_prefix[-1] + signed[n])
        assert project_mertens(n, signed_prefix) == rational_sum

    two_terms = clipped_prefix_divisors([2], limit)
    two_mask = (0, 1, 0, -1, -1, 0, 1, 0)
    for k in range(limit + 1):
        assert prefix_mask(k, 1, two_terms) == two_mask[k % 8]
    prefix_endpoints = sorted(set(range(1, min(128, limit) + 1)) | {limit})
    split_primes = [p for p in range(5, max(13, isqrt(limit)) + 1, 4)
                    if rational_factors(p) == {p: 1}]
    for x in prefix_endpoints:
        physical = project_mertens(x, signed_prefix)
        for w in (2, 13, isqrt(x)):
            sources_in_prefix = [2] + [p for p in split_primes if p <= w]
            head, tail = prefix_projection(x, sources_in_prefix, primitive_weights, nat_mu,
                                           signed_prefix if w == isqrt(x) else None)
            assert head + tail == physical, (x, w, head, tail, physical)
        if x == limit:
            frontier_head, frontier_tail = head, tail

    sectors = {}
    for power in (4, 3):
        endpoints = set(range(1, min(256, limit) + 1)) | {limit}
        k = 1
        while k**power <= limit + 1:
            endpoints.update(x for x in (k**power-1, k**power, k**power+1)
                             if 1 <= x <= limit)
            k += 1
        cutoff = 0
        for x in sorted(endpoints):
            while (cutoff+1)**power <= x:
                cutoff += 1
            direct = sum(sign for n, m, sign in signed_orbits if
                         m**power <= x and (x//n) % 4 in (1, 2))
            folded = sum(primitive_squarefree[m] * nat_mu[m] * content_sum(x//m, m, nat_mu)
                         for m in range(1, cutoff+1) if primitive_squarefree[m])
            assert direct == folded, (x, power, cutoff, direct, folded)
        sectors[power] = len(endpoints), folded

    # Four rotations share the same prime factors; conjugate split primes remain distinct.
    for z in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        assert gaussian_factors(z, sources) == {}
    for z in ((5, 0), (0, 5), (-5, 0), (0, -5)):
        assert gaussian_factors(z, sources) == {(1, 2): 1, (2, 1): 1}
    assert gaussian_factors((2, 0), sources) == {(1, 1): 2}
    assert gaussian_factors((3, 0), sources) == {(3, 0): 1}
    assert by_norm[25] == {"P_B": 1, "SQ_A": 2}

    # One deliberately constructed witness per species, using the same prime alphabet.
    witnesses = ((), (1,), (1,1), (2,), (4,), (2,2), (3,), (5,), (7,), (3,3),
                 (1,2), (1,3), (2,3), (1,2,3))
    for label, exponents in zip(SPECIES, witnesses, strict=True):
        z = (1, 0)
        expected_factors = dict(zip(((1, 1), (1, 2), (2, 1)), exponents))
        for source, depth in expected_factors.items():
            for _ in range(depth):
                z = multiply(z, source)
        assert gaussian_factors(z, sources) == expected_factors
        assert classify(tuple(expected_factors.values())) == label

    totals = sum(by_norm, Counter())
    assert set(totals) == set(SPECIES)
    print(f"norms 1..{limit}; {sum(totals.values())} unit orbits; "
          f"{len(sources)} square-frontier sources; {len(witnesses)} explicit species witnesses")
    print("species:", ", ".join(f"{label}={totals[label]}" for label in SPECIES))
    print(f"summed Gaussian ideal Mobius coefficient through {limit}: {sum(signed)}")
    print(f"primitive squarefree orbits: {sum(primitive_squarefree)}; verified the split-prime "
          "multiplicity at every norm")
    print(f"Gaussian quotient projection equals rational M(X) at all {limit} endpoints; "
          f"M({limit})={rational_sum}")
    print(f"prefix w=2, 13, floor(sqrt(X)): {len(prefix_endpoints)} endpoints each; "
          f"square-frontier v=1 and large split primes at {limit}: "
          f"{frontier_head:+d} and {frontier_tail:+d}")
    for power, (count, sector_sum) in sectors.items():
        print(f"primitive norm through floor(X^(1/{power})): {count} content-sum replays; "
              f"signed contribution at {limit} = {sector_sum}")
    print("per-norm Euler profiles, divisor character counts, and signed convolution agree")


if __name__ == "__main__":
    main()
