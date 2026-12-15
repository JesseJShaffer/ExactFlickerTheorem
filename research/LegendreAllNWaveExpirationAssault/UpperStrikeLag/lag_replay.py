"""Read the previous neighbours via signed physical displacements, using no upper bank."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ReciprocalTurnover"))
from placed_replay import digit_rows, cube_root, pulse, frozen
from replay import registers


def odd_tiles(low, high, d):
    first = low // d + 1
    return range(first + 1 - first % 2, high // d + 1, 2)


def pulse_shell(low, high, bank):
    # Transpose b_pulse_z at each actual odd slot. Every pulse is checked at x.
    struck = set()
    for d in bank:
        if d == 2:
            continue
        for u in odd_tiles(low, high, d):
            x = d * u
            assert pulse(d, x) == 1
            struck.add(x)
    return set(odd_tiles(low, high, 1)).difference(struck)


def clock(n, b, z, slots):
    """LagGeometry. Sweep possible distances 2h in the shell.
    On a hit h=p*k the component absorbed through b is exactly k.
    A quotient above z need not be prime before the two slot tests."""
    peers = Counter()
    owners = {}
    low = n * n
    high = low + 2 * n
    powers = frozen(b)
    example = None
    for h in range(z + 1, n):
        p = h
        for q in powers:
            if q > p or p <= z:
                break
            for _ in range(p.bit_length()):
                if not pulse(q, p):
                    break
                p //= q
        if p <= z or p % 2 == 0:
            continue
        k = h // p
        assert k * p == h and 1 <= k <= b
        for u in odd_tiles(low, high - 2 * h, p):
            y = p * u
            x = y + 2 * h
            if y in slots and x in slots:
                assert owners.setdefault(x, p) == owners.setdefault(y, p) == p
                assert pulse(p, x) and pulse(p, y) and x // p == u + 2 * k
                peers[x] += 1
                if example is None:
                    example = dict(y=y, x=x, p=p, u_y=u, u_x=x//p,
                                   half_gap=h, digit=k, slot_y=y-low, slot_x=x-low)
    return peers, owners, example


def chiral(x):
    assert x % 2
    return 1 if x % 4 == 1 else -1


def shell(n, totals):
    low, high = n*n, n*n+2*n
    z, b = cube_root(high), cube_root(n)
    slots = pulse_shell(low, high, frozen(z))
    # Independent prior implementation with only the b-bank, #163 quotient coordinates.
    grid = digit_rows(n, b, isqrt(n), z)
    assert slots == {x for x, (lo, mid, late) in grid.items() if not lo and not mid}
    peers, owners, example = clock(n, b, z, slots)
    assert all(grid[x][2] == [p] for x,p in owners.items())
    # Independent #171 extension through N for checking proper labels and the relaxed price.
    labels = [p for p in frozen(n) if p > z]
    current, wider, widths = Counter(), Counter(), Counter()
    seen = {}
    for p in labels:
        for u in odd_tiles(low, high, p):
            x = p*u
            assert u > n and low < x <= high
            widths[p] += 1
            if x in grid:
                wider[p] += 1
            if x in slots:
                assert x not in seen and grid[x][2] == [p] and peers[x] == current[p]
                seen[x] = p
                current[p] += 1
    assert wider == Counter(p for row in grid.values() for p in row[2])
    primes = slots.difference(seen)
    assert primes == {x for x, row in grid.items() if not any(row)}
    assert not any(peers[x] for x in primes)
    assert sum(peers.values()) == sum(a*(a-1)//2 for a in current.values())
    # #026 indexed reading and #032 Catalan sign. Undo each address's own x^-2
    # before counting. A signed total over different x does not recover cardinality.
    lanes = Counter()
    records = sha256()
    for x in sorted(slots):
        p = seen.get(x, 1)
        u = x // p
        factors = {u: 1} if p == 1 else {p: 1, u: 1}
        rsc = registers(factors)
        assert rsc[0] == (1 if x in primes else 2) and not any(rsc[1:])
        num = chiral(p) * chiral(u)
        den = p*p*u*u
        assert den == x*x and num == chiral(x)
        lanes[(rsc[0], x%4)] += num * chiral(x) * x*x // den
        records.update(f'{x-low} {x} {p} {u} {peers[x]} {rsc} {num} {den}\n'.encode())
    assert lanes[(1,1)] + lanes[(1,3)] == len(primes)
    assert lanes[(2,1)] + lanes[(2,3)] == len(seen)
    totals.update(dict(shells=1, actual_odd_slots=n, lag_addresses=len(slots),
                       shared_owner_pairs=sum(peers.values()), proper_labels=len(current),
                       catalan_source_products=len(slots), indexed_P1=len(primes),
                       indexed_P2=len(seen)))
    def clips(counts, m):
        return sum(min(m, a) for a in counts.values())
    tests = []
    for m in (1, 2, 4, 8, 32):
        light = sum(peers[x] < m for x in slots)
        exact, on, off = (clips(v, m) for v in (current, wider, widths))
        assert light == len(primes) + exact and exact <= on <= off
        assert all(p*m < n for x,p in seen.items() if peers[x] >= m)
        assert m <= b or light == len(slots)
        tests.append(dict(M=m, light=light, exact_first_hits=exact, b_price=on,
                          unscreened_price=off, EFT_ON=light-on, EFT_OFF=light-off))
    return dict(n=n, b=b, z=z, screened=len(slots), prime_count=len(primes),
                active=len(current), active_wider=len(wider), singleton=sum(a==1 for a in current.values()),
                pairs=sum(peers.values()), first_pair=example, tests=tests,
                lanes={f'P{r}_mod4_{c}': v for (r,c),v in sorted(lanes.items())},
                address_sha256=records.hexdigest())
