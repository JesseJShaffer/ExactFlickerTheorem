"""Check rational band reserves and the true-log common-cap equality."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'pillar_lp'))
from groups16 import partition
from logs import SCALE, log_interval
from model import count, metadata, small_divs

GRID = 1 << 66


@cache
def spec(n, w):
    primes, divisors, moments, _ = metadata(n, w)
    l, u = n*n, n*(n+2)
    lo, hi = (v*int(moments[0]) for v in log_interval(l))
    for p in primes:
        a, b = log_interval(p)
        e = p
        while e <= u:
            f = count(n, w, e)
            lo -= b*f
            hi -= a*f
            e *= p
    return frozenset(primes), divisors, moments, lo, hi


def validate(path):
    obj = json.loads(path.read_text())
    n, w, family = obj['N'], obj['W'], obj['family']
    Q, L, U = 2*n, n*n, n*(n+2)
    den = int(obj['den'], 16)
    assert den > 0
    primes, divisors, moments, blo, bhi = spec(n, w)
    moments_found = Counter()
    pools = Counter()
    seen = set()
    for d, tag, num in obj['atoms']:
        num = int(num, 16)
        assert (tag, d) not in seen and tag in {'m', 's'}
        seen.add((tag, d))
        assert 2 <= d <= U and num > 0 and d % 2 and (w == 2 or d % 3)
        # Every stored smooth key must be canonical and supported on the head.
        rem = d
        for p in range(3, 1 + isqrt(d), 2):
            if p*p > rem:
                break
            if rem % p == 0:
                assert p in primes
                power = 1
                while rem % p == 0:
                    rem //= p
                    power *= p
                assert power <= Q
        assert rem == 1 or rem in primes
        for u in small_divs(d, Q):
            moments_found[u] += num
        if tag == 'm':
            assert d <= n
            pools[d] = num*log_interval(L, d)[0]
    assert set(moments_found) <= set(divisors)
    assert all(moments_found[d] == den*f for d, f in zip(divisors, moments))
    assert 0 < blo <= bhi
    groups = tuple(partition(n, w, family).values())
    hs = [sum(Fraction(Q, d) for d in g) for g in groups]
    H = sum(hs)
    cap_lo = Fraction(blo, SCALE) / H
    cap_hi = Fraction(bhi, SCALE) / H
    gap = min(Fraction(sum(pools[d] for d in g), den*SCALE)/h - cap_hi
              for g, h in zip(groups, hs))
    assert gap > 0
    lo, hi = cap_lo*GRID, cap_hi*GRID
    low_tick, high_tick = lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)
    assert high_tick == low_tick+1
    pad = gap*GRID
    return dict(N=n, W=w, family=family, atoms=len(seen), bands=len(groups),
                divisor_moments=len(divisors), Cstar='B/H',
                cap_ticks=[low_tick, high_tick], lower_reserve_margin_ticks=pad.numerator//pad.denominator)


def main():
    rows = [validate(p) for p in sorted(HERE.glob('cert_*.dat'))]
    assert rows
    rows.sort(key=lambda r:(r['N'], r['W'], r['family']))
    print('Exact post-open T2 gear equalities:', len(rows))
    report = dict(evidence_class='CERTIFIED_FINITE', phase='post_open',
                  tick_denominator=GRID, results=rows)
    (HERE/'results.json').write_text(json.dumps(report, sort_keys=True, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
