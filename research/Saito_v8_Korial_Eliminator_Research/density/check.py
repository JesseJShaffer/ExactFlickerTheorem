"""Independent literal midpoint and tail-moment checks for v8 density."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SMALL_PRIMES = (3, 5, 7, 11)
PRICED_DIVISORS = (15, 21, 35, 105)
Q = Fraction


def truncated_cpp_rows():
    """Run the shipped head generator itself with just four head primes."""
    src = (HERE / 'heads.cpp').read_text()
    guard = 'if(k<8){'
    assert src.count(guard) == 1
    assert 'const int primes[]={3,5,7,11,13,17,19,23};' in src
    src = src.replace(guard, 'if(k<4){')
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'literal_compare.cpp'
        exe = Path(tmp) / 'heads'
        file.write_text(src)
        subprocess.run(['c++', '-O2', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                        str(file), '-o', str(exe)], check=True)
        data = subprocess.check_output([str(exe)], text=True)
    cases = {}
    for line in data.splitlines():
        if line.startswith('P'):
            arms, edge, *price, eta = map(int, line[1:].split())
            key = (arms, edge, tuple(price))
            assert key not in cases
            tally = {}
            cases[key] = (eta, tally)
        else:
            score, allowance, count = map(int, line.split())
            assert (score, allowance) not in tally
            tally[score, allowance] = count
    return cases


def literal_head_check():
    head = prod(SMALL_PRIMES)
    assert [[i for i in range(4) if (m+i) % 3 == 0]
            for m in range(3)] == [[0, 3], [2], [1]]
    # Build the singular and price data from each literal midpoint, counting
    # each exactly once; there is no recursion through masks here.
    data = []
    for m in range(head):
        data.append([(prod((p-1 if n % p == 0 else p-2) for p in SMALL_PRIMES),
                      tuple(n % d == 0 for d in PRICED_DIVISORS))
                     for n in range(m, m+4)])
    cases = truncated_cpp_rows()
    assert len(cases) == 72
    for (arms, edge, prices), (cpp_eta, cpp_counts) in cases.items():
        counts = Counter()
        eta = 0
        for addresses in data:
            scores = []
            budget = 0
            for i, (singular, hits) in enumerate(addresses[:arms]):
                u = (32 - sum(w for w, on in zip(prices, hits) if on))
                u *= edge if arms == 4 and i in (0, 3) else 4
                assert u > 0
                budget += u
                scores.append(u * singular)
            s = sum(scores)
            eta += (10**8 * sum(x*x for x in scores) + s-1) // s
            counts[s, budget] += 1
        assert counts == cpp_counts and eta == cpp_eta
    return len(cases), head


def literal_moment_check(primes):
    """Compare cross-moments under every literal residue with local factors."""
    period = prod(primes)
    denom = prod((p-1)**2 for p in primes)
    moment = [[0]*4 for _ in range(4)]
    totals = [0]*4
    masses = (1, 4, 4, 1)
    weighted_second = 0
    for m in range(period):
        z = [prod(p*(p-2+int((m+i) % p == 0)) for p in primes)
             for i in range(4)]
        for i in range(4):
            totals[i] += z[i]
            for j in range(4):
                moment[i][j] += z[i]*z[j]
        weighted_second += sum(w*a for w, a in zip(masses, z))**2
    assert totals == [period*denom]*4
    cov = {}
    for i in range(4):
        for j in range(4):
            local = prod(1+Q(1, (p-1)**3) if (i-j) % p == 0 else
                         1-Q(1, (p-1)**4) for p in primes)
            assert Q(moment[i][j], period*denom**2) == local
            cov[i, j] = local-1
    weighted_var = Q(weighted_second, period * (denom*sum(masses))**2)-1
    from_matrix = sum(masses[i]*masses[j]*cov[i, j]
                      for i in range(4) for j in range(4))/sum(masses)**2
    assert from_matrix == weighted_var
    if 3 in primes:
        assert cov[0, 3] > 0 and cov[0, 1] < 0
    else:
        assert len({cov[i, j] for i, j in combinations(range(4), 2)}) == 1
        concentration = Q(sum(w*w for w in masses), sum(masses)**2)
        assert weighted_var == cov[0, 1] + concentration*(cov[0, 0]-cov[0, 1])
    return cov[0, 3], cov[0, 1]


def disjoint_budget_check():
    """Truncate each group's curve first, then merge; independent allocation."""
    from capacity import allocate, parameters
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    pins = (3, 5, 7, 11, 29, 31)
    horizon = prod(primes)
    m, s = parameters(Q(1, 6))
    t = Q(7, 10) / (1-2*Q(1, 6))
    base = 16*prod(Q(p*(p-2), (p-1)**2) for p in primes)
    groups = {}
    for mask in range(1 << len(primes)):
        hits = {p for j, p in enumerate(primes) if mask >> j & 1}
        count = prod(p-1 for p in primes if p not in hits)
        singular = prod(Q(p-1, p-2) for p in hits)
        key = frozenset(hits.intersection(pins))
        groups.setdefault(key, []).append((base*singular-t, Q(count, horizon)))
    common_poor = 0
    segments = []
    for key, atoms in groups.items():
        pin_prob = prod(Q(1 if p in key else p-2, p-1) for p in pins)
        mid_prob = prod(Q(1 if p in key else p-1, p) for p in pins)
        assert sum(prob for value, prob in atoms) == mid_prob
        poor = min(s*pin_prob, mid_prob*t)
        remainder = s*pin_prob-poor
        common_poor += poor
        for gain, prob in sorted(atoms, reverse=True):
            assert gain > 0
            take = min(remainder, gain*prob)
            if take > 0:
                segments.append((gain, take))
                remainder -= take
            if remainder == 0:
                break
    wanted = m-common_poor
    fraction = 0
    for gain, cap in sorted(segments, reverse=True):
        used = min(cap, wanted)
        fraction += used/gain
        wanted -= used
        if wanted == 0:
            break
    assert wanted == 0 and fraction == allocate(m, s, t, pins, False)


def main():
    n, period = literal_head_check()
    near, direct = literal_moment_check((3, 5, 7))
    far, _ = literal_moment_check((29, 31))
    disjoint_budget_check()
    print(f'PASS {n} actual C++ heads against literal period {period}.')
    print(f'Cov(0,3)={near}, Cov(0,1)={direct} on the 105-wheel; '
          f'Cov(0,3)={far} on the 29·31 tail wheel.')
    print('PASS weighted four-arm second moments and six-prime disjoint budget allocation.')


if __name__ == '__main__':
    main()
