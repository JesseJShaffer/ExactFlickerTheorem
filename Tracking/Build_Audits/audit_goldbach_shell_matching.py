"""Check scheduled shell debits and match disjoint head addresses on a slack strip."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod

from audit_goldbach_square_tail_budget import (
    FIRST, as_mask, choose_clip, forecast_shell, reflect, reverse_mask, reverse_source,
)
from audit_goldbach_signed_track_regression import prime_interval, trial_prime


def maximum_strip_matching(lower, upper, target, slack):
    """Both inputs are ascending physical addresses. Return distinct ordered edges."""
    left, right = 0, len(upper) - 1
    pairs = []
    while left < len(lower) and right >= 0:
        a, b = lower[left], upper[right]
        if a + b > target:
            right -= 1
        elif a + b < target - slack:
            left += 1
        else:
            pairs.append((a, b))
            left += 1
            right -= 1
    return pairs


def augmenting_count(lower, upper, target, slack):
    partner = {}

    def extend(a, seen):
        for b in upper:
            if b in seen or not target - slack <= a + b <= target:
                continue
            seen.add(b)
            if b not in partner or extend(partner[b], seen):
                partner[b] = a
                return True
        return False

    return sum(extend(a, set()) for a in lower)


def audit_matching():
    def subsets(addresses):
        return [s for size in range(len(addresses) + 1) for s in combinations(addresses, size)]

    count = 0
    for lower in subsets((3, 5, 9, 15)):
        for upper in subsets((15, 19, 21, 27)):
            for target in range(16, 45, 2):
                for slack in (0, 2, 4, 8):
                    pairs = maximum_strip_matching(lower, upper, target, slack)
                    assert len(pairs) == augmenting_count(lower, upper, target, slack)
                    count += 1
    print(f'Matching vs independent augmenting paths: {count} cases')


def earlier_products(s):
    cap = s + 1 - isqrt(2*s+3)
    top = 2*s+1-cap
    earlier_sources = [p for p in range(2, isqrt(top)+1) if trial_prime(p)]

    def head_clear(n):
        return all(n < p*p or n % p for p in earlier_sources)

    return {q*(2*(s+1)-q) for q in range(cap+1, s+1) if q % 2
            and head_clear(q) and head_clear(2*(s+1)-q)}


def audit_clocks():
    shells = [*range(4, 501), 9489, 10561, 15000, 50000, 100000]
    total = 0
    for s in shells:
        products = earlier_products(s)
        expected = forecast_shell(s)
        assert products == set(expected.owners)
        total += len(products)
    s = 1_000_000
    cap = s+1-isqrt(2*s+3)
    small = prime_interval(cap+1, 2*s+1-cap)
    products = earlier_products(s)
    assert products == {q*(2*(s+1)-q) for q in range(cap+1,s+1)
                        if small(q) and small(2*(s+1)-q)}
    print(f'Earlier two-clock tests: {len(shells)} shells, {total} tail products; '
          f'S={s}, q cutoff={cap}, earlier square-root cutoff={isqrt(2*s+1-cap)}, '
          f'distinct products={len(products)}')


def audit_density_caps():
    stages = []
    primes = []
    w, phi = 1, 1
    first = {}
    for p in range(2, 258):
        if not trial_prime(p):
            continue
        primes.append(p)
        w *= p
        phi *= p-1
        for k in range(1, 6):
            if 2*k*phi < w and k not in first:
                first[k] = (p, w, max(9, 2*p, (w+1)**2))
        if p <= 23:
            stages.append((p, w, phi, tuple(primes)))
    for k,(p,w,onset) in sorted(first.items()):
        threshold = str(onset) if k <= 3 else f'{len(str(onset))} decimal digits'
        print(f'First sufficient stage k={k}: z={p}, S threshold={threshold}')
    assert set(first) == set(range(1, 6))
    shells = [*range(4, 105), 44520, 44521, 44522, 1000000]
    for s in shells:
        c = s+1-isqrt(2*s+3)
        total = 2*(s+1)
        tail = len(earlier_products(s))
        for z,w,phi,ps in stages:
            if z>c:
                continue
            phase = lambda q: gcd(q,w) == 1 and gcd(total-q,w) == 1
            bilateral = sum(phase(q) for q in range(c+1,s+1))
            per_wave = prod(p-(1 if total%p==0 else 2) for p in ps)
            if w <= 2310:
                assert sum(phase(q) for q in range(w)) == per_wave
            tiles = (s-c)//w+1
            assert tail <= bilateral <= per_wave*tiles <= phi*tiles
            if s==1000000 and z in (7,23):
                print(f'S={s}, W={w}, physical bilateral prefix={bilateral}, '
                      f'tail={tail}, source-band width={s-c}, totient cap={phi*tiles}')
        for k,(_,_,onset) in first.items():
            if s >= onset:
                assert k*tail < s-c


def audit_uniform_supply():
    stages = []
    for s in range(44521, 44649):
        shell = forecast_shell(s)
        band = s-shell.cap
        head = shell.head.bit_count()
        assert band <= 2*head
        stages.append((2*head-band,s,head,band))
    print('First 128 shells at the k=2 primorial threshold; smallest '
          '(2*head-band,S,head,band)', min(stages))

    @cache
    def prime_bits(s):
        shell = forecast_shell(s)
        prime = prime_interval(shell.low,shell.high)
        mask = as_mask(i for i in range(shell.length) if prime(shell.low+i))
        return mask, reverse_mask(mask,shell.length)

    start = 2*44523**2+2
    rows = []
    for e in range(start, start+2*3000, 2):
        _,l,u,lo,hi = choose_clip(e)
        assert min(l,u) >= 44521
        left, right = forecast_shell(l), forecast_shell(u)
        a, b = (lo+209)//210*210, (hi+1)//210*210
        assert a<b
        clip = ((1 << (b-a))-1) << (a-left.low)
        shift = left.low+right.high-e
        head = clip & left.head & reflect(reverse_source(u,'head'),shift)
        bands = l-left.cap + u-right.cap
        cap = 48*((l-left.cap)//210+1) + 48*((u-right.cap)//210+1)
        rows.append((e,l,u,a,b,head.bit_count(),bands,cap))
    # Validate exact-target certificates only after both source-only tests are frozen.
    counts = Counter()
    least = None
    for e,l,u,a,b,head,bands,cap in rows:
        left, right = forecast_shell(l), forecast_shell(u)
        clip = ((1 << (b-a))-1) << (a-left.low)
        shift = left.low+right.high-e
        hits = (clip & prime_bits(l)[0] & reflect(prime_bits(u)[1],shift)).bit_count()
        assert hits >= head-cap
        if 2*head>=bands:
            assert hits>0
            counts['fraction', e%12] += 1
        if head>cap:
            counts['totient', e%12] += 1
        sample = (2*head-bands,e,l,u,a,b,head,cap,hits)
        if least is None or sample<least:
            least = sample
    print(f'Advance exact-target test on 3000 evens {start}..{start+5998}, '
          'physical clip rounded inward to whole 210-waves')
    for key in ('fraction','totient'):
        print(key,'certificates by rail', [counts[key,r] for r in range(0,12,2)])
    print('Smallest (2*joint_head-bands,E,L,U,clip_lo,clip_exclusive_hi,head,totient_cap,verified_winners)',least)


def addresses(shell, lo, hi):
    lo, hi = max(lo, shell.low), min(hi, shell.high)
    if lo > hi:
        return []
    bits = (shell.head >> (lo - shell.low)) & ((1 << (hi - lo + 1)) - 1)
    result = []
    while bits:
        bit = bits & -bits
        result.append(lo + bit.bit_length() - 1)
        bits -= bit
    return result


def audit_strip(target_count=6000):
    @cache
    def endpoint_sieve(s):
        return prime_interval(s*s+1, (s+1)**2-1)

    scores = Counter()
    first_success = Counter()
    per_rail = Counter()
    examples = {}
    slacks = (0, 2, 4, 6, 12, 24)
    for e in range(FIRST, FIRST+2*target_count, 2):
        _, s, u, lo, hi = choose_clip(e)
        left, right = forecast_shell(s), forecast_shell(u)
        # Four complete 210-address waves. Fix both vertex banks for all six K.
        start = ((lo + 209)//210)*210
        end = start + 4*210 - 1
        assert end <= hi
        lower = addresses(left, start, end)
        upper = addresses(right, e-end-max(slacks), e-start)
        budget = len(left.owners) + len(right.owners)
        matches = [(x, maximum_strip_matching(lower, upper, e, x)) for x in slacks]
        # The independent physical endpoint sieve is opened after the selection.
        check_left = endpoint_sieve(s)
        check_right = endpoint_sieve(u)
        previous = -1
        first = None
        for slack, pairs in matches:
            assert len(pairs) >= previous
            previous = len(pairs)
            assert len({a for a, _ in pairs}) == len({b for _, b in pairs}) == len(pairs)
            assert all(e-slack <= a+b <= e for a,b in pairs)
            winners = [(a,b) for a,b in pairs if check_left(a) and check_right(b)]
            predicted = [(a,b) for a,b in pairs if a not in left.owners and b not in right.owners]
            assert predicted == winners and len(winners) >= len(pairs)-budget
            if len(pairs)>budget:
                scores[slack] += 1
                per_rail[e%12, slack] += 1
                if first is None:
                    first = slack
                    if slack and slack not in examples:
                        a,b = max(winners, key=lambda pair: e-sum(pair))
                        examples[slack] = (e,s,u,start,end,budget,len(matches[0][1]),len(pairs),a,b,e-a-b)
        first_success[first] += 1
    print(f'Frozen four-wave clips: {target_count} consecutive evens beginning {FIRST}')
    print('slack | certified targets | rail counts for E mod 12 = 0,2,4,6,8,10')
    for slack in slacks:
        print(slack, scores[slack], [per_rail[r,slack] for r in range(0,12,2)])
    print('First positive matched margin', [(x, first_success[x]) for x in (*slacks,None)])
    print('Examples (E,L,U,clip_lo,clip_hi,budget,edges_at_0,edges_at_X,p,q,E-p-q)')
    for slack, row in sorted(examples.items()):
        print(slack, row)


def audit_interval():
    d = 28_314_000
    a = 10_726_905_041
    assert d*d == 801_682_596_000_000 and 3*(d-1) == 84_941_997
    assert 532*d+3 == 15_063_048_003 and 2*d-2 == 56_627_998
    small = prime_interval(2, 541)
    for n in range(3, 536, 2):
        assert n-next(p for p in range(n,1,-1) if small(p)) <= 12
    assert 537-next(p for p in range(537,1,-1) if small(p)) == 14
    check = prime_interval(a-382, a)
    assert [n for n in range(a-382,a+1) if check(n)] == [a-382,a]
    prefix = prime_interval(2,191**2)
    assert all(any(prefix(n) for n in range(s*s+1,(s+1)**2)) for s in range(1,191))
    print('Checked small odd offset cutoff 535, first miss 537, the 382-gap at the '
          'published seam, 190 initial square shells, and all interval constants.')


if __name__ == '__main__':
    audit_matching()
    audit_clocks()
    audit_density_caps()
    audit_uniform_supply()
    audit_strip()
    audit_interval()
