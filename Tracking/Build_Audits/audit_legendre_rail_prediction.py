"""Forecast physical strikes, then compare to separate endpoint and wheel checks."""

import argparse
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, isqrt
from pathlib import Path
import sys

from audit_goldbach_signed_track_regression import prime_interval


PACKAGE = Path(__file__).resolve().parents[2] / 'research/5UP_Stage11_FTDM_RailTensor_v0_3a_Package'
RAILS = (1, 5, 7, 11)


def load_research(filename):
    path = PACKAGE / filename
    spec = spec_from_file_location(path.stem, path)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def scheduled_hits(low, high, wave, p):
    """For each slot solve for its first firing copy in the physical clip."""
    onset = max(low, p*p)
    if onset > high:
        return
    inverse = pow(wave, -1, p) if wave % p else None
    for slot in range(min(wave, high+1)):
        first = (onset-slot+wave-1)//wave
        last = (high-slot)//wave
        if inverse is None:
            if slot % p:
                continue
            step = 1
        else:
            first += (-slot*inverse-first) % p
            step = p
        for copy in range(first, last+1, step):
            yield wave*copy+slot


def forecast(low, high, wave, base):
    z = base.icbrt(high)
    sources = base.prime_sources(isqrt(high))
    live = set(range(low, high+1))
    for p in sources:
        if p > z:
            break
        live.difference_update(scheduled_hits(low, high, wave, p))
    owners = {}
    hits = {}
    for p in sources:
        if p <= z:
            continue
        hits[p] = live.intersection(scheduled_hits(low, high, wave, p))
        for n in hits[p]:
            assert n not in owners
            owners[n] = p
    return z, live, owners, hits


def forecast_pairs(low, high, live, hits, target):
    oriented = range(max(low, target-high), min(high, target//2, target-low)+1)
    bank = {a for a in oriented if a in live and target-a in live}
    lower_hit, upper_hit = set(), set()
    score = len(bank)
    coincident = 0
    for struck in hits.values():
        lower = bank.intersection(struck)
        upper = {target-n for n in struck if target-n in bank}
        # Divide the signed product update by four. Spend a lower hit only
        # while the previous upper arm was clear, and vice versa.
        joint = len(lower & upper)
        score -= len(lower-upper_hit) + len(upper-lower_hit) - joint
        coincident += joint
        lower_hit.update(lower)
        upper_hit.update(upper)
    winners = bank-lower_hit-upper_hit
    assert score == len(winners)
    return oriented, winners, len(bank), len(lower_hit & upper_hit), coincident


def check_signs(low, high, wave, base):
    z, live, owners, hits = forecast(low, high, wave, base)
    middle = (low+high)//2
    predictions = {}
    for i in range(6):
        target = 2*(middle+i)
        predictions[target] = forecast_pairs(low, high, live, hits, target)

    oracle = prime_interval(low, high)
    primes = {n for n in range(low, high+1) if oracle(n)}
    assert live-owners.keys() == primes
    if owners:
        factors = prime_interval(2, max(max(owners.values()), max(n//q for n, q in owners.items())))
        for n, q in owners.items():
            assert n % q == 0 and z < q <= n//q
            assert factors(q) and factors(n//q)
    squares = sorted(n for n, q in owners.items() if n == q*q)
    if low == 2:
        assert 2 in primes and 3 in primes and 121 in squares and 125 not in live
    print(f'clip=[{low},{high}] wave={wave} z={z} head_clear={len(live)} '
          f'prime={len(primes)} semiprime={len(owners)} squares={squares}')
    for target, (oriented, winners, bank, double, joint) in predictions.items():
        assert winners == {a for a in oriented if oracle(a) and oracle(target-a)}
        print(f' E={target} rail={target%12} bank={bank} pairs={len(winners)} '
              f'both_semiprime={double} same_owner={joint}')
    return live


def audit_promotion(rails, bases, shell, live):
    low, high = shell*shell+1, (shell+1)**2-1
    mid = (low+high)//2
    z = bases.icbrt(high)
    owners = [q for q in bases.prime_sources(shell) if q > z]
    checked = 0
    for cell, (left, right) in enumerate(((low, mid), (mid+1, high))):
        rough = Counter(n % 12 for n in live if left <= n <= right)
        initial = None
        for wheel, fresh in ((210, 11), (2310, 13)):
            inverse = pow(wheel, -1, fresh)
            old, predicted = Counter(), Counter()
            for q in owners:
                u = max(shell, (left-1)//q)
                v = right//q
                physical = Counter()
                for r in range(u+1, v+1):
                    j, slot = divmod(r, wheel)
                    if gcd(slot, wheel) == 1 and j % fresh == (-slot*inverse) % fresh:
                        physical[(q*r) % 12] += 1
                for a in RAILS:
                    b = (q*a) % 12
                    ar = (fresh*b) % 12
                    removed = max(0, rails.rail_coprime_prefix(wheel, ar, v//fresh) -
                                  rails.rail_coprime_prefix(wheel, ar, u//fresh))
                    before = rails.rail_cofactor_floor_cap(shell, left, right, q, wheel, a)
                    after = rails.rail_cofactor_floor_cap(shell, left, right, q, wheel*fresh, a)
                    assert removed == physical[a] == before-after
                    old[a] += before
                    predicted[a] += removed
                    checked += 1
            prior = [rough[a]-old[a] for a in RAILS]
            new = [rough[a]-old[a]+predicted[a] for a in RAILS]
            if initial is None:
                initial = prior
            else:
                assert prior == previous
            previous = new
            print(f' half={cell} {wheel}*{fresh} old={prior} '
                  f'removed={[predicted[a] for a in RAILS]} new={new}')
        assert max(initial) <= 0 and min(previous) > 0
    print(f'promotion owner/rail/cell comparisons={checked} owners={len(owners)}')


def audit_shell_clocks():
    checked = 0
    for p, largest_depth in ((2, 6), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2)):
        for depth in range(1, largest_depth+1):
            modulus = p**depth
            for s in (1, 36, 103, 10561):
                phase, advance = (s*s+1) % modulus, (2*s+1) % modulus
                for h in range(12):
                    direct = (s*s+1 + h*(2*s+h)) % modulus
                    assert direct == phase
                    for i in (0, 1, s+h-1, s+h, 2*(s+h)-1):
                        assert ((phase+i) % modulus == 0) == (((s+h)**2+1+i) % modulus == 0)
                        checked += 1
                    phase, advance = (phase+advance) % modulus, (advance+2) % modulus
    print(f'forward shell power-phase checks={checked}')


def audit_earlier_pairs(shell, base):
    low, high = shell*shell+1, (shell+1)**2-1
    z = base.icbrt(high)
    earlier = set(base.prime_sources(high//(z+1)))
    predicted = {}
    near_hits, near_sources = [], 0
    multi = []
    for q in sorted(p for p in earlier if z < p <= shell):
        j = shell-q
        minimum = j*j//(2*q)+1
        maximum = (2*q+j*(j+2))//(2*q)
        near = j*(j+2) < 2*q
        if near:
            near_sources += 1
            assert minimum == maximum == 1
        positions = []
        for h in range(minimum, maximum+1):
            r = q+2*j+2*h
            if r not in earlier:
                continue
            n = q*r
            assert q+r == 2*(shell+h) < n
            assert low <= n <= high and n+(j+h)**2 == (shell+h)**2
            assert n not in predicted
            predicted[n] = q
            positions.append((h, r, n))
            if near:
                assert n+(j+1)**2 == (shell+1)**2
                near_hits.append(n)
        if len(positions) > 1:
            multi.append((q, positions))
    _, head, actual, _ = forecast(low, high, 210, base)
    oracle = prime_interval(low, high)
    assert actual == predicted
    assert head-predicted.keys() == {n for n in range(low, high+1) if oracle(n)}
    if shell in (101, 103):
        top_loss = high in predicted and predicted[high] == shell
        assert top_loss == (shell == 101)
    print(f'S={shell} earlier_table_to={high//(z+1)} predicted_losses={len(predicted)} '
          f'near_sources={near_sources} near_losses={len(near_hits)} multiple_hit_sources={len(multi)}')
    if shell == 10561 and multi:
        q, positions = multi[-1]
        print(f' closest multiple-hit source q={q} (rise,cofactor,address)={positions}')


def audit_shortened_cutoff(base):
    shells = [*range(3, 1001), 9489, 10561, 10562, 19610]
    sources = base.prime_sources(max(shells))
    first_miss = None
    addresses = 0
    prime_count = 0
    for s in shells:
        a, b = s*s+1, (s+1)**2-1
        cap = s+1-isqrt(2*s+3)
        predicted = {n for n in range(a, b+1) if n % 2 and isqrt(b+1-n)**2 != b+1-n}
        before_last = None
        for p in sources:
            if p > cap:
                break
            if p == cap and first_miss is None:
                before_last = predicted.copy()
            predicted.difference_update(range((a+p-1)//p*p, b+1, p))
        oracle = prime_interval(a, b)
        primes = {n for n in range(a, b+1) if oracle(n)}
        assert predicted == primes
        addresses += b-a+1
        prime_count += len(predicted)
        if before_last is not None and before_last-primes:
            first_miss = (s, cap, min(before_last-primes))
        if s in (10561, 10562):
            omitted = [p for p in sources if cap < p <= s]
            print(f' S={s} source_cutoff={cap} omitted_primes={len(omitted)} '
                  f'exact_primes={len(predicted)}')
    assert first_miss is not None
    print(f'shortened cutoff shells={len(shells)} addresses={addresses} exact_primes={prime_count} '
          f'first failure at cutoff minus one (S,cutoff,n)={first_miss}')


def audit_square_windows(base):
    for s, widths in ((3, (1, 4, 60)), (101, (1, 4, 30)), (10561, (1, 4, 30, 210))):
        a, b = s*s+1, (s+1)**2-1
        sources = base.prime_sources(s)
        forecasts = []
        for width in widths:
            t = isqrt((width+1)**2+2*s*width-1)-(width+1)
            assert t*(t+2+2*width) < 2*s*width <= (t+1)*(t+3+2*width)
            cap = s-t-1
            bank = {n for n in range(a, b+1) if n % 2}
            for p in sources:
                if p > cap:
                    break
                bank.difference_update(range((a+p-1)//p*p, b+1, p))
            for h in range(1, width+1):
                m = s+h
                lost = set()
                for n in bank:
                    k = isqrt(m*m-n)
                    if k*k == m*m-n and k+1 < m:
                        lost.add(n)
                bank.difference_update(lost)
            forecasts.append((width, cap, bank))
        oracle = prime_interval(a, b)
        primes = {n for n in range(a, b+1) if oracle(n)}
        for width, cap, bank in forecasts:
            assert bank == primes
            print(f' square_window S={s} H={width} source_cutoff={cap} exact_primes={len(bank)}')


def scan_frontier(base):
    sweep = load_research('5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py')
    sources = base.prime_sources(10700)
    for s in range(10001, 10562):
        row, halves = sweep.raw_shell_rail_certificate(s, 210, sources, max_depth=1)
        if row['certification_stage'] == 'inconclusive':
            assert s == 10561
            print(f'first eight-cell failure beyond 10000 S={s} raw={row["global_margin"]} halves={halves}')
            return
    raise AssertionError('Reference first inconclusive shell was not reproduced')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scan-frontier', action='store_true', help='also recompute the 561-shell extension')
    args = parser.parse_args()
    rails = load_research('5UP_Stage11_FTDM_RailTensor_Capacity_v0_3a.py')
    base = rails.load_ftdm().load_base()
    check_signs(2, 255, 30, base)
    check_signs(101**2-50, 102**2+55, 210, base)
    shell = 10561
    live = check_signs(shell*shell+1, (shell+1)**2-1, 210, base)
    audit_promotion(rails, base, shell, live)
    check_signs((shell+1)**2+1, (shell+2)**2-1, 210, base)
    audit_shell_clocks()
    for s in (33, 101, 103, 177, 316, 9489, 10561, 10562, 19610):
        audit_earlier_pairs(s, base)
    audit_shortened_cutoff(base)
    audit_square_windows(base)
    if args.scan_frontier:
        scan_frontier(base)


if __name__ == '__main__':
    main()
