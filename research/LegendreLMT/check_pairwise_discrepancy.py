"""Native proper-owner pair replay on complete and clipped 30-waves."""
import json
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, prod

from check_margin import crest, division, factorial_anchor
from check_reciprocal_shell import peel
from check_phase_two_shells import floor_root


def signed_jump(j):
    return crest(j) - crest(j - 1)


def band(product, n):
    if 2 * product < n:
        return 'below_half_N'
    if product <= 2 * n:
        return 'near_N'
    return 'above_twice_N'


def one_shell(n):
    low, top = n * n, n * (n + 2)
    anchor = factorial_anchor(top)
    q0 = floor_root(n * n * n * n * n * n * n * n * n, 8)
    ending = top // (q0 + 1)
    totals = Counter()
    bands = Counter()
    wave_values = defaultdict(dict)
    source_pair_hits = Counter()
    operations = Counter()
    physical_example = None
    for j in range(2, ending + 1):
        lo = max(q0, low // j) + 1
        hi = top // j
        if lo > hi:
            wave_values[(j - 1) // 30][j] = (0, 0)
            continue
        z = floor_root(hi, 4)
        assert hi < (z + 1) * (z + 1) * (z + 1) * (z + 1)
        rows, sources = peel(lo - 1, hi, isqrt(hi), operations)
        assert sources and sources[-1] <= isqrt(hi)
        m0 = m1 = m2 = sq = prime = 0
        for q, (small, residual) in enumerate(rows, lo):
            wave, slot = divmod(j * q, anchor)
            assert anchor * wave + slot == j * q and low < j * q <= top
            factors = [p for p, depth in small for _ in range(depth)]
            if residual > 1:
                factors.append(residual)
            assert factors and q == prod(factors)
            if factors[0] <= z:
                continue
            assert len(factors) <= 3
            hits = [p for p in sorted(set(factors)) if p * p <= q]
            h = len(hits)
            m0 += 1
            m1 += h
            m2 += h * (h - 1) // 2
            repeated = len(factors) == 3 and len(set(factors)) == 2
            sq += repeated
            prime += len(factors) == 1
            assert 3 * int(len(factors) == 1) + 3 * h == 3 + h * (h - 1) + int(repeated)
            for p, r in combinations(hits, 2):
                assert p < r and p * p <= q and r * r <= q
                assert division(q, p, anchor)[1] == division(q, r, anchor)[1] == 0
                assert division(j, 30, anchor)[1] == j % 30
                source_pair_hits[(p, r)] += 1
                bands[band(p * r, n)] += signed_jump(j)
                if physical_example is None:
                    physical_example = dict(address=j * q, cofactor=q, wave=wave,
                                            slot=slot, j=j, first=p, second=r,
                                            remaining=q // (p * r))
        assert 3 * prime + 3 * m1 == 3 * m0 + 2 * m2 + sq
        a = signed_jump(j)
        totals.update(dict(rows=m0, primes=prime, singles=m1, pairs=m2,
                           square_face=sq, signed_pairs=a * m2,
                           signed_prime=a * prime))
        wave_values[(j - 1) // 30][j] = (a, m2)
    full = partial = residual = 0
    for wave, values in wave_values.items():
        signed = sum(a * v for a, v in values.values())
        if set(values) == set(range(30 * wave + 1, 30 * wave + 31)):
            assert sum(a for a, _ in values.values()) == 0
            baseline = values[30 * wave + 1][1]
            assert signed == sum(a * (v - baseline) for a, v in values.values())
            full += 1
            residual += signed
        else:
            partial += 1
            residual += signed
    assert residual == totals['signed_pairs'] == sum(bands.values())
    return dict(N=n, first_j=2, last_j=ending, late_cutoff=q0,
                complete_waves=full, clipped_waves=partial,
                counts=dict(totals), pair_bands=dict(sorted(bands.items())),
                distinct_source_pairs=len(source_pair_hits),
                first_physical_pair=physical_example,
                pairwise_signed_over_N=[residual, n],
                phase_discrepancy_equals_signed_pairs=True,
                carried_hits=operations['carried_source_hits'])


def twin_window(a, b):
    operations = Counter()
    rows, _ = peel(a - 1, b, isqrt(b), operations)
    tally = Counter()
    for x, (small, residual) in enumerate(rows, a):
        if x % 2 == 0 or x % 3 == 0:
            continue
        factors = [p for p, depth in small for _ in range(depth)]
        if residual > 1:
            factors.append(residual)
        assert x == prod(factors) and len(factors) <= 3
        h = sum(p * p <= x for p in set(factors))
        tally['M0'] += 1
        tally['M1'] += h
        tally['M2'] += h * (h - 1) // 2
        tally['Qsq'] += int(len(factors) == 3 and len(set(factors)) == 2)
        tally['K'] += int(len(factors) == 1)
    assert 3 * tally['K'] + 3 * tally['M1'] == (
        3 * tally['M0'] + 2 * tally['M2'] + tally['Qsq'])
    return dict(window=[a, b], **tally)


def run():
    records = [one_shell(n) for n in (1000, 2000, 4000)]
    twins = [twin_window(239, 325), twin_window(329, 415)]
    assert [tuple(x[k] for k in ('M0', 'M1', 'M2', 'Qsq', 'K')) for x in twins] == [
        (30, 18, 3, 3, 15), (30, 18, 3, 0, 14)]
    cumulative = 0
    energy = 0
    for row in records:
        value = row['counts']['signed_pairs']
        cumulative += value
        energy += value * value
        row['cumulative_signed_pairs'] = cumulative
        row['cumulative_square_energy'] = energy
    return dict(all_checks_ok=True, physical_shells=records,
                native_operator_receipts=dict(
                    carried_source_hits=sum(r['carried_hits'] for r in records),
                    fourth_root_physical_rows=sum(r['counts']['rows'] for r in records),
                    proper_owner_pair_hits=sum(r['counts']['pairs'] for r in records),
                    complete_cofactor_wave_slots=30 * sum(r['complete_waves'] for r in records)),
                twin_window_face_separation=twins,
                tested_N=[1000, 2000, 4000],
                limitation='Finite signed pair replay. No all-shell cancellation bound or monotone integrated energy follows.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    print(json.dumps(run(), indent=2, sort_keys=True))
