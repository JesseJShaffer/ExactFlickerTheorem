#!/usr/bin/env python3
"""Exact finite short-window comparison; numerical evidence is separate from Lean."""

from bisect import bisect_left
from datetime import datetime, timezone
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from time import perf_counter
import json


def primes_below(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, isqrt(p) + 1))]


def row(M, p, r, block, retained_cutoff):
    E = 2 * M
    lower = primes_below(p)
    kept = [t for t in lower if t <= retained_cutoff]
    omitted = [t for t in lower if t not in kept]
    groups = [[t] for t in omitted]
    active = [t for t in block if t != p and not (t in lower and E % t == 0)]
    remaining = [t for t in primes_below(r) if t not in active]
    rails = [v for v in (1, 5, 7, 11)
             if (E - p * v) % 12 in (1, 5, 7, 11)]
    a = max(p, (3 + p - 1) // p)
    b = min((M - 1) // p, (E - r * r) // p)
    n = max(0, b + 1 - a)
    P = lcm(12, r, prod(lower), prod(active))
    P0 = lcm(12, r, prod(kept), prod(active))
    assert gcd(p, E) == gcd(p, r) == 1
    assert set(block) <= set(primes_below(r)) and r * r <= E
    first = (E * pow(p, -1, r) - a) % r

    def mask(k, wheel, veto):
        return (k % 12 in rails and p * k % r == E % r
                and all(p * k % t != 0 for t in wheel)
                and all(p * k % t != E % t for t in veto))

    def count_info(predicate, period):
        offsets = [i for i in range(first, period, r) if predicate(a + i)]
        mass = len(offsets)
        c, h = divmod(n, period)
        tail = bisect_left(offsets, h)
        return {
            'period': period, 'period_mass': mass, 'full_cycles': c,
            'original_remainder_length': h, 'exact_original_tail': tail,
            'exact_window_count': c * mass + tail,
            'cycle_lower': c * mass + max(0, mass - (period - h)),
            'cycle_upper': c * mass + min(h, mass),
        }

    full = lambda k: mask(k, lower, active)
    partial = lambda k: mask(k, kept, active)
    bare = lambda k: mask(k, [], [])
    full_base = count_info(full, P)
    partial_base = count_info(partial, P0)
    omission_rows = []
    for group in groups:
        d = count_info(lambda k, g=group: partial(k) and any(p * k % t == 0 for t in g),
                       lcm(P0, prod(group)))
        d['group'] = group
        omission_rows.append(d)
    omission_upper = sum(d['cycle_upper'] for d in omission_rows)
    corrected_lower = max(0, partial_base['cycle_lower'] - omission_upper)
    combined_lower = max(full_base['cycle_lower'], corrected_lower)
    veto_rows = []
    for t in remaining:
        full_hit = count_info(lambda k, t=t: full(k) and p * k % t == E % t, lcm(P, t))
        bare_hit = count_info(lambda k, t=t: bare(k) and p * k % t == E % t, lcm(12, r, t))
        partial_hit = count_info(lambda k, t=t: partial(k) and p * k % t == E % t,
                                 lcm(P0, t))
        old_upper = min(full_hit['cycle_upper'], bare_hit['cycle_upper'])
        new_upper = min(old_upper, partial_hit['cycle_upper'])
        assert full_hit['exact_window_count'] <= new_upper <= old_upper
        veto_rows.append({'source': t, 'full': full_hit, 'bare': bare_hit,
                          'partial': partial_hit, 'v8_upper': old_upper, 'v9_upper': new_upper})
    v8_upper = sum(d['v8_upper'] for d in veto_rows)
    v9_upper = sum(d['v9_upper'] for d in veto_rows)
    v8_certificate = max(0, full_base['cycle_lower'] - v8_upper)
    v9_certificate = max(0, combined_lower - v9_upper)

    # Independent original-block physical enumeration uses the full owned row.
    physical = [a + i for i in range(first, n, r)
                if mask(a + i, lower, block)
                and p <= a + i and 3 <= p * (a + i) <= M - 1
                and r * r <= E - p * (a + i)]
    actual_veto = sum(sum((E - p * k) % t == 0 for k in physical)
                      for t in primes_below(r) if t not in block)
    actual_floor = max(0, len(physical) - actual_veto)
    novelty = sum(all((E - p * k) % t for t in primes_below(r)) for k in physical)
    assert len(physical) == full_base['exact_window_count']
    assert actual_veto == sum(d['full']['exact_window_count'] for d in veto_rows)
    assert combined_lower <= len(physical)
    assert 0 <= v8_certificate <= v9_certificate <= actual_floor <= novelty
    return {
        'M': M, 'E': E, 'p': p, 'r': r, 'block': block, 'active_block': active,
        'retained_cutoff': retained_cutoff, 'retained_lower_wheel': kept,
        'omitted_lower_sources': omitted, 'omission_groups': groups,
        'window': {'lower': a, 'upper_inclusive': b, 'length': n},
        'full_base': full_base, 'partial_base': partial_base,
        'omission_rows': omission_rows, 'omission_upper_sum': omission_upper,
        'partial_corrected_lower': corrected_lower, 'combined_lower': combined_lower,
        'veto_rows': veto_rows, 'v8_veto_upper_sum': v8_upper, 'v9_veto_upper_sum': v9_upper,
        'v8_certificate': v8_certificate, 'v9_certificate': v9_certificate,
        'actual_grouped_survivors': len(physical), 'actual_remaining_veto_sum': actual_veto,
        'actual_grouped_floor': actual_floor, 'exact_reflected_lpf_novelty': novelty,
        'status': 'Finite exact integer diagnostic; not a Lean numeral certificate',
    }


def main():
    start = perf_counter()
    package = Path(__file__).resolve().parents[1]
    source = package / 'Goldbach/Research/PairedContinuation/ShortWindowGroupedSurvival.lean'
    rows = [row(2097153, 17, 31, [2, 3, 5, 7], 7)]
    result = {
        'diagnostic': 'One observed full-period-exceeds-window row with a partial lower wheel',
        'created_utc': datetime.now(timezone.utc).isoformat(),
        'method': 'Exact integer arithmetic and original-phase finite enumeration',
        'source_sha256': sha256(source.read_bytes()).hexdigest(),
        'rows': rows,
        'interpretation': 'A positive row certificate bounds one native cap decrease; no global margin claim.',
        'seconds': round(perf_counter() - start, 6),
    }
    output = Path(__file__).with_suffix('.json')
    output.write_text(json.dumps(result, indent=2) + '\n')
    assert output.stat().st_size + Path(__file__).stat().st_size < 2_000_000
    assert result['seconds'] < 60
    print(json.dumps({'seconds': result['seconds'], 'rows': [
        {k: x[k] for k in ['p', 'r', 'retained_lower_wheel', 'omitted_lower_sources',
         'v8_certificate', 'v9_certificate', 'actual_grouped_floor',
         'actual_grouped_survivors', 'actual_remaining_veto_sum', 'combined_lower',
         'v8_veto_upper_sum', 'v9_veto_upper_sum']} for x in rows]}, indent=2))


if __name__ == '__main__':
    main()
