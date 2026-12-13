#!/usr/bin/env python3
"""Track all lifted copies of a power boundary with an unchanged head mask."""
from collections import Counter
from fractions import Fraction as Q
from math import prod, isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import profile, pulse, exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_mask_boundary import mask, singleton
from verify_newton_prefix_transfer import grid
from verify_static_power_wave import depth

HERE = Path(__file__).resolve().parent


def clocks(a, b, p, k, start, width):
    # Lift the phase one digit at a time. A successful digit at level
    # j fixes the j-th threshold on every copy of that reduced period.
    period, phase = 1, 0
    out = [width]
    for _ in range(k):
        next_period = period * p
        hits = [h for h in range(phase, next_period, period)
                if pulse(next_period, a*h+b)]
        assert len(hits) == 1
        phase, period = hits[0], next_period
        y = start + period - 1 - phase
        out.append((y+width)//period - y//period)
    return out


def clip(cfg, m, A, r, p, start, width, k, stats, bank=None):
    P, _, G, w = mask(cfg)
    assert all(pulse(l, A) for l in P) and {l for l in P if pulse(l, r)} == {p}
    assert 0 < r <= A and not pulse(p, m)
    h = depth(A, p)
    base = prod([p]*h)
    assert pulse(base, r)
    a, b = A//base, r//base
    counts = clocks(a, b, p, k, start, width)
    exact = [v-u for v, u in zip(counts, counts[1:])] + [counts[-1]]
    square = singleton(cfg, p)
    direct, pay, witnesses = Counter(), Counter(), []
    for t in range(start, start+width):
        u = A*t+r
        x = m*u
        row = grid(x, m*A, m*p)
        assert row == [t+int(r == A), m*(r%A), u//p, 0]
        e = depth(x, p)
        assert e == h+depth(a*t+b, p)
        assert {l for l in P if pulse(m*l, x)} == {p}
        wt = sum(v for s, v in w.items() if pulse(m*prod(s), x))
        assert wt*wt == square
        j = min(e-h, k)
        direct[j] += 1
        pay[j] += wt*wt
        stats['placed_reads'] += 1
        if bank is not None:
            fx = profile(x, bank)
            assert dict(fx)[p] == e
            witnesses.append(dict(x=x, grid=row, mark=m*p, prime_ex=fx,
                                  species=exact_species(fx), depth=e))
    for j in range(k+1):
        assert direct[j] == exact[j] and pay[j] == exact[j]*square
        stats['tier_cells'] += 1
    period = prod([p]*k)
    if width % period == 0 and width:
        assert counts == [width//prod([p]*j) for j in range(k+1)]
        stats['complete_period_windows'] += 1
    assert sum(exact) == width
    stats['clips'] += 1
    stats['empty_clips'] += int(not width)
    stats['huge_origins'] += int(start.bit_length() > 900)
    return dict(pair=m, anchor=A, slot=r, p=p, h=h, start=start, width=width,
                threshold=counts, exact_then_clipped=exact, G=str(G),
                square=str(square), rows=witnesses)


def main():
    counts = Counter()
    cases = []
    for cap in (3, 5, 7, 11, 13):
        P = source_bank(cap)
        W = prod(P)
        cfg = (7, 1, 1, 1, cap)
        for A in (W, 4*W, W*W, W*W*W, prod(range(1, cap+1))):
            for p in P:
                r = prod([p]*depth(A, p))
                for slot in (r, p*r):
                    if slot > A:
                        continue
                    for t, J, k in ((0, 0, 3), (3, p, 1), (1, p*p, 2),
                                    (17, 2*p+3, 4), ((1<<901)+17, 2*p+1, 4)):
                        clip(cfg, 17*19, A, slot, p, t, J, k, counts)
        cases.append(clip(cfg, 17*19, W, 2, 2, 5, 8, 3, counts))
    A, r, m, start = 210, 51, 2773, 749
    N = 20887
    bank = source_bank(isqrt(m*(A*(start+2)+r)))
    sample = clip((7, 1, 1, 1, 8), m, A, r, 3, start, 3, 1, counts, bank)
    assert sample['square'] == str(Q(25, 1681)) and sample['exact_then_clipped'] == [2, 1]
    for s in sample['rows']:
        s['in_original_shell'] = N*N < s['x'] <= N*(N+2)
    assert [s['in_original_shell'] for s in sample['rows']] == [True, False, False]
    # Width one here is a consequence of the actual shell clipping, not a full period.
    left = max(0, (N*N-m*r)//(m*A)+1)
    right = (N*(N+2)-m*r)//(m*A)+1
    assert (left, right) == (749, 750)
    single = clip((7, 1, 1, 1, 8), m, A, r, 3, left, right-left, 3, counts, bank)
    # A separate directed control uses a reduced clock through a large exponent.
    a, b, p, k = 35, 13, 3, 100
    n = prod([p]*k)
    lifted = clocks(a, b, p, k, (1<<1001)+1, n)
    assert lifted == [n//prod([p]*j) for j in range(k+1)]
    counts['deep_clock_levels'] = len(lifted)-1
    out = dict(all_checks_ok=True, native_operator_receipts=counts, anchors=cases,
               profile=sample, clipped=single)
    (HERE/'power_boundary_turnover_receipt.json').write_text(
        json.dumps(out, indent=2, sort_keys=True)+'\n')
    print(counts, sample)


if __name__ == '__main__':
    main()
