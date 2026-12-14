#!/usr/bin/env python3
"""Bound the high second-source shadow on the smaller balanced prime pair."""

from collections import Counter
from fractions import Fraction as Q
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_near_source_phase import factorial_ruler
from verify_pivot_density_balance import DENSITY_SCALE, tick
from verify_quintet_physical_debit import log_ratio_bounds
from verify_reciprocal_depth_moment import RESERVE, SCALE, XI, lifted_address, upper_ticks
from verify_reciprocal_hybrid import ROW_FIRST_CUT, SECOND_CUTS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_reciprocal_short_axis_tail import rank_mass_bounds
from verify_reciprocal_signed_credit import improved_levels
from verify_reciprocal_stationary_carry import proth_near
from verify_transferable_peel_capacity import THETA, cutoff


HERE = Path(__file__).resolve().parent


def smaller_pair_bound(start, steps):
    last = min(ROW_FIRST_CUT, 2 - 4 * start)
    width = (last - THETA) / steps
    assert 0 < width
    total = 0
    for i in range(steps):
        a0, a1 = THETA + i * width, THETA + (i + 1) * width
        head = max(a0, start)
        t0, t1 = max(2 * head, 1 - a1), 1 - a0 / 2
        if t0 >= t1:
            continue
        dt = (t1 - t0) / steps
        weight = 8 - 4 * a0 if a1 <= XI else 8
        for j in range(steps):
            lo, hi = t0 + j * dt, t0 + (j + 1) * dt
            room = improved_levels(lo, hi)[0] - a1 - RESERVE
            assert 0 < room < 3 * head
            density = log_ratio_bounds(hi - head, head)[1] / lo
            total += upper_ticks(weight * width * dt * density / (a0 * room))
    return {'start': str(start), 'steps': steps, 'upper_ticks': total}


def axis_controls():
    small = (7, 23, 29, 31, 41)
    assert set(small) <= set(source_bank(small[-1]))
    witnessed = [proth_near(1 << bits) for bits in (74, 375, 380, 384, 387)]
    examples = []
    branches = Counter()
    for labels, witnesses in ((small, []), (tuple(p for p, _ in witnessed), witnessed)):
        q, r, *rest = labels
        x = prod(labels)
        N = isqrt(x)
        assert r > cutoff(N, Q(17, 50)) and q <= cutoff(N, ROW_FIRST_CUT)
        W = 30 if not witnesses else 30030
        selected = {}
        for D, E, j, k, sign in paired_faces(N, labels):
            assert (j, k, sign) == (2, 1, 2)
            B = r * E
            P, C = sorted((D, B))
            assert N < q * P and q * P * P <= x == q * P * C and C <= N
            reads = [lifted_address(W, P, q, 2, y) for y in (x - P, x)]
            assert [pulse(q * P, rec['x']) for rec in reads] == [0, 1]
            assert reads[0]['m_quotient_remainder'][1] == 0 < reads[0]['lifted_face'][1]
            assert reads[1]['lifted_face'] == [C, 0]
            branches['unreflected' if P == D else 'reflected'] += 1
            selected[E] = {'D': D, 'E': E, 'P': P, 'C': C, 'reads': reads}
        expected = {e for e in rest if r * e <= N and prod(p for p in rest if p != e) <= N}
        assert selected.keys() == expected and expected
        examples.append({'x': x, 'N': N, 'W': W, 'ruler': factorial_ruler(N), 'labels': labels,
                         'source_witnesses': witnesses, 'packets': list(selected.values())})
    assert branches['reflected'] and branches['unreflected']
    return examples, dict(branches)


def negative_quintet_model(start, stop, steps):
    lower, upper = rank_mass_bounds()
    width = (stop - start) / steps
    low_ticks = high_ticks = 0
    for i in range(steps):
        a, b = start + i * width, start + (i + 1) * width
        inside, outside = max(3 * b, 1 - a), max(3 * a, 1 - b)
        lower_width, upper_width = (1 - inside) / steps, (1 - outside) / steps
        for j in range(steps):
            t, u = inside + j * lower_width, inside + (j + 1) * lower_width
            low_ticks += int(SCALE * 4 * width * lower_width * lower[3][tick(t / b, False)]
                             / (b * u * (2 - a - t) * DENSITY_SCALE))
            t, u = outside + j * upper_width, outside + (j + 1) * upper_width
            high_ticks += upper_ticks(4 * width * upper_width * upper[3][tick(u / a, True)]
                                      / (a * t * (2 - b - u) * DENSITY_SCALE))
    return {'least_source': [str(start), str(stop)], 'steps': steps,
            'model_shadow_magnitude_ticks': [low_ticks, high_ticks]}


def negative_axis_control():
    labels = (5, 7, 11, 13, 233)
    q, r, e1, e2, p = labels
    assert set(labels) <= set(source_bank(p))
    x = prod(labels)
    N = isqrt(x)
    C = r * e1 * e2
    assert r * r * r < C <= N < q * p and p <= N
    assert tuple(paired_faces(N, labels)) == ((p, e1 * e2, 1, 2, -2),)
    reads = [lifted_address(210, C, q, 2, y) for y in (x - C, x)]
    assert [pulse(q * C, rec['x']) for rec in reads] == [0, 1]
    assert reads[0]['m_quotient_remainder'][1] == 0 < reads[0]['lifted_face'][1]
    assert reads[1]['lifted_face'] == [p, 0]
    return {'N': N, 'W': 210, 'labels': labels, 'axis': C, 'attached_source': q,
            'ruler': factorial_ruler(N), 'reads': reads, 'shadow': -2}


def main():
    cuts = tuple(sorted((*SECOND_CUTS, Q(461, 1000), Q(231, 500), Q(58, 125))))
    panel_bounds = [smaller_pair_bound(cut, 112) for cut in cuts]
    examples, branches = axis_controls()
    negative_model = [negative_quintet_model(start, Q(1, 3), 128) for start in (XI, Q(1, 5))]
    out = {'all_checks_ok': True, 'scale': SCALE, 'upper_bounds': panel_bounds,
           'native_operator_receipts': {'placed_pair_packets': sum(branches.values()),
                                        'ablation_false_hits': sum(branches.values()) + 1, **branches},
           'addressed_controls': examples, 'negative_axis_control': negative_axis_control(),
           'negative_quintet_model': negative_model}
    (HERE / 'reciprocal_hybrid_pair_axis_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps(panel_bounds, sort_keys=True))


if __name__ == '__main__':
    main()
