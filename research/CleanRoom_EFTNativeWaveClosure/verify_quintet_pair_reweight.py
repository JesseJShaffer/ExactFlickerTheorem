#!/usr/bin/env python3
"""Directed Euler coefficients, five-label cover and prime-mark controls."""
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_pivot_density_balance import THETA, modular_power
from verify_quintet_physical_debit import log_ratio_bounds
from verify_prime_source_phase import SCALE
from verify_reciprocal_signed_credit import improved_levels
from verify_reciprocal_stationary_carry import proth_near
from verify_vaughan_factor_axes import cutoff, logarithms
from verify_vaughan_type_two_carry import power_le

HERE = Path(__file__).resolve().parent
INNER = SCALE * SCALE
SLOPE = (23, 12, 6, 23)


def up(a, b):
    assert b > 0
    return -(-a // b)


def ten_pair(d, b, coeffs):
    """b is the least source cutoff in thousandths of log base N."""
    offset, decay, low, high = coeffs
    assert 0 <= low <= high and decay >= 0
    h = 400 - b
    assert 0 < h <= 50
    values = [min(high*d, max(low*d, offset*d-i*decay)) for i in range(-d, 4*d+2)]
    total = count = 0
    for i in range(-d, 4*d):
        # Rectangular cover of the ordered triangle. Diagonal cells have half area.
        for j in range(i, 3*d-i+1):
            n, m = i + 4*j, j + 4*i
            num = 100*d*d - n*values[d+i+(n >= 0)] - m*values[d+j+(m >= 0)]
            if num <= 0:
                continue
            room = 1588*d - 3*h*(i+j+2)
            den = 500*d*(400*d+h*i)*(400*d+h*j)*room
            total += up((1 if i == j else 2)*6*num*h*h*4000*INNER, den)
            count += 1
    return {'panels_per_unit': d, 'least_milli': b, 'g_hundredths': coeffs,
            'charged_boxes': count, 'upper_ticks': up(total, SCALE)}


def second_hinge(steps, start=Q(12, 25)):
    """Left-endpoint pivot relaxation, six-pair hinge, outward upper integral."""
    first, last = THETA, 2 - 4*start
    assert first < last <= Q(2, 25)
    width = (last - first)/steps
    total, original = 0, 0
    for i in range(steps):
        a0 = first + i*width
        a1 = a0 + width
        target = 1 - a0/2
        cutoff_sum = 2*start + 3*(target-2*start)/2
        dt = (cutoff_sum - 2*start)/steps
        for j in range(steps):
            lo = 2*start + j*dt
            hi = lo + dt
            charge = (cutoff_sum-lo)/(cutoff_sum-target)
            room = improved_levels(lo, hi)[0] - a1 - Q(1, 1000)
            base = Q(997, 1000) - 3*hi/4 - a1
            assert 0 < base <= room < 2*start and hi < Q(999, 1000)
            density = log_ratio_bounds(hi-start, start)[1]/lo
            tick = (4-2*a0)*charge*density*dt*width*INNER/a0
            total -= (-tick) // room
            original -= (-tick) // base
    return {'steps': steps, 'second': str(start), 'wider_ticks': up(total, SCALE),
            'triangular_ticks': up(original, SCALE)}


def singleton_box():
    """A disjoint prime box. B in (.90,.93], K above index 1.005."""
    box = [(105, 150), (210, 220), (290, 300), (400, 410)]
    assert sum(lo for lo, _ in box) > 1002 and sum(hi for _, hi in box[1:]) <= 934
    assert 930 + 25 + 40 <= 999 and 150 + 70 + 75 <= 297
    bank = prod(log_ratio_bounds(Q(hi), Q(lo))[0] for lo, hi in box)
    l2 = log_ratio_bounds(Q(2), Q(1))[0]
    # Integral of log(.04/t) dt/t, t in (.02,.025].
    sing = (l2*l2 - log_ratio_bounds(Q(8), Q(5))[1]*log_ratio_bounds(Q(8), Q(5))[1])/2
    lower = bank*Q(20, 1000)*2*l2*sing/Q(75, 1000)
    assert lower > 0
    return {'prime_milli_intervals': box, 'bank_lower_ticks': int(bank*SCALE),
            'log_gap_integral_lower_ticks': int(sing*SCALE),
            'weighted_lower_ticks': int(lower*SCALE)}


def proth_labels(bits):
    out = []
    for n in bits:
        p, certificate = proth_near(1 << n)
        k, shift, base = certificate
        assert 0 < k < (1 << shift) and k % 2 and (k << shift)+1 == p
        assert modular_power(base, (p-1)//2, p) == p-1
        out.append((p, certificate))
    return out


def charge_profile(y):
    def g(a):
        return min(23, max(6, 23-12*a))/Q(100)
    assert sum(y) < 0
    linear = [1-g(a)*(a+4*b)-g(b)*(b+4*a) for a, b in combinations(y, 2)]
    assert sum(linear) == 10-4*sum(y)*sum(map(g, y))
    clipped = sum(max(0, u) for u in linear)
    assert clipped >= 10
    return {'charge_lower_ticks': int(clipped*SCALE),
            'positive_pairs': sum(u > 0 for u in linear)}


def certified_controls():
    results = []
    for bits in ((382, 383, 385, 386, 464), (398, 399, 400, 401, 402),
                 (120, 215, 295, 405, 60, 22, 34, 849), (60, 481, 483, 484, 492)):
        records = proth_labels(bits)
        labels = [p for p, _ in records]
        x = prod(labels)
        N = isqrt(x)
        assert N*N < x <= N*(N+2)
        W = 510510
        wave, slot = divmod(x, W)
        ruler, exp = logarithms(N+1)
        for p in labels:
            assert pulse(p, x) and (x % (p*p)) and x == p*(x//p) == wave*W+slot
        out = {'N': N, 'sources_and_proth': records, 'ruler_at_successor': ruler,
               'W': W, 'grid': [wave, slot, x//labels[0], x % labels[0]]}
        if len(labels) == 8:
            q, r, a, b, c, p, s, v = labels
            B = r*a*b
            A = cutoff(N, Q(1, 25))
            assert cutoff(N, Q(1, 50)) < p <= cutoff(N, Q(1, 40))
            assert p < s <= A < p*s and v > A
            assert cutoff(N, Q(1, 20)) < c <= cutoff(N, Q(7, 100))
            assert power_le(N, B*p*s, Q(999, 1000)) and power_le(N, q*c, Q(220, 1000))
            assert not power_le(N, q*B, Q(501, 500))
            assert all(lo < n <= hi for n, (lo, hi) in zip(bits[:4], singleton_box()['prime_milli_intervals']))
            assert all(not power_le(N,t,Q(lo,1000)) and power_le(N,t,Q(hi,1000))
                       for t, (lo, hi) in zip(labels, singleton_box()['prime_milli_intervals']))
            out['owner_singleton_score'] = sum((-1 if j % 2 else 1) for j in range(4)
                                                for group in combinations([p,s,v], j) if prod(group) > A)
            assert out['owner_singleton_score'] == 1
            out['owner_and_mask_support'] = [B*p*s, q*c, A]
        elif bits[0] == 60:
            assert labels[0] > cutoff(N, THETA) and labels[1] > cutoff(N, Q(12,25))
            target = 1-THETA/2
            cap = 3*target/2-Q(12,25)
            values = [exp(p)[0] for p in labels[1:]]
            assert sum(values) < 2*target
            charge = sum(max(0, cap-i-j) for i,j in combinations(values, 2))/(cap-target)
            assert charge >= 6
            out['six_charge_lower_ticks'] = int(charge*SCALE)
        else:
            assert min(labels) > cutoff(N, Q(19,50))
            assert all(a*b <= N for a,b in combinations(labels, 2))
            out.update(charge_profile([50*exp(p)[0]-20 for p in labels]))
        results.append(out)
    return results


def main():
    controls = certified_controls()
    table = [ten_pair(256, 380, g) for g in ((0,0,0,0), (20,0,20,20), SLOPE)]
    table += [ten_pair(512, b, SLOPE) for b in (350, 360, 380, 390)]
    table.append(ten_pair(1024, 380, SLOPE))
    second = second_hinge(160)
    def load_prior(name):
        data = json.loads((HERE/(name+'_receipt.json')).read_text())
        assert data['all_checks_ok']
        return data
    base = load_prior('high_pivot_short_reciprocal')['bounds']
    older = load_prior('reciprocal_hybrid')
    second_old = load_prior('reciprocal_hybrid_pair_axis')
    assert base['scale'] == older['scale'] == second_old['scale'] == SCALE
    route, = [r for r in base['short_read_routes'] if r['cut'] == '2/25']
    qrow, = [r for r in older['positive_least_source_bounds'] if r['start'] == '19/50']
    rrow, = [r for r in second_old['upper_bounds'] if r['start'] == '12/25']
    prior = [route['short_read_lower_ticks']-route['reciprocal_loss_allowance_ticks'],
             qrow['upper_ticks'], rrow['upper_ticks']]
    least = min([prior[1]] + [u['upper_ticks'] for u in table if u['least_milli'] == 380])
    late = min(prior[2], second['wider_ticks'], second['triangular_ticks'])
    assert least < prior[1]
    native = {'VaughanPrefixTransfer.vaughan_above_square_exact': controls[2]['owner_singleton_score'],
              'QuintetPairReweight.ten_pair_charge_cover': sum(c['positive_pairs'] for c in controls[:2]),
              'QuintetPairReweight.four_label_hinge_cover': controls[3]['six_charge_lower_ticks'],
              'powered_proth_control_count': len(controls)}
    out = {'scale': SCALE, 'directed_ten': table, 'second_hinge': second,
           'earlier_debits_ticks': prior, 'whole_band_min_ticks': [prior[0], least, late],
           'sufficient_debit_ticks': prior[0]+least+late,
           'alternative_singleton_lower': singleton_box(),
           'native_operator_receipts': native, 'physical_controls': controls, 'all_checks_ok': True}
    (HERE/'quintet_pair_reweight_receipt.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
    print(table, second, prior[0]+least+late, singleton_box())


if __name__ == '__main__':
    main()
