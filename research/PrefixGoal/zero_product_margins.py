"""Check reciprocal Jensen root spacing and critical signs from physical moment intervals."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, comb, factorial, floor
import json
from pathlib import Path

from sympy import Poly, Rational, Symbol

from critical_windows import polynomial_range

HERE = Path(__file__).resolve().parent
T = Symbol("t")


def brackets(boxes):
    """Propose centers from the midpoints and certify both ends against every coefficient."""
    midpoint = Poly.from_list([a+b for a, b in boxes], T)
    degree = len(boxes)-1
    roots = midpoint.intervals(eps=Rational(1, 2**100))
    assert len(roots) == degree
    intervals = []
    for j, ((a, b), multiplicity) in enumerate(roots):
        assert multiplicity == 1
        center = Q(round(Q((a+b)/2)*2**96), 2**96)
        left_sign = (-1)**(degree-j)
        for bits in range(92, 4, -1):
            radius = Q(1, 2**bits)
            lo, hi = center-radius, center+radius
            left = polynomial_range(boxes, (lo, lo))
            right = polynomial_range(boxes, (hi, hi))
            if min(left_sign*y for y in left) > 0 and max(left_sign*y for y in right) < 0:
                break
        else:
            raise ValueError("No certified sign bracket")
        assert hi < 0 and (not intervals or intervals[-1][1] < lo)
        intervals.append((lo, hi))
    return intervals


def floor_log2(x):
    assert x > 0
    k = x.numerator.bit_length()-x.denominator.bit_length()
    return k if Q(2)**k <= x else k-1


def check_row(boxes, degree, shift, positive_roots):
    # Rolle on the physical generating function gives at least d-1 factors of its n-th derivative.
    assert positive_roots >= degree+shift-1
    mesh_bound = 1 / (Q(401, 2)**2 * (2*degree+1)**(degree-2))
    critical_bound = (mesh_bound/degree)**degree
    def polynomial(d):
        return [(comb(d, k)*a, comb(d, k)*b) for k, (a, b) in enumerate(boxes[shift:shift+d+1])]
    row = polynomial(degree)
    roots = brackets(row)
    critical = brackets(polynomial(degree-1))
    mesh = min(y[0]-x[1] for x, y in zip(roots, roots[1:]))
    margins = []
    for j, (lo, hi) in enumerate(critical):
        assert roots[j][1] < lo < hi < roots[j+1][0]
        area = polynomial_range(row, (lo, hi))
        sign = (-1)**(degree-1-j)
        margins.append(min(sign*x for x in area)/row[0][1])
    margin = min(margins)
    assert mesh >= mesh_bound and margin >= critical_bound
    return [degree, shift, (mesh*10**12).__floor__(), floor_log2(margin),
            floor_log2(critical_bound)]


def packet_checks():
    """Finite polynomial controls include exact multiple roots before restoration."""
    cases = 0
    for d in (3, 5, 8):
        for factors in ([Q(1)]*(d-1), [Q(j, 7) for j in range(1, d)],
                        [Q(1, j*j) for j in range(d-1, 0, -1)]):
            p = Poly(T**d, T)
            for c in factors:
                p = p + c*p.diff()
            def gaps(poly):
                intervals = poly.intervals(eps=Rational(1, 2**72))
                assert len(intervals) == d and all(m == 1 for _, m in intervals)
                return (min(y[0][0]-x[0][1] for x, y in zip(intervals, intervals[1:])),
                        min(y[0][1]-x[0][0] for x, y in zip(intervals, intervals[1:])))
            before = gaps(p)
            assert before[0] >= min(factors)/(2*d+1)**(d-2)
            for c in [Q(1, 7), Q(2), Q(5, 9)]:
                p = p + c*p.diff()
                after = gaps(p)
                assert before[1] < after[0]
                before = after
                cases += 1
    return cases


def eta_cutoffs(p, boxes, rows):
    """Bound the join length that preserves every critical sign of each physical row."""
    from uniform_jensen_disks import HIGH_SCALE

    strip_constant = 4 * max(1, Q(p, 2)) * (Q(16, p) + Q(16, p)**2/6)
    cutoffs = []
    for degree, shift, _, sign_bits, _ in rows:
        lower = Q(boxes[shift][0], HIGH_SCALE)
        radius = degree * Q(boxes[shift + 1][1], boxes[shift][0])
        debit = strip_constant * factorial(shift + degree) * (1 + radius)**degree
        allowance = lower * Q(2)**sign_bits
        bits = max(1, 1 + floor_log2(debit/allowance))
        cutoff = max(0, ceil(Q(6 * bits**2, 9 * p)) - 1)
        assert 9*p*(cutoff + 1) >= 6*bits**2
        assert debit * Q(2)**(-bits) < allowance
        cutoffs.append([degree, shift, bits, cutoff])
    return cutoffs


def radial_excess(q, height, k, log_conductor_upper):
    """One-sided upper error over the radial main term using k arithmetic samples."""
    # The inner disk count uses the elementary estimate for F(2k²)/F(0).
    assert k >= 3 and height >= 2*k
    lo_radius_ratio = Q(k*k, height*height)**k
    inner = 10*(k+2)**2 * lo_radius_ratio/(k*(1-lo_radius_ratio))
    halfstep_squared = (Q(22, 7)/(2*k))**2
    midpoint = Q(height, 3)*halfstep_squared*(
        max(0, log_conductor_upper-1)/(6-halfstep_squared) + Q(1, 2))
    b = Q(3 if q == 4 else 1, 4)
    u = Q(height, 2)
    t = b/u
    gamma = Q(1, 3*height) + abs(b-Q(1, 2))*t + (u+abs(b-Q(1, 2)))*t*t/(2*(1-t))
    pole = Q(q == 1, 4*height**2-1)
    sigma = floor(Q(1, 2) + Q(3*height, 2*k))
    euler = Q(1, 2**sigma)*(1+Q(2, sigma-1))
    return inner + midpoint + gamma + pole + euler


def radial_sum_checks(moments, counts):
    """Bracket the clipped log mass and the gamma main term independently."""
    from signed_lobe_packet import B, pibox
    from tilted_zero_count import UNIT, logq, theta_grid, wave_sum
    from uniform_jensen_disks import HIGH_SCALE

    pi = [Q(v, B) for v in pibox()]
    def ln(x):
        return [Q(v, UNIT) for v in logq(x)]
    def scale(c, box):
        return sorted(c*x for x in box)
    def plus(*boxes):
        return [sum(b[i] for b in boxes) for i in range(2)]
    def neg(box):
        return [-box[1], -box[0]]
    def micros(box):
        return [floor(10**6*box[0]), ceil(10**6*box[1])]
    data = {}
    for q, grid in theta_grid().items():
        tag = {1:'xi', 4:'chi4', 12:'chi12'}[q]
        # Interleaved half-frequency evaluation has the same original theta weights.
        samples = [0]*(2*len(grid)-1)
        samples[::2] = grid
        def sign(t):
            value = wave_sum(t/2, samples)
            return (value > B >> 285) - (value < -(B >> 285))
        roots = []
        old_t, old_sign = Q(0), 1
        for j in range(1, 1605):
            t = Q(j, 8)
            now = sign(t)
            if now == 0:
                continue
            if now != old_sign:
                lo, hi = old_t, t
                while hi-lo > Q(1, 8192):
                    mid = (lo+hi)/2
                    side = sign(mid)
                    if side == 0:
                        break
                    if side == old_sign:
                        lo = mid
                    else:
                        hi = mid
                roots.append((lo, hi))
            old_t, old_sign = t, now
        assert len(roots) == counts[tag]['positive_simple']
        b = Q(1, 4) + Q(q == 4, 2)
        pole = int(q == 1)
        phase = b - Q(1, 2) + 2*pole
        f0 = [Q(v, HIGH_SCALE) for v in moments[tag][0]]
        const = plus(scale(b, [ln(q/pi[1])[0], ln(q/pi[0])[1]]),
                     scale(Q(1, 2), [ln(2*pi[0])[0], ln(2*pi[1])[1]]),
                     scale(Q(1, 2)-b-pole, ln(2)), neg([ln(f0[0])[0], ln(f0[1])[1]]))
        charts = []
        for T0 in (24, 48, 96, 144, 192):
            assert all(hi <= T0 or lo >= T0 for lo, hi in roots)
            used = [(lo, hi) for lo, hi in roots if hi <= T0]
            mass = [2*sum(ln(T0/v)[i] for v in limits)
                    for i, limits in enumerate(([h for _, h in used], [l for l, _ in used]))]
            logterm = [ln(q*T0/(2*pi[1]))[0]-2, ln(q*T0/(2*pi[0]))[1]-2]
            products = [T0*x/y for x in logterm for y in pi]
            predicted = plus([min(products), max(products)], scale(phase, ln(T0)), const)
            diff = plus(mass, neg(predicted))
            k = T0//4
            excess = radial_excess(q, T0, k, logterm[1]+2)
            residual = excess-diff[0]
            assert 0 < residual < 1
            # Every omitted square-zero pair with |rho| <= S² costs >= 4(1-S/T).
            S = ceil(T0*(1-residual/4))-1
            assert residual < 4*(1-Q(S,T0))
            charts.append([T0, len(used), micros(mass), micros(diff),
                           ceil(residual*10**6), S])
        data[tag] = charts
    return data


def triangle_budget(tag, boxes, chart):
    """One certificate covers all d+n <= D using the physical zero count and pair exclusion."""
    from uniform_jensen_disks import HIGH_SCALE

    height, available, _, _, _, exclusion = chart
    degree_cap = available + 1
    assert exclusion-degree_cap-2 > 0
    assert (exclusion-degree_cap-2)**2 >= degree_cap
    f0 = Q(boxes[0][0], HIGH_SCALE)
    first_ratio = Q(boxes[1][1], boxes[0][0])
    d = degree_cap
    inverse_height = (d * height**2 * (2*d + 1)**(d-2))**d
    out = dict(degree_plus_shift=d, inverse_normalized_margin_bits=inverse_height.bit_length())
    if tag != 'xi':
        p = 3 if tag == 'chi4' else 1
        constant = 4 * max(1, Q(p, 2)) * (Q(16, p) + Q(16, p)**2 / 6)
        debit = constant * factorial(d) * (1 + d*first_ratio)**d
        allowance = f0 / (height**(2*d) * inverse_height)
        bits = 1 + floor_log2(debit/allowance)
        cutoff = ceil(Q(6*bits**2, 9*p))-1
        assert debit*Q(2)**(-bits) < allowance and 9*p*(cutoff+1) >= 6*bits**2
        out.update(eta_bits=bits, eta_join_from=cutoff)
    return out


def radial_saving_receipt():
    """Evaluate the logarithmic exclusion test from the published rounded upper debits."""
    from tilted_zero_count import UNIT, logq

    source = (HERE/'zero_product_margins.json').read_bytes()
    rows = {}
    for tag, charts in json.loads(source)['radial'].items():
        values = []
        for height, _, _, _, upper_micros, linear in charts:
            upper = Q(upper_micros, 10**6)
            assert 0 < linear < height and upper < 4*(1-Q(linear, height))
            passed, failed = linear, height
            while failed - passed > 1:
                middle = (passed + failed) // 2
                lo, hi = logq(Q(height, middle))
                if upper < Q(4*lo, UNIT):
                    passed = middle
                elif Q(4*hi, UNIT) <= upper:
                    failed = middle
                else:
                    raise ArithmeticError("Log interval straddles the upper debit")
            lower_saving = Q(4*logq(height)[0], UNIT) - upper
            assert upper < Q(4*logq(Q(height, passed))[0], UNIT)
            assert Q(4*logq(Q(height, failed))[1], UNIT) <= upper
            values.append([height, linear, passed, floor(10**6*lower_saving)])
        rows[tag] = values
    return dict(input_sha256=sha256(source).hexdigest(),
                columns=['height', 'linear_inner_height', 'log_inner_height', 'saving_lower_millionths'],
                rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radial-saving', action='store_true', help='recheck the rounded radial debits')
    if parser.parse_args().radial_saving:
        print(json.dumps(radial_saving_receipt(), sort_keys=True, separators=(',', ':')))
        return
    moments = (HERE/'disk_moments48.json').read_bytes()
    census = (HERE/'dilation_distance.json').read_bytes()
    counts = json.loads(census)['local_census']
    physical = json.loads(moments)
    rows = {}
    for tag, boxes in physical.items():
        rows[tag] = [check_row(boxes, d, n, counts[tag]['positive_simple'])
                     for d in (5, 8, 13) for n in (0, 1, 7)]
    joins = {tag: eta_cutoffs(p, physical[tag], rows[tag])
             for tag, p in [('chi12', 1), ('chi4', 3)]}
    radial = radial_sum_checks(physical, counts)
    triangles = {tag: triangle_budget(tag, physical[tag], charts[-1]) for tag, charts in radial.items()}
    result = dict(input_sha256=[sha256(moments).hexdigest(), sha256(census).hexdigest()],
                  columns=['degree', 'shift', 'mesh_lower_e12', 'critical_ratio_lower_log2',
                           'theorem_ratio_lower_floor_log2'], rows=rows,
                  rational_mesh_increases=packet_checks(), eta_whole_rows=joins,
                  radial=radial, native_triangles=triangles)
    print(json.dumps(result, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
