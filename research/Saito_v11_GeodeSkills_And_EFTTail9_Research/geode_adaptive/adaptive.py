"""Exact adaptive Geode algebra and recentered quartic root certificates."""
from fractions import Fraction as F
from math import comb, factorial

TAG = 'asymptotic_zero_pnt_proof'


def tri(d):
    t = d * (d + 1) // 2
    return [t * (-1)**k for k in range(d - 1)] + [(-1)**(d - 1) * (t - 1), (-1)**d * d * (d - 1) // 2]


def value(c, r):
    return sum(a * comb(r, j) for j, a in enumerate(c) if j <= r)


def pair_value(pairs, r):
    ans = 1 - r
    for a in pairs:
        ans *= (r - a) * (r - a - 1)
    return ans


def pair_coefficients(pairs):
    d = 2 * len(pairs) + 1
    current = [pair_value(pairs, r) for r in range(d + 1)]
    out = []
    while current:
        out.append(current[0])
        current = [b - a for a, b in zip(current, current[1:])]
    for r in range(2 * d + 7):
        assert value(out, r) == pair_value(pairs, r)
    return out


def power_polynomial(c):
    d = len(c) - 1
    return [a * factorial(d) // factorial(j) for j, a in enumerate(c)]


def evaluate(p, x):
    ans = F(0)
    for a in reversed(p):
        ans = ans * x + a
    return ans


def shift(p, x, order):
    return sum(F(a * comb(j, order)) * x**(j - order)
               for j, a in enumerate(p) if j >= order)


def quartic_step(p, x, bits):
    c0, slope, c2, c3 = (shift(p, x, j) for j in range(4))
    assert slope < 0
    q = -1 / slope
    h0 = c0 * q
    t2 = h0 * c2 * q
    t3 = h0 * h0 * c3 * q
    h = h0 * (1 + t2 * (1 + 2 * t2) + t3)
    exact_next = x + h
    scale = 1 << bits
    snapped = F((exact_next.numerator * scale) // exact_next.denominator, scale)
    assert 0 <= exact_next - snapped < F(1, scale)
    return snapped, dict(evidence_class=TAG, anchor=str(x), snap_bits=bits,
                         next_anchor=str(snapped), residual_at_next=str(evaluate(p, snapped)),
                         snap_error_upper=str(F(1, scale)))


def pincer(p, x):
    scale = 1 << 128
    integer = F((x.numerator + x.denominator // 2) // x.denominator)
    if abs(x - integer) <= F(2, scale) and evaluate(p, integer) == 0:
        lo = hi = integer
    elif evaluate(p, x) == 0:
        lo = hi = x
    else:
        lo, hi = x - F(2, scale), x + F(2, scale)
    left, right = evaluate(p, lo), evaluate(p, hi)
    assert left >= 0 >= right
    assert lo > 0
    return dict(evidence_class=TAG, method='one final exact RationalPincer',
                lower=str(lo), upper=str(hi), left_value=str(left), right_value=str(right),
                sign_check_calls=1)


def negative_exponential(x):
    assert 0 <= x < 32
    term = total = F(1)
    for k in range(1, 257):
        term *= -x / k
        total += term
    low = total + term * (-x) / 257
    assert 0 < low <= total
    return low, total


def root_certificate(c):
    p = power_polynomial(c)
    # Coarse localization is deliberately shallow; it is not the final certificate.
    low, high = F(0), F(1)
    while evaluate(p, high) > 0:
        high += 1
    assert high < 32
    low = high - 1
    for _ in range(8):
        mid = (low + high) / 2
        if evaluate(p, mid) >= 0:
            low = mid
        else:
            high = mid
    x = (low + high) / 2
    steps = []
    for bits in (32, 64, 128):
        x, step = quartic_step(p, x, bits)
        steps.append(step)
    final = pincer(p, x)
    a, b = F(final['lower']), F(final['upper'])
    exp_low = negative_exponential(b)[0]
    exp_high = negative_exponential(a)[1]
    scale = 10**15
    return dict(evidence_class=TAG, integer_power_coefficients=p,
                coarse_bracket=[str(low), str(high)], quartic_steps=steps,
                rational_pincer=final,
                alpha_denominator=scale,
                alpha_numerators=[exp_low.numerator * scale // exp_low.denominator,
                                  -(-exp_high.numerator * scale // exp_high.denominator)],
                unique_positive_root_proof='e^lambda*P(lambda)=G(0)+sum_{r>=1}G(r)*lambda^r/r!; derivative strictly negative because every positive-rank value is nonpositive and some are negative',
                scope='canonical full-bank CRT-density main only; not the actual physical rank law')


def lift(m, d):
    base = tri(d - m)
    raw = [0] * m + [a * comb(m + j, m) for j, a in enumerate(base)]
    t = (d - m) * (d - m + 1) // 2
    content = max(q for q in range(1, t + 1) if all(a % q == 0 for a in raw))
    primitive = [a // content for a in raw]
    for r in range(3 * d + 1):
        expected = 0 if r < m else comb(r, m) * value(base, r - m)
        assert value(raw, r) == expected
    if m == 2:
        assert content == t and value(primitive, m) == 1
    return dict(evidence_class=TAG, m=m, d=d, raw_coefficients=raw,
                coefficient_content=content, primitive_coefficients=primitive,
                primitive_denominator=t // content,
                parity='lower' if (d - m) % 2 else 'upper')


def catalogue():
    schedules = [
        ('tri3', [3], 'standard'), ('adapt3_a4', [4], 'adaptive'),
        ('tri5', [2, 5], 'standard'), ('adapt5', [3, 7], 'adaptive'),
        ('tri7', [2, 4, 7], 'standard'), ('adapt7', [3, 6, 11], 'adaptive'),
        ('tri9', [2, 4, 6, 9], 'standard'), ('adapt9', [3, 6, 10, 14], 'adaptive'),
        ('tri11', [2, 4, 6, 8, 11], 'standard'),
        ('adapt11_a', [3, 6, 10, 15, 20], 'declared degree-eleven candidate'),
        ('adapt11_b', [4, 7, 11, 16, 22], 'declared degree-eleven candidate'),
    ]
    rows = []
    for name, pairs, kind in schedules:
        c = pair_coefficients(pairs)
        d = len(c) - 1
        if kind == 'standard':
            base = tri(d)
            assert all(a * base[0] == b * c[0] for a, b in zip(c, base))
        rows.append(dict(name=name, pairs=pairs, kind=kind, coefficients=c))
    q2 = lift(2, 7)['primitive_coefficients']
    base = pair_coefficients([3, 7])
    max_weight = -value(base, 2)
    assert max_weight == 60
    for numerator in (1, 2, 4):
        weight = max_weight * numerator // 4
        c = base + [0] * (len(q2) - len(base))
        c = [a + weight * b for a, b in zip(c, q2)]
        rows.append(dict(name='adapt5_Q2_' + str(numerator) + '_4', pairs=None,
                         kind='certified Q2 coupling', coefficients=c,
                         coupling_weight=weight, maximum_safe_weight=max_weight))
    old = tri(3) + [0, 0]
    cutter = [0, 0, 1, -3, 6, -10]
    rows.append(dict(name='tri3_old_Q2', pairs=None, kind='inherited comparison polynomial',
                     coefficients=[a + b for a, b in zip(old, cutter)]))
    q3 = lift(3, 10)['primitive_coefficients'] + [0]
    base3 = pair_coefficients([4, 7, 11, 16, 22])
    max_weight3 = -value(base3, 3)
    assert value(q3, 3) == 1 and max_weight3 == 398361600
    for numerator in (1, 4):
        weight = max_weight3 * numerator // 4
        rows.append(dict(name='adapt11_b_Q3_' + str(numerator) + '_4', pairs=None,
                         kind='certified Q3 coupling',
                         coefficients=[a + weight * b for a, b in zip(base3, q3)],
                         coupling_weight=weight, maximum_safe_weight=max_weight3))
    for row in rows:
        c = row['coefficients']
        assert c[0] > 0 and c[-1] < 0
        assert all(value(c, r) <= 0 for r in range(1, 101))
        row.update(evidence_class=TAG, d=len(c) - 1, normalization=c[0],
                   normalized_binomial_coefficients=[str(F(a, c[0])) for a in c],
                   moment_l1=str(F(sum(abs(a) for a in c[1:]), c[0])),
                   rank_defects=[str(F(-value(c, r), c[0])) for r in range(1, 33)],
                   root=root_certificate(c))
    return rows


def derive():
    rows = catalogue()
    lifts = [lift(m, d) for m in range(5) for d in range(m + 2, 14)]
    comparisons = []
    for first in rows:
        better = []
        for second in rows:
            if first is second:
                continue
            a = F(first['root']['rational_pincer']['upper'])
            b = F(second['root']['rational_pincer']['lower'])
            if b >= a and F(second['moment_l1']) <= F(first['moment_l1']):
                better.append(second['name'])
        comparisons.append(dict(name=first['name'], rigorously_dominated_by=better))
    return dict(evidence_class=TAG, polynomials=rows, shift_lifts=lifts,
                root_l1_pareto=comparisons,
                Q3_coupling=dict(evidence_class=TAG,
                    base='adapt5 root schedule [3,7]', target_rank=3,
                    base_defect_at_rank3=0, positive_Q3_lower_cutter_weight_allowed=0,
                    reason='This base vanishes at rank three; an unbalanced positive Q3 lower cutter violates the all-rank minorant there.',
                    other_base_tested='adapt11_b root schedule [4,7,11,16,22]',
                    other_base_maximum_primitive_Q3_weight=398361600, positive_couplings_tested=2),
                entire_fixed_cubic_Q2_family=dict(evidence_class=TAG,
                    parameter_range='0<=b<=1', polynomial='Triangular G3+b*(C(r,2)-3*C(r,3)+6*C(r,4)-10*C(r,5))',
                    canonical_root_upper='2', normalized_moment_l1='7/3+(10/3)*b',
                    proof='The Q2 cutter main equals -2/3 at lambda=2, while the cubic main vanishes there; uniqueness follows from the all-rank minorant. The root-pair [4] cubic has root exactly 2 and moment l1=2.',
                    dominated_in_root_l1_by='adapt3_a4'),
                universal_lift_coefficient_identity='C(r,m)*C(r-m,k)=C(m+k,m)*C(r,m+k)',
                primitive_content_proof='Raw coefficient at j=m equals T; penultimate coefficient is (T-1)*C(d-1,m); last coefficient equals T*C(d,m)-d*C(d-1,m). These identify exactly the common divisors of T and C(d-1,m).',
                rank_pair_sign_proof='Each adjacent integer root pair has nonnegative product on integer ranks, and -(r-1)<=0 for r>=1.',
                growing_degree_scope='No degree-independent positive alpha floor; uniform physical remainder control for a growing degree is not supplied.')
