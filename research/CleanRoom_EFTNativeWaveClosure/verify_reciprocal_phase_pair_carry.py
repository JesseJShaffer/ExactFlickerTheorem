#!/usr/bin/env python3
"""Evaluate exponent-pair carry reserves on the same Flicker quotient grid."""

from fractions import Fraction as Q
from functools import lru_cache
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_near_source_phase import factorial_ruler
from verify_pivot_density_balance import modular_power
from verify_reciprocal_depth_moment import RESERVE, lifted_address, next_width
from verify_reciprocal_short_axis_tail import directed_debit, lower_credit
from verify_reciprocal_source_crossing import low_source_debit
from verify_reciprocal_stationary_carry import level_range, proth_near
from verify_smoothed_shadow_pairing import log_ratio


HERE = Path(__file__).resolve().parent
PAIR_WORDS = (
    'BABAABAAB', 'BABABABAAAB', 'BABABABAAB', 'BABABAAB', 'BABABAABAAB',
    'BAABAAABAAB', 'BAABAABAAB', 'BAABABABAAB', 'BAABABAAB',
    'BAAABAABAAB', 'BAAABABAAB', 'BAAAABAAAB', 'BAAAABABAAB', 'BAAAAABAAB',
)
R = Q(1, 1000)
PROMOTED_AXIS_LO = Q(9, 10)
SIGNED_HEAD = Q(1, 10)
POSITIVE_CEILING = Q(13, 100)


def phase_pair(word):
    k, l = Q(0), Q(1)
    for step in reversed(word):
        if step == 'A':
            k, l = k / (2 * k + 2), Q(1, 2) + l / (2 * k + 2)
        else:
            assert step == 'B'
            k, l = l - Q(1, 2), k + Q(1, 2)
        assert 0 <= k <= Q(1, 2) <= l <= 1 and k + l <= 1
    assert k < l
    return k, l


PAIRS = {word: phase_pair(word) for word in PAIR_WORDS}
LINES = {word: (1 - R - (Q(1, 2) + l) / (2 * (l - k)),
                (1 / (l - k) - 1) / 2)
         for word, (k, l) in PAIRS.items()}


def attached_level(a, line):
    intercept, slope = line
    return intercept + slope * a


@lru_cache(maxsize=None)
def pair_level_range(a0, a1):
    old_lo, old_hi = level_range(a0, a1)
    if PROMOTED_AXIS_LO < a0:
        old_lo = max(old_lo, *(attached_level(a0, line) for line in LINES.values()))
    if PROMOTED_AXIS_LO < a1:
        old_hi = max(old_hi, *(attached_level(a1, line) for line in LINES.values()))
    return old_lo, old_hi


def reserve_checks():
    records = []
    for word, (k, l) in PAIRS.items():
        line = LINES[word]
        for a in (PROMOTED_AXIS_LO, *map(Q, ('47/50', '19/20', '49/50', '997/1000', '1'))):
            b = attached_level(a, line)
            phi = 2 - a - 2 * b
            assert phi > 0
            principal = Q(1, 2) + l - a - (l - k) * phi
            assert principal == -2 * R * (l - k) < 0
        assert line[1] >= 0
        records.append({'word': word, 'k': str(k), 'l': str(l), 'slope': str(line[1]),
                        'reserve': str(2 * R * (l - k))})
    return records


def promoted_short_axis():
    sizes = (431, 509, 101, 68, 69, 67, 755)
    certified = [proth_near((1 << bits) + (1 << (bits - 8))) for bits in sizes]
    labels = tuple(p for p, _ in certified)
    assert len(set(labels)) == len(labels)
    p1, p2, r, b1, b2, b3, u = labels
    P, B = p1 * p2, b1 * b2 * b3
    A = r * B
    x = P * A * u
    N = isqrt(x)
    W, next_prime = next_width(N)
    assert r < min(p1, p2, u) and max(b1, b2, b3) < r
    assert N * N < x <= N * (N + 2) and P <= N < P * A
    for p, (lead, step, base) in certified:
        assert lead % 2 == 1 and lead < (1 << step) and p == lead * (1 << step) + 1
        assert modular_power(base, (p - 1) // 2, p) == p - 1
        assert pulse(p, x) and not pulse(p * p, x)
    assert pulse(P * A, x) and not pulse(P * A, x - 1)
    endpoints = [lifted_address(W, P, r, B, y) for y in (x - 1, x)]
    assert endpoints[0]['lifted_mask'][1] == P * A - 1
    assert endpoints[0]['lifted_face'][1] != endpoints[0]['lifted_mask'][1]
    assert endpoints[1]['lifted_mask'] == [u, 0]

    rung, factorial, rem = factorial_ruler(N)
    nl0, nl1 = log_ratio(factorial, 1)
    nr0, nr1 = log_ratio(N, factorial)
    den0, den1 = nl0 + nr0, nl1 + nr1
    p0, p1 = log_ratio(P, 1)
    a0, a1 = Q(p0, den1), Q(p1, den0)
    b0, b1 = log_ratio(A, 1)
    short_lo, short_hi = Q(b0, den1), Q(b1, den0)
    old_hi = level_range(a0, a1)[1]
    word = max(LINES, key=lambda name: attached_level(a0, LINES[name]))
    improved = attached_level(a0, LINES[word])
    assert old_hi < short_lo <= short_hi < improved - RESERVE
    return {'N': N, 'W': W, 'next_prime': next_prime, 'factorial_ruler': [rung, factorial, rem],
            'v_axis': P, 'source': r, 'mask_divisor': B, 'quotient': u, 'prime_witnesses': certified,
            'endpoints': endpoints, 'axis_range': [str(a0), str(a1)],
            'attached_range': [str(short_lo), str(short_hi)], 'pair_word': word,
            'former_level_upper': str(old_hi), 'new_level_lower': str(improved)}


def main():
    previous = json.loads((HERE / 'reciprocal_short_axis_tail_receipt.json').read_text())
    base = previous['directed']
    initial = base['initial_loss_allowance_ticks']
    low = base['low_source_upper_ticks']
    tail = directed_debit(5, 48, levels=pair_level_range)
    credit = lower_credit(Q(3, 25), 60, levels=pair_level_range)
    third = directed_debit(3, 48, SIGNED_HEAD, levels=pair_level_range)
    assert tail['upper_ticks'] <= base['tail_debit'][0]['upper_ticks']
    assert credit['lower_ticks'] >= base['credit']['lower_ticks']
    assert third['upper_ticks'] <= base['depth_three_debit']['upper_ticks']
    ordinary = initial - low - tail['upper_ticks'] + credit['lower_ticks']
    shadow_through_signed_head = low_source_debit(SIGNED_HEAD)
    local_tail = directed_debit(5, 60, source_start=SIGNED_HEAD, levels=pair_level_range)
    local_credit = lower_credit(POSITIVE_CEILING, 80, source_start=SIGNED_HEAD, levels=pair_level_range)
    signed = (initial - shadow_through_signed_head['combined_upper_ticks']
              - local_tail['upper_ticks'] + local_credit['lower_ticks'])
    singleton = base['singleton_upper_ticks']
    schedule = {'bank_even_cofactors': ordinary, 'also_pay_depth_three_band': ordinary - third['upper_ticks'],
                'also_pay_singleton_band': ordinary - third['upper_ticks'] - singleton,
                'whole_signed_head': signed, 'whole_signed_head_and_singleton_band': signed - singleton}
    assert all(value > 0 for value in schedule.values())

    control = promoted_short_axis()
    receipt = {'all_checks_ok': True, 'native_operator_receipts': {'placed_proth_controls': 1,
               'lifted_endpoint_reads': 2, 'phase_off_differences': 1},
               'scale': previous['scale'], 'pair_reserves': reserve_checks(),
               'tail_debit': tail, 'positive_credit': credit, 'depth_three_debit': third,
               'whole_signed_head': {'upper': shadow_through_signed_head, 'remaining_tail': local_tail,
                                     'remaining_credit': local_credit, 'credit_cap': str(POSITIVE_CEILING)},
               'loss_allowances': schedule, 'promoted_control': control}
    output = HERE / 'reciprocal_phase_pair_carry_receipt.json'
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'loss_allowances': schedule, 'control_bit_length': control['N'].bit_length(),
                      'new_level_pair': control['pair_word']}, sort_keys=True))


if __name__ == '__main__':
    main()
