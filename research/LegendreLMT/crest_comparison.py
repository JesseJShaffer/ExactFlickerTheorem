"""Exact certificates for factorial crests, prefix envelopes and signed block margins."""
import json
from fractions import Fraction as F
from math import lcm, prod

from check_margin import constants, crest, division, factorial_anchor, log_interval, prime_sources, shell


# Multiplying through by the denominator also gives an integer factorial product.
BANKS = {
    30: (1, {1: 1, 2: -1, 3: -1, 5: -1, 30: 1}),
    210: (2, {1: 2, 2: -2, 3: -2, 5: -2, 6: 2, 7: -2, 21: 1, 42: -1,
              105: -1, 210: 1}),
    2310: (48, {1: 48, 2: -48, 3: -48, 5: -48, 6: 48, 7: -48, 10: 48,
                11: -48, 14: 17, 15: -4, 21: 6, 22: 16, 30: -28, 33: 1,
                35: -6, 42: -30, 55: 5, 66: -1, 70: -28, 77: 1, 105: 16,
                110: -18, 154: 12, 165: 9, 210: 8, 231: -3, 330: 2, 385: -3,
                462: 2, 770: 7, 1155: 6, 2310: -7}),
}
PRIMES = (2, 3, 5, 7, 11)
TICKS = 100_000_000


def outward(value, upper=False):
    ticks = value * TICKS
    return F(ticks.__ceil__() if upper else ticks.__floor__(), TICKS)


def factorial_bank(w):
    scale, entries = BANKS[w]
    assert all(w // d * d == w for d in entries)
    assert sum(F(b, d) for d, b in entries.items()) == 0
    heights = [F(sum(b * (j // d) for d, b in entries.items()), scale) for j in range(w)]
    first = next(j for j in range(2, w + 1) if heights[j % w] != heights[j - 1])
    log_weights = {p: F(0) for p in PRIMES}
    for d, b in entries.items():
        remaining = d
        for p in PRIMES:
            while remaining // p * p == remaining:
                log_weights[p] -= F(b, scale * d)
                remaining //= p
        assert remaining == 1
    low = high = F(0)
    for p, coefficient in log_weights.items():
        lower, upper = log_interval(p)
        low += coefficient * (lower if coefficient >= 0 else upper)
        high += coefficient * (upper if coefficient >= 0 else lower)
    assert 0 < low <= high and heights[1] == 1
    return heights, (outward(low), outward(high, True)), first


def binary_crests(w):
    """Every integer divisor bank has a jump depending only on the active prime subset."""
    sources = [p for p in PRIMES if w // p * p == w]
    kinds = [prod(p for p in sources if j // p != (j - 1) // p) for j in range(1, w + 1)]
    visited = 0
    found = []

    def visit(index, height, jumps):
        nonlocal visited
        visited += 1
        while index < w:
            kind = kinds[index]
            if kind not in jumps:
                for next_height in (0, 1):
                    visit(index + 1, next_height, {**jumps, kind: next_height - height})
                return
            height += jumps[kind]
            if height not in (0, 1):
                return
            index += 1
        if height == 0:
            found.append(next(j for j in range(2, w + 1) if jumps[kinds[j - 1]]))

    visit(0, 0, {1: 1})
    assert sorted(found) == [2, 3, 6]
    return dict(first_corrections=sorted(found), search_nodes=visited)


def prefix_envelope(heights, calibration, ell, upper, cutoff):
    """Integrate the permitted prefix cuts in the signed cofactor sum, exactly."""
    deficits = [1 - x for x in heights]
    common = [F(0)] + [deficits[j % len(heights)] for j in range(1, cutoff + 1)]
    lower_weights = common + [min(deficits)]
    upper_weights = common + [max(deficits)]
    levels = sorted({F(0)} | {b / j for b in (ell, upper) for j in range(1, cutoff + 2)})
    low, high = calibration
    for a, b in zip(levels, levels[1:]):
        mid = (a + b) / 2
        first = min(cutoff + 1, ell // mid)
        last = min(cutoff + 1, upper // mid)
        low += (b - a) * min(lower_weights[first:last + 1])
        high += (b - a) * max(upper_weights[first:last + 1])
    return outward(low), outward(high, True)


def certificate(bank, a30, cutoff=420, steps=16):
    heights, (lo, hi), first = bank
    calibration = (outward(lo / a30[1]), outward(hi / a30[0], True))
    ell, upper = F(1), F(6, 5)
    for _ in range(steps):
        low, high = prefix_envelope(heights, calibration, ell, upper, cutoff)
        ell, upper = max(ell, low), min(upper, high)
        assert ell <= upper
    eta = F(constants()['combined_penalty_upper'], 1_000_000)
    def net(c):
        lam = c * c
        difference = ell * lam - upper - (upper * lam - ell) * eta
        return outward((a30[0] if difference >= 0 else a30[1]) * difference / (lam - 1))
    widths = [F(109, 100), F(111, 100), F(116, 100), F(119, 100), F(2)]
    return dict(first_correction=first, first_jump=str(heights[first % len(heights)] - heights[first - 1]),
                crest_range=[str(min(heights)), str(max(heights))],
                prefix_lower_ticks=int(ell * TICKS), prefix_upper_ticks=int(upper * TICKS),
                block_lower_ticks={str(c): int(net(c) * TICKS) for c in widths})


def cancelled_prefix(limit):
    jump = lambda j: crest(j) - crest(j - 1)
    weights = {1: 1}
    for j in range(2, limit + 1):
        coefficient = -sum(b * jump(j // d) for d, b in weights.items() if j // d * d == j)
        if coefficient:
            weights[j] = coefficient
    def phase(j):
        return sum(b * jump(j // d) for d, b in weights.items() if j // d * d == j)
    assert all(phase(j) == int(j == 1) for j in range(1, limit + 1))
    first = next(j for j in range(limit + 1, 30 * lcm(*weights) + 1) if phase(j))
    return dict(weights=weights, period=30 * lcm(*weights), first_correction=first)


def signed_units(n, row, w, bank):
    heights, _, first = bank
    scale = BANKS[w][0]
    numerators = [int(v * scale) for v in heights]
    assert all(F(u, scale) == v for u, v in zip(numerators, heights))
    spread = max(numerators) - min(numerators)
    jump = lambda j: numerators[j % w] - numerators[(j - 1) % w]
    requested = paired = 0
    example = None
    lo, hi = n*n, n*(n+2)
    for p, addresses in row['charged_addresses_by_prime'].items():
        a, _ = division(lo, p, row['anchor'])
        b, _ = division(hi, p, row['anchor'])
        a = min(b, max(first - 1, a))
        negatives = [[p*j, -jump(j)] for j in range(a + 1, b + 1) if jump(j) < 0]
        all_positive = sum(max(0, jump(j)) for j in range(a + 1, b + 1))
        assert all_positive - sum(units for _, units in negatives) == numerators[b % w] - numerators[a % w]
        negative_index = 0
        source_total = source_paired = 0
        for x in addresses:
            q, rem = division(x, p, row['anchor'])
            assert rem == 0 and first <= q and jump(q) == scale
            source_total += scale
            needed = scale
            while needed and negative_index < len(negatives):
                y, available = negatives[negative_index]
                assert x != y and lo < y <= hi
                pay = min(needed, available)
                if example is None:
                    example = dict(source=p, positive=x, negative=y, units=pay)
                negatives[negative_index][1] -= pay
                negative_index += int(negatives[negative_index][1] == 0)
                needed -= pay
                source_paired += pay
        assert source_total - source_paired <= spread
        requested += source_total
        paired += source_paired
    assert requested == (3 * row['F'] + 4 * row['Q']) * scale
    return dict(units_per_incidence=scale, requested=requested, matched=paired,
                unmatched=requested - paired, first_partner=example)


def factorial_check(n, w, bank, sources):
    heights, _, first = bank
    scale, entries = BANKS[w]
    lo, hi = n*n, n*(n+2)
    anchor = factorial_anchor(hi)
    def weighted(value, amount):
        # Integer powers here are repeated weights of an exact positive rational product.
        mass = prod(value for _ in range(abs(amount)))
        return F(mass) if amount >= 0 else F(1, mass)
    direct = F(1)
    for d, power in entries.items():
        start, _ = division(lo, d, anchor)
        end, _ = division(hi, d, anchor)
        direct *= weighted(prod(range(start + 1, end + 1)), power)
    by_source = F(1)
    for p in sources:
        if p > hi:
            break
        v = p
        while v <= hi:
            end, _ = division(hi, v, anchor)
            start, _ = division(lo, v, anchor)
            weight = (heights[end % w] - heights[start % w]) * scale
            if v == p and hi // first < p <= lo:
                assert weight == 0
            assert weight.denominator == 1
            by_source *= weighted(p, weight.numerator)
            v *= p
    assert direct == by_source


def main():
    if not __debug__:
        raise RuntimeError('Receipt generation requires Python assertions.')
    banks = {w: factorial_bank(w) for w in BANKS}
    a30 = banks[30][1]
    rows = {w: certificate(bank, a30) for w, bank in banks.items()}
    assert [row['first_correction'] for row in rows.values()] == [6, 10, 13]
    for w, c in ((30, '29/25'), (210, '111/100'), (2310, '109/100')):
        assert rows[w]['block_lower_ticks'][c] > 0
    sources = prime_sources(14402)
    primes = set(sources)
    examples = {}
    for n in (394, 4000, 14400):
        row = shell(n, sources, primes, include_charged=True)
        examples[n] = {w: signed_units(n, row, w, bank) for w, bank in banks.items()}
    test_shells = (25, 26, 51, 100)
    for n in test_shells:
        for w, bank in banks.items():
            factorial_check(n, w, bank, sources)
    native = dict(verified_Flicker_crest_slots=sum(len(b[0]) for b in banks.values()),
                  physical_FTDM_factorial_product_identities=len(test_shells)*len(banks),
                  physical_signed_bank_shell_pairs=sum(len(v) for v in examples.values()))
    print(json.dumps(dict(all_checks_ok=True, native_operator_receipts=native,
                          tick_denominator=TICKS, cofactor_cutoff=420, envelope_steps=16,
                          binary_integral_divisor_crests={w: binary_crests(w) for w in banks},
                          rational_factorial_crests=rows,
                          physical_signed_matches=examples, full_factorial_checks_each_bank=test_shells,
                          exact_cancelled_prefixes={j: cancelled_prefix(j) for j in (6, 9, 12, 30)}),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
