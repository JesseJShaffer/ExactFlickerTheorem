"""Replay the physical shell ledger and certify the rational block constants."""
import json
from fractions import Fraction as F
from itertools import combinations, repeat
from math import isqrt, prod
from pathlib import Path


def prime_sources(bound):
    def clears(n, earlier):
        for p in earlier:
            if p * p > n:
                break
            if n // p != (n - 1) // p:
                return False
        return True
    sources = []
    for n in range(2, bound + 1):
        if clears(n, sources):
            sources.append(n)
    return sources


def factorial_anchor(upper):
    rung, anchor = 1, 1
    while anchor * (rung + 1) <= upper:
        rung += 1
        anchor *= rung
    return anchor


def division(address, divisor, anchor):
    wave, slot = divmod(address, anchor)
    base, drift = divmod(anchor, divisor)
    carry, rem = divmod(wave * drift + slot, divisor)
    cofactor = wave * base + carry
    assert wave * anchor + slot == cofactor * divisor + rem
    return cofactor, rem


def triangular(n):
    return n * (n + 1) // 2


def crest(t):
    return t - t // 2 - t // 3 - t // 5 + t // 30


def row_profile(address, marks, cutoff):
    remainder = address
    for p, depth in marks:
        for _ in range(depth):
            remainder, residue = divmod(remainder, p)
            assert residue == 0
    full = marks
    if remainder > 1:
        # All sources through cutoff were read. Two further factors exceed the shell.
        assert remainder > cutoff and address < (cutoff + 1) * (cutoff + 1)
        full = marks + [(remainder, 1)]
    slots = []
    for p, depth in full:
        cube = min(depth % 2, depth // 2)
        linear, square = depth % 2 - cube, depth // 2 - cube
        assert linear + 2 * square + 3 * cube == depth
        slots.append((p, depth, linear, square, cube))
    return slots


def cardano_key(triple):
    p, q, r = triple
    total, pairs, product = p + q + r, p*q + p*r + q*r, p*q*r
    second = total * total - 3 * pairs
    third = 2 * total * total * total - 9 * total * pairs + 27 * product
    for source in triple:
        root = 3 * source - total
        assert root * root * root - 3 * second * root == third
    return total, second, third


def source_cutoff(n):
    rung, base = 1, 1
    while base * (rung + 1) <= n:
        rung += 1
        base *= rung
    h = 1 + isqrt(rung)
    return rung, h, n // h


def signed_charge_pairs(n, lo, hi, anchor, sources, charged, squarefree, quadruples, missing):
    rung, h, cutoff = source_cutoff(n)
    large_pairs = {}
    for (p, q, r), x in squarefree:
        if r > cutoff:
            assert n < p * q < (n + 2) * h
            assert (p, q) not in large_pairs
            large_pairs[p, q] = x
    q_exceptions = sum(max(row) > cutoff for row in quadruples)
    matched = missing_small = missing_large = 0
    example = None
    for p, addresses in charged.items():
        first, _ = division(lo, p, anchor)
        last, _ = division(hi, p, anchor)
        positive, negative = set(), []
        for j in range(max(5, first) + 1, last + 1):
            change = crest(j) - crest(j - 1)
            if change == 1:
                positive.add(j * p)
            if change == -1:
                negative.append(j * p)
        assert set(addresses) <= positive and len(set(addresses)) == len(addresses)
        assert len(positive) - len(negative) == crest(last) - crest(min(last, max(5, first)))
        assert abs(len(positive) - len(negative)) <= 1
        for x, y in zip(addresses, negative):
            assert x != y and lo < y <= hi
            if example is None:
                example = dict(source=p, charged_address=x, negative_address=y,
                               charged_cofactor=x // p, negative_cofactor=y // p)
        used = min(len(addresses), len(negative))
        matched += used
        missed = len(addresses) - used
        assert missed <= 1
        if missed:
            missing[p] = missed
        if p <= cutoff:
            missing_small += missed
        else:
            missing_large += missed
    assert missing_small <= sum(p <= cutoff for p in sources)
    assert missing_large <= 3 * len(large_pairs) + 4 * q_exceptions
    assert matched + missing_small + missing_large == 3 * len(squarefree) + 4 * len(quadruples)
    return dict(factorial_rung=rung, divisor=h, small_source_cutoff=cutoff,
                matched_label_pairs=matched, unmatched_small=missing_small, unmatched_large=missing_large,
                exceptional_triprime_pairs=len(large_pairs), exceptional_quadruples=q_exceptions,
                first_match=example)


def integer_log_interval(value):
    shift = value.bit_length() - 1
    mantissa, remainder = divmod(value << 40, 1 << shift)
    lower, _ = log_interval(F(mantissa, 1 << 40), 32)
    _, upper = log_interval(F(mantissa + int(remainder > 0), 1 << 40), 32)
    log2_low, log2_high = log_interval(2, 48)
    return shift * log2_low + lower, shift * log2_high + upper


def large_source_residual(n, lo, hi, anchor, cutoff, histogram, missing, charge):
    upper_factors, lower_factors = [], []
    for p, signed in histogram.items():
        end, _ = division(hi, p, anchor)
        start, _ = division(lo, p, anchor)
        if end < 6:
            assert signed == 0
            continue
        assert signed == crest(end) - crest(max(5, start))
        if p > cutoff:
            remaining = signed - missing.get(p, 0)
            assert -1 <= remaining <= 1
            if remaining == 1:
                upper_factors.append(p)
            if remaining == -1:
                lower_factors.append(p)
    up = integer_log_interval(prod(upper_factors))
    down = integer_log_interval(prod(lower_factors))
    log_u = integer_log_interval(hi)
    low = (up[0] - down[1] + charge * log_u[0]) / n
    high = (up[1] - down[0] + charge * log_u[1]) / n
    return dict(tick_denominator=1_000_000, lower_ticks=(low * 1_000_000).__floor__(),
                upper_ticks=(high * 1_000_000).__ceil__(), positive_residual_sources=len(upper_factors),
                negative_residual_sources=len(lower_factors))


def factorial_projection(n, lo, hi, anchor, sources, prime_product, penalty, count, row_earlier, pair):
    banks = ((1, 1), (2, -1), (3, -1), (5, -1), (30, 1))
    calibration = F(1)
    for d, sign in banks:
        first, _ = division(lo, d, anchor)
        last, _ = division(hi, d, anchor)
        step = prod(range(first + 1, last + 1))
        calibration *= F(step) if sign == 1 else F(1, step)
    earlier = F(1)
    powers = F(1)
    upper_source = hi // 6
    assert sources[-1] >= max(upper_source, n)
    b = 1
    while (b + 1) * (b + 1) * (b + 1) <= hi:
        b += 1
    large_square_slots = {}
    for p in sources:
        if p > max(upper_source, n):
            break
        v, depth, absolute_small = p, 1, 1
        while v <= hi:
            end, _ = division(hi, v, anchor)
            start, _ = division(lo, v, anchor)
            delta = crest(end) - crest(start)
            assert -1 <= delta <= 1
            if delta:
                factor = F(p) if delta > 0 else F(1, p)
                if depth == 1:
                    assert p <= upper_source
                    earlier *= factor
                else:
                    powers *= factor
                    if p <= b:
                        absolute_small *= p
                    else:
                        assert depth == 2 and 1 <= end <= b
                        assert lo < end * p * p <= hi and p == isqrt(hi // end)
                        assert end not in large_square_slots
                        large_square_slots[end] = p
            v *= p
            depth += 1
        assert absolute_small <= hi
    assert earlier == row_earlier
    assert calibration == prime_product * earlier * powers
    for k in (0, penalty, max(0, count - 1), count, count + 1):
        threshold = prod(repeat(hi, k))
        assert (calibration > earlier * powers * threshold) == (count > k)
    return dict(last_earlier_address=upper_source, threshold_checks=5,
                first_pair_products=[pair[6], pair[7]],
                large_square_slots=len(large_square_slots), powered_small_cut=b)


def shell(n, sources, primes, factorial_check=False, include_charged=False, residual_check=False):
    lo = 2 * triangular(n - 1) + n
    hi = lo + 2 * n
    anchor = factorial_anchor(hi)
    z = isqrt(n)
    head = [p for p in sources if p <= z]
    threshold = (n + 1) * (n + 1) * (n + 1)
    def reaches(p):
        p2 = p * p
        p4 = p2 * p2
        return p4 * p4 >= threshold
    y = next((p for p in head if reaches(p)), z)
    rows = [[] for _ in range(2 * n)]
    debit = 0
    for p in sources:
        if p > n:
            break
        first, _ = division(lo, p, anchor)
        last, _ = division(hi, p, anchor)
        for u in range(first + 1, last + 1):
            m = p * u
            cofactor = u
            depth = 1
            while cofactor // p != (cofactor - 1) // p:
                depth += 1
                cofactor //= p
            rows[m - lo - 1].append((p, depth))
            if p > z and all(u // d == (u - 1) // d for d in head):
                debit += 1

    t = pcount = repeated = distinct = physical_q = 0
    same_sign_rows = 0
    key_to_triple = {}
    charged, squarefree, quadruples = {}, [], []
    histogram, two_large_cores = {}, {}
    if residual_check:
        _, h, cutoff = source_cutoff(n)
        assert cutoff > 5 and hi < (cutoff + 1) * (cutoff + 1) * (cutoff + 1)
    changed_profiles, newly_struck = [], []
    row_earlier, pair = F(1), {6: 1, 7: 1}
    keys = set()
    repeated_rows = set()
    prime_product = 1
    for offset, marks in enumerate(rows, 1):
        m = lo + offset
        profile = row_profile(m, marks, n)
        if residual_check:
            outside = [p for p, e, _, _, _ in profile if p > cutoff for _ in range(e)]
            assert len(outside) <= 2
            if len(outside) == 2:
                p, q = outside
                core, rem = division(m, p * q, anchor)
                assert rem == 0 and n * core < (n + 2) * h * h
                signed = crest(core) - crest(core - 1)
                for cofactor in (core * p, core * q):
                    assert crest(cofactor) - crest(cofactor - 1) == signed
                stats = two_large_cores.setdefault(core, dict(distinct=0, square=0, jump=signed))
                stats['square' if p == q else 'distinct'] += 1
        if n >= 3 and any(p == n for p, _ in marks):
            changed_profiles.append(m)
            if len(marks) == 1:
                newly_struck.append(m)
        earlier_factors = []
        if factorial_check or residual_check:
            for p, _, _, _, _ in profile:
                cofactor, rem = division(m, p, anchor)
                assert rem == 0
                if cofactor >= 6:
                    jump = crest(cofactor) - crest(cofactor - 1)
                    if residual_check:
                        histogram[p] = histogram.get(p, 0) + jump
                    if factorial_check and jump:
                        earlier_factors.append((p, jump))
                        row_earlier *= F(p) if jump == 1 else F(1, p)
                    if factorial_check and cofactor in pair:
                        pair[cofactor] *= p
        triple = None
        if all(p > z for p, _ in marks):
            t += 1
            if not marks:
                pcount += 1
                if factorial_check:
                    prime_product *= m
            elif len(marks) == 2:
                repeated += 1
                p, r = sorted(marks, key=lambda entry: -entry[1])
                assert (p[1], r[1]) == (2, 1) and p[0] * p[0] * r[0] == m
                small = min(p[0], r[0])
                label = (p[0] < r[0], small)
                assert small * small * small <= hi and label not in keys
                keys.add(label)
                repeated_rows.add(m)
            elif len(marks) == 3:
                distinct += 1
                factors = [p for p, e in marks if e == 1]
                assert len(factors) == 3 and factors[0] * factors[1] * factors[2] == m
                triple = tuple(factors)
                squarefree.append((triple, m))
            else:
                assert len(marks) == 1
        middle = [p for p, e in marks if y < p <= z and e == 1]
        if len(middle) == 3:
            u = m // (middle[0] * middle[1] * middle[2])
            physical_q += int(u > z and u in primes)
            if u > z and u in primes:
                assert triple is None
                triple = tuple(middle)
                quadruples.append((*middle, u))
        if triple is not None:
            key = cardano_key(triple)
            assert key_to_triple.setdefault(key, triple) == triple
            if n >= 25:
                assert all(p > 5 and e == 1 for p, e, _, _, _ in profile)
                for p, _, _, _, _ in profile:
                    j, rem = division(m, p, anchor)
                    assert rem == 0 and j >= 6 and crest(j) - crest(j - 1) == 1
                    charged.setdefault(p, []).append(m)
                if factorial_check:
                    assert prod(p for p, jump in earlier_factors if jump == 1) == m
                same_sign_rows += 1
    q_exact = 0
    for p, r, s in combinations((p for p in head if y < p), 3):
        product = p * r * s
        first, _ = division(lo, product, anchor)
        last, _ = division(hi, product, anchor)
        for u in range(first + 1, last + 1):
            assert u <= n
            q_exact += int(u > z and u in primes)
    small_sources = [p for p in sources if z < p <= n and p * p * p <= hi]
    forecast = set()
    if n >= 4:
        for s in small_sources:
            top_pair, _ = division(hi, s * s, anchor)
            r = 2 * ((top_pair - 1) // 2) + 1
            top_single, _ = division(hi, s, anchor)
            p = isqrt(top_single)
            for base, singleton in ((s, r), (p, s)):
                value = base * base * singleton
                if (min(base, singleton) == s and base != singleton and base in primes
                        and singleton in primes and lo < value <= hi):
                    forecast.add(value)
        assert forecast == repeated_rows
    assert q_exact == physical_q
    assert t - debit == pcount - repeated - 2 * distinct
    assert repeated <= 2 * len(small_sources)
    if n >= 3:
        assert changed_profiles == ([n * (n + 1), n * (n + 2)] if n in primes else [])
        # The only possible remote primality lookup here is n+2. Test it by the
        # already certified sources through n, including the last replayed shell.
        twin_end = n in primes and all((n+2) // p == (n+1) // p for p in sources if p*p <= n+2)
        assert newly_struck == ([hi] if twin_end else [])
    if n >= 25:
        assert same_sign_rows == distinct + physical_q
    result = dict(N=n, T=t, D=debit, Q=q_exact, P=pcount, R=repeated, F=distinct,
                  margin=t - debit - q_exact, anchor=anchor, upper_grid=list(divmod(hi, anchor)),
                  new_source_rows=changed_profiles, newly_struck=newly_struck,
                  positive_earlier_charged_rows=same_sign_rows, cardano_keys=len(key_to_triple))
    if n in (23, 29):
        result['upper_row_signature'] = row_profile(hi, rows[-1], n)
    if n >= 25:
        missing = {}
        result['signed_matching'] = signed_charge_pairs(
            n, lo, hi, anchor, sources, charged, squarefree, quadruples, missing)
        if residual_check:
            assert missing.keys() <= histogram.keys()
            result['normalized_large_uncharged_plus_species'] = large_source_residual(
                n, lo, hi, anchor, result['signed_matching']['small_source_cutoff'],
                histogram, missing, 2 * distinct + physical_q)
            result['two_large_sources_by_cofactor'] = two_large_cores
    if include_charged:
        result['charged_addresses_by_prime'] = charged
    if factorial_check:
        result['factorial_projection'] = factorial_projection(
            n, lo, hi, anchor, sources, prime_product, repeated + 2 * distinct + q_exact, pcount,
            row_earlier, pair)
    return result


def log_interval(x, terms=96):
    # Positive atanh series and a geometric majorant after the final odd term.
    x = F(x)
    assert x >= 1
    v = (x - 1) / (x + 1)
    v2 = v * v
    power = v
    lo = F(0)
    for j in range(terms):
        lo += 2 * power / (2 * j + 1)
        power *= v2
    return lo, lo + 2 * power / ((2 * terms + 1) * (1 - v2))


def constants():
    logs = {d: log_interval(d) for d in (2, 3, 5)}
    # ln 30 = ln 2 + ln 3 + ln 5. All three coefficients are positive.
    alpha = sum((F(1, d) - F(1, 30)) * logs[d][0] for d in logs)
    assert alpha > F(92129, 100000)
    # I = integral_0^(1/3) 2 atanh(v)/(1-v) dv.
    v = F(1, 3)
    weighted = integral = F(0)
    power = v
    terms = 28
    for j in range(1, terms + 1):
        power *= v
        if j % 2:
            weighted += F(2, j)
        integral += weighted * power / (j + 1)
    # The coefficient of v^j is <= 2j.
    i_upper = integral + 2 * power * v / (1 - v)
    assert F(1472206, 10_000_000) < integral <= i_upper < F(1472207, 10_000_000)
    # On 9/16 <= t <= 3/4, 1/(1-t) <= (64t-20)/7.
    lh = log_interval(F(4, 3))
    j_upper = (12 * lh[1] * lh[1] - 20 * lh[0] * lh[0] * lh[0]) / 42
    eta = 2 * i_upper + j_upper
    assert eta < F(307, 1000)
    gamma = F(6, 5)
    def normalized(c):
        lam = c * c
        return alpha * ((lam - gamma) - (gamma * lam - 1) * eta) / (lam - 1)
    floors = {str(c): normalized(c) for c in (F(119, 100), F(6, 5), F(2))}
    assert floors['119/100'] > 0 and floors['6/5'] > F(3, 100)
    assert floors['2'] > F(501, 1000)
    def ticks_down(x):
        return (x * 1_000_000).__floor__()
    def ticks_up(x):
        return (x * 1_000_000).__ceil__()
    return dict(tick_denominator=1_000_000, alpha_lower=ticks_down(alpha),
                squarefree_triprime_upper=ticks_up(i_upper), quadruple_upper=ticks_up(j_upper),
                combined_penalty_upper=ticks_up(eta),
                normalized_block_margin_lower={k: ticks_down(v) for k, v in floors.items()})


def main():
    if not __debug__:
        raise RuntimeError('Receipt generation requires Python assertions.')
    requested = (1, 2, 3, 23, 29, 33, 394, 4000, 14400, 48925)
    sources = prime_sources(max(requested))
    primes = set(sources)
    assert all(crest(j) in (0, 1) and crest(30+j) == crest(j) for j in range(30))
    assert [crest(j) for j in range(7)] == [0, 1, 1, 1, 1, 1, 0]
    rows = {n: shell(n, sources, primes, 3 <= n <= 394,
                     residual_check=n in (394, 4000, 14400, 48925))
            for n in sorted(set(range(1, 257)) | set(requested))}
    research = Path(__file__).resolve().parents[1]
    archived = next(research.glob('Run33_LegendreTripleRemainderGoal_Lab/receipt_r33*.json'))
    previous = json.loads(archived.read_text())
    def locate_rows(obj):
        if isinstance(obj, dict):
            if '4000' in obj and isinstance(obj['4000'], dict) and 'D_true' in obj['4000']:
                yield obj
            for value in obj.values():
                yield from locate_rows(value)
    archive, = locate_rows(previous)
    checked = []
    for n in requested:
        if str(n) in archive:
            prior = archive[str(n)]
            assert (rows[n]['T'], rows[n]['D'], rows[n]['Q']) == (prior['T'], prior['D_true'], prior['Q'])
            checked.append(n)
    assert 4000 in checked
    prefix = [rows[n]['margin'] for n in range(1, 257)]
    first_pairs = {}
    for n in range(25, 257):
        neg, pos = rows[n]['factorial_projection']['first_pair_products']
        sign = 'positive' if pos > neg else 'negative' if pos < neg else 'zero'
        first_pairs.setdefault(sign, dict(N=n, product_at_6=neg, product_at_7=pos))
    assert 'positive' in first_pairs and 'negative' in first_pairs
    bands = {}
    for x, y in ((50, 60), (100, 120), (128, 256), (200, 238)):
        bands[f'{x}..{y-1}'] = sum(rows[n]['margin'] for n in range(x, y))
    native = dict(profiled_FTDM_shell_addresses=sum(2*n for n in rows),
                  inverse_Flicker_prefix_steps=sum(n >= 3 for n in rows),
                  reconstructed_repeated_rows=sum(row['R'] for n, row in rows.items() if n >= 4),
                  matched_charged_source_labels=sum(row['signed_matching']['matched_label_pairs']
                       for row in rows.values() if 'signed_matching' in row))
    print(json.dumps(dict(all_checks_ok=True, native_operator_receipts=native,
                          constants=constants(), archived_shells=checked, first_pair_examples=first_pairs,
                          factorial_shell_checks=sum('factorial_projection' in row for row in rows.values()),
                          prefix=dict(first=1, last=256, minimum=min(prefix),
                                      minimizing_indices=[n for n in range(1, 257) if rows[n]['margin'] == min(prefix)]),
                          finite_block_sums=bands, pointwise_examples=[rows[n] for n in requested]),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
