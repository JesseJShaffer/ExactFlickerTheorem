"""Rigorous all-period height bounds from conditional CRT projections."""
from math import gcd
from collections import defaultdict


def envelope(bank, H):
    W = bank['period']
    if W < 1 or bank['denominator'] <= 0:
        raise ValueError('period and coefficient denominator must be positive')
    if H < 1 or W % H or gcd(W // H, H) != 1:
        raise ValueError('H and its complementary period must be coprime')
    T = W // H
    numer = {int(d): n for d, n in bank['numerators'].items()}
    if not all(d > 0 and W % d == 0 for d in numer):
        raise ValueError('coefficient not supported on a divisor')
    if sum(n * (W // d) for d, n in numer.items()) != 0:
        raise ValueError('the drift term does not cancel')
    groups = defaultdict(dict)
    for d, n in numer.items():
        a = gcd(d, H)
        groups[d // a][a] = n
    lo, hi = [0] * H, [0] * H
    evaluations = 0
    for b, terms in sorted(groups.items()):
        slope = sum(n * (H // a) for a, n in terms.items())
        primitive = [T * (H * sum(n * (k // a) for a, n in terms.items()) - slope*k)
                     for k in range(H)]
        factor = (T // b) * slope
        inv = pow(b, -1, H)
        for r in range(H):
            low = None
            high = None
            for u in range(min(H, b)):
                last = u + H * ((b - 1 - u) // H)
                k = ((r - u) * inv) % H
                first_value = primitive[k] - factor*u
                last_value = primitive[k] - factor*last
                smaller, larger = sorted((first_value, last_value))
                low = smaller if low is None else min(low, smaller)
                high = larger if high is None else max(high, larger)
            lo[r] += low
            hi[r] += high
            evaluations += min(H, b)

    # W times every integer numerator height is a multiple of W.
    lower = -((-min(lo)) // W)
    upper = max(hi) // W
    return dict(numerator_lower=lower, numerator_upper=upper, head=H,
                period=W, denominator=bank['denominator'],
                tail_groups=len(groups), short_residue_cells=evaluations)


def prefix_table(bank, cutoff, proof):
    if cutoff < 0:
        raise ValueError('quotient cutoff must be nonnegative')
    denominator = bank['denominator']
    jumps = [0] * (cutoff + 1)
    for divisor, weight in bank['numerators'].items():
        for j in range(int(divisor), cutoff + 1, int(divisor)):
            jumps[j] += weight
    residuals = {0: 0}
    value = 0
    for j in range(1, cutoff + 1):
        value += jumps[j]
        residuals[j] = denominator - value
    return (denominator, residuals, denominator - proof['numerator_upper'],
            denominator - proof['numerator_lower'])
