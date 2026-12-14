"""Pure-stdlib exact verifier for real-character period and Abel certificates.

Zero external dependencies (no sympy, no mpmath). Verifies:
1. SHA-256 integrity of `research/SGCounter/real_period_certificates.csv`.
2. Exact fundamental discriminant enumeration for `|d| <= 256` (`156` discriminants).
3. Exact integer Kronecker symbol and character period invariants.
4. Near-one directed strip floor on `[1 - 1/(1100*log(3q)), 1]` for all `156` discriminants.
5. Exact `(1 - x)^r` polynomial division in `Z[x]` and Pascal/Mobius binomial positivity
   (`142` polynomial certificates).
6. Exact outward dyadic integer-root Abel box closures (`14` discriminants, `35` boxes).
"""

from __future__ import annotations

import csv
import hashlib
from fractions import Fraction
from itertools import accumulate, groupby
from math import comb, gcd, isqrt
from pathlib import Path

EXPECTED_CSV_SHA256 = (
    "bf8279cc26c0395f75596ab8c517044cdc6ce7f7e22c1a7ce965864d2d1cd06b"
)


def kronecker_symbol(d: int, n: int) -> int:
    """Compute the exact Kronecker symbol `(d / n)` over `Z`."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if n < 0:
        n = -n
        sign = -1 if d < 0 else 1
    else:
        sign = 1
    while n % 2 == 0:
        if d % 2 == 0:
            return 0
        if d % 8 in (3, 5):
            sign = -sign
        n //= 2
    a = d % n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def is_fundamental(d: int) -> bool:
    """Return True iff `d` is a fundamental quadratic discriminant."""
    if d in (0, 1):
        return False
    if d % 4 == 1:
        radicand = abs(d)
    elif d % 4 == 0 and (d // 4) % 4 in (2, 3):
        radicand = abs(d // 4)
    else:
        return False
    return all(radicand % (j * j) != 0 for j in range(2, isqrt(radicand) + 1))


def div_one_minus_x(coeffs: list[int]) -> list[int]:
    """Exact polynomial division of `sum coeffs[j] x^j` by `(1 - x)` in `Z[x]`."""
    assert coeffs and sum(coeffs) == 0
    partial = 0
    quotient: list[int] = []
    for c in coeffs[:-1]:
        partial += c
        quotient.append(partial)
    assert partial + coeffs[-1] == 0
    # Verify exact product (1 - x) * quotient == coeffs
    assert quotient[0] == coeffs[0]
    for j in range(1, len(quotient)):
        assert quotient[j] - quotient[j - 1] == coeffs[j]
    assert -quotient[-1] == coeffs[-1]
    while quotient and quotient[-1] == 0:
        quotient.pop()
    return quotient


def verify_polynomial(c: list[int], expected_parity: int) -> None:
    """Divide out `(1 - x)^r` in `Z[x]` and verify nonnegativity in `(x/(1-x))`."""
    poly = list(c)
    while poly and poly[-1] == 0:
        poly.pop()
    zeros = 0
    while poly and sum(poly) == 0:
        poly = div_one_minus_x(poly)
        zeros += 1
    min_zeros = 2 if expected_parity == 1 else 1
    assert zeros >= min_zeros
    assert poly and poly[0] == 1
    m = len(poly) - 1
    transformed = [
        sum(poly[j] * comb(m - j, k - j) for j in range(k + 1))
        for k in range(m + 1)
    ]
    assert transformed[0] == 1
    assert transformed[-1] == sum(poly)
    assert min(transformed) >= 0
    # Independent inverse-basis verification: Q(t/(1+t)) back to Q(x)
    for j, coeff_j in enumerate(poly):
        recovered = sum(
            ((-1) ** (j - k)) * comb(m - k, j - k) * transformed[k]
            for k in range(j + 1)
        )
        assert recovered == coeff_j


def independent_abel(c: list[int], periods: int):
    """Outward dyadic integer-root Abel tail & prefix enclosure for `L(s)/s`."""
    q = len(c)
    cutoff = q * periods
    prefixes = [0, *accumulate(c)]
    assert prefixes[-1] == 0
    mu = Fraction(sum(prefixes[:-1]), q)
    minimum = min([0, *accumulate(Fraction(v) - mu for v in prefixes[:-1])])
    nonnegative_tail = mu >= 0 and cutoff * mu + minimum >= 0
    debit = -min(prefixes)
    scale = 2 ** 48
    moments: dict[Fraction, tuple[Fraction, Fraction]] = {}

    def endpoint(s: Fraction) -> tuple[Fraction, Fraction]:
        if s not in moments:
            v, u = s.denominator, s.numerator
            assert v & (v - 1) == 0
            power = scale ** v
            positive = negative = 0
            ln = scale
            for n in range(1, cutoff):
                rn = power // (n + 1) ** u
                for _ in range(v.bit_length() - 1):
                    rn = isqrt(rn)
                weight = prefixes[n % q]
                positive += max(0, weight) * max(0, ln - rn - 1)
                negative += min(0, weight) * (ln - rn + 1)
                ln = rn
            if not nonnegative_tail:
                negative -= debit * (ln + 1)
            moments[s] = Fraction(positive, scale) / s, Fraction(negative, scale) / s
        return moments[s]

    return endpoint


def main() -> None:
    csv_path = (
        Path(__file__).resolve().parent.parent / "SGCounter" / "real_period_certificates.csv"
    )
    actual_sha256 = hashlib.sha256(csv_path.read_bytes()).hexdigest()
    assert actual_sha256 == EXPECTED_CSV_SHA256, (
        f"SHA-256 mismatch: {actual_sha256} != {EXPECTED_CSV_SHA256}"
    )

    with csv_path.open(newline="") as stream:
        rows = list(csv.DictReader(stream))

    expected = [d for d in range(-256, 257) if is_fundamental(d)]
    assert len(expected) == 156

    actual: list[int] = []
    boxes = polynomial = residue_count = abel_discs = 0
    for d, group in groupby(rows, key=lambda row: int(row["discriminant"])):
        actual.append(d)
        q = abs(d)
        c = [kronecker_symbol(d, n) for n in range(1, q + 1)]
        parity = 1 if d > 0 else -1
        assert c[0] == 1 and sum(c) == 0
        for n in range(1, q):
            assert c[q - n - 1] == parity * c[n - 1]
            assert bool(c[n - 1]) == (gcd(n, q) == 1)
        residue_count += q
        certificate = list(group)
        cutoff = 16 * q
        harmonic = sum(
            (
                Fraction(max(s, 0), n) + Fraction(550 * min(s, 0), 549 * n)
                for n, s in enumerate(c * 16, start=1)
            ),
            Fraction(0),
        )
        tail = Fraction(550 * min([0, *accumulate(c)]), 549 * cutoff)
        assert all(
            0 < Fraction(row["near_one_L_floor"]) <= harmonic + tail
            for row in certificate
        )
        if certificate[0]["method"] == "polynomial":
            assert len(certificate) == 1
            verify_polynomial(c, parity)
            polynomial += 1
            continue
        abel_discs += 1
        periods = int(certificate[0]["periods"])
        endpoint = independent_abel(c, periods)
        left = Fraction(1, 2)
        for row in certificate:
            hi = Fraction(row["s_upper"])
            assert row["method"] == "abel" and int(row["periods"]) == periods
            assert Fraction(row["s_lower"]) == left < hi <= 1
            lo_bound = endpoint(hi)[0] + endpoint(left)[1]
            assert 0 < Fraction(row["L_over_s_floor"]) <= lo_bound
            left = hi
            boxes += 1
        assert left == 1

    assert actual == expected
    assert polynomial == 142
    assert abel_discs == 14
    assert boxes == 35
    print(
        f"sha256={actual_sha256} | "
        f"{len(actual)} fundamental discriminants, {residue_count} character residues, "
        f"{polynomial} positive polynomials, {abel_discs} Abel closures ({boxes} boxes)"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
