"""Prime-free primary divisor charts, including their balanced fibers and signed lifts."""

from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v4"))
import v4_common as eft


ONE = (1, 0)
ZERO = (0, 0)


@dataclass(frozen=True)
class Ring:
    name: str
    bound: int

    def __post_init__(self):
        if self.name not in ("gauss", "eisen") or self.bound < 1:
            raise ValueError("Expected gauss/eisen and a positive bound")

    def ops(self):
        if self.name == "gauss":
            return (eft.gauss_norm, eft.gauss_mul, eft.gauss_pow, eft.b_pulse_gauss,
                    eft.gauss_div_exact, eft.gauss_primary_decompose, eft.gauss_qr,
                    eft.GAUSS_UNITS, eft.gauss_primes_and_factorizations)
        return (eft.eisen_norm, eft.eisen_mul, eft.eisen_pow, eft.b_pulse_eisen,
                eft.eisen_div_exact, eft.eisen_primary_decompose, eft.eisen_hex_qr,
                eft.EISEN_UNITS, eft.eisen_primes_and_factorizations)

    def domain(self):
        norm = self.ops()[0]
        # Eisenstein N(a,b) = (b-a/2)^2 + 3*a^2/4.
        radius = isqrt(self.bound if self.name == "gauss" else (4*self.bound)//3)
        points = ((a, b) for a in range(1, radius+1)
                  for b in (range(radius+1) if self.name == "gauss" else range(a)))
        return sorted((z for z in points if norm(z) <= self.bound), key=lambda z: (norm(z), z))


def review(ring):
    norm, mul, power, pulse, exact_div, decompose, qr, units, reference = ring.ops()
    points = ring.domain()
    small = [d for d in points if 1 < norm(d) <= isqrt(ring.bound)]
    square_units = {mul(u, u) for u in units}
    literal_squares = {power(mul(v, r), 2) for r in [ONE, *small] for v in units}
    wave = (-5, 5) if ring.name == "gauss" else (3, -2)
    signature = {}
    owner = {}
    balanced = {}
    total = Counter()
    examples = {}
    carries = Counter()
    prime_classes = Counter()
    cone_rows = []
    cone_owner_ties = set()
    sample_reals = (2, 5, 25) if ring.name == "gauss" else (3, 7)
    family_weight = len(units)
    conj = eft.gauss_conj if ring.name == "gauss" else eft.eisen_conj

    for alpha in points:
        n = norm(alpha)
        if n == 1:
            signature[alpha] = []
            balanced[alpha] = [(ONE, ONE, ONE)]
            continue
        candidates = [ONE]
        for d in small:
            if norm(d)**2 > n:
                break
            if pulse(d, alpha):
                candidates.append(d)
        y = candidates[1] if len(candidates) > 1 else alpha
        raw = exact_div(alpha, y)
        u, z = decompose(raw)[-2:]
        assert mul(u, mul(y, z)) == alpha
        assert u in (ONE, (0, -1))
        if z != ONE:
            carries[str(u)] += 1
        if len(candidates) > 1:
            first = [d for d in candidates if norm(d) == norm(y)]
            assert len(first) <= 2
            if len(first) == 2:
                assert decompose(conj(first[0]))[-1] == first[1]
                if ring.name == "gauss":
                    a, b = max(first)
                    if a > b and a**4 + b**4 > 6*a*a*b*b:
                        cone_owner_ties.add((a,b))
                        total["cone_eligible_owner_ties"] += 1
                total["two_way_minimal_owner_ties"] += 1
        assert norm(z) < n and (z == ONE or (norm(y), y) <= (norm(owner[z]), owner[z]))
        owner[alpha] = y
        signature[alpha] = [y, *signature[z]]
        # Multiplicativity with a unit-invariant angular character, cross-multiplied
        # in the ring at k=1. The norm denominators cancel by multiplicativity.
        assert norm(y)*norm(z) == n
        assert power(alpha, family_weight) == mul(power(y, family_weight), power(z, family_weight))
        max_norm = norm(candidates[-1])
        best = []
        for d in candidates:
            if norm(d) != max_norm:
                continue
            quotient = exact_div(alpha, d)
            carry, e = decompose(quotient)[-2:]
            assert mul(carry, mul(d, e)) == alpha and norm(d) <= norm(e)
            assert carry in (ONE, (0, -1))
            if norm(d) == norm(e) and d != e and decompose(conj(d))[-1] != e:
                examples.setdefault("equal_norm_without_conjugate_association", [alpha, d, quotient])
            best.append((d, e, carry))
        balanced[alpha] = best
        if len(best) > 1:
            total["primaries_with_tied_maximizers"] += 1
        if norm(best[0][0]) == norm(best[0][1]):
            total["primaries_with_equal_factor_norms"] += 1
        if any(d == e for d, e, _ in best):
            total["primaries_with_associate_square_diagonal"] += 1
        if alpha in literal_squares:
            total["literal_square_primaries"] += 1
            if any(d != e for d, e, _ in best):
                total["literal_square_primaries_also_having_nondiagonal_ties"] += 1
        for v in units:
            target = mul(v, alpha)
            diagonal = any(d == e and mul(v, carry) in square_units for d, e, carry in best)
            assert diagonal == (target in literal_squares)
            total["unit_lifts_checked_for_literal_square"] += 1
            rotated_target = mul(v, target)
            for d, e, carry in best:
                physical_e = mul(carry, e)
                rotated_d, rotated_e = mul(v, d), mul(v, physical_e)
                assert exact_div(rotated_target, rotated_d) == rotated_e
                assert norm(rotated_d) == norm(d) and norm(rotated_e) == norm(physical_e)
                assert (rotated_d == rotated_e) == (d == physical_e)
                assert mul(rotated_e, d) == mul(physical_e, rotated_d)
                total["balanced_pair_rotations"] += 1
        # Replay one complete FTDM coordinate for both the wave and each selected
        # divisor, retaining the divisor quotient of the physical input.
        t_wave, slot = qr(alpha, wave)
        assert eft.gauss_add(mul(wave, t_wave), slot) == alpha
        for d in {y} | {row[0] for row in best}:
            cofactor, rem = qr(alpha, d)
            assert rem == ZERO and mul(d, cofactor) == alpha
            total["wave_and_divisor_grid_reconstructions"] += 1
        if alpha[1] == 0 and alpha[0] in sample_reals:
            examples[str(alpha[0])] = dict(unit=[y, z, u], squares=best)

    # Independent factorization oracle called only after the pulse charts are built.
    ref = reference(ring.bound)
    assert set(signature) == set(ref["primaries"])
    for alpha in points:
        factors = ref["factors_map"][alpha]
        assert signature[alpha] == [p for p, depth in factors for _ in range(depth)]
        divs = {ONE}
        for p, depth in factors:
            divs = {decompose(mul(d, power(p, j)))[-1] for d in divs for j in range(depth+1)}
        allowed = [d for d in divs if norm(d)**2 <= norm(alpha)]
        highest = max(map(norm, allowed))
        assert {d for d in allowed if norm(d) == highest} == {d for d, _, _ in balanced[alpha]}
        if len(factors) == 1:
            p, depth = factors[0]
            d, e, _ = balanced[alpha][0]
            assert len(balanced[alpha]) == 1
            assert (d, e) == (decompose(power(p, depth//2))[-1],
                              decompose(power(p, (depth+1)//2))[-1])
            total["prime_power_ladders"] += 1
    for bound in (1, 2, 4, 9, 25, 99, 100, 121, ring.bound):
        carrier = [a for a in points if 2 <= norm(a) <= bound]
        survivors = {a for a in carrier if norm(owner[a]) > isqrt(bound)}
        assert survivors == {p for p in ref["primes"] if isqrt(bound) < norm(p) <= bound}
        owners_in_carrier = {owner[a] for a in carrier}
        assert owners_in_carrier == {p for p in ref["primes"] if norm(p) <= bound}

    # Axis restriction and signed transport, including (0,0) as the singular chart.
    assert mul(ZERO, ZERO) == ZERO
    for m in range(1, isqrt(ring.bound)+1):
        positive = (m, 0)
        integer = [(d, m//d) for d in range(1, isqrt(m)+1) if m%d == 0]
        detected = [(d, exact_div(positive, (d, 0))[0]) for d in range(1, m+1)
                    if norm((d, 0))**2 <= norm(positive) and pulse((d, 0), positive)]
        assert integer == detected
        d, e = integer[-1]
        if m >= 2 and len(integer) == 1:
            modulus = 4 if ring.name == "gauss" else 3
            ramified_prime = 2 if ring.name == "gauss" else 3
            fiber = balanced[positive]
            if m == ramified_prime:
                assert len(fiber) == 1
                left, right, carry = fiber[0]
                assert left == right and carry not in square_units
                prime_classes["ramified"] += 1
            elif m % modulus == 1:
                assert len(fiber) == 2
                for left, right, carry in fiber:
                    raw = mul(carry, right)
                    assert raw == conj(left) and norm(left) == m
                    assert decompose(raw)[-1] != left
                    # conj(R) = left^2 / p. Its half-unit-order power is psi_1.
                    assert mul(conj(raw), (m, 0)) == mul(power(left, 2), conj(left))
                    h = family_weight//2
                    assert mul(power(conj(raw), h), (m**h, 0)) == mul(
                        power(left, family_weight), power(conj(left), h))
                if ring.name == "gauss":
                    a, b = max(row[0] for row in fiber)
                    assert a > b > 0
                    seed_num = power((a, b), 2)
                    assert seed_num == (a*a-b*b, 2*a*b)
                    # The 3-by-3 positive-definiteness test gives 2 Re(s) > sqrt(2).
                    cone = 2*seed_num[0]**2 > m*m
                    assert cone == (a**4 + b**4 > 6*a*a*b*b)
                    if cone:
                        cone_rows.append(m)
                prime_classes["split"] += 1
            else:
                assert fiber == [(ONE, positive, ONE)]
                prime_classes["inert"] += 1
        if ring.name == "gauss":
            assert mul((0, d), (0, e)) == (-m, 0)
            assert mul((0, d), (e, 0)) == (0, m)
            assert ((-m, 0) in literal_squares) == (isqrt(m)**2 == m)
            i = (0, 1)
            max_factors = balanced[positive]
            for l, r, carry in max_factors:
                physical_r = mul(carry, r)
                assert mul(mul(i, l), mul(i, physical_r)) == (-m, 0)
                assert exact_div((-m, 0), mul(i, l)) == mul(i, physical_r)
        else:
            assert ((-m, 0) in literal_squares) == (m%3 == 0 and 3*isqrt(m//3)**2 == m)
        total["positive_axis_charts"] += 1
    if ring.name == "gauss":
        y = owner[(15, 0)]
        carry, z = decompose(exact_div((15, 0), y))
        yc, zc = (eft.FPSKRowClock.from_divisor(d) for d in (y, z))
        assert (y, z, carry) == ((1, 2), (6, 3), (0, -1))
        guard = dict(axis_15_row_clocks=[[c.row_step, c.period, c.slope] for c in (yc, zc)])
        assert yc.period != zc.period
    else:
        assert power((1, 1), 4) != ONE and power((1, 1), 6) == ONE
        assert norm((4, 2)) == 12 and owner[(4, 2)] == (2, 1) and pulse((2, 0), (4, 2))
        guard = dict(norm_12_owner=owner[(4, 2)], fourth_power_of_sextant_unit=power((1, 1), 4))
    return dict(cap=ring.bound, primary_nonunits=len(owner), counts=dict(total), examples=examples,
                phase_and_owner_controls=guard, composite_owner_carries=dict(carries),
                rational_prime_ratio_classes=dict(prime_classes), gaussian_cone_primes=cone_rows,
                distinct_cone_minimal_owners=sorted(cone_owner_ties))


if __name__ == "__main__":
    print(json.dumps({name: review(Ring(name, 10000)) for name in ("gauss", "eisen")},
                     indent=2, sort_keys=True))
