"""Replay the growing-disk, FTDM source, and failed-circle controls of the prefix scaffold."""
import json
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod
from pathlib import Path

from sympy import Poly, symbols

from zero_free_sector import sector_floor
from matched_zero_factors import shift_conditions

from uniform_jensen_disks import HIGH_SCALE, convolve, disk_count, disk_inputs

HERE = Path(__file__).resolve().parent
Z = symbols("z")


def jensen(coeffs, d):
    weight = F(1)
    row = []
    for k, c in enumerate(coeffs):
        row.append(c*weight)
        weight *= F(d-k, d)
    return row


def root_controls():
    cases = [
        ([[1, 1], [1, 1], [1, F(10**10, 10**10+1)], [1, F(1, 6)]], 2, 3, 3),
        ([[1, 1], [1, 1], [1, 2, 2], [1, F(1, 6)]], 2, 4, 2),
        ([[1, 1], [1, 1], [1, F(1, 4), F(1, 32)]], 2, 2, 2),
    ]
    for factors, y, expected, real in cases:
        coefs = [F(1)]
        for block in factors:
            coefs = convolve(coefs, block)
        growth = sum(c*(8*y)**k for k,c in enumerate(coefs))
        bits = 1
        while 2**bits < growth:
            bits += 1
        _, anchor = circle_degree(bits)
        for d in (88**bits, 88**bits+1, anchor, anchor+1):
            row = jensen(coefs, d)
            count = disk_count([c*y**k for k,c in enumerate(row)])
            poly = Poly.from_list(row[::-1], gens=Z)
            if count != expected or poly.count_roots(-y, y) != real or poly.gcd(poly.diff()).degree() > 0:
                raise ValueError("Growing-disk root-count control failed")
    return 4*len(cases)


def critical_source_control(family, boxes):
    # m=2,n=0 has a unique actual critical address t=-gamma_1/gamma_0.
    g0, g1 = boxes[:2]
    tlo, thi = F(g1[0], g0[1]), F(g1[1], g0[0])
    u = F(1,4)
    # Strict bounds from the exponential Taylor series with a geometric tail.
    ex = sum(F(1,2**j*factorial(j)) for j in range(9))
    exp_hi = ex+F(1,2**9*factorial(9))*F(20,19)
    q, alpha = {"xi": (1,F(1,2)), "chi4": (4,F(3,2)), "chi12": (12,F(1,2))}[family]
    for address, expected in ((1,1),(61,-1)):
        xlo = F(314,100)*ex*address**2/q
        xhi = F(22,7)*exp_hi*address**2/q
        lo, hi = u/(4*thi)+alpha/2-xhi, u/(4*tlo)+alpha/2-xlo
        if family == "xi":
            # X*P'/P = 2+6/(4X-6) decreases on the physical interval.
            lo += 2+6/(4*xhi-6)
            hi += 2+6/(4*xlo-6)
        if expected == 1 and lo <= 0 or expected == -1 and hi >= 0:
            raise ValueError("A physical source bracket could not be signed")
    if (1-u*u/(2*tlo))*(1-u*u/(2*thi)) <= 0:
        raise ValueError("Laguerre factor not bounded away from zero")
    return 2


def source_class(m):
    if m == 1:
        return "unit", 1
    owner = next((p for p in range(2,isqrt(m)+1) if m%p==0), m)
    rest, depth = m, 0
    while rest%owner == 0:
        rest //= owner
        depth += 1
    if rest > 1:
        return "multiple primes", owner
    if depth == 1:
        return "prime", owner
    return ("even depth" if depth%2 == 0 else "odd depth >=3"), owner


def grid_controls():
    # Compare symbolic coefficients of distinct Gaussian exponents, retaining the wave quotient.
    for period in (12, 30, 60, 210):
        groups = {}
        direct = Counter()
        for m in range(1, 2*period+8):
            label, owner = source_class(m)
            wave, slot = divmod(m,period)
            quotient, rem = divmod(m,owner)
            if period*wave+slot != owner*quotient+rem or not (0 <= slot < period and 0 <= rem < owner):
                raise ValueError("Invalid physical shear witness")
            for family, coefficient in (
                ("xi",1), ("chi4",m*(0,1,0,-1)[m%4]),
                ("chi12",1 if m%12 in (1,11) else -1 if m%12 in (5,7) else 0),
            ):
                atom = (family,m*m)
                direct[atom] += coefficient
                key = (wave, slot, quotient, rem, owner, label, m%4)
                groups.setdefault(key,Counter())[atom] += coefficient
        result = Counter()
        for chart in groups.values():
            result.update(chart)
        if direct != result:
            raise ValueError("FTDM grouping changed a signed Gaussian coefficient")
    return 4


def obstruction_controls(boxes):
    for family, radius, shrink, expected in (("xi",1125,440,(6,5)), ("chi4",435,110,(5,6))):
        coeffs, error, _ = disk_inputs(family, boxes[family], HIGH_SCALE, radius)
        mid = [(a+b)/2 for a,b in coeffs]
        start = [v*radius**k for k,v in enumerate(mid)]
        end = [v*(radius-shrink)**k for k,v in enumerate(jensen(mid[:14],13))]
        counts = (disk_count(start), disk_count(end))
        if counts != expected:
            raise ValueError("Winding obstruction changed")
        real_ratio = abs(sum((-1)**k*v for k,v in enumerate(start)))/error
        if family == "xi" and not F(414,1000) < real_ratio < F(415,1000):
            raise ValueError("Real-axis error budget control failed")
        print(f"{family} failed chart: reference winding {counts[0]} to {counts[1]}")


def circle_degree(bits):
    circle = bits*(1+8*(4*bits).bit_length())
    return circle, circle*(circle+1)


def relative_anchor(q, radius):
    """Integer majorants for growth, the common circle, and the required degree."""
    parity = int(q == 4)
    s = max(2, (isqrt(32*radius)+1)//2)
    while (2*s-1)**2 < 32*radius:
        s += 1
    s += (s+parity) % 2
    b = (s+parity)//2
    ceil_factor = (q*b+2)//3
    bits = 6 + b*(ceil_factor-1).bit_length()
    if q == 1:
        bits += (s*(s-1)//2-1).bit_length()
    return bits, *circle_degree(bits)


def family_disks():
    """Join the sector-safe degrees to a rigorous disk for every larger degree."""
    for family, q, height, constant in (
        ("xi", 1, F(3*10**12), F(5558691,10**6)),
        ("chi4", 4, F(10**8,4), F(28,5)),
        ("chi12", 12, F(10**8,12), F(28,5)),
    ):
        sector = sector_floor(q,height,constant)
        cap = height**2//2
        lo, hi = 1,cap
        if not relative_anchor(q,lo)[2] <= sector < relative_anchor(q,hi)[2]:
            raise ValueError("Binary-search endpoints do not bracket the degree")
        while hi-lo > 1:
            mid = (lo+hi)//2
            if relative_anchor(q,mid)[2] <= sector:
                lo = mid
            else:
                hi = mid
        if not (2*lo <= height**2 and relative_anchor(q,lo)[2] <= sector < relative_anchor(q,lo+1)[2]):
            raise ValueError("Failed last passing integer radius")
        transition = height//2
        if (height-transition)**2 <= 2*lo+F(1,4) or not shift_conditions(2*lo,transition):
            raise ValueError("Gap between the derivative-height and Bessel regimes")
        bits, _, degree = relative_anchor(q,cap)
        print(f"{family}: all-degree radius {lo}, sector {sector}, "
              f"shift split {transition}, height disk {cap}, height-disk B {bits}, starting degree {degree}")


def difference_egf(degree, order):
    """Taylor coefficients of exp(-t)(1+t/d)^d via (d+t)E'=-tE."""
    coeffs = [F(1)]
    for k in range(order):
        prev = coeffs[k-1] if k else 0
        coeffs.append(-(k*coeffs[k]+prev)/(degree*(k+1)))
    return coeffs


def difference_controls():
    count = 0
    for degree in (1,2,5,13,63):
        order = 22
        egf = difference_egf(degree,order)
        weights = jensen([1]*(order+1),degree)
        for k in range(order+1):
            direct = sum((-1)**(k-j)*comb(k,j)*weights[j] for j in range(k+1))
            if direct != factorial(k)*egf[k]:
                raise ValueError("Falling-weight difference mismatch")
            count += 1
    # Evaluate the normalized product at v=1 and under the degree functional.
    for d in (2,5,101):
        for alpha in ((F(3,5),F(-2),F(1,3)), (F(1,2),)*8):
            elem = raw = [F(1)]
            for a in alpha:
                elem = convolve(elem,[1,a])
                raw = convolve(raw,[1-a,a])
            egf = difference_egf(d,len(alpha))
            transformed = sum(c*factorial(k)*egf[k] for k,c in enumerate(elem))
            if sum(jensen(raw,d)) != transformed:
                raise ValueError("Normalized subproduct identity failed")
            count += 1
    for m in (8,16,32,64):
        d=m*m//2
        egf=difference_egf(d,m)
        re=sum((-1)**(k//2)*comb(m,k)*factorial(k)*egf[k] for k in range(0,m+1,2))
        im=sum((-1)**(k//2)*comb(m,k)*factorial(k)*egf[k] for k in range(1,m+1,2))
        if (re-1)**2+im**2 <= 1:
            raise ValueError("Relative-error obstruction missing")
        count += 1
    return count


def derivative_disk_controls():
    from sympy import expand, fraction, together
    x, y, a, b = symbols('x y a b', real=True)
    u = x-a
    denom = (u*u+(y-b)**2)*(u*u+(y+b)**2)
    imag = -(y-b)/(u*u+(y-b)**2)-(y+b)/(u*u+(y+b)**2)
    if expand(fraction(together(imag*denom+2*y*(u*u+y*y-b*b)))[0]) != 0:
        raise ValueError("Conjugate-pair barrier identity failed")
    # A new nonreal derivative pair and a multiple inherited pair.
    pair = (Z+9)**2+4
    g = Poly(pair*(Z+10),Z)
    q = g.diff()
    if q.count_roots() or q.as_expr().expand() != (3*(Z+9)**2+2*(Z+9)+4).expand():
        raise ValueError("Derivative-pair control failed")
    centered = Poly(q.as_expr().subs(Z,Z-9),Z)
    squared_radius = F(int(centered.TC()),int(centered.LC()))
    if not squared_radius < 4:
        raise ValueError("New derivative zeros outside the parent disk")
    if not Poly(pair**2*(Z+10),Z).diff().rem(Poly(pair,Z)).is_zero:
        raise ValueError("Inherited disk boundary failed")
    return 3


def main():
    boxes = json.loads((HERE/"disk_moments48.json").read_text())
    print(f"{root_controls()} exact full-polynomial disk tests")
    print(f"{grid_controls()} symbolic FTDM grids")
    print(f"{sum(critical_source_control(f,b) for f,b in boxes.items())} signed physical sources at actual criticals")
    obstruction_controls(boxes)
    print(f"{difference_controls()} exact relative-transform controls")
    print(f"{derivative_disk_controls()} exact derivative-disk checks")
    family_disks()


if __name__ == "__main__":
    main()
