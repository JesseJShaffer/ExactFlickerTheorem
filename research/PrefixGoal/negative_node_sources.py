"""Rational replay of the signed high-source estimates at negative Jensen nodes."""
import json
from fractions import Fraction as F
from math import factorial, floor
from pathlib import Path

from smooth_flicker_replay import add, character, decimal_band, mul, pi_bounds, scale

UNIT = 2**192
DEGREE = 2**20
STEP = 32
END = 24


def ceil(x):
    return -(-x.numerator // x.denominator)


def grid(lo, hi):
    return F(floor(lo*UNIT), UNIT), F(ceil(hi*UNIT), UNIT)


def exp_at(t):
    """Enclose exp(t) by positive Taylor terms and six outward squarings."""
    v = abs(t)/64
    assert v <= 1
    a, b = grid(v, v)
    lstep, rstep = int(a*UNIT), int(b*UNIT)
    lo = hi = lterm = rterm = UNIT
    for j in range(1, 33):
        lterm = lterm*lstep//(UNIT*j)
        rterm = -(-(rterm*rstep)//(UNIT*j))
        lo += lterm
        hi += rterm
    hi += 2*(-(-(rterm*rstep)//(UNIT*33)))
    for _ in range(6):
        lo = lo*lo//UNIT
        hi = -(-(hi*hi)//UNIT)
    if t < 0:
        return grid(F(UNIT, hi), F(UNIT, lo))
    return F(lo, UNIT), F(hi, UNIT)


def exp_box(t):
    return exp_at(t[0])[0], exp_at(t[1])[1]


def reciprocal(v):
    assert v[0] > 0
    return 1/v[1], 1/v[0]


def jensen_at(w):
    """Actual falling weights at degree 2^20, with a decreasing alternating tail."""
    lo = hi = lterm = rterm = UNIT
    sign = 1
    for j in range(151):
        num = (DEGREE-j)*w.numerator**2
        den = DEGREE*w.denominator**2*(2*j+1)*(2*j+2)
        lterm = lterm*num//den
        rterm = -(-(rterm*num)//den)
        sign = -sign
        if j == 150:
            assert num < den and sign == -1
            lo -= rterm
        elif sign < 0:
            lo, hi = lo-rterm, hi-lterm
        else:
            lo, hi = lo+lterm, hi+rterm
    return F(lo, UNIT), F(hi, UNIT)


def normalized_source(q, x, v):
    # v=2Xu. Normalize the actual positive source by its value at u=0.
    alpha, beta = {1: (F(9, 2), F(3, 2)), 4: (F(3, 2), 0), 12: (F(1, 2), 0)}[q]
    y = scale(reciprocal(x), v)
    ey = exp_box(y)
    exponent = add(scale(y, alpha/2), scale(mul(x, add(ey, (-1, -1))), -1))
    value = exp_box(exponent)
    if beta:
        numerator = add((1, 1), scale(reciprocal(mul(x, ey)), -beta))
        denominator = add((1, 1), scale(reciprocal(x), -beta))
        value = mul(value, mul(numerator, reciprocal(denominator)))
    return grid(*value)


def midpoint_rows():
    sites = [(F(2*j+1, 2*STEP), jensen_at(F(3*(2*j+1), 2*STEP))) for j in range(STEP*END)]
    result = {}
    for q, m in ((1, 8), (4, 27), (12, 125)):
        x = scale(pi_bounds(), F(m*m, q))
        assert x[0] > 128 and 36*x[1]**2 <= DEGREE*min(x[0], x[0]**2/8192)
        total = (0, 0)
        for v, poly in sites:
            total = add(total, mul(normalized_source(q, x, v), poly))
        total = scale(total, F(1, STEP))
        assert total[1]-total[0] < F(1, 10**13)
        # Geometric midpoint remainder < (34/24)(16/5) step^2.
        # Beyond v=24 the integral is at most (8/5)e^-15.
        error = F(34*16, 24*5*STEP**2) + F(8, 5)*exp_at(F(-15))[1]
        assert total[0] > error
        result[q] = {"first_source": m, "physical_sign": character(q, m),
                     "normalized_unsigned_integral_units_1e-6":
                         decimal_band(total[0]-error, total[1]+error, 6)}
    return result


def analytic_constants():
    # J <= (a/2X) times this integral of a polynomial against exp(-t/2).
    poly = {0: F(2), 1: F(2), 2: F(1)+F(2, 16), 3: F(2, 16), 4: F(1, 256)}
    integral = sum(c*2**(j+1)*factorial(j) for j, c in poly.items())
    assert integral == 45
    assert F(320*23, 4)*F(2, 8192) < F(1, 2)
    assert 1/F(1280) - 1/F(4096) > F(1, 2048)
    r = 3*F(1, 2**30)
    assert F(3840*4, 3)*r/(1-r) < F(1, 16)
    assert F(6, 5)**6 < 3
    for d in (1, 2, 7, 24):
        c = F(1)
        for j in range(d+1):
            nxt = -c*F(d-j, d*(2*j+1)*(2*j+2))
            assert (2*j+2)*(2*j+1)*nxt + (1-F(j, d))*c == 0
            c = nxt
    return int(integral)


def full_critical_spans():
    moments = json.loads(Path(__file__).with_name("disk_moments48.json").read_text())
    out = {}
    for name, q, ell in (("xi", 1, 2), ("chi4", 4, 3), ("chi12", 12, 5)):
        for d, n in ((13, 0), (32, 0), (16, 31), (48, 0)):
            g = moments[name]
            span = d*(d-1)*F(g[n+d-2][1], g[n+d-1][0])
            k = 1
            while True:
                m = ell**k
                xl = pi_bounds()[0]*m**2/q
                if m >= 5*q and (n+1)*span <= 9*xl**2/8:
                    break
                k += 1
            out[f"{name}/{d}/{n}"] = {"order": k, "first_source": m,
                                      "upper_squared_frequency": ceil(span)}
    return out


if __name__ == '__main__':
    print(json.dumps({"derivative_majorant_integral": analytic_constants(),
                      "direct_jensen_midpoints": midpoint_rows(), "degree": DEGREE,
                      "frequency_over_first_source_X": 6,
                      "critical_span_controls": full_critical_spans()}, indent=2, sort_keys=True))
