"""Exact controls for the reverse SmoothFlicker construction. Run with python3 -B."""
import json
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

from rail_physical_sources import division_profile


def character(q, m):
    if gcd(q, m) > 1:
        return 0
    if q == 1:
        return 1
    return 1 if m % q in ((1,) if q == 4 else (1, 11)) else -1


def mobius(n):
    value = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            value = -value
            if n % d == 0:
                return 0
        d += 1
    return value if n == 1 else -value


def power_dilations(q, k, horizon):
    # The clip is on the physical source m=d^k a. The derivative factor for xi
    # is evaluated at that same source on either side of the identity.
    power = int(q == 4)
    full = [character(q, n) * n**power for n in range(horizon + 1)]
    mu = [0] + [mobius(n) for n in range(1, horizon + 1)]
    core = [0] + [full[n] if all(depth < k for _, depth in division_profile(n)) else 0
                  for n in range(1, horizon + 1)]
    recovered = [0] * (horizon + 1)
    stripped = [0] * (horizon + 1)
    for d in range(1, horizon + 1):
        stride = d**k
        if stride > horizon:
            break
        factor = character(q, d)**k * stride**power
        for a in range(1, horizon // stride + 1):
            address = a*stride
            recovered[address] += factor * core[a]
            stripped[address] += mu[d] * factor * full[a]
    assert recovered[1:] == full[1:] and stripped == core
    ell = {1: 2, 4: 3, 12: 5}[q]
    assert next((n for n in range(1, horizon+1) if full[n] != core[n]), None) == (
        ell**k if ell**k <= horizon else None)


def eta_coefficients(p, order):
    q, step = (12, 24) if p == 1 else (4, 8)
    expected = [0] * (order + 1)
    for m in range(1, isqrt(step*order + 1) + 1):
        if gcd(m, q) == 1:
            assert (m*m-1) % step == 0
            expected[(m*m-1)//step] = character(q, m) * (m if p == 3 else 1)
    product = [1] + [0] * order
    divisor_sums = [0] * (order + 1)
    for k in range(1, order + 1):
        for _ in range(p):
            for j in range(order, k-1, -1):
                product[j] -= product[j-k]
        for j in range(k, order + 1, k):
            divisor_sums[j] += k
    assert product == expected
    for n in range(1, order + 1):
        assert n*expected[n] == -p*sum(divisor_sums[k]*expected[n-k] for k in range(1, n+1))
    return order


def atan_bounds(x):
    total = sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(24))
    return total, total + x**49/49


def pi_bounds():
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    lo, hi = F(3141592653589793, 10**15), F(3141592653589794, 10**15)
    assert lo < 16*a - 4*d <= 16*b - 4*c < hi
    return lo, hi


def exp_bounds(x):
    assert 0 < x < 7
    term = total = F(1)
    for k in range(1, 65):
        term *= x/k
        total += term
    return total, total + term*x/65 / (1-x/66)


def decimal_band(lo, hi, places=12):
    scale = 10**places
    a = lo*scale
    b = hi*scale
    return [a.numerator//a.denominator, -(-b.numerator//b.denominator)]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, factor):
    return tuple(sorted((a[0]*factor, a[1]*factor)))


def mul(a, b):
    corners = [i*j for i in a for j in b]
    return min(corners), max(corners)


def polynomial(coeffs, z):
    value = (0, 0)
    for c in reversed(coeffs):
        value = add((c, c), mul(value, z))
    return value


def euler_polynomials(offset):
    # (z d/dz + offset)^j exp(-z) divided by exp(-z).
    rows = [[1]]
    for _ in range(4):
        p = rows[-1]
        rows.append([(j+offset)*c-d for j, (c, d) in enumerate(zip(p+[0], [0]+p))])
    assert max(sum(map(abs, p)) for p in rows) <= 64
    return rows


def tail_error(x_min, first):
    z = x_min*(first**2-1)
    assert z >= 4 and F(256)*(F(3, 8)**(x_min*(2*first+1))) < F(1, 2)
    return 256 * first**4 * z**4 * F(3, 8)**z


def xi_log_derivatives(x, exp_neg_x, first_omitted, jets):
    t, b = jets
    error = tail_error(3, first_omitted)
    h = []
    inv = (F(3, 2)/x[1], F(3, 2)/x[0])
    for j in range(5):
        value = add((int(j == 0),)*2, scale(inv, -(-1)**j))
        for m in range(2, first_omitted):
            d = m*m-1
            z = scale(x, d)
            weight = (exp_neg_x[0]**d, exp_neg_x[1]**d)
            term = add(scale(polynomial(t[j], z), m**4),
                       scale(mul(inv, polynomial(b[j], z)), -m*m))
            value = add(value, mul(weight, term))
        h.append(add(value, (-error, error)))
    assert h[0][0] > 0
    inverse = (1/h[0][1], 1/h[0][0])
    h1, h2, h3, h4 = [mul(v, inverse) for v in h[1:]]
    h11 = mul(h1, h1)
    second = add(h2, scale(h11, -1))
    fourth = add(add(h4, scale(mul(h1, h3), -4)), scale(mul(h2, h2), -3))
    fourth = add(add(fourth, scale(mul(h11, h2), 12)), scale(mul(h11, h11), -6))
    return second, fourth


def xi_curvature():
    jets = euler_polynomials(0), euler_polynomials(-1)
    # Outward rounded samples of exp(-j/64), then monotonic intervals between samples.
    grid, unit = 64, 2**96
    el, eh = exp_bounds(F(1, grid))
    left, right = unit, unit
    nodes = []
    for _ in range(12*grid + 1):
        nodes.append((F(left, unit), F(right, unit)))
        left = int(left/eh)
        upper = right/el
        right = -(-upper.numerator//upper.denominator)
    slack = []
    for j in range(3*grid, 12*grid):
        x = (F(j, grid), F(j+1, grid))
        exp_neg_x = (nodes[j+1][0], nodes[j][1])
        _, fourth = xi_log_derivatives(x, exp_neg_x, 4, jets)
        slack.append(x[0]/2 - fourth[1])
    assert min(slack) > 0
    # Above 12 all four normalized derivatives have magnitude < 1/5.
    cap = F(1, 5)
    assert (F(1, 8) + tail_error(12, 2))/F(7, 8) < cap
    assert cap + 7*cap**2 + 12*cap**3 + 6*cap**4 < 1
    x = pi_bounds()
    q = 1/exp_bounds(x[1])[1], 1/exp_bounds(x[0])[0]
    second, _ = xi_log_derivatives(x, q, 5, jets)
    psi = scale(add(x, scale(second, -1)), 2)
    return {"compact_cells": len(slack),
            "certified_cell_slack_floor_milli": int(min(slack)*1000),
            "psi_zero_units_1e-12": decimal_band(*psi),
            "cut_units_1e-12": decimal_band(1/(4*psi[1]), 1/(4*psi[0]))}


def curvature_thresholds():
    pi_lo, pi_hi = pi_bounds()
    q_lo = 1/exp_bounds(2*pi_hi)[1]
    q_hi = 1/exp_bounds(2*pi_lo)[0]
    assert q_hi < F(1, 500)
    lo, hi = pi_lo/6, pi_hi/6
    for k in range(1, 9):
        alpha = sum(F(1, d) for d in range(1, k+1) if k % d == 0)
        v, w = 2*k*pi_lo, 2*k*pi_hi
        lo += 2*alpha*(v*v-v)*q_lo**k
        hi += 2*alpha*(w*w-w)*q_hi**k
    hi += F(196*9**3, 500**9)
    # (v d/dv)^j exp(-v) = P_j(v) exp(-v).
    coeff = [1]
    for _ in range(4):
        coeff = [j*c-d for j, (c, d) in enumerate(zip(coeff+[0], [0]+coeff))]
    assert coeff == [0, -1, 7, -6, 1]
    return {"psi_zero": decimal_band(lo, hi),
            "chi12_cut": decimal_band(1/(4*hi), 1/(4*lo)),
            "chi4_cut": decimal_band(1/(12*hi), 1/(12*lo))}


def strip_error_bits(n, q=12):
    # pi > 3 and log(2) < 7/10 by exp(7/10)>2.
    assert n >= 3
    loss = {1: 7, 4: 11, 12: 14}[q]
    assert 1 + F(7, 10) + F(7, 10)**2/2 + F(7, 10)**3/6 > 2
    inv_c = F(2*q, 3)
    assert 160*(inv_c+F(1, 2))*inv_c < 2**loss
    return 3*n*n*10//(4*q*7) - loss


def packet_disk(q, first):
    n = first-1
    height = F(3*first**2, 4*q) - F(3, 2)
    inv_c = F(2*q, 3)
    bound = 320*(inv_c/first**2 + F(7, 20))*inv_c
    loss = 0
    while 2**loss < bound:
        loss += 1
    assert n >= 4 and height > 0
    return {"squared_variable_radius": int(height**2),
            "absolute_error_below_two_to_minus": 3*n*n*10//(8*q*7) - loss}


def first_source_error(q, m):
    # Bound all later weights relative to the smoothed first omitted source.
    exponent = {1: 4, 4: 1, 12: 0}[q]
    coefficient = F(4, 3) if q == 1 else F(1)
    stride_bits = 31*(2*m+1)//(14*q)
    prefactor = (1+F(1, m))**exponent
    ratio = prefactor / 2**stride_bits
    assert ratio < F(1, 2) and coefficient*ratio/(1-ratio) < 1
    loss = 0
    while 2**loss < 2*coefficient*prefactor:
        loss += 1
    return {"physical_sign": character(q, m), "relative_error_below_two_to_minus": stride_bits-loss}


def overlap_onsets(q, primes):
    target = (primes[0]*primes[1])**3
    for n in range(1, target + 1):
        owners = [p for p, depth in division_profile(n) if depth >= 3 and character(q, p)]
        if n == target:
            assert owners == list(primes)
        else:
            assert len(owners) < 2
    assert character(q, target) != 0
    return {"first_two_owner_source": target, **packet_disk(q, target),
            "next_source_control": first_source_error(q, target)}


def variance_margins(family, curvature_over_pi, bands):
    pi_lo, pi_hi = pi_bounds()
    shares = []
    for n in range(len(bands)-3):
        b = F(2*n+1, 2)
        g0, g1, g2, g3 = bands[n:n+4]
        deficit_lo = 1 - F(g0[1]*g2[1], g1[0]**2)
        deficit_hi = 1 - F(g0[0]*g2[0], g1[1]**2)
        var_lo = (16*(b+1)*(b+2)*F(g3[0], g1[1])
                  - (4*(b+1)*F(g2[1], g1[0]))**2)
        var_hi = (16*(b+1)*(b+2)*F(g3[1], g1[0])
                  - (4*(b+1)*F(g2[0], g1[1]))**2)
        lower = curvature_over_pi*pi_lo*var_lo/(b+1)
        upper = curvature_over_pi*pi_hi*var_hi/(b+1)
        assert 0 < lower <= upper < deficit_lo <= deficit_hi, (family, n)
        shares.append((lower/deficit_hi, upper/deficit_lo))
    return {"shifts_checked": len(shares),
            "share_range_units_1e-6": decimal_band(min(s[0] for s in shares),
                                                   max(s[1] for s in shares), 6)}


def main():
    moments = json.loads(Path(__file__).with_name("disk_moments48.json").read_text())
    orders = [1, 2, 3, 4, 5, 6, 12, 13]
    for q in (1, 4, 12):
        for k in orders:
            power_dilations(q, k, 4096)
    result = {"power_dilations": {"source_horizon": 4096, "conductors": [1, 4, 12], "orders": orders},
              "k_free_strip_bits": {q: {k: strip_error_bits(ell**k-1, q) for k in (3, 4, 5)}
                                    for q, ell in ((1, 2), (4, 3), (12, 5))},
              "cubic_packet_all_degree_disks": {
                  q: {**packet_disk(q, ell**3), "next_source_control": first_source_error(q, ell**3)}
                  for q, ell in ((1, 2), (4, 3), (12, 5))},
              "single_cubic_owner_all_degree_disks": {
                  q: overlap_onsets(q, primes) for q, primes in ((1, (2, 3)), (4, (3, 5)), (12, (5, 7)))},
              "eta_powers_through_degree": {p: eta_coefficients(p, 512) for p in (1, 3)},
              "threshold_units_1e-12": curvature_thresholds(),
              "xi_log_curvature": xi_curvature(),
              "variance_lower_bound_fraction_of_turan_deficit": {
                  f: variance_margins(f, c, moments[f])
                  for f, c in (("chi12", F(1, 9)), ("chi4", F(1, 3)), ("xi", F(2, 3)))},
              "strip_absolute_error_below_two_to_minus": {n: strip_error_bits(n) for n in (32, 64, 128)}}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
