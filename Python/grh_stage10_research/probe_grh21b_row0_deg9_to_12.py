#!/usr/bin/env python3
"""
Pure-stdlib (decimal) pre-flight probe for GRH21-B:
Row-0 Higher-Degree Jensen Hyperbolicity for d = 9, 10, 11, 12 (Nonic through Dodecic)
on our 3 flagship L-functions:
  1. Riemann xi(s)
  2. Dirichlet L(s, chi_{-4})
  3. Dirichlet L(s, chi_{+12})
Uses high-precision Decimal moments + Durand-Kerner complex root finding (stdlib only!)
to locate all d real roots of J^{d,0} and verify candidate rational sign-alternation nodes!
"""
import math
from decimal import Decimal, getcontext

getcontext().prec = 60


def dec_pi():
    def atan(inv_x):
        inv_x = Decimal(inv_x)
        term = Decimal(1) / inv_x
        total = term
        inv_x2 = inv_x * inv_x
        k = 1
        while True:
            term = -term / inv_x2
            delta = term / (2 * k + 1)
            if delta == 0:
                break
            total += delta
            k += 1
        return total
    return 4 * (4 * atan(5) - atan(239))


PI = dec_pi()


def phi_xi(u):
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = PI * e2u
    s = Decimal(0)
    for k in range(1, 8):
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(140):
            break
        s += (Decimal(4) * xk2 * xk2 - Decimal(6) * xk2) * (-xk2).exp()
    return Decimal(2) * e05u * s


def phi_chi4(u):
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(4)) * e2u
    s = Decimal(0)
    for k in range(1, 16, 2):
        c = 1 if (k % 4 == 1) else -1
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(140):
            break
        s += Decimal(c * k) * (-xk2).exp()
    return e15u * s


def phi_chi12(u):
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = (PI / Decimal(12)) * e2u
    s = Decimal(0)
    for k in range(1, 24):
        r = k % 12
        if r == 1 or r == 11:
            c = 1
        elif r == 5 or r == 7:
            c = -1
        else:
            continue
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(140):
            break
        s += Decimal(c) * (-xk2).exp()
    return e05u * s


def simpson_moms(phi_fn, B, N, m=13):
    h = Decimal(str(B)) / Decimal(2 * N)
    moms = [Decimal(0)] * m
    for i in range(2 * N + 1):
        u = h * Decimal(i)
        w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        ph = phi_fn(u)
        u2 = u * u
        pw = Decimal(1)
        for k in range(m):
            moms[k] += w * pw * ph
            pw *= u2
    sc = h / Decimal(3)
    return [v * sc for v in moms]


def jensen_coeffs_monic_scaled(moms, d):
    """Return coefficients c_k of P(X) = sum_{k=0}^d C(d,k) * gamma_k * X^k (normalized so c_d = 1),
    where gamma_k = (k! / (2k)!) * M_k."""
    gammas = [Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) * moms[k] for k in range(d + 1)]
    raw = [Decimal(math.comb(d, k)) * gammas[k] for k in range(d + 1)]
    return [c / raw[d] for c in raw]


def poly_eval_dec(coeffs, x):
    """Horner evaluation at Decimal x for coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d."""
    acc = Decimal(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_eval_cpx(coeffs_f, z):
    acc = 0j
    for c in reversed(coeffs_f):
        acc = acc * z + c
    return acc


def find_roots_real_dec(coeffs):
    """Find all d real roots of monic polynomial coeffs[0..d] using float Durand-Kerner
    followed by high-precision Decimal Newton polishing."""
    d = len(coeffs) - 1
    cf = [float(c) for c in coeffs]
    # Cauchy root bound
    R = 1.0 + max(abs(c) for c in cf[:-1])
    # Initial guesses on negative real axis shifted slightly into C
    roots = [(-R * (k + 0.5) / d) + 0.1j * ((k % 3) - 1 + 0.3) for k in range(d)]
    for _ in range(500):
        max_step = 0.0
        for i in range(d):
            val = poly_eval_cpx(cf, roots[i])
            denom = 1.0 + 0j
            for j in range(d):
                if j != i:
                    denom *= (roots[i] - roots[j])
            step = val / denom
            roots[i] -= step
            max_step = max(max_step, abs(step))
        if max_step < 1e-13:
            break
    # Polish each real root in Decimal using Newton
    dcoeffs = [Decimal(k) * coeffs[k] for k in range(1, d + 1)]
    polished = []
    for r in roots:
        if abs(r.imag) > 1e-4:
            return None, roots
        x = Decimal(f"{r.real:.15e}")
        for _ in range(40):
            fx = poly_eval_dec(coeffs, x)
            dfx = poly_eval_dec(dcoeffs, x)
            if dfx == 0:
                break
            dx = fx / dfx
            x -= dx
            if abs(dx) < Decimal("1e-45"):
                break
        polished.append(x)
    polished.sort()
    return polished, roots


def pick_rational_nodes(roots, coeffs, max_den=20):
    """Pick rational nodes r_0 > r_1 > ... > r_d = 0 so that -r_j strictly interlace roots."""
    # roots are sorted ascending: r_min = roots[0] < roots[1] < ... < roots[d-1] < 0
    # Wait: positive magnitudes are m_0 > m_1 > ... > m_{d-1} > 0 where m_i = -roots[i].
    mags = [-r for r in roots]  # strictly decreasing!
    d = len(mags)
    # Build (p, q) for j = 0..d:
    # j=0: > mags[0]; j=1..d-1: in (mags[j], mags[j-1]); j=d: (0, 1)
    nodes = []
    # j = 0: pick integer ceil(mags[0]) + 4
    p0 = int(mags[0]) + 4
    nodes.append((p0, 1))
    for j in range(1, d):
        lo = mags[j]
        hi = mags[j - 1]
        mid = (lo + hi) / Decimal(2)
        best = None
        for q in range(1, max_den + 1):
            p = int((mid * Decimal(q)).to_integral_value())
            val = Decimal(p) / Decimal(q)
            if lo < val < hi:
                # margin from both roots
                dist = min(val - lo, hi - val)
                if best is None or dist > best[0] * Decimal("1.05"):
                    best = (dist, p, q)
                    if q <= 4 and dist > (hi - lo) / Decimal(4):
                        break
        assert best is not None, f"Failed to find rational in ({lo}, {hi})"
        nodes.append((best[1], best[2]))
    nodes.append((0, 1))
    # Evaluate condition number = max_j (sum_k |term_k|) / |sum_k term_k|
    max_cond = Decimal(0)
    min_rel = Decimal(1)
    for j, (p, q) in enumerate(nodes):
        x = -Decimal(p) / Decimal(q)
        pos_sum = Decimal(0)
        tot = Decimal(0)
        xp = Decimal(1)
        for k, c in enumerate(coeffs):
            t = c * xp
            pos_sum += abs(t)
            tot += t
            xp *= x
        expected_sign = 1 if ((d - j) % 2 == 0) else -1
        # Wait: check sign of P(-p/q) * (-1)^d ...
        # At x = 0 (j = d): P(0) = c_0 > 0, (d-d)=0 even => > 0!
        # At j = d-1 (1 root crossed): < 0!
        # So sign of P(-p/q) is (-1)^{d - j}!
        assert (tot > 0 and expected_sign == 1) or (tot < 0 and expected_sign == -1), \
            f"Sign mismatch at d={d}, j={j}: tot={tot}, exp={expected_sign}"
        cond = pos_sum / abs(tot)
        rel = abs(tot) / pos_sum
        if cond > max_cond:
            max_cond = cond
        if rel < min_rel:
            min_rel = rel
    return nodes, float(max_cond), float(min_rel)


def analyze_lfun(name, phi_fn, B, N):
    print(f"\n=== {name} (B={B}, N={N}) ===")
    moms = simpson_moms(phi_fn, B, N, m=13)
    for k in range(13):
        print(f"  M_{k:2d} = {moms[k]:.14e}")
    for d in [9, 10, 11, 12]:
        coeffs = jensen_coeffs_monic_scaled(moms, d)
        roots, raw = find_roots_real_dec(coeffs)
        if roots is None:
            print(f"  d={d}: FAILED TO FIND ALL REAL ROOTS: {raw}")
            continue
        nodes, max_cond, min_rel = pick_rational_nodes(roots, coeffs)
        log10_cond = math.log10(max_cond)
        print(f"  d={d:2d}: ALL {d} REAL ROOTS! log10(cond)={log10_cond:5.2f} (min_rel={min_rel:.2e})")
        print(f"       roots = {[round(float(r), 4) for r in roots]}")
        print(f"       nodes = {nodes}")


def main():
    analyze_lfun("Riemann xi(s)", phi_xi, B=1.8, N=250)
    analyze_lfun("Dirichlet L(s, chi_{-4})", phi_chi4, B=2.7, N=300)
    analyze_lfun("Dirichlet L(s, chi_{+12})", phi_chi12, B=3.1, N=300)


if __name__ == "__main__":
    main()
