#!/usr/bin/env python3
"""
Pure-stdlib (decimal prec=60) pre-flight probe for:
  1. GRH12: Sign-alternation hyperbolicity of Row-0 Degree d = 4, 5, 6, 7, 8 Jensen
     polynomials J^{d,0}(X) for BOTH L(s, chi_{-4}) and Riemann xi(s)!
     Computes exact roots, optimal simple rational sample points x_0 < ... < x_d,
     and exact condition numbers (required relative precision on M_0..M_d).
  2. GRH10b: Unconditional All-n Degree-3 Cubic Jensen Hyperbolicity for Riemann xi(s)
     via Brascamp-Lieb MGF concentration tail (mirroring GRH10 for chi_{-4}).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 60

# High-precision pi (55 digits)
PI = Decimal("3.141592653589793238462643383279502884197169399375105820974944592")
D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)


def phi_chi4(u: Decimal) -> Decimal:
    x = (PI / Decimal(4)) * (D2 * u).exp()
    s = D0
    for k in range(25):
        m = 2 * k + 1
        term = Decimal((-1) ** k * m) * (-(x * Decimal(m * m))).exp()
        s += term
        if abs(term) < Decimal("1e-52"):
            break
    return Decimal(4) * (Decimal("1.5") * u).exp() * s


def phi_xi(u: Decimal) -> Decimal:
    x0 = PI * (D2 * u).exp()
    s = D0
    for m in range(1, 20):
        x = x0 * Decimal(m * m)
        term = (Decimal(4) * x * x - Decimal(6) * x) * (-x).exp()
        s += term
        if abs(term) < Decimal("1e-52"):
            break
    return D2 * (Decimal("0.5") * u).exp() * s


def simpson_moments(phi_fn, max_k: int, B: Decimal, N: int):
    h = B / Decimal(2 * N)
    vals = [phi_fn(Decimal(i) * h) for i in range(2 * N + 1)]
    M = []
    for k in range(max_k + 1):
        tot = D0
        for i in range(2 * N + 1):
            w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
            u = Decimal(i) * h
            upow = D1 if k == 0 else (u ** (2 * k))
            tot += Decimal(w) * upow * vals[i]
        M.append(tot * h / Decimal(3))
    return M


def jensen_coeffs_row0(M, d: int):
    g = [Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) * M[k] for k in range(d + 1)]
    c = [Decimal(math.comb(d, k)) * g[k] for k in range(d + 1)]
    return c, g


def eval_poly_and_cond(c, x: Decimal):
    val = D0
    abssum = D0
    xp = D1
    for ck in c:
        term = ck * xp
        val += term
        abssum += abs(term)
        xp *= x
    return val, abssum


def durand_kerner_real_roots(c):
    # c[0] + c[1] x + ... + c[d] x^d; normalize to monic
    d = len(c) - 1
    monic = [ck / c[d] for ck in c]

    def eval_c(z: complex) -> complex:
        res = 0j
        for ck in reversed(monic):
            res = res * z + float(ck)
        return res

    # Initial distinct complex guesses on circle
    r0 = 1.0 + max(abs(float(ck)) for ck in monic[:-1])
    zs = [r0 * complex(math.cos(2 * math.pi * k / d + 0.13), math.sin(2 * math.pi * k / d + 0.13)) for k in range(d)]
    for _ in range(400):
        new_zs = []
        for i in range(d):
            den = 1.0 + 0j
            for j in range(d):
                if i != j:
                    den *= (zs[i] - zs[j])
            new_zs.append(zs[i] - eval_c(zs[i]) / den)
        zs = new_zs
    # Refine real roots in 60-digit Decimal via Newton!
    roots = []
    for z in sorted(zs, key=lambda w: w.real):
        if abs(z.imag) > 1e-6:
            return None
        r = Decimal(f"{z.real:.15f}")
        for _ in range(30):
            f = D0
            df = D0
            xp = D1
            for k, ck in enumerate(c):
                f += ck * xp
                if k >= 1:
                    df += Decimal(k) * ck * (r ** (k - 1))
                xp *= r
            if df == 0:
                break
            step = f / df
            r -= step
            if abs(step) < Decimal("1e-50"):
                break
        roots.append(r)
    return sorted(roots)


def probe_grh12():
    print("=== PROBE GRH12: ROW-0 DEGREE d = 4..8 SIGN-ALTERNATION HYPERBOLICITY ===")
    for name, phi_fn, B, N in [
        ("chi_{-4}", phi_chi4, Decimal("2.4"), 240),
        ("xi", phi_xi, Decimal("1.4"), 240),
    ]:
        print(f"\n[{name}] (B={B}, N={N})")
        M = simpson_moments(phi_fn, 8, B, N)
        for k in range(6):
            print(f"  M_{k} = {M[k]:.16e}")
        for d in range(4, 9):
            c, _ = jensen_coeffs_row0(M, d)
            roots = durand_kerner_real_roots(c)
            if roots is None:
                print(f"  d={d}: NON-REAL ROOT DETECTED!")
                continue
            pts = [roots[0] - D1]
            for j in range(d - 1):
                # Pick a clean short rational near midpoint
                mid = (roots[j] + roots[j + 1]) / D2
                frac = Fraction(float(mid)).limit_denominator(1000)
                pts.append(Decimal(frac.numerator) / Decimal(frac.denominator))
            pts.append(D0)  # all roots are negative so 0 > roots[-1]!
            # Ensure pts[0] is clean integer < roots[0]
            pts[0] = Decimal(math.floor(float(roots[0])) - 1)
            max_cond = D0
            signs_ok = True
            conds = []
            for j, x in enumerate(pts):
                v, a = eval_poly_and_cond(c, x)
                expected_sign = 1 if ((d - j) % 2 == 0) else -1
                if (v > 0 and expected_sign < 0) or (v < 0 and expected_sign > 0):
                    signs_ok = False
                cond = a / abs(v)
                conds.append(float(cond))
                if cond > max_cond:
                    max_cond = cond
            print(
                f"  d={d}: signs_ok={signs_ok}, max_point_cond={float(max_cond):.2f}, "
                f"need rel_err < {float(D1 / (D2 * max_cond)):.3e}"
            )
            if d <= 6:
                print(f"       roots = {[f'{float(r):.6f}' for r in roots]}")
                q_strs = [str(Fraction(float(x)).limit_denominator(1000)) for x in pts]
                print(f"       clean rationals = {q_strs}")
                print(f"       point conds     = {[f'{cc:.1f}' for cc in conds]}")


def probe_grh10b_xi_alln():
    print("\n=== PROBE GRH10b: RIEMANN xi(s) CURVATURE & BL-MGF TAIL ANALYSIS ===")
    # Check -L_xi''(u) vs 4 pi e^{2u} numerically via 2nd central diff
    h = Decimal("1e-7")
    print("  Checking -L_xi''(u) vs 4 pi e^{2u}:")
    for u_str in ["0.0", "0.1", "0.2", "0.5", "0.8", "1.0", "1.5"]:
        u = Decimal(u_str)
        if u == 0:
            d2 = -(Decimal(2) * phi_xi(h).ln() - Decimal(2) * phi_xi(D0).ln()) / (h * h)
        else:
            d2 = -(phi_xi(u + h).ln() - D2 * phi_xi(u).ln() + phi_xi(u - h).ln()) / (h * h)
        ref = Decimal(4) * PI * (D2 * u).exp()
        # Also check exact leading term 4 x (1 + 6/(2x-3)^2)
        x = PI * (D2 * u).exp()
        lead = Decimal(4) * x * (D1 + Decimal(6) / ((D2 * x - Decimal(3)) ** 2))
        print(
            f"    u={u_str:>3s}: -L''(u)={float(d2):10.4f}, lead={float(lead):10.4f}, "
            f"4pi e^{{2u}}={float(ref):10.4f}, ratio(-L''/4pi e^{{2u}})={float(d2/ref):.6f}"
        )

    # Check Cramér-Rao + BL-MGF tail jump bound for xi(s)!
    # For xi(s):
    #   L_xi'(u) = -2x + 4.5 + 6/(2x-3) + (log(1+R))'(u)
    #   Wait: let's check sign & bounds on (-L_xi')(u) and (-L_xi'')(u)!
    print("\n  Checking exact bounds on (-L_xi')(u) - (2x - 4.5) and (-L_xi'')(u) - 4x:")
    for u_str in ["0.01", "0.1", "0.3", "0.5", "0.8", "1.0", "1.5"]:
        u = Decimal(u_str)
        x = PI * (D2 * u).exp()
        d1 = -(phi_xi(u + h).ln() - phi_xi(u - h).ln()) / (D2 * h)
        d2 = -(phi_xi(u + h).ln() - D2 * phi_xi(u).ln() + phi_xi(u - h).ln()) / (h * h)
        # Note: for u >= 0, x >= pi ~ 3.1416, 2x - 3 >= 3.283.
        # Compare d1 vs 2x - 4.5 and d2 vs 4x!
        print(
            f"    u={u_str:>4s} (x={float(x):6.2f}): -L'-(2x-4.5)={float(d1 - (D2*x - Decimal('4.5'))):+.6f}, "
            f"-L''-4x={float(d2 - Decimal(4)*x):+.6f}"
        )

    # Check exact BL-MGF jump bound for xi at n = 10, 20, 30, 40, 50, 60, 75, 100!
    print("\n  Testing exact Cramér-Rao + BL-MGF jump bound for xi(s):")
    # Recall for chi_{-4}:
    #   V_n(u) = -2n log u - log Phi(u), V_n''(u) >= 2n/u^2 + 4 pi e^{2u} >= c_n.
    #   IBP: 2n + 1 = E[u (-L'(u))] <= E[u (2 pi e^{2u} - 4.5)]? Wait: -L'(u) <= 2x - 4.5!
    #   Wait: let's verify -L'(u) <= 2x - 4.5 AND -L''(u) >= 4x AND -L''(u) <= 4x + C!
    #   If 4x <= -L''(u) <= 4x + 8 (say, at u=0: 4x + 7.2), then:
    #   Cramér-Rao: R_n >= 4 / ((2n+1) + E[u^2 (-L''(u))])!
    #   Wait: E[u^2 (-L''(u))] <= E[u^2 (4x + 8)] = 2 E[u (u * 2x)] + 8 y_n
    #   Look at IBP for E[u^2 * 2x]:
    #   Since -L'(u) = 2x - 4.5 - eps(u) with 0 <= eps(u) <= 2,
    #   E[u^2 * 2x] = E[u^2 (-L'(u))] + 4.5 y_n + E[u^2 eps(u)] <= E[u^2 (-L'(u))] + 6.5 y_n.
    #   Wait: E[u^2 (-L'(u))] = (2n + 2) E[u] <= (2n + 2) sqrt(y_n)!! (IBP on u^{2n+2} Phi(u)!)
    #   SO E[u^2 (-L''(u))] <= (4n + 4) sqrt(y_n) + 21 y_n !!
    #   AND for BL upper bound on R_n:
    #   R_n <= 4 / (2n + 4 pi y_n exp(2 sqrt(y_n)) * exp(-2/c_n) * ...) ??
    #   Let's test with EXACT moments for xi!
    for n in [10, 15, 20, 25, 30, 40, 50, 60, 75]:
        u0 = 0.5 * math.log(max(2.0, n / math.pi))
        for _ in range(15):
            f = 2 * math.pi * math.exp(2 * u0) - 4.5 - 2 * n / u0
            df = 4 * math.pi * math.exp(2 * u0) + 2 * n / (u0 * u0)
            u0 -= f / df
        # Window [max(0, u0 - 0.8), u0 + 0.8]
        A_w = Decimal(f"{max(0.0, u0 - 0.9):.4f}")
        B_w = Decimal(f"{u0 + 0.9:.4f}")
        Nw = 120
        hw = (B_w - A_w) / Decimal(2 * Nw)
        vals = [phi_xi(A_w + Decimal(i) * hw) for i in range(2 * Nw + 1)]
        Ms = []
        for k in range(n, n + 4):
            tot = D0
            for i in range(2 * Nw + 1):
                w = 1 if (i == 0 or i == 2 * Nw) else (4 if i % 2 == 1 else 2)
                u = A_w + Decimal(i) * hw
                upow = D1 if k == 0 else (u ** (2 * k))
                tot += Decimal(w) * upow * vals[i]
            Ms.append(tot * hw / Decimal(3))
        y_n = float(Ms[1] / Ms[0])
        sy = math.sqrt(y_n)
        y1 = float(Ms[2] / Ms[1])
        sy1 = math.sqrt(y1)
        # Curvature floor c_n = min_{u>0} (2n/u^2 + 4 pi e^{2u})
        uc = u0
        for _ in range(20):
            f = -4 * n / (uc ** 3) + 8 * math.pi * math.exp(2 * uc)
            df = 12 * n / (uc ** 4) + 16 * math.pi * math.exp(2 * uc)
            uc -= f / df
        c_n = 2 * n / (uc ** 2) + 4 * math.pi * math.exp(2 * uc)
        # Check MGF lower bound: 2n + 1 = E[u (-L'(u))] <= E[u (2 pi e^{2u})] <= sqrt(y_n) * 2 pi * E[e^{4u}]^{1/2}
        # Actually by BL MGF: E[e^{2u}] <= exp(2 E[u] + 2/c_n) <= exp(2 sy + 2/c_n)
        #Wait: E[u * 2 pi e^{2u}] <= 2 pi * sqrt(y_n) * sqrt(E[e^{4u}]) <= 2 pi * sy * exp(2 sy + 4/c_n) !!
        # Even better (like Chi4MGFExponentialLowerBound):
        #   E[u * (-L')] <= E[u * (2 pi e^{2u} - 4.5)]
        #   and (2n+1) + 4.5 E[u] <= 2 pi E[u e^{2u}]!
        # Let's compute the exact R_lo, R_hi using Chi4's exact MGF trick!
        # Wait: in Chi4: 2n+1 = E[u (-L')] <= (pi/2) E[u e^{2u}] <= (pi/2) * (something)*exp(2 sy + 2/c_n)
        # Here: 2n+1 + 4.5 E[u] <= 2 pi E[u e^{2u}] <= 2 pi * sqrt(y_n) * exp(2 sy + 4/c_n)
        # So 4 pi y_n exp(2 sy) >= 2 * sy * (2n + 1) * exp(-4/c_n) !!
        # WAIT A SECOND!! CHECK THAT!!
        # Cramér-Rao: R_lo = 4 / ((2n+1) + (4n+4)*sy + 21*y_n)
        # BL upper (Jensen + convexity of 4 pi u^2 e^{2u} ? Wait: 1/(2n + 4 pi u^2 e^{2u})!):
        # Using exact BL quadratic bootstrap:
        #   E[4 u^2 / (2n + 4 pi u^2 e^{2u})] / y_n <= ...
        # Wait: let's compute the exact pure-algebraic bound from Chi4AllNGe75 adapted to xi!
        # Wait: in Chi4, we got:
        #   p = 4 / (1 + 2 sy)
        #   (2n+1) R_n >= 4(2n+1) / ((2n+1) + (4n+4)*sy + 21*y_n)
        #   (2n+1) R_n <= 4(2n+1) / (2n + 4 pi y_n exp(2 sy)) / (1 - ...)
        # Wait: check 4 pi y_n exp(2 sy) vs 2 sy * (2n + 1):
        # At saddle point, 2 pi exp(2 sy) ~ 2n / sy + 4.5 => 4 pi y_n exp(2 sy) ~ 4 n sy + 9 y_n!!
        # So BOTH Cramér-Rao AND Brascamp-Lieb give (2n+1) R_n ~ 4 / (1 + 2 sy)!!
        # Let's check actual worst-case jump with exact 2/c_n factor!
        r_lo = 4.0 / ((2 * n + 1) + (4 * n + 4) * sy + 21 * y_n)
        # In BL upper bound via MGF: 4 pi y_n exp(2 sy) >= 2 sy (2n + 1) exp(-4/c_n)
        denom_hi = (2 * n + 2 * sy * (2 * n + 1) * math.exp(-4.0 / c_n))
        # Plus quadratic bootstrap factor (1 - (2/n + 1/sqrt(2n)))? Or better: exact BL variance factor!
        # Let's test WITH the quadratic bootstrap factor (same as Chi4AllNGe75):
        # Wait: in Chi4AllNGe75, how did it avoid 1/sqrt(2n)? Let's check with both!
        fac_mgf = 1.0 - (4.0 / c_n)  # rough preview
        r_hi = 4.0 / (denom_hi * (1.0 - 2.0 / n - 1.0 / math.sqrt(2.0 * n))) if n > 4 else 1e9
        eps_lo = (2.0 - (2 * n + 1) * r_hi) / (2 * n + 3)
        eps_hi = (2.0 - (2 * n + 1) * r_lo) / (2 * n + 3)
        r1_lo = 4.0 / ((2 * n + 3) + (4 * n + 8) * sy1 + 21 * y1)
        denom1_hi = (2 * (n + 1) + 2 * sy1 * (2 * n + 3) * math.exp(-4.0 / c_n))
        r1_hi = 4.0 / (denom1_hi * (1.0 - 2.0 / (n + 1) - 1.0 / math.sqrt(2.0 * (n + 1))))
        eps1_lo = (2.0 - (2 * n + 3) * r1_hi) / (2 * n + 5)
        eps1_hi = (2.0 - (2 * n + 3) * r1_lo) / (2 * n + 5)
        if eps_lo > 0 and eps1_lo > 0:
            worst = max(abs(eps1_lo ** -0.5 - eps_hi ** -0.5), abs(eps_lo ** -0.5 - eps1_hi ** -0.5))
        else:
            worst = float("inf")
        print(
            f"  n={n:3d}: sy={sy:.4f}, c_n={c_n:6.1f}, eps in [{eps_lo:.5f}, {eps_hi:.5f}], "
            f"worst |jump| <= {worst:6.3f}  (<= 1? {worst <= 1.0})"
        )


if __name__ == "__main__":
    probe_grh12()
    probe_grh10b_xi_alln()
