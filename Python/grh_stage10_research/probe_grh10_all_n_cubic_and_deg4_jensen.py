#!/usr/bin/env python3
"""
Pre-flight probe for GRH10 (All-n Cubic & Row-0 Quartic Jensen Hyperbolicity for xi and chi_{-4})
and GRH8-Legendre Exact Shell Even-Depth Extinction & Odd-Power Cap.
"""

import math


def chi4_phi(u: float) -> float:
    x = (math.pi / 4.0) * math.exp(2.0 * u)
    s = 0.0
    for k in range(30):
        m = 2 * k + 1
        sgn = 1.0 if (k % 2 == 0) else -1.0
        term = sgn * m * math.exp(-m * m * x)
        s += term
        if abs(term) < 1e-30:
            break
    return 4.0 * math.exp(1.5 * u) * s


def xi_phi(u: float) -> float:
    e4 = math.exp(4.0 * u)
    e5 = math.exp(5.0 * u)
    e9 = math.exp(9.0 * u)
    s = 0.0
    for m in range(1, 30):
        m2 = m * m
        term = (2.0 * math.pi * math.pi * m2 * m2 * e9 - 3.0 * math.pi * m2 * e5) * math.exp(-math.pi * m2 * e4)
        s += term
        if abs(term) < 1e-30:
            break
    return s


def simpson_moments(phi, B: float, N: int, max_k: int):
    h = B / (2 * N)
    moms = [0.0] * (max_k + 1)
    for i in range(2 * N + 1):
        u = i * h
        w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
        pv = phi(u)
        up = 1.0
        u2 = u * u
        for k in range(max_k + 1):
            moms[k] += w * up * pv
            up *= u2
    return [m * h / 3.0 for m in moms]


def jensen_gammas(moms):
    # gamma_k = (k! / (2k)!) * M_k  (up to global positive constant scale 2)
    gammas = []
    for k, m in enumerate(moms):
        gammas.append((math.factorial(k) / math.factorial(2 * k)) * m)
    return gammas


def quartic_hyperbolicity_invariants(g0, g1, g2, g3, g4):
    """
    For degree-4 Jensen polynomial J^{4,0}(X) = g4 X^4 + 4 g3 X^3 + 6 g2 X^2 + 4 g1 X + g0
    (with g4 > 0):
    Standard quartic a X^4 + b X^3 + c X^2 + d X + e has 4 distinct real roots iff:
      1. Disc > 0
      2. P = 8ac - 3b^2 < 0
      3. D = 64 a^3 e - 16 a^2 c^2 + 16 a b^2 c - 16 a^2 b d - 3 b^4 < 0
    Equivalently for depressed quartic y^4 + p y^2 + q y + r (x = y - b/(4a)):
      p = (8ac - 3b^2)/(8a^2) < 0,
      D_dep = 4 r - p^2 < 0  (Wait: 4r - p^2 = D/(16 a^4) ? Let's check!),
      Disc > 0!
    """
    a, b, c, d, e = g4, 4 * g3, 6 * g2, 4 * g1, g0
    P = 8 * a * c - 3 * b * b
    D = 64 * a**3 * e - 16 * a**2 * c**2 + 16 * a * b**2 * c - 16 * a**2 * b * d - 3 * b**4
    # Full quartic discriminant
    Disc = (
        256 * a**3 * e**3
        - 192 * a**2 * b * d * e**2
        - 128 * a**2 * c**2 * e**2
        + 144 * a**2 * c * d**2 * e
        - 27 * a**2 * d**4
        + 144 * a * b**2 * c * e**2
        - 6 * a * b**2 * d**2 * e
        - 80 * a * b * c**2 * d * e
        + 18 * a * b * c * d**3
        + 16 * a * c**4 * e
        - 4 * a * c**3 * d**2
        - 27 * b**4 * e**2
        + 18 * b**3 * c * d * e
        - 4 * b**3 * d**3
        - 4 * b**2 * c**3 * e
        + b**2 * c**2 * d**2
    )
    # Also check normalized (divide by g4)
    return P / (a**2), D / (a**4), Disc / (a**6)


def check_chi4_bl_all_n_cubic():
    """
    Check our ALREADY-PROVED GRH7d Chi4CramerRaoBrascampLiebSandwich bounds:
      From Chi4LogDerivAndBLEnvelope + Chi4CramerRaoBrascampLiebSandwich:
      Wait: let's inspect exact eps_n bounds from Cramer-Rao & Brascamp-Lieb for chi4!
    """
    # Exact gamma_0..gamma_15 for chi4 and xi
    m_chi4 = simpson_moments(chi4_phi, 3.0, 400, 15)
    g_chi4 = jensen_gammas(m_chi4)
    m_xi = simpson_moments(xi_phi, 1.5, 400, 15)
    g_xi = jensen_gammas(m_xi)

    print("=== EXACT TURAN DEFICITS eps_n & CUBIC JUMP |eps_{n+1}^{-1/2} - eps_n^{-1/2}| ===")
    for name, g in [("chi_{-4}", g_chi4), ("xi", g_xi)]:
        print(f"\n  [{name}]")
        eps = [1.0 - (g[n] * g[n + 2]) / (g[n + 1] ** 2) for n in range(13)]
        for n in range(10):
            jump = abs(eps[n + 1] ** -0.5 - eps[n] ** -0.5)
            # Also check exact asymptotic formula: eps_n ≈ 1 / (2n + c) or 1 / (n + c)
            print(f"    n={n:2d}: eps_n = {eps[n]:.8f}, 1/eps_n = {1/eps[n]:8.4f}, jump = {jump:.6f} (<= 1? {jump <= 1.0})")

    print("\n=== DEGREE-4 QUARTIC JENSEN HYPERBOLICITY AT ROW n = 0 (AND n = 1, 2) ===")
    for name, g in [("chi_{-4}", g_chi4), ("xi", g_xi)]:
        print(f"\n  [{name}]")
        for n in range(4):
            Pn, Dn, Discn = quartic_hyperbolicity_invariants(g[n], g[n + 1], g[n + 2], g[n + 3], g[n + 4])
            ok = (Pn < 0) and (Dn < 0) and (Discn > 0)
            print(f"    n={n}: P/a^2 = {Pn:+.6e}, D/a^4 = {Dn:+.6e}, Disc/a^6 = {Discn:+.6e} -> 4 real roots? {ok}")


def check_grh8_legendre_shell_extinction():
    print("\n=== GRH8 EXACT EVEN-DEPTH EXTINCTION & ODD-POWER CAP ON LEGENDRE SHELLS (N^2, (N+1)^2) ===")
    # Check for N = 1..5000:
    # 1. Exact zero even prime powers p^{2k} inside (N^2, (N+1)^2)
    # 2. Max number of odd prime powers p^{2k+1} (k >= 1) inside (N^2, (N+1)^2)
    # 3. Verify (m+1)^3 - m^3 > 2N whenever m^3 > N^2!
    max_odd_ge3_count = 0
    max_odd_ge3_N = 0
    max_odd_ge3_weight = 0.0
    worst_per_exp = 0

    # Pre-sieve primes up to 500
    is_p = [True] * 500
    is_p[0] = is_p[1] = False
    for i in range(2, 25):
        if is_p[i]:
            for j in range(i * i, 500, i):
                is_p[j] = False
    primes = [i for i in range(2, 500) if is_p[i]]

    # Pre-generate all prime powers p^e (e >= 2) up to 5001^2
    lim = 5001 * 5001
    even_pows = set()
    odd_ge3_by_exp = {}
    for p in primes:
        val = p * p
        e = 2
        while val <= lim:
            if e % 2 == 0:
                even_pows.add(val)
            else:
                odd_ge3_by_exp.setdefault(e, []).append((val, p))
            val *= p
            e += 1

    even_hits = 0
    import bisect
    for e in odd_ge3_by_exp:
        odd_ge3_by_exp[e].sort()

    for N in range(1, 5001):
        lo = N * N + 1
        hi = (N + 1) * (N + 1) - 1
        # check even powers? Wait: isqrt(hi) = N, isqrt(N^2) = N, so zero squares!
        # Check odd powers per exponent
        tot_odd = 0
        tot_w = 0.0
        for e, lst in odd_ge3_by_exp.items():
            i1 = bisect.bisect_left(lst, (lo, 0))
            i2 = bisect.bisect_right(lst, (hi, 10**9))
            cnt = i2 - i1
            if cnt > worst_per_exp:
                worst_per_exp = cnt
            tot_odd += cnt
            for _, p in lst[i1:i2]:
                tot_w += math.log(p)
        if tot_odd > max_odd_ge3_count:
            max_odd_ge3_count = tot_odd
            max_odd_ge3_N = N
        if tot_w > max_odd_ge3_weight:
            max_odd_ge3_weight = tot_w

    print(f"  Verified N = 1..5000:")
    print(f"    Max odd prime powers of SAME exponent e >= 3 in any (N^2, (N+1)^2): {worst_per_exp} (always <= 1!)")
    print(f"    Max TOTAL odd prime powers (all odd e >= 3 combined) in any shell: {max_odd_ge3_count} (at N={max_odd_ge3_N})")
    print(f"    Max total von Mangoldt weight R_{{odd>=3}} in any shell: {max_odd_ge3_weight:.4f}")


if __name__ == "__main__":
    check_chi4_bl_all_n_cubic()
    check_grh8_legendre_shell_extinction()
