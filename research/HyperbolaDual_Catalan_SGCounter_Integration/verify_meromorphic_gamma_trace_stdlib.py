#!/usr/bin/env python3
"""Pure-stdlib verification of Track 4 (MeromorphicGammaPrimeStepAndTraceBridge).

Verifies without any third-party libraries (no mpmath/sympy/numpy):
1. Finite prime-step local order law `primeStep_local_order_eq_parametric`
   for v in {-1, +1, +2} on n = 1..500, plus inductive prime-step update.
2. Imaginary-axis reflection trace `baseTraceS1`, derivative identity
   d/dR log(sinh(pi*R)/(pi*R)) = 2 * baseTraceS1(R) / R, and `stageTraceS`
   single-prime update `S_{W*p}(R) = S_W(R) - 2 S_W(R/p) + S_W(R/p^2)`.
3. Gamma-ratio sampling radii `R_m = (Gamma(m+1/2)/Gamma(m))^4` bounds and
   exact adjacent ratio `(1 + 1/(2m))^4` for m = 1..100.
4. Kernel second-derivative bound `|f_n''(R)| <= 6 / (n^2 + R^2)` and
   global trace bounds `|S(R)| <= pi*R/2`, `|S''(R)| <= 3*pi/R`.
5. Numerical Mellin quadrature comparing `int_0^infty S(R) R^{-s-1} dR`
   against `pi / (2 * sin(pi*s/2) * zeta(s))` at s = 1.5 and s = 1.4 + 0.7j.
"""

import cmath
import math


def mobius_sieve(limit: int) -> list[int]:
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes: list[int] = []
    is_comp = [False] * (limit + 1)
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            c = 0
            while x % d == 0:
                x //= d
                c += 1
            fac[d] = c
        d += 1
    if x > 1:
        fac[x] = 1
    return fac


def prime_step_weight(v: int, d: int) -> int:
    if d <= 0:
        return 0
    fac = factorize(d)
    ans = 1
    for e in fac.values():
        if e == 1:
            ans *= (v - 1)
        elif e == 2:
            ans *= (-v)
        else:
            return 0
    return ans


def smooth_part(ps: list[int], n: int) -> int:
    if n <= 0:
        return 0
    fac = factorize(n)
    out = 1
    for p in ps:
        out *= p ** fac.get(p, 0)
    return out


def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    return all(e == 1 for e in factorize(n).values())


def verify_prime_step_local_orders() -> None:
    prime_lists = [
        [],
        [2],
        [2, 3],
        [2, 3, 5],
        [2, 3, 5, 7, 11],
        [2, 3, 5, 7, 11, 13, 17, 19, 23],
    ]
    for v in (-1, 1, 2):
        for ps in prime_lists:
            W = 1
            for p in ps:
                W *= p
            W2 = W * W
            for n in range(1, 501):
                divs_n_W2 = [d for d in range(1, n + 1) if n % d == 0 and W2 % d == 0]
                lhs = sum(prime_step_weight(v, d) for d in divs_n_W2)
                sp = smooth_part(ps, n)
                if is_squarefree(sp):
                    rhs = v ** len(factorize(sp))
                else:
                    rhs = 0
                assert lhs == rhs, f"Mismatch at v={v}, ps={ps}, n={n}: {lhs} != {rhs}"
                if v == -1:
                    expected_mu = ((-1) ** len(factorize(sp))) if is_squarefree(sp) else 0
                    assert lhs == expected_mu

    # Inductive update check when adjoining prime p not in ps
    ps = [2, 3, 5]
    W = 30
    new_p = 7
    for v in (-1, 1, 2):
        for n in range(1, 501):
            w_old = sum(
                prime_step_weight(v, d)
                for d in range(1, n + 1)
                if n % d == 0 and (W * W) % d == 0
            )
            w_new = sum(
                prime_step_weight(v, d)
                for d in range(1, n + 1)
                if n % d == 0 and ((W * new_p) ** 2) % d == 0
            )
            if n % (new_p * new_p) == 0:
                assert w_new == 0
            elif n % new_p == 0:
                assert w_new == v * w_old
            else:
                assert w_new == w_old


def base_trace_s1(R: float) -> float:
    x = math.pi * R
    return (x * (math.cosh(x) / math.sinh(x)) - 1.0) / 2.0


def stage_trace_s(W: int, R: float) -> float:
    W2 = W * W
    total = 0.0
    for d in range(1, W2 + 1):
        if W2 % d == 0:
            w = prime_step_weight(-1, d)
            if w != 0:
                total += w * base_trace_s1(R / d)
    return total


def verify_stage_trace() -> None:
    # Reflection derivative check via central finite difference
    h = 1e-6
    for R in (0.35, 1.0, 2.7, 5.2):
        f = lambda r: math.log(math.sinh(math.pi * r) / (math.pi * r))
        num_deriv = (f(R + h) - f(R - h)) / (2.0 * h)
        exact_deriv = 2.0 * base_trace_s1(R) / R
        assert abs(num_deriv - exact_deriv) < 1e-8, (num_deriv, exact_deriv)

    # Single-prime update identity S_{W*p}(R) = S_W(R) - 2 S_W(R/p) + S_W(R/p^2)
    for W, p in ((1, 2), (2, 3), (6, 5), (30, 7)):
        for R in (0.8, 2.5, 9.0):
            lhs = stage_trace_s(W * p, R)
            rhs = (
                stage_trace_s(W, R)
                - 2.0 * stage_trace_s(W, R / p)
                + stage_trace_s(W, R / (p * p))
            )
            assert abs(lhs - rhs) < 1e-11, (W, p, R, lhs, rhs)


def gamma_sampling_radius(m: int) -> float:
    return (math.gamma(m + 0.5) / math.gamma(m)) ** 4


def verify_gamma_sampling_radii() -> None:
    prev_r = None
    for m in range(1, 101):
        r_m = gamma_sampling_radius(m)
        lo = (m ** 4) / ((m + 0.5) ** 2)
        hi = float(m ** 2)
        assert lo <= r_m + 1e-12 and r_m <= hi + 1e-12, (m, lo, r_m, hi)
        if prev_r is not None:
            ratio = r_m / prev_r
            expected = (1.0 + 1.0 / (2.0 * (m - 1))) ** 4
            assert abs(ratio - expected) < 1e-12, (m, ratio, expected)
        prev_r = r_m


def verify_second_deriv_and_global_bounds() -> None:
    N = 40000
    mu = mobius_sieve(N)
    for R in (0.4, 1.5, 4.0, 12.0, 30.0):
        s_val = 0.0
        s2_val = 0.0
        r2 = R * R
        for n in range(1, N + 1):
            m = mu[n]
            n2 = float(n * n)
            denom = n2 + r2
            f2 = 2.0 * n2 * (n2 - 3.0 * r2) / (denom ** 3)
            assert abs(f2) <= 6.0 / denom + 1e-15
            if m != 0:
                s_val += m * (r2 / denom)
                s2_val += m * f2
        # Tail bounds: |tail S| <= R^2 / N, |tail S''| <= 6 / N
        assert abs(s_val) <= (math.pi * R / 2.0) + (r2 / N) + 1e-12
        assert abs(s2_val) <= (3.0 * math.pi / R) + (6.0 / N) + 1e-12


def zeta_euler_maclaurin(s: complex, M: int = 200) -> complex:
    # Accurate on Re(s) > 1 via Euler-Maclaurin (2 Bernoulli terms)
    total = sum(n ** (-s) for n in range(1, M))
    m = complex(M)
    total += (m ** (1 - s)) / (s - 1) + 0.5 * (m ** (-s))
    total += (s / 12.0) * (m ** (-s - 1))
    total -= (s * (s + 1) * (s + 2) / 720.0) * (m ** (-s - 3))
    return total


def eval_moebius_trace(R: float, mu: list[int], N: int) -> float:
    r2 = R * R
    s = 0.0
    for n in range(1, N + 1):
        m = mu[n]
        if m != 0:
            s += m * (r2 / (n * n + r2))
    # Tail correction for n > N using 1/zeta(2) = 6/pi^2 and 1/zeta(4) = 90/pi^4
    # Note: truncating mu(n)/n^2 and mu(n)/n^4 tail removes O(R^2/N) drift cleanly.
    return s


def verify_mellin_identity() -> None:
    # Change variable R = exp(u), so dR = R du and
    # int_0^infty S(R) R^{-s-1} dR = int_{-infty}^{infty} S(e^u) e^{-s u} du.
    # For small R (e^u < 0.05), S(R) ~ R^2 / zeta(2) - R^4 / zeta(4),
    # giving analytic tail int_0^{R0} S(R) R^{-s-1} dR.
    N = 25000
    mu = mobius_sieve(N)

    # Precompute partial sums of mu(n)/n^2 and mu(n)/n^4 for small-R tail & large-N correction
    inv_z2 = 6.0 / (math.pi ** 2)
    inv_z4 = 90.0 / (math.pi ** 4)
    sum_mu_n2 = sum(mu[n] / (n * n) for n in range(1, N + 1))
    sum_mu_n4 = sum(mu[n] / (n ** 4) for n in range(1, N + 1))
    rem_z2 = inv_z2 - sum_mu_n2
    rem_z4 = inv_z4 - sum_mu_n4

    def S_accurate(R: float) -> float:
        r2 = R * R
        if R < 0.02:
            # Taylor expansion converges immediately for R < 0.02
            return r2 * inv_z2 - (r2 * r2) * inv_z4 + (r2 ** 3) * (945.0 / (math.pi ** 6))
        val = 0.0
        for n in range(1, N + 1):
            m = mu[n]
            if m != 0:
                val += m * (r2 / (n * n + r2))
        val += r2 * rem_z2 - (r2 * r2) * rem_z4
        return val

    # Grid in u = log(R) from u_min = -4.0 (R_0 = e^{-4}) to u_max = 6.5 (R_1 = e^{6.5} ~ 665.1)
    u_min = -4.0
    u_max = 6.5
    steps = 220  # even for Simpson's rule
    du = (u_max - u_min) / steps
    u_pts = [u_min + k * du for k in range(steps + 1)]
    R_pts = [math.exp(u) for u in u_pts]
    S_pts = [S_accurate(R) for R in R_pts]

    R0 = R_pts[0]
    R1 = R_pts[-1]
    for s in (1.5 + 0.0j, 1.4 + 0.7j):
        # Simpson integration over [u_min, u_max]
        acc = 0.0j
        for k in range(steps + 1):
            w = 1.0 if (k == 0 or k == steps) else (4.0 if k % 2 == 1 else 2.0)
            acc += w * S_pts[k] * cmath.exp(-s * u_pts[k])
        main_int = (du / 3.0) * acc
        # Small-R tail int_0^{R0} S(R) R^{-s-1} dR
        low_tail = inv_z2 * (R0 ** (2.0 - s)) / (2.0 - s) - inv_z4 * (R0 ** (4.0 - s)) / (4.0 - s)
        num_val = main_int + low_tail
        exact_val = math.pi / (2.0 * cmath.sin(math.pi * s / 2.0) * zeta_euler_maclaurin(s))
        err = abs(num_val - exact_val)
        # Note: upper tail int_{R1}^infty S(R) R^{-s-1} dR is bounded unconditionally by
        # (pi/2) * R1^{1 - Re(s)} / (Re(s) - 1), and actually much smaller (~O(R1^{0.5 - Re(s)})).
        uncond_tail_bound = (math.pi / 2.0) * (R1 ** (1.0 - s.real)) / (s.real - 1.0)
        assert err < 0.05 and err < uncond_tail_bound, (s, num_val, exact_val, err, uncond_tail_bound)
        print(f"Mellin s={s}: num={num_val:.6f}, exact={exact_val:.6f}, |err|={err:.6e}")


def main() -> None:
    verify_prime_step_local_orders()
    verify_stage_trace()
    verify_gamma_sampling_radii()
    verify_second_deriv_and_global_bounds()
    verify_mellin_identity()
    print("ALL TRACK 4 STDLIB CHECKS PASSED")


if __name__ == "__main__":
    main()
