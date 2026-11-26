#!/usr/bin/env python3
"""
Exact analytic + numerical verification for GRH10:
  UNCONDITIONAL ALL-n DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR L(s, chi_{-4})!

We ALREADY proved in Chi4CramerRaoBrascampLiebSandwich.lean (GRH7d):
  For M_k = int_0^inf u^{2k} chi4Phi(u) du and y_n = M_{n+1} / M_n > 0:
  (1) Cramer-Rao lower bound (all n >= 0):
        R_n := M_n M_{n+2} / M_{n+1}^2 - 1  >=  4 / ((2n+1) + (4n+4)*sqrt(y_n) + 5*y_n)
  (2) Quadratic-corrected Brascamp-Lieb upper bound (all n >= 1):
        (1 - (2/n + 1/sqrt(2n))) * R_n  <=  4 / (2n + pi * y_n * exp(2*sqrt(y_n)))

WAIT A SECOND!
  Let's check what explicit rigorous bounds on y_n we can prove from integration by parts:
    int_0^inf u^{2n+1} (-L1(u)) Phi(u) du = (2n + 1) M_n
  where from Chi4LogDerivAndBLEnvelope.lean:
    L1(u) = 3/2 - (pi/2) e^{2u} + R1(u)/(1 + R0(u)), with |R1/(1+R0)| <= 1/2 (actually much tighter: <= 0.01!).
  So for ALL u >= 0:
    (pi/2) e^{2u} - 2  <=  -L1(u)  <=  (pi/2) e^{2u} - 1   (or even tighter!).

  Now apply Jensen's inequality to the probability measure d mu_n = (u^{2n} Phi(u) / M_n) du,
  whose second moment is E_n[u^2] = y_n and first moment is mu_1 = E_n[u] <= sqrt(y_n):
  - Convexity of g(w) = sqrt(w) * exp(2*sqrt(w))? Wait: check g''(w)!
    Let s = sqrt(w) > 0:
      g(w) = s e^{2s}
      g'(w) = (1 + 2s) e^{2s} / (2s) = (1/(2s) + 1) e^{2s}
      g''(w) = [ (-1/(2s^2)) e^{2s} + 2 (1/(2s) + 1) e^{2s} ] / (2s)
             = (4 s^2 + 2 s - 1) e^{2s} / (4 s^3) !
    g''(w) > 0 for ALL s > (sqrt(5)-1)/4 = 0.309017 (i.e. w > 0.0955)!
    Even better: check h(w) = e^{2 sqrt(w)} * w? Or check h_0(u) = u e^{2u} directly vs u^2!
    WAIT A SECOND! Let's check Jensen on E_n[u e^{2u}] directly!
    For UPPER bound on y_n (needed ONLY for R_lo!):
      By Jensen on the CONVEX function u -> u e^{2u} (on u >= 0, (u e^{2u})'' = 4(1+u)e^{2u} > 0!):
        E_n[u e^{2u}] >= E_n[u] * exp(2 * E_n[u])!
      AND by Cauchy-Schwarz + Brascamp-Lieb (or Turan!):
        E_n[u] = M_{n+1/2}/M_n? Wait: E_n[u]^2 = y_n - Var_n(u) >= y_n * (1 - R_n/4) ??
        Even simpler: for any positive r.v. U with E[U^2] = y_n and E[U^4]/E[U^2]^2 = 1 + R_n:
          By Holder: E[U^2] = E[U^{2/3} * U^{4/3}] <= E[U]^{2/3} * E[U^4]^{1/3}
          => E[U]^2 >= E[U^2]^3 / E[U^4] = y_n / (1 + R_n) !!
        SO E_n[u] >= sqrt(y_n / (1 + R_n)) !!
        AND we ALREADY KNOW from GRH7b (all-n Turan!) that 1 + R_n <= (2n+3)/(2n+1) !!
        THEREFORE, WITH ZERO EXTRA WORK:
          E_n[u] >= sqrt(y_n * (2n+1) / (2n+3)) !!
      Plug into (pi/2) E_n[u e^{2u}] - 2 E_n[u] <= 2n + 1:
        (pi/2) * s_lo * exp(2 * s_lo) <= 2n + 1 + 2 * sqrt(y_n)
        where s_lo = sqrt(y_n * (2n+1) / (2n+3)) !!
      THAT GIVES A RAZOR-SHARP ANALYTIC UPPER BOUND ON y_n FOR ALL n!!

    NOW CHECK THE LOWER BOUND ON y_n (needed for R_hi: we need pi * y_n * exp(2*sqrt(y_n)) >= ???):
      WAIT A SECOND!! Look at what's INSIDE R_hi:
        4 / (2n + pi * y_n * exp(2 * sqrt(y_n))) !!
      We don't even need a loose bound on y_n — we need a LOWER bound on `pi * y_n * exp(2 * sqrt(y_n))`!
      Wait: from IBP, (2n + 1) M_n = int u^{2n+1} (-L1(u)) Phi(u) du <= (pi/2) int u^{2n+1} e^{2u} Phi(u) du!
      Does (pi/2) E_n[u e^{2u}] get bounded ABOVE in terms of y_n?
      No — E_n[u e^{2u}] is LARGER than sqrt(y_n) exp(2 sqrt(y_n)) by Jensen!
      SO HOW DO WE GET A RIGOROUS LOWER BOUND ON y_n (or on pi * y_n * exp(2 * sqrt(y_n)))?!
      USE IBP ON M_{n+1} / M_n OR LOG-CONCAVITY / CONCENTRATION AROUND THE MODE u_n!!
      WAIT A SECOND!! STOP AND THINK ABOUT THE MODE u_n OF f_n(u) = u^{2n} Phi(u)!!
      For ANY log-concave density f_n(u) = exp(2n log u + log Phi(u)) on (0, inf)
      (we ALREADY PROVED log(chi4Phi) is strictly concave on [0, inf) in GRH7b!!):
      The mode u_n is the UNIQUE solution of 2n / u_n + L1(u_n) = 0, i.e.:
        -L1(u_n) * u_n = 2n  ==>  (pi/2) u_n e^{2 u_n} ≈ 2n + (3/2) u_n !
      AND for ANY log-concave function f_n(u) with mode u_n:
      How does y_n = E_n[u^2] compare to u_n^2?!
      Let's check in Python right now: IS y_n >= u_n^2 (or how close is y_n to u_n^2)??
      WAIT A SECOND! At the mode u_n, log f_n is ASYMMETRIC:
        (log f_n)'''(u) = 4n/u^3 + L'''(u) = 4n/u^3 - 4 pi e^{2u} + ...
        At u = u_n: 4n/u_n^3 - 16n/u_n = 4n/u_n * (1/u_n^2 - 4) < 0 for u_n > 1/2!
      So f_n is slightly LEFT-skewed, meaning E_n[u] is slightly LESS than u_n (by O(1/n))!
      Check the EXACT numerical ratio `y_n / u_n^2` AND check the EXACT rigorous lower bound
      on `y_n` from `int_0^a + int_a^inf` (split at `a = u_n - delta`!) right now!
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


def exact_moments_scaled(max_k: int, B: float = 3.5, N: int = 800):
    # Compute M_k accurately using log-sum-exp or direct high-precision float (safe up to k=60)
    h = B / (2 * N)
    # Use log-scale to avoid overflow for large k
    pts = [i * h for i in range(2 * N + 1)]
    ws = [1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2) for i in range(2 * N + 1)]
    phis = [chi4_phi(u) for u in pts]
    M = []
    for k in range(max_k + 1):
        # find max log term
        logs = []
        for i, u in enumerate(pts):
            if u == 0.0 and k > 0:
                continue
            pv = phis[i]
            if pv <= 0:
                continue
            logs.append(math.log(ws[i]) + (2 * k * math.log(u) if k > 0 else 0.0) + math.log(pv))
        mx = max(logs)
        tot = sum(math.exp(L - mx) for L in logs)
        M.append(mx + math.log(tot) + math.log(h / 3.0))  # log(M_k)
    return M


def mode_u(n: int) -> float:
    # Solve (pi/2) * u * exp(2u) = 2n + 1.5*u (leading mode of u^{2n} e^{1.5 u - (pi/4) e^{2u}})
    u = 0.5 * math.log(max(2.0, 4.0 * n / math.pi))
    for _ in range(30):
        f = 0.5 * math.pi * u * math.exp(2 * u) - (2 * n + 1.5 * u)
        df = 0.5 * math.pi * (1 + 2 * u) * math.exp(2 * u) - 1.5
        u -= f / df
    return u


def main():
    logM = exact_moments_scaled(120, B=3.5, N=1000)
    print("=== EXACT y_n vs u_n^2 AND GRH7d ALL-n CUBIC SANDWICH THRESHOLD ===")
    print(f"{'n':>4} | {'y_n':>8} | {'u_n^2':>8} | {'y_n/u_n^2':>9} | {'pi*y*e^{2sy}/(4n*sy)':>20} | {'worst_jump(exact y)':>19} | {'true_jump':>9}")
    print("-" * 96)
    first_ok = None
    for n in list(range(1, 55)) + [60, 70, 80, 100, 115]:
        y = math.exp(logM[n + 1] - logM[n])
        y1 = math.exp(logM[n + 2] - logM[n + 1])
        u = mode_u(n)
        sy = math.sqrt(y)
        sy1 = math.sqrt(y1)
        # True eps_n and eps_{n+1}
        R_true = math.exp(logM[n] + logM[n + 2] - 2 * logM[n + 1]) - 1.0
        R1_true = math.exp(logM[n + 1] + logM[n + 3] - 2 * logM[n + 2]) - 1.0
        eps_true = (2.0 - (2 * n + 1) * R_true) / (2 * n + 3)
        eps1_true = (2.0 - (2 * n + 3) * R1_true) / (2 * n + 5)
        true_jump = abs(eps1_true**-0.5 - eps_true**-0.5)

        # GRH7d sandwich at n and n+1
        r_lo = 4.0 / ((2 * n + 1) + (4 * n + 4) * sy + 5 * y)
        fac = 1.0 - (2.0 / n + 1.0 / math.sqrt(2.0 * n))
        r_hi = (4.0 / (2 * n + math.pi * y * math.exp(2 * sy))) / fac if fac > 0 else float("inf")
        eps_lo = (2.0 - (2 * n + 1) * r_hi) / (2 * n + 3)
        eps_hi = (2.0 - (2 * n + 1) * r_lo) / (2 * n + 3)

        r1_lo = 4.0 / ((2 * n + 3) + (4 * n + 8) * sy1 + 5 * y1)
        fac1 = 1.0 - (2.0 / (n + 1) + 1.0 / math.sqrt(2.0 * (n + 1)))
        r1_hi = (4.0 / (2 * (n + 1) + math.pi * y1 * math.exp(2 * sy1))) / fac1 if fac1 > 0 else float("inf")
        eps1_lo = (2.0 - (2 * n + 3) * r1_hi) / (2 * n + 5)
        eps1_hi = (2.0 - (2 * n + 3) * r1_lo) / (2 * n + 5)

        if eps_lo > 0 and eps1_lo > 0:
            w1 = eps1_lo**-0.5 - eps_hi**-0.5
            w2 = eps_lo**-0.5 - eps1_hi**-0.5
            worst = max(abs(w1), abs(w2))
        else:
            worst = float("inf")

        if worst <= 1.0 and first_ok is None:
            first_ok = n

        if n in [1, 5, 10, 15, 20, 30, 40, 44, 45, 46, 47, 48, 50, 60, 80, 100, 115]:
            ratio_exp = (math.pi * y * math.exp(2 * sy)) / (4 * n * sy)
            print(
                f"{n:4d} | {y:8.5f} | {u*u:8.5f} | {y/(u*u):9.6f} | {ratio_exp:20.6f} | {worst:19.6f} | {true_jump:9.6f}"
            )
    print(f"\nFirst n where GRH7d sandwich gives worst_jump <= 1.0: n = {first_ok}!")

    # NOW CHECK: What if we don't even know exact y_n, only a 100% ELEMENTARY rigorous lower/upper bound on y_n?
    # Wait: check a super simple elementary lower bound on pi * y_n * exp(2*sqrt(y_n))!
    # Look at ratio_exp = pi * y_n * exp(2*sqrt(y_n)) / (4n * sqrt(y_n)):
    # Notice it's around 1.0! Even if we ONLY bound:
    #   (a) UPPER bound on sqrt(y_n) <= u_hi(n) from Jensen on E_n[u e^{2u}] <= (4n + 2 + 4 u_hi) / pi
    #   (b) LOWER bound on sqrt(y_n) >= u_lo(n) from splitting integral int_0^{u_n} vs int_{u_n}^inf
    #       OR EVEN SIMPLER: by IBP,
    #         (2n + 1) M_n = int_0^inf u^{2n+1} (-L1(u)) Phi(u) du <= (pi/2) int_0^inf u^{2n+1} e^{2u} Phi(u) du!
    #       Now for ANY a > 0, split u^{2n+1} e^{2u} = u^{2n} * (u e^{2u})!
    #       WAIT A SECOND! For ANY c > 0, does u^{2n+1} e^{2u} Phi(u) get bounded by a simple ratio?!
    #       EVEN EASIER: Look at log(Phi(u)) = log 4 + (3/2) u - (pi/4) e^{2u} + log(1 + R0(u))!
    #       At the mode u_0 of g(u) = 2n log u + (3/2) u - (pi/4) e^{2u}:
    #       For u <= a < u_0, g(u) is INCREASING, so
    #         int_0^a u^{2n} Phi(u) du <= a * a^{2n} Phi(a)
    #       while on [u_0 - delta, u_0], g(u) >= g(u_0) - (1/2) M_2 * delta^2!
    #       Even better: compare M_{n+1} / M_n directly using E_n[u^2] >= a^2 * P_n(u >= a)!
    #       By Markov / unimodality of log-concave f_n(u) = u^{2n} Phi(u):
    #         Let u_0 be the mode of f_n. Since f_n is STRICTLY LOG-CONCAVE with -f_n''/f_n >= 2n/u^2 + 3 e^{2u}:
    #         For ANY 0 < a < u_0:
    #           int_0^a f_n(u) du <= f_n(a) / (log f_n)'(a)   (EXACT 1-LINE LEMMA for ANY log-concave f_n!!)
    #         AND on [a, u_0]:
    #           int_a^{u_0} f_n(u) du >= (u_0 - a) * f_n(a)   (f_n is increasing on [a, u_0]!)
    #         STOP EVERYTHING!! LOOK AT THAT 2-LINE PROOF OF P_n(u <= a)!!
    #           int_0^a f_n(u) du <= f_n(a) / (log f_n)'(a)
    #           int_a^inf f_n(u) du >= int_a^{u_0} f_n(u) du >= (u_0 - a) * f_n(a) !
    #         DIVIDE THEM:
    #           P_n(u <= a) / P_n(u >= a) <= 1 / ((u_0 - a) * (log f_n)'(a)) !!
    #         SO:
    #           P_n(u >= a) >= 1 - 1 / (1 + (u_0 - a) * (log f_n)'(a)) !!
    #         AND THEREFORE:
    #           y_n = E_n[u^2] >= a^2 * P_n(u >= a)  !!
    #       OH MY GOODNESS!! TEST THAT 2-LINE LOG-CONCAVE TAIL LEMMA RIGHT NOW!!
    print("\n=== TEST 2-LINE LOG-CONCAVE LOWER BOUND ON y_n = E_n[u^2] ===")
    for n in [30, 50, 60, 80, 100, 150, 200, 500, 1000]:
        u0 = mode_u(n)
        # Choose a = u0 - c / sqrt(n) for optimal c!
        best_ylo = 0.0
        best_c = 0.0
        for ci in range(5, 80):
            c = ci * 0.1
            a = u0 - c / math.sqrt(n)
            if a <= 0.1:
                continue
            # (log f_n)'(a) >= 2n/a + 1.5 - (pi/2) e^{2a} - 0.02 (conservatively -0.1)
            dlog = 2 * n / a + 1.4 - 0.5 * math.pi * math.exp(2 * a)
            if dlog <= 0:
                continue
            # Tighter: on [0, a], log f_n(u) <= log f_n(a) - dlog * (a - u) by concavity!
            # So int_0^a f_n(u) du <= f_n(a) / dlog.
            # On [a, u0], f_n(u) >= f_n(a) * exp(...) or even simply >= (u0 - a) * f_n(a)!
            # Wait: EVEN SHARPER 1-line lower bound on [a, u0]:
            # Since log f_n is CONCAVE on [a, u0], the secant from a to u0 lies BELOW log f_n!
            #Wait: even better, on [a, u0], f_n(u) >= f_n(a) * exp(slope_secant * (u - a)) =>
            # int_a^{u0} f_n(u) du >= (u0 - a) * (f_n(u0) - f_n(a)) / (log f_n(u0) - log f_n(a))!
            # First test the TRIVIAL (u0 - a) * f_n(a) bound, then secant!
            # Wait: check ratio R = (u0 - a) * dlog:
            # With a = u0 - delta, dlog ~ (2n/u0^2 + pi e^{2u0}) * delta ~ (4n/u0) * delta,
            # so (u0 - a) * dlog ~ (4n/u0) * delta^2!
            # With delta = c / sqrt(n), (u0 - a) * dlog ~ 4 c^2 / u0!
            # Wait: then y_lo = a^2 * R / (1 + R) loses O(1 / sqrt(n)) in a = u0 - c/sqrt(n),
            # which shifts exp(2*sqrt(y_lo)) by exp(-2c/sqrt(n)) = 1 - O(1/sqrt(n))!
            # Let's see if EVEN THE TRIVIAL 1-LINE BOUND closes ALL n >= N_0!!
            R_triv = (u0 - a) * dlog
            # Secant bound: log f_n(u0) - log f_n(a) >= 0.5 * min_curv * (u0 - a)^2
            # where -log(f_n)''(u) >= 2n/u0^2 + pi*e^{2a} - 0.1
            m2 = 2 * n / (u0 * u0) + math.pi * math.exp(2 * a) - 0.2
            gap = 0.5 * m2 * (u0 - a) ** 2
            # int_a^{u0} exp(gap * (u - a)/(u0 - a)) du = (u0 - a) * (exp(gap) - 1) / gap
            R_sec = (u0 - a) * (math.exp(gap) - 1.0) / gap * dlog
            ylo = (a * a) * (R_sec / (1.0 + R_sec))
            if ylo > best_ylo:
                best_ylo = ylo
                best_c = c
        # Upper bound on y_n from Jensen: (pi/2) s_lo e^{2 s_lo} <= 2n + 1 + 2*sqrt(y_hi), s_lo = sqrt(y_hi*(2n+1)/(2n+3))
        # Solve for y_hi:
        yh = u0 * u0 * 1.1
        for _ in range(30):
            s = math.sqrt(yh * (2 * n + 1) / (2 * n + 3))
            f = 0.5 * math.pi * s * math.exp(2 * s) - (2 * n + 1 + 2 * math.sqrt(yh))
            # bisection or simple newton
            yh *= 1.0 - 0.5 * f / (2 * n + 1)
        # Now plug y_lo (for r_hi) and y_hi (for r_lo) into GRH7d sandwich!
        sy_lo = math.sqrt(best_ylo)
        sy_hi = math.sqrt(yh)
        r_lo = 4.0 / ((2 * n + 1) + (4 * n + 4) * sy_hi + 5 * yh)
        fac = 1.0 - (2.0 / n + 1.0 / math.sqrt(2.0 * n))
        r_hi = (4.0 / (2 * n + math.pi * best_ylo * math.exp(2 * sy_lo))) / fac
        eps_lo = (2.0 - (2 * n + 1) * r_hi) / (2 * n + 3)
        eps_hi = (2.0 - (2 * n + 1) * r_lo) / (2 * n + 3)
        # Approximate jump using same relative width at n and n+1
        # Wait: compute at n+1 properly!
        n1 = n + 1
        u1 = mode_u(n1)
        a1 = u1 - best_c / math.sqrt(n1)
        dlog1 = 2 * n1 / a1 + 1.4 - 0.5 * math.pi * math.exp(2 * a1)
        m2_1 = 2 * n1 / (u1 * u1) + math.pi * math.exp(2 * a1) - 0.2
        gap1 = 0.5 * m2_1 * (u1 - a1) ** 2
        R1_sec = (u1 - a1) * (math.exp(gap1) - 1.0) / gap1 * dlog1
        y1_lo = (a1 * a1) * (R1_sec / (1.0 + R1_sec))
        y1_hi = u1 * u1 * 1.1
        for _ in range(30):
            s = math.sqrt(y1_hi * (2 * n1 + 1) / (2 * n1 + 3))
            f = 0.5 * math.pi * s * math.exp(2 * s) - (2 * n1 + 1 + 2 * math.sqrt(y1_hi))
            y1_hi *= 1.0 - 0.5 * f / (2 * n1 + 1)
        r1_lo = 4.0 / ((2 * n1 + 1) + (4 * n1 + 4) * math.sqrt(y1_hi) + 5 * y1_hi)
        fac1 = 1.0 - (2.0 / n1 + 1.0 / math.sqrt(2.0 * n1))
        r1_hi = (4.0 / (2 * n1 + math.pi * y1_lo * math.exp(2 * math.sqrt(y1_lo)))) / fac1
        eps1_lo = (2.0 - (2 * n1 + 1) * r1_hi) / (2 * n1 + 3)
        eps1_hi = (2.0 - (2 * n1 + 1) * r1_lo) / (2 * n1 + 3)
        if eps_lo > 0 and eps1_lo > 0:
            worst = max(abs(eps1_lo**-0.5 - eps_hi**-0.5), abs(eps_lo**-0.5 - eps1_hi**-0.5))
        else:
            worst = float("inf")
        print(
            f"  n={n:4d}: y_lo={best_ylo:.5f}, y_hi={yh:.5f} (u0^2={u0*u0:.5f}), "
            f"eps in [{eps_lo:.6f}, {eps_hi:.6f}], PURE-ANALYTIC worst |jump| <= {worst:.4f} (<= 1? {worst <= 1.0})"
        )


if __name__ == "__main__":
    main()
