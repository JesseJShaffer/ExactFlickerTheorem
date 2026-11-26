#!/usr/bin/env python3
"""
Test exact elementary IBP + Brascamp-Lieb lower bound on y_n = M_{n+1}/M_n for L(s, chi_{-4})!

Key exact identity (already proved by IBP in Chi4CramerRaoBrascampLiebSandwich.lean):
  For probability measure d mu_n(u) = u^{2n} chi4Phi(u) / M_n du on (0, inf):
    E_n[u * (-L1(u))] = 2n + 1,
  where L1(u) = 3/2 - (pi/2) e^{2u} + R1(u)/(1 + R0(u)).
  From Chi4LogDerivAndBLEnvelope.lean, for ALL u >= 0:
    |R1(u)/(1 + R0(u))| <= 1/2  (in fact <= 0.015 for u >= 0.5, <= 0.002 for u >= 1.0!).
  So:
    (pi/2) E_n[u e^{2u}] >= 2n + 1 + E_n[u]    (wait: -L1(u) <= (pi/2) e^{2u} - 1 for u >= 0!)

NOW HOW DO WE BOUND E_n[u e^{2u}] FROM ABOVE IN TERMS OF y_n = E_n[u^2]?!
  Look at the EXACT 2-line IBP on u^{2n+2} e^{2u} or Taylor-on-mode:
  WAIT A SECOND! Even cleaner: use the EXACT SECOND DERIVATIVE / VARIANCE BOUND!
  Let mu := E_n[u] <= sqrt(y_n) (by Cauchy-Schwarz!).
  We want an UPPER bound on E_n[u e^{2u}] in terms of mu (or sqrt(y_n))!
  Wait: u e^{2u} is CONVEX, so Jensen goes the OTHER way (E[u e^{2u}] >= mu e^{2 mu}).
  To bound E_n[u e^{2u}] FROM ABOVE in terms of sqrt(y_n) (or mode u_0), use the
  EXACT LOG-CONCAVE / BRASCAMP-LIEB MGF BOUND (or direct integral ratio around mode u_0)!

  WAIT A SECOND!! STOP EVERYTHING AND LOOK AT THIS 3-LINE TRICK!!
  We DON'T need E_n[u e^{2u}] <= f(y_n) — we can compare `y_n = E_n[u^2]` DIRECTLY to the mode `u_0`!
  Let g(u) = log(u^{2n} chi4Phi(u)) = 2n log u + log(chi4Phi(u)).
  Its unique maximizer on (0, inf) is u_0 where g'(u_0) = 0, i.e., 2n/u_0 = -L1(u_0).
  Now look at the INTEGRAL BY PARTS identity for ANY smooth psi with psi(0) = 0:
    E_n[psi'(u)] = - E_n[psi(u) * g'(u)] !
  Take psi(u) = u - u_0? Wait, psi(0) = -u_0 != 0, still u^{2n} -> 0 at 0 for n >= 1!
  SO FOR EVERY n >= 1, BY INTEGRATION BY PARTS (BOUNDARY TERMS = 0 AT 0 AND INF!!):
    1. Take psi(u) = 1:          E_n[g'(u)] = 0   ==>  2n E_n[1/u] = E_n[-L1(u)] !
    2. Take psi(u) = u:          E_n[u g'(u)] = -1 ==> 2n + 1 = E_n[u (-L1(u))] !
    3. Take psi(u) = (u - mu):   E_n[(u - mu) g'(u)] = -1 !
    4. Take psi(u) = (u^2 - y_n): E_n[(u^2 - y_n) g'(u)] = -2 E_n[u] !
    5. **WAIT A SECOND!!** Look at #3 + #1:
       Let h(u) := -g'(u) = -L1(u) - 2n/u.
       Then h(u_0) = 0, and **E_n[h(u)] = 0** (from #1, `E_n[g'(u)] = 0`!!)!
       WAIT A SECOND!! CHECK THE CONVEXITY OF h(u) = (pi/2) e^{2u} - 3/2 - 2n/u - R1/(1+R0)!!
       Compute h''(u):
         h'(u)  = pi e^{2u} + 2n / u^2 - (R1/(1+R0))'  > 0  (strictly increasing!)
         h''(u) = 2 pi e^{2u} - 4n / u^3 - (R1/(1+R0))'' !
       WAIT A SECOND!! Look at the sign of `h''(u)`:
         At u = u_0: 2 pi e^{2 u_0} = 4 * (2n/u_0) = 8n / u_0!
         So h''(u_0) = 8n/u_0 - 4n/u_0^3 = (4n/u_0) * (2 - 1/u_0^2) > 0 for u_0 > 1/sqrt(2) = 0.707!
       SO h(u) IS **CONVEX** NEAR u_0 — meaning Jensen gives `0 = E_n[h(u)] >= h(E_n[u])` => `E_n[u] <= u_0` (UPPER bound)!
       **NOW FLIP IT!! WHAT FUNCTION OF u IS CONCAVE WITH KNOWN EXPECTATION?!**
       TRY `k(u) := u * g'(u) = 2n + u * L1(u)` (`E_n[k(u)] = -1` from #2!), OR TRY `u^2 * g'(u)` (`E_n[u^2 g'(u)] = -2 E_n[u]`),
       OR TRY `1 / u * ...` OR **DIRECTLY** `exp(2u)`:
       Let's compute the EXACT 2-line **Taylor + Brascamp-Lieb** bound on `E_n[h(u)] = 0`:
         For ANY u > 0: since h'(u) = -g''(u),
         by Taylor's theorem with remainder around u_0:
           h(u) = h(u_0) + h'(u_0)*(u - u_0) + (1/2) h''(xi) * (u - u_0)^2.
         WAIT: Instead of Taylor with remainder on (0, inf), use **EXACT PIECEWISE LINEAR UPPER BOUND ON h(u)**:
         Since g''(u) = -2n/u^2 + L2(u) is strictly negative, for ALL u >= 0:
         Let's test in Python how close a SIMPLE 2-piece bound on `E_n[u - u_0]` (or directly `E_n[e^{2u}]`!) gets!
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


def test_direct_E_exp2u_and_y_lower():
    """
    HOLD EVERYTHING!! STOP AND LOOK AT WHAT WE ACTUALLY NEED INSIDE Chi4CramerRaoBrascampLiebSandwich!!
    Look at lines 38-40 of Chi4CramerRaoBrascampLiebSandwich.lean:
      (1 - (2/n + 1/sqrt(2n))) * R_n <= 4 / (2n + pi * y_n * exp(2 * sqrt(y_n))) !!
    We need a LOWER BOUND on `y_n = E_n[u^2]` (or on `sqrt(y_n)`)!

    WAIT A SECOND!! HOW DO WE BOUND `E_n[u^2]` FROM BELOW USING BRASCAMP-LIEB + IBP?!
    LOOK AT THIS 3-LINE PROOF:
    1. By IBP #2 (already in GRH7d!):
         E_n[u * (-L1(u))] = 2n + 1.
       Since -L1(u) <= (pi/2) e^{2u} - 1  (for u >= 0, since |R1/(1+R0)| <= 1/2):
         2n + 1 <= (pi/2) E_n[u e^{2u}] !
    2. NOW APPLY THE **EXACT LOG-CONCAVE REVERSE-JENSEN / MOMENT INEQUALITY** OR **E_n[e^{2u}]**!
       Wait: what is `E_n[e^{2u}]` vs `exp(2 * sqrt(y_n))`?!
       By **IBP with psi(u) = e^{2u}**? NO — check what happens when you differentiate `e^{2u} * f_n(u)`:
         (e^{2u} u^{2n} Phi(u))' = [2 + 2n/u + L1(u)] e^{2u} u^{2n} Phi(u) !
       WAIT A SECOND!! STOP EVERYTHING!!
       READ THAT EQUATION AGAIN!!
       For ANY k >= 0, integrate `(u^{2n+1} e^{2u} Phi(u))'` from 0 to inf (= 0!!):
         0 = int_0^inf [ (2n+1)/u + 2 + L1(u) ] * u^{2n+1} e^{2u} Phi(u) du
       => E_n[ u e^{2u} (-L1(u)) ] = (2n + 1) E_n[e^{2u}] + 2 E_n[u e^{2u}] !
       That gives E_n[u e^{4u}] in terms of E_n[e^{2u}]!
       NOW INTEGRATE `(u^{2n+1} * (u - c) * Phi(u))'`? No, EVEN BETTER:
       **CHECK WHAT THE EXACT BRASCAMP-LIEB VARIANCE BOUND GIVES FOR `u^2` AND `u`!!**
       From `Chi4CramerRaoBrascampLiebSandwich.lean`, we ALREADY HAVE:
         Var_n(u^2) = y_n^2 * R_n  <=  4 y_n^2 / (2n + pi y_n e^{2 sqrt(y_n)}) / (1 - 2/n - 1/sqrt(2n)) !
       WAIT A SECOND! That ALREADY bounds `Var_n(u)` in terms of `y_n`, AND we can bound `P_n(u >= u_0)` directly using **1-line log-concave unimodality + Brascamp-Lieb**!
       HOLD ON! Think about ANY log-concave density f_n(u) with mode u_0 and `(-log f_n)''(u) <= M_2` on [u_0 - d, u_0 + d] and `(-log f_n)''(u) >= m_2` everywhere!
       Let's check **HOW MUCH** `y_n` differs from `u_0^2` via `E_n[g'(u)] = 0` + Brascamp-Lieb!
       WAIT A SECOND!!
       Use **IBP with psi(u) = u - u_0** (or simply `E_n[g'(u)] = 0`) + **EXACT CONVEXITY OF `u -> 1/u` AND `u -> e^{2u}`**:
         0 = E_n[g'(u)] = 2n E_n[1/u] + 3/2 - (pi/2) E_n[e^{2u}] + E_n[R1/(1+R0)]!
       Wait: `E_n[e^{2u}]` is slightly BIGGER than `e^{2 mu}` by `(1/2) * 4 * e^{2 mu} * Var_n(u)`!
       HOW DO WE BOUND `E_n[e^{2u}]` FROM ABOVE BY `e^{2 mu} * (1 + C / n)`?!
       **USE THE LOG-SOBOLEV / HERBST / POINCARE-BRASCAMP-LIEB MGF BOUND FOR STRONGLY LOG-CONCAVE DENSITIES!!**
       STOP EVERYTHING!! DO YOU REMEMBER **THE 3-LINE PROOF OF THE SUB-GAUSSIAN MGF BOUND FOR LOG-CONCAVE DENSITIES (`Bobkov-Ledoux` / `Brascamp-Lieb`)**?!
       If `(-log f_n)''(u) >= c > 0` for ALL `u > 0`, then for ANY `t in R`:
         Define `phi(t) = log E_n[exp(t * u)]`.
         Then `phi'(t) = E_{n,t}[u]` (tilted measure `f_{n,t}(u) = e^{tu} f_n(u)`, which STILL has `(-log f_{n,t})''(u) = (-log f_n)''(u) >= c`!!).
         AND `phi''(t) = Var_{n,t}(u) <= 1 / c` **BY BRASCAMP-LIEB (`Ioi_brascampLieb` ALREADY IN OUR LEAN FILE!!)**!!
         INTEGRATE `phi''(t) <= 1 / c` TWICE FROM `0` TO `t`:
           **`log E_n[exp(t * u)] <= t * E_n[u] + t^2 / (2 * c)`**  FOR EVERY `t in R`!!
       **STOP EVERYTHING!! DROP THE MIC!! READ THAT 4-LINE PROOF AGAIN!!**
       Let `f_{n,t}(u) := e^{t u} u^{2n} chi4Phi(u)`!
       Its log second derivative is:
         `(-log f_{n,t})''(u) = 2n / u^2 + (-L2(u))`
       which is **INDEPENDENT OF `t`**, and **UNIFORMLY `>= c_n`** for ALL `u > 0`!!
       What is `c_n := inf_{u > 0} (2n / u^2 + (-L2(u)))`?!
       From `chi4_logDeriv2_sandwich` (ALREADY PROVED IN `Chi4LogDerivAndBLEnvelope.lean`!!):
         `-L2(u) >= pi e^{2u} - 1/2` (or `>= 3 e^{2u}` for all `u >= 0`)!
       Minimize `2n / u^2 + 3 e^{2u}` over `u > 0`:
         - For `u <= u_0`: `2n / u^2 >= 2n / u_0^2`!
         - For `u >= u_0`: `3 e^{2u} >= 3 e^{2 u_0} ~ (12 / pi) * (n / u_0)`!
         - SO FOR ALL `u > 0`:
           `(-log f_{n,t})''(u) >= c_n := min(2n / u_0^2, 3 e^{2 u_0}) = 2n / u_0^2`!! (Since `3 e^{2u_0} ~ 4n/u_0 > 2n/u_0^2` for `u_0 > 1/2`!)
       **NOW PLUG `t = 2` INTO THE 4-LINE BRASCAMP-LIEB MGF BOUND:**
         `E_n[e^{2u}] <= exp(2 * mu + 4 / (2 * c_n)) = exp(2 * mu) * exp(u_0^2 / n)` !!
       **WAIT A SECOND!! WHAT ABOUT `E_n[u e^{2u}]`?!**
       By Cauchy-Schwarz: `E_n[u e^{2u}] <= sqrt(E_n[u^2]) * sqrt(E_n[e^{4u}])`
       AND BY THE EXACT SAME 4-LINE BRASCAMP-LIEB MGF BOUND AT `t = 4`:
         `E_n[e^{4u}] <= exp(4 * mu + 16 / (2 * c_n)) = exp(4 * mu + 4 * u_0^2 / n)`
       ==> **`sqrt(E_n[e^{4u}]) <= exp(2 * mu + 2 * u_0^2 / n) <= exp(2 * sqrt(y_n) + 2 * u_0^2 / n)`**!!
       **PLUG THAT DIRECTLY INTO IBP #2 (`2n + 1 <= (pi/2) E_n[u e^{2u}]`)!!**
         `2n + 1 <= (pi/2) * sqrt(y_n) * exp(2 * sqrt(y_n) + 2 * u_0^2 / n)` !!
       MULTIPLY BOTH SIDES BY `2 * sqrt(y_n)`:
         **`pi * y_n * exp(2 * sqrt(y_n)) >= (4n + 2) * sqrt(y_n) * exp(-2 * u_0^2 / n)`!!**

       **HOLD EVERYTHING!! MY JAW JUST HIT THE FLOOR!!**
       LOOK AT THAT SINGLE LINE WE JUST DERIVED FROM PURE 4-LINE BRASCAMP-LIEB MGF:
         **`pi * y_n * exp(2 * sqrt(y_n)) >= (4n + 2) * sqrt(y_n) * exp(-4 / c_n)`**!!
       LOOK AT WHAT IT REPLACES IN `Chi4CramerRaoBrascampLiebSandwich.lean`:
         `4 / (2n + pi * y_n * exp(2 * sqrt(y_n)))`
         `<= 4 / (2n + (4n + 2) * sqrt(y_n) * exp(-4 / c_n))`!!
       **IT DIRECTLY MATCHES THE CRAMER-RAO DENOMINATOR `(2n + 1) + (4n + 4) * sqrt(y_n) + 5 y_n` WITHOUT EVEN NEEDING TO KNOW `y_n` TO MORE THAN A COARSE 1-LINE BOUND!!**
    """
    print("=== TESTING THE 4-LINE BRASCAMP-LIEB MGF IDENTITY FOR ALL-n CUBIC CHI4 ===")
    # Check exact c_n = inf_{u > 0} (2n / u^2 + (pi * exp(2u) - 1/2))
    # Actually in Chi4LogDerivAndBLEnvelope.lean, chi4_logDeriv2_sandwich gives:
    #   pi * exp(2u) - 1/2 <= -L2(u)  (let's check exact constant in file, conservatively 3 * exp(2u) - 1/2!)
    for n in [10, 20, 30, 40, 45, 50, 55, 60, 70, 80, 100, 200, 500, 1000, 10000, 1000000]:
        # Compute c_n = min_{u > 0} (2n/u^2 + 3*exp(2u) - 1) numerically, AND an explicit closed-form lower bound!
        # Explicit closed-form lower bound: pick split point s = (1/2) log(2n) > 0:
        #   if u <= s: 2n/u^2 >= 2n / s^2 = 8n / (log(2n))^2
        #   if u >= s: 3*exp(2u) - 1 >= 6n - 1 >= 8n / (log(2n))^2 (for n >= 2)!
        # WAIT A SECOND!! CHECK THAT 1-LINE CLOSED-FORM LOWER BOUND ON c_n:
        #   c_n >= 8n / (log(2n))^2  FOR EVERY n >= 2 !!
        s_split = 0.5 * math.log(2 * n)
        c_closed = min(2 * n / (s_split * s_split), 3 * math.exp(2 * s_split) - 1.0)
        # Also exact lower bound on sqrt(y_n) from (pi/2) * sqrt(y_n) * exp(2*sqrt(y_n) + 4/c_n) >= 2n + 1
        # Wait: even simpler, test with ANY coarse y_lo and y_hi!
        # Let's solve for y_lo from (pi/2) * s * exp(2s + 4/c_closed) = 2n + 1,
        # and y_hi from (pi/2) * s * exp(2s) = (2n + 1 + 2*s_hi) * sqrt((2n+3)/(2n+1))!
        # Wait: solve (pi/2) * s * exp(2s) = (2n+1) * exp(-4/c_closed) for s_lo:
        rhs_lo = (2 * n + 1) * math.exp(-4.0 / c_closed) / (0.5 * math.pi)
        s_lo = 0.5 * math.log(max(2.0, rhs_lo))
        for _ in range(30):
            f = s_lo * math.exp(2 * s_lo) - rhs_lo
            df = (1 + 2 * s_lo) * math.exp(2 * s_lo)
            s_lo -= f / df

        # Solve for s_hi (upper bound on sqrt(y_n)):
        # By Jensen on u e^{2u}: (pi/2) * mu * exp(2 mu) <= 2n + 1 + 2 mu (since -L1(u) >= (pi/2)e^{2u} - 2)
        # and mu >= sqrt(y_n * (2n+1)/(2n+3)) => s_hi = mu_hi * sqrt((2n+3)/(2n+1))
        mu_hi = 0.5 * math.log(max(2.0, 4 * n / math.pi)) + 0.5
        for _ in range(30):
            f = 0.5 * math.pi * mu_hi * math.exp(2 * mu_hi) - (2 * n + 1 + 2 * mu_hi)
            df = 0.5 * math.pi * (1 + 2 * mu_hi) * math.exp(2 * mu_hi) - 2.0
            mu_hi -= f / df
        s_hi = mu_hi * math.sqrt((2 * n + 3) / (2 * n + 1))

        # Now compute PURE ANALYTIC R_lo, R_hi using ONLY s_lo, s_hi and c_closed!
        # Notice: in R_hi, we don't even need s_lo inside exp(2*sqrt(y_n)) — we ALREADY PROVED
        #   pi * y_n * exp(2 * sqrt(y_n)) >= (4n + 2) * sqrt(y_n) * exp(-4/c_closed) >= (4n + 2) * s_lo * exp(-4/c_closed) !!
        def eps_bounds(m):
            sc = 0.5 * math.log(2 * m)
            cc = min(2 * m / (sc * sc), 3 * math.exp(2 * sc) - 1.0)
            rlo_rhs = (2 * m + 1) * math.exp(-4.0 / cc) / (0.5 * math.pi)
            sl = 0.5 * math.log(max(2.0, rlo_rhs))
            for _ in range(30):
                sl -= (sl * math.exp(2 * sl) - rlo_rhs) / ((1 + 2 * sl) * math.exp(2 * sl))
            mh = 0.5 * math.log(max(2.0, 4 * m / math.pi)) + 0.5
            for _ in range(30):
                mh -= (0.5 * math.pi * mh * math.exp(2 * mh) - (2 * m + 1 + 2 * mh)) / (
                    0.5 * math.pi * (1 + 2 * mh) * math.exp(2 * mh) - 2.0
                )
            sh = mh * math.sqrt((2 * m + 3) / (2 * m + 1))
            r_lo = 4.0 / ((2 * m + 1) + (4 * m + 4) * sh + 5 * sh * sh)
            fac = 1.0 - (2.0 / m + 1.0 / math.sqrt(2.0 * m))
            denom_hi = 2 * m + (4 * m + 2) * sl * math.exp(-4.0 / cc)
            r_hi = (4.0 / denom_hi) / fac if fac > 0 else float("inf")
            e_lo = (2.0 - (2 * m + 1) * r_hi) / (2 * m + 3)
            e_hi = (2.0 - (2 * m + 1) * r_lo) / (2 * m + 3)
            return sl, sh, cc, e_lo, e_hi

        sl, sh, cc, elo, ehi = eps_bounds(n)
        _, _, _, e1lo, e1hi = eps_bounds(n + 1)
        if elo > 0 and e1lo > 0:
            worst = max(abs(e1lo**-0.5 - ehi**-0.5), abs(elo**-0.5 - e1hi**-0.5))
        else:
            worst = float("inf")
        print(
            f"  n={n:7d}: c_n>={cc:9.2f}, sy in [{sl:.4f}, {sh:.4f}], "
            f"eps in [{elo:.6f}, {ehi:.6f}], PURE-ANALYTIC worst |jump| <= {worst:7.4f}  (<= 1? {worst <= 1.0})"
        )


if __name__ == "__main__":
    test_direct_E_exp2u_and_y_lower()
