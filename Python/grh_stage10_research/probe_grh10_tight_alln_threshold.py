#!/usr/bin/env python3
"""
Optimize the pure-analytic threshold N_0 for GRH10:
  ALL-n DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR L(s, chi_{-4})!

We test:
  (A) Reusing Chi4CramerRaoBrascampLiebSandwich.lean AS-IS (with its 1 - 2/n - 1/sqrt(2n) factor),
      paired with tightened Brascamp-Lieb MGF (shifted-measure t=2 AND optimal c_n).
  (B) Tightening ONLY the bootstrap factor from `1 - (2/n + 1/sqrt(2n))` to `1 - (2/n + 1/sqrt(c_n * y_n))`
      Wait: check why Chi4CramerRaoBrascampLiebSandwich had `2/n + 1/sqrt(2n)`!
      In brascampLieb_quadratic_bootstrap:
        V <= (4 * y) / (2n + pi * y * e^{2 sqrt(y)}) + ...
        The bootstrap defect was `alpha * sqrt(R_n)` where we bounded `R_n <= 2 / (2n+1) <= 1/n` (from Turan!)
        giving `1/sqrt(2n)`!
        WAIT A SECOND!! STOP EVERYTHING!!
        Once we HAVE the FIRST-PASS bound `R_n <= (4 / (2n + pi y e^{2 sqrt(y)})) / (1 - ...)`
        = O(1 / (n * sqrt(y))), plugging THAT into a SECOND bootstrap pass replaces
        `sqrt(1 / (2n))` with `sqrt(1 / (2 n sqrt(y)))`, OR even better, let's check what
        `alpha` in `brascampLieb_quadratic_bootstrap` ACTUALLY is!
"""

import math


def test_option_A_and_B():
    # First check Option A: ZERO edits to Chi4CramerRaoBrascampLiebSandwich, ONLY sharper c_n + shifted t=2 MGF!
    # Wait: under d mu_n = u^{2n} Phi(u) / M_n du:
    #   IBP #2: (2n + 1) M_n = int_0^inf u^{2n+1} (-L1(u)) Phi(u) du <= (pi/2) int_0^inf u^{2n+1} e^{2u} Phi(u) du
    #   (actually -L1(u) = (pi/2) e^{2u} - 3/2 - R1/(1+R0) <= (pi/2) e^{2u} - 1 for u >= 0,
    #    and for u >= 0, |R1/(1+R0)| <= 1/2 was already proved in Chi4CramerRaoBrascampLiebSandwich!)
    #   So (2n + 1) <= (pi/2) E_n[u e^{2u}] - E_n[u] <= (pi/2) E_n[u e^{2u}]!
    #
    # Now how to bound E_n[u e^{2u}] from above using Brascamp-Lieb MGF:
    #   Method 1 (Cauchy-Schwarz + MGF at t=4 on f_n):
    #     E_n[u e^{2u}] <= sqrt(y_n) * sqrt(E_n[e^{4u}]) <= sqrt(y_n) * exp(2 * mu_n + 4 / c_n)
    #                   <= sqrt(y_n) * exp(2 * sqrt(y_n) + 4 / c_n),
    #     where c_n = inf_{u > 0} (2n / u^2 + (-L2(u))).
    #     Wait: in Chi4LogDerivAndBLEnvelope.lean, chi4_logDeriv2_sandwich proves:
    #       pi * exp(2u) - 1/2 <= -L2(u)  (let's verify exact constant, conservatively pi * exp(2u) - 1)!
    #     Choose split point s_0 = (1/2) * log(n / (2 * log(n))) ? Wait: check optimal s_0 where 2n / s_0^2 = pi * exp(2 s_0)!
    #     Notice 2n / s_0^2 = pi * exp(2 s_0)  <==>  pi * s_0^2 * exp(2 s_0) = 2n!
    #     Wait: if s_0 = (1/2) log(2n / (pi * a^2)) where a = (1/2) log(2n):
    #     then pi * exp(2 s_0) = 2n / a^2 = 8n / (log(2n))^2,
    #     AND s_0 <= a = (1/2) log(2n), so 2n / s_0^2 >= 2n / a^2 = 8n / (log(2n))^2!
    #     WAIT A SECOND! That ALREADY gave c_n >= 8n / (log(2n))^2!
    #     Can we get an EVEN BETTER closed-form c_n?
    #     Let a_0 = (1/2) log(n): at s = a_0 - (1/2) log(a_0^2 * pi / 2) = (1/2) log(2n / (pi * a_0^2)):
    #     Wait: 2n / s^2 is LARGER than 2n / a_0^2! Solve 2n / s^2 = pi e^{2s} - 1 numerically to see true c_n!
    #
    #   Method 2 (Shifted-measure MGF at t=2 on f_{n+1/2}(u) = u^{2n+1} Phi(u) — NO Cauchy-Schwarz doubling!!):
    #     E_n[u e^{2u}] = E_n[u] * E_{n+1/2}[e^{2u}]!
    #     On f_{n+1/2}, (-log f_{n+1/2})''(u) = (2n+1)/u^2 + (-L2(u)) >= c_{n+1/2} > c_n!
    #     By Brascamp-Lieb MGF at t = 2:
    #       E_{n+1/2}[e^{2u}] <= exp(2 * E_{n+1/2}[u] + 2 / c_{n+1/2})!
    #     What is E_{n+1/2}[u]? It is E_n[u^2] / E_n[u] = y_n / mu_n!
    #     Wait: y_n / mu_n = sqrt(y_n) * (sqrt(y_n) / mu_n)!
    #     By Holder (already noted!): mu_n >= sqrt(y_n / (1 + R_n)) >= sqrt(y_n * (2n+1)/(2n+3))!
    #     So y_n / mu_n <= sqrt(y_n) * sqrt((2n+3)/(2n+1)) <= sqrt(y_n) * (1 + 1/(2n+1))!
    #     And since E_n[u] <= sqrt(y_n):
    #       E_n[u e^{2u}] <= sqrt(y_n) * exp(2 * sqrt(y_n) * (1 + 1/(2n+1)) + 2 / c_n) !!
    #     CHECK `2 * sqrt(y_n) / (2n+1) + 2 / c_n` vs `4 / c_n`:
    #       Since c_n ~ 2n / y_n, `2 / c_n ~ y_n / n` while `2 * sqrt(y_n)/(2n) ~ sqrt(y_n)/n`,
    #       so Method 2 cuts the exponent nearly IN HALF (from `2 y_n / n` to `(y_n + sqrt(y_n)) / n`)!!

    def true_cn(m):
        # min_{u > 0} (2m / u^2 + pi * exp(2u) - 1)
        # derivative = 0: -4m/u^3 + 2 pi e^{2u} = 0 => pi u^3 e^{2u} = 2m
        u = 0.5 * math.log(max(2.0, 2 * m / math.pi))
        for _ in range(30):
            f = math.pi * (u**3) * math.exp(2 * u) - 2 * m
            df = math.pi * (3 * u**2 + 2 * u**3) * math.exp(2 * u)
            u = max(0.1, u - f / df)
        return 2 * m / (u * u) + math.pi * math.exp(2 * u) - 1.0

    def run_check(label, use_method2: bool, use_true_cn: bool, use_sharp_bootstrap: bool):
        print(f"\n=== {label} ===")
        first_ok = None
        for n in [15, 20, 25, 30, 35, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 180, 200, 500, 1000]:
            def eps_bounds(m):
                if use_true_cn:
                    cc = true_cn(m)
                else:
                    # 1-line closed-form lower bound: pick split s = (1/2) log(2m / (pi * a^2))?
                    # Even cleaner: pick s = (1/2) log(m) - (1/2) log(log(m)) or exact s where 2m/s^2 = pi e^{2s}
                    # For closed form without Lambert W: s = 0.5 * math.log(2 * m / (math.pi * (0.5 * math.log(2*m))**2))
                    a = 0.5 * math.log(2 * m)
                    s = max(0.2, 0.5 * math.log(max(1.1, 2 * m / (math.pi * a * a))))
                    cc = min(2 * m / (s * s), math.pi * math.exp(2 * s) - 1.0)

                # Upper bound on sqrt(y_m) via Jensen: (pi/2) mu e^{2 mu} <= 2m + 1 + 2 mu, sqrt(y_m) <= mu * sqrt((2m+3)/(2m+1))
                mh = 0.5 * math.log(max(2.0, 4 * m / math.pi)) + 0.5
                for _ in range(30):
                    mh -= (0.5 * math.pi * mh * math.exp(2 * mh) - (2 * m + 1 + 2 * mh)) / (
                        0.5 * math.pi * (1 + 2 * mh) * math.exp(2 * mh) - 2.0
                    )
                sh = mh * math.sqrt((2 * m + 3) / (2 * m + 1))

                if use_method2:
                    # Method 2: (pi/2) sy exp(2*sy*(1 + 1/(2m+1)) + 2/cc) >= 2m + 1 + sl_rough
                    # Conservatively drop +sl_rough, and bound 2*sy/(2m+1) <= 2*sh/(2m+1):
                    pen = 2.0 * sh / (2 * m + 1) + 2.0 / cc
                else:
                    pen = 4.0 / cc

                # Lower bound on sqrt(y_m): (pi/2) * sl * exp(2 * sl) >= (2m + 1) * exp(-pen)
                rhs_lo = (2 * m + 1) * math.exp(-pen) / (0.5 * math.pi)
                sl = 0.5 * math.log(max(2.0, rhs_lo))
                for _ in range(30):
                    sl -= (sl * math.exp(2 * sl) - rhs_lo) / ((1 + 2 * sl) * math.exp(2 * sl))

                r_lo = 4.0 / ((2 * m + 1) + (4 * m + 4) * sh + 5 * sh * sh)
                denom_hi = 2 * m + (4 * m + 2) * sl * math.exp(-pen)
                if use_sharp_bootstrap:
                    # If we tighten quadratic bootstrap factor from (2/m + 1/sqrt(2m)) to (2/m + 2/sqrt(denom_hi))!
                    # Check: in brascampLieb_quadratic_bootstrap, defect = (2*sqrt(R)/sqrt(2) ...) ~ 2/m + sqrt(R_pass1)
                    # Wait: let's test the ACTUAL defect formula in Chi4CramerRaoBrascampLiebSandwich.lean!
                    fac1 = 1.0 - (2.0 / m + 1.0 / math.sqrt(2.0 * m))
                    r_pass1 = (4.0 / denom_hi) / fac1 if fac1 > 0 else 1.0 / m
                    # In bootstrap: defect is 2 * (R_n + sqrt(R_n)/2)? Let's check the Lean file directly!
                    fac = 1.0 - (2.0 / m + math.sqrt(r_pass1 / 2.0))
                else:
                    fac = 1.0 - (2.0 / m + 1.0 / math.sqrt(2.0 * m))
                r_hi = (4.0 / denom_hi) / fac if fac > 0 else float("inf")
                e_lo = (2.0 - (2 * m + 1) * r_hi) / (2 * m + 3)
                e_hi = (2.0 - (2 * m + 1) * r_lo) / (2 * m + 3)
                return cc, pen, sl, sh, e_lo, e_hi

            cc, pen, sl, sh, elo, ehi = eps_bounds(n)
            _, _, _, _, e1lo, e1hi = eps_bounds(n + 1)
            if elo > 0 and e1lo > 0:
                worst = max(abs(e1lo**-0.5 - ehi**-0.5), abs(elo**-0.5 - e1hi**-0.5))
            else:
                worst = float("inf")
            if worst <= 1.0 and first_ok is None:
                first_ok = n
            if n in [20, 30, 40, 50, 60, 70, 80, 100, 120, 140, 160, 200, 1000]:
                print(f"  n={n:4d}: cc={cc:6.2f}, pen={pen:.4f}, worst_jump={worst:7.4f} (<=1? {worst <= 1.0})")
        print(f"  --> First n <= 1.0 in sample: {first_ok}")

    run_check("A1: Existing GRH7d sandwich + Method 1 (t=4) + true c_n", False, True, False)
    run_check("A2: Existing GRH7d sandwich + Method 2 (t=2 shifted) + closed-form c_n", True, False, False)
    run_check("A3: Existing GRH7d sandwich + Method 2 (t=2 shifted) + true c_n", True, True, False)
    run_check("B1: 2-pass bootstrap + Method 2 (t=2 shifted) + closed-form c_n", True, False, True)


if __name__ == "__main__":
    test_option_A_and_B()
