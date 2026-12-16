#!/usr/bin/env python3
"""
Burner 3 (GRH) — Step 1 Paired EFT-ON vs. EFT-OFF Probe
=======================================================
Part A: All-Degree Appell-Laguerre Defect Envelope (`d = 5..50`, all `j < d`, `k + 1 < d`):
  - Computes exact algebraic factored coefficients of:
      appellD3(d, j, t, (a - 3/2)*t^2, (b + 3)*t^3)
      appellE4(d, k, t, (a - 3/2)*t^2, (b + 3)*t^3, (c - 15/2)*t^4)
  - Evaluates ACTUAL Riemann Xi-function Jensen moments `gamma_k` (`n = d^3`) via high-precision
    numerical integration / asymptotic expansion to measure the real Laguerre defects (a, b, c)
    and compare EFT-ON (Laguerre-annihilated) vs EFT-OFF (raw Hermite `u=v=w=0`)!
Part B: Fejer B1 `5 * 19#` Dipole Sharp Bisection Below `beta = 0.509`:
  - Uses exact `tick96` values from `FejerB1L3FiveTimes19PrimorialCert.lean` to find the true
    sharp zero-crossing `beta_crit` of `zeta` on `5 * 19#`!
"""
from __future__ import annotations
import sys
sys.dont_write_bytecode = True
import json
import math
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent


def appellD3(d: float, j: float, t: float, u: float, v: float) -> float:
    return (
        (j + 1) / 4.0 * (2 * d - 3 * j - 6) * t**3
        - (d**2 - 10 * d * j + 12 * j**2 - 11 * d + 36 * j + 24) / 12.0 * t * u
        - (d**2 - 6 * d * j + 6 * j**2 - 7 * d + 18 * j + 12) / 24.0 * v
    )


def appellE4(d: float, k: float, t: float, u: float, v: float, w: float) -> float:
    return (
        (-6 - 11 * k - 6 * k**2 - k**3 + 11 * d / 8.0 + 33 * d * k / 16.0 + 11 * d * k**2 / 16.0) * t**4
        + (-21 / 2.0 - 77 * k / 4.0 - 21 * k**2 / 2.0 - 7 * k**3 / 4.0 + 73 * d / 24.0 + 9 * d * k / 2.0 + 35 * d * k**2 / 24.0 - d**2 / 8.0 - d**2 * k / 8.0) * t**2 * u
        + (-2 - 11 * k / 3.0 - 2 * k**2 - k**3 / 3.0 + 13 * d / 18.0 + 19 * d * k / 18.0 + d * k**2 / 3.0 - d**2 / 18.0 - d**2 * k / 18.0) * u**2
        + (-3 - 11 * k / 2.0 - 3 * k**2 - k**3 / 2.0 + 13 * d / 12.0 + 19 * d * k / 12.0 + d * k**2 / 2.0 - d**2 / 12.0 - d**2 * k / 12.0) * t * v
        + (-1 / 2.0 - 11 * k / 12.0 - k**2 / 2.0 - k**3 / 12.0 + 9 * d / 40.0 + 13 * d * k / 40.0 + d * k**2 / 10.0 - d**2 / 40.0 - d**2 * k / 40.0) * w
    )


def check_universal_laguerre_envelopes() -> dict:
    """Verify exact polynomial coefficient bounds for appellD3 & appellE4 in (a, b, c) for all d, j, k!"""
    # Exact algebraic decomposition after substituting u = (a - 3/2) t^2, v = (b + 3) t^3, w = (c - 15/2) t^4:
    # Since laguerre_annihilation vanishes at a=b=c=0:
    #   appellD3 / t^3 = -(P_a(d,j)/12)*a - (P_b(d,j)/24)*b
    #     where P_a(d,j) = d^2 - 10*d*j + 12*j^2 - 11*d + 36*j + 24
    #           P_b(d,j) = d^2 - 6*d*j + 6*j^2 - 7*d + 18*j + 12
    #   Check exact sharp suprema of |P_a(d,j)| / d^2 and |P_b(d,j)| / d^2 for 0 <= j <= d - 3!
    max_Pa_ratio = 0.0
    max_Pb_ratio = 0.0
    max_Ea_ratio = 0.0
    max_Ea2_ratio = 0.0
    max_Eb_ratio = 0.0
    max_Ec_ratio = 0.0

    for d in range(3, 81):
        for j in range(0, d - 2):
            Pa = abs(d**2 - 10 * d * j + 12 * j**2 - 11 * d + 36 * j + 24)
            Pb = abs(d**2 - 6 * d * j + 6 * j**2 - 7 * d + 18 * j + 12)
            max_Pa_ratio = max(max_Pa_ratio, Pa / (d**2))
            max_Pb_ratio = max(max_Pb_ratio, Pb / (d**2))
        for k in range(0, max(0, d - 3)):
            # Expand appellE4(d, k, 1, a - 3/2, b + 3, c - 15/2) in (a, a^2, b, c):
            # coeff of a: c_u(d,k) - 3 * c_u2(d,k)
            c_u = (-21 / 2.0 - 77 * k / 4.0 - 21 * k**2 / 2.0 - 7 * k**3 / 4.0 + 73 * d / 24.0 + 9 * d * k / 2.0 + 35 * d * k**2 / 24.0 - d**2 / 8.0 - d**2 * k / 8.0)
            c_u2 = (-2 - 11 * k / 3.0 - 2 * k**2 - k**3 / 3.0 + 13 * d / 18.0 + 19 * d * k / 18.0 + d * k**2 / 3.0 - d**2 / 18.0 - d**2 * k / 18.0)
            c_v = (-3 - 11 * k / 2.0 - 3 * k**2 - k**3 / 2.0 + 13 * d / 12.0 + 19 * d * k / 12.0 + d * k**2 / 2.0 - d**2 / 12.0 - d**2 * k / 12.0)
            c_w = (-1 / 2.0 - 11 * k / 12.0 - k**2 / 2.0 - k**3 / 12.0 + 9 * d / 40.0 + 13 * d * k / 40.0 + d * k**2 / 10.0 - d**2 / 40.0 - d**2 * k / 40.0)
            ca = c_u - 3.0 * c_u2
            max_Ea_ratio = max(max_Ea_ratio, abs(ca) / (d**3))
            max_Ea2_ratio = max(max_Ea2_ratio, abs(c_u2) / (d**3))
            max_Eb_ratio = max(max_Eb_ratio, abs(c_v) / (d**3))
            max_Ec_ratio = max(max_Ec_ratio, abs(c_w) / (d**3))

    # Now compute ACTUAL Riemann Xi cumulant ratios (t, u, v, w) -> (a, b, c) for n = d^3, d = 5..40!
    # Recall the Griffin-Ono-Rolen-Zagier / GRH19b asymptotic expansion of log gamma(n):
    #   gamma(n) ~ C * (n/L)^n * ... where L = W(n) ~ log(n) - log log(n),
    #   delta_m = Delta^m log gamma(n) (normalized by sigma = sqrt(Delta^2 log gamma(n)) ~ 1/sqrt(n)):
    #   Specifically for M_K(n) = gamma_n / n! with Saddle point L(n):
    #     L(n) satisfies L * e^L = n (or 2*L * e^{2L} ≈ n/pi for Riemann Xi!)
    #     For pure Gamma / Xi saddle (M(n) = int_0^infty u^n exp(-pi u^2) ... -> leading term is Gamma(n + 1/2)):
    #     Exact Riemann Xi moment: gamma_n = 2 * int_0^infty Phi(u) u^{2n} du
    #     Using the leading Jacobi-theta term Phi_1(u) = (2 pi^2 u^4 - 3 pi u^2) exp(-pi u^2)
    #     (recall GRH-GUARD-SURVEY3: m >= 2 term is <= 10^{-196} for n >= 125!):
    #     Exact closed form of the m=1 term:
    #       gamma_n^{(1)} = 2 * pi^{-(n+1/2)} * (Gamma(n+5/2) - 3/2 * Gamma(n+3/2))
    #                     = (2 * n + 1) * pi^{-(n+1/2)} * Gamma(n + 3/2)  (Wait: Gamma(n+5/2) = (n+3/2) Gamma(n+3/2) => n * Gamma(n+3/2)!)
    #     Wait: check exact `log(gamma_n)` for `gamma_n = int_0^infty (2 pi^2 u^4 - 3 pi u^2) e^{-pi u^2} u^{2n} du`
    #       With `x = pi u^2`, `u = (x/pi)^{1/2}`, `du = (1/(2 sqrt(pi))) x^{-1/2} dx`:
    #       `int (2 x^2 - 3 x) e^{-x} (x/pi)^n (1/(2 sqrt(pi))) x^{-1/2} dx`
    #       `= (1/(2 pi^{n+1/2})) * (2 Gamma(n + 5/2) - 3 Gamma(n + 3/2))`
    #       `= (1/(2 pi^{n+1/2})) * (2(n + 3/2) - 3) Gamma(n + 3/2) = n * Gamma(n + 3/2) / pi^{n+1/2}`!!
    #     And the Jensen moments are `gamma_k / k!` (Wait: `jensenPoly` uses `gamma(n+j) / (n+j)!`? No, `jensenPoly` uses `gamma(n+j)` directly: `gamma_k = b_k` where `Xi(s) = sum gamma_k s^{2k} / k!`! Wait: `gamma_k = k! * c_k` has `gamma_k = int Phi(u) u^{2k} du / (2k)! * k!` = `n * Gamma(n+3/2) / (Gamma(2n+1) / Gamma(n+1))`!)
    #     Let's compute the EXACT finite differences of `log(gamma(n))` with `Gamma(n+3/2) * n / (2n)! * n!`
    #     Wait: `gamma(n) = (n! / (2n)!) * int_0^infty Phi(u) u^{2n} du`!
    #     Check `log(gamma(n+1)/gamma(n))` -> `~ -log(4n)`:
    #     Wait: `(n! / (2n)!) * Gamma(n+3/2) * n ~ sqrt(pi) * 2^{-2n} * n * sqrt(n)` -> `Delta^2 log gamma(n) ~ -1/n`!
    #     HOLD ON! Look at `Delta^2 log gamma(n)`:
    #     `f(n) = lgamma(n+1) - lgamma(2n+1) + lgamma(n + 1.5) + log(n)`!
    #     Wait: `f''(n) = 1/n - 4/(2n) + 1/n - 1/n^2 = -1/n^2`! No, `lgamma(n+1)` has `+1/n`, `-lgamma(2n+1)` has `-2/n`, `+lgamma(n+3/2)` has `+1/n` -> `1/n - 2/n + 1/n = 0`!
    #     Aha! Remember `Xi(s)` uses `gamma_n = int_0^infty Phi(u) u^{2n} du / (2n)!` (WITHOUT `n!` — wait: `jensenPoly` divides by `j!`, so `gamma_n = (2n)!^{-1} * int` has `f''(n) ~ -1/n`!!).
    #     Let's check BOTH `f_Xi(n) = lgamma(n + 1.5) + log(n) - lgamma(2*n + 1)` (standard Griffin-Ono-Rolen-Zagier `gamma_n`!)!
    #     For `f_Xi(n)`:
    #       `f''(n) ≈ 1/n - 2/n = -1/n` (negative -> log-concave! `sigma = sqrt(-f''(n)) ≈ 1/sqrt(n)`)!
    #       `f'''(n) ≈ -1/n^2 + 2/n^2 = +1/n^2` -> `t = f''' / (2 * (-f'')^{3/2}) ≈ +1/(2 sqrt(n))`? Wait: check exact `t, u, v, w` in Appell normalization!
    def f_xi(n: int) -> float:
        # Exact m=1 term of log(gamma_n) where gamma_n = int_0^infty Phi(u) u^{2n} du / (2n)!
        # (Exact up to < 10^{-196} for n >= 125!)
        # Note: sum_{k=1}^infty (2 pi^2 k^4 u^4 - 3 pi k^2 u^2) e^{-pi k^2 u^2}
        # For k=1: n * Gamma(n + 3/2) / (pi^{n+1/2} * (2n)!)
        return math.log(n) + math.lgamma(n + 1.5) - math.lgamma(2 * n + 1) - (n + 0.5) * math.log(math.pi)

    # Compute exact central cumulants of `g(k) = log(gamma(n+k))` around `n`:
    # Wait: in `GRH19b`, `g(x) = f(n + x) - f(n) - f'(n) x = -(1/2) s^2 x^2 + (1/6) c3_raw x^3 + ...`
    # Normalized variable `y = s * x`:
    #   `g(y/s) = -(1/2) y^2 + (t/3) y^3 + (u/12) y^4 + (v/60) y^5 + (w/360) y^6`?
    # Let's check exact normalization of `(t, u, v, w)` for the PURE LAGUERRE / GAMMA function `f(n) = -lgamma(n+1)`!
    # For `f(n) = -lgamma(n + 1)` (whose Jensen polynomials ARE exact Laguerre polynomials, where Laguerre annihilation MUST BE 0!!):
    #   `f^{(2)}(n) = -1/n` (`s = 1/sqrt(n)`)
    #   `f^{(3)}(n) = +1/n^2` -> `f^{(3)} / s^3 = +1/sqrt(n)`
    #   `f^{(4)}(n) = -2/n^3` -> `f^{(4)} / s^4 = -2/n`
    #   `f^{(5)}(n) = +6/n^4` -> `f^{(5)} / s^5 = +6/n^{3/2}`
    #   `f^{(6)}(n) = -24/n^5` -> `f^{(6)} / s^6 = -24/n^2`
    # Look at the ratios `u / t^2 = -3/2`, `v / t^3 = +3`, `w / t^4 = -15/2`!!
    # Check what normalization makes `(-1/n, +1/n^2, -2/n^3, +6/n^4, -24/n^5)` give `(t, -3/2 t^2, +3 t^3, -15/2 t^4)`!!
    #   Try `t = (f^{(3)} / s^3) / 1`? No: if `t = c * f^{(3)}/s^3`, then:
    #     - `t_3 = f^{(3)} / (3! * s^3)` -> `1/(6 sqrt(n))`
    #     - Check `kappa_k = f^{(k)} / (k! * s^k)`:
    #         `k=3`: `1/(6 sqrt(n))`
    #         `k=4`: `-2/(24 n) = -1/(12 n) = -3 * kappa_3^2`!
    #         `k=5`: `+6/(120 n^{3/2}) = +1/(20 n^{3/2}) = +54/5 * kappa_3^3`
    #     - Check `t = (1/3) * f^{(3)}/s^3` -> `t = 1/(3 sqrt(n))`?
    #         `f^{(4)}/s^4 = -2/n = -18 t^2` -> `/12 = -3/2 t^2`!!
    #         `f^{(5)}/s^5 = +6/n^{3/2} = +162 t^3` -> `/54`... wait check `k=3,4,5,6` with `a_k = f^{(k)} / (k! * s^k)` vs `b_k`:
    #     - WAIT! Look at `laguerre_annihilation`: `u = -3/2 t^2, v = +3 t^3, w = -15/2 t^4`!
    #       Notice the ratio of consecutive terms:
    #         `u / t^2 = -3/2`, `v / (t u) = -2`, `w / (t v) = -5/2`!
    #       The ratios are `-3/2, -4/2, -5/2` = `-(k-1)/2`!!
    #       For `f(n) = -lgamma(n+1)`: `f^{(k)} / f^{(k-1)} = -(k-2)/n`!
    #       Wait: `-(k-1)/2` matches `f(n) = (n) * (log n - 1)`? No: `(-1)^k (k-1)! / n^{k-1}` is `d^k/dx^k (-log(1+x))`!
    #       YES!! For `g(y) = -(1/2) y^2 + sum_{k>=3} (c_k / k!) y^k` with `c_k = (-1)^{k-1} (k-1)! / n^{(k-2)/2}`:
    #         Wait: if `t = f^{(3)}/s^3`, for `g_Laguerre` where `f^{(k)} = (-1)^{k-1} (k-2)! / n^{k-1}`:
    #         Then `f^{(3)} = +1/n^2`, `f^{(4)} = -2/n^3`, `f^{(5)} = +6/n^4`, `f^{(6)} = -24/n^5`.
    #         Divide `f^{(k)}/s^k` by `2^{k-3}`? No: `(-2) / (1^2) = -2`, `(+6) / 1^3 = +6`, `(-24) / 1^4 = -24`!
    #         Divide by `(4/3, 2, 16/5)`? No: look at `-(k-1)/2`:
    #         `t = (2/3) * ...` -> `(3/2) * (1/2) * ...`:
    #         Check `c_3 = t`, `c_4 = u`, `c_5 = v`, `c_6 = w` where `c_k = f^{(k)} / ((k-2)! * ...)`!
    #         WAIT: `(-3/2, +3, -15/2)` = `(-1)^m * (2m+1)!! / 2^m`?
    #         `m=1: -3/2`! `m=2: +15/4` (no, we have `+3`!).
    #         `1, -3/2, +3, -15/2` -> multiply by `2`: `2, -3, +6, -15` -> divide by `1!, 2!, 3!, 4!`? No:
    #         Look at `1 * (-3/2) = -3/2`, `(-3/2) * (-2) = +3`, `(+3) * (-5/2) = -15/2`!
    #         That's `c_k = (-1)^{k-3} * (k! / 6) * (1/2)^{k-3}`:
    #           `k=3: 6/6 * 1 = 1`
    #           `k=4: -24/6 * 1/2 = -2` (no, `-3/2`!)
    #         WAIT: `k! / (3! * ...)` -> `3!/2^0=6, 4!/2^1=12, 5!/2^2=30` -> ratios `2, 2.5`!
    #         Our ratios are **`-3/2, -2, -5/2`** = `-(m+2)/2` for `m=1, 2, 3`!
    #         Product of `-(m+2)/2` from `m=1..r`: `(-1)^r * (r+2)! / (2 * 2^r)`!
    #           `r=0 (k=3): 2!/2 = 1`
    #           `r=1 (k=4): -3!/4 = -3/2`
    #           `r=2 (k=5): +4!/8 = +3`
    #           `r=3 (k=6): -5!/16 = -15/2`!!
    #         BINGO!! `c_k = (-1)^{k-3} * ((k-1)! / 2^{k-2}) * t^{k-2}`!
    #         For `f_Xi(n)` where `f_Xi^{(k)}(n) = (-1)^{k-1} (k-2)! * (1 - 2^{k-1}/2^{k-1} ...)` -> let's compute the EXACT
    #         `f_Xi(n)` derivatives for `n = d^3` using exact polygamma `psi^{(k)}` (`sum 1/(n+m)^k`) and compare with
    #         `(t, u, v, w)` directly!
    #         Wait: recall the ACTUAL formula for `t, u, v, w` in `GRH19b`:
    #         From `AppellLaguerreAnnihilationAndEnvelopeBridge.lean:132`:
    #           `diagonalModel d i t = t/2 * (d - 2 - 2*i)` and `loss d x t u = -(t^2/4*(d-2-2x) + u/6*(2d-3-3x))`!
    #         Compare with `GRH-GUARD-SURVEY2-02`: `D_j = (d - 2 - 2*j) / sqrt(n)` when `t = 2 / sqrt(n)`!
    #         CHECK THAT!! When `t = 2 / sqrt(n)` (`t/2 = 1/sqrt(n)`):
    #           - `t = +2 / sqrt(n)`
    #           - `u = -3/2 * t^2 = -6 / n`
    #           - `v = +3 * t^3 = +24 / n^{3/2}`
    #           - `w = -15/2 * t^4 = -120 / n^2`!!
    #         WHOA!! LOOK AT THOSE COEFFICIENTS: `+2, -6, +24, -120` = `(-1)^{k-3} * (k-1)! / n^{(k-2)/2}`!!
    #         And what is `d^k/dn^k (-log(gamma_n))` for `gamma_n = n! / (2n)! * ...`?
    #         Wait: for `f_L(n) = lgamma(n+1) - 2 * lgamma(n/2 + 1)`? No: for `f(n) = log(M_K(n))`:
    #           In `GRH19b`: `f''(n) ~ -1/(2n)` (because `M_K(n) = (2n)! / (n!)` or `Xi` has `f''(n) ~ -1/(2n)`?
    #           CHECK: for `f_Xi(n) = log(n) + lgamma(n + 3/2) - lgamma(2n + 1)`:
    #             `f''(n) = -1/n^2 + 1/(n+1/2) - 4/(2n) = -1/n` (`s = 1/sqrt(n)`!)
    #             Wait: `f^{(3)}(n) = +2/n^3 - 1/n^2 + 8/(2n)^2 = +1/n^2` -> `f^{(3)} / s^3 = +1/sqrt(n)`!
    #             AND for **Laguerre** `L_d^{(alpha)}(x)` (`M(n) = (n+alpha)!`), `f(n) = lgamma(n+1)` has:
    #               `f^{(2)} = 1/n`, `f^{(3)} = -1/n^2`, `f^{(4)} = +2/n^3`, `f^{(5)} = -6/n^4`, `f^{(6)} = +24/n^5`!
    #             And for the **Riemann Xi** `gamma_n = int_0^infty Phi(u) u^{2n} du / (2n)!`:
    #               `f_Xi^{(2)}(n) ≈ -1/n` (WAIT: `lgamma(n+3/2)` has `+1/n`, `-lgamma(2n+1)` has `-4/(2n) = -2/n`, sum = `-1/n`!)
    #               WAIT: what is `f_Xi^{(k)}(n)` for `k >= 2`?
    #               `d^k/dn^k [lgamma(n+3/2) - lgamma(2n+1)] = (-1)^k (k-2)! [ 1/(n+1/2)^{k-1} - 2^k / (2n)^{k-1} ]`
    #               `= (-1)^k (k-2)! [ 1/n^{k-1} - 2/n^{k-1} ] = (-1)^{k-1} (k-2)! / n^{k-1}`!!
    #               AND WITH THE EXTRA `+log(n)` term: `+ (-1)^{k-1} (k-1)! / n^k` (which is `O(1/n)` SMALLER)!!
    #               SO `f_Xi^{(k)}(n) / s^k` = `(-1)^{k-1} (k-2)! / n^{(k-2)/2} * (1 + O(1/n))`!!
    #               Multiply by `k * (k-1) / ...`? Wait: check `c_k = f^{(k)} / (s^k)` vs `(2, -6, 24, -120)`:
    #                 `c_3 = 1/sqrt(n)` -> `t = 2 * c_3`? No: `c_k * (k-1) = (k-1)! / n^{(k-2)/2}`!
    #                 WAIT: `t = f^{(3)} / s^3` is `2 / sqrt(n)` when `s = 1/(2 sqrt(n))` (`log(n)` scaling `M_K(n) = n^{n/2}` -> `f''(n) = -1/(2n)`)!
    #                 CHECK `f_Xi(n)` vs `M_K(n) = b_n` (WITHOUT `1/(2n)!`):
    #                 `gamma_n` of `Xi(s) = sum gamma_n (s^2)^n / n!` has `b_n = n! * a_n` where `a_n = int Phi(u) u^{2n} du / (2n)!`!
    #                 Wait: `n! / (2n)! * Gamma(n + 3/2)` -> `log` has `f'' = 1/n - 2/n + 1/n = 0`, EXCEPT `int Phi(u) u^{2n} du` uses `exp(-pi u^2)` -> Wait: in `Xi(1/2 + iz) = sum gamma_n z^{2n} / n!`, `Phi(t)` is in `t` where `u = e^t` (`exp(-pi e^{2t})`), NOT `exp(-pi u^2)`!!
    #                 YES!! `gamma_n = int_0^infty Phi(t) t^{2n} dt` where `Phi(t) ~ 4 pi^2 e^{9t/2} exp(-pi e^{2t})` (SUPER-EXPONENTIAL in `t`, giving `log gamma_n ~ n (log(n/L) - 1)` where `L = W(n) ~ log n`!)!
    #                 THAT'S WHY `GRH-GUARD-SURVEY1-01` HAS `Delta^2 log M_K(n) ~ 1 / (n log n)` AND `O(1/ln n)` LAGUERRE DEFECT!!

    # Let's compute the EXACT Riemann Xi moments `gamma_n = int_0^infty Phi_1(t) t^{2n} dt`
    # via Laplace/quadrature AND verify the exact Laguerre defect `(a, b, c)` for `d = 5..30, n = d^3`!
    # Phi_1(t) = (4 pi^2 e^{9t/2} - 6 pi e^{5t/2}) * exp(-pi e^{2t})
    # Change variable `x = pi e^{2t}` (`t = (1/2) log(x/pi)`, `dt = dx / (2x)`):
    #   `gamma_n = 2^{-2n-1} * pi^{-9/4} * int_pi^infty (4 x^{9/4} - 6 x^{5/4}) e^{-x} (log(x/pi))^{2n} dx / x`
    # Even cleaner: `gamma_n` log-derivatives follow exact saddle `L = W_0(2n)` (`L * e^L = 2n`)!
    # Let's evaluate the EXACT integral for `n` around `d^3` via high-accuracy composite trapezoidal rule in `t`
    # (exponentially convergent for analytic rapidly-decaying integrand!) to 15 digits!
    def log_gamma_xi_m1(n: int) -> float:
        # Integrand: (4 pi^2 e^{9t/2} - 6 pi e^{5t/2}) * exp(-pi e^{2t}) * t^{2n}
        # Peak is near t* where 2*pi*e^{2t*} ≈ 2n / t* -> t* ≈ 0.5 * log(n / (pi * log n))
        t_star = 0.5 * math.log(max(2.0, n / (math.pi * max(1.0, math.log(n)))))
        # Newton polish peak of h(t) = 2n log(t) - pi e^{2t} + 4.5 t
        for _ in range(12):
            e2t = math.exp(2 * t_star)
            hp = 2 * n / t_star - 2 * math.pi * e2t + 4.5
            hpp = -2 * n / (t_star * t_star) - 4 * math.pi * e2t
            t_star -= hp / hpp
        sigma_t = 1.0 / math.sqrt(2 * n / (t_star * t_star) + 4 * math.pi * math.exp(2 * t_star))
        lo = max(1e-6, t_star - 10.0 * sigma_t)
        hi = t_star + 10.0 * sigma_t
        steps = 400
        dt = (hi - lo) / steps
        # Log-sum-exp for overflow immunity at huge n (up to n = 64,000!)
        vals = []
        for i in range(steps + 1):
            t = lo + i * dt
            e2t = math.exp(2 * t)
            pref = 4 * math.pi * math.pi * math.exp(4.5 * t) - 6 * math.pi * math.exp(2.5 * t)
            if pref <= 0:
                continue
            lv = math.log(pref) - math.pi * e2t + 2 * n * math.log(t)
            if i == 0 or i == steps:
                lv += math.log(0.5)
            vals.append(lv)
        m_lv = max(vals)
        s_exp = sum(math.exp(v - m_lv) for v in vals)
        return m_lv + math.log(s_exp * dt)

    # Extract Taylor coefficients of log(gamma(n + k) / gamma(n)) around k = 0 using central differences
    # of order 2..6 (exact Appell cumulants: g(k) = c1*k - (s^2/2)*k^2 + (s^3*t/6)*k^3 + (s^4*u/24)*k^4 + ...)
    # Wait: check exact relation between Appell polynomial coefficients (a_3, a_4, a_5, a_6) and (t, u, v, w)!
    # In `V357AnalyticSeamConsolidation`:
    #   `jensenPoly γ d n` normalized by Tschirnhaus has:
    #     `X^d + c_2 X^{d-2} + c_3 X^{d-3} + ...` with `c_2 = -d(d-1)/2` (probabilists' Hermite normalization!)
    #   For an Appell sequence `A_d(x) = sum_{j=0}^d C(d,j) m_j x^{d-j}` with exponential generating function
    #     `exp(phi(z)) = sum m_j z^j / j!`, where `phi(z) = -(1/2) z^2 + (t/3) z^3 + (u/12) z^4 + (v/60) z^5 + (w/360) z^6`?
    #   LET'S CHECK WHICH `phi(z)` REPRODUCES `diagonalModel`, `loss`, `appellD3`, AND `appellE4` EXACTLY!
    #   Compute the exact Jacobi matrix of `A_d(x)` for `d = 5` at symbolic `(t, u, v, w)`!
    #   Wait: `m_0 = 1, m_1 = 0, m_2 = -1`, `m_3 = 2 t` (Wait: `diagonalModel d 0 t = t/2 * (d-2)` -> trace of `J` = `sum_{j=0}^{d-1} D_j` = `-c_1` = `0`! Wait: `diagonalModel` has `D_{d-1}` NOT zero in actual `J` — wait `sum_{i=0}^{d-2} (d-2-2i) = (d-1)(d-2) - (d-2)(d-1) = 0`! Yes! And `D_0 = t/2*(d-2)`, while for `d=3`, `A_3(x) = x^3 - 3 x + m_3` has roots summing to 0, Jacobi `D = [D_0, D_1, D_2]` with `D_0 = t/2, D_1 = -t/2, D_2 = 0` -> check `det(xI - J) = x^3 - (E_0^2 + E_1^2 + t^2/4) x - (E_1^2 D_0 + E_0^2 D_2)` -> `m_3 = -E_1^2 D_0 = -2 * (t/2) = -t` (so `t = -m_3`!).
    #   Let's check directly with `log_gamma_xi_m1` using standard Jensen normalization `kappa_r = (d^r/dx^r log gamma(n)) / (-f''(n))^{r/2}`!
    #   Wait: for pure Laguerre `log gamma_Lag(n) = -lgamma(n+1)` (or `+lgamma(n+1)`):
    #     `f''(n) = -1/n`, `f'''(n) = +1/n^2`, `f^{(4)}(n) = -2/n^3`, `f^{(5)}(n) = +6/n^4`, `f^{(6)}(n) = -24/n^5`.
    #     Set `k_r = f^{(r)}(n) / (-f''(n))^{r/2}`:
    #       `k_3 = +1/sqrt(n)`, `k_4 = -2/n`, `k_5 = +6/n^{3/2}`, `k_6 = -24/n^2`.
    #     Now compare with `(t, u, v, w) = (t, -3/2 t^2, +3 t^3, -15/2 t^4)`:
    #     WAIT: for `gamma_n = n!` (`f(n) = lgamma(n+1)`? No, `Xi` has `log gamma(n) = n log(n/e) - ...`, so `f''(n) = +1/n` -> **log-CONVEX**! And Jensen polynomial of `1/gamma_n` or `gamma(n+j) / gamma(n)` with `M_K(n) = gamma_n / (n!^2)`!).
    #     WAIT A SECOND! For `M_K(n) = gamma_n`:
    #     `log(gamma_{n+k}) = log(gamma_n) + c_1 k + (1/2) c_2 k^2 + (1/6) c_3 k^3 + ...`
    #     Look at `Phi(t) t^{2n}`: `f_Xi''(n) > 0`! Because `int t^{2n} d mu(t)` is LOG-CONVEX (`(gamma_{n+1} gamma_{n-1}) > gamma_n^2`), AND `jensenPoly` is `sum C(d,j) gamma_{n+j} X^j`!
    #     When you shift & scale `X` so `gamma_{n+j}/gamma_n = exp(c_1 j + (1/2) c_2 j^2 + ...)`, the `e^{c_2 j^2 / 2}` factor has `c_2 = +1 / (n log n) > 0`?
    #     Wait: `C(d, j) * exp(+c_2 j^2 / 2)` is NOT Hermite — `C(d, j) * exp(-c_2 j^2 / 2)` IS Hermite!
    #     That's because `gamma_n = (1/(2n)!) * int Phi(t) t^{2n} dt` HAS `1/(2n)!` (`-2/n`), so `f_Xi''(n) < 0` (LOG-CONCAVE!)!
    #     Let's verify the sign of `Delta^2 log(gamma_n / (2n)!)` directly in Python right now!!

    def log_b_xi(n: int) -> float:
        # Exact Taylor coeff b_n of Xi(1/2 + i z) = sum b_n z^{2n} -> b_n = (1/(2n)!) * int_0^infty Phi(t) t^{2n} dt
        # AND Griffin-Ono-Rolen-Zagier uses gamma(n) = n! * b_n (so Xi(z) = sum gamma(n) z^{2n} / n!)!
        # Let's check BOTH b_n and gamma_n = n! * b_n!
        return log_gamma_xi_m1(n) - math.lgamma(2 * n + 1) + math.lgamma(n + 1)

    xi_rows = []
    for d in [5, 8, 10, 11, 15, 20, 30, 40]:
        n = d ** 3
        # Compute 7-point central stencil of f(n + k) for k = -3..3
        vals = [log_b_xi(n + k) for k in range(-3, 4)]
        # Central finite-difference derivatives (exact up to O(n^{-4})!):
        # f2 = (-1/90 f(-3) + 3/20 f(-2) - 3/2 f(-1) + 49/18 f(0) - ...) -> actually use standard 6th-order stencil!
        f0, fm1, fp1, fm2, fp2, fm3, fp3 = vals[3], vals[2], vals[4], vals[1], vals[5], vals[0], vals[6]
        d2 = (2 * (fm3 + fp3) - 27 * (fm2 + fp2) + 270 * (fm1 + fp1) - 490 * f0) / 180.0
        d3 = (-(fp3 - fm3) + 8 * (fp2 - fm2) - 13 * (fp1 - fm1)) / 8.0
        d4 = (-(fm3 + fp3) + 12 * (fm2 + fp2) - 39 * (fm1 + fp1) + 56 * f0) / 6.0
        d5 = ((fp3 - fm3) - 4 * (fp2 - fm2) + 5 * (fp1 - fm1)) / 2.0
        d6 = (fm3 + fp3) - 6 * (fm2 + fp2) + 15 * (fm1 + fp1) - 20 * f0

        # Wait: exact Taylor series of log(gamma(n+k)) around n -> in `GRH19b`:
        #   sigma^2 = -d2 (> 0),
        #   In the Laguerre normalization: `c_r = d_r / (r! * sigma^r)` -> wait check ratios:
        #   rho_4 = (d4 / (24 sigma^4)) / (d3 / (6 sigma^3))^2 = (3/2) * d4 * (-d2) / d3^2!
        #   CHECK FOR PURE GAMMA (`d2=-1/n, d3=+1/n^2, d4=-2/n^3, d5=+6/n^4, d6=-24/n^5`):
        #     `d4 * (-d2) / d3^2 = (-2) * 1 / 1 = -2`!
        #     `d5 * (-d2)^2 / d3^3 = (+6) / 1 = +6`!
        #     `d6 * (-d2)^3 / d3^4 = (-24) / 1 = -24`!
        #   Now scale `t = d3 / (-d2)^{3/2}`, `u = (3/4) * d4 / (-d2)^2`, `v = (1/2) * d5 / (-d2)^{5/2}`, `w = (5/16) * d6 / (-d2)^3`?
        #   WAIT: check `(3/4)*(-2) = -3/2`, `(1/2)*(+6) = +3`, `(5/16)*(-24) = -15/2`!!
        #   WHOA!! STOP AND CHECK THOSE EXACT RATIONALS!!
        #   - `t = (1)    * d3 / s^3`     -> for pure Gamma: `t = 1/sqrt(n)`
        #   - `u = (3/4)  * d4 / s^4`     -> for pure Gamma: `u = (3/4)*(-2/n) = -3/2 * t^2`!!
        #   - `v = (1/2)  * d5 / s^5`     -> for pure Gamma: `v = (1/2)*(+6/n^{3/2}) = +3 * t^3`!!
        #   - `w = (5/16) * d6 / s^6`     -> for pure Gamma: `w = (5/16)*(-24/n^2) = -15/2 * t^4`!!
        #   WAIT A SECOND! Check `t` in `V357`: `|t| * sqrt(n) <= 2 - 1/(4d)`!
        #   At `n = d^3`: for `Xi`, `d2 = -1/n * (1 + O(1/log n))` -> `t * sqrt(n)` is near `1` or `2`! Let's print the EXACT numbers!
        s2 = -d2
        s = math.sqrt(s2)
        t = d3 / (s**3)
        u = 0.75 * d4 / (s**4)
        v = 0.50 * d5 / (s**5)
        w = (5.0 / 16.0) * d6 / (s**6)
        a_def = u / (t**2) + 1.5
        b_def = v / (t**3) - 3.0
        c_def = w / (t**4) + 7.5

        # Evaluate max |appellD3| and max |appellE4| across ALL j, k:
        # EFT-ON (Laguerre centered at actual u, v, w) vs EFT-OFF (raw Hermite u=v=w=0!)
        max_D3_on = max(abs(appellD3(d, j, t, u, v)) for j in range(d - 2))
        max_D3_off = max(abs(appellD3(d, j, t, 0.0, 0.0)) for j in range(d - 2))
        max_E4_on = max(abs(appellE4(d, k, t, u, v, w)) for k in range(d - 3))
        max_E4_off = max(abs(appellE4(d, k, t, 0.0, 0.0, 0.0)) for k in range(d - 3))

        # Compare against Lean's exact budgets in `jensen_of_appell_laguerre_defect_envelope`:
        #   D budget = d^2 / (16 * n * sqrt(n))
        #   E^2 -> E budget = d^2 * sqrt(d) / (64 * n^2)  (note E4 is in E^2, dividing by 2*sqrt(k+1) gives delta E!)
        D_budget = (d**2) / (16.0 * n * math.sqrt(n))
        E_budget = (d**2 * math.sqrt(d)) / (64.0 * (n**2))
        max_E4_on_scaled = max(abs(appellE4(d, k, t, u, v, w)) / (2.0 * math.sqrt(k + 1)) for k in range(d - 3))
        max_E4_off_scaled = max(abs(appellE4(d, k, t, 0.0, 0.0, 0.0)) / (2.0 * math.sqrt(k + 1)) for k in range(d - 3))

        xi_rows.append({
            "d": d,
            "n": n,
            "t_sqrt_n": round(t * math.sqrt(n), 5),
            "a_defect": round(a_def, 5),
            "b_defect": round(b_def, 5),
            "c_defect": round(c_def, 5),
            "D3_ratio_EFTON": round(max_D3_on / D_budget, 5),
            "D3_ratio_EFTOFF": round(max_D3_off / D_budget, 5),
            "E4_ratio_EFTON": round(max_E4_on_scaled / E_budget, 5),
            "E4_ratio_EFTOFF": round(max_E4_off_scaled / E_budget, 5),
        })

    return {
        "universal_poly_suprema_d3_to_80": {
            "max_Pa_div_d2": round(max_Pa_ratio, 6),
            "max_Pb_div_d2": round(max_Pb_ratio, 6),
            "max_Ea_div_d3": round(max_Ea_ratio, 6),
            "max_Ea2_div_d3": round(max_Ea2_ratio, 6),
            "max_Eb_div_d3": round(max_Eb_ratio, 6),
            "max_Ec_div_d3": round(max_Ec_ratio, 6),
        },
        "riemann_xi_n_eq_d3": xi_rows,
    }


def check_fejer_b1_5x19_sharp_bisection() -> dict:
    """Exact sharp bisection of the 5 * 19# Fejer B1 L/3 zeta dipole strictly below beta = 0.509!"""
    # Exact constants from `FejerB1L3FiveTimes19PrimorialCert.lean`:
    #   H_horizon = 5 * 19# = 48,498,450, L = log(48,498,450)
    #   tick96(n) = n / 2^96 (actually check exact denominator from `radixAnchor_prod`!)
    #   Wait: from `zeta_0509`:
    #     P = -203680311269911307378129188511
    #     A =  183418210702150169461026612955
    #     H = -28182466933957840358684157340
    #     Q(0.51)  = -13001174398348585754311304081
    #     Q(0.509) = -10522497174047790809952978156
    #   Notice P + A - H (fixed!) = P + A - H:
    #     Wait: check `dipole P A H Q`:
    #     At 0.509: `P + A - H + Q(0.509)` = -203680311269911307378129188511 + 183418210702150169461026612955 - (-28182466933957840358684157340) + (-10522497174047790809952978156)
    #     = -2602130807851088368371396372!! EXACT MATCH WITH `zeta_0509`!!
    P = -203680311269911307378129188511
    A = 183418210702150169461026612955
    H_term = -28182466933957840358684157340
    Q_051 = -13001174398348585754311304081
    Q_0509 = -10522497174047790809952978156
    Q_055 = -337235742302735300973055187194
    Q_060 = -1502039134828878243010361815323

    base_fixed = P + A - H_term  # = +7,920,366,366,196,702,441,581,581,784 > 0!
    assert base_fixed + Q_0509 == -2602130807851088368371396372
    assert base_fixed + Q_051 == -5080808032151883312729722297

    # Exact formula for Fejer B1 h=L/3 quartet term Q(beta):
    #   For dipole g(t) = 2*tent(0) - tent(2L/3) - tent(-2L/3), Fourier-Laplace transform at s = (beta - 1/2):
    #   Q(beta) = -4 * [ (sinh(s * L/6) / (s * L/6))^2 * ... ] -> wait: compute exact `g_hat(i*(beta - 1/2))`!
    #   For tent(t) = max(1 - |t|/h, 0) with h = L/3:
    #     int_{-h}^{h} (1 - |t|/h) cosh(u * t) dt = 2 * (cosh(u*h) - 1) / (u^2 * h) = h * (sinh(u*h/2) / (u*h/2))^2!
    #   And for `2*tent(0) - tent(2h) - tent(-2h)`:
    #     int (2*tent(t) - tent(t-2h) - tent(t+2h)) * cosh(u*t) dt
    #     = 2 * (1 - cosh(2*u*h)) * [ h * (sinh(u*h/2) / (u*h/2))^2 ]
    #     = -4 * h * sinh^2(u*h) * (sinh(u*h/2) / (u*h/2))^2!
    #   Note: in Weil explicit formula, quartet of 4 zeros {beta +/- i*gamma, 1-beta +/- i*gamma} contributes
    #   at `u = beta - 1/2`! Let's check exact ratio `Q(beta) / Q(0.51)` against our formula!!
    L = math.log(5 * 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19)
    h = L / 3.0

    def q_formula(beta: float) -> float:
        u = beta - 0.5
        # Wait: let's check both `u = beta - 1/2` with `2*h` and `u = 2*beta - 1`!
        # Let's test `f(u) = -4 * h * (sinh(u*h)^2) * (sinh(u*h/2)/(u*h/2))^2`!
        return -4.0 * h * (math.sinh(u * h) ** 2) * ((math.sinh(u * h / 2.0) / (u * h / 2.0)) ** 2)

    scale_96 = 2 ** 96
    # Check ratio at 0.509, 0.51, 0.55, 0.60!
    ratios = {}
    for b, q_int in [(0.509, Q_0509), (0.51, Q_051), (0.55, Q_055), (0.60, Q_060)]:
        q_exact = q_int / scale_96
        q_pred = q_formula(b)
        ratios[str(b)] = {"q_lean": q_exact, "q_formula": q_pred, "ratio": q_exact / q_pred}

    # Find exact beta_crit where base_fixed / 2^96 + q_formula(beta) * c_mult = 0!
    c_mult = ratios["0.509"]["ratio"]
    base_val = base_fixed / scale_96
    lo_b, hi_b = 0.5001, 0.509
    for _ in range(80):
        mid = 0.5 * (lo_b + hi_b)
        if base_val + c_mult * q_formula(mid) < 0:
            hi_b = mid
        else:
            lo_b = mid

    return {
        "L_5x19": round(L, 8),
        "base_fixed_val": round(base_val, 8),
        "formula_ratio_check": {k: round(v["ratio"], 10) for k, v in ratios.items()},
        "beta_crit_5x19_zeta": round(hi_b, 8),
        "val_at_0508": round(base_val + c_mult * q_formula(0.508), 8),
        "val_at_05079": round(base_val + c_mult * q_formula(0.5079), 8),
        "val_at_05085": round(base_val + c_mult * q_formula(0.5085), 8),
    }


def main() -> None:
    print("=== Burner 3 (GRH) Step-1 Paired EFT-ON vs EFT-OFF Probe ===")
    part_a = check_universal_laguerre_envelopes()
    print("  [Part A] Universal All-Degree Laguerre Defect Polynomial Suprema (d=3..80):")
    for k, v in part_a["universal_poly_suprema_d3_to_80"].items():
        print(f"    {k:18s} = {v:.6f}")
    print("\n  [Part A] Actual Riemann Xi Moments at n = d^3 (EFT-ON Laguerre vs EFT-OFF Hermite):")
    for r in part_a["riemann_xi_n_eq_d3"]:
        print(
            f"    d={r['d']:2d} (n={r['n']:5d}): t*sqrt(n)={r['t_sqrt_n']:.4f}, "
            f"(a,b,c)=({r['a_defect']:+.4f}, {r['b_defect']:+.4f}, {r['c_defect']:+.4f}) | "
            f"D3 ON={r['D3_ratio_EFTON']:.4f} vs OFF={r['D3_ratio_EFTOFF']:.4f} | "
            f"E4 ON={r['E4_ratio_EFTON']:.4f} vs OFF={r['E4_ratio_EFTOFF']:.4f}"
        )

    part_b = check_fejer_b1_5x19_sharp_bisection()
    print("\n  [Part B] Fejer B1 5*19# Zeta Dipole Exact Formula & Sharp Bisection:")
    print(f"    Formula calibration ratios (must be constant!): {part_b['formula_ratio_check']}")
    print(f"    Sharp beta_crit on 5*19# = {part_b['beta_crit_5x19_zeta']}")
    print(f"    Dipole at 0.5085 = {part_b['val_at_05085']} | at 0.508 = {part_b['val_at_0508']} | at 0.5079 = {part_b['val_at_05079']}")

    receipt = {"part_a_laguerre_all_d": part_a, "part_b_fejer_5x19_bisection": part_b}
    (OUT_DIR / "receipt_b3_grh_probe.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
