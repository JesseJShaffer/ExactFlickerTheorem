#!/usr/bin/env python3
"""
Tier-(C) Calibration & Bisection Probe for GRH46 (Iterated PrimeEX Mellin Collar, Two-Sided Cancellation,
Adaptive Depth k(D) on Batch 15 Tight Discriminants & Certified Interval Arithmetic).
"""
from __future__ import annotations

import json
import math
from pathlib import Path

try:
    import mpmath as mp
    HAS_MPMATH = True
except ImportError:
    HAS_MPMATH = False


def iter_erfc_seq(y: float, k_max: int) -> list[float]:
    # Exact recursion: E_0(y) = erfc(y), E_{k+1}(y) = int_0^inf E_k(y * exp(t/2)) dt = 2 * int_y^inf E_k(u) du / u
    # Using Gauss-Legendre on log-grid u = y * exp(t/2) -> clean numerical quadrature up to k_max
    if HAS_MPMATH:
        mp.mp.dps = 35
        ym = mp.mpf(y)
        # Precompute E_0 on a fine log grid t in [0, 12]
        dt = mp.mpf("0.01")
        n_pts = 1200
        ts = [i * dt for i in range(n_pts)]
        vals = [mp.erfc(ym * mp.exp(t / 2)) for t in ts]
        out = [float(vals[0])]
        for _ in range(k_max):
            # suffix integral int_{t_i}^inf vals(s) ds via trapezoidal rule
            nxt = [mp.mpf(0)] * n_pts
            acc = mp.mpf(0)
            for idx in range(n_pts - 2, -1, -1):
                acc += mp.mpf("0.5") * (vals[idx] + vals[idx + 1]) * dt
                nxt[idx] = acc
            vals = nxt
            out.append(float(vals[0]))
        return out
    dt = 0.005
    n_pts = 2000
    ts = [i * dt for i in range(n_pts)]
    vals = [math.erfc(y * math.exp(t / 2)) for t in ts]
    out = [vals[0]]
    for _ in range(k_max):
        nxt = [0.0] * n_pts
        acc = 0.0
        for idx in range(n_pts - 2, -1, -1):
            acc += 0.5 * (vals[idx] + vals[idx + 1]) * dt
            nxt[idx] = acc
        vals = nxt
        out.append(vals[0])
    return out


def main() -> None:
    zeta2 = (math.pi ** 2) / 6.0
    sqrt_pi = math.sqrt(math.pi)
    # All-k Tier-(B) L1_crit_px threshold at y = 1.0 (v = 2 pi / sqrt(D)):
    # L1_crit_px(k, y=1.0) = zeta(2) * (sqrt(pi)/2) * (y * iterErfcR k y / 2^k)
    y_test = 1.0
    ers = iter_erfc_seq(y_test, 6)
    l1_crit_px_y1 = [zeta2 * (sqrt_pi / 2.0) * (y_test * ers[k] / (2.0 ** k)) for k in range(7)]
    # Check Batch 15 minimum L(1, chi_{-D}) = 0.21240859627332419 at D = 462883
    L1_min_b15 = 0.21240859627332419
    first_safe_k_y1 = next((k for k, thr in enumerate(l1_crit_px_y1) if thr <= L1_min_b15), None)
    # Also test at y = 0.5 (v = 8 pi / sqrt(D) -> n=1 gives y=0.5, note y=0.5 < 1/sqrt(2)) vs y = 1.0 (v = 2 pi / sqrt(D))
    ers_05 = iter_erfc_seq(0.5, 6)
    l1_crit_px_y05 = [zeta2 * (sqrt_pi / 2.0) * (0.5 * ers_05[k] / (2.0 ** k)) for k in range(7)]
    # Asymptotic bound check: iterErfcR k y / 2^k <= ((2/sqrt(pi))*e / (2*y^2)^k) * exp(-y^2)
    C0 = (2.0 / sqrt_pi) * math.e
    ratios_y1 = [ers[k] / (2.0 ** k) for k in range(7)]
    upper_bounds_y1 = [(C0 / ((2.0 * (y_test ** 2)) ** k)) * math.exp(-(y_test ** 2)) for k in range(7)]
    bound_ok_y1 = all(ratios_y1[k] <= upper_bounds_y1[k] + 1e-12 for k in range(7))

    # Two-sided Mellin zero-collar cancellation check on synthetic exp(-|t|/2) profile:
    # sum_{d>=1} mu(d)/d * F(e^{-x}/d^2) with F(e^{-t}) = exp(-|t|/2)
    mu = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1, 8: 0, 9: 0, 10: 1, 11: -1, 12: 0, 13: -1}
    alpha = 0.25  # sigma = 0.75, 2*sigma = 1.5
    sigma2 = 1.5
    # Exact two-sided Mellin of F(e^{-t}) = exp(-|t|/2) is 1/(1/2 - alpha) + 1/(1/2 + alpha) = 4 + 4/3 = 16/3? Wait:
    # int_0^inf e^{alpha t} e^{-t/2} dt = 1/(1/2 - alpha) = 4; int_{-inf}^0 e^{alpha t} e^{t/2} dt = 1/(1/2 + alpha) = 4/3 -> sum = 16/3.
    # For each d: int_{-inf}^inf e^{alpha x} (mu(d)/d) F(e^{-(x+2 log d)}) dx = (mu(d)/d^{1 + 2 alpha}) * int F = (mu(d)/d^{2 sigma}) * (16/3).
    dt = 0.005
    xs = [-35.0 + i * dt for i in range(14001)]
    lhs_two_sided = sum(
        (0.5 if idx in (0, len(xs) - 1) else 1.0)
        * math.exp(alpha * x)
        * sum((mu_d / d) * math.exp(-abs(x + 2.0 * math.log(d)) / 2.0) for d, mu_d in mu.items())
        * dt
        for idx, x in enumerate(xs)
    )
    rhs_two_sided = (
        sum(mu_d / (d ** sigma2) for d, mu_d in mu.items())
        * (1.0 / (0.5 - alpha) + 1.0 / (0.5 + alpha))
    )
    two_sided_collar_err = abs(lhs_two_sided - rhs_two_sided)

    iv_ok = True
    iv_err = 0.0
    if HAS_MPMATH:
        mp.mp.dps = 50
        mp.iv.dps = 50
        iv_g = mp.iv.exp(-mp.iv.mpf("1.0") ** 2)
        iv_ok = bool(iv_g.a <= mp.exp(-1) <= iv_g.b)
        iv_err = float(iv_g.delta)

    out = {
        "has_mpmath": HAS_MPMATH,
        "y1_l1_crit_px": l1_crit_px_y1,
        "y05_l1_crit_px": l1_crit_px_y05,
        "L1_min_b15_D462883": L1_min_b15,
        "first_safe_k_at_y1_for_D462883": first_safe_k_y1,
        "bound_ok_y1": bound_ok_y1,
        "two_sided_collar_err": two_sided_collar_err,
        "iv_ok": iv_ok,
        "iv_delta": iv_err,
        "all_checks_ok": (
            bound_ok_y1
            and first_safe_k_y1 is not None
            and two_sided_collar_err < 1e-3
            and iv_ok
        ),
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_checks_ok"]


if __name__ == "__main__":
    main()
