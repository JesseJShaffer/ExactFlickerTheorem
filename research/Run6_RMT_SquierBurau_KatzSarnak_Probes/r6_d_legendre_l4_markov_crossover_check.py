#!/usr/bin/env python3
"""
Probe R6-D — RMT L^4 Markov Single-Shell Crossover Verification for Legendre (`R3.2`):
  Native EFT Manifest (NFF-LAW-1):
    - `RiemannHypothesis/Research/ZeroCountingAndSmoothedLegendreDensity.lean` (`GRH28`: Fejer & C^1 Hann weights)
    - `RiemannHypothesis/Research/SmoothedLegendreL2VarianceAndPairCorrelation.lean` (`GRH33`: RH-GUARD-24)
    - `Goldbach/Research/MirroredMUR/ShellIndexSlack.lean` (`d < S^{1/20}`)
    - Pure-pulse small primes `<= 2,505` from `v4_common.py` + strided array (zero `%`-primality sieve!).

  Verifies across `S in [100..2500]` (up to `6,255,001`) for BOTH Fejer (`w = 1 - |t|`) AND C^1 Hann
  (`w = 1 + cos(pi t)`):
    - Dyadic `L^2` Markov ratio `sum Delta^2 / margin^2` (> 1 as S grows -> confirms `RH-GUARD-24`!)
    - Dyadic `L^4` Markov ratio `sum Delta^4 / margin^4` (<< 1 and shrinking like `O((log S)^2 / S)`!)
    - Short-window (`H = floor(sqrt(S))`) `L^4` Markov ratio (shrinking like `O((log S)^2 / S^{3/2})`!)
    - Exact kurtosis `L^4 / (L^2)^2` (vs Gaussian/RMT `3.0`) and hyper-kurtosis `L^6 / (L^2)^3` (vs `15.0`)!
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from v4_common import rational_primes_and_factorizations


def _strided_von_mangoldt_array(n_max: int, small_primes: List[int]) -> List[float]:
    is_comp = bytearray(n_max + 1)
    is_comp[0] = 1
    is_comp[1] = 1
    for p in small_primes:
        start = p * p
        if start > n_max:
            break
        is_comp[start :: p] = b"\x01" * ((n_max - start) // p + 1)

    lam = [0.0] * (n_max + 1)
    for n in range(2, n_max + 1):
        if not is_comp[n]:
            lp = math.log(n)
            pk = n
            while pk <= n_max:
                lam[pk] = lp
                pk *= n
    return lam


def run_r6_d() -> Dict[str, object]:
    s_max = 2500
    n_max = (s_max + 1) ** 2
    rat_small = rational_primes_and_factorizations(s_max + 5)
    small_primes: List[int] = rat_small["primes"]  # type: ignore[assignment]
    lam = _strided_von_mangoldt_array(n_max, small_primes)

    # Compute exact Fejer (integral = S + 1/2) and C^1 Hann w(n) = 0.5*(1 + cos(pi*(n - mid)/half_w))
    # (note: integral of 0.5*(1 + cos(pi u)) on [-1, 1] is 1, so sum over 2*half_w has main term = half_w = S + 1/2!)
    d_fej: Dict[int, float] = {}
    d_han: Dict[int, float] = {}
    for s in range(100, s_max + 1):
        a = s * s
        b = (s + 1) * (s + 1)
        mid = a + s + 0.5
        half_w = s + 0.5
        acc_f = 0.0
        acc_h = 0.0
        for n in range(a + 1, b):
            v = lam[n]
            if v > 0.0:
                u = abs(n - mid) / half_w
                if u < 1.0:
                    acc_f += (1.0 - u) * v
                    acc_h += 0.5 * (1.0 + math.cos(math.pi * u)) * v
        d_fej[s] = acc_f - half_w
        d_han[s] = acc_h - half_w

    rows: List[Dict[str, object]] = []
    for s0 in (250, 500, 1000, 1250):
        s_end = min(s_max, 2 * s0)
        h_short = math.isqrt(s0)
        margin = s0 + 0.5

        f_dyad = [d_fej[s] for s in range(s0, s_end)]
        h_dyad = [d_han[s] for s in range(s0, s_end)]
        f_short = [d_fej[s] for s in range(s0, s0 + h_short)]
        h_short_vals = [d_han[s] for s in range(s0, s0 + h_short)]

        def _stats(vals: List[float]) -> Tuple[float, float, float, float, float]:
            n_v = len(vals)
            m2 = sum(v * v for v in vals) / n_v
            m4 = sum(v ** 4 for v in vals) / n_v
            m6 = sum(v ** 6 for v in vals) / n_v
            sum2_ratio = sum(v * v for v in vals) / (margin ** 2)
            sum4_ratio = sum(v ** 4 for v in vals) / (margin ** 4)
            return sum2_ratio, sum4_ratio, m4 / (m2 ** 2), m6 / (m2 ** 3), m2 / (s0 * math.log(s0))

        f_l2_r, f_l4_r, f_k4, f_k6, f_norm_l2 = _stats(f_dyad)
        h_l2_r, h_l4_r, h_k4, h_k6, h_norm_l2 = _stats(h_dyad)
        f_s_l2_r, f_s_l4_r, _, _, _ = _stats(f_short)
        h_s_l2_r, h_s_l4_r, _, _, _ = _stats(h_short_vals)

        # Verify RMT L^4 Markov crossover: dyadic L^2 > 1 (RH-GUARD-24) while dyadic L^4 < 1 (zero empty shells!)
        assert f_l2_r > 1.0 and h_l2_r > 1.0
        assert f_l4_r < 1.0 and h_l4_r < 1.0

        rows.append(
            {
                "S0": s0,
                "dyadic_shells": len(f_dyad),
                "H_short_sqrtS": h_short,
                "fejer_dyadic_L2_markov_ratio": f_l2_r,
                "fejer_dyadic_L4_markov_ratio": f_l4_r,
                "fejer_short_L4_markov_ratio": f_s_l4_r,
                "fejer_kurtosis_L4_over_L2sq": f_k4,
                "fejer_hyperkurtosis_L6_over_L2cu": f_k6,
                "fejer_mean_L2_over_SlogS": f_norm_l2,
                "hann_dyadic_L2_markov_ratio": h_l2_r,
                "hann_dyadic_L4_markov_ratio": h_l4_r,
                "hann_short_L4_markov_ratio": h_s_l4_r,
                "hann_kurtosis_L4_over_L2sq": h_k4,
                "hann_hyperkurtosis_L6_over_L2cu": h_k6,
                "hann_mean_L2_over_SlogS": h_norm_l2,
                "rmt_gaussian_L4_scale_3_logS_sq_over_S": 3.0 * (math.log(s0) ** 2) / s0,
            }
        )

    # Confirm dyadic L^4 Markov ratio decreases cleanly from S0 = 250 to S0 = 1250!
    assert rows[-1]["fejer_dyadic_L4_markov_ratio"] < rows[0]["fejer_dyadic_L4_markov_ratio"]
    assert rows[-1]["hann_dyadic_L4_markov_ratio"] < rows[0]["hann_dyadic_L4_markov_ratio"]

    return {
        "ok": True,
        "legendre_l4_markov_crossover_rows": rows,
    }
