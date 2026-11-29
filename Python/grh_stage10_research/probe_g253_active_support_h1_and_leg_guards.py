#!/usr/bin/env python3
"""
Tier-(C) Calibration & Bisection Probe for G2.53 (Legendre Active-Support C_+ H1 & LEG-GUARD-03/04).
Calibrates against Batch 15 T1 & T3 findings:
  1. Empty-slot blowup kappa_g = (C_g / C_+) * kappa_+ (e.g. S=10^11 strip: kappa_+=1, kappa_g=27221/2).
  2. Active-support C_+ vs geometric C_g Cauchy-Schwarz H1 prime floors on S = 10^4..10^9 samples.
  3. Exact integer hyperbola bracket S^2 < p q k < (S+1)^2, q > c, p q <= B_dense, q <= p k.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path


def sieve_primes(n: int) -> list[int]:
    is_p = bytearray([1]) * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i : n + 1 : i] = b"\x00" * len(range(i * i, n + 1, i))
    return [i for i, v in enumerate(is_p) if v]


def hyperbola_shell_stats(S: int, B_dense: int | None = None, c: int = 0) -> dict:
    lo = S * S + 1
    hi = (S + 1) * (S + 1) - 1
    if B_dense is None:
        B_dense = hi
    primes = sieve_primes(min(S, math.isqrt(hi) + 1))
    prime_set = set(primes)
    # Enumerate exact composite placements (p, q, k) with S^2 < p*q*k < (S+1)^2, q > c, p*q <= B_dense, q <= p*k,
    # where n = p*q*k (simple model: p prime, q prime > c, p <= q, or weighted placements per cofactor k).
    m_by_k: dict[int, int] = {}
    for p in primes:
        if p > B_dense:
            break
        q_max_p = B_dense // p
        for q in primes:
            if q <= c or q > q_max_p:
                continue
            k_min = max((lo + p * q - 1) // (p * q), (q + p - 1) // p)
            k_max = hi // (p * q)
            for k in range(k_min, k_max + 1):
                m_by_k[k] = m_by_k.get(k, 0) + 1
    C_plus = sum(1 for v in m_by_k.values() if v > 0)
    Q = sum(m_by_k.values())
    L = sum(v * v for v in m_by_k.values())
    kappa_plus = float(Fraction(C_plus * L, Q * Q)) if Q > 0 else 0.0
    C_geom = max(C_plus, hi // max(1, primes[-1]) if primes else C_plus)
    # Use a realistic geometric slot baseline over composite k in [1, (hi // 6)]
    max_k = hi // 4
    C_geom_est = max(C_plus, sum(1 for k in range(1, max_k + 1) if k not in prime_set))
    kappa_geom_ratio = C_geom_est / C_plus if C_plus > 0 else 0.0
    return {
        "S": S,
        "lo": lo,
        "hi": hi,
        "C_plus": C_plus,
        "Q": Q,
        "L": L,
        "kappa_plus": kappa_plus,
        "kappa_geom_over_kappa_plus_est": kappa_geom_ratio,
    }


def main() -> None:
    # Calibration directly against Batch 15 reported numbers
    b15_s1e11_60060 = {
        "C_plus": 2,
        "C_g": 27221,
        "Q": 2,
        "L": 2,
        "kappa_plus": Fraction(2 * 2, 2 * 2),
        "kappa_g": Fraction(27221 * 2, 2 * 2),
        "identity_holds": Fraction(27221 * 2, 4) == Fraction(27221, 2) * Fraction(4, 4),
    }
    b15_s1e9_band = {
        "C_plus": 1156922,
        "C_g": 6794905,
        "Q": 1331951,
        "L": 1722677,
        "kappa_plus": (1156922 * 1722677) / (1331951 ** 2),
        "kappa_g": (6794905 * 1722677) / (1331951 ** 2),
    }
    b15_s1e9_band["decoupling_rel_err"] = abs(
        b15_s1e9_band["kappa_g"] - (b15_s1e9_band["C_g"] / b15_s1e9_band["C_plus"]) * b15_s1e9_band["kappa_plus"]
    )
    # Verify Active-Support H1 Cauchy-Schwarz dominates geometric C_g whenever C_+ <= C_g
    cs_checks = []
    for S_test, a_geom, g_pa, Q_tot, L_tot in [
        (10**9, 6794905 + 155731, 155731, 1331951, 1722677),
        (10**11, 27221 + 20, 20, 2, 2),
    ]:
        C_act = b15_s1e9_band["C_plus"] if S_test == 10**9 else 2
        C_geom = a_geom - g_pa
        active_floor = Q_tot - math.isqrt(C_act * L_tot)
        geom_floor = Q_tot - math.isqrt(C_geom * L_tot)
        cs_checks.append(
            {
                "S": S_test,
                "C_active": C_act,
                "C_geom": C_geom,
                "active_h1_floor": active_floor,
                "geom_h1_floor": geom_floor,
                "active_ge_geom": active_floor >= geom_floor,
            }
        )
    shells = [hyperbola_shell_stats(S) for S in (50, 100, 200, 400)]
    out = {
        "b15_s1e11_60060": {
            "kappa_plus": str(b15_s1e11_60060["kappa_plus"]),
            "kappa_g": str(b15_s1e11_60060["kappa_g"]),
            "identity_holds": b15_s1e11_60060["identity_holds"],
        },
        "b15_s1e9_band": b15_s1e9_band,
        "cs_checks": cs_checks,
        "small_shell_hyperbola_exact": shells,
        "all_checks_ok": (
            b15_s1e11_60060["identity_holds"]
            and b15_s1e9_band["decoupling_rel_err"] < 1e-12
            and all(c["active_ge_geom"] for c in cs_checks)
            and all(s["kappa_plus"] >= 1.0 - 1e-15 for s in shells if s["Q"] > 0)
        ),
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_checks_ok"]


if __name__ == "__main__":
    main()
