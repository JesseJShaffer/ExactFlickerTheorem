#!/usr/bin/env python3
"""
Shared pure-pulse primes/Mobius + mpmath helpers for C4-Gamorial-LowFreq-v1 probes.
"""

from __future__ import annotations

import cmath
import math
from typing import Callable, Dict, List, Tuple

from mpmath import mp


def b_pulse_z(v: int, m: int) -> int:
    return (m // v) - ((m - 1) // v)


def pure_pulse_primes_up_to(limit: int) -> List[int]:
    primes: List[int] = []
    for n in range(2, limit + 1):
        sq = math.isqrt(n)
        hit = False
        for p in primes:
            if p > sq:
                break
            if b_pulse_z(p, n) == 1:
                hit = True
                break
        if not hit:
            primes.append(n)
    return primes


def mobius_table(limit: int) -> List[int]:
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes: List[int] = []
    comp = [False] * (limit + 1)
    for i in range(2, limit + 1):
        if not comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def r_spine(m: int):
    return (mp.gamma(mp.mpf(m) + mp.mpf("0.5")) / mp.gamma(mp.mpf(m))) ** 4


def base_trace_s1(r):
    x = mp.pi * r
    return (x / mp.tanh(x) - 1) / 2


def log_sinh_over_x(x):
    if x < mp.mpf("1e-8"):
        return (x ** 2) / 6 - (x ** 4) / 180 + (x ** 6) / 2835
    return mp.log(mp.sinh(x) / x)


def divisor_weights_w2(ps: List[int], v: int) -> List[Tuple[int, int]]:
    entries: List[Tuple[int, int]] = [(1, 1)]
    for p in ps:
        nxt: List[Tuple[int, int]] = []
        p2 = p * p
        for d, c in entries:
            nxt.append((d, c))
            if v - 1 != 0:
                nxt.append((d * p, c * (v - 1)))
            if v != 0:
                nxt.append((d * p2, c * (-v)))
        entries = nxt
    return entries


def smooth_local_weights_table(ps: List[int], v: int, limit: int) -> List[int]:
    """Compute `mu(n_W)^2 * v^{omega(n_W)}` for all `1 <= n <= limit`."""
    w = [1] * (limit + 1)
    w[0] = 0
    for p in ps:
        if p > limit:
            break
        for m in range(p, limit + 1, p):
            w[m] *= v
        p2 = p * p
        if p2 <= limit:
            for m in range(p2, limit + 1, p2):
                w[m] = 0
    return w


def low_freq_cutoff_t(r) -> float:
    return float((mp.log(r) + 2 * mp.log(mp.log(r))) / mp.pi + 1)


def precompute_zeta_even_recip(max_j: int, dps: int = 100) -> Dict[int, object]:
    with mp.workdps(dps):
        return {j: 1 / mp.zeta(2 * j) for j in range(1, max_j + 1)}


def svj_trace(
    coeffs: List[int],
    v_cap: int,
    j_max: int,
    r,
    z_even_vals: Dict[int, object],
    dps: int = 100,
):
    """
    Evaluate `S_{V, J}(R)` using `workdps(dps)` so subtraction `(z_even - pref_sum)`
    remains exact even when `(R/n)^{2j}` cancels many decimal digits.
    """
    with mp.workdps(dps):
        r = +r
        r2 = r * r
        phys = mp.fsum(
            coeffs[n] * (r2 / (mp.mpf(n * n) + r2))
            for n in range(1, v_cap + 1)
            if coeffs[n] != 0
        )
        tail_corr = mp.mpf(0)
        r_pow = r2
        sign = mp.mpf(1)
        inv_nsq = [mp.mpf(0)] + [mp.mpf(1) / (n * n) for n in range(1, v_cap + 1)]
        cur_pow = [mp.mpf(1) for _ in range(v_cap + 1)]
        for j in range(1, j_max + 1):
            for n in range(1, v_cap + 1):
                if coeffs[n] != 0:
                    cur_pow[n] *= inv_nsq[n]
            pref_sum = mp.fsum(
                coeffs[n] * cur_pow[n]
                for n in range(1, v_cap + 1)
                if coeffs[n] != 0
            )
            tail_corr += sign * r_pow * ((+z_even_vals[j]) - pref_sum)
            r_pow *= r2
            sign = -sign
        return phys + tail_corr


def svj_trace_batch(
    coeffs: List[int],
    jobs: List[Tuple[int, int, object]],
    j_max: int,
    z_even_vals: Dict[int, object],
    dps: int = 110,
) -> Dict[int, object]:
    """
    Fast cumulative batch evaluator for `[(key, v_cap, R)]` sorted ascending by `v_cap`.
    Avoids recomputing `sum_{n<=v_cap} coeffs[n] / n^{2j}` from scratch for each `m`.
    """
    with mp.workdps(dps):
        ordered = sorted(jobs, key=lambda x: x[1])
        v_max = ordered[-1][1]
        inv_nsq = [mp.mpf(0)] + [mp.mpf(1) / (n * n) for n in range(1, v_max + 1)]
        cur_pow = [mp.mpf(1) for _ in range(v_max + 1)]

        # Precompute prefix sums at each unique v_cap across j = 1..j_max in a single pass per j
        unique_caps = sorted({v_cap for _, v_cap, _ in ordered})
        pref_by_cap: Dict[int, List[object]] = {cap: [mp.mpf(0)] * (j_max + 1) for cap in unique_caps}
        for j in range(1, j_max + 1):
            acc = mp.mpf(0)
            cap_idx = 0
            for n in range(1, v_max + 1):
                if coeffs[n] != 0:
                    cur_pow[n] *= inv_nsq[n]
                    acc += coeffs[n] * cur_pow[n]
                while cap_idx < len(unique_caps) and n == unique_caps[cap_idx]:
                    pref_by_cap[unique_caps[cap_idx]][j] = acc
                    cap_idx += 1

        results: Dict[int, object] = {}
        for key, v_cap, r in ordered:
            r_hp = +r
            r2 = r_hp * r_hp
            phys = mp.fsum(
                coeffs[n] * (r2 / (mp.mpf(n * n) + r2))
                for n in range(1, v_cap + 1)
                if coeffs[n] != 0
            )
            tail_corr = mp.mpf(0)
            r_pow = r2
            sign = mp.mpf(1)
            prefs = pref_by_cap[v_cap]
            for j in range(1, j_max + 1):
                tail_corr += sign * r_pow * ((+z_even_vals[j]) - prefs[j])
                r_pow *= r2
                sign = -sign
            results[key] = phys + tail_corr
        return results


with mp.workdps(30):
    _BERN_OVER_FACT: List[float] = [
        float(mp.bernoulli(2 * m) / mp.factorial(2 * m)) for m in range(1, 9)
    ]


def fast_dirichlet_L(s: complex, chi: List[int], k_blocks: int = 22) -> complex:
    """Fast 8-term Euler-Maclaurin evaluator for periodic Dirichlet L(s, chi)."""
    q = len(chi)
    n_cap = k_blocks * q
    total = 0j
    for n in range(1, n_cap):
        c = chi[n % q]
        if c:
            total += c * (n ** (-s))

    coefs: List[complex] = []
    poch: complex = s
    qpow = q
    q2 = q * q
    for m, bm in enumerate(_BERN_OVER_FACT, 1):
        coefs.append(bm * qpow * poch)
        poch *= (s + 2 * m - 1) * (s + 2 * m)
        qpow *= q2

    inv_q_sm1 = 1.0 / (q * (s - 1.0))
    for r in range(1, q):
        c = chi[r]
        if not c:
            continue
        x = n_cap + r
        inv_x = 1.0 / x
        inv_x2 = inv_x * inv_x
        x_ms = x ** (-s)
        term = x_ms * (x * inv_q_sm1 + 0.5)
        p = x_ms * inv_x
        for coef in coefs:
            term += coef * p
            p *= inv_x2
        total += c * term
    return total
