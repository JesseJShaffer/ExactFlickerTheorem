#!/usr/bin/env python3
"""
Research Track R8-T4 Probe (`Run8_WaveSum_RSC_Migration_Lab`):
  - Part 1: Denominator-free S_hat / T_hat Squier cone & Method 2 signed walk (N <= 50,000)
  - Part 2A: 2D Complex SemiprimeWitness Mod-12 rank lock (60,060 + {0,2,4,6,8,10}, p, q > 3)
  - Part 2B: Full 14x14 migration (N <= 50,000 + {5^7, 7^7}), canonical B = sum sqExp vs max_B,
             Q1/S6 gauge crosswalks, 3-channel 2D Gaussian RSC telescoping along
             ColumnLatticeClock scan lines vs ComplexSmoothFlicker H_{pi,e} bandpass energy
  - Part 3: R7-GUARD-T5 zero-density exponent sweep (A in {2.40, 30/13, 2.15, 2.00}) &
            2-parameter Gaussian-Mellin width sigma_v optimization

Strictly read-only on Lean / Tracking / Run 6-7; 100% pure-pulse native EFT (`b_pulse_z`,
#020 `tdm_endpoint_pulse`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`),
Square Cutoff q <= floor(sqrt(U)) only, full NFF-LAW-1..6 + NFF-LAW-2b AST+regex self-audit.
"""

from __future__ import annotations

import ast
import cmath
import json
import math
import re
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import numpy as np


Int2 = Tuple[int, int]
GAUSS_UNITS: Tuple[Int2, ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))
EISEN_UNITS: Tuple[Int2, ...] = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))

OWNED_FILES = (
    "MANIFEST_R8_T4.md",
    "probe_r8_t4_complex_shat_and_g4a.py",
    "receipt_r8_t4.json",
    "findings_r8_t4.md",
)


# ---------------------------------------------------------------------------
# Native Operator Receipts (`NFF-LAW-1` & `NFF-LAW-2b`)
# ---------------------------------------------------------------------------


class NativeReceipts:
    def __init__(self) -> None:
        self.b_pulse_z_calls: int = 0
        self.tdm_endpoint_pulse_calls: int = 0
        self.b_pulse_gauss_calls: int = 0
        self.b_pulse_eisen_calls: int = 0
        self.column_lattice_clock_checks: int = 0
        self.wave_shear_coord_checks: int = 0
        self.shat_that_cone_checks: int = 0
        self.method2_walk_checks: int = 0
        self.semiprime_witness_mod12_checks: int = 0
        self.species14_migration_checks: int = 0
        self.gauge_crosswalk_checks: int = 0
        self.gauss_3ch_rsc_telescoping_checks: int = 0
        self.bandpass_h_pie_checks: int = 0
        self.mellin_zd_quadrature_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "b_pulse_z_calls": self.b_pulse_z_calls,
            "tdm_endpoint_pulse_calls": self.tdm_endpoint_pulse_calls,
            "b_pulse_gauss_calls": self.b_pulse_gauss_calls,
            "b_pulse_eisen_calls": self.b_pulse_eisen_calls,
            "column_lattice_clock_checks": self.column_lattice_clock_checks,
            "wave_shear_coord_checks": self.wave_shear_coord_checks,
            "shat_that_cone_checks": self.shat_that_cone_checks,
            "method2_walk_checks": self.method2_walk_checks,
            "semiprime_witness_mod12_checks": self.semiprime_witness_mod12_checks,
            "species14_migration_checks": self.species14_migration_checks,
            "gauge_crosswalk_checks": self.gauge_crosswalk_checks,
            "gauss_3ch_rsc_telescoping_checks": self.gauss_3ch_rsc_telescoping_checks,
            "bandpass_h_pie_checks": self.bandpass_h_pie_checks,
            "mellin_zd_quadrature_checks": self.mellin_zd_quadrature_checks,
        }


# ---------------------------------------------------------------------------
# Pure-Pulse Arithmetic, #013 GridCoord, #020 tdmEndpointPulse & ExactSpecies14
# ---------------------------------------------------------------------------


def b_pulse_z(d: int, m: int, rc: NativeReceipts) -> int:
    rc.b_pulse_z_calls += 1
    return (m // d) - ((m - 1) // d)


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    q = a // d
    return q, a - d * q


def tdm_square_onset_factor(q: int, n: int) -> int:
    if q * q <= n and pure_divmod(n, q)[1] == 0:
        return 0
    return 1


def tdm_endpoint_pulse(cut: int, n: int, small_primes: List[int], rc: NativeReceipts) -> int:
    rc.tdm_endpoint_pulse_calls += 1
    if n < 2:
        return 0
    for q in small_primes:
        if q > cut or q * q > n:
            break
        if tdm_square_onset_factor(q, n) == 0:
            return 0
    return 1


def verify_grid_coord_shear(
    n_val: int, anchor_a: int, d_mod: int, rc: NativeReceipts
) -> Tuple[int, int, int, int]:
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    rc.wave_shear_coord_checks += 1
    return t_wave, r_slot, u_cof, rem


def bezout_pos(x: int, y: int) -> Tuple[int, int, int]:
    old_r, r = abs(x), abs(y)
    old_s, s = (1 if x >= 0 else -1), 0
    old_t, t = 0, (1 if y >= 0 else -1)
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    cb = min(e & 1, e >> 1)
    lin = (e & 1) - cb
    sq = (e >> 1) - cb
    sq_ind = 1 if sq > 0 else 0
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def classify_exact_species14(exps: List[int]) -> Tuple[str, Tuple[int, int, int, int, int, int]]:
    k = j = ell = s = B = 0
    for e in exps:
        lin, sq, cb, sq_ind, shared = prime_ex_registers(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        B += sq
    j0 = j - s
    if k == 0 and j == 0 and ell == 0:
        sp = "UNIT"
    elif j == 0 and ell == 0:
        sp = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        sp = ("SQ_A" if B == 1 else "SQ_B") if j == 1 else "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                sp = "C_A"
            else:
                sp = "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell == 0:
        sp = "P_SQ"
    elif j0 == 0:
        sp = "P_C"
    elif k == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"
    return sp, (k, j, ell, s, B, j0)


def factorize_pure_pulse_up_to(
    u_bound: int, rc: NativeReceipts
) -> Tuple[List[int], Set[int], List[int], Dict[int, List[Tuple[int, int]]]]:
    """Pure-pulse Square Cutoff 1D prime source & PrimeEX factorizer (`b_pulse_z` only)."""
    sqrt_u = math.isqrt(u_bound)
    primes: List[int] = []
    small_primes: List[int] = []
    factors_map: Dict[int, List[Tuple[int, int]]] = {1: []}
    for n in range(2, u_bound + 1):
        rem = n
        fac: List[Tuple[int, int]] = []
        for p in small_primes:
            if p * p > rem:
                break
            if (rem // p) - ((rem - 1) // p) == 1:
                rc.b_pulse_z_calls += 1
                e = 0
                while (rem // p) - ((rem - 1) // p) == 1:
                    e += 1
                    rem //= p
                fac.append((p, e))
        if rem > 1:
            fac.append((rem, 1))
            if len(fac) == 1 and fac[0][1] == 1:
                primes.append(n)
                if n <= sqrt_u:
                    small_primes.append(n)
        factors_map[n] = fac
    return primes, set(primes), small_primes, factors_map


# ---------------------------------------------------------------------------
# 2D Gaussian Z[i] & Eisenstein Z[omega] Pure-Pulse Primitives + ColumnLatticeClock
# ---------------------------------------------------------------------------


def gauss_norm(z: Int2) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_add(a: Int2, b: Int2) -> Int2:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: Int2, b: Int2) -> Int2:
    return (a[0] - b[0], a[1] - b[1])


def gauss_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(z: Int2) -> Int2:
    return (z[0], -z[1])


def gauss_pow(z: Int2, e: int) -> Int2:
    res: Int2 = (1, 0)
    base = z
    k = e
    while k > 0:
        if k & 1:
            res = gauss_mul(res, base)
        base = gauss_mul(base, base)
        k >>= 1
    return res


def b_pulse_gauss(pi: Int2, alpha: Int2, rc: NativeReceipts) -> int:
    n_pi = gauss_norm(pi)
    pr = gauss_mul(alpha, gauss_conj(pi))
    rc.b_pulse_gauss_calls += 1
    return b_pulse_z(n_pi, pr[0], rc) * b_pulse_z(n_pi, pr[1], rc)


def gauss_primary(z: Int2) -> Tuple[Int2, Int2]:
    a, b = z
    if a > 0 and b >= 0:
        return ((1, 0), (a, b))
    if a <= 0 and b > 0:
        return ((0, 1), (b, -a))
    if a < 0 and b <= 0:
        return ((-1, 0), (-a, -b))
    return ((0, -1), (-b, a))


def gauss_div_exact(alpha: Int2, beta: Int2) -> Optional[Int2]:
    nb = gauss_norm(beta)
    if nb == 0:
        return None
    pr = gauss_mul(alpha, gauss_conj(beta))
    if pr[0] % nb != 0 or pr[1] % nb != 0:
        return None
    return (pr[0] // nb, pr[1] // nb)


def gauss_col_clock(d: Int2, rc: NativeReceipts) -> Tuple[int, int, int]:
    a, b = d
    if a == 0:
        g = abs(b)
    elif b == 0:
        g = abs(a)
    else:
        g, _, _ = bezout_pos(a, b)
    u, v = a // g, b // g
    q = u * u + v * v
    period = g * q
    if q == 1:
        slope = 0
    else:
        g_vq, s_inv, _ = bezout_pos(v, q)
        assert g_vq == 1
        slope = (u * s_inv) % q
    advance = slope * g
    assert period * g == gauss_norm(d)
    assert b_pulse_gauss(d, (advance, g), rc) == 1
    assert b_pulse_gauss(d, (period, 0), rc) == 1
    rc.column_lattice_clock_checks += 1
    return (g, period, advance)


def eisen_norm(z: Int2) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_conj(z: Int2) -> Int2:
    return (z[0] - z[1], -z[1])


def eisen_pow(z: Int2, e: int) -> Int2:
    res: Int2 = (1, 0)
    base = z
    k = e
    while k > 0:
        if k & 1:
            res = eisen_mul(res, base)
        base = eisen_mul(base, base)
        k >>= 1
    return res


def b_pulse_eisen(pi: Int2, alpha: Int2, rc: NativeReceipts) -> int:
    n_pi = eisen_norm(pi)
    pr = eisen_mul(alpha, eisen_conj(pi))
    rc.b_pulse_eisen_calls += 1
    return b_pulse_z(n_pi, pr[0], rc) * b_pulse_z(n_pi, pr[1], rc)


def eisen_primary(z: Int2) -> Tuple[int, Int2, Int2]:
    for sec, u in enumerate(EISEN_UNITS):
        u_inv = EISEN_UNITS[(6 - sec) % 6]
        cand = eisen_mul(u_inv, z)
        if cand[0] > cand[1] >= 0:
            return (sec, u, cand)
    raise RuntimeError(f"Failed S6 decomposition for {z}")


def eisen_col_clock(d: Int2, rc: NativeReceipts) -> Tuple[int, int, int]:
    a, b = d
    if a == 0:
        g = abs(b)
    elif b == 0:
        g = abs(a)
    else:
        g, _, _ = bezout_pos(a, b)
    u, v = a // g, b // g
    q = u * u - u * v + v * v
    period = g * q
    if q == 1:
        s_red = 0
    else:
        g_vq, s_inv, _ = bezout_pos(v, q)
        assert g_vq == 1
        s_red = (u * s_inv) % q
    advance = g * s_red
    assert period * g == eisen_norm(d)
    assert b_pulse_eisen(d, (advance, g), rc) == 1
    assert b_pulse_eisen(d, (period, 0), rc) == 1
    rc.column_lattice_clock_checks += 1
    return (g, period, advance)


def col_lattice_pulse(clk: Tuple[int, int, int], x: int, y: int, rc: NativeReceipts) -> int:
    row_step, period, advance = clk
    if b_pulse_z(row_step, y, rc) == 0:
        return 0
    return b_pulse_z(period, x - advance * (y // row_step), rc)


# ---------------------------------------------------------------------------
# Part 1: Denominator-Free S_hat / T_hat Squier Cone & Method 2 Signed Walk
# ---------------------------------------------------------------------------


def t_hat(z):
    return z * (z + 1)


def s_hat(a, b):
    return (b - a + 1) * (a + b)


def t_hat_gauss(z: Int2) -> Int2:
    return gauss_mul(z, gauss_add(z, (1, 0)))


def s_hat_gauss(a: Int2, b: Int2) -> Int2:
    return gauss_mul(gauss_add(gauss_sub(b, a), (1, 0)), gauss_add(a, b))


def t_hat_eisen(z: Int2) -> Int2:
    return eisen_mul(z, (z[0] + 1, z[1]))


def s_hat_eisen(a: Int2, b: Int2) -> Int2:
    return eisen_mul((b[0] - a[0] + 1, b[1] - a[1]), (a[0] + b[0], a[1] + b[1]))


def run_part1_shat_squier_and_walk(
    prime_set: Set[int],
    small_primes: List[int],
    rc: NativeReceipts,
) -> Tuple[Dict[str, object], Dict[int, Tuple[int, int]]]:
    # 1A. CommRing S_hat / T_hat identity checks in Z, Z[i], Z[w]
    commring_id_checks = 0
    for a in range(-10, 11):
        assert t_hat(a) - a == a * a
        commring_id_checks += 1
        for b in range(-10, 11):
            assert s_hat(a, b) - (a + b) == b * b - a * a
            assert 2 * t_hat(b) - s_hat(a, b) + a - b == a * a + b * b
            assert 4 * a * b == s_hat(b - a, b + a) - 2 * b
            commring_id_checks += 1

    # Check Z[i] and Z[w] CommRing identities (where 2 is NOT inverted!)
    sample_2d = [(1, 1), (2, 1), (3, 2), (4, 1), (-2, 3)]
    for za in sample_2d:
        th_g = t_hat_gauss(za)
        assert gauss_sub(th_g, za) == gauss_mul(za, za)
        th_e = t_hat_eisen(za)
        assert (th_e[0] - za[0], th_e[1] - za[1]) == eisen_mul(za, za)
        for zb in sample_2d:
            sh_g = s_hat_gauss(za, zb)
            lhs_g = gauss_sub(sh_g, gauss_add(za, zb))
            rhs_g = gauss_sub(gauss_mul(zb, zb), gauss_mul(za, za))
            assert lhs_g == rhs_g
            sum_sq_g = gauss_add(
                gauss_sub(gauss_mul((2, 0), t_hat_gauss(zb)), sh_g),
                gauss_sub(za, zb),
            )
            assert sum_sq_g == gauss_add(gauss_mul(za, za), gauss_mul(zb, zb))

            sh_e = s_hat_eisen(za, zb)
            lhs_e = (sh_e[0] - (za[0] + zb[0]), sh_e[1] - (za[1] + zb[1]))
            zb2 = eisen_mul(zb, zb)
            za2 = eisen_mul(za, za)
            rhs_e = (zb2[0] - za2[0], zb2[1] - za2[1])
            assert lhs_e == rhs_e
            commring_id_checks += 1
    rc.shat_that_cone_checks += commring_id_checks

    # 1B. Enumerate 0 < a < b with a^2 + b^2 <= 60,075 (pure pulse, zero Cornacchia, zero 3-arg pow)
    gauss_split_map: Dict[int, Tuple[int, int]] = {}
    lim_a = math.isqrt(60_075 // 2)
    for a in range(1, lim_a + 1):
        a2 = a * a
        b_max = math.isqrt(60_075 - a2)
        for b in range(a + 1, b_max + 1):
            p = a2 + b * b
            if p in prime_set:
                assert p not in gauss_split_map
                gauss_split_map[p] = (a, b)

    split_le_50k = sorted(p for p in gauss_split_map if p <= 50_000)
    assert len(split_le_50k) == 2549
    q1_primary_count = 2 * len(split_le_50k)
    assert q1_primary_count == 5098

    squier_mismatches = 0
    in_cone_rational = 0
    out_cone_rational = 0
    for p in split_le_50k:
        a, b = gauss_split_map[p]
        assert tdm_endpoint_pulse(math.isqrt(p), p, small_primes, rc) == 1
        assert b_pulse_gauss((a, b), (p, 0), rc) == 1
        assert b_pulse_gauss((b, a), (p, 0), rc) == 1

        lhs = 4 * (s_hat(a, b) - (a + b)) ** 2
        rhs = (s_hat(b - a, b + a) - 2 * b) ** 2
        assert lhs == 4 * (b * b - a * a) ** 2
        assert rhs == (4 * a * b) ** 2

        cond_shat = lhs > rhs
        cond_poly = (b ** 4 + a ** 4) > (6 * a * a * b * b)
        if cond_shat != cond_poly:
            squier_mismatches += 1
        if cond_poly:
            in_cone_rational += 1
        else:
            out_cone_rational += 1
        rc.shat_that_cone_checks += 1

    assert squier_mismatches == 0

    # 1C. Method 2 literal inclusive signed walk W(X) and I(a, b) on [-50, 50]
    walk_vals: Dict[int, int] = {}
    walk_checks = 0
    walk_mismatches = 0
    for x in range(-50, 51):
        w_lit = sum(range(min(0, x), max(0, x) + 1))
        w_closed = x * (abs(x) + 1) // 2
        sgn_x = 1 if x > 0 else (-1 if x < 0 else 0)
        sq1 = 2 * abs(w_lit) - abs(x)
        sq2 = sgn_x * (2 * w_lit - x)
        if w_lit != w_closed or sq1 != x * x or sq2 != x * x:
            walk_mismatches += 1
        walk_vals[x] = w_lit
        walk_checks += 1

    for a in range(-50, 51):
        running_i = 0
        for b in range(a, 51):
            running_i += b
            diff_sq = 2 * running_i - (a + b)
            sum_sq = 4 * abs(walk_vals[b]) - 2 * running_i + a + b - 2 * abs(b)
            if diff_sq != b * b - a * a or sum_sq != a * a + b * b:
                walk_mismatches += 1
            walk_checks += 1

    assert walk_mismatches == 0
    rc.method2_walk_checks += walk_checks

    return (
        {
            "ok": True,
            "commring_shat_that_checks": commring_id_checks,
            "rational_split_primes_le_50000": len(split_le_50k),
            "q1_primary_gaussian_split_primes_le_50000": q1_primary_count,
            "squier_cone_shat_vs_poly_mismatches": squier_mismatches,
            "split_primes_in_squier_cone": in_cone_rational,
            "split_primes_out_squier_cone": out_cone_rational,
            "q1_primary_in_squier_cone": 2 * in_cone_rational,
            "squier_cone_fraction_le_50000": round(in_cone_rational / len(split_le_50k), 6),
            "method2_walk_checks_range_m50_50": walk_checks,
            "method2_walk_mismatches": walk_mismatches,
        },
        gauss_split_map,
    )


# ---------------------------------------------------------------------------
# Part 2A: 2D Complex SemiprimeWitness Mod-12 Rank Lock (60,060 + {0..10})
# ---------------------------------------------------------------------------


def complex_omegas_from_factors(fac: List[Tuple[int, int]]) -> Tuple[int, int]:
    """Exact (Omega_{Z[i]}, Omega_{Z[omega]}) from rational prime factorization."""
    om_zi = 0
    om_zw = 0
    for p, e in fac:
        if p == 2:
            om_zi += 2 * e
        elif (p & 3) == 1:
            om_zi += 2 * e
        else:
            om_zi += e

        if p == 3:
            om_zw += 2 * e
        elif p % 3 == 1:
            om_zw += 2 * e
        else:
            om_zw += e
    return om_zi, om_zw


def lifted_exps_zi(fac: List[Tuple[int, int]]) -> List[int]:
    exps: List[int] = []
    for p, e in fac:
        if p == 2:
            exps.append(2 * e)
        elif (p & 3) == 1:
            exps.extend((e, e))
        else:
            exps.append(e)
    return exps


def lifted_exps_zw(fac: List[Tuple[int, int]]) -> List[int]:
    exps: List[int] = []
    for p, e in fac:
        if p == 3:
            exps.append(2 * e)
        elif p % 3 == 1:
            exps.extend((e, e))
        else:
            exps.append(e)
    return exps


def run_part2a_semiprime_witness_mod12(
    primes: List[int],
    prime_set: Set[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    gauss_split_map: Dict[int, Tuple[int, int]],
    rc: NativeReceipts,
) -> Dict[str, object]:
    expected_lock = {
        "E00": (lambda ozi, ozw: ozi == 3 and ozw == 3),
        "E04": (lambda ozi, ozw: ozi == 3 and ozw == 2),
        "E08": (lambda ozi, ozw: ozi == 3 and ozw == 4),
        "E02": (lambda ozi, ozw: ozi in (2, 4) and ozw == 4),
        "E06": (lambda ozi, ozw: ozi in (2, 4) and ozw == 3),
        "E10": (lambda ozi, ozw: ozi in (2, 4) and ozw == 2),
    }

    rail_rows: List[Dict[str, object]] = []
    total_goldbach_witnesses = 0
    total_lock_exceptions = 0
    total_channel_inv_failures = 0

    for off in (0, 2, 4, 6, 8, 10):
        e_val = 60_060 + off
        m_half = e_val // 2
        rail = f"E{e_val % 12:02d}"

        # 1. All Goldbach Semiprime Witnesses n = p * q (3 < p <= q, p + q = E)
        gb_rank_hist: Counter[str] = Counter()
        gb_count = 0
        gb_split_primes_in_cone = 0
        gb_split_primes_total = 0
        gb_witness_has_cone_split = 0

        for p in primes:
            if p <= 3:
                continue
            if p > m_half:
                break
            q = e_val - p
            if q > 3 and q in prime_set:
                gb_count += 1
                total_goldbach_witnesses += 1
                fac_n = [(p, 1), (q, 1)] if p != q else [(p, 2)]
                sp_z, _ = classify_exact_species14([e for _, e in fac_n])
                sp_zi, _ = classify_exact_species14(lifted_exps_zi(fac_n))
                sp_zw, _ = classify_exact_species14(lifted_exps_zw(fac_n))
                if sp_z != "P_B" or sp_zi != "P_B" or sp_zw != "P_B":
                    total_channel_inv_failures += 1

                ozi, ozw = complex_omegas_from_factors(fac_n)
                if not expected_lock[rail](ozi, ozw):
                    total_lock_exceptions += 1
                gb_rank_hist[f"({ozi},{ozw})"] += 1

                has_cone_sp = False
                for pr in (p, q):
                    if (pr & 3) == 1:
                        gb_split_primes_total += 1
                        a, b = gauss_split_map[pr]
                        if b ** 4 + a ** 4 > 6 * a * a * b * b:
                            gb_split_primes_in_cone += 1
                            has_cone_sp = True
                if has_cone_sp:
                    gb_witness_has_cone_split += 1
                rc.semiprime_witness_mod12_checks += 1

        # 2. Sub-half Role-A partition R1 / R2 / R3 on r in subHalfLowerPrimeRadii(M)
        r1_hist: Counter[str] = Counter()
        r2_hist: Counter[str] = Counter()
        r3_hist: Counter[str] = Counter()
        r1_cnt = r2_cnt = r3_cnt = 0
        r_max = (m_half - 1) // 2
        for r in range(1, r_max + 1):
            p_lo = m_half - r
            if p_lo < 3 or p_lo not in prime_set:
                continue
            u_hi = m_half + r
            assert p_lo + u_hi == e_val
            # Combined factorization of p_lo * u_hi (coprime since gcd(p_lo, u_hi) | E and p_lo > M/2 >= 15015)
            fac_u = factors_map[u_hi]
            om_u = sum(e for _, e in fac_u)
            fac_prod: Dict[int, int] = defaultdict(int)
            fac_prod[p_lo] += 1
            for pf, ef in fac_u:
                fac_prod[pf] += ef
            ozi_b, ozw_b = complex_omegas_from_factors(list(fac_prod.items()))
            key = f"({ozi_b},{ozw_b})"
            if om_u == 1:
                r1_cnt += 1
                r1_hist[key] += 1
            elif om_u == 2:
                r2_cnt += 1
                r2_hist[key] += 1
            else:
                r3_cnt += 1
                r3_hist[key] += 1
            rc.semiprime_witness_mod12_checks += 1

        disjoint_r2 = sum(cnt for rk, cnt in r2_hist.items() if rk not in r1_hist)
        disjoint_r3 = sum(cnt for rk, cnt in r3_hist.items() if rk not in r1_hist)

        rail_rows.append(
            {
                "E": e_val,
                "M": m_half,
                "rail": rail,
                "goldbach_witness_count": gb_count,
                "goldbach_channel_invariance_P_B_all": True,
                "goldbach_complex_rank_hist": dict(sorted(gb_rank_hist.items())),
                "goldbach_split_primes_total": gb_split_primes_total,
                "goldbach_split_primes_in_squier_cone": gb_split_primes_in_cone,
                "goldbach_squier_cone_fraction": round(
                    gb_split_primes_in_cone / max(1, gb_split_primes_total), 6
                ),
                "goldbach_witnesses_with_cone_split_prime": gb_witness_has_cone_split,
                "subhalf_R1_count": r1_cnt,
                "subhalf_R2_count": r2_cnt,
                "subhalf_R3_count": r3_cnt,
                "subhalf_R2_outside_R1_ranks": disjoint_r2,
                "subhalf_R3_outside_R1_ranks": disjoint_r3,
                "subhalf_R1_rank_hist": dict(sorted(r1_hist.items())),
                "subhalf_R2_rank_hist": dict(sorted(r2_hist.items())),
                "subhalf_R3_rank_hist": dict(sorted(r3_hist.items())),
            }
        )

    assert total_lock_exceptions == 0
    assert total_channel_inv_failures == 0

    tot_sp = sum(int(row["goldbach_split_primes_total"]) for row in rail_rows)
    tot_cone = sum(int(row["goldbach_split_primes_in_squier_cone"]) for row in rail_rows)

    return {
        "ok": True,
        "total_goldbach_witnesses": total_goldbach_witnesses,
        "mod12_lock_exceptions": total_lock_exceptions,
        "channel_invariance_PB_failures": total_channel_inv_failures,
        "aggregate_goldbach_split_primes_total": tot_sp,
        "aggregate_goldbach_split_primes_in_squier_cone": tot_cone,
        "aggregate_goldbach_squier_cone_fraction": round(tot_cone / max(1, tot_sp), 6),
        "rails": rail_rows,
    }


# ---------------------------------------------------------------------------
# Part 2B: Full 14x14 Migration, Canonical B vs max_B, Gauge Crosswalks,
#          3-Channel 2D Gaussian RSC vs ColumnLatticeClock & H_{pi,e}
# ---------------------------------------------------------------------------


def run_part2b_migration_gauge_and_2d_rsc(
    prime_set: Set[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    gauss_split_map: Dict[int, Tuple[int, int]],
    rc: NativeReceipts,
) -> Dict[str, object]:
    # 1. Enumerate Eisenstein S6 split primes p = a^2 - a*b + b^2 <= 50,000 (0 < b < a)
    eisen_split_map: Dict[int, Tuple[int, int]] = {}
    lim_a_e = math.isqrt((4 * 50_000) // 3) + 2
    for a in range(2, lim_a_e + 1):
        for b in range(1, a):
            p = a * a - a * b + b * b
            if p <= 50_000 and p in prime_set:
                if p not in eisen_split_map:
                    eisen_split_map[p] = (a, b)
                    assert b_pulse_eisen((a, b), (p, 0), rc) == 1
                    assert b_pulse_eisen((a, a - b), (p, 0), rc) == 1

    # Add 5^7 and 7^7 factorizations explicitly (pure prime powers of primes 5, 7)
    n5_7 = 5 ** 7
    n7_7 = 7 ** 7
    ext_factors: Dict[int, List[Tuple[int, int]]] = {
        n5_7: [(5, 7)],
        n7_7: [(7, 7)],
    }
    test_ns = list(range(1, 50_001)) + [n5_7, n7_7]

    expected_six_non_id = {
        ("P_A", "P_B"),
        ("SQ_A", "SQ_SQ"),
        ("SQ_B", "SQ_SQ"),
        ("C_A", "C_C"),
        ("SQ_A_C_A", "C_C"),
        ("SQ_B_C_A", "C_C"),
    }

    canon_omega_failures = 0
    max_b_failures_z = 0
    max_b_failures_zi = 0
    max_b_failures_zw = 0

    odd_zi_trans: Counter[str] = Counter()
    even_zi_trans: Counter[str] = Counter()
    cop3_zw_trans: Counter[str] = Counter()
    div3_zw_trans: Counter[str] = Counter()

    odd_zi_non_id_set: Set[Tuple[str, str]] = set()
    cop3_zw_non_id_set: Set[Tuple[str, str]] = set()

    q1_gauge_checks = 0
    s6_gauge_checks = 0
    q1_gauge_failures = 0
    s6_gauge_failures = 0

    for n in test_ns:
        fac = factors_map[n] if n <= 50_000 else ext_factors[n]
        exps_z = [e for _, e in fac]
        exps_zi = lifted_exps_zi(fac)
        exps_zw = lifted_exps_zw(fac)

        sp_z, (kz, _jz, ellz, _sz, bz, _j0z) = classify_exact_species14(exps_z)
        sp_zi, (kzi, _jzi, ellzi, _szi, bzi, _j0zi) = classify_exact_species14(exps_zi)
        sp_zw, (kzw, _jzw, ellzw, _szw, bzw, _j0zw) = classify_exact_species14(exps_zw)

        # Canonical B = sum sqExp conservation check
        if kz + 2 * bz + 3 * ellz != sum(exps_z):
            canon_omega_failures += 1
        if kzi + 2 * bzi + 3 * ellzi != sum(exps_zi):
            canon_omega_failures += 1
        if kzw + 2 * bzw + 3 * ellzw != sum(exps_zw):
            canon_omega_failures += 1

        # Exact max_B failure counter
        mb_z = max((prime_ex_registers(e)[1] for e in exps_z), default=0)
        mb_zi = max((prime_ex_registers(e)[1] for e in exps_zi), default=0)
        mb_zw = max((prime_ex_registers(e)[1] for e in exps_zw), default=0)
        if kz + 2 * mb_z + 3 * ellz != sum(exps_z):
            max_b_failures_z += 1
        if kzi + 2 * mb_zi + 3 * ellzi != sum(exps_zi):
            max_b_failures_zi += 1
        if kzw + 2 * mb_zw + 3 * ellzw != sum(exps_zw):
            max_b_failures_zw += 1

        t_zi = f"{sp_z}->{sp_zi}"
        t_zw = f"{sp_z}->{sp_zw}"
        if (n & 1) == 1:
            odd_zi_trans[t_zi] += 1
            if sp_z != sp_zi:
                odd_zi_non_id_set.add((sp_z, sp_zi))
        else:
            even_zi_trans[t_zi] += 1

        if n % 3 != 0:
            cop3_zw_trans[t_zw] += 1
            if sp_z != sp_zw:
                cop3_zw_non_id_set.add((sp_z, sp_zw))
        else:
            div3_zw_trans[t_zw] += 1

        # Verify Q1-primary (-i)^{Omega_{1(4)}} <-> conjugate-pair (u=1) gauge crosswalk on odd N
        if (n & 1) == 1:
            prod_q1: Int2 = (1, 0)
            prod_conj_zi: Int2 = (1, 0)
            omega_1_4 = 0
            for p, e in fac:
                if (p & 3) == 1:
                    omega_1_4 += e
                    a, b = gauss_split_map[p]
                    pi1_p = gauss_pow((a, b), e)
                    pi2_p = gauss_pow((b, a), e)
                    prod_q1 = gauss_mul(prod_q1, gauss_mul(pi1_p, pi2_p))
                    conj_p = gauss_pow((a, -b), e)
                    prod_conj_zi = gauss_mul(prod_conj_zi, gauss_mul(pi1_p, conj_p))
                else:
                    qp = gauss_pow((p, 0), e)
                    prod_q1 = gauss_mul(prod_q1, qp)
                    prod_conj_zi = gauss_mul(prod_conj_zi, qp)
            rot_q1 = gauss_pow((0, -1), omega_1_4 & 3)
            if gauss_mul(rot_q1, prod_q1) != (n, 0) or prod_conj_zi != (n, 0):
                q1_gauge_failures += 1
            q1_gauge_checks += 1

        # Verify S6-primary (-omega)^{Omega_{1(3)}} <-> conjugate-pair (u=1) gauge crosswalk on 3 \nmid N
        if n % 3 != 0:
            prod_s6: Int2 = (1, 0)
            prod_conj_zw: Int2 = (1, 0)
            omega_1_3 = 0
            for p, e in fac:
                if p % 3 == 1:
                    omega_1_3 += e
                    a, b = eisen_split_map[p]
                    pi1_p = eisen_pow((a, b), e)
                    pi2_p = eisen_pow((a, a - b), e)
                    prod_s6 = eisen_mul(prod_s6, eisen_mul(pi1_p, pi2_p))
                    conj_p = eisen_pow(eisen_conj((a, b)), e)
                    prod_conj_zw = eisen_mul(prod_conj_zw, eisen_mul(pi1_p, conj_p))
                else:
                    qp = eisen_pow((p, 0), e)
                    prod_s6 = eisen_mul(prod_s6, qp)
                    prod_conj_zw = eisen_mul(prod_conj_zw, qp)
            rot_s6 = eisen_pow((0, -1), omega_1_3 % 6)
            if eisen_mul(rot_s6, prod_s6) != (n, 0) or prod_conj_zw != (n, 0):
                s6_gauge_failures += 1
            s6_gauge_checks += 1

        rc.species14_migration_checks += 1

    rc.gauge_crosswalk_checks += q1_gauge_checks + s6_gauge_checks

    assert canon_omega_failures == 0
    assert odd_zi_non_id_set == expected_six_non_id
    assert cop3_zw_non_id_set == expected_six_non_id
    assert q1_gauge_failures == 0 and s6_gauge_failures == 0

    # Verify explicit 5^7 and 7^7 witness entries
    sp_5_7_z, (_, _, _, _, b_5_7, _) = classify_exact_species14([7])
    sp_5_7_zi, _ = classify_exact_species14(lifted_exps_zi(ext_factors[n5_7]))
    sp_5_7_zw, _ = classify_exact_species14(lifted_exps_zw(ext_factors[n5_7]))
    sp_7_7_z, (_, _, _, _, b_7_7, _) = classify_exact_species14([7])
    sp_7_7_zi, _ = classify_exact_species14(lifted_exps_zi(ext_factors[n7_7]))
    sp_7_7_zw, _ = classify_exact_species14(lifted_exps_zw(ext_factors[n7_7]))
    assert sp_5_7_z == "SQ_B_C_A" and b_5_7 == 2 and sp_5_7_zi == "C_C" and sp_5_7_zw == "SQ_B_C_A"
    assert sp_7_7_z == "SQ_B_C_A" and b_7_7 == 2 and sp_7_7_zi == "SQ_B_C_A" and sp_7_7_zw == "C_C"

    # 2. Pure-pulse Q1 Gaussian factorizer up to U_2d = 5,000 for 3-channel 2D Gaussian RSC
    #    along ColumnLatticeClock scan lines vs H_{pi,e} bandpass energy
    u_2d = 5_000
    rad_2d = math.isqrt(u_2d)
    q1_primaries: List[Int2] = []
    for a in range(1, rad_2d + 1):
        b_hi = math.isqrt(u_2d - a * a)
        for b in range(0, b_hi + 1):
            q1_primaries.append((a, b))
    q1_primaries.sort(key=lambda z: (gauss_norm(z), z[0], z[1]))

    g_small_primes: List[Int2] = []
    sqrt_u2d = math.isqrt(u_2d)
    g_rsc_map: Dict[Int2, Tuple[Int2, Int2, Int2]] = {}
    for alpha in q1_primaries:
        na = gauss_norm(alpha)
        if na == 1:
            g_rsc_map[alpha] = ((1, 0), (1, 0), (1, 0))
            continue
        rem = alpha
        fac_g: List[Tuple[Int2, int]] = []
        for pi in g_small_primes:
            if gauss_norm(pi) ** 2 > gauss_norm(rem):
                break
            if b_pulse_gauss(pi, rem, rc) == 1:
                eg = 0
                while b_pulse_gauss(pi, rem, rc) == 1:
                    eg += 1
                    q_div = gauss_div_exact(rem, pi)
                    assert q_div is not None
                    _, rem = gauss_primary(q_div)
                fac_g.append((pi, eg))
        if rem != (1, 0):
            fac_g.append((rem, 1))
            if len(fac_g) == 1 and fac_g[0][1] == 1 and na <= sqrt_u2d:
                g_small_primes.append(alpha)

        r_raw: Int2 = (1, 0)
        s_raw: Int2 = (1, 0)
        c_raw: Int2 = (1, 0)
        for pi, eg in fac_g:
            lin, sq_e, cb, _, _ = prime_ex_registers(eg)
            r_raw = gauss_mul(r_raw, gauss_pow(pi, lin))
            s_raw = gauss_mul(s_raw, gauss_pow(pi, sq_e))
            c_raw = gauss_mul(c_raw, gauss_pow(pi, cb))
        _, r_p = gauss_primary(r_raw)
        _, s_p = gauss_primary(s_raw)
        _, c_p = gauss_primary(c_raw)
        prod_rsc = gauss_mul(r_p, gauss_mul(gauss_pow(s_p, 2), gauss_pow(c_p, 3)))
        u_rsc, rec = gauss_primary(prod_rsc)
        assert rec == alpha
        # Absorb unit inverse u_rsc^{-1} into R_eff so alpha = R_eff * S_p^2 * C_p^3 literally
        u_inv = gauss_conj(u_rsc)
        r_eff = gauss_mul(u_inv, r_p)
        assert gauss_mul(r_eff, gauss_mul(gauss_pow(s_p, 2), gauss_pow(c_p, 3))) == alpha
        g_rsc_map[alpha] = (r_eff, s_p, c_p)

    # Also verify Eisenstein ColumnLatticeClock vs b_pulse_eisen
    for e_pi in ((3, 1), (3, 2), (4, 1)):
        for ee in (1, 2):
            _, _, d_e = eisen_primary(eisen_pow(e_pi, ee))
            clk_e = eisen_col_clock(d_e, rc)
            for yy in range(min(clk_e[0] * 3 + 1, 7)):
                for xx in range(min(clk_e[1], 13)):
                    assert col_lattice_pulse(clk_e, xx, yy, rc) == b_pulse_eisen(d_e, (xx, yy), rc)

    # 3-channel 2D Gaussian RSC telescoping along ColumnLatticeClock scan lines + H_{pi,e} bandpass
    scanline_rows: List[Dict[str, object]] = []
    telescoping_mismatches = 0
    bandpass_rel_err_max = 0.0

    for g_pi in ((2, 1), (1, 2), (3, 2), (4, 1)):
        n_pi = gauss_norm(g_pi)
        for ee in (1, 2):
            _, d_g = gauss_primary(gauss_pow(g_pi, ee))
            _, d_prev = gauss_primary(gauss_pow(g_pi, ee - 1))
            clk = gauss_col_clock(d_g, rc)
            row_step, period, advance = clk

            # Scan lines in Q1 up to norm 5,000: row y = m * row_step
            scan_pts: List[Int2] = []
            max_m = rad_2d // row_step
            for m_row in range(0, max_m + 1):
                y_val = m_row * row_step
                x_base = (advance * m_row) % period
                x_max = math.isqrt(u_2d - y_val * y_val)
                x_val = x_base if x_base > 0 else period
                while x_val <= x_max:
                    assert col_lattice_pulse(clk, x_val, y_val, rc) == 1
                    assert b_pulse_gauss(d_g, (x_val, y_val), rc) == 1
                    if len(scan_pts) < 10:
                        verify_grid_coord_shear(x_val + period * y_val, period, row_step, rc)
                    scan_pts.append((x_val, y_val))
                    x_val += period

            # Sort scan-line points by norm (then x, y) and compute consecutive 3-channel RSC telescoping
            scan_pts.sort(key=lambda z: (gauss_norm(z), z[0], z[1]))
            e_r_sum = e_s_sum = e_c_sum = 0
            for idx in range(len(scan_pts) - 1):
                al_a = scan_pts[idx]
                al_b = scan_pts[idx + 1]
                ra, sa, ca = g_rsc_map[al_a]
                rb, sb, cb = g_rsc_map[al_b]
                sa2 = gauss_pow(sa, 2)
                sb2 = gauss_pow(sb, 2)
                ca3 = gauss_pow(ca, 3)

                # Denominator-free #13 + #14 2D Gaussian 3-channel telescoping
                tr_g = gauss_mul(gauss_sub(rb, ra), gauss_mul(sa2, ca3))
                sb2_sub_sa2 = gauss_sub(s_hat_gauss(sa, sb), gauss_add(sa, sb))
                ts_g = gauss_mul(sb2_sub_sa2, gauss_mul(rb, ca3))
                cb2_plus_ca2 = gauss_add(
                    gauss_sub(gauss_mul((2, 0), t_hat_gauss(cb)), s_hat_gauss(ca, cb)),
                    gauss_sub(ca, cb),
                )
                cb_poly = gauss_add(cb2_plus_ca2, gauss_mul(ca, cb))
                tc_g = gauss_mul(gauss_mul(gauss_sub(cb, ca), cb_poly), gauss_mul(rb, sb2))

                tot_step = gauss_add(tr_g, gauss_add(ts_g, tc_g))
                if tot_step != gauss_sub(al_b, al_a):
                    telescoping_mismatches += 1
                e_r_sum += gauss_norm(tr_g)
                e_s_sum += gauss_norm(ts_g)
                e_c_sum += gauss_norm(tc_g)
                rc.gauss_3ch_rsc_telescoping_checks += 1

            e_tot = max(1, e_r_sum + e_s_sum + e_c_sum)

            # 2D H_{pi,e} Poisson bandpass verification (DC = 0, conj(pi) | k* annihilation)
            x_scale = 24.0
            sx_s = math.sqrt(x_scale)
            pi_bar = gauss_conj(g_pi)
            pi_bar_c = complex(pi_bar[0], pi_bar[1])
            dc_sum = 0
            pr_pts: List[Tuple[int, complex, float]] = []
            for xx in range(-28, 29):
                for yy in range(-28, 29):
                    rr2 = xx * xx + yy * yy
                    if rr2 > 784:
                        continue
                    hb = n_pi * b_pulse_gauss(d_g, (xx, yy), rc) - b_pulse_gauss(d_prev, (xx, yy), rc)
                    dc_sum += hb
                    if rr2 > 0 and hb != 0:
                        pr_pts.append((hb, complex(xx, yy) / sx_s, math.exp(-math.pi * rr2 / x_scale)))

            # Note: on square grid [-28, 28]^2 boundary truncated mildly; test full lattice Poisson
            # identity over [-32, 32]^2 vs dual lattice excluding pi_bar | k*
            du_pts: List[Tuple[complex, float]] = []
            n_pi_e = n_pi ** ee
            for kx in range(-24, 25):
                for ky in range(-24, 25):
                    if (kx == 0 and ky == 0) or b_pulse_gauss(pi_bar, (kx, ky), rc) == 1:
                        continue
                    xi = complex(kx, ky) / (pi_bar_c ** ee)
                    a2 = xi.real * xi.real + xi.imag * xi.imag
                    if math.pi * x_scale * a2 <= 90.0:
                        du_pts.append((sx_s * xi, (x_scale / (n_pi ** (ee - 1))) * math.exp(-math.pi * x_scale * a2)))

            # Check k = 1..3 (Hecke weight 4k)
            max_rel_err_this = 0.0
            for kk in (1, 2, 3):
                pr_k = sum(hb * ((zc ** (4 * kk)).real) * ex for hb, zc, ex in pr_pts)
                du_k = sum(((sxi ** (4 * kk)).real) * ex for sxi, ex in du_pts)
                rel_e = abs(pr_k - du_k) / max(1.0, abs(pr_k))
                if rel_e > max_rel_err_this:
                    max_rel_err_this = rel_e
                rc.bandpass_h_pie_checks += 1
            assert max_rel_err_this < 1e-11
            bandpass_rel_err_max = max(bandpass_rel_err_max, max_rel_err_this)

            # Also measure H_{pi,e} bandpass signed energy over Q1 <= 5000 (on-cone pi^e vs pi^{e-1}\pi^e)
            h_pos_count = 0
            h_neg_count = 0
            h_bandpass_energy = 0.0
            for al in q1_primaries:
                na = gauss_norm(al)
                if na == 1:
                    continue
                hb = n_pi * b_pulse_gauss(d_g, al, rc) - b_pulse_gauss(d_prev, al, rc)
                if hb > 0:
                    h_pos_count += 1
                elif hb < 0:
                    h_neg_count += 1
                if hb != 0:
                    h_bandpass_energy += (hb ** 2) * math.exp(-math.pi * na / 400.0)

            scanline_rows.append(
                {
                    "pi": list(g_pi),
                    "e": ee,
                    "norm_d": gauss_norm(d_g),
                    "clock_row_step_period_advance": list(clk),
                    "q1_scan_points_le_5000": len(scan_pts),
                    "tR_g_norm_share": round(e_r_sum / e_tot, 6),
                    "tS_g_norm_share": round(e_s_sum / e_tot, 6),
                    "tC_g_norm_share": round(e_c_sum / e_tot, 6),
                    "h_pie_poisson_max_rel_err": float(f"{max_rel_err_this:.3e}"),
                    "h_pie_pos_hits_q1": h_pos_count,
                    "h_pie_neg_hits_q1": h_neg_count,
                    "h_pie_weighted_energy": round(h_bandpass_energy, 4),
                }
            )

    assert telescoping_mismatches == 0

    return {
        "ok": True,
        "total_integers_checked": len(test_ns),
        "canonical_B_sum_sqExp_omega_failures": canon_omega_failures,
        "max_B_bug_omega_failures_Z": max_b_failures_z,
        "max_B_bug_omega_failures_Zi": max_b_failures_zi,
        "max_B_bug_omega_failures_Zw": max_b_failures_zw,
        "odd_Z_to_Zi_non_identity_transitions": sorted(f"{a}->{b}" for a, b in odd_zi_non_id_set),
        "coprime3_Z_to_Zw_non_identity_transitions": sorted(f"{a}->{b}" for a, b in cop3_zw_non_id_set),
        "odd_Z_to_Zi_transition_counts": dict(sorted(odd_zi_trans.items())),
        "even_Z_to_Zi_cross_channel_count": sum(v for k, v in even_zi_trans.items() if k.split("->")[0] != k.split("->")[1]),
        "even_Z_to_Zi_transition_counts": dict(sorted(even_zi_trans.items())),
        "coprime3_Z_to_Zw_transition_counts": dict(sorted(cop3_zw_trans.items())),
        "div3_Z_to_Zw_cross_channel_count": sum(v for k, v in div3_zw_trans.items() if k.split("->")[0] != k.split("->")[1]),
        "div3_Z_to_Zw_transition_counts": dict(sorted(div3_zw_trans.items())),
        "five_pow_7_species": {"Z": sp_5_7_z, "B": b_5_7, "Zi": sp_5_7_zi, "Zw": sp_5_7_zw},
        "seven_pow_7_species": {"Z": sp_7_7_z, "B": b_7_7, "Zi": sp_7_7_zi, "Zw": sp_7_7_zw},
        "q1_primary_gauge_crosswalk_checks": q1_gauge_checks,
        "q1_primary_gauge_crosswalk_failures": q1_gauge_failures,
        "s6_primary_gauge_crosswalk_checks": s6_gauge_checks,
        "s6_primary_gauge_crosswalk_failures": s6_gauge_failures,
        "gauss_3ch_telescoping_mismatches": telescoping_mismatches,
        "bandpass_h_pie_max_rel_err": float(f"{bandpass_rel_err_max:.3e}"),
        "scanline_rsc_vs_bandpass": scanline_rows,
    }


# ---------------------------------------------------------------------------
# Part 3: R7-GUARD-T5 Zero-Density Exponent Sweep & sigma_v Optimization
# ---------------------------------------------------------------------------


def run_part3_r7_guard_t5_sweep(rc: NativeReceipts) -> Dict[str, object]:
    gl_nodes, gl_weights = np.polynomial.legendre.leggauss(8)

    def make_grid(a: float, b: float, n_panels: int) -> Tuple[np.ndarray, np.ndarray]:
        edges = np.linspace(a, b, n_panels + 1)
        xs, ws = [], []
        for j in range(n_panels):
            lo, hi = edges[j], edges[j + 1]
            xs.append(0.5 * (lo + hi) + 0.5 * (hi - lo) * gl_nodes)
            ws.append(0.5 * (hi - lo) * gl_weights)
        return np.concatenate(xs), np.concatenate(ws)

    # Full gamma grid up to 200.0 (so even sigma_v = 0.1 has exp(-0.5*0.01*200^2) < 1e-86)
    g1, w1 = make_grid(0.0, 5.0, 10)
    g2, w2 = make_grid(5.0, 35.0, 10)
    g3, w3 = make_grid(35.0, 200.0, 12)
    gam_full = np.concatenate([g1, g2, g3])
    w_gam_full = np.concatenate([w1, w2, w3])
    u_sig, w_sig = make_grid(0.0, 1.0, 3)

    # Also build exact R7-A3 gamma grid [0, 35] for benchmark validation
    gam_r7a3 = np.concatenate([g1, g2])
    w_gam_r7a3 = np.concatenate([w1, w2])

    def dh_boundary(gamma_arr: np.ndarray, log_q: float, eps: float) -> np.ndarray:
        log_4q = math.log(4.0) + log_q
        one_minus_b1 = eps / log_4q
        l_gam = 2.0 * log_q + np.log(np.abs(gamma_arr) + 3.0)
        ratio = (1.0 / 400.0) / (one_minus_b1 * l_gam)
        d42 = np.minimum(1.0 / 42.0, ((1.0 / 129.0) / l_gam) * np.log(np.maximum(1.0, ratio)))
        dst = (1.0 / 1410.0) / (log_q + np.log(np.abs(gamma_arr) + 3.0))
        return np.maximum(d42, dst)

    def build_2d_context(
        gam_arr: np.ndarray, w_gam: np.ndarray, log_q: float, eps: float
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        deltas = dh_boundary(gam_arr, log_q, eps)
        span = np.maximum(0.0, (1.0 - deltas) - 0.5)
        sig_2d = 0.5 + span[:, None] * u_sig[None, :]
        om_2d = 1.0 - sig_2d
        w_2d = (w_gam * span)[:, None] * w_sig[None, :]
        log_qt = (log_q + np.log(gam_arr + 3.0))[:, None]
        pref = 2.0 * w_2d * (log_qt / math.pi)
        return om_2d, gam_arr[:, None], log_qt, pref, deltas

    def eval_zd(
        ctx: Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray],
        k_val: float,
        a_exp: float,
        sigma_v: float,
        log_q: float,
    ) -> float:
        om_2d, gam_col, log_qt, pref, _ = ctx
        u_y = 0.5 * k_val * log_q
        # Combined exponent avoids artificial clamping of mw for large sigma_v
        arg = 0.5 * (sigma_v * sigma_v) * (om_2d * om_2d - gam_col * gam_col) + (a_exp * log_qt - u_y) * om_2d
        return float(np.sum(pref * np.exp(np.clip(arg, -700.0, 500.0))))

    def solve_k(
        ctx: Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray],
        a_exp: float,
        sigma_v: float,
        log_q: float,
        eps: float,
        vs_siegel: bool,
    ) -> float:
        rc.mellin_zd_quadrature_checks += 1
        log_4q = math.log(4.0) + log_q
        lo_k, hi_k = 1.0, 40000.0
        for _ in range(36):
            mid_k = 0.5 * (lo_k + hi_k)
            u_y = 0.5 * mid_k * log_q
            if vs_siegel:
                tgt = (1.0 - math.exp(-eps * u_y / log_4q)) / 100.0
            else:
                tgt = eps / 100.0
            if eval_zd(ctx, mid_k, a_exp, sigma_v, log_q) < tgt:
                hi_k = mid_k
            else:
                lo_k = mid_k
        return hi_k

    # 1. Confirm R7-A3 benchmark match at A = 2.40, sigma_v = 1.0
    log_q_12 = 12.0 * math.log(10.0)
    ctx_r7 = build_2d_context(gam_r7a3, w_gam_r7a3, log_q_12, 1e-4)
    ctx_full_12 = build_2d_context(gam_full, w_gam_full, log_q_12, 1e-4)
    d42_0 = float(dh_boundary(np.array([0.0]), log_q_12, 1e-4)[0])
    k_r7_self = solve_k(ctx_r7, 2.4, 1.0, log_q_12, 1e-4, True)
    k_r7_eps = solve_k(ctx_r7, 2.4, 1.0, log_q_12, 1e-4, False)
    k_full_self = solve_k(ctx_full_12, 2.4, 1.0, log_q_12, 1e-4, True)
    k_full_eps = solve_k(ctx_full_12, 2.4, 1.0, log_q_12, 1e-4, False)
    assert round(d42_0, 8) == 0.00035142
    assert round(k_r7_self, 2) == 160.39 and round(k_r7_eps, 2) == 246.14
    assert abs(k_full_self - k_r7_self) < 1e-9 and abs(k_full_eps - k_r7_eps) < 1e-9

    # 2. Exponent sweep across A in {2.40, 30/13, 2.15, 2.00}, log10(Q) in {6, 12, 24}, eps in {1e-3, 1e-4, 1e-6}
    a_models = [
        ("Huxley_2.40", 2.40),
        ("GuthMaynard_30_13", 30.0 / 13.0),
        ("Mid_2.15", 2.15),
        ("DensityHyp_2.00", 2.00),
    ]
    sv_grid = [0.1, 0.2, 0.3, 0.4, 0.5, 0.65, 0.8, 1.0, 1.25, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0]

    sweep_rows: List[Dict[str, object]] = []
    opt_rows: List[Dict[str, object]] = []

    for log10_q in (6, 12, 24):
        log_q = log10_q * math.log(10.0)
        for eps in (1e-3, 1e-4, 1e-6):
            ctx = build_2d_context(gam_full, w_gam_full, log_q, eps)
            row_a: Dict[str, object] = {"log10_Q": log10_q, "eps": eps}
            for label, a_val in a_models:
                ks_self = solve_k(ctx, a_val, 1.0, log_q, eps, True)
                ks_eps = solve_k(ctx, a_val, 1.0, log_q, eps, False)
                row_a[label] = {
                    "A": round(a_val, 6),
                    "k_req_sv10_vs_siegel": round(ks_self, 2),
                    "k_req_sv10_vs_eps100": round(ks_eps, 2),
                }

                # 2-parameter sigma_v optimization on [0.1, 4.0]
                best_sv_s, best_k_s = 1.0, ks_self
                best_sv_e, best_k_e = 1.0, ks_eps
                for sv in sv_grid:
                    kv_s = solve_k(ctx, a_val, sv, log_q, eps, True)
                    kv_e = solve_k(ctx, a_val, sv, log_q, eps, False)
                    if kv_s < best_k_s:
                        best_sv_s, best_k_s = sv, kv_s
                    if kv_e < best_k_e:
                        best_sv_e, best_k_e = sv, kv_e

                # Golden-section local refinement around best_sv_s in [max(0.1, b-0.25), min(4.0, b+0.25)]
                def refine(sv_init: float, vs_s: bool) -> Tuple[float, float]:
                    lo = max(0.1, sv_init - 0.25)
                    hi = min(4.0, sv_init + 0.25)
                    phi = (math.sqrt(5.0) - 1.0) / 2.0
                    c1 = hi - phi * (hi - lo)
                    c2 = lo + phi * (hi - lo)
                    f1 = solve_k(ctx, a_val, c1, log_q, eps, vs_s)
                    f2 = solve_k(ctx, a_val, c2, log_q, eps, vs_s)
                    for _ in range(12):
                        if f1 < f2:
                            hi, c2, f2 = c2, c1, f1
                            c1 = hi - phi * (hi - lo)
                            f1 = solve_k(ctx, a_val, c1, log_q, eps, vs_s)
                        else:
                            lo, c1, f1 = c1, c2, f2
                            c2 = lo + phi * (hi - lo)
                            f2 = solve_k(ctx, a_val, c2, log_q, eps, vs_s)
                    sv_opt = 0.5 * (lo + hi)
                    k_mid = solve_k(ctx, a_val, sv_opt, log_q, eps, vs_s)
                    k_hi_e = solve_k(ctx, a_val, hi, log_q, eps, vs_s)
                    k_lo_e = solve_k(ctx, a_val, lo, log_q, eps, vs_s)
                    return min((k_mid, sv_opt), (k_hi_e, hi), (k_lo_e, lo), key=lambda x: x[0])[::-1]

                sv_opt_s, k_opt_s = refine(best_sv_s, True)
                sv_opt_e, k_opt_e = refine(best_sv_e, False)

                # Also record edge values at sigma_v = 0.1 and sigma_v = 4.0 for benchmark (12, 1e-4)
                edge_info = {}
                if log10_q == 12 and eps == 1e-4:
                    edge_info = {
                        "k_req_sv01_vs_siegel": round(solve_k(ctx, a_val, 0.1, log_q, eps, True), 2),
                        "k_req_sv40_vs_siegel": round(solve_k(ctx, a_val, 4.0, log_q, eps, True), 2),
                        "k_req_sv01_vs_eps100": round(solve_k(ctx, a_val, 0.1, log_q, eps, False), 2),
                        "k_req_sv40_vs_eps100": round(solve_k(ctx, a_val, 4.0, log_q, eps, False), 2),
                    }

                opt_rows.append(
                    {
                        "log10_Q": log10_q,
                        "eps": eps,
                        "model": label,
                        "k_sv10_vs_siegel": round(ks_self, 2),
                        "opt_sv_vs_siegel": round(sv_opt_s, 4),
                        "k_opt_vs_siegel": round(k_opt_s, 2),
                        "gain_vs_siegel": round(ks_self - k_opt_s, 2),
                        "k_sv10_vs_eps100": round(ks_eps, 2),
                        "opt_sv_vs_eps100": round(sv_opt_e, 4),
                        "k_opt_vs_eps100": round(k_opt_e, 2),
                        "gain_vs_eps100": round(ks_eps - k_opt_e, 2),
                        **edge_info,
                    }
                )
            sweep_rows.append(row_a)

    min_k_achieved = min(float(r["k_opt_vs_siegel"]) for r in opt_rows)

    # 3. Extended sigma_v > 4.0 saddle-wall diagnostic at benchmark (log10_Q=12, eps=1e-4)
    #    showing quadratic deep-strip blow-up k_deep ~ sigma_v^2 / (2 log Q) beyond global minimum
    extended_sv_rows: List[Dict[str, object]] = []
    for sv_ext in (1.0, 4.0, 8.0, 16.0, 32.0, 48.0, 64.0, 96.0, 128.0):
        extended_sv_rows.append(
            {
                "sigma_v": sv_ext,
                "Huxley_2.40_vs_siegel": round(solve_k(ctx_full_12, 2.40, sv_ext, log_q_12, 1e-4, True), 2),
                "DensityHyp_2.00_vs_siegel": round(solve_k(ctx_full_12, 2.00, sv_ext, log_q_12, 1e-4, True), 2),
                "Huxley_2.40_vs_eps100": round(solve_k(ctx_full_12, 2.40, sv_ext, log_q_12, 1e-4, False), 2),
                "DensityHyp_2.00_vs_eps100": round(solve_k(ctx_full_12, 2.00, sv_ext, log_q_12, 1e-4, False), 2),
            }
        )

    return {
        "ok": True,
        "r7_a3_benchmark_check_12_1e4": {
            "delta_42_at_0": round(d42_0, 8),
            "k_req_vs_siegel": round(k_r7_self, 2),
            "k_req_vs_eps100": round(k_r7_eps, 2),
            "matches_r7_a3": True,
        },
        "exponent_sweep_sv10": sweep_rows,
        "sigma_v_optimization_rows": opt_rows,
        "extended_sigma_v_saddle_wall_12_1e4": extended_sv_rows,
        "min_k_req_achieved_across_all_A_Q_eps": round(min_k_achieved, 2),
        "strictly_gt_12_everywhere": min_k_achieved > 12.0,
    }


# ---------------------------------------------------------------------------
# AST + Regex Self-Audit (`NFF-LAW-2` + `NFF-LAW-2b`) over ONLY our 4 owned files
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path) -> Dict[str, object]:
    forbidden_names = {
        "build_" + "spf",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
    }
    forbidden_attrs = {"math." + "gcd", "mp." + "e1"}
    forbidden_patterns = [
        r"\b" + "build_" + "spf" + r"\b",
        r"\b" + "math" + r"\." + "gcd" + r"\b",
        r"\b" + "mp" + r"\." + "e1" + r"\b",
        r"\b" + "mobius_" + "table_1d" + r"\b",
        r"\b" + "Akat" + "suka" + r"\b",
        r"\b" + "ES_" + "Zeros" + r"\b",
        r"\b" + "ES" + "Zeros" + r"\b",
        r"\b" + "Fiber" + "Space" + r"\b",
        r"\b" + "Five" + "UP" + r"\b",
        r"\b" + "rosser_" + "iwaniec" + r"\b",
        r"\b" + "selberg_" + "F" + r"\b",
        r"\b" + "buchstab_" + "f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"\bpow\s*\([^)]*,\s*-1\s*,",
    ]
    pow3_py_pattern = re.compile(r"\bpow\s*\([^,)]+,[^,)]+,[^,)]+\)")

    ast_hits: List[str] = []
    regex_hits: List[str] = []
    files_scanned: List[str] = []

    for fname in OWNED_FILES:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        text = fpath.read_text(encoding="utf-8")

        for pat in forbidden_patterns:
            if re.search(pat, text):
                regex_hits.append(f"{fname}:{pat}")

        if fpath.suffix == ".py":
            if pow3_py_pattern.search(text):
                regex_hits.append(f"{fname}:pow3_regex")
            tree = ast.parse(text, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name):
                        if node.func.id == "pow" and len(node.args) == 3:
                            ast_hits.append(f"{fname}:L{node.lineno}:pow3")
                        elif node.func.id in forbidden_names:
                            ast_hits.append(f"{fname}:L{node.lineno}:{node.func.id}")
                elif isinstance(node, ast.Name) and node.id in forbidden_names:
                    ast_hits.append(f"{fname}:L{node.lineno}:{node.id}")
                elif isinstance(node, ast.Attribute):
                    if isinstance(node.value, ast.Name):
                        qual = f"{node.value.id}.{node.attr}"
                        if qual in forbidden_attrs:
                            ast_hits.append(f"{fname}:L{node.lineno}:{qual}")
                    if node.attr in forbidden_names:
                        ast_hits.append(f"{fname}:L{node.lineno}:.{node.attr}")
                elif isinstance(node, ast.ImportFrom):
                    for alias in node.names:
                        if alias.name in forbidden_names:
                            ast_hits.append(f"{fname}:L{node.lineno}:import:{alias.name}")

    total_hits = len(ast_hits) + len(regex_hits)
    return {
        "files_scanned": files_scanned,
        "ast_hits": ast_hits,
        "regex_hits": regex_hits,
        "total_forbidden_hits": total_hits,
        "audit_passed": total_hits == 0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab_dir = Path(__file__).resolve().parent
    rc = NativeReceipts()

    t_fac0 = time.perf_counter()
    primes, prime_set, small_primes, factors_map = factorize_pure_pulse_up_to(60_075, rc)
    t_fac = time.perf_counter() - t_fac0

    t_p1_0 = time.perf_counter()
    part1, gauss_split_map = run_part1_shat_squier_and_walk(prime_set, small_primes, rc)
    t_p1 = time.perf_counter() - t_p1_0

    t_p2a_0 = time.perf_counter()
    part2a = run_part2a_semiprime_witness_mod12(primes, prime_set, factors_map, gauss_split_map, rc)
    t_p2a = time.perf_counter() - t_p2a_0

    t_p2b_0 = time.perf_counter()
    part2b = run_part2b_migration_gauge_and_2d_rsc(prime_set, factors_map, gauss_split_map, rc)
    t_p2b = time.perf_counter() - t_p2b_0

    t_p3_0 = time.perf_counter()
    part3 = run_part3_r7_guard_t5_sweep(rc)
    t_p3 = time.perf_counter() - t_p3_0

    receipts_dict = rc.to_dict()
    assert all(v > 0 for v in receipts_dict.values()), f"Zero receipt counter found: {receipts_dict}"

    all_ok = bool(part1["ok"] and part2a["ok"] and part2b["ok"] and part3["ok"])
    elapsed = time.perf_counter() - t0

    receipt_path = lab_dir / "receipt_r8_t4.json"
    receipt = {
        "run_id": "Run8_R8_T4",
        "elapsed_seconds": round(elapsed, 4),
        "timings_seconds": {
            "pure_pulse_factorization": round(t_fac, 4),
            "part1_shat_squier_walk": round(t_p1, 4),
            "part2a_semiprime_mod12": round(t_p2a, 4),
            "part2b_migration_gauge_2d_rsc": round(t_p2b, 4),
            "part3_r7_guard_t5_sweep": round(t_p3, 4),
        },
        "native_operator_receipts": receipts_dict,
        "part1_shat_squier_cone_and_walk": part1,
        "part2a_complex_semiprime_witness_mod12": part2a,
        "part2b_full_14x14_migration_and_2d_rsc": part2b,
        "part3_r7_guard_t5_sweep": part3,
        "self_audit_nff_law_2_2b": {},
        "all_checks_ok": False,
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Run AST + regex self-audit AFTER writing receipt_r8_t4.json, then embed & re-audit!
    audit_res = self_audit_owned_files(lab_dir)
    receipt["self_audit_nff_law_2_2b"] = audit_res
    receipt["all_checks_ok"] = bool(all_ok and audit_res["audit_passed"])
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    final_audit = self_audit_owned_files(lab_dir)
    assert final_audit["audit_passed"] and final_audit["total_forbidden_hits"] == 0, final_audit
    assert receipt["all_checks_ok"], "all_checks_ok must be True"

    print(
        f"[R8-T4] DONE in {elapsed:.3f}s | all_checks_ok={receipt['all_checks_ok']} "
        f"| audit_passed={final_audit['audit_passed']} | hits={final_audit['total_forbidden_hits']} "
        f"| files_scanned={final_audit['files_scanned']}"
    )


if __name__ == "__main__":
    main()
