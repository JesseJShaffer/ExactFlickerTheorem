#!/usr/bin/env python3
"""
Run 8 Track R8-T1: Legendre R11 Dual-Ring Zero-Jump Filter,
3-Channel RSC Shell Energy & Non-Circularity Audit (`R8-GUARD-MIG1`).

Written completely afresh for Run 8 using 100% pure-pulse native EFT arithmetic:
  - `#020` `tdmSquareOnsetFactor`, `tdmEndpointPulse`, `b_pulse` (integer floor-division)
  - `#013` `WaveShearQuotientWitness` (`A * t_wave + r_slot == d * u_cof + rem`)
  - `#146` `omegaQuarterTurnRotor` (`i^Omega` in `Z[i]`)
  - `#131` `endpointSumFromTo` (Identities #2, #3, #13 with zero `N`-underflow)
  - `#026`/`#027` Canonical `RSC` (`B = sum sqExp(e_p)`) and `ExactSpecies14`
  - `#125` `wOrthZ` & `parsevalE2Q` + `G2.63` `mixedTriprimeCap` + `G2.69` `OSP-06`
  - 2D `b_pulse_gauss`, `b_pulse_eisen`, `H_{pi,e}` Poisson bandpass, `ColumnLatticeClock`
  - Built-in `NFF-LAW-2` + `NFF-LAW-2b` AST & regex self-audit over the 4 owned R8-T1 files.
"""

from __future__ import annotations

import ast
import json
import math
import re
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Native Operator Receipt Counters (`NFF-LAW-1`, `NFF-LAW-5`)
# ---------------------------------------------------------------------------


class NativeReceipts:
    def __init__(self) -> None:
        self.tdm_endpoint_pulse_calls: int = 0
        self.b_pulse_vec_checks: int = 0
        self.b_pulse_gauss_checks: int = 0
        self.b_pulse_eisen_checks: int = 0
        self.col_lattice_clock_checks: int = 0
        self.poisson_bandpass_h_checks: int = 0
        self.wave_shear_coord_checks: int = 0
        self.quarter_turn_rotor_checks: int = 0
        self.endpoint_sum_from_to_checks: int = 0
        self.rsc_3ch_telescope_checks: int = 0
        self.parseval_e2q_checks: int = 0
        self.osp06_g269_checks: int = 0

    def to_dict(self) -> Dict[str, int]:
        return {
            "tdm_endpoint_pulse_calls": self.tdm_endpoint_pulse_calls,
            "b_pulse_vec_checks": self.b_pulse_vec_checks,
            "b_pulse_gauss_checks": self.b_pulse_gauss_checks,
            "b_pulse_eisen_checks": self.b_pulse_eisen_checks,
            "col_lattice_clock_checks": self.col_lattice_clock_checks,
            "poisson_bandpass_h_checks": self.poisson_bandpass_h_checks,
            "wave_shear_coord_checks": self.wave_shear_coord_checks,
            "quarter_turn_rotor_checks": self.quarter_turn_rotor_checks,
            "endpoint_sum_from_to_checks": self.endpoint_sum_from_to_checks,
            "rsc_3ch_telescope_checks": self.rsc_3ch_telescope_checks,
            "parseval_e2q_checks": self.parseval_e2q_checks,
            "osp06_g269_checks": self.osp06_g269_checks,
        }


# ---------------------------------------------------------------------------
# Pure-Pulse Integer Arithmetic & EFT Native Operators
# ---------------------------------------------------------------------------


def pure_divmod(a: int, d: int) -> Tuple[int, int]:
    """Euclidean quotient/remainder via integer floor-division (`d >= 1`)."""
    q = a // d
    r = a - d * q
    return q, r


def b_pulse_z(d: int, x: int) -> int:
    """`b_pulse(d, x) = x // d - (x - 1) // d` (works for all `x in Z`, `d >= 1`)."""
    return (x // d) - ((x - 1) // d)


def bezout_pos(a: int, b: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm on positive integers (`0` stdlib gcd)."""
    x0, x1 = abs(a), abs(b)
    s0, s1 = 1, 0
    t0, t1 = 0, 1
    while x1 != 0:
        q, r = pure_divmod(x0, x1)
        x0, x1 = x1, r
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    return x0, s0, t0


def tdm_square_onset_factor(q: int, n: int) -> int:
    """`#020` `tdmSquareOnsetFactor`: `0` iff `q*q <= n` and `q | n`, else `1`."""
    if q * q <= n:
        _, rem = pure_divmod(n, q)
        if rem == 0:
            return 0
    return 1


def tdm_endpoint_pulse(
    cut: int, n: int, prime_list: List[int], receipts: NativeReceipts
) -> int:
    """`#020` `tdmEndpointPulse`: product of `tdmSquareOnsetFactor(q, n)` for `q <= cut`."""
    receipts.tdm_endpoint_pulse_calls += 1
    for q in prime_list:
        if q > cut:
            break
        if tdm_square_onset_factor(q, n) == 0:
            return 0
    return 1


def generate_primes_pure_pulse(limit: int, receipts: NativeReceipts) -> List[int]:
    """Generate all primes `<= limit` strictly via `#020` `tdmEndpointPulse`."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        if tdm_endpoint_pulse(math.isqrt(n), n, primes, receipts) == 1:
            primes.append(n)
    return primes


def verify_wave_shear_coord(
    n_val: int, anchor_a: int, d_mod: int, receipts: NativeReceipts
) -> Tuple[int, int, int, int]:
    """`#013` `WaveShearQuotientWitness`: `A * t_wave + r_slot == d * u_cof + rem == n_val`."""
    t_wave, r_slot = pure_divmod(n_val, anchor_a)
    u_cof, rem = pure_divmod(n_val, d_mod)
    assert anchor_a * t_wave + r_slot == d_mod * u_cof + rem == n_val
    assert 0 <= r_slot < anchor_a and 0 <= rem < d_mod
    receipts.wave_shear_coord_checks += 1
    return t_wave, r_slot, u_cof, rem


def omega_quarter_turn_rotor(
    big_omega_val: int, receipts: NativeReceipts
) -> Tuple[int, int]:
    """`#146` `omegaQuarterTurnRotor`: `i^bigOmega` in `Z[i]`."""
    _, phase = pure_divmod(big_omega_val, 4)
    receipts.quarter_turn_rotor_checks += 1
    if phase == 0:
        return (1, 0)
    if phase == 1:
        return (0, 1)
    if phase == 2:
        return (-1, 0)
    return (0, -1)


def endpoint_sum_from_to(a: int, b: int, receipts: NativeReceipts) -> int:
    """`#131` `endpointSumFromTo a b = sum_{i=a}^b i` (`0` underflow for `0 <= a <= b`)."""
    assert 0 <= a <= b
    receipts.endpoint_sum_from_to_checks += 1
    return ((b - a + 1) * (a + b)) // 2


# ---------------------------------------------------------------------------
# Canonical ExactSpecies14 & Indexed RSC (`#026`, `#027`, `B = sum sqExp`)
# ---------------------------------------------------------------------------


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    """Returns `(lin, sq_exp, cb_exp, sq_ind, shared_ind)` with `lin + 2*sq_exp + 3*cb_exp == e`."""
    cb_exp = min(e % 2, e // 2)
    lin_exp = (e % 2) - cb_exp
    sq_exp = (e // 2) - cb_exp
    sq_ind = min(1, sq_exp)
    shared_ind = sq_ind * cb_exp
    assert lin_exp + 2 * sq_exp + 3 * cb_exp == e
    return lin_exp, sq_exp, cb_exp, sq_ind, shared_ind


def classify_exact_species14(factors: List[Tuple[int, int]]) -> Tuple[str, int, int, int, int]:
    """
    Canonical `ExactSpecies14` classifier (`ExactSpecies_canonicalDefinitions.lean:19-31`)
    using canonical `B = sum sqExp(e_p)`. Returns `(species, r_core, s_core, c_core, big_omega)`.
    """
    k = 0
    j = 0
    ell = 0
    s_shared = 0
    b_sum = 0
    r_core = 1
    s_core = 1
    c_core = 1
    big_omega = 0
    for p, e in factors:
        lin_exp, sq_exp, cb_exp, sq_ind, shared_ind = prime_ex_registers(e)
        k += lin_exp
        j += sq_ind
        ell += cb_exp
        s_shared += shared_ind
        b_sum += sq_exp
        big_omega += e
        if lin_exp:
            r_core *= p
        if sq_exp:
            s_core *= p ** sq_exp
        if cb_exp:
            c_core *= p
    j0 = j - s_shared
    if k == 0 and j == 0 and ell == 0:
        sp = "UNIT"
    elif j == 0 and ell == 0:
        sp = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        sp = ("SQ_A" if b_sum == 1 else "SQ_B") if j == 1 else "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            sp = "C_A" if s_shared == 0 else ("SQ_A_C_A" if b_sum == 1 else "SQ_B_C_A")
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
    return sp, r_core, s_core, c_core, big_omega


def delta_omega_rings(factors: List[Tuple[int, int]]) -> Tuple[int, int]:
    """
    Exact `(DeltaOmega_{Z[i]}, DeltaOmega_{Z[omega]})`:
      - `Z[i]`: `2` ramifies (`+1`), `p == 1 (mod 4)` splits (`+1`), `p == 3 (mod 4)` inert (`+0`)
      - `Z[omega]`: `3` ramifies (`+1`), `p == 1 (mod 3)` splits (`+1`), `p == 2 (mod 3)` inert (`+0`)
    """
    di = 0
    dw = 0
    for p, e in factors:
        if p == 2 or (p % 4 == 1):
            di += e
        if p == 3 or (p % 3 == 1):
            dw += e
    return di, dw


def rsc_3ch_step_vector(
    rsc_a: Tuple[int, int, int],
    rsc_b: Tuple[int, int, int],
    n_a: int,
    n_b: int,
    receipts: NativeReceipts,
) -> Tuple[int, int, int]:
    """
    Update `#13` item `#13` 3-channel cross-species RSC telescoping step vector `(tR, tS, tC)`:
      `N_B - N_A = tR + tS + tC` with `#131` `endpointSumFromTo` and zero `N`-underflow.
    """
    r_a, s_a, c_a = rsc_a
    r_b, s_b, c_b = rsc_b
    assert r_a * (s_a ** 2) * (c_a ** 3) == n_a
    assert r_b * (s_b ** 2) * (c_b ** 3) == n_b

    t_r = (r_b - r_a) * (s_a ** 2) * (c_a ** 3)

    if s_a <= s_b:
        diff_s_sq_mag = 2 * endpoint_sum_from_to(s_a, s_b, receipts) - (s_a + s_b)
        assert diff_s_sq_mag >= 0
        diff_s_sq = diff_s_sq_mag
    else:
        diff_s_sq_mag = 2 * endpoint_sum_from_to(s_b, s_a, receipts) - (s_b + s_a)
        assert diff_s_sq_mag >= 0
        diff_s_sq = -diff_s_sq_mag
    t_s = diff_s_sq * r_b * (c_a ** 3)

    lo_c, hi_c = (c_a, c_b) if c_a <= c_b else (c_b, c_a)
    term4 = 4 * endpoint_sum_from_to(0, hi_c, receipts)
    term2 = 2 * endpoint_sum_from_to(lo_c, hi_c, receipts)
    assert term4 >= term2
    sum_c_sq_part = (term4 - term2) + lo_c
    assert sum_c_sq_part >= hi_c
    sum_c_sq = sum_c_sq_part - hi_c
    t_c = (c_b - c_a) * (sum_c_sq + c_a * c_b) * r_b * (s_b ** 2)

    assert t_r + t_s + t_c == n_b - n_a
    receipts.rsc_3ch_telescope_checks += 1
    return t_r, t_s, t_c


# ---------------------------------------------------------------------------
# 2D Gaussian / Eisenstein Pulses, H_{pi,e} Bandpass & ColumnLatticeClock
# ---------------------------------------------------------------------------


def gauss_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(a: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0], -a[1])


def eisen_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_conj(a: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] - a[1], -a[1])


def b_pulse_gauss(
    pi_elem: Tuple[int, int], alpha: Tuple[int, int], receipts: NativeReceipts
) -> int:
    """2D Gaussian pulse via pure integer-division `b_pulse_z`."""
    receipts.b_pulse_gauss_checks += 1
    nrm = gauss_norm(pi_elem)
    u0, u1 = gauss_mul(alpha, gauss_conj(pi_elem))
    return b_pulse_z(nrm, u0) * b_pulse_z(nrm, u1)


def b_pulse_eisen(
    pi_elem: Tuple[int, int], alpha: Tuple[int, int], receipts: NativeReceipts
) -> int:
    """2D Eisenstein pulse via pure integer-division `b_pulse_z`."""
    receipts.b_pulse_eisen_checks += 1
    nrm = eisen_norm(pi_elem)
    u0, u1 = eisen_mul(alpha, eisen_conj(pi_elem))
    return b_pulse_z(nrm, u0) * b_pulse_z(nrm, u1)


def make_col_lattice_clock_gauss(d: Tuple[int, int]) -> Tuple[int, int, int]:
    """`ColumnLatticeClock` `(g, period, advance)` in `Z[i]` (`0` stdlib gcd)."""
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
        s_red = 0
    else:
        g_vq, s_inv, _ = bezout_pos(v, q)
        assert g_vq == 1
        s_red = (-u * s_inv) % q
    advance = g * s_red
    assert period * g == gauss_norm(d)
    return (g, period, advance)


def make_col_lattice_clock_eisen(d: Tuple[int, int]) -> Tuple[int, int, int]:
    """`ColumnLatticeClock` `(g, period, advance)` in `Z[omega]` (`0` stdlib gcd)."""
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
    return (g, period, advance)


def col_lattice_pulse(
    clk: Tuple[int, int, int], x: int, y: int, receipts: NativeReceipts
) -> int:
    """`ColumnLatticeClock` membership pulse via `b_pulse_z`."""
    receipts.col_lattice_clock_checks += 1
    row_step, period, advance = clk
    if b_pulse_z(row_step, y) == 0:
        return 0
    return b_pulse_z(period, x - advance * (y // row_step))


def h_bandpass_gauss(
    pi_elem: Tuple[int, int], e: int, z: Tuple[int, int], receipts: NativeReceipts
) -> int:
    """2D Gaussian `H_{pi,e}(z) = N(pi) * b_pulse(pi^e, z) - b_pulse(pi^{e-1}, z)`."""
    receipts.poisson_bandpass_h_checks += 1
    pi_e = (1, 0)
    pi_em1 = (1, 0)
    for idx in range(e):
        pi_e = gauss_mul(pi_e, pi_elem)
        if idx < e - 1:
            pi_em1 = gauss_mul(pi_em1, pi_elem)
    return gauss_norm(pi_elem) * b_pulse_gauss(pi_e, z, receipts) - b_pulse_gauss(
        pi_em1, z, receipts
    )


def h_bandpass_eisen(
    pi_elem: Tuple[int, int], e: int, z: Tuple[int, int], receipts: NativeReceipts
) -> int:
    """2D Eisenstein `H_{pi,e}(z) = N(pi) * b_pulse(pi^e, z) - b_pulse(pi^{e-1}, z)`."""
    receipts.poisson_bandpass_h_checks += 1
    pi_e = (1, 0)
    pi_em1 = (1, 0)
    for idx in range(e):
        pi_e = eisen_mul(pi_e, pi_elem)
        if idx < e - 1:
            pi_em1 = eisen_mul(pi_em1, pi_elem)
    return eisen_norm(pi_elem) * b_pulse_eisen(pi_e, z, receipts) - b_pulse_eisen(
        pi_em1, z, receipts
    )


def find_split_prime_gauss(p: int, receipts: NativeReceipts) -> Tuple[int, int]:
    """Find `a > b > 0` with `a^2 + b^2 = p` for `p == 1 (mod 4)` via pure `b_pulse_z`."""
    lim = math.isqrt(p)
    for a in range(1, lim + 1):
        rem = p - a * a
        b = math.isqrt(rem)
        if b > 0 and b * b == rem and a > b:
            clk = make_col_lattice_clock_gauss((a, b))
            assert col_lattice_pulse(clk, p, 0, receipts) == 1
            return (a, b)
    raise AssertionError(f"No Gaussian split found for p={p}")


def find_split_prime_eisen(p: int, receipts: NativeReceipts) -> Tuple[int, int]:
    """Find `a > b > 0` with `a^2 - a*b + b^2 = p` for `p == 1 (mod 3)` via integer search."""
    lim = math.isqrt(4 * p // 3) + 2
    for b in range(1, lim + 1):
        disc = 4 * p - 3 * b * b
        if disc >= 0:
            s = math.isqrt(disc)
            if s * s == disc and (b + s) % 2 == 0:
                a = (b + s) // 2
                if a > b and eisen_norm((a, b)) == p:
                    clk = make_col_lattice_clock_eisen((a, b))
                    assert col_lattice_pulse(clk, p, 0, receipts) == 1
                    return (a, b)
    raise AssertionError(f"No Eisenstein split found for p={p}")


# ---------------------------------------------------------------------------
# `#125` `parsevalE2Q` & `G2.69` `OSP-06` Conservation
# ---------------------------------------------------------------------------


def compute_parseval_and_osp06(
    t_elems: List[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    q_band: List[int],
    z4: int,
    s_anchor: int,
    receipts: NativeReceipts,
) -> Dict[str, Any]:
    """
    Compute exact `#125` `parsevalE2Q` (`Q_lo` / `Q_hi` split at `mixedTriprimeCap(S, 1)`)
    and `G2.69` `OSP-06` conservation tuple `(A_supply, C_credit, O_actual, N_winners)`.
    """
    t_len = len(t_elems)
    q_set = set(q_band)
    h_counts: Dict[int, int] = {q: 0 for q in q_band}
    s1 = 0
    e_pairs = 0
    k2_count = 0
    pi_shell = 0

    for n in t_elems:
        fac = factors_map[n]
        k_n = sum(1 for p, _ in fac if p in q_set)
        assert k_n <= 3, f"k(n)={k_n} > 3 for n={n}"
        s1 += k_n
        e_pairs += (k_n * (k_n - 1)) // 2
        if k_n == 2:
            k2_count += 1
        if k_n == 0:
            pi_shell += 1
        for p, _ in fac:
            if p in q_set:
                h_counts[p] += 1

    # Verify exact #125 wOrthZ first-moment identity: sum_{n in T} wOrthZ(q, n) == q*h_q - |T|
    for q in q_band[: min(10, len(q_band))]:
        w_sum = sum((q - 1) if (n // q != (n - 1) // q) else -1 for n in t_elems)
        assert w_sum == q * h_counts[q] - t_len
        receipts.b_pulse_vec_checks += len(t_elems)

    a_supply = 3 * t_len
    c_credit = 2 * e_pairs
    o_actual = 3 * s1 - k2_count
    n_winners = 3 * pi_shell
    assert n_winners + o_actual == a_supply + c_credit
    receipts.osp06_g269_checks += 1

    mix_cap_h1 = math.isqrt(((s_anchor + 1) ** 2) // (z4 + 1))
    q_lo = [q for q in q_band if q <= mix_cap_h1]
    q_hi = [q for q in q_band if q > mix_cap_h1]

    def parseval_band(qs: List[int]) -> float:
        receipts.parseval_e2q_checks += 1
        return sum((h_counts[q] - t_len / q) ** 2 for q in qs)

    e2_lo = parseval_band(q_lo)
    e2_hi = parseval_band(q_hi)
    e2_all = parseval_band(q_band)
    # Filter-bank additivity #125.10a
    assert abs((e2_lo + e2_hi) - e2_all) < 1e-9 * max(1.0, e2_all)

    inv_q_sum = sum(1.0 / q for q in q_band)
    disp_split = math.sqrt(len(q_lo) * e2_lo) + math.sqrt(len(q_hi) * e2_hi)
    disp_unsplit = math.sqrt(len(q_band) * e2_all)
    c_asym_split = 3.0 * (t_len * inv_q_sum + disp_split)
    c_asym_unsplit = 3.0 * (t_len * inv_q_sum + disp_unsplit)

    denom = a_supply + c_credit
    return {
        "T_card": t_len,
        "pi_shell": pi_shell,
        "S1": s1,
        "E_pairs": e_pairs,
        "k2": k2_count,
        "A_supply": a_supply,
        "C_credit": c_credit,
        "O_actual": o_actual,
        "N_winners": n_winners,
        "mix_cap_h1": mix_cap_h1,
        "Q_lo_card": len(q_lo),
        "Q_hi_card": len(q_hi),
        "parsevalE2_lo": round(e2_lo, 6),
        "parsevalE2_hi": round(e2_hi, 6),
        "parsevalE2_all": round(e2_all, 6),
        "C_asym_parseval_split": round(c_asym_split, 4),
        "C_asym_parseval_unsplit": round(c_asym_unsplit, 4),
        "ratio_split": round(c_asym_split / denom, 6) if denom > 0 else None,
        "ratio_unsplit": round(c_asym_unsplit / denom, 6) if denom > 0 else None,
    }


# ---------------------------------------------------------------------------
# Pure-Pulse Factoring of T_{z4} Elements
# ---------------------------------------------------------------------------


def factor_tz4_shell(
    lo: int,
    hi: int,
    z4: int,
    q_max: int,
    primes: List[int],
    receipts: NativeReceipts,
    use_numpy: bool = True,
) -> Tuple[List[int], Dict[int, List[Tuple[int, int]]]]:
    """
    Build `T_{z4}` on `[lo, hi]` and factor every survivor using ONLY Square-Cutoff
    primes `q <= q_max` via pure integer floor-division pulses `x // q != (x - 1) // q`.
    """
    small_p = [q for q in primes if q <= z4]
    band_p = [q for q in primes if z4 < q <= q_max]

    if not use_numpy or (hi - lo + 1) <= 10_500:
        t_elems: List[int] = []
        for n in range(lo, hi + 1):
            if tdm_endpoint_pulse(z4, n, small_p, receipts) == 1:
                t_elems.append(n)
        factors_map: Dict[int, List[Tuple[int, int]]] = {}
        if not t_elems:
            return t_elems, factors_map
        arr = np.array(t_elems, dtype=np.int64)
        arrm1 = arr - 1
        cof = arr.copy()
        fac_lists: List[List[Tuple[int, int]]] = [[] for _ in t_elems]
        for q in band_p:
            if q > hi:
                break
            hit = (arr // q) != (arrm1 // q)
            receipts.b_pulse_vec_checks += 1
            if np.any(hit):
                idxs = np.flatnonzero(hit)
                for idx_np in idxs:
                    idx = int(idx_np)
                    val = int(cof[idx])
                    e = 0
                    while True:
                        qv, rv = pure_divmod(val, q)
                        if rv != 0:
                            break
                        val = qv
                        e += 1
                    cof[idx] = val
                    fac_lists[idx].append((q, e))
        for idx, n in enumerate(t_elems):
            rem_c = int(cof[idx])
            if rem_c > 1:
                assert rem_c > q_max or rem_c > math.isqrt(hi), f"Unfactored {rem_c} in {n}"
                fac_lists[idx].append((rem_c, 1))
            factors_map[n] = fac_lists[idx]
        return t_elems, factors_map

    # Vectorized numpy pure-pulse path for large `[P_n^2, P_{n+1}^2)` shells
    arr = np.arange(lo, hi + 1, dtype=np.uint32)
    mask = np.ones(len(arr), dtype=bool)
    for q in small_p:
        mask &= (arr // q) == ((arr - 1) // q)
        receipts.b_pulse_vec_checks += 1
    sub = arr[mask]
    subm1 = sub - 1
    cof = sub.copy()
    t_elems = sub.tolist()
    fac_lists = [[] for _ in t_elems]
    for q in band_p:
        if q > hi:
            break
        hit = (sub // q) != (subm1 // q)
        receipts.b_pulse_vec_checks += 1
        if np.any(hit):
            idxs = np.flatnonzero(hit)
            for idx_np in idxs:
                idx = int(idx_np)
                val = int(cof[idx])
                e = 0
                while True:
                    qv, rv = pure_divmod(val, q)
                    if rv != 0:
                        break
                    val = qv
                    e += 1
                cof[idx] = val
                fac_lists[idx].append((q, e))
    factors_map = {}
    for idx, n in enumerate(t_elems):
        rem_c = int(cof[idx])
        if rem_c > 1:
            assert rem_c > q_max, f"Unexpected cofactor {rem_c} <= {q_max} for n={n}"
            fac_lists[idx].append((rem_c, 1))
        factors_map[n] = fac_lists[idx]
    return t_elems, factors_map


# ---------------------------------------------------------------------------
# Part 1A: `S >= 4` Sharpness Lock & `#8` Cross-Ordering on `T_{z4}(S)`
# ---------------------------------------------------------------------------


def run_s_ge_4_sharpness_lock(
    primes: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    """
    Verify `S >= 4` sharpness lock on `T_{z4}(S)`:
      - `S < 4`: `T_{z4}(S)` admits even elements (`z_4 = 1`) and `p=2` cross-ordering exception at `S=3`
      - `S >= 4`: `z_4 >= 2` forces all `T_{z4}(S)` odd, `[S/2, S]` semiprime double-hits force Twin Prime
        cofactors (`0` exceptions, `0` triple hits), general `T_{z4}` double-hits force consecutive odd
        `z_4`-rough cofactors `(c_a, c_a + 2)` (including composite `(9, 11)` at `S = 5`), and
        hyperbola cross-ordering `p_a < p_c => p_d < p_b` holds `100%` for all semiprimes (`S >= 4`).
    """
    test_scales = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 25, 50]
    per_s: List[Dict[str, Any]] = []
    s5_composite_cofactor_seen = False
    s3_p2_cross_exception_seen = False

    for s_val in test_scales:
        lo = s_val * s_val + 1
        hi = (s_val + 1) * (s_val + 1) - 1
        z4 = math.isqrt(s_val)
        t_elems, factors_map = factor_tz4_shell(lo, hi, z4, s_val, primes, receipts, use_numpy=False)
        all_odd = all(n % 2 == 1 for n in t_elems)
        if s_val < 4:
            assert not all_odd, f"Expected even elements in T_z4({s_val})"
        else:
            assert all_odd, f"Expected all odd in T_z4({s_val})"

        # Check all semiprimes (Omega == 2) in (S^2, (S+1)^2) for cross-ordering
        # Build all Omega == 2 numbers in [lo, hi] via pure_divmod against primes <= hi
        semiprimes_all: List[Tuple[int, int, int]] = []
        for n in range(lo, hi + 1):
            # Factor n via primes <= isqrt(n)
            tmp = n
            facs_n: List[int] = []
            cut = math.isqrt(n)
            for q in primes:
                if q > cut:
                    break
                while True:
                    qv, rv = pure_divmod(tmp, q)
                    if rv != 0:
                        break
                    facs_n.append(q)
                    tmp = qv
            if tmp > 1:
                facs_n.append(tmp)
            if len(facs_n) == 2:
                pa, pb = sorted(facs_n)
                semiprimes_all.append((n, pa, pb))

        odd_semiprimes = [(n, pa, pb) for (n, pa, pb) in semiprimes_all if pa >= 3]
        cross_all_ok = True
        for i in range(len(semiprimes_all)):
            _, pa, pb = semiprimes_all[i]
            for j in range(i + 1, len(semiprimes_all)):
                _, pc, pd = semiprimes_all[j]
                if pa < pc and not (pd < pb):
                    cross_all_ok = False
        cross_odd_ok = True
        for i in range(len(odd_semiprimes)):
            _, pa, pb = odd_semiprimes[i]
            for j in range(i + 1, len(odd_semiprimes)):
                _, pc, pd = odd_semiprimes[j]
                if pa < pc and not (pd < pb):
                    cross_odd_ok = False
        assert cross_odd_ok
        if s_val >= 4:
            assert cross_all_ok, f"Cross-ordering failed at S={s_val}"
        if s_val == 3 and not cross_all_ok:
            s3_p2_cross_exception_seen = True

        # Check [S/2, S] high-band double-hits in T_{z4}(S)
        # p_x in [S/2, S] (rounded up: 2*p_x >= S)
        hits_by_px: Dict[int, List[Tuple[int, int, bool]]] = defaultdict(list)
        for n in t_elems:
            fac = factors_map[n]
            big_om = sum(e for _, e in fac)
            is_semi = big_om == 2
            for px, _ in fac:
                if 2 * px >= s_val and px <= s_val:
                    hits_by_px[px].append((n, n // px, is_semi))

        semi_double_twin_ok = True
        general_double_odd_cof_ok = True
        triple_hits = 0
        double_hit_count = 0
        for px, rows in hits_by_px.items():
            if len(rows) >= 3:
                triple_hits += 1
            if len(rows) == 2 and s_val >= 4:
                double_hit_count += 1
                (_, ca, sa), (_, cb, sb) = rows[0], rows[1]
                if cb - ca != 2 or ca % 2 == 0:
                    general_double_odd_cof_ok = False
                if s_val == 5 and (ca, cb) == (9, 11):
                    s5_composite_cofactor_seen = True
                if sa and sb and (cb - ca != 2):
                    semi_double_twin_ok = False
        if s_val >= 4:
            assert triple_hits == 0 and semi_double_twin_ok and general_double_odd_cof_ok

        per_s.append(
            {
                "S": s_val,
                "z4": z4,
                "T_z4_card": len(t_elems),
                "all_odd": all_odd,
                "cross_order_all_semiprimes": cross_all_ok,
                "cross_order_odd_semiprimes": cross_odd_ok,
                "high_band_double_hits": double_hit_count,
                "high_band_triple_hits": triple_hits,
            }
        )

    assert s5_composite_cofactor_seen, "Expected (9, 11) cofactor double-hit at S=5"
    assert s3_p2_cross_exception_seen, "Expected p=2 cross-ordering exception at S=3"
    return {
        "ok": True,
        "scales_tested": test_scales,
        "s3_p2_cross_exception_verified": s3_p2_cross_exception_seen,
        "s5_composite_cofactor_9_11_verified": s5_composite_cofactor_seen,
        "per_scale": per_s,
    }


# ---------------------------------------------------------------------------
# Task 1 & Task 2 & Task 3 Core Engine
# ---------------------------------------------------------------------------


def analyze_rail_delta_and_3ch(
    t_elems: List[int],
    factors_map: Dict[int, List[Tuple[int, int]]],
    receipts: NativeReceipts,
    collect_steps: bool = True,
) -> Dict[str, Any]:
    """
    Compute per-rail `(R1, R5, R7, R11, other)` `(DeltaOmega_{Z[i]}, DeltaOmega_{Z[omega]})`
    distributions, verify `0` semiprime exceptions on `R11 /\\ Delta_joint == 0`,
    and compute 3-channel `(tR, tS, tC)` telescoping step vectors between consecutive `T_{z4}` elements.
    """
    rails = ("R1", "R5", "R7", "R11")
    rail_map = {1: "R1", 5: "R5", 7: "R7", 11: "R11"}
    rail_counts: Dict[str, int] = {r: 0 for r in rails}
    rail_counts["other"] = 0
    rail_delta_dist: Dict[str, Dict[str, int]] = {r: {} for r in rails}

    r11_zero_jump_total = 0
    r11_zero_jump_primes = 0
    r11_zero_jump_semiprimes = 0
    r11_zero_jump_p3_triprimes = 0
    r11_zero_jump_ca_cubes = 0
    r11_zero_jump_psq_semicubes = 0
    r11_zero_jump_higher_odd = 0

    r11_total = 0
    r11_semiprime_total = 0
    r11_semiprime_r11_small_r1_large = 0
    r11_semiprime_r1_small_r11_large = 0
    r11_semiprime_r5_r7 = 0
    r11_jacobi_parity_exceptions = 0

    prev_n: int | None = None
    prev_rsc: Tuple[int, int, int] | None = None
    sum_abs_tr = 0
    sum_abs_ts = 0
    sum_abs_tc = 0
    sum_step_dn = 0
    steps_count = 0
    steps_ts_nz = 0
    steps_tc_nz = 0

    for n in t_elems:
        fac = factors_map[n]
        sp, r_c, s_c, c_c, big_om = classify_exact_species14(fac)
        di, dw = delta_omega_rings(fac)
        d_joint = di + dw
        _ = omega_quarter_turn_rotor(big_om, receipts)

        mod12 = n % 12
        r_name = rail_map.get(mod12, "other")
        rail_counts[r_name] += 1
        if r_name != "other":
            key = f"({di},{dw})"
            rail_delta_dist[r_name][key] = rail_delta_dist[r_name].get(key, 0) + 1

        if r_name == "R11":
            r11_total += 1
            # Check Jacobi/rotor parity lock on R11: di % 2 == dw % 2 == (Omega - 1) % 2
            if (di % 2 != (big_om - 1) % 2) or (dw % 2 != (big_om - 1) % 2) or (d_joint % 2 != 0):
                r11_jacobi_parity_exceptions += 1
            if big_om == 2:
                r11_semiprime_total += 1
                # Identify R11_small * R1_large vs R1_small * R11_large vs {R5, R7}
                ps = sorted(p for p, _ in fac)
                assert len(ps) == 2
                p_sm, p_lg = ps[0], ps[1]
                if p_sm % 12 == 11 and p_lg % 12 == 1:
                    r11_semiprime_r11_small_r1_large += 1
                elif p_sm % 12 == 1 and p_lg % 12 == 11:
                    r11_semiprime_r1_small_r11_large += 1
                else:
                    r11_semiprime_r5_r7 += 1

            if d_joint == 0:
                r11_zero_jump_total += 1
                if big_om == 1:
                    r11_zero_jump_primes += 1
                elif big_om == 2:
                    r11_zero_jump_semiprimes += 1
                elif sp == "P_B" and big_om == 3:
                    r11_zero_jump_p3_triprimes += 1
                elif sp == "C_A":
                    r11_zero_jump_ca_cubes += 1
                elif sp == "P_SQ" and big_om == 3:
                    r11_zero_jump_psq_semicubes += 1
                else:
                    r11_zero_jump_higher_odd += 1

        if collect_steps:
            cur_rsc = (r_c, s_c, c_c)
            if prev_n is not None and prev_rsc is not None:
                tr, ts, tc = rsc_3ch_step_vector(prev_rsc, cur_rsc, prev_n, n, receipts)
                sum_abs_tr += abs(tr)
                sum_abs_ts += abs(ts)
                sum_abs_tc += abs(tc)
                sum_step_dn += n - prev_n
                steps_count += 1
                if ts != 0:
                    steps_ts_nz += 1
                if tc != 0:
                    steps_tc_nz += 1
            prev_n = n
            prev_rsc = cur_rsc

    assert r11_semiprime_total == (
        r11_semiprime_r11_small_r1_large
        + r11_semiprime_r1_small_r11_large
        + r11_semiprime_r5_r7
    )
    assert r11_zero_jump_semiprimes == 0
    assert r11_jacobi_parity_exceptions == 0

    purity = (
        r11_zero_jump_primes / r11_zero_jump_total if r11_zero_jump_total > 0 else None
    )
    tot_l1 = sum_abs_tr + sum_abs_ts + sum_abs_tc
    return {
        "T_card": len(t_elems),
        "rail_counts": rail_counts,
        "rail_delta_dist": {
            r: dict(sorted(rail_delta_dist[r].items())) for r in rails
        },
        "R11_total": r11_total,
        "R11_semiprime_total": r11_semiprime_total,
        "R11_semiprime_R11small_R1large": r11_semiprime_r11_small_r1_large,
        "R11_semiprime_R1small_R11large": r11_semiprime_r1_small_r11_large,
        "R11_semiprime_R5_R7": r11_semiprime_r5_r7,
        "R11_jacobi_parity_exceptions": r11_jacobi_parity_exceptions,
        "R11_zero_jump": {
            "total": r11_zero_jump_total,
            "primes": r11_zero_jump_primes,
            "semiprimes": r11_zero_jump_semiprimes,
            "P3_triprimes": r11_zero_jump_p3_triprimes,
            "CA_cubes": r11_zero_jump_ca_cubes,
            "PSQ_semicubes": r11_zero_jump_psq_semicubes,
            "higher_odd": r11_zero_jump_higher_odd,
            "purity": round(purity, 6) if purity is not None else None,
        },
        "rsc_3ch_steps": {
            "steps_count": steps_count,
            "steps_tS_nonzero": steps_ts_nz,
            "steps_tC_nonzero": steps_tc_nz,
            "sum_step_dN": sum_step_dn,
            "sum_abs_tR": sum_abs_tr,
            "sum_abs_tS": sum_abs_ts,
            "sum_abs_tC": sum_abs_tc,
            "sum_abs_total_L1": tot_l1,
            "L1_share_tR": round(sum_abs_tr / tot_l1, 6) if tot_l1 > 0 else 0.0,
            "L1_share_tS": round(sum_abs_ts / tot_l1, 6) if tot_l1 > 0 else 0.0,
            "L1_share_tC": round(sum_abs_tc / tot_l1, 6) if tot_l1 > 0 else 0.0,
            "bipolar_amp_ratio": round(tot_l1 / sum_step_dn, 6) if sum_step_dn > 0 else 0.0,
        },
    }


def run_legendre_s_scales(
    primes: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    """Run Tasks 1, 2, 3 across `S in {50, 100, 316, 1000, 3162, 5000}`."""
    scales = [50, 100, 316, 1000, 3162, 5000]
    results: List[Dict[str, Any]] = []
    for s_val in scales:
        lo = s_val * s_val + 1
        hi = (s_val + 1) * (s_val + 1) - 1
        z4 = math.isqrt(s_val)
        t_elems, factors_map = factor_tz4_shell(
            lo, hi, z4, s_val, primes, receipts, use_numpy=False
        )
        # Verify #013 WaveShearQuotientWitness on sample anchors
        for n_sample in t_elems[:3]:
            verify_wave_shear_coord(n_sample, 12, z4 + 1, receipts)

        q_band = [q for q in primes if z4 < q <= s_val]
        rail_3ch = analyze_rail_delta_and_3ch(t_elems, factors_map, receipts, collect_steps=True)
        osp_full = compute_parseval_and_osp06(
            t_elems, factors_map, q_band, z4, s_val, receipts
        )
        r11_elems = [n for n in t_elems if n % 12 == 11]
        osp_r11 = compute_parseval_and_osp06(
            r11_elems, factors_map, q_band, z4, s_val, receipts
        )

        # Non-circularity check (`R8-GUARD-MIG1`):
        # 1) z4-prefix H_{pi,1} identically zero on T_{z4} /\ R11
        # 2) Screening Q_band \ R11 (i.e. R1, R5, R7 primes in (z4, S]) STILL leaves R1*R11 semiprimes
        q_non_r11 = {q for q in q_band if q % 12 != 11}
        survivors_after_non_r11_screen = [
            n
            for n in r11_elems
            if all(p not in q_non_r11 for p, _ in factors_map[n])
        ]
        missed_r1_r11_semiprimes = sum(
            1
            for n in survivors_after_non_r11_screen
            if sum(e for _, e in factors_map[n]) == 2
        )
        assert missed_r1_r11_semiprimes == rail_3ch["R11_semiprime_R11small_R1large"]

        results.append(
            {
                "S": s_val,
                "z4": z4,
                "interval": [lo, hi],
                "rail_and_3ch": rail_3ch,
                "osp06_full_Tz4": osp_full,
                "osp06_R11_Tz4": osp_r11,
                "r8_guard_mig1_r11_screen_test": {
                    "R11_survivors_after_R1R5R7_Qband_screen": len(survivors_after_non_r11_screen),
                    "missed_R1_R11_semiprimes": missed_r1_r11_semiprimes,
                    "missed_fraction_of_R11_semiprimes": round(
                        missed_r1_r11_semiprimes / max(1, rail_3ch["R11_semiprime_total"]),
                        6,
                    ),
                },
            }
        )
    return {"ok": True, "scales": scales, "per_scale": results}


def run_prime_square_shells_up_to_2000(
    primes: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    """
    Analyze all prime-square shells `[P_n^2, P_{n+1}^2)` for `P_n <= 2,000`:
      - Verify `#131` Identity #2 (`P_{n+1}^2 - P_n^2 == 2*S(P_n, P_{n+1}) - (P_n + P_{n+1})`)
      - Measure per-rail `(DeltaOmega_{Z[i]}, DeltaOmega_{Z[omega]})` on `T_{z4}` and `0` semiprimes
        on `R11 /\\ Delta_joint == 0`
      - Measure 3-channel `(tR, tS, tC)` step concentration across prime-rich vs. wide-gap shells.
    """
    shell_primes = [p for p in primes if p <= 2000]
    num_shells = len(shell_primes)
    all_prime_idx = {p: idx for idx, p in enumerate(primes)}

    agg_rail_counts: Counter[str] = Counter()
    agg_rail_delta: Dict[str, Counter[str]] = {r: Counter() for r in ("R1", "R5", "R7", "R11")}
    agg_r11_zj = Counter()
    agg_jacobi_exc = 0
    agg_r11_semi_total = 0

    shell_summaries: List[Dict[str, Any]] = []
    span_id2_checks = 0

    for p_n in shell_primes:
        idx_n = all_prime_idx[p_n]
        p_next = primes[idx_n + 1]
        lo = p_n * p_n
        hi = p_next * p_next - 1
        span = p_next * p_next - p_n * p_n

        # Verify `#131` Identity #2: b^2 - a^2 = 2*S(a, b) - (a + b)
        two_s = 2 * endpoint_sum_from_to(p_n, p_next, receipts)
        assert two_s >= p_n + p_next
        assert two_s - (p_n + p_next) == span
        span_id2_checks += 1

        # Verify shell-level RSC step from P_n^2 = (1, P_n, 1) to P_{n+1}^2 = (1, P_{n+1}, 1)
        tr_span, ts_span, tc_span = rsc_3ch_step_vector(
            (1, p_n, 1), (1, p_next, 1), p_n * p_n, p_next * p_next, receipts
        )
        assert tr_span == 0 and tc_span == 0 and ts_span == span

        z4 = math.isqrt(p_n)
        t_elems, factors_map = factor_tz4_shell(
            lo, hi, z4, p_next, primes, receipts, use_numpy=True
        )
        res = analyze_rail_delta_and_3ch(t_elems, factors_map, receipts, collect_steps=True)

        for k, v in res["rail_counts"].items():
            agg_rail_counts[k] += v
        for r in ("R1", "R5", "R7", "R11"):
            for dk, dv in res["rail_delta_dist"][r].items():
                agg_rail_delta[r][dk] += dv
        for zk, zv in res["R11_zero_jump"].items():
            if zk != "purity" and zv is not None:
                agg_r11_zj[zk] += zv
        agg_jacobi_exc += res["R11_jacobi_parity_exceptions"]
        agg_r11_semi_total += res["R11_semiprime_total"]

        # Count primes inside `[P_n^2, P_{n+1}^2)` (every prime in `[lo, hi]` has `Omega == 1` in `T_{z4}`)
        pi_shell = sum(
            1
            for n in t_elems
            if len(factors_map[n]) == 1 and factors_map[n][0][1] == 1
        )
        gap_g = p_next - p_n
        st = res["rsc_3ch_steps"]
        shell_summaries.append(
            {
                "P_n": p_n,
                "P_next": p_next,
                "gap": gap_g,
                "span": span,
                "z4": z4,
                "T_z4_card": len(t_elems),
                "pi_shell": pi_shell,
                "prime_density": pi_shell / span,
                "prime_fraction_Tz4": pi_shell / max(1, len(t_elems)),
                "steps_count": st["steps_count"],
                "steps_tS_nonzero": st["steps_tS_nonzero"],
                "steps_tC_nonzero": st["steps_tC_nonzero"],
                "sum_abs_tR": st["sum_abs_tR"],
                "sum_abs_tS": st["sum_abs_tS"],
                "sum_abs_tC": st["sum_abs_tC"],
                "sum_step_dN": st["sum_step_dN"],
                "sum_abs_total_L1": st["sum_abs_total_L1"],
                "L1_share_tS": st["L1_share_tS"],
                "L1_share_tC": st["L1_share_tC"],
            }
        )

    assert agg_r11_zj["semiprimes"] == 0
    assert agg_jacobi_exc == 0

    # Group shells into prime-rich vs wide-gap sub-windows (excluding tiny P_n < 11 for clean z4 >= 3 regime)
    reg_shells = [s for s in shell_summaries if s["P_n"] >= 11]
    by_gap_twin = [s for s in reg_shells if s["gap"] == 2]
    by_gap_wide = [s for s in reg_shells if s["gap"] >= 16]

    sorted_by_density = sorted(reg_shells, key=lambda x: x["prime_density"])
    q_size = len(sorted_by_density) // 4
    low_density_q1 = sorted_by_density[:q_size]
    high_density_q4 = sorted_by_density[-q_size:]

    sorted_by_tz4_frac = sorted(reg_shells, key=lambda x: x["prime_fraction_Tz4"])
    low_tz4_q1 = sorted_by_tz4_frac[:q_size]
    high_tz4_q4 = sorted_by_tz4_frac[-q_size:]

    # Scale-controlled sub-window comparison (`P_n >= 500`) to remove 1/log(P_n) baseline drift
    hi_scale_shells = [s for s in shell_summaries if s["P_n"] >= 500]
    hi_twin = [s for s in hi_scale_shells if s["gap"] == 2]
    hi_wide = [s for s in hi_scale_shells if s["gap"] >= 16]
    hi_sorted_tz4 = sorted(hi_scale_shells, key=lambda x: x["prime_fraction_Tz4"])
    hi_q = len(hi_sorted_tz4) // 4
    hi_low_tz4 = hi_sorted_tz4[:hi_q]
    hi_high_tz4 = hi_sorted_tz4[-hi_q:]

    def summarize_group(grp: List[Dict[str, Any]]) -> Dict[str, Any]:
        tot_steps = sum(x["steps_count"] for x in grp)
        tot_ts_nz = sum(x["steps_tS_nonzero"] for x in grp)
        tot_tc_nz = sum(x["steps_tC_nonzero"] for x in grp)
        tot_tr = sum(x["sum_abs_tR"] for x in grp)
        tot_ts = sum(x["sum_abs_tS"] for x in grp)
        tot_tc = sum(x["sum_abs_tC"] for x in grp)
        tot_l1 = sum(x["sum_abs_total_L1"] for x in grp)
        tot_dn = sum(x["sum_step_dN"] for x in grp)
        tot_pi = sum(x["pi_shell"] for x in grp)
        tot_span = sum(x["span"] for x in grp)
        tot_tz4 = sum(x["T_z4_card"] for x in grp)
        return {
            "num_shells": len(grp),
            "total_span": tot_span,
            "total_Tz4": tot_tz4,
            "total_primes": tot_pi,
            "mean_prime_density": round(tot_pi / max(1, tot_span), 6),
            "mean_prime_fraction_Tz4": round(tot_pi / max(1, tot_tz4), 6),
            "frac_steps_tS_nonzero": round(tot_ts_nz / max(1, tot_steps), 6),
            "frac_steps_tC_nonzero": round(tot_tc_nz / max(1, tot_steps), 6),
            "L1_share_tR": round(tot_tr / max(1, tot_l1), 6),
            "L1_share_tS": round(tot_ts / max(1, tot_l1), 6),
            "L1_share_tC": round(tot_tc / max(1, tot_l1), 6),
            "bipolar_amp_ratio": round(tot_l1 / max(1, tot_dn), 6),
        }

    purity_all = (
        agg_r11_zj["primes"] / agg_r11_zj["total"] if agg_r11_zj["total"] > 0 else 0.0
    )
    return {
        "ok": True,
        "num_shells": num_shells,
        "P_max_start": shell_primes[-1],
        "P_end_exclusive": primes[all_prime_idx[shell_primes[-1]] + 1],
        "span_identity2_checks": span_id2_checks,
        "aggregate_rail_counts": dict(agg_rail_counts),
        "aggregate_rail_delta_top": {
            r: dict(agg_rail_delta[r].most_common(8)) for r in ("R1", "R5", "R7", "R11")
        },
        "aggregate_R11_semiprime_total": agg_r11_semi_total,
        "aggregate_R11_jacobi_parity_exceptions": agg_jacobi_exc,
        "aggregate_R11_zero_jump": {
            "total": agg_r11_zj["total"],
            "primes": agg_r11_zj["primes"],
            "semiprimes": agg_r11_zj["semiprimes"],
            "P3_triprimes": agg_r11_zj["P3_triprimes"],
            "CA_cubes": agg_r11_zj["CA_cubes"],
            "PSQ_semicubes": agg_r11_zj["PSQ_semicubes"],
            "higher_odd": agg_r11_zj["higher_odd"],
            "purity": round(purity_all, 6),
        },
        "subwindow_3ch_comparison_Pn_ge_11": {
            "twin_gap_2": summarize_group(by_gap_twin),
            "wide_gap_ge_16": summarize_group(by_gap_wide),
            "bottom_quartile_prime_density": summarize_group(low_density_q1),
            "top_quartile_prime_density": summarize_group(high_density_q4),
            "bottom_quartile_Tz4_prime_frac": summarize_group(low_tz4_q1),
            "top_quartile_Tz4_prime_frac": summarize_group(high_tz4_q4),
        },
        "subwindow_3ch_scale_controlled_Pn_ge_500": {
            "twin_gap_2": summarize_group(hi_twin),
            "wide_gap_ge_16": summarize_group(hi_wide),
            "bottom_quartile_Tz4_prime_frac": summarize_group(hi_low_tz4),
            "top_quartile_Tz4_prime_frac": summarize_group(hi_high_tz4),
        },
    }


def run_non_circularity_bandpass_audit(
    primes: List[int], receipts: NativeReceipts
) -> Dict[str, Any]:
    """
    Test `R8-GUARD-MIG1` non-circularity directly with 2D `b_pulse_gauss`, `b_pulse_eisen`,
    `H_{pi,e}` Poisson bandpass, and `ColumnLatticeClock` on `S = 316` (`T_{z4} /\\ R11`).
    """
    s_val = 316
    z4 = math.isqrt(s_val)
    lo = s_val * s_val + 1
    hi = (s_val + 1) * (s_val + 1) - 1
    t_elems, factors_map = factor_tz4_shell(
        lo, hi, z4, s_val, primes, receipts, use_numpy=False
    )
    r11_elems = [n for n in t_elems if n % 12 == 11]

    # Prefix split primes <= z4 (e.g. 5, 13, 17 in Z[i]; 7, 13 in Z[omega])
    prefix_gauss = [find_split_prime_gauss(p, receipts) for p in primes if p <= z4 and p % 4 == 1]
    prefix_eisen = [find_split_prime_eisen(p, receipts) for p in primes if p <= z4 and p % 3 == 1]

    # Verify prefix b_pulse == 0, H_{pi,1}((n, 0)) == -1, and H_{pi,2}((n, 0)) == 0
    # identically for EVERY n in T_{z4} /\ R11 (zero variance / zero separation)
    prefix_b_pulse_hits = 0
    prefix_h1_non_neg1 = 0
    prefix_h2_nonzero = 0
    for n in r11_elems:
        for pi_g in prefix_gauss:
            if b_pulse_gauss(pi_g, (n, 0), receipts) != 0:
                prefix_b_pulse_hits += 1
            if h_bandpass_gauss(pi_g, 1, (n, 0), receipts) != -1:
                prefix_h1_non_neg1 += 1
            if h_bandpass_gauss(pi_g, 2, (n, 0), receipts) != 0:
                prefix_h2_nonzero += 1
        for pi_e in prefix_eisen:
            if b_pulse_eisen(pi_e, (n, 0), receipts) != 0:
                prefix_b_pulse_hits += 1
            if h_bandpass_eisen(pi_e, 1, (n, 0), receipts) != -1:
                prefix_h1_non_neg1 += 1
            if h_bandpass_eisen(pi_e, 2, (n, 0), receipts) != 0:
                prefix_h2_nonzero += 1
    assert prefix_b_pulse_hits == 0 and prefix_h1_non_neg1 == 0 and prefix_h2_nonzero == 0

    # Verify 2D H_{pi,1} Poisson DC=0 cancellation on a full fundamental square/hex period cell
    dc_checks = 0
    for pi_g in prefix_gauss:
        nrm = gauss_norm(pi_g)
        dc_sum = sum(
            h_bandpass_gauss(pi_g, 1, (x, y), receipts)
            for x in range(nrm)
            for y in range(nrm)
        )
        assert dc_sum == 0
        dc_checks += 1
    for pi_e in prefix_eisen:
        nrm = eisen_norm(pi_e)
        dc_sum = sum(
            h_bandpass_eisen(pi_e, 1, (x, y), receipts)
            for x in range(nrm)
            for y in range(nrm)
        )
        assert dc_sum == 0
        dc_checks += 1

    # Also test Q_band split-prime ColumnLatticeClock pulse detection on R11 at S=316:
    # Verify exact agreement with Delta_joint contributions from Q_band \ R11,
    # while R11-prime * R1-cofactor(>S) semiprimes remain invisible to R1/R5/R7 clocks.
    q_band_g = [find_split_prime_gauss(p, receipts) for p in primes if z4 < p <= s_val and p % 4 == 1]
    q_band_e = [find_split_prime_eisen(p, receipts) for p in primes if z4 < p <= s_val and p % 3 == 1]
    clk_g = [(p_g, make_col_lattice_clock_gauss(p_g)) for p_g in q_band_g]
    clk_e = [(p_e, make_col_lattice_clock_eisen(p_e)) for p_e in q_band_e]

    exact_split_hit_matches = 0
    missed_r1_r11 = 0
    for n in r11_elems:
        g_hits = sum(col_lattice_pulse(clk, n, 0, receipts) for _, clk in clk_g)
        e_hits = sum(col_lattice_pulse(clk, n, 0, receipts) for _, clk in clk_e)
        fac = factors_map[n]
        expected_qband_g = sum(1 for p, _ in fac if z4 < p <= s_val and p % 4 == 1)
        expected_qband_e = sum(1 for p, _ in fac if z4 < p <= s_val and p % 3 == 1)
        assert g_hits == expected_qband_g and e_hits == expected_qband_e
        exact_split_hit_matches += 1
        if g_hits == 0 and e_hits == 0 and sum(e for _, e in fac) == 2:
            missed_r1_r11 += 1

    return {
        "ok": True,
        "test_scale_S": s_val,
        "R11_Tz4_card": len(r11_elems),
        "prefix_b_pulse_nonzero_hits_on_R11": prefix_b_pulse_hits,
        "prefix_H_pi_1_eq_neg1_everywhere": (prefix_h1_non_neg1 == 0),
        "prefix_H_pi_2_eq_zero_everywhere": (prefix_h2_nonzero == 0),
        "bandpass_DC_zero_checks": dc_checks,
        "qband_col_lattice_split_matches": exact_split_hit_matches,
        "missed_R1_R11_semiprimes_without_R11_qband_screen": missed_r1_r11,
        "guardrail_id": "R8-GUARD-MIG1",
        "obstruction_summary": (
            "On R11, DeltaOmega_{Z[i]} == DeltaOmega_{Z[omega]} == Omega - 1 (mod 2) identically, "
            "so Delta_joint == 0 (mod 2) always and distinguishing Delta_joint = 0 vs 2 without "
            "querying Q_band = (z4, S] divisors is equivalent to resolving Liouville parity (-1)^Omega. "
            "Prefix H_{pi,e} (N(pi) <= z4) is identically 0 on T_{z4}; screening only R1/R5/R7 "
            "split primes in Q_band leaves R11*R1 (>S) semiprimes invisible. Non-circular progress "
            "remains bounded at the aggregate #125 parsevalE2Q + G2.69 OSP-06 energy level."
        ),
    }


# ---------------------------------------------------------------------------
# Built-in `NFF-LAW-2` + `NFF-LAW-2b` Self-Audit (4 Owned Files Only)
# ---------------------------------------------------------------------------


def self_audit_owned_files(lab_dir: Path, script_path: Path) -> Dict[str, Any]:
    """
    Scan ONLY the 4 owned R8-T1 files (`MANIFEST_R8_T1.md`, `probe_r8_t1_legendre_r11_3ch.py`,
    `receipt_r8_t1.json`, `findings_r8_t1.md`) using AST + regex rules (`NFF-LAW-2` + `NFF-LAW-2b`).
    All forbidden token patterns are constructed dynamically via concatenation.
    """
    owned_names = [
        "MANIFEST_R8_T1.md",
        "probe_r8_t1_legendre_r11_3ch.py",
        "receipt_r8_t1.json",
        "findings_r8_t1.md",
    ]
    forbidden_names = {
        "build_" + "spf",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
        "rosser" + "_iwaniec",
        "selberg" + "_F",
        "buchstab" + "_f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
    }
    forbidden_attrs = {"math" + ".gcd", "mp" + ".e1"}

    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    ast_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name):
                full = f"{node.value.id}.{node.attr}"
                if full in forbidden_attrs:
                    ast_hits.append(f"AST_ATTR:{full}:{node.lineno}")
                if node.attr in forbidden_names:
                    ast_hits.append(f"AST_ATTR_NAME:{node.attr}:{node.lineno}")
        elif isinstance(node, ast.Call):
            # Upgrade NFF-LAW-2b: ban ALL 3-arg modular power calls
            if isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) == 3:
                ast_hits.append(f"AST_POW_3ARG:{node.lineno}")
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
                ast_hits.append(f"AST_CALL:{node.func.id}:{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_names:
                ast_hits.append(f"AST_NAME:{node.id}:{node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in forbidden_names or alias.name in forbidden_attrs:
                    ast_hits.append(f"AST_IMPORT:{alias.name}:{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in forbidden_names:
                ast_hits.append(f"AST_IMPORTFROM:{mod}:{node.lineno}")
            for alias in node.names:
                if alias.name in forbidden_names:
                    ast_hits.append(f"AST_IMPORTFROM_NAME:{alias.name}:{node.lineno}")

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
        r"\b" + "rosser" + "_iwaniec" + r"\b",
        r"\b" + "selberg" + "_F" + r"\b",
        r"\b" + "buchstab" + "_f" + r"\b",
        r"\b" + "F_" + "upper" + r"\b",
        r"\b" + "f_" + "lower" + r"\b",
        r"\b" + "sieve_" + "upper" + r"\b",
        r"\b" + "sieve_" + "lower" + r"\b",
        r"\b" + "e_" + "gamma" + r"\b",
        r"\b" + "harm_" + "sum" + r"\b",
        r"\b" + "e_" + "gamma" + r"\s*\*\s*" + "harm_" + "sum" + r"\b",
        r"\b" + "w_" + "42" + r"\b",
        r"\b" + "y_damp_" + "42" + r"\b",
        r"Y\^\{-?" + "w" + "_42" + r"\}",
        r"\b" + "pow" + r"\s*\([^)]*,\s*-1\s*,",
    ]
    py_only_patterns = [
        r"\b" + "pow" + r"\s*\([^,)]+,[^,)]+,[^,)]+\)",
    ]

    files_scanned: List[str] = []
    regex_hits: List[str] = []
    for fname in owned_names:
        fpath = lab_dir / fname
        if not fpath.is_file():
            continue
        files_scanned.append(fname)
        content = fpath.read_text(encoding="utf-8")
        pats = forbidden_patterns + (py_only_patterns if fpath.suffix == ".py" else [])
        for pat in pats:
            for m in re.finditer(pat, content):
                regex_hits.append(f"REGEX:{fname}:{m.group(0)}")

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
    receipts = NativeReceipts()

    t_p0 = time.perf_counter()
    primes = generate_primes_pure_pulse(5050, receipts)
    t_primes = time.perf_counter() - t_p0

    t_s4_0 = time.perf_counter()
    sharpness_lock = run_s_ge_4_sharpness_lock(primes, receipts)
    t_s4 = time.perf_counter() - t_s4_0

    t_ls_0 = time.perf_counter()
    legendre_scales = run_legendre_s_scales(primes, receipts)
    t_ls = time.perf_counter() - t_ls_0

    t_ps_0 = time.perf_counter()
    prime_sq_shells = run_prime_square_shells_up_to_2000(primes, receipts)
    t_ps = time.perf_counter() - t_ps_0

    t_nc_0 = time.perf_counter()
    non_circ = run_non_circularity_bandpass_audit(primes, receipts)
    t_nc = time.perf_counter() - t_nc_0

    receipt_dict = receipts.to_dict()
    assert all(v > 0 for v in receipt_dict.values()), f"Zero native receipt: {receipt_dict}"

    elapsed = time.perf_counter() - t0
    receipt: Dict[str, Any] = {
        "run_id": "Run8-WaveSum-RSC-Migration-Lab-R8-T1",
        "elapsed_seconds": round(elapsed, 3),
        "timings_seconds": {
            "pure_pulse_primes_to_5050": round(t_primes, 3),
            "s_ge_4_sharpness_lock": round(t_s4, 3),
            "legendre_s_scales": round(t_ls, 3),
            "prime_square_shells_le_2000": round(t_ps, 3),
            "non_circularity_bandpass_audit": round(t_nc, 3),
        },
        "native_operator_receipts": receipt_dict,
        "s_ge_4_sharpness_lock": sharpness_lock,
        "legendre_s_scales": legendre_scales,
        "prime_square_shells_le_2000": prime_sq_shells,
        "non_circularity_audit": non_circ,
        "self_audit_nff_law_2_2b": {},
        "all_checks_ok": False,
    }

    receipt_path = lab_dir / "receipt_r8_t1.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Pass 1 audit after writing JSON
    audit = self_audit_owned_files(lab_dir, Path(__file__).resolve())
    assert audit["audit_passed"], f"Self-audit failed: {audit}"

    receipt["self_audit_nff_law_2_2b"] = audit
    receipt["all_checks_ok"] = bool(
        sharpness_lock["ok"]
        and legendre_scales["ok"]
        and prime_sq_shells["ok"]
        and non_circ["ok"]
        and audit["audit_passed"]
        and all(v > 0 for v in receipt_dict.values())
    )
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Pass 2 audit confirming final receipt JSON is also clean
    audit2 = self_audit_owned_files(lab_dir, Path(__file__).resolve())
    assert audit2["audit_passed"], f"Post-write self-audit failed: {audit2}"

    print(
        f"R8-T1 OK in {elapsed:.3f}s | all_checks_ok={receipt['all_checks_ok']} | "
        f"audit_passed={audit2['audit_passed']} | hits={audit2['total_forbidden_hits']} | "
        f"scanned={audit2['files_scanned']}"
    )


if __name__ == "__main__":
    main()
