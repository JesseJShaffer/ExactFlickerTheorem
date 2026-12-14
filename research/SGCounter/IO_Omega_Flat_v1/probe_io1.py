#!/usr/bin/env python3
"""
Probe IO1: Imaginary Native Omega (Omega_G, Omega_E), 1-Bit Q1 Carry & Character Locks.
"""

from __future__ import annotations

import math
from typing import Dict, List

from io_common import (
    Int2,
    chi3,
    chi4,
    factor_rational_in_eisen,
    factor_rational_in_gauss,
    eisen_mul,
    eisen_primary_decompose,
    eisen_norm,
    gauss_pow,
    gauss_div_exact,
    gauss_mul,
    gauss_norm,
    gauss_primary_decompose,
    gauss_rotor,
    rational_primes_up_to,
)


def _rational_omega_and_1mod4(n: int, rat_primes: List[int]) -> tuple[int, int]:
    rem = n
    om_z = 0
    om_1mod4 = 0
    for p in rat_primes:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            om_z += e
            if p % 4 == 1:
                om_1mod4 += e
    if rem > 1:
        om_z += 1
        if rem % 4 == 1:
            om_1mod4 += 1
    return om_z, om_1mod4


def run_probe_io1(gauss_data: Dict[str, object], eisen_data: Dict[str, object]) -> Dict[str, object]:
    primaries_g: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes_g: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_g: Dict[Int2, List[tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om_g: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]

    # 1A: Complete additivity on Q1(Z[i]) with 1-bit carry u_cof in {(1,0), (0,1)}
    small_100 = [a for a in primaries_g if gauss_norm(a) <= 100]
    add_pairs = 0
    carry_i_count = 0
    unexpected_carries = 0
    add_failures = 0

    for a in small_100:
        oa = big_om_g[a]
        ra = gauss_rotor(oa)
        for b in small_100:
            ob = big_om_g[b]
            rb = gauss_rotor(ob)
            prod = gauss_mul(a, b)
            u_cof, gamma = gauss_primary_decompose(prod)
            add_pairs += 1
            if u_cof == (0, 1):
                carry_i_count += 1
            elif u_cof != (1, 0):
                unexpected_carries += 1
            og = big_om_g[gamma]
            if og != oa + ob or gauss_rotor(og) != gauss_mul(ra, rb):
                add_failures += 1

    assert unexpected_carries == 0 and add_failures == 0

    # 1B: Intrinsic real-axis character locks R_G(n)^2 = chi4(n) and (-1)^Omega_E(n) = chi3(n)
    rat_primes_50 = rational_primes_up_to(50)
    odd_checked = 0
    chi4_lock_failures = 0
    rotor_1mod4_failures = 0
    sample_odd_rows: List[Dict[str, object]] = []

    for n in range(1, 2001, 2):
        fac = factor_rational_in_gauss(n, primes_g)
        raw = (1, 0)
        for pi,e in fac:
            raw = gauss_mul(raw, gauss_pow(pi,e))
        assert gauss_primary_decompose(raw)[1] == (n,0)
        om_g = sum(e for _, e in fac)
        rg = gauss_rotor(om_g)
        rg_sq = gauss_mul(rg, rg)
        c4 = chi4(n)
        om_z, om_1mod4 = _rational_omega_and_1mod4(n, rat_primes_50)
        rz = gauss_rotor(om_z)
        expected_rg = gauss_mul(rz, gauss_rotor(om_1mod4))
        odd_checked += 1
        if rg_sq != (c4, 0) or rg_sq != (1 if om_g % 2 == 0 else -1, 0):
            chi4_lock_failures += 1
        if rg != expected_rg or om_g != om_z + om_1mod4:
            rotor_1mod4_failures += 1
        if n in (1, 3, 5, 7, 9, 13, 15, 25, 45, 1999):
            sample_odd_rows.append(
                {
                    "n": n,
                    "Omega_Z": om_z,
                    "Omega_G": om_g,
                    "Omega_1mod4": om_1mod4,
                    "R_G": list(rg),
                    "R_G_sq_re": rg_sq[0],
                    "chi4": c4,
                }
            )

    assert chi4_lock_failures == 0 and rotor_1mod4_failures == 0

    primes_e: List[Int2] = eisen_data["primes"]  # type: ignore[assignment]
    chi3_checked = 0
    chi3_lock_failures = 0
    for n in range(1, 1001):
        if n % 3 == 0:
            continue
        fac_e = factor_rational_in_eisen(n, primes_e)
        om_e = sum(e for _, e in fac_e)
        raw = (1,0)
        for pi,e in fac_e:
            for _ in range(e):
                raw = eisen_mul(raw,pi)
        assert eisen_primary_decompose(raw)[2] == (n,0)
        sign_e = 1 if (om_e % 2 == 0) else -1
        chi3_checked += 1
        if sign_e != chi3(n):
            chi3_lock_failures += 1

    assert chi3_checked == 667 and chi3_lock_failures == 0
    # The square cutoff for factoring (n,0) is n in source norm. The
    # generated catalog includes all such sources even outside the small disk of inputs.
    assert gauss_data["u_bound"] >= 2000 and eisen_data["u_bound"] >= 1000
    assert gauss_primary_decompose((-1,0))[1] == eisen_primary_decompose((-1,0))[2] == (1,0)
    assert chi3(-1) == chi4(-1) == -1 and big_om_g[(1,0)] == 0
    assert chi4(2) == chi3(3) == 0
    assert big_om_g[(2,0)] == eisen_data["big_omega_map"][(3,0)] == 2
    assert gauss_norm((2000,0)) == 4000000 and eisen_norm((1000,0)) == 1000000

    # 1C: 2D LPF Cofactor Inverse-Turn Law R_G(primary(alpha / lpf)) = (-i) * R_G(alpha)
    lpf_inv_checks = 0
    lpf_inv_failures = 0
    for alpha in primaries_g:
        if alpha == (1, 0):
            continue
        pi_lpf = factors_g[alpha][0][0]
        quot = gauss_div_exact(alpha, pi_lpf)
        assert quot is not None
        _, cof = gauss_primary_decompose(quot)
        lhs = gauss_rotor(big_om_g[cof])
        rhs = gauss_mul((0, -1), gauss_rotor(big_om_g[alpha]))
        lpf_inv_checks += 1
        if lhs != rhs:
            lpf_inv_failures += 1

    assert lpf_inv_failures == 0

    return {
        "ok": True,
        "positive_axis_limits": [2000,1000],
        "largest_tested_axis_norms": [1999**2,1000**2],
        "negative_unit_and_ramified_controls": True,
        "gaussian_u_bound": gauss_data["u_bound"],
        "eisenstein_u_bound": eisen_data["u_bound"],
        "additivity_pairs_checked": add_pairs,
        "additivity_carry_i_count": carry_i_count,
        "additivity_carry_i_rate": carry_i_count / add_pairs,
        "unexpected_carries": unexpected_carries,
        "additivity_failures": add_failures,
        "odd_integers_checked_chi4": odd_checked,
        "chi4_lock_failures": chi4_lock_failures,
        "rotor_1mod4_failures": rotor_1mod4_failures,
        "eisen_chi3_integers_checked": chi3_checked,
        "chi3_lock_failures": chi3_lock_failures,
        "lpf_inverse_turn_checks": lpf_inv_checks,
        "lpf_inverse_turn_failures": lpf_inv_failures,
        "sample_odd_rows": sample_odd_rows,
    }
