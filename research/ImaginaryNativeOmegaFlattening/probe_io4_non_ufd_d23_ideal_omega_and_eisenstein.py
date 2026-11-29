#!/usr/bin/env python3
"""
Probe IO4: Multi-Ring Lift — Eisenstein mu_6 Flattening (Z[omega]) and
Non-UFD D = 23 ValidIdealHNF Ideal-Omega + Dedekind Bias Monotonicity.
"""

from __future__ import annotations

from typing import Dict, List

from mpmath import mp

from io_common import (
    EISEN_UNITS,
    HNF3,
    Int2,
    chi3,
    chi23,
    d23_prime_ideals_of_p,
    eisen_div_exact,
    eisen_mul,
    eisen_norm,
    eisen_primary_decompose,
    eisen_rotor,
    factor_rational_in_eisen,
    ideal_mul_hnf,
    is_valid_ideal_hnf,
    rational_primes_up_to,
)


def run_probe_io4(eisen_data: Dict[str, object]) -> Dict[str, object]:
    # 4A: Eisenstein Z[omega] mu_6 flattening up to N <= 3,000
    primaries_e: List[Int2] = eisen_data["primaries"]  # type: ignore[assignment]
    primes_e: List[Int2] = eisen_data["primes"]  # type: ignore[assignment]
    big_om_e: Dict[Int2, int] = eisen_data["big_omega_map"]  # type: ignore[assignment]

    psi_e_map: Dict[Int2, Int2] = {}
    sector_counts: Dict[int, int] = {k: 0 for k in range(6)}
    decode_e_failures = 0

    for alpha in primaries_e:
        om_e = big_om_e[alpha]
        rot = eisen_rotor(om_e)
        psi_e = eisen_mul(rot, alpha)
        sec, u_dec, p_dec = eisen_primary_decompose(psi_e)
        if sec != (om_e % 6) or u_dec != rot or p_dec != alpha:
            decode_e_failures += 1
        psi_e_map[alpha] = psi_e
        sector_counts[sec] += 1

    unique_e = len(set(psi_e_map.values()))
    assert unique_e == len(primaries_e) and decode_e_failures == 0

    # 1-bit S6 carry and lossless final-position multiplication
    small_e50 = [a for a in primaries_e if eisen_norm(a) <= 50]
    e_mul_pairs = 0
    e_carry_z6_count = 0
    e_unexpected_carries = 0
    e_mul_failures = 0
    for a in small_e50:
        for b in small_e50:
            sec_c, u_cof, gamma = eisen_primary_decompose(eisen_mul(a, b))
            e_mul_pairs += 1
            if sec_c == 1:
                e_carry_z6_count += 1
            elif sec_c != 0:
                e_unexpected_carries += 1
            u_cof_inv = EISEN_UNITS[(6 - sec_c) % 6]
            psi_prod = eisen_mul(u_cof_inv, eisen_mul(psi_e_map[a], psi_e_map[b]))
            if psi_prod != psi_e_map[gamma]:
                e_mul_failures += 1

    assert e_unexpected_carries == 0 and e_mul_failures == 0

    # Cube reduction (z6^{Omega_E(n)})^3 == (chi3(n), 0) for 3 ∤ n <= 1000
    cube_chi3_checked = 0
    cube_chi3_failures = 0
    for n in range(1, 1001):
        if n % 3 == 0:
            continue
        fac_e = factor_rational_in_eisen(n, primes_e)
        om_e = sum(e for _, e in fac_e)
        z6_om = eisen_rotor(om_e)
        cube = eisen_mul(z6_om, eisen_mul(z6_om, z6_om))
        cube_chi3_checked += 1
        if cube != (chi3(n), 0):
            cube_chi3_failures += 1
    assert cube_chi3_checked == 667 and cube_chi3_failures == 0

    # Monotone D_P^{Z[omega]} > 0 across all 424 Eisenstein primes up to N <= 3,000
    with mp.workdps(45):
        chi3_seq = [0, 1, -1]
        zeta_qw_2 = mp.zeta(2) * mp.dirichlet(2, chi3_seq)
        recip_qw_2 = 1 / zeta_qw_2
        prod_e = mp.mpf(1)
        dp_e_prev = zeta_qw_2 - recip_qw_2
        dp_e_flips = 0
        dp_e_mono_fail = 0
        for pi in primes_e:
            inv_n2 = mp.mpf(eisen_norm(pi)) ** (-2)
            prod_e *= (1 - inv_n2) ** 2
            dp_e_cur = zeta_qw_2 * prod_e - recip_qw_2
            if dp_e_cur <= 0:
                dp_e_flips += 1
            if not (dp_e_cur < dp_e_prev):
                dp_e_mono_fail += 1
            dp_e_prev = dp_e_cur
        dp_e_final = float(dp_e_prev)
    assert dp_e_flips == 0 and dp_e_mono_fail == 0

    # 4B: Non-UFD D = 23 ValidIdealHNF Ideal-Omega & Dedekind Bias Monotonicity
    rat_primes_1000 = rational_primes_up_to(1000)
    prime_ideals_of_p: Dict[int, List[HNF3]] = {p: d23_prime_ideals_of_p(p) for p in rat_primes_1000 if p <= 200}

    d23_n_checked = 0
    d23_principal_failures = 0
    d23_chi23_failures = 0
    d23_samples: List[Dict[str, object]] = []

    for n in range(1, 201):
        if n % 23 == 0:
            continue
        rem = n
        factors_23: List[HNF3] = []
        for p in rat_primes_1000:
            if p > rem:
                break
            while rem % p == 0:
                rem //= p
                factors_23.extend(prime_ideals_of_p[p])
        assert rem == 1
        cur_ideal: HNF3 = (1, 0, 1)
        for pid in factors_23:
            cur_ideal = ideal_mul_hnf(23, cur_ideal, pid)
        d23_n_checked += 1
        if cur_ideal != (n, 0, n):
            d23_principal_failures += 1
        om_23 = len(factors_23)
        sign_23 = 1 if (om_23 % 2 == 0) else -1
        if sign_23 != chi23(n):
            d23_chi23_failures += 1
        if n in (1, 2, 3, 5, 6, 10, 12, 200):
            d23_samples.append(
                {
                    "n": n,
                    "Omega_23": om_23,
                    "product_hnf": list(cur_ideal),
                    "sign_23": sign_23,
                    "chi23": chi23(n),
                }
            )

    assert d23_n_checked == 192 and d23_principal_failures == 0 and d23_chi23_failures == 0

    # D = 23 Dedekind bias monotonicity up to ideal norm P = 1,000
    d23_prime_ideals_1000: List[Tuple[int, HNF3]] = []
    for p in rat_primes_1000:
        if p == 23:
            pid = (23, 11, 1)
            assert is_valid_ideal_hnf(23, *pid)
            d23_prime_ideals_1000.append((23, pid))
        elif chi23(p) == 1:
            for pid in d23_prime_ideals_of_p(p):
                assert is_valid_ideal_hnf(23, *pid)
                d23_prime_ideals_1000.append((p, pid))
        else:
            if p * p <= 1000:
                pid = (p, 0, p)
                assert is_valid_ideal_hnf(23, *pid)
                d23_prime_ideals_1000.append((p * p, pid))
    d23_prime_ideals_1000.sort(key=lambda item: (item[0], item[1]))

    with mp.workdps(45):
        chi23_seq = [chi23(r) for r in range(23)]
        zeta_q23_2 = mp.zeta(2) * mp.dirichlet(2, chi23_seq)
        recip_q23_2 = 1 / zeta_q23_2
        prod_23 = mp.mpf(1)
        dp_23_prev = zeta_q23_2 - recip_q23_2
        dp_23_flips = 0
        dp_23_mono_fail = 0
        for norm_pid, _ in d23_prime_ideals_1000:
            inv_n2 = mp.mpf(norm_pid) ** (-2)
            prod_23 *= (1 - inv_n2) ** 2
            dp_23_cur = zeta_q23_2 * prod_23 - recip_q23_2
            if dp_23_cur <= 0:
                dp_23_flips += 1
            if not (dp_23_cur < dp_23_prev):
                dp_23_mono_fail += 1
            dp_23_prev = dp_23_cur
        dp_23_final = float(dp_23_prev)

    assert dp_23_flips == 0 and dp_23_mono_fail == 0

    return {
        "ok": True,
        "eisenstein": {
            "u_bound": eisen_data["u_bound"],
            "primaries_checked": len(primaries_e),
            "unique_psi_e": unique_e,
            "injective_100pct": unique_e == len(primaries_e),
            "decode_failures": decode_e_failures,
            "sector_counts": {f"S{k}": sector_counts[k] for k in range(6)},
            "mul_pairs_checked": e_mul_pairs,
            "mul_carry_z6_count": e_carry_z6_count,
            "unexpected_carries": e_unexpected_carries,
            "mul_failures": e_mul_failures,
            "cube_chi3_checked": cube_chi3_checked,
            "cube_chi3_failures": cube_chi3_failures,
            "primes_in_dp_scan": len(primes_e),
            "dp_sign_flips": dp_e_flips,
            "dp_final": dp_e_final,
        },
        "d23_valid_ideal_hnf": {
            "integers_checked": d23_n_checked,
            "principal_mul_failures": d23_principal_failures,
            "chi23_lock_failures": d23_chi23_failures,
            "prime_ideals_up_to_1000": len(d23_prime_ideals_1000),
            "dp_sign_flips": dp_23_flips,
            "dp_final": dp_23_final,
            "sample_rows": d23_samples,
        },
    }
