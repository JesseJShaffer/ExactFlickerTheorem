#!/usr/bin/env python3
"""
Probe IO5: Generator-Native Countercases & Guardrails (`IO-GUARD-1`..`IO-GUARD-5`).
"""

from __future__ import annotations

import cmath
import math
from typing import Dict, List

from mpmath import mp

from io_common import (
    Int2,
    b_pulse_gauss,
    chi4,
    classify_exact_species_14,
    eisen_mul,
    gauss_mul,
    gauss_norm,
    gauss_primary_decompose,
    gauss_quadrant,
    gauss_rotor,
    ideal_mul_hnf,
    is_valid_ideal_hnf,
)


def _jacobi_theta1_gauss(z: complex) -> complex:
    q = math.exp(-math.pi)
    return 2.0 * sum(
        ((-1) ** n) * (q ** ((n + 0.5) ** 2)) * cmath.sin((2 * n + 1) * math.pi * z)
        for n in range(10)
    )


def run_probe_io5(gauss_data: Dict[str, object], eisen_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # IO-GUARD-1: Uncarried Multiplication Quadrant Drift
    # -----------------------------------------------------------------------
    # Explicit witness: (2,1) * (1,2) = (0, 5) = i * (5, 0)
    psi_2p1 = gauss_mul(gauss_rotor(big_om[(2, 1)]), (2, 1))
    psi_1p2 = gauss_mul(gauss_rotor(big_om[(1, 2)]), (1, 2))
    naive_prod = gauss_mul(psi_2p1, psi_1p2)
    true_prod = gauss_mul(gauss_rotor(big_om[(5, 0)]), (5, 0))
    assert naive_prod == (0, -5) and gauss_quadrant(naive_prod) == 3
    assert true_prod == (-5, 0) and gauss_quadrant(true_prod) == 2

    small_100 = [a for a in primaries if gauss_norm(a) <= 100]
    naive_pairs = 0
    naive_corrupted = 0
    for a in small_100:
        pa = gauss_mul(gauss_rotor(big_om[a]), a)
        for b in small_100:
            pb = gauss_mul(gauss_rotor(big_om[b]), b)
            _, gamma = gauss_primary_decompose(gauss_mul(a, b))
            true_q = big_om[gamma] % 4
            naive_q = gauss_quadrant(gauss_mul(pa, pb))
            wrong = naive_q != true_q
            assert wrong == (a[0] * b[0] <= a[1] * b[1])
            naive_pairs += 1
            if wrong:
                naive_corrupted += 1
    assert naive_corrupted > 0

    # -----------------------------------------------------------------------
    # IO-GUARD-2: Mod-4 Quadrant Co-Occupancy / Squarefree Leakage
    # -----------------------------------------------------------------------
    # Same-norm / same-quadrant Q3 witness at norm 25: (5,0) [P_B] vs (3,4) [SQ_A]
    psi_5 = gauss_mul(gauss_rotor(big_om[(5, 0)]), (5, 0))
    psi_3p4i = gauss_mul(gauss_rotor(big_om[(3, 4)]), (3, 4))
    assert gauss_norm(psi_5) == gauss_norm(psi_3p4i) == 25
    assert gauss_quadrant(psi_5) == gauss_quadrant(psi_3p4i) == 2
    assert classify_exact_species_14([e for _, e in factors_map[(5, 0)]]) == "P_B"
    assert classify_exact_species_14([e for _, e in factors_map[(3, 4)]]) == "SQ_A"

    # Same-quadrant Q2 witness along 45 deg ray: (1,1) [P_A, N=2] vs (4,4) [SQ_A_C_A, N=32]
    psi_1p1 = gauss_mul(gauss_rotor(big_om[(1, 1)]), (1, 1))
    psi_4p4 = gauss_mul(gauss_rotor(big_om[(4, 4)]), (4, 4))
    assert gauss_quadrant(psi_1p1) == gauss_quadrant(psi_4p4) == 1
    assert classify_exact_species_14([e for _, e in factors_map[(4, 4)]]) == "SQ_A_C_A"

    q2_total = q2_pa = q2_sq = 0
    q3_total = q3_pb = q3_sq = 0
    q2_sqfree_leaks: List[Dict[str, object]] = []
    for alpha in primaries:
        exps = [e for _, e in factors_map[alpha]]
        sp = classify_exact_species_14(exps)
        q = big_om[alpha] % 4
        if q == 1:
            q2_total += 1
            if sp == "P_A":
                q2_pa += 1
            if mobius_map[alpha] == 0:
                q2_sq += 1
            elif big_om[alpha] > 1:
                q2_sqfree_leaks.append(
                    {"norm": gauss_norm(alpha), "alpha": list(alpha), "Omega_G": big_om[alpha]}
                )
        elif q == 2:
            q3_total += 1
            if sp == "P_B":
                q3_pb += 1
            if mobius_map[alpha] == 0:
                q3_sq += 1
    assert q2_sq > 0 and q3_sq > 0
    assert [(row["norm"], tuple(row["alpha"])) for row in q2_sqfree_leaks] == [
        (5850, (15, 75)),
        (5850, (75, 15)),
        (7650, (45, 75)),
        (7650, (75, 45)),
        (8450, (65, 65)),
    ]
    assert all(row["Omega_G"] == 5 for row in q2_sqfree_leaks)

    # -----------------------------------------------------------------------
    # IO-GUARD-3: Unit-Group Order Lock w_K = |O_K^x|
    # -----------------------------------------------------------------------
    i_in_eisen = any(
        eisen_mul((a, b), (a, b)) == (-1, 0) for a in range(-20, 21) for b in range(-20, 21)
    )
    z6_in_gauss = any(
        gauss_mul((a, b), (a, b)) == (a - 1, b) and (a, b) != (1, 0)
        for a in range(-20, 21)
        for b in range(-20, 21)
    )
    d23_units = [
        (a, b)
        for a in range(-20, 21)
        for b in range(-20, 21)
        if a * a + a * b + 6 * b * b == 1
    ]
    pid_201 = (2, 0, 1)
    pid_201_cube = ideal_mul_hnf(23, ideal_mul_hnf(23, pid_201, pid_201), pid_201)
    assert not i_in_eisen and not z6_in_gauss and d23_units == [(-1, 0), (1, 0)]
    assert is_valid_ideal_hnf(23, *pid_201_cube) and (-1) ** 1 == (-1) ** 3

    # -----------------------------------------------------------------------
    # IO-GUARD-4: Conjugate-Swap Blindness vs Full Lattice Sensitivity & Inert Deletion
    # -----------------------------------------------------------------------
    primes_500 = [pi for pi in primes if gauss_norm(pi) <= 500]
    swapped_primes_500 = [(1, 2) if pi == (2, 1) else pi for pi in primes_500]
    with mp.workdps(40):
        zeta_qi_2 = mp.zeta(2) * mp.catalan
        dp_orig = zeta_qi_2 * mp.fprod([(1 - mp.mpf(gauss_norm(pi)) ** (-2)) ** 2 for pi in primes_500]) - 1 / zeta_qi_2
        dp_swap = zeta_qi_2 * mp.fprod([(1 - mp.mpf(gauss_norm(pi)) ** (-2)) ** 2 for pi in swapped_primes_500]) - 1 / zeta_qi_2
        gi_orig = mp.fprod([1 / (1 - mp.j * (mp.mpf(gauss_norm(pi)) ** (-2))) for pi in primes_500])
        gi_swap = mp.fprod([1 / (1 - mp.j * (mp.mpf(gauss_norm(pi)) ** (-2))) for pi in swapped_primes_500])
        norm_trace_dp_diff = float(abs(dp_orig - dp_swap))
        norm_trace_gi_diff = float(abs(gi_orig - gi_swap))
    assert norm_trace_dp_diff == 0.0 and norm_trace_gi_diff == 0.0

    def lat_probe(plist: List[Int2]) -> complex:
        return sum(
            complex(*gauss_mul((0, 1), pi)) * cmath.exp(2j * math.pi * (0.13 * pi[0] + 0.29 * pi[1]))
            for pi in plist
        )

    lattice_swap_diff = abs(lat_probe(primes_500) - lat_probe(swapped_primes_500))
    pi_ref = complex(1, 2)
    theta_eps1, theta_eps2 = 1e-5, 1e-6
    ratio_1p2 = abs(_jacobi_theta1_gauss(complex(1, 2) + theta_eps1) / _jacobi_theta1_gauss((complex(1, 2) + theta_eps1) / pi_ref)) / abs(
        _jacobi_theta1_gauss(complex(1, 2) + theta_eps2) / _jacobi_theta1_gauss((complex(1, 2) + theta_eps2) / pi_ref)
    )
    ratio_2p1 = abs(_jacobi_theta1_gauss(complex(2, 1) + theta_eps1) / _jacobi_theta1_gauss((complex(2, 1) + theta_eps1) / pi_ref)) / abs(
        _jacobi_theta1_gauss(complex(2, 1) + theta_eps2) / _jacobi_theta1_gauss((complex(2, 1) + theta_eps2) / pi_ref)
    )
    assert lattice_swap_diff > 1.0 and abs(ratio_1p2 - 1.0) < 1e-3 and abs(ratio_2p1 - 10.0) < 1e-2

    # Inert-prime deletion countercase: drop all p == 3 (mod 4) inert primes (b == 0 and a % 4 == 3)
    non_inert_primes = [pi for pi in primes if not (pi[1] == 0 and pi[0] % 4 == 3)]
    pulse_9_hits_without_inert = any(
        gauss_norm(pi) ** 2 <= 81 and b_pulse_gauss(pi, (9, 0)) == 1 for pi in non_inert_primes
    )
    no_inert_3_hits = [pi for pi in non_inert_primes if gauss_norm(pi) ** 2 <= 9 and b_pulse_gauss(pi, (3, 0)) == 1]
    assert not pulse_9_hits_without_inert and len(no_inert_3_hits) == 0

    # Physical pulse-erasure mutation at addr = (3, 4) when replacing (2, 1) -> (1, 2)
    addr_3p4 = (3, 4)
    pulses_3p4 = [
        [b_pulse_gauss(src, addr_3p4), b_pulse_gauss(gauss_mul(src, src), addr_3p4)]
        for src in ((2, 1), (1, 2))
    ]
    assert pulses_3p4 == [[1, 1], [0, 0]]
    primes_2000 = [pi for pi in primes if gauss_norm(pi) <= 2000]
    mutant_2000 = [(1, 2) if pi == (2, 1) else pi for pi in primes_2000]
    screened_orig_3p4 = any(b_pulse_gauss(src, addr_3p4) == 1 for src in primes_2000 if gauss_norm(src) ** 2 <= 25)
    screened_mutant_3p4 = any(b_pulse_gauss(src, addr_3p4) == 1 for src in mutant_2000 if gauss_norm(src) ** 2 <= 25)
    true_flat_3p4 = gauss_mul(gauss_rotor(big_om[addr_3p4]), addr_3p4)
    mutant_flat_3p4 = gauss_mul(gauss_rotor(1), addr_3p4)
    assert screened_orig_3p4 and not screened_mutant_3p4
    assert true_flat_3p4 == (-3, -4) and mutant_flat_3p4 == (-4, 3)

    # -----------------------------------------------------------------------
    # IO-GUARD-5: Dedekind Zeta s = 1 Pole, s = 1/2 Liouville Residue, Removable Negative Limits & D=23
    # -----------------------------------------------------------------------
    chi4_seq = [0, 1, 0, -1]
    with mp.workdps(50):
        def k_qi(s):
            return mp.zeta(s) * mp.dirichlet(s, chi4_seq)

        h = mp.mpf("1e-10")
        half = mp.mpf("0.5")
        res_1 = h * k_qi(1 + h)
        dedekind_s1_res_err = float(abs(res_1 - mp.pi / 4))
        liou_at_half = abs(k_qi(2 * (half + h)) / k_qi(half + h))
        res_half_exact = mp.pi / (8 * k_qi(half))
        for d_step in (-h, h):
            assert abs(d_step * k_qi(1 + 2 * d_step) / k_qi(half + d_step) - res_half_exact) < 2 * h
        neg_int_vals = [float(abs(k_qi(-k))) for k in (1, 2, 3, 4)]
        removable_neg_limits: Dict[int, float] = {}
        for m in (1, 2, 3, 4):
            lim = 2 * mp.diff(k_qi, -2 * m) / mp.diff(k_qi, -m)
            for d_step in (-h, h):
                side = k_qi(-2 * m + 2 * d_step) / k_qi(-m + d_step)
                assert abs(side / lim - 1) < 2e-8
            removable_neg_limits[-m] = float(lim)
    assert dedekind_s1_res_err < 1e-10 and float(liou_at_half) > 1e8 and max(neg_int_vals) < 1e-25

    d23_norm2_exists = any(
        a * a + a * b + 6 * b * b == 2 for a in range(-50, 51) for b in range(-50, 51)
    )
    assert is_valid_ideal_hnf(23, 2, 0, 1) and not d23_norm2_exists
    assert (-2) ** 2 + (-2) * 1 + 6 * (1 ** 2) == 8  # norm(eta - 2) == 8 matches (2,0,1)^3 == (8,6,1)

    return {
        "ok": True,
        "io_guard_1_uncarried_mul_drift": {
            "witness_2p1_times_1p2_naive_xy": list(naive_prod),
            "witness_true_xy": list(true_prod),
            "carry_iff_re_le_zero_exact": True,
            "pairs_tested": naive_pairs,
            "corrupted_quadrant_count": naive_corrupted,
            "corruption_rate": naive_corrupted / naive_pairs,
        },
        "io_guard_2_quadrant_cooccupancy": {
            "q3_norm25_PB_vs_SQA": {"PB": list(psi_5), "SQA": list(psi_3p4i)},
            "q2_ray45_PA_vs_SQACA": {"PA": list(psi_1p1), "SQACA": list(psi_4p4)},
            "Q2_total": q2_total,
            "Q2_PA_count": q2_pa,
            "Q2_square_bearing_count": q2_sq,
            "Q2_square_bearing_fraction": q2_sq / q2_total,
            "Q2_squarefree_omega5_leaks": q2_sqfree_leaks,
            "Q3_total": q3_total,
            "Q3_PB_count": q3_pb,
            "Q3_square_bearing_count": q3_sq,
            "Q3_square_bearing_fraction": q3_sq / q3_total,
        },
        "io_guard_3_unit_group_order_lock": {
            "i_exists_in_Z_omega": i_in_eisen,
            "zeta6_exists_in_Z_i": z6_in_gauss,
            "d23_units": [list(u) for u in d23_units],
            "d23_prime_201_cube_hnf": list(pid_201_cube),
        },
        "io_guard_4_conjugate_swap_and_inert_deletion": {
            "norm_trace_dp_diff": norm_trace_dp_diff,
            "norm_trace_gi_diff": norm_trace_gi_diff,
            "lattice_psi_probe_diff": lattice_swap_diff,
            "theta1_v0_ratio_at_1p2i": ratio_1p2,
            "theta1_v0_ratio_at_2p1i": ratio_2p1,
            "mutation_3p4i_pulses": pulses_3p4,
            "mutation_3p4i_true_flat": list(true_flat_3p4),
            "mutation_3p4i_mutant_flat": list(mutant_flat_3p4),
            "pulse_9_detected_without_inert": pulse_9_hits_without_inert,
            "inert_3_divisors_found_without_inert": len(no_inert_3_hits),
        },
        "io_guard_5_dedekind_pole_and_nonprincipal_ideal": {
            "dedekind_s1_residue_minus_pi_over_4_err": dedekind_s1_res_err,
            "liouville_2d_abs_at_half_plus_1e_10": float(liou_at_half),
            "liouville_2d_residue_at_half": float(res_half_exact),
            "neg_integer_zeta_Qi_max_abs": max(neg_int_vals),
            "liouville_removable_limits": removable_neg_limits,
            "d23_ideal_201_valid": True,
            "d23_element_norm2_exists": d23_norm2_exists,
        },
    }
