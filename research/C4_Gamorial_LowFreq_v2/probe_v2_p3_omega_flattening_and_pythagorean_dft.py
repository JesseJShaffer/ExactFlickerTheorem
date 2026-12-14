#!/usr/bin/env python3
"""
Probe V2_P3 (100% Native Prime Source):
  3A: Flattened Ring 4-Quadrant DFT & Pythagorean Dedekind Identity (`Psi_G` from `b_pulse_gauss`),
      canonical 9-way `PseudoSpecies9` (`PS_C` unified) + explicit `Q2 ^ (Omega_G = 1)` `P_A` gate.
  3B: Eisenstein 6-Sector Flattened DFT (`Psi_E` from `b_pulse_eisen`).
  3C: Non-UFD `D = 23` `ValidIdealHNF` Microscope driven strictly by `b_pulse_z` + explicit
      `ValidIdealHNF 23` prime ideals (zero `%`, zero `chi23` norm-only shortcut).
"""

from __future__ import annotations

from typing import Dict, List, Tuple

from mpmath import mp

from v2_common import (
    HNF3,
    Int2,
    b_pulse_z,
    chi23,
    classify_coarse_9,
    d23_prime_ideals_of_p,
    d23_prime_ideals_up_to,
    eisen_mul,
    eisen_norm,
    eisen_primary_decompose,
    eisen_rotor,
    gauss_flat,
    gauss_norm,
    gauss_quadrant,
    ideal_mul_hnf,
    ideal_norm,
    is_valid_ideal_hnf,
)


def run_v2_p3(
    rat_data: Dict[str, object],
    gauss_data: Dict[str, object],
    eisen_data: Dict[str, object],
) -> Dict[str, object]:
    primaries_g: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    prime_set_g: set[Int2] = gauss_data["prime_set"]  # type: ignore[assignment]
    factors_g: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om_g: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_g: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # 3A: Flattened Ring 4-Quadrant DFT & Pythagorean Dedekind Identity
    # -----------------------------------------------------------------------
    norms_by_quad: List[List[int]] = [[], [], [], []]
    psi_seen: set[Int2] = set()
    coarse9_counts: Dict[str, int] = {}
    q3_psc = 0
    q4_psc = 0
    q2_pa = q2_sq = q2_sf_om5 = 0
    pa_gate_failures = 0

    for alpha in primaries_g:
        om = big_om_g[alpha]
        psi = gauss_flat(alpha, om)
        psi_seen.add(psi)
        q = gauss_quadrant(psi)
        assert q == (om % 4)
        norms_by_quad[q].append(gauss_norm(alpha))

        fac = factors_g[alpha]
        exps = [e for _, e in fac]
        c9 = classify_coarse_9(exps)
        coarse9_counts[c9] = coarse9_counts.get(c9, 0) + 1
        if c9 == "PS_C":
            if q == 2:
                q3_psc += 1
            elif q == 3:
                q4_psc += 1

        is_pa_gate = (q == 1) and (om == 1)
        is_lpf_self = bool(fac) and (fac[0][0] == alpha) and (fac[0][1] == 1) and (len(fac) == 1)
        if not (is_pa_gate == (alpha in prime_set_g) == is_lpf_self):
            pa_gate_failures += 1

        if q == 1:
            if is_pa_gate:
                q2_pa += 1
            elif mobius_g[alpha] == 0:
                q2_sq += 1
            else:
                q2_sf_om5 += 1

    assert len(psi_seen) == len(primaries_g) == 7854
    assert len(coarse9_counts) == 9 and coarse9_counts["PS_C"] == 11 and q3_psc == 3 and q4_psc == 8
    assert pa_gate_failures == 0 and q2_pa == 1232 and q2_sq == 592 and q2_sf_om5 == 5

    chi4_seq = [0, 1, 0, -1]
    s_test_pts = [
        ("2.0", mp.mpf("2.0")),
        ("2.5", mp.mpf("2.5")),
        ("2.0+3i", mp.mpc("2.0", "3.0")),
        ("2.0+6.02095i", mp.mpc("2.0", "6.02095")),
    ]
    dft_pyth_rows: List[Dict[str, object]] = []
    with mp.workdps(45):
        for s_lbl, s_val in s_test_pts:
            q_sums = [mp.fsum(mp.mpf(na) ** (-s_val) for na in norms_by_quad[r]) for r in range(4)]
            z0 = q_sums[0] + q_sums[1] + q_sums[2] + q_sums[3]
            z2 = q_sums[0] - q_sums[1] + q_sums[2] - q_sums[3]
            gp = q_sums[0] + mp.j * q_sums[1] - q_sums[2] - mp.j * q_sums[3]
            gm = q_sums[0] - mp.j * q_sums[1] - q_sums[2] + mp.j * q_sums[3]

            dft_max_err = mp.mpf(0)
            for r in range(4):
                qr_rec = (z0 + ((-1) ** r) * z2 + ((-mp.j) ** r) * gp + (mp.j ** r) * gm) / 4
                dft_max_err = max(dft_max_err, abs(q_sums[r] - qr_rec))
            assert dft_max_err < mp.mpf("1e-40")

            pyth_lhs = (q_sums[0] - q_sums[2]) ** 2 + (q_sums[1] - q_sums[3]) ** 2
            pyth_alg_err = abs(pyth_lhs - gp * gm)
            assert pyth_alg_err < mp.mpf("1e-40")

            z_qi_2s = mp.zeta(2 * s_val) * mp.dirichlet(2 * s_val, chi4_seq)
            z_qi_4s = mp.zeta(4 * s_val) * mp.dirichlet(4 * s_val, chi4_seq)
            exact_ratio = z_qi_4s / z_qi_2s
            pyth_vs_analytic_err = float(abs(pyth_lhs - exact_ratio))
            tol_an = 2e-4 if mp.re(s_val) == 2 else 2e-6
            assert pyth_vs_analytic_err < tol_an

            dft_pyth_rows.append(
                {
                    "s": s_lbl,
                    "dft_4quad_alg_err": float(dft_max_err),
                    "pythagorean_alg_err": float(pyth_alg_err),
                    "pythagorean_vs_zetaQi_4s_over_2s_err": pyth_vs_analytic_err,
                    "abs_Q0_minus_Q2": float(abs(q_sums[0] - q_sums[2])),
                    "abs_Q1_minus_Q3": float(abs(q_sums[1] - q_sums[3])),
                }
            )

    # -----------------------------------------------------------------------
    # 3B: Eisenstein 6-Sector DFT (`b_pulse_eisen`)
    # -----------------------------------------------------------------------
    primaries_e: List[Int2] = eisen_data["primaries"]  # type: ignore[assignment]
    big_om_e: Dict[Int2, int] = eisen_data["big_omega_map"]  # type: ignore[assignment]
    eisen_norms_by_sec: List[List[int]] = [[] for _ in range(6)]
    psi_e_seen: set[Int2] = set()
    for alpha in primaries_e:
        om_e = big_om_e[alpha]
        psi_e = eisen_mul(eisen_rotor(om_e), alpha)
        psi_e_seen.add(psi_e)
        sec, _, _ = eisen_primary_decompose(psi_e)
        assert sec == (om_e % 6)
        eisen_norms_by_sec[sec].append(eisen_norm(alpha))
    assert len(psi_e_seen) == len(primaries_e) == 1815

    with mp.workdps(45):
        s25 = mp.mpf("2.5")
        z6_c = mp.exp(mp.j * mp.pi / 3)
        e_sums = [mp.fsum(mp.mpf(na) ** (-s25) for na in eisen_norms_by_sec[r]) for r in range(6)]
        e_rot_sums = [
            mp.fsum((z6_c ** (k * r)) * e_sums[r] for r in range(6)) for k in range(6)
        ]
        e_dft_err = mp.mpf(0)
        for r in range(6):
            er_rec = mp.fsum((z6_c ** (-k * r)) * e_rot_sums[k] for k in range(6)) / 6
            e_dft_err = max(e_dft_err, abs(e_sums[r] - er_rec))
        assert e_dft_err < mp.mpf("1e-40")

        chi3_seq = [0, 1, -1]
        e_liou_sum = mp.fsum(((-1) ** r) * e_sums[r] for r in range(6))
        e_liou_exact = (mp.zeta(5) * mp.dirichlet(5, chi3_seq)) / (mp.zeta(s25) * mp.dirichlet(s25, chi3_seq))
        e_liou_err = float(abs(e_liou_sum - e_liou_exact))
        assert e_liou_err < 1e-5

        # -------------------------------------------------------------------
        # 3C: Non-UFD D = 23 ValidIdealHNF Microscope (Pure `b_pulse_z` + ValidIdealHNF)
        # -------------------------------------------------------------------
        rat_primes: List[int] = rat_data["primes"]  # type: ignore[assignment]
        rat_factors: Dict[int, List[Tuple[int, int]]] = rat_data["factors_map"]  # type: ignore[assignment]
        pid_by_p = {p: d23_prime_ideals_of_p(p) for p in rat_primes if p <= 200}

        d23_checked = 0
        for n in range(1, 201):
            if b_pulse_z(23, n) == 1:
                continue
            facs: List[HNF3] = []
            for p, e in rat_factors[n]:
                for _ in range(e):
                    facs.extend(pid_by_p[p])
            cur: HNF3 = (1, 0, 1)
            for pid in facs:
                cur = ideal_mul_hnf(23, cur, pid)
            assert cur == (n, 0, n)
            assert (1 if len(facs) % 2 == 0 else -1) == chi23(n)
            d23_checked += 1
        assert d23_checked == 192

        # Explicit `ValidIdealHNF 23` prime ideal list up to ideal norm 1,000
        d23_pids_1000: List[HNF3] = d23_prime_ideals_up_to(1000, rat_primes)
        assert all(is_valid_ideal_hnf(23, *pid) for pid in d23_pids_1000)

        chi23_seq = [chi23(r) for r in range(23)]
        z_q23_2 = mp.zeta(2) * mp.dirichlet(2, chi23_seq)
        prod_23 = mp.mpf(1)
        dp_prev = z_q23_2 - 1 / z_q23_2
        d23_flips = 0
        for pid in d23_pids_1000:
            n_pid = ideal_norm(pid)
            prod_23 *= (1 - mp.mpf(n_pid) ** (-2)) ** 2
            dp_cur = z_q23_2 * prod_23 - 1 / z_q23_2
            if dp_cur <= 0 or not (dp_cur < dp_prev):
                d23_flips += 1
            dp_prev = dp_cur
        assert d23_flips == 0

        rho1_chi23 = mp.findroot(lambda s: mp.dirichlet(s, chi23_seq), mp.mpc("0.5", "2.87134"))
        l_at_rho1_23 = float(abs(mp.dirichlet(rho1_chi23, chi23_seq)))
        assert l_at_rho1_23 < 1e-25

    return {
        "ok": True,
        "gaussian_flattened_unique": len(psi_seen),
        "coarse9_constructor_count": len(coarse9_counts),
        "coarse9_counts": coarse9_counts,
        "ps_c_quadrant_split": {"Q3": q3_psc, "Q4": q4_psc},
        "q2_pa_gate_exact": {
            "failures": pa_gate_failures,
            "Q2_PA": q2_pa,
            "Q2_square_bearing": q2_sq,
            "Q2_squarefree_omega5_leaks": q2_sf_om5,
        },
        "pythagorean_4quad_dft_checks": dft_pyth_rows,
        "eisenstein_6sector_dft": {
            "unique_psi_e": len(psi_e_seen),
            "dft_alg_err": float(e_dft_err),
            "liouville_2_5_err": e_liou_err,
        },
        "d23_microscope": {
            "coprime_integers_checked": d23_checked,
            "valid_hnf_prime_ideals_up_to_1000": len(d23_pids_1000),
            "dp_sign_flips": d23_flips,
            "chi23_gamma1": float(mp.im(rho1_chi23)),
            "abs_L_at_rho1_chi23": l_at_rho1_23,
        },
    }
