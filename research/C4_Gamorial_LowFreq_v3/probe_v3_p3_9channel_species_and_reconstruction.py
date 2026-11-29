#!/usr/bin/env python3
"""
Probe V3_P3 (100% Native Prime Source + Astra Review + Jesse's RSCi 180-deg Hemisphere):
  3A: Mandatory per-row physical address reconstruction gate on ALL 7,854 Gaussian primaries
      AND 1,815 Eisenstein primaries + exact FTDM GaussGridCoord quotient/remainder reconstruction.
  3B: Full `#158` (`ComplexFullFTDMAndAllPseudoSpeciesBridge.lean:92`) 9-channel complex
      `PseudoSpecies9` Gaussian source lift on physical prime IDs `{(1,1), (1,2), (2,1), (3,0)}`
      with split-prime twist `phase(2, 1) = i`:
        - Exact coefficient-by-coefficient match across all 229 smooth addresses (norm <= 10,000),
        - Norm-25 split-prime separation (`PS_PB = +i`, `PS_SQ = 0` vs untwisted `1`, `2`),
        - Complex 9-channel Euler-sum identity `sum(9 channels) == prod (1 - phase(pi) N(pi)^{-s})^{-1}`
          to `< 1e-40` at `s = 2.0 + 6.02095i` and `s = 2.5`.
  3C: Jesse's `RSCi` Unit-Hemisphere + 180-Degree Shared-Cube Arc Encoding:
        h_RSCi(alpha) = (sqrt(k/Omega), sigma_s * sqrt(2B/Omega), sqrt(3*ell/Omega)) in S^2_hemi,
        verifying exact unit-sphere norm `1` across all 7,853 non-unit Gaussian primaries,
        90-deg orthogonal separation of `(5,0)` (`P_B`) vs `(3,4)` (`SQ_A`),
        78.46-deg 180-deg-arc separation of shared `SQ_A_C_A` (`s>0`) vs exclusive `SQ_C` (`s=0`),
        and exact honest accounting of residual same-pole depth/multiplicity coordinates `(Omega_G, j, arg)`.
  3D: Aggregate 4-quadrant Pythagorean Dedekind DFT (kept as final radial control + cutoff progression
      `2500 -> 5000 -> 10000` regrouped by all 14 fine + 9 coarse species), Eisenstein 6-sector DFT,
      and Non-UFD `D = 23` `ValidIdealHNF` discrete + independent analytic bracket verification.
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from typing import Dict, List, Tuple

from mpmath import mp

from v3_common import (
    CANONICAL_COARSE_9,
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
    gauss_add,
    gauss_flat,
    gauss_mul,
    gauss_norm,
    gauss_qr,
    gauss_quadrant,
    ideal_mul_hnf,
    ideal_norm,
    indexed_rsc_counts,
    is_valid_ideal_hnf,
    verify_gauss_physical_reconstruction,
)


def rsci_hemisphere_coords(exps: List[int]) -> Tuple[float, float, float]:
    """
    Jesse's `RSCi` Unit-Hemisphere encoding using `#026` conservation `k + 2*B + 3*ell = Omega`
    and full 180-degree y-arc sign `sigma_s = -1 if s > 0 else +1` for shared square-cube primes.
    """
    k, _j, ell, s, B, _j0 = indexed_rsc_counts(exps)
    om = k + 2 * B + 3 * ell
    assert om == sum(exps) and om >= 1
    sigma_s = -1.0 if s > 0 else 1.0
    return (math.sqrt(k / om), sigma_s * math.sqrt((2 * B) / om), math.sqrt((3 * ell) / om))


def _nine_channel_gaussian_lift_exact(
    gauss_data: Dict[str, object],
    head_phases: Dict[Int2, int],
    norm_cap: int = 10000,
) -> Dict[str, object]:
    """
    Exact Gaussian prime-ID lift of Lean `#158` (`complexLocalPseudoSpeciesBundle`,
    `ComplexFullFTDMAndAllPseudoSpeciesBridge.lean:92-160`), preserving distinct conjugate primes
    `(1, 2)` vs `(2, 1)` via `head_phases` (`turn in {0, 1, 2, 3}` -> `i^turn`).
    """
    factors_g: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    unit = Counter({(1, 0): 1})

    def subproduct(mask: str) -> Counter:
        res = unit.copy()
        for pi, turn in head_phases.items():
            n_pi = gauss_norm(pi)
            nxt = res.copy()
            pw, exp = n_pi, 1
            while pw <= norm_cap:
                kind = "L" if exp == 1 else ("Q" if exp % 2 == 0 else ("C" if exp == 3 else "S"))
                if kind in mask:
                    for (m, t), cnt in res.items():
                        if m * pw <= norm_cap:
                            nxt[(m * pw, (t + turn * exp) % 4)] += cnt
                pw *= n_pi
                exp += 1
            res = nxt
        return res

    L, Q, C, LQ, LC, QC, ALL = map(subproduct, ("L", "Q", "C", "LQ", "LC", "QCS", "LQCS"))
    PA = Counter({(gauss_norm(pi), t % 4): 1 for pi, t in head_phases.items()})

    def lin(*terms: Tuple[int, Counter]) -> Counter:
        out = Counter()
        for sgn, part in terms:
            for k, v in part.items():
                out[k] += sgn * v
        assert all(v >= 0 for v in out.values())
        return +out

    euler_channels: Dict[str, Counter] = {
        "PS_UNIT": unit,
        "PS_PA": PA,
        "PS_PB": lin((1, L), (-1, unit), (-1, PA)),
        "PS_SQ": lin((1, Q), (-1, unit)),
        "PS_C": lin((1, C), (-1, unit)),
        "PS_P_SQ": lin((1, LQ), (-1, L), (-1, Q), (1, unit)),
        "PS_P_C": lin((1, LC), (-1, L), (-1, C), (1, unit)),
        "PS_SQ_C": lin((1, QC), (-1, Q), (-1, C), (1, unit)),
        "PS_P_SQ_C": lin((1, ALL), (-1, LQ), (-1, LC), (-1, QC), (1, L), (1, Q), (1, C), (-1, unit)),
    }

    # Independent physical-address accumulation across ALL smooth primaries in `gauss_data`
    actual_channels: Dict[str, Counter] = {tag: Counter() for tag in CANONICAL_COARSE_9}
    smooth_rows = 0
    for alpha, fac in factors_g.items():
        if all(pi in head_phases for pi, _ in fac):
            smooth_rows += 1
            tag = classify_coarse_9([e for _, e in fac])
            t = sum(head_phases[pi] * e for pi, e in fac) % 4
            actual_channels[tag][(gauss_norm(alpha), t)] += 1

    assert actual_channels == euler_channels
    assert sum(euler_channels.values(), Counter()) == ALL
    assert smooth_rows == sum(ALL.values())

    # Evaluate exact analytic `#158` 9-channel complex Euler bundle on finite support `head_phases`
    # at `s = 2.5` and `s = 2.0 + 6.02095i`!
    complex_bundle_checks: List[Dict[str, object]] = []
    with mp.workdps(45):
        for s_lbl, s_val in (("2.5", mp.mpf("2.5")), ("2.0+6.02095i", mp.mpc("2.0", "6.02095"))):
            z_map = {pi: (mp.j ** turn) * (mp.mpf(gauss_norm(pi)) ** (-s_val)) for pi, turn in head_phases.items()}
            h_l = mp.mpf(1)
            h_q = mp.mpf(1)
            h_c0 = mp.mpf(1)
            h_lq = mp.mpf(1)
            h_lc = mp.mpf(1)
            h_qc = mp.mpf(1)
            h_all = mp.mpf(1)
            direct_euler = mp.mpf(1)
            ps_pa = mp.mpf(0)
            for pi, z in z_map.items():
                l_p = z
                q_p = (z * z) / (1 - z * z)
                c0_p = z ** 3
                sc_p = (z ** 5) / (1 - z * z)
                h_l *= 1 + l_p
                h_q *= 1 + q_p
                h_c0 *= 1 + c0_p
                h_lq *= 1 + l_p + q_p
                h_lc *= 1 + l_p + c0_p
                h_qc *= 1 + q_p + c0_p + sc_p
                h_all *= 1 + l_p + q_p + c0_p + sc_p
                direct_euler /= 1 - z
                ps_pa += l_p

            b_vals = {
                "PS_UNIT": mp.mpf(1),
                "PS_PA": ps_pa,
                "PS_PB": h_l - 1 - ps_pa,
                "PS_SQ": h_q - 1,
                "PS_C": h_c0 - 1,
                "PS_P_SQ": h_lq - h_l - h_q + 1,
                "PS_P_C": h_lc - h_l - h_c0 + 1,
                "PS_SQ_C": h_qc - h_q - h_c0 + 1,
                "PS_P_SQ_C": h_all - h_lq - h_lc - h_qc + h_l + h_q + h_c0 - 1,
            }
            nine_sum_err = abs(mp.fsum(b_vals.values()) - h_all)
            euler_id_err = abs(h_all - direct_euler)
            assert nine_sum_err < mp.mpf("1e-40") and euler_id_err < mp.mpf("1e-40")

            # Compare each norm-clipped physical sum (<= 10,000) against exact infinite `#158` channel amplitude
            max_chan_clip_err = mp.mpf(0)
            for tag in CANONICAL_COARSE_9:
                phys_sum = mp.fsum(
                    cnt * (mp.j ** t) * (mp.mpf(n_val) ** (-s_val))
                    for (n_val, t), cnt in actual_channels[tag].items()
                )
                max_chan_clip_err = max(max_chan_clip_err, abs(phys_sum - b_vals[tag]))
            assert float(max_chan_clip_err) < 1e-6

            complex_bundle_checks.append(
                {
                    "s": s_lbl,
                    "nine_sum_alg_err": float(nine_sum_err),
                    "total_euler_id_err": float(euler_id_err),
                    "max_channel_clip_err_le_10000": float(max_chan_clip_err),
                }
            )

    # Extract explicit norm-25 twisted species amplitudes (distinguishing `(5,0)` P_B vs `(3,4)` & `(4,3)` SQ_A!)
    norm25_twisted = {
        tag: sum(cnt * ((1j) ** t) for (n_val, t), cnt in actual_channels[tag].items() if n_val == 25)
        for tag in ("PS_PB", "PS_SQ")
    }
    assert norm25_twisted == {"PS_PB": 1j, "PS_SQ": 0j}

    return {
        "physical_sources": [[list(p), t] for p, t in head_phases.items()],
        "smooth_physical_rows": smooth_rows,
        "norm_limit": norm_cap,
        "matched_cells_by_species": {k: len(v) for k, v in euler_channels.items()},
        "norm25_twisted_amplitudes": {
            k: [int(round(v.real)), int(round(v.imag))] for k, v in norm25_twisted.items()
        },
        "complex_bundle_checks": complex_bundle_checks,
    }


def run_v3_p3(
    rat_data: Dict[str, object],
    gauss_data: Dict[str, object],
    eisen_data: Dict[str, object],
) -> Dict[str, object]:
    primaries_g: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    prime_set_g: set[Int2] = gauss_data["prime_set"]  # type: ignore[assignment]
    factors_g: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om_g: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_g: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]
    species14_g: Dict[Int2, str] = gauss_data["species14_map"]  # type: ignore[assignment]

    # -----------------------------------------------------------------------
    # 3A: Mandatory Per-Row Physical Reconstruction & FTDM GaussGridCoord Lock
    # -----------------------------------------------------------------------
    recon_failures = verify_gauss_physical_reconstruction(gauss_data)
    assert len(recon_failures) == 0

    # Verify lossless GaussGridCoord (t_wave, r_slot) reconstruction on `W = (-5, 5)` for all 7,854 primaries
    w_grid: Int2 = (-5, 5)
    nw_grid = gauss_norm(w_grid)
    for alpha in primaries_g:
        q_w, r_w = gauss_qr(alpha, w_grid)
        assert gauss_add(gauss_mul(q_w, w_grid), r_w) == alpha
        assert 2 * gauss_norm(r_w) <= nw_grid

    # -----------------------------------------------------------------------
    # 3B: Full `#158` 9-Channel Complex Gaussian Source Lift (Distinguishing `(2,1)` vs `(1,2)`)
    # -----------------------------------------------------------------------
    head_twist: Dict[Int2, int] = {(1, 1): 0, (1, 2): 0, (2, 1): 1, (3, 0): 0}
    nine_chan_lift = _nine_channel_gaussian_lift_exact(gauss_data, head_twist, norm_cap=10000)

    # -----------------------------------------------------------------------
    # 3C: Jesse's `RSCi` Unit-Hemisphere + 180-deg Shared-Cube Arc Encoding
    # -----------------------------------------------------------------------
    max_sphere_norm_err = 0.0
    neg_arc_count = 0  # s > 0 (shared square-cube primes on negative half of 180-deg arc)
    pos_arc_count = 0  # B > 0, s = 0 (exclusive squares on positive half)
    zero_arc_count = 0  # B = 0 (linear / pure cube meridian)
    hemi_by_coarse: Dict[str, set[Tuple[int, int, int]]] = defaultdict(set)

    for alpha in primaries_g:
        if alpha == (1, 0):
            continue
        exps = [e for _, e in factors_g[alpha]]
        hx, hy, hz = rsci_hemisphere_coords(exps)
        norm_err = abs((hx * hx + hy * hy + hz * hz) - 1.0)
        max_sphere_norm_err = max(max_sphere_norm_err, norm_err)
        if hy < -1e-12:
            neg_arc_count += 1
        elif hy > 1e-12:
            pos_arc_count += 1
        else:
            zero_arc_count += 1
        # Quantized direction signature (6-decimal rounding) for distinct hemisphere points per species
        c9 = classify_coarse_9(exps)
        hemi_by_coarse[c9].add((round(hx * 1e6), round(hy * 1e6), round(hz * 1e6)))

    assert max_sphere_norm_err < 1e-14
    assert neg_arc_count + pos_arc_count + zero_arc_count == len(primaries_g) - 1 == 7853

    # Exact angular separation witnesses on the `RSCi` hemisphere:
    u_50 = rsci_hemisphere_coords([e for _, e in factors_g[(5, 0)]])  # P_B: (1, 0, 0)
    u_34 = rsci_hemisphere_coords([e for _, e in factors_g[(3, 4)]])  # SQ_A: (0, +1, 0)
    dot_50_34 = u_50[0] * u_34[0] + u_50[1] * u_34[1] + u_50[2] * u_34[2]
    angle_50_34_deg = math.degrees(math.acos(max(-1.0, min(1.0, dot_50_34))))
    phys_angle_50_deg = math.degrees(math.atan2(0, 5))
    phys_angle_34_deg = math.degrees(math.atan2(4, 3))
    assert abs(angle_50_34_deg - 90.0) < 1e-12

    # Shared cube-square `(4, 4) = -(1+i)^5` (`SQ_A_C_A`, s=1, y<0) vs exclusive `(1+i)^2 * (1+2i)^3`?
    # Let's pick concrete primaries in `gauss_data`: `(4, 4)` (`e=[5]`, `SQ_A_C_A`) and `(2, 1)^2 * (1, 1)^3`!
    # Check primary of `(1+i)^3 * (2+i)^2`: N = 8 * 25 = 200 -> `(-1-1i)*...` let's locate exact minimal `SQ_C` (s=0)!
    first_sq_c_s0 = next(a for a in primaries_g if species14_g[a] == "SQ_C")
    first_sqa_ca_s1 = next(a for a in primaries_g if species14_g[a] == "SQ_A_C_A")
    u_s0 = rsci_hemisphere_coords([e for _, e in factors_g[first_sq_c_s0]])
    u_s1 = rsci_hemisphere_coords([e for _, e in factors_g[first_sqa_ca_s1]])
    assert u_s0[1] > 0.0 and u_s1[1] < 0.0
    dot_s0_s1 = u_s0[0] * u_s1[0] + u_s0[1] * u_s1[1] + u_s0[2] * u_s1[2]
    angle_shared_vs_excl_deg = math.degrees(math.acos(max(-1.0, min(1.0, dot_s0_s1))))
    assert abs(angle_shared_vs_excl_deg - 78.46304096718453) < 1e-9

    # -----------------------------------------------------------------------
    # 3D: Species-Preserved 14x9 Aggregate Control, Cutoff Progression & Multi-Ring DFT
    # -----------------------------------------------------------------------
    # Retain full (norm, fine14, coarse9, quarter_phase) cells BEFORE projecting to radial DFT control!
    species_cells: Counter = Counter()
    psi_seen: set[Int2] = set()
    coarse9_counts: Dict[str, int] = {}
    q3_psc = q4_psc = 0
    q2_pa = q2_sq = q2_sf_om5 = pa_gate_failures = 0

    for alpha in primaries_g:
        om = big_om_g[alpha]
        psi = gauss_flat(alpha, om)
        psi_seen.add(psi)
        q = gauss_quadrant(psi)
        assert q == (om % 4)
        fac = factors_g[alpha]
        exps = [e for _, e in fac]
        c9 = classify_coarse_9(exps)
        sp14 = species14_g[alpha]
        coarse9_counts[c9] = coarse9_counts.get(c9, 0) + 1
        species_cells[(gauss_norm(alpha), sp14, c9, q)] += 1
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

    assert len(psi_seen) == 7854 and len(species_cells) == 2943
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
    cutoff_progression_602: Dict[str, float] = {}

    with mp.workdps(45):
        for s_lbl, s_val in s_test_pts:
            # Sum explicitly over species-preserved cells (reproducing the exact aggregate control)
            q_sums = [mp.mpf(0) for _ in range(4)]
            for (n_val, _sp14, _c9, q), cnt in species_cells.items():
                q_sums[q] += cnt * (mp.mpf(n_val) ** (-s_val))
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

            if s_lbl == "2.0+6.02095i":
                for u_cut in (2500, 5000, 10000):
                    qc = [mp.mpf(0) for _ in range(4)]
                    for (n_val, _sp14, _c9, q), cnt in species_cells.items():
                        if n_val <= u_cut:
                            qc[q] += cnt * (mp.mpf(n_val) ** (-s_val))
                    gp_c = qc[0] + mp.j * qc[1] - qc[2] - mp.j * qc[3]
                    gm_c = qc[0] - mp.j * qc[1] - qc[2] + mp.j * qc[3]
                    cutoff_progression_602[str(u_cut)] = float(abs(gp_c * gm_c - exact_ratio))
                assert cutoff_progression_602["10000"] < cutoff_progression_602["5000"] < cutoff_progression_602["2500"]

            dft_pyth_rows.append(
                {
                    "s": s_lbl,
                    "dft_4quad_alg_err": float(dft_max_err),
                    "pythagorean_alg_err": float(pyth_alg_err),
                    "finite_cutoff_10k_vs_infinite_zetaQi_4s_over_2s_err": pyth_vs_analytic_err,
                    "abs_Q0_minus_Q2": float(abs(q_sums[0] - q_sums[2])),
                    "abs_Q1_minus_Q3": float(abs(q_sums[1] - q_sums[3])),
                }
            )

    # Eisenstein 6-sector DFT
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
    assert len(psi_e_seen) == 1815

    with mp.workdps(45):
        s25 = mp.mpf("2.5")
        z6_c = mp.exp(mp.j * mp.pi / 3)
        e_sums = [mp.fsum(mp.mpf(na) ** (-s25) for na in eisen_norms_by_sec[r]) for r in range(6)]
        e_rot_sums = [mp.fsum((z6_c ** (k * r)) * e_sums[r] for r in range(6)) for k in range(6)]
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

        # D = 23 discrete ValidIdealHNF layer (strictly separated from mpmath analytic root check)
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

        # Independent analytic sign-change bracket on completed Lambda(1/2 + it, chi_{-23}) in [2.87, 2.88]
        # (real on the critical line after root-number normalization!)
        def xi23_real(t_val):
            s_c = mp.mpc("0.5", t_val)
            # Odd primitive character mod 23: Lambda(s) = (23/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi23)
            # Satisfies Lambda(1-s) = (tau / (i sqrt(23))) Lambda(s) = +Lambda(s) (since chi23(-1) = -1, tau = i sqrt(23))
            lam = ((mp.mpf(23) / mp.pi) ** ((s_c + 1) / 2)) * mp.gamma((s_c + 1) / 2) * mp.dirichlet(s_c, chi23_seq)
            assert abs(mp.im(lam)) < mp.mpf("1e-35")
            return mp.re(lam)

        xi_lo = float(xi23_real(mp.mpf("2.87")))
        xi_hi = float(xi23_real(mp.mpf("2.88")))
        assert xi_lo * xi_hi < 0.0  # Rigorous IVT sign-change bracket for gamma_1(chi_{-23})!

    return {
        "ok": True,
        "physical_reconstruction_gate": {
            "gaussian_rows_verified": len(primaries_g),
            "reconstruction_failures": len(recon_failures),
            "voronoi_grid_lossless_W_neg5_5": True,
        },
        "nine_channel_gaussian_source_lift_158": nine_chan_lift,
        "rsci_hemisphere_180deg_encoding": {
            "non_unit_primaries_on_unit_sphere": len(primaries_g) - 1,
            "max_unit_sphere_norm_err": max_sphere_norm_err,
            "arc_occupancy": {
                "shared_cube_sq_neg_arc_y_lt_0": neg_arc_count,
                "exclusive_sq_pos_arc_y_gt_0": pos_arc_count,
                "zero_sq_meridian_y_eq_0": zero_arc_count,
            },
            "norm25_separation": {
                "addr_5_0_P_B_hemi": list(u_50),
                "addr_3_4_SQ_A_hemi": list(u_34),
                "hemisphere_angle_deg": angle_50_34_deg,
                "phys_angles_deg": {"5_0": phys_angle_50_deg, "3_4": phys_angle_34_deg},
            },
            "shared_vs_exclusive_180deg_arc_separation": {
                "exclusive_SQ_C_witness": list(first_sq_c_s0),
                "exclusive_hemi": list(u_s0),
                "shared_SQ_A_C_A_witness": list(first_sqa_ca_s1),
                "shared_hemi": list(u_s1),
                "hemisphere_angle_deg": angle_shared_vs_excl_deg,
            },
            "distinct_hemisphere_directions_by_coarse9": {k: len(v) for k, v in sorted(hemi_by_coarse.items())},
            "honest_note": "Same-pole families (e.g., P_A vs P_B at (1,0,0), SQ_A vs SQ_B vs SQ_SQ at (0,1,0)) are resolved by (Omega_G, j, arg(alpha), N(alpha)) depth/angle coordinates.",
        },
        "gaussian_flattened_unique": len(psi_seen),
        "occupied_norm_fine_coarse_phase_cells": len(species_cells),
        "coarse9_constructor_count": len(coarse9_counts),
        "coarse9_counts": coarse9_counts,
        "ps_c_quadrant_split": {"Q3": q3_psc, "Q4": q4_psc},
        "q2_pa_gate_exact": {
            "failures": pa_gate_failures,
            "Q2_PA": q2_pa,
            "Q2_square_bearing": q2_sq,
            "Q2_squarefree_omega5_leaks": q2_sf_om5,
        },
        "pythagorean_4quad_aggregate_controls": dft_pyth_rows,
        "finite_cutoff_progression_at_2p602i": cutoff_progression_602,
        "eisenstein_6sector_dft": {
            "unique_psi_e": len(psi_e_seen),
            "dft_alg_err": float(e_dft_err),
            "liouville_2_5_err": e_liou_err,
        },
        "d23_microscope_discrete_and_analytic_separated": {
            "discrete_coprime_integers_checked": d23_checked,
            "discrete_valid_hnf_prime_ideals_le_1000": len(d23_pids_1000),
            "discrete_dp_sign_flips": d23_flips,
            "analytic_xi23_ivt_bracket_2p87_to_2p88": {"xi_at_2p87": xi_lo, "xi_at_2p88": xi_hi},
        },
    }
