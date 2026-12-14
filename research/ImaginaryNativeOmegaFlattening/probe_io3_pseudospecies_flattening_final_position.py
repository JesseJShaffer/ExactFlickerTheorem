#!/usr/bin/env python3
"""
Probe IO3: PseudoSpecies Ring Flattening (Psi_G(alpha) = i^{Omega_G(alpha)} * alpha)
and Final-Position Accounting on Q1(Z[i]) up to Norm 10,000.
"""

from __future__ import annotations

import math
from typing import Dict, List

from io_common import (
    Int2,
    b_pulse_gauss,
    classify_coarse_9,
    classify_exact_species_14,
    gauss_add,
    gauss_dehydrate_rsc,
    gauss_div_exact,
    gauss_mul,
    gauss_norm,
    gauss_pow,
    gauss_primary_decompose,
    gauss_qr,
    gauss_quadrant,
    gauss_rotor,
    indexed_rsc_counts,
)


def run_probe_io3(gauss_data: Dict[str, object]) -> Dict[str, object]:
    u_bound: int = gauss_data["u_bound"]  # type: ignore[assignment]
    sqrt_u = math.isqrt(u_bound)
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]

    # 3A & 3B: Triadic RSC flattening, global injectivity, quadrant decoding & species census
    triadic_failures = 0
    decode_failures = 0
    above_sqrt_k0_failures = 0
    composite_k0_species = {"SQ_A", "SQ_B", "SQ_SQ", "C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "SQ_C"}

    psi_by_alpha: Dict[Int2, Int2] = {}
    quadrant_totals: Dict[int, int] = {0: 0, 1: 0, 2: 0, 3: 0}
    quadrant_species_14: Dict[int, Dict[str, int]] = {0: {}, 1: {}, 2: {}, 3: {}}
    quadrant_coarse_9: Dict[int, Dict[str, int]] = {0: {}, 1: {}, 2: {}, 3: {}}

    for alpha in primaries:
        fac = factors_map[alpha]
        exps = [e for _, e in fac]
        om_g = big_om[alpha]
        k_g, _, ell_g, _, b_g, _ = indexed_rsc_counts(exps)
        u_rsc, r_g, s_g, c_g = gauss_dehydrate_rsc(alpha, fac)

        term_r = gauss_mul(gauss_rotor(k_g), r_g)
        term_s = gauss_mul(gauss_rotor(b_g), s_g)
        term_c = gauss_mul(gauss_rotor(ell_g), c_g)
        triadic_psi = gauss_mul(
            gauss_mul(gauss_mul(term_r, gauss_pow(term_s, 2)), gauss_pow(term_c, 3)),
            u_rsc,
        )
        psi = gauss_mul(gauss_rotor(om_g), alpha)
        if triadic_psi != psi:
            triadic_failures += 1

        u_dec, p_dec = gauss_primary_decompose(psi)
        quad = gauss_quadrant(psi)
        if u_dec != gauss_rotor(om_g) or p_dec != alpha or quad != (om_g % 4):
            decode_failures += 1

        psi_by_alpha[alpha] = psi
        sp14 = classify_exact_species_14(exps)
        sp9 = classify_coarse_9(exps)
        quadrant_totals[quad] += 1
        quadrant_species_14[quad][sp14] = quadrant_species_14[quad].get(sp14, 0) + 1
        quadrant_coarse_9[quad][sp9] = quadrant_coarse_9[quad].get(sp9, 0) + 1

        if fac and gauss_norm(fac[-1][0]) > sqrt_u and sp14 in composite_k0_species:
            above_sqrt_k0_failures += 1

    unique_psi_count = len(set(psi_by_alpha.values()))
    injective_100pct = unique_psi_count == len(primaries)
    assert triadic_failures == 0 and decode_failures == 0 and injective_100pct and above_sqrt_k0_failures == 0

    # 3C: Carry-corrected final-position multiplication over > 20,000 primary pairs
    small_185 = [a for a in primaries if gauss_norm(a) <= 185]
    mul_pairs_checked = 0
    mul_carry_i_count = 0
    mul_in_10k_checked = 0
    mul_failures = 0

    for a in small_185:
        psi_a = psi_by_alpha[a]
        om_a = big_om[a]
        for b in small_185:
            psi_b = psi_by_alpha[b]
            om_b = big_om[b]
            prod_ab = gauss_mul(a, b)
            u_cof, gamma = gauss_primary_decompose(prod_ab)
            if u_cof == (0, 1):
                mul_carry_i_count += 1
            elif u_cof != (1, 0):
                mul_failures += 1

            psi_prod = gauss_div_exact(gauss_mul(psi_a, psi_b), u_cof)
            assert psi_prod is not None
            u_p, p_p = gauss_primary_decompose(psi_prod)
            q_p = gauss_quadrant(psi_prod)
            if p_p != gamma or u_p != gauss_rotor(om_a + om_b) or q_p != ((om_a + om_b) % 4):
                mul_failures += 1
            if gamma in psi_by_alpha:
                mul_in_10k_checked += 1
                if psi_prod != psi_by_alpha[gamma]:
                    mul_failures += 1
            mul_pairs_checked += 1

    assert mul_pairs_checked >= 20000 and mul_failures == 0

    # 3D: Voronoi 4-coordinate wave transport (t_wave, r_slot, u_cof, rem) on W = (-5, 5), N(W) = 50
    w_base: Int2 = (-5, 5)
    wheel_primes: List[Int2] = [(1, 1), (1, 2), (2, 1)]
    voronoi_checks = 0
    voronoi_failures = 0
    coprime_wheel_checks = 0

    for a in primaries:
        if gauss_norm(a) > 2000:
            break
        z = psi_by_alpha[a]
        t_wave, r_slot = gauss_qr(z, w_base)
        u_cof, rem = gauss_primary_decompose(r_slot) if r_slot != (0, 0) else ((1, 0), (0, 0))
        if gauss_add(gauss_mul(t_wave, w_base), gauss_mul(u_cof, rem)) != z:
            voronoi_failures += 1
        if 2 * gauss_norm(r_slot) > gauss_norm(w_base):
            voronoi_failures += 1
        u_z, a_rec = gauss_primary_decompose(z)
        if u_z != gauss_rotor(big_om[a]) or a_rec != a:
            voronoi_failures += 1
        if all(b_pulse_gauss(wp, a) == 0 for wp in wheel_primes):
            coprime_wheel_checks += 1
            if r_slot == (0, 0) or any(b_pulse_gauss(wp, r_slot) == 1 for wp in wheel_primes):
                voronoi_failures += 1
        voronoi_checks += 1

    assert voronoi_failures == 0

    return {
        "ok": True,
        "u_bound": u_bound,
        "primaries_checked": len(primaries),
        "unique_final_positions": unique_psi_count,
        "injective_100pct": injective_100pct,
        "triadic_rsc_flattening_failures": triadic_failures,
        "quadrant_decode_failures": decode_failures,
        "above_sqrt_u_k0_extinction_failures": above_sqrt_k0_failures,
        "quadrant_totals": {f"Q{q + 1}": quadrant_totals[q] for q in range(4)},
        "quadrant_species_14": {f"Q{q + 1}": quadrant_species_14[q] for q in range(4)},
        "quadrant_coarse_9": {f"Q{q + 1}": quadrant_coarse_9[q] for q in range(4)},
        "mul_pairs_checked": mul_pairs_checked,
        "mul_independent_in_10k_checked": mul_in_10k_checked,
        "mul_carry_i_count": mul_carry_i_count,
        "mul_carry_i_rate": mul_carry_i_count / mul_pairs_checked,
        "mul_failures": mul_failures,
        "voronoi_checks": voronoi_checks,
        "voronoi_coprime_checks": coprime_wheel_checks,
        "voronoi_failures": voronoi_failures,
    }
