"""Stage-0 parity & Lean-contract tests for `eft_kernel_lib.engines.v329_receiver_primitives`."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

LIB_PARENT = Path(__file__).resolve().parents[2]
if str(LIB_PARENT) not in sys.path:
    sys.path.insert(0, str(LIB_PARENT))

from eft_kernel_lib.engines.v328_receiver_primitives import fuss_catalan_17m3_rho_shell_exact
from eft_kernel_lib.engines.v329_receiver_primitives import (
    b4_burau_coalescence_energy,
    backward_abel2_weights,
    crt_four_point_neg_assoc_factor_rat,
    dipole_bandwidth_threshold_float,
    extremis_dual_xy_gram_decompose_rat,
    extremis_weighted_gram_energy_rat,
    golden_ratio_q_band,
    head_coset_phase_table,
    hermite_prob_int_coeffs,
    is_mod35_triple_admissible,
    phase_clipped_midpoint_injective,
    rank_local_burau_gap_envelope,
    select_contained_wave_frames,
    survival_tail_nqd_from_gaps,
    v_pole_project_matrix_rat,
    w_orth_lag1_cov_rat,
    w_orth_value_rat,
    weil_quartet_excess_vs_bspline_guard,
)


def run_tests() -> dict:
    checks = 0

    # 1. Twin Primes: w_orth, Mod-35 63/125 extinction, 4-pt CRT neg assoc, Palm NQD
    for q in (5, 7, 11, 13, 17, 19, 23):
        assert sum(w_orth_value_rat(q, k, 1) for k in range(q)) == 0
        assert w_orth_lag1_cov_rat(q) == Fraction(-4, q * q)
        checks += 2
    for q in (11, 13, 17, 19, 23, 29):
        fac = crt_four_point_neg_assoc_factor_rat(q)
        assert Fraction(0) < fac < Fraction(1)
        checks += 1
    forbidden_35 = sum(
        1
        for d0 in range(1, 6)
        for d1 in range(1, 6)
        for d2 in range(1, 6)
        if not is_mod35_triple_admissible(d0, d1, d2)
    )
    assert forbidden_35 == 63
    # Mod-35 exact torus (6k±1 slots surviving 5 and 7: period 35, 15 survivors)
    s35 = [k for k in range(35) if (k % 5 not in (1, 4)) and (k % 7 not in (1, 6))]
    gaps35 = [
        (s35[(i + 1) % len(s35)] - s35[i]) % 35 for i in range(len(s35))
    ]
    nqd35 = survival_tail_nqd_from_gaps(gaps35, 4, 4)
    assert nqd35["n_gaps"] == 15 and nqd35["pairs_checked"] > 0
    checks += 2

    # 2. Goldbach: Dual (x, y) exact identity & H2 guard on shielded q | E
    s_ext = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    E_test = 1000
    q_unsh = [7, 11, 13, 17, 19, 23, 29, 31]
    dual = extremis_dual_xy_gram_decompose_rat(s_ext, E_test, q_unsh)
    assert dual["diagonal_part"] + dual["off_diagonal_part"] == dual["total_E169_w"]
    assert dual["total_E169_w"] >= 0 and dual["diagonal_part"] > 0
    # Weighted q^(1/2) rational approx
    w_q = {q: Fraction(q, 10) for q in q_unsh}
    dual_w = extremis_dual_xy_gram_decompose_rat(s_ext, E_test, q_unsh, w_q)
    assert dual_w["diagonal_part"] + dual_w["off_diagonal_part"] == dual_w["total_E169_w"]
    # H2 shielded guard must reject q=5 dividing E=1000
    rejected = False
    try:
        extremis_dual_xy_gram_decompose_rat(s_ext, E_test, [5, 7])
    except ValueError:
        rejected = True
    assert rejected
    # Verify extremis_weighted_gram_energy_rat matches dual total
    hits = {q: sum(1 for x in s_ext if (E_test - x) % q == 0) for q in q_unsh}
    assert extremis_weighted_gram_energy_rat(hits, len(s_ext)) == dual["total_E169_w"]
    checks += 5

    # 3. Legendre & SW1 Tail-9 Primitives: Golden band, head_coset_phase_table,
    #    phase_clipped_midpoint_injective, rank_local_burau_gap_envelope, dead-frame guard
    q_lo, q_hi = golden_ratio_q_band(1000)
    assert 617 <= q_lo <= 619 and 1617 <= q_hi <= 1619
    r30 = [r for r in range(30) if r % 2 and r % 3 and r % 5]
    pt30 = head_coset_phase_table(30, r30)
    assert len(pt30) == 30 and pt30[0][1] == 2 and pt30[1][1] == 6
    # Non-zero mod-3 midpoints on W=30 have minimum spacing g_30(m) >= 6 when allowed
    assert all(g >= 6 for m, (hs, g) in enumerate(pt30) if (m % 3 != 0) and hs)
    # Phase clipping check vs N=100, frame [10001, 10030] (width 30)
    assert phase_clipped_midpoint_injective(101, 10001, 10030, 2)
    frames = select_contained_wave_frames(100, 30)
    assert frames[0] == (10001, 10030, 333, 11) and all(10001 <= l <= u <= 10200 for l, u, _, _ in frames)
    # Rank-local Burau gap envelope: global sum saturates (5 >= 4) yet block 0 has surplus (2 > 1)!
    env = rank_local_burau_gap_envelope(
        101, 130, [103, 107, 119, 127], [(101, 115), (116, 130)], [1, 4]
    )
    assert env["is_live"] and env["G_cap"] < env["dead_span"] and env["deficits"] == [1, 0]
    assert b4_burau_coalescence_energy(101, 130, [103, 107, 119, 127]) == (
        3**2 + 4**2 + 12**2 + 8**2 + 4**2
    )
    # Verify LEG-GUARD-SW1-FC-DEAD-FRAME: dead A=6 frame at N=23 [530, 535] has rho = 3/16 < 1
    # (using SW1 formula 27 * r * min(r, K) / (4 * A^2) with A=6, r=2, K=2 -> 27*4/144 = 3/4,
    #  and full-shell 2*N formula fuss_catalan_17m3_rho_shell_exact(23, 2, 2) < 1)
    assert fuss_catalan_17m3_rho_shell_exact(23, 2, 2) < Fraction(1)
    checks += 8

    # 4. Direct RH & Global GRH: Hermite ODE, Abel-2, V_pole 3x3, GRH-GUARD-SW1-WEIL-FACTOR
    for d in range(1, 11):
        c = hermite_prob_int_coeffs(d)
        # Check He''(x) - x He'(x) + d He(x) = 0 coefficientwise
        for k in range(d + 1):
            he_k = c[k]
            x_he_p = k * c[k]
            he_pp = (k + 2) * (k + 1) * c[k + 2] if k + 2 <= d else 0
            assert he_pp - x_he_p + d * he_k == 0
        checks += 1
    # Backward Abel-2 telescoping identity: sum_i a_i w_i == sum_i B_i (Delta^2_b w)_i
    a_seq = [Fraction(k + 1) for k in range(6)]
    w_seq = [Fraction(1, k + 2) for k in range(6)]
    d2w = backward_abel2_weights(w_seq)
    A1 = [sum(a_seq[: i + 1]) for i in range(6)]
    B2 = [sum(A1[: i + 1]) for i in range(6)]
    assert sum(a * w for a, w in zip(a_seq, w_seq)) == sum(b * dw for b, dw in zip(B2, d2w))
    # V_pole 3x3 exact projection (matches weilBSpline3x3_vPole_posDef_vs_unproj_negPivot)
    G3 = [
        [Fraction(2, 3), Fraction(1, 6), Fraction(0)],
        [Fraction(1, 6), Fraction(2, 3), Fraction(1, 6)],
        [Fraction(0), Fraction(1, 6), Fraction(2, 3)],
    ]
    G3_unproj = [[G3[i][j] - Fraction(1) for j in range(3)] for i in range(3)]
    vp = v_pole_project_matrix_rat(G3_unproj, [Fraction(1), Fraction(1), Fraction(1)])
    assert vp["all_positive"] and vp["dim_V_pole"] == 2
    # GRH-GUARD-SW1-WEIL-FACTOR: 262,144 ratio exact
    e_six, e_weil = weil_quartet_excess_vs_bspline_guard(Fraction(3, 5))
    assert e_six == Fraction(4, 25) and e_six == Fraction(262144) * e_weil
    assert dipole_bandwidth_threshold_float(0.6, 1.0, 1.0) > 0.0
    checks += 4

    return {"passed": True, "checks": checks}


if __name__ == "__main__":
    res = run_tests()
    print(json.dumps(res, sort_keys=True))
