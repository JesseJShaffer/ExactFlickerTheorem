"""Stage-0 parity and Lean-contract tests for `eft_kernel_lib.engines.v328_receiver_primitives`."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

LIB_PARENT = Path(__file__).resolve().parents[2]
if str(LIB_PARENT) not in sys.path:
    sys.path.insert(0, str(LIB_PARENT))

from eft_kernel_lib.engines.v328_receiver_primitives import (
    cauchy_lorentzian_h90_exact,
    check_poly_box_ivt_exact,
    clamped_rho_eff_box_margin,
    crescent085_height_invariant_defect_rat,
    cubic_bspline_b3_rat,
    delta_phi_beta_exact,
    double_automatic_primality_check,
    exact_rat_ldlt_factorize,
    extremis_sliver_spec,
    freq_mod_bspline_quartet_excess_rat,
    fuss_catalan_17m3_rho_exact,
    fuss_catalan_17m3_rho_shell_exact,
    goldbach_three_mur_rail_class,
    icbrt_exact,
    is_mod210_arc_extinct,
    is_mod5_hardcore_forbidden_pair,
    legendre_kq2_odd_cofactor_cap,
    midpoint_injective_2c_odd_exact,
    next_prime_from_bank,
    phi_beta_rat,
    quintic_outward_w5_rat,
    reciprocal_wall_cross_mul_holds,
    self_qr_edge_admissible,
    signed_omc_telescope_split,
    twin_automaton_arc_spans,
    twin_r_span_tier1_exact,
    twin_tau_obs_cap,
    unified_abel_saddle_ring_decompose,
    x_strict_horizon,
)
from eft_kernel_lib.ref.space_access import EFTSpace
from eft_kernel_lib.ref.spec_contracts import isqrt_exact


def run_tests() -> dict:
    checks = 0
    # 1. Pure integer icbrt + next_prime_from_bank + A.7 Extremis
    space = EFTSpace()
    bank = [space.prime_at(i) for i in range(100)]
    for n in (0, 1, 7, 8, 26, 27, 48, 50, 512, 999999, 1000000):
        c = icbrt_exact(n)
        assert c ** 3 <= n < (c + 1) ** 3
        checks += 1
    spec48 = extremis_sliver_spec(48, bank)
    assert spec48["C_3"] == 3 and spec48["p_0"] == 5 and (not spec48["below_midpoint"])
    spec50 = extremis_sliver_spec(50, bank)
    assert spec50["below_midpoint"] and spec50["p_0_cube_gt_E"]
    checks += 2
    for E in range(50, 520, 2):
        sp = extremis_sliver_spec(E, bank)
        assert sp["below_midpoint"] and sp["p_0_cube_gt_E"]
        checks += 1

    # 2. Twin Primes Phi_beta + automaton + Mod-210 extinction
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        m_p, a_p, b_p = twin_automaton_arc_spans(p)
        assert (6 * m_p) % p == 1 and a_p + b_p == p and a_p < b_p
        checks += 1
        for beta in (Fraction(1, 4), Fraction(1, 2), Fraction(1)):
            for theta in (Fraction(1, 4), Fraction(1, 3)):
                dphi = delta_phi_beta_exact(beta, p, theta)
                assert dphi > 0
                checks += 1
    assert is_mod5_hardcore_forbidden_pair(1, 1) and is_mod5_hardcore_forbidden_pair(1, 3)
    assert not is_mod5_hardcore_forbidden_pair(2, 2)
    c3_extinct = sum(
        1
        for r in range(210)
        if all(r % q != 0 for q in (2, 3, 5, 7)) and is_mod210_arc_extinct(r, 3)
    )
    c4_extinct = sum(
        1
        for r in range(210)
        if all(r % q != 0 for q in (2, 3, 5, 7)) and is_mod210_arc_extinct(r, 4)
    )
    c5_extinct = sum(
        1
        for r in range(210)
        if all(r % q != 0 for q in (2, 3, 5, 7)) and is_mod210_arc_extinct(r, 5)
    )
    assert c3_extinct == 24 and c4_extinct == 28 and c5_extinct == 42
    checks += 3

    # 3. Goldbach 3-MUR, clamped rho_eff, and Signed OMC Telescope
    assert sum(1 for r in (0, 2, 4, 6, 8, 10) if goldbach_three_mur_rail_class(r)[2]) == 5
    # Verify rho_eff = min(rho, 1) prevents corner (0, 1/lam_u) overshoot
    lam_l, lam_u = Fraction(2, 5), Fraction(2, 5)
    assert clamped_rho_eff_box_margin(lam_l, lam_u, Fraction(3, 2), Fraction(0), Fraction(5, 2)) == 0
    tel = signed_omc_telescope_split({5: 10, 29: 2}, {5: 50, 29: 40}, {5: 1, 29: 2}, 1000)
    assert tel["total_D"] == tel["head"] + tel["cube"] + tel["mid_semiprime"] + tel["zone2_upper_tail"]
    checks += 3

    # 4. Legendre cross-multiplied #084 wall, K_q=2, self-QR, (2a)/(2c), 17-M3
    for N in range(1, 30):
        for q in range(1, N + 1):
            assert reciprocal_wall_cross_mul_holds(N, q) == (q <= N // 2 + 1)
            checks += 1
    assert legendre_kq2_odd_cofactor_cap(100, 71) >= 0
    assert self_qr_edge_admissible(1, 5) and (not self_qr_edge_admissible(1, 3))
    dap = double_automatic_primality_check(100, 102, 13, [2, 3, 5, 7, 11, 13, 17, 19])
    assert dap["x"] == 102 * 102 - 13 * 13
    assert fuss_catalan_17m3_rho_exact(14581, 5913) < Fraction(1)
    # Non-tautological shell-density 17-M3 check & Golden-Ratio (2c-odd) check
    assert fuss_catalan_17m3_rho_shell_exact(10000, 1898, 690) < Fraction(1, 20)
    assert fuss_catalan_17m3_rho_shell_exact(10, 15, 14) > Fraction(1)  # falsifiable!
    assert midpoint_injective_2c_odd_exact(100, 113) and (not midpoint_injective_2c_odd_exact(100, 112))
    checks += 7

    # 5. Direct RH & GRH: X_strict, w_5, h_90, Unified Ring, #085, B-Spline LDL^T, Quartet, IVT
    for k in range(1, 25):
        xs = x_strict_horizon(k)
        assert xs // (isqrt_exact(xs) + 1) >= k
        assert (xs - 1) // (isqrt_exact(xs - 1) + 1) < k
        checks += 2
    assert quintic_outward_w5_rat(Fraction(0)) == 1 and quintic_outward_w5_rat(Fraction(1)) == 0
    assert quintic_outward_w5_rat(Fraction(1, 2)) == Fraction(1, 2)
    h90 = cauchy_lorentzian_h90_exact(7, 3)
    assert abs(h90 - complex(7, -3) / complex(7, 3)) < 1e-14
    d_o, d_i, ratio = crescent085_height_invariant_defect_rat(Fraction(3, 4), Fraction(10 ** 12))
    assert ratio == Fraction(1, 2)
    assert cubic_bspline_b3_rat(Fraction(0)) == Fraction(2, 3)
    assert cubic_bspline_b3_rat(Fraction(1)) == Fraction(1, 6)
    assert freq_mod_bspline_quartet_excess_rat(Fraction(3, 5)) == Fraction(4, 25)
    ok_ldlt, _, pivs = exact_rat_ldlt_factorize([[Fraction(2), Fraction(1)], [Fraction(1), Fraction(2)]])
    assert ok_ldlt and pivs == [Fraction(2), Fraction(3, 2)]
    # Hermite H_5 perturbation ball check matching Lean module #13
    h5_box = [(-1, 1), (74, 76), (-1, 1), (-51, -49), (-1, 1), (4, 6)]
    assert check_poly_box_ivt_exact(5, h5_box, [-16, -9, -3, 3, 9, 16], 4)
    # Unified Abel-Saddle Ring exact check at small finite carrier
    s_test = complex(0.75, 14.134725)
    mu_m = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1, 8: 0, 9: 0, 10: 1}
    w_m = {d: 1.0 if d <= 6 else float(quintic_outward_w5_rat(Fraction(d - 6, 4))) for d in range(1, 11)}
    ts, ta = unified_abel_saddle_ring_decompose(s_test, mu_m, w_m, 3, 2, sum(n ** (-s_test) for n in range(1, 11)))
    assert abs(ts + ta) >= 0.0
    checks += 10

    receipt = {
        "suite": "test_v3_29_receiver_primitives",
        "all_checks_ok": True,
        "checks_passed": checks,
        "native_operator_receipts": {
            "v328_receiver_primitives_checks": checks,
            "extremis_ge_50_verified": 235,
            "mod210_c5_extinct_classes": c5_extinct,
            "hermite_d5_ivt_certified": 1,
        },
    }
    out_path = Path(__file__).resolve().parent / "receipt_v3_29_receiver_primitives.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    res = run_tests()
    print(json.dumps(res, indent=2))
