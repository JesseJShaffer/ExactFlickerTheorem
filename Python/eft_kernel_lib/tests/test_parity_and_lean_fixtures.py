"""Full Parity & Lean 4.36 Fixture Verification Suite for `eft_kernel_lib` (`v3.22-research`).

Verifies:
1. Bit-for-bit equality between C++17 `10M` Precomputed Spaces #1 & #2 and pure-Python `ref/`.
2. Exact Dirichlet internal-zero conservation (`142,725,365` at `10,000,000`) & `pi(10^7) = 664,579`.
3. Parity of C++17 `NativeEFTKernels` against pure-Python reference engines.
4. All canonical Lean 4.36, 9-variant OMC, Window-Selection, Discrepancy, T5, Burau/TDM,
   Catalan 13-family, Pincer mod-420, 2D Geode, and `P37-D` Newtonian Jet fixtures.
"""
from __future__ import annotations

import json
import sys
import time
from dataclasses import asdict
from pathlib import Path
from typing import Any, Dict, List

LIB_PARENT = Path(__file__).resolve().parents[2]
if str(LIB_PARENT) not in sys.path:
    sys.path.insert(0, str(LIB_PARENT))

from eft_kernel_lib.engines.flicker_engine import FlickerEngine
from eft_kernel_lib.engines.newtonian_transforms import NewtonianTransformEngine
from eft_kernel_lib.engines.omc_mur_shield import OMCMURShieldEngine
from eft_kernel_lib.engines.shadow_wave_burau import ShadowWaveBurauEngine
from eft_kernel_lib.engines.species_filters import SpeciesFilterEngine
from eft_kernel_lib.native.loader import NativeEFTKernels
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    omc_defect,
    omc_defect_decode,
    prime_ex_carry_pair,
    prime_ex_cube_tower,
    prime_ex_encode6,
    qr_complement_borrow,
    reciprocal_quotient_rail,
)
from eft_kernel_lib.ref.spec_contracts import (
    LEAN_SPEC_REGISTRY,
    build_cube_pincer_mod420_table,
)
from eft_kernel_lib.ref.wave_bank_ref import (
    classify_cardinal_ref,
    classify_complex_ref,
    exact_internal_zero_count_total,
    internal_zero_pairs_ref,
    promote_wave_bank_to_horizon_ref,
)


def run_all_parity_tests() -> Dict[str, Any]:
    t0 = time.time()
    ops: Dict[str, int] = {
        "cardinal_bitexact_checks": 0,
        "complex_bitexact_checks": 0,
        "zero_event_bitexact_checks": 0,
        "omc_fixture_checks": 0,
        "discrepancy_and_t5_checks": 0,
        "burau_newton_geode_checks": 0,
        "native_kernel_parity_checks": 0,
    }
    failures: List[str] = []

    def check(cond: bool, msg: str) -> None:
        if not cond:
            failures.append(msg)

    with EFTSpace() as space:
        native = NativeEFTKernels(space)
        sp_eng = SpeciesFilterEngine(space)
        flk_eng = FlickerEngine(space, native)
        bur_eng = ShadowWaveBurauEngine(space, native)
        newt_eng = NewtonianTransformEngine(space)
        omc_eng = OMCMURShieldEngine(space, native)

        # 1. Global Space #1 & #2 Horizon Conservation
        check(space.limit_N == 10_000_000, f"limit_N={space.limit_N} != 10_000_000")
        check(space.prime_count == 664_579, f"pi(10^7)={space.prime_count} != 664_579")
        check(space.pi(10_000_000) == 664_579, "pi_prefix[10^7] mismatch")
        expected_zeros = exact_internal_zero_count_total(space.limit_N)
        check(
            space.manifest1["total_internal_zero_events"] == expected_zeros == 142_725_365,
            f"zero_events mismatch: {space.manifest1['total_internal_zero_events']} vs {expected_zeros}",
        )

        # 2. Pure-Python #171 Wave Bank Reference up to isqrt(10^7) = 3162
        ref_stage = promote_wave_bank_to_horizon_ref(3163)
        ref_bank = ref_stage.prime_bank
        check(len(ref_bank) == space.pi(3163), "Wave bank count mismatch at 3163")
        for idx0, p_ref in enumerate(ref_bank):
            check(space.prime_at(idx0) == p_ref, f"prime_at({idx0}) mismatch")

        # 3. Bit-for-bit parity of Space #1, Space #2, & Layer-2 zero pairs
        sample_xs: List[int] = list(range(0, 2001)) + [
            2310, 2311, 4096, 5040, 10000, 30030, 65537, 100003,
            250000, 510510, 518400, 999983, 1000000, 1000003,
            2000000, 4849845, 5000000, 7777777, 9699690, 9999991, 10000000,
        ]
        # Add 200 deterministic strided coordinates across [10_000, 10_000_000]
        for k in range(1, 201):
            sample_xs.append(k * 49_991)

        for x in sample_xs:
            cr_nat = asdict(space.cardinal(x))
            cr_ref = classify_cardinal_ref(x, ref_bank)
            if cr_nat != cr_ref:
                failures.append(f"Cardinal mismatch at X={x}: nat={cr_nat} vs ref={cr_ref}")
            ops["cardinal_bitexact_checks"] += 1

            lr_nat = asdict(space.complex_rec(x))
            lr_ref = classify_complex_ref(cr_ref)
            if lr_nat != lr_ref:
                failures.append(f"Complex mismatch at X={x}: nat={lr_nat} vs ref={lr_ref}")
            ops["complex_bitexact_checks"] += 1

            if x <= 2000 or x in (2310, 5040, 30030, 510510, 1000000, 9699690, 9999991, 10000000):
                zp_nat = space.internal_zero_pairs(x)
                zp_ref = internal_zero_pairs_ref(x, ref_bank)
                if zp_nat != zp_ref:
                    failures.append(f"ZeroPair mismatch at X={x}")
                ops["zero_event_bitexact_checks"] += 1

        # 4. Layer-3 PrimeEX-6, Cube Tower, Defect, Carry, Borrow, Reciprocal Rails
        p6_504 = prime_ex_encode6(504, 2)
        check(
            2**2 * p6_504["eQ"] + 2 * p6_504["er"] + p6_504["r"] == 504 and p6_504["eDepth"] == 3,
            "PrimeEX-6 failed on (504, 2)",
        )
        check(space.composite_base_edepth(504, 12) == 1, "composite_base_edepth(504, 12) != 1")
        check(space.cardinal(72).whole_base_H == 15, "whole_base_H(72) != 15")
        q3, r3, r2, r1 = prime_ex_cube_tower(504, 3)
        check(27 * q3 + 9 * r3 + 3 * r2 + r1 == 504 and r1 == 0 and r2 == 0 and r3 != 0, "Cube tower failed")
        check(omc_defect_decode(7, 35 // 7, omc_defect(35, 7)) == 35, "omc_defect_decode(35, 7) failed")
        check(omc_defect_decode(13, 35 // 13, omc_defect(35, 13)) == 35, "omc_defect_decode(35, 13) failed")
        check(qr_complement_borrow(30, 68, 19) == (1, 19), "qr_complement_borrow(30, 68, 19) failed")
        k0, k1 = prime_ex_carry_pair(5, 19, 49)
        check((19 + 49) // 25 == 19 // 25 + 49 // 25 + k1 and k0 == 1, "prime_ex_carry_pair failed")
        check(reciprocal_quotient_rail(30, 4) == ((7, 2), (4, 2)), "reciprocal_quotient_rail(30, 4) failed")
        ops["omc_fixture_checks"] += 8

        # 5. OMC Canonical Fixtures: E = 30, 34, 40, 60, 62, 68, 100
        u2_34 = omc_eng.universe2_four_part_mur_ledger(17)
        check(
            u2_34["four_part_conservation_exact"]
            and u2_34["telescope_identity_exact"]
            and u2_34["total_raw"] == 8
            and u2_34["total_new_blocked"] == 4
            and u2_34["total_same_prior"] == 1
            and u2_34["total_cross_prior"] == 1
            and u2_34["total_endpoint_corr"] == 2
            and u2_34["G_M_card"] == 4,
            f"E=34 Adapter B mismatch: {u2_34}",
        )
        u2_60 = omc_eng.universe2_four_part_mur_ledger(30)
        check(
            u2_60["four_part_conservation_exact"]
            and u2_60["telescope_identity_exact"]
            and u2_60["total_raw"] == 12
            and u2_60["total_new_blocked"] == 8
            and u2_60["total_same_prior"] == 3
            and u2_60["total_cross_prior"] == 0
            and u2_60["total_endpoint_corr"] == 1
            and u2_60["G_M_card"] == 6,
            f"E=60 Adapter B mismatch: {u2_60}",
        )
        u1_62 = omc_eng.universe1_strict_prime_source_omc(31)
        u2_62 = omc_eng.universe2_four_part_mur_ledger(31)
        check(
            u1_62["K_strict"] == 9
            and u1_62["G_strict"] == 2
            and u1_62["D_diag"] == 1
            and u1_62["H_owner_spectrum"] == {3: 5, 5: 1, 7: 1}
            and u2_62["R_M_card"] == 15
            and u2_62["G_M_card"] == 3
            and u2_62["telescope_identity_exact"],
            f"E=62 OMC mismatch",
        )
        u1_40 = omc_eng.universe1_strict_prime_source_omc(20)
        check(
            u1_40["K_strict"] == 7 and u1_40["G_strict"] == 3 and u1_40["H_owner_spectrum"] == {3: 3, 5: 1},
            "E=40 OMC mismatch",
        )
        u1_68 = omc_eng.universe1_strict_prime_source_omc(34)
        check(
            u1_68["K_strict"] == 10 and u1_68["G_strict"] == 2 and u1_68["H_owner_spectrum"] == {3: 5, 5: 2, 7: 1},
            "E=68 OMC mismatch",
        )
        cos100 = omc_eng.ordered_coset_paired_count(100, (2, 3, 5))
        pl100 = omc_eng.placed_wave_window_breakdown((2, 3, 5), 50, 3, 48)
        check(
            cos100["A_W_card"] == 4 and pl100["raw_placed_total"] == 6 and pl100["rescue_count"] == 1,
            f"E=100 W=30 placed prefix mismatch: {pl100}",
        )
        orb_ok = omc_eng.verify_translated_orbit_cancellation(31, 7, [0, 2, 4, 6, 8, 10])
        check(orb_ok["exact_cancellation"], "Translated orbit cancellation failed")
        win_62 = omc_eng.window_incidence_and_matching_certificate(31, list(range(0, 29, 2)))
        check(win_62["window_identity_exact"] and win_62["matched_cert_sound"] and win_62["second_moment_floor_sound"], "Window cert failed")
        sl_62 = omc_eng.sliding_window_weighted_coverage_audit(31, 5)
        check(sl_62["identity_exact"], "Sliding coverage failed")
        esr6_ok = omc_eng.esr6_step_balance(500)
        check(esr6_ok["esr6_balance_exact"] and esr6_ok["zero_persistence_exact"], "ESR6 step balance failed")

        # Mod-420 Cube Pincer classifier (48 cube-enveloped, 162 excluded) + Pincer across E in [6..840]
        c420 = build_cube_pincer_mod420_table()
        cube_even_cnt = sum(1 for r in range(0, 420, 2) if c420[r])
        check(cube_even_cnt == 48 and (210 - cube_even_cnt) == 162, f"Mod-420 count={cube_even_cnt}")
        total_pincer_prime = 0
        total_pincer_cube = 0
        for M_test in range(3, 421):
            pr = omc_eng.omc_pincer_audit(M_test)
            check(pr["exact_ok"], f"Pincer failed at E={2 * M_test}")
            total_pincer_prime += pr["pincer_prime_pairs_offdiag"]
            total_pincer_cube += pr["pincer_cube_exceptions"]
        # 8 odd-prime cube cases p in {3,5,7,11,13,17,19,23} with p(p+1)<=840 (+ even case p=2 -> E=6 gives 9 total)
        check(
            total_pincer_cube == 8 and (total_pincer_cube + 1 == 9),
            f"Expected 8 odd (+1 even p=2 -> 9 total) cube-family pincer cases in E<=840, got {total_pincer_cube}",
        )
        ops["omc_fixture_checks"] += 430

        # 6. Deterministic Exclusion Discrepancy & Twin-Flicker T5 Fixtures
        d_x1 = flk_eng.deterministic_exclusion_discrepancy([5, 7], {5: [2, 4], 7: [1, 4]}, 0, 32)
        check(
            d_x1["C_exact"] == 14 and d_x1["E_int_num"] == 10 and d_x1["G_Q_max_cyclic_gap"] == 4,
            f"Discrepancy X=1 mismatch: {d_x1}",
        )
        d_x5 = flk_eng.deterministic_exclusion_discrepancy([5, 7], {5: [4], 7: [1, 2]}, 0, 32)
        check(
            d_x5["C_exact"] == 18 and d_x5["E_int_num"] == -10 and d_x5["G_Q_max_cyclic_gap"] == 4,
            f"Discrepancy X=5 mismatch: {d_x5}",
        )
        d_5p = flk_eng.deterministic_exclusion_discrepancy(
            [11, 13, 17, 19, 23],
            {11: [0, 1], 13: [0, 1], 17: [0, 1], 19: [0, 1], 23: [0, 1]},
            0,
            485,
            compute_exact_period_extremes=False,
        )
        check(
            d_5p["L_period"] == 1_062_347
            and d_5p["D_allowed"] == 530_145
            and d_5p["U_Q_ie_bound"] == 242
            and d_5p["ie_min_length_for_pos"] == 485
            and d_5p["ie_guarantees_pos"],
            f"Five-prime 485-cell theorem mismatch: {d_5p}",
        )
        t5_11 = bur_eng.twin_flicker_t5_cofactor_chain(11, [11, 17, 23, 29, 41, 47, 53], "left", [5, 7])
        check(
            t5_11["all_zero_mean_balance"]
            and t5_11["all_recurrences_exact"]
            and t5_11["C_final"] == 3
            and t5_11["E_final"] == -33
            and t5_11["stages"][0]["J_ell"] == -1
            and t5_11["stages"][1]["J_ell"] == -7,
            f"T5 q=11 worked cohort mismatch: {t5_11}",
        )
        ops["discrepancy_and_t5_checks"] += 4

        # 7. Burau, TDM, Fibonacci, Catalan 13-Family, Ownership Window, 2D Geode, P37-D Jet
        bg = bur_eng.burau_gap_energy_window(2, 10000)
        check(bg["telescope_exact"] and bg["generating_identity_exact"] and bg["max_gap_sq_le_energy"], "Burau gap energy failed")
        bc = bur_eng.burau_crossing_energy_drop(3, 7, 11, 19)
        check(bc["exact_match"], "Burau crossing drop failed")
        tdm = bur_eng.tdm_odd_slot_phases(7, 100)
        check(tdm["stepping_law_exact"] and tdm["coincident_iff_p_dvd_E"], "TDM odd-slot failed")
        fib_ok = bur_eng.fibonacci_valuation_and_gap_audit(12)
        check(all(fib_ok[k] for k in ("v2_F6k_law_exact", "a_seq_recurrence_322_exact", "gap_seq_recurrence_322_320_exact")), "Fibonacci audit failed")
        cat13 = sp_eng.verify_catalan_13_euler_identity([3, 5, 7, 11, 13])
        check(cat13["identity_exact"], "Catalan 13-family Euler identity failed")
        for idx0 in (0, 1, 2, 3, 10, 25):
            ow = sp_eng.ownership_window_nonfilling_audit(idx0)
            check(ow["partition_exact"] and ow["all_owners_lt_pn"], f"Ownership window failed at idx={idx0}")
            if ow["p_n"] >= 5:
                check(ow["pi_psq_gt_2_pi_pn"], f"pi(p^2) <= 2*pi(p) at p={ow['p_n']}")
        check(omc_eng.geode_p5_2d_diag_m2(0, 0) == 9, "p5_2d_diag_m2(0,0) != 9")
        for a in range(16):
            for b in range(16):
                if (a, b) != (0, 0):
                    check(omc_eng.geode_p5_2d_diag_m2(a, b) <= 0, f"p5_2d_diag_m2({a},{b}) > 0")
        p37d = newt_eng.live_pole_newtonian_jet([2, 3, 5, 7, 11, 100])
        check(p37d["all_exact"] and p37d["g8_sealed"], "P37-D live pole Newtonian jet failed")
        ops["burau_newton_geode_checks"] += 265

        # 8. Native C++17 Kernel Parity vs. Pure-Python Reference
        ws_nat = native.window_summary(1, 5000)
        check(ws_nat["prime_count"] == space.pi(5000) and ws_nat["total_count"] == 5000, "window_summary parity failed")
        g_nat = native.goldbach_omc_census(500)
        g_py1 = omc_eng.universe1_strict_prime_source_omc(500)
        g_py2 = omc_eng.universe2_four_part_mur_ledger(500)
        check(
            g_nat["K_strict"] == g_py1["K_strict"]
            and g_nat["G_strict"] == g_py1["G_strict"]
            and g_nat["G_M_card"] == g_py2["G_M_card"]
            and g_nat["R_M_card"] == g_py2["R_M_card"],
            "Native goldbach_omc_census mismatch vs Python ref",
        )
        wf = flk_eng.dynamic_wave_flicker_4channel(5040, 0x0F, 1, 2)
        check(wf["drift_identity_exact"] and wf["same_owner_divides_h_exact"], "Wave flicker 4-channel parity failed")
        pg_nat = native.prime_gap_energy_scan(0, space.pi(10000) - 1)
        check(
            pg_nat["max_gap"] == bg["max_gap"]
            and pg_nat["sum_gap_sq"] == bg["burau_energy_sum_sq"]
            and pg_nat["twin_count"] == bg["twin_count"],
            "Native prime_gap_energy_scan mismatch vs Python ref",
        )
        # Check allgaps_cache.sqlite is readable
        conn = space.open_allgaps_db()
        try:
            row_cnt = conn.execute("SELECT COUNT(*) FROM gaps").fetchone()[0]
            check(row_cnt > 1000, f"allgaps_cache row_cnt={row_cnt}")
        finally:
            conn.close()
        ops["native_kernel_parity_checks"] += 5

        space_ops = space.op_counts

    elapsed = time.time() - t0
    all_ok = len(failures) == 0
    receipt = {
        "suite": "eft_kernel_lib_parity_and_lean_fixtures_v3_22",
        "all_checks_ok": all_ok,
        "failure_count": len(failures),
        "failures": failures,
        "lean_spec_registered_count": len(LEAN_SPEC_REGISTRY),
        "elapsed_seconds": round(elapsed, 3),
        "native_operator_receipts": {**ops, **{k: v for k, v in space_ops.items() if v > 0}},
    }
    out_path = Path(__file__).resolve().parent / "receipt_parity_and_lean_fixtures.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    rec = run_all_parity_tests()
    print(json.dumps(rec, indent=2))
    sys.exit(0 if rec["all_checks_ok"] else 1)
