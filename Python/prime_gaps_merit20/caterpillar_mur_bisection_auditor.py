#!/usr/bin/env python3
"""
caterpillar_mur_bisection_auditor.py (Modular Script 2 of 2)

Chained Mirrored MUR & Bisection Caterpillar Auditor:
  - Consumes `caterpillar_baton.json` from Script 1 (`caterpillar_prime_wave_stepper.py`).
  - If a target midpoint M requires root primes above the baton's horizon, chains
    Script 1's `WaveCaterpillar` to walk lazily to floor(sqrt(M + r_max)).
  - Derives Primorial Lighthouses W_s and target midpoints (M_s = W_s // 2 and M_s + 1)
    directly from stage selectors s (zero hardcoded primorial constants).
  - Walks the Mirrored MUR / K_2 corridor in bounded caterpillar stretches,
    recording (p_low_curr, p_low_next) prime-to-prime steps, exact K_min(2M),
    Top-Down Quotient-Shear cofactors, Pseudoprime Timing Chains, Symmetric
    Bilateral Coset conservation (G + T_low + T_up == |A_s| + J_both), and
    fair Step251/252 lane-screened progression caps.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from caterpillar_prime_wave_stepper import (
    WaveCaterpillar,
    classify_13_species,
    exact_permille,
    integer_nth_root,
)


def decompose_bounded_stretch_with_rsc(
    lo: int,
    hi: int,
    root_primes: Sequence[int],
) -> Tuple[
    int,
    int,
    List[int],
    List[int],
    List[int],
    List[int],
    List[int],
    List[int],
    List[int],
]:
    """
    Decomposes a bounded odd stretch [lo, hi] (lo >= 3) via nested q^e phase rays
    and Quotient-Shear closure, asserting R * S^2 * C^3 == n on 100% of slots (Fix 3).
    """
    one = 1
    two = one + one
    x0 = lo + one if (lo & one) == 0 else lo
    if x0 < one + two:
        raise ValueError(f"Expected odd x0 >= 3, got {x0}")
    if x0 > hi:
        return x0, 0, [], [], [], [], [], [], []

    n_slots = ((hi - x0) >> one) + one
    q_shear = [x0 + two * i for i in range(n_slots)]
    R_a = [one] * n_slots
    S_a = [one] * n_slots
    C_a = [one] * n_slots
    k_a = [0] * n_slots
    j0_a = [0] * n_slots
    ell_a = [0] * n_slots
    s_a = [0] * n_slots
    B_a = [0] * n_slots
    lpf_a = [0] * n_slots
    gpf_a = [0] * n_slots

    root_hi = math.isqrt(hi)
    for q in root_primes:
        if q > root_hi:
            break
        if q == two:
            continue
        pe = q
        e = one
        while pe <= hi:
            i0 = ((-x0) * ((pe + one) >> one)) % pe
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == one:
                    if lpf_a[idx] == 0:
                        lpf_a[idx] = q
                    gpf_a[idx] = q
                    R_a[idx] *= q
                    k_a[idx] += one
                elif e == two:
                    R_a[idx] //= q
                    S_a[idx] *= q
                    k_a[idx] -= one
                    j0_a[idx] += one
                    B_a[idx] += one
                elif e == one + two:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    B_a[idx] -= one
                elif e == two + two:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    B_a[idx] += two
                elif (e & one) == one:
                    S_a[idx] //= q
                    C_a[idx] *= q
                    j0_a[idx] -= one
                    ell_a[idx] += one
                    s_a[idx] += one
                    B_a[idx] -= one
                else:
                    C_a[idx] //= q
                    S_a[idx] *= q * q
                    j0_a[idx] += one
                    ell_a[idx] -= one
                    s_a[idx] -= one
                    B_a[idx] += two
            pe *= q
            e += one

    for idx in range(n_slots):
        n = x0 + two * idx
        rem = q_shear[idx]
        if rem > one:
            if lpf_a[idx] == 0:
                lpf_a[idx] = rem
            gpf_a[idx] = rem
            R_a[idx] *= rem
            k_a[idx] += one
        # Strict Fix 3 Assertion: R * S^2 * C^3 == n on every decomposed coordinate
        assert R_a[idx] * (S_a[idx] * S_a[idx]) * (C_a[idx] * C_a[idx] * C_a[idx]) == n, (
            f"RSC invariant failed at n={n}"
        )

    return x0, n_slots, k_a, j0_a, ell_a, s_a, B_a, lpf_a, gpf_a


def verify_higher_power_pseudoprime_edge_cases(caterpillar: WaveCaterpillar) -> Dict[str, object]:
    """
    Fix 1 Verification: Explicitly tests single-source shared odd powers (p^5 < P_8#,
    e.g., 23^5 = 6,436,343) and multi-source cubes (C/C: p_1^3 * p_2^3) so Chain 3
    separates pure cubes (s == 0, ell == 1), shared SQ/C powers (s >= 1), and C/C (ell >= 2).
    """
    _, p8_primes, q_next_8 = caterpillar.stage_primorial_from_walk(8)  # q_next_8 = 23
    q_prev = p8_primes[-1]  # 19

    n_sqaca = q_next_8 ** 5  # 23^5 = 6,436,343 (< P_8# = 9,699,690)
    n_cc = (q_prev ** 3) * (q_next_8 ** 3)  # 19^3 * 23^3 = 83,453,453

    caterpillar.walk_to_coordinate(math.isqrt(n_cc) + 10)
    roots = caterpillar.discovered_primes

    _, _, k1, j01, ell1, s1, B1, lpf1, _ = decompose_bounded_stretch_with_rsc(
        n_sqaca, n_sqaca, roots
    )
    sp_sqaca = classify_13_species(k1[0], j01[0], ell1[0], s1[0], B1[0])
    rhoA_1 = k1[0] + B1[0] + 2 * ell1[0]
    rhoB_1 = k1[0] + ell1[0] + (1 if (B1[0] + ell1[0]) > 0 else 0)
    r5, exact5 = integer_nth_root(n_sqaca, 5)
    assert sp_sqaca == "SQ-A/C-A" and (k1[0], j01[0], ell1[0], s1[0], B1[0]) == (0, 0, 1, 1, 1)
    assert rhoA_1 == 3 and rhoB_1 == 2 and exact5 and r5 == q_next_8

    _, _, k2, j02, ell2, s2, B2, _, gpf2 = decompose_bounded_stretch_with_rsc(
        n_cc, n_cc, roots
    )
    sp_cc = classify_13_species(k2[0], j02[0], ell2[0], s2[0], B2[0])
    rhoA_2 = k2[0] + B2[0] + 2 * ell2[0]
    rhoB_2 = k2[0] + ell2[0] + (1 if (B2[0] + ell2[0]) > 0 else 0)
    r3, exact3 = integer_nth_root(n_cc, 3)
    assert sp_cc == "C/C" and (k2[0], j02[0], ell2[0], s2[0], B2[0]) == (0, 0, 2, 0, 0)
    assert rhoA_2 == 4 and rhoB_2 == 3 and exact3 and r3 == q_prev * q_next_8

    return {
        "sqaca_test_n": n_sqaca,
        "sqaca_species": sp_sqaca,
        "sqaca_rsc": [k1[0], j01[0], ell1[0], s1[0], B1[0]],
        "sqaca_pseudo_ranks": [rhoA_1, rhoB_1],
        "sqaca_power_step_offset": n_sqaca - (n_sqaca // lpf1[0]),
        "cc_test_n": n_cc,
        "cc_species": sp_cc,
        "cc_rsc": [k2[0], j02[0], ell2[0], s2[0], B2[0]],
        "cc_pseudo_ranks": [rhoA_2, rhoB_2],
        "cc_offset_from_gpf": (n_cc // gpf2[0] - 1) * gpf2[0],
    }


def audit_midpoint_mirrored_caterpillar(
    M: int,
    caterpillar: WaveCaterpillar,
    bisection_stages: Sequence[int] = (4, 7, 8),
    stretch_slots: int = 2100,
) -> Dict[str, object]:
    """
    Walks outward from midpoint M in bounded mirrored caterpillar stretches:
      - Ensures Root Caterpillar has walked to sqrt(M + r_k2_max)
      - Tracks lower-rail prime-to-prime steps (p_low_curr, p_low_next) & exact K_min(2M)
      - Evaluates both Asymmetric Native Carrier and Symmetric Bilateral Coset (Fix 6)
      - Evaluates fair Step251/252 W_4-lane caps vs exact Top-Down Quotient-Shear (Fix 5)
    """
    one = 1
    two = one + one
    E = two * M
    r_k2_max = (M - one) // (one + two)
    u_k2_max = M + r_k2_max
    sqrt_u_max = math.isqrt(u_k2_max)

    caterpillar.walk_to_coordinate(sqrt_u_max + 50)
    root_primes = caterpillar.discovered_primes

    q_E = next(p for p in root_primes if p >= (one + two) and E % p != 0)

    scale_s = one
    while True:
        W_try, _, _ = caterpillar.stage_primorial_from_walk(scale_s + one)
        if W_try <= E:
            scale_s += one
        else:
            break
    W_lh, _, _ = caterpillar.stage_primorial_from_walk(scale_s)

    stage_meta = {}
    for s in bisection_stages:
        W_s, ps, q_nxt = caterpillar.stage_primorial_from_walk(s)
        stage_meta[s] = {"W_s": W_s, "p_max": ps[-1], "q_next": q_nxt}

    asym_supply = Counter()
    asym_winners = Counter()
    asym_pseudosq = Counter()
    asym_pure_cb = Counter()
    asym_shared_sqc = Counter()
    asym_mixed_psq = Counter()
    asym_species = {s: Counter() for s in bisection_stages}
    asym_pseudo_B = {s: Counter() for s in bisection_stages}
    asym_quotients = {s: Counter() for s in bisection_stages}

    sym_Az = Counter()
    sym_T_low = Counter()
    sym_T_up = Counter()
    sym_J_both = Counter()
    sym_G_win = Counter()

    r0 = one if (M & one) == 0 else two
    k_min_radius: Optional[int] = None
    k_min_pair: Optional[List[int]] = None
    k_min_lower_prime_step: Optional[int] = None
    lower_prime_steps = 0
    prev_p_low: Optional[int] = None
    lower_prime_step_samples: List[Tuple[int, int, int]] = []

    curr_r = r0
    stretch_span = two * stretch_slots
    while curr_r <= r_k2_max:
        end_r = min(r_k2_max, curr_r + stretch_span - two)
        xL0, _, kL, j0L, ellL, sL, BL, _, _ = decompose_bounded_stretch_with_rsc(
            M - end_r, M - curr_r, root_primes
        )
        xU0, _, kU, j0U, ellU, sU, BU, _, gpfU = decompose_bounded_stretch_with_rsc(
            M + curr_r, M + end_r, root_primes
        )

        for r in range(curr_r, end_r + one, two):
            L = M - r
            U = M + r
            iL = (L - xL0) >> one
            iU = (U - xU0) >> one

            spL = classify_13_species(kL[iL], j0L[iL], ellL[iL], sL[iL], BL[iL])
            spU = classify_13_species(kU[iU], j0U[iU], ellU[iU], sU[iU], BU[iU])
            L_is_prime = (spL == "P-A")
            U_is_prime = (spU == "P-A")

            if L_is_prime:
                lower_prime_steps += one
                if prev_p_low is not None and len(lower_prime_step_samples) < 5:
                    lower_prime_step_samples.append((prev_p_low, L, prev_p_low - L))
                prev_p_low = L
                if U_is_prime and k_min_radius is None:
                    k_min_radius = r
                    k_min_pair = [L, U]
                    k_min_lower_prime_step = lower_prime_steps

            for s in bisection_stages:
                W_s = stage_meta[s]["W_s"]
                p_max = stage_meta[s]["p_max"]

                L_in_coset = L_is_prime if L <= p_max else (math.gcd(L, W_s) == one)
                U_in_coset = U_is_prime if U <= p_max else (math.gcd(U, W_s) == one)

                if L_in_coset and U_in_coset:
                    sym_Az[s] += one
                    cL = not L_is_prime
                    cU = not U_is_prime
                    if cL:
                        sym_T_low[s] += one
                    if cU:
                        sym_T_up[s] += one
                    if cL and cU:
                        sym_J_both[s] += one
                    if not cL and not cU:
                        sym_G_win[s] += one

                if L_is_prime and U_in_coset:
                    asym_supply[s] += one
                    if U_is_prime:
                        asym_winners[s] += one
                    else:
                        asym_species[s][spU] += one
                        rho_B = kU[iU] + ellU[iU] + (one if (BU[iU] + ellU[iU]) > 0 else 0)
                        asym_pseudo_B[s][rho_B] += one
                        m_cof = U // gpfU[iU]
                        asym_quotients[s][m_cof] += one

                        if kU[iU] == 0 and ellU[iU] == 0 and j0U[iU] >= one:
                            asym_pseudosq[s] += one
                        elif kU[iU] == 0 and j0U[iU] == 0 and ellU[iU] >= one:
                            if sU[iU] == 0:
                                asym_pure_cb[s] += one
                            else:
                                asym_shared_sqc[s] += one
                        elif spU == "P/SQ":
                            asym_mixed_psq[s] += one

        curr_r = end_r + two

    W4, _, q_next_4 = caterpillar.stage_primorial_from_walk(4)
    units_w4 = [u for u in range(one, W4) if math.gcd(u, W4) == one]
    qrs_w4 = {pow(u, two, W4) for u in units_w4}
    mur_lanes_w4 = [u for u in units_w4 if math.gcd((E - u) % W4, W4) == one]
    sqafree_lanes_w4 = [u for u in mur_lanes_w4 if u not in qrs_w4]

    active_d_w4 = [d for d in root_primes if q_next_4 <= d <= sqrt_u_max and E % d != 0]
    step251_mur_lanes_cap = sum(len(mur_lanes_w4) * ((r_k2_max // (W4 * d)) + one) for d in active_d_w4)
    step251_sqafree_lanes_cap = sum(
        len(sqafree_lanes_w4) * ((r_k2_max // (W4 * d)) + one) for d in active_d_w4
    )

    stage_results = {}
    for s in bisection_stages:
        sup = asym_supply[s]
        win = asym_winners[s]
        obs = sup - win
        assert sym_G_win[s] + sym_T_low[s] + sym_T_up[s] == sym_Az[s] + sym_J_both[s]
        assert sym_G_win[s] == win

        stage_results[f"stage_{s}"] = {
            "stage_s": s,
            "primorial_W": stage_meta[s]["W_s"],
            "asymmetric_native_carrier": {
                "supply_S": sup,
                "exact_obstructed": obs,
                "k2_winners": win,
                "obstructed_pct": exact_permille(obs, sup),
                "pseudosquare_rank1_hits": asym_pseudosq[s],
                "pure_cube_hits": asym_pure_cb[s],
                "shared_sqc_hits": asym_shared_sqc[s],
                "mixed_psq_hits": asym_mixed_psq[s],
                "obstructed_by_species": dict(asym_species[s]),
                "obstructed_by_pseudo_rank_B": dict(sorted(asym_pseudo_B[s].items())),
                "top_quotient_cofactors_m": dict(asym_quotients[s].most_common(8)),
            },
            "symmetric_bilateral_coset": {
                "bilateral_coset_Az": sym_Az[s],
                "T_low_obstructed": sym_T_low[s],
                "T_up_obstructed": sym_T_up[s],
                "J_both_collision_credit": sym_J_both[s],
                "goldbach_winners_G": sym_G_win[s],
                "winner_share_of_Az_pct": exact_permille(sym_G_win[s], sym_Az[s]),
                "identity_G_plus_Tlow_plus_Tup_eq_Az_plus_J": True,
            },
        }

    return {
        "midpoint_M": M,
        "even_E": E,
        "q_E": q_E,
        "scale_matched_lighthouse_stage_s": scale_s,
        "scale_matched_lighthouse_W": W_lh,
        "r_k2_max": r_k2_max,
        "exact_K_min_radius": k_min_radius,
        "exact_K_min_pair": k_min_pair,
        "K_min_hit_on_lower_prime_step": k_min_lower_prime_step,
        "lower_prime_step_samples": lower_prime_step_samples,
        "step251_w4_all_mur_lanes_cap": step251_mur_lanes_cap,
        "step251_w4_sqafree_lanes_cap": step251_sqafree_lanes_cap,
        "stage_audits": stage_results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Script 2: Chained Mirrored MUR & Bisection Caterpillar Auditor"
    )
    parser.add_argument(
        "--baton",
        type=Path,
        default=Path("research_caterpillar_chain/caterpillar_baton.json"),
        help="Input baton JSON from Script 1",
    )
    parser.add_argument(
        "--bisection-stages",
        type=int,
        nargs="*",
        default=[4, 7, 8],
        help="Stage selectors s for W_s bisection comparison (default: 4 7 8 -> P_4#, P_7#, P_8#)",
    )
    parser.add_argument(
        "--stage-anchors",
        type=int,
        nargs="*",
        default=[6, 7],
        help="Primorial stages s from which to auto-derive midpoints M_s = W_s//2 and M_s + 1",
    )
    parser.add_argument(
        "--extra-midpoints",
        type=int,
        nargs="*",
        default=[1123, 5551, 18754, 34642],
        help="Additional midpoints M to audit alongside selector-derived stage anchors",
    )
    parser.add_argument(
        "--include-p8-anchor",
        action="store_true",
        help="Also include the full P_8# + 2 worst-case midpoint (M = W_8 // 2 + 1 = 4,849,846)",
    )
    parser.add_argument(
        "--stretch-slots",
        type=int,
        default=2100,
        help="Bounded odd slots per mirrored caterpillar stretch (keeps RAM O(stretch_slots))",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research_caterpillar_chain"),
        help="Output directory for JSON and CSV audit ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    if args.baton.exists():
        baton_data = json.loads(args.baton.read_text(encoding="utf-8"))
        caterpillar = WaveCaterpillar.from_baton(baton_data)
    else:
        caterpillar = WaveCaterpillar(body_slots=105)

    edge_check = verify_higher_power_pseudoprime_edge_cases(caterpillar)
    print(
        f"Fix 1 Higher-Power Pseudoprime Check Passed:\n"
        f"  - SQ-A/C-A ({edge_check['sqaca_test_n']}): species={edge_check['sqaca_species']}, "
        f"ranks={edge_check['sqaca_pseudo_ranks']}, pow_step={edge_check['sqaca_power_step_offset']}\n"
        f"  - C/C      ({edge_check['cc_test_n']}): species={edge_check['cc_species']}, "
        f"ranks={edge_check['cc_pseudo_ranks']}, gpf_offset={edge_check['cc_offset_from_gpf']}"
    )

    target_ms: List[int] = list(args.extra_midpoints or [])
    for s in (args.stage_anchors or []):
        W_s, _, _ = caterpillar.stage_primorial_from_walk(s)
        M_s = W_s >> 1
        target_ms.extend([M_s, M_s + 1])
    if args.include_p8_anchor:
        W_8, _, _ = caterpillar.stage_primorial_from_walk(8)
        target_ms.append((W_8 >> 1) + 1)
    target_ms = sorted(set(target_ms))

    reports = []
    for M in target_ms:
        rep = audit_midpoint_mirrored_caterpillar(
            M,
            caterpillar,
            bisection_stages=args.bisection_stages,
            stretch_slots=args.stretch_slots,
        )
        reports.append(rep)
        s4 = rep["stage_audits"][f"stage_{args.bisection_stages[0]}"]["asymmetric_native_carrier"]
        s7 = rep["stage_audits"][f"stage_{args.bisection_stages[1]}"]["asymmetric_native_carrier"]
        s8 = rep["stage_audits"][f"stage_{args.bisection_stages[-1]}"]["asymmetric_native_carrier"]
        sym8 = rep["stage_audits"][f"stage_{args.bisection_stages[-1]}"]["symmetric_bilateral_coset"]
        print(
            f"M={M:>7} (q_E={rep['q_E']:>2}, K_min={rep['exact_K_min_radius']:>3} @ step #{rep['K_min_hit_on_lower_prime_step']:>2}) | "
            f"Win={s7['k2_winners']:>5} | Step251SQA={rep['step251_w4_sqafree_lanes_cap']:>6} | "
            f"s={args.bisection_stages[0]} Obs={s4['exact_obstructed']:>5}/{s4['supply_S']:>5} ({s4['obstructed_pct']:>5}) -> "
            f"s={args.bisection_stages[1]} Obs={s7['exact_obstructed']:>5}/{s7['supply_S']:>5} ({s7['obstructed_pct']:>5}) -> "
            f"s={args.bisection_stages[-1]} Obs={s8['exact_obstructed']:>5}/{s8['supply_S']:>5} ({s8['obstructed_pct']:>5}) | "
            f"SymBilateral |Az|={sym8['bilateral_coset_Az']:>5} (Win={sym8['winner_share_of_Az_pct']:>5})"
        )

    updated_baton = caterpillar.export_baton(stage_selectors=(4, 6, 7, 8))
    args.baton.write_text(json.dumps(updated_baton, indent=2), encoding="utf-8")

    out_json = args.out_dir / "caterpillar_mur_bisection_audit.json"
    out_csv = args.out_dir / "caterpillar_mur_bisection_summary.csv"
    out_json.write_text(
        json.dumps(
            {
                "higher_power_pseudoprime_verification": edge_check,
                "midpoint_audits": reports,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    with out_csv.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        s_first = args.bisection_stages[0]
        s_mid = args.bisection_stages[1]
        s_last = args.bisection_stages[-1]
        writer.writerow([
            "M", "E", "q_E", "Scale_Stage_s", "K_min_r", "K_min_PrimeStep", "K2_Winners",
            "Step251_W4_AllMUR_Cap", "Step251_W4_SQA_Free_Cap",
            f"Asym_s{s_first}_Supply", f"Asym_s{s_first}_Obs", f"Asym_s{s_first}_ObsPct",
            f"Asym_s{s_mid}_Supply", f"Asym_s{s_mid}_Obs", f"Asym_s{s_mid}_ObsPct",
            f"Asym_s{s_last}_Supply", f"Asym_s{s_last}_Obs", f"Asym_s{s_last}_ObsPct",
            f"Sym_s{s_last}_Az", f"Sym_s{s_last}_Tlow", f"Sym_s{s_last}_Tup", f"Sym_s{s_last}_Jboth", f"Sym_s{s_last}_WinPct",
        ])
        for r in reports:
            a1 = r["stage_audits"][f"stage_{s_first}"]["asymmetric_native_carrier"]
            a2 = r["stage_audits"][f"stage_{s_mid}"]["asymmetric_native_carrier"]
            a3 = r["stage_audits"][f"stage_{s_last}"]["asymmetric_native_carrier"]
            sy = r["stage_audits"][f"stage_{s_last}"]["symmetric_bilateral_coset"]
            writer.writerow([
                r["midpoint_M"], r["even_E"], r["q_E"], r["scale_matched_lighthouse_stage_s"],
                r["exact_K_min_radius"], r["K_min_hit_on_lower_prime_step"], a2["k2_winners"],
                r["step251_w4_all_mur_lanes_cap"], r["step251_w4_sqafree_lanes_cap"],
                a1["supply_S"], a1["exact_obstructed"], a1["obstructed_pct"],
                a2["supply_S"], a2["exact_obstructed"], a2["obstructed_pct"],
                a3["supply_S"], a3["exact_obstructed"], a3["obstructed_pct"],
                sy["bilateral_coset_Az"], sy["T_low_obstructed"], sy["T_up_obstructed"],
                sy["J_both_collision_credit"], sy["winner_share_of_Az_pct"],
            ])

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    print(
        f"\nSCRIPT 2 PASS: Chained Mirrored MUR & Bisection Auditor ({elapsed_ms} ms)\n"
        f"  - Updated baton : {args.baton}\n"
        f"  - Audit JSON    : {out_json}\n"
        f"  - Summary CSV   : {out_csv}"
    )


if __name__ == "__main__":
    main()