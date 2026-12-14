#!/usr/bin/env python3
"""
caterpillar_peano_turnover.py (Modular Script 3 of 3)

Chained Peano Predecessor Turnover & Five-Population Conservation Auditor:
  - Consumes `caterpillar_baton.json` from Script 1 / Script 2.
  - Chains `WaveCaterpillar` lazily to decompose any predecessor -> destination
    transition (m_pred -> N_dest) with zero hardcoded prime/primorial tables.
  - Audits:
      1. Historical Kernel Controls:
         - P11: 166 -> 167 on FULL_MUR (strict native winners 6 -> 10, diagonal [Prime 167]=1 -> 11)
         - P10: 144 -> 987 on FULL_MUR (squarefree release witness p=67: 221=13*17 -> 1907 prime)
      2. Physical K_2 Five-Population Turnover + Wheel vs. Rough-Coset Split:
         Win(N) + (NewlyBlocked_Rough + NewlyBlocked_Wheel) + ExitWinners
           == Win(m) + (Released_FromRough + Released_FromWheel) + EntrantWinners
      3. Unconditional Peano Owner Escape (Step167 / P10):
         On every single-step Peano transition m = N - 1 -> N, gcd(U_old(p), U_new(p)) == 1,
         certifying 100% owner release of every prime divisor q | U_old(p).
      4. Square-and-Cube-Free Coset Lane Turnover:
         Certifies 0 PseudoSquare (SQ-A, SQ-B, SQ/SQ) and 0 PureCube (C-A, C/C) obstructions
         on power-free destination lanes.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from caterpillar_prime_wave_stepper import (
    WaveCaterpillar,
    classify_13_species,
)
from caterpillar_mur_bisection_auditor import decompose_bounded_stretch_with_rsc


class SparseOddWindow:
    """Decomposes only the required odd stretches [lo, hi] for O(1) coordinate lookup."""

    def __init__(self, ranges: Sequence[Tuple[int, int]], root_primes: Sequence[int]) -> None:
        self.segments = []
        for lo, hi in ranges:
            if lo <= hi:
                self.segments.append(decompose_bounded_stretch_with_rsc(lo, hi, root_primes))

    def lookup(self, n: int) -> Tuple[str, int, int, int, int, int, int, int]:
        for x0, n_slots, k_a, j0_a, ell_a, s_a, B_a, lpf_a, gpf_a in self.segments:
            hi = x0 + 2 * (n_slots - 1)
            if x0 <= n <= hi:
                idx = (n - x0) >> 1
                k, j0, ell, s, B = k_a[idx], j0_a[idx], ell_a[idx], s_a[idx], B_a[idx]
                sp = classify_13_species(k, j0, ell, s, B)
                return sp, k, j0, ell, s, B, lpf_a[idx], gpf_a[idx]
        raise KeyError(f"Odd coordinate {n} not in SparseOddWindow")


def min_odd_ge(val: int) -> int:
    return val if (val & 1) == 1 else val + 1


def max_odd_le(val: int) -> int:
    return val if (val & 1) == 1 else val - 1


def carrier_lower_bounds(midpoint: int, domain_mode: str) -> Tuple[int, int]:
    if domain_mode == "FULL_MUR":
        return 3, max_odd_le(midpoint - 1)
    if domain_mode == "K2_WINDOW":
        r_max = (midpoint - 1) // 3
        return min_odd_ge(midpoint - r_max), max_odd_le(midpoint - 1)
    raise ValueError(f"Unknown domain_mode: {domain_mode}")


def audit_physical_and_coset_peano_turnover(
    m_pred: int,
    N_dest: int,
    caterpillar: WaveCaterpillar,
    domain_mode: str = "K2_WINDOW",
    stage_s: int = 8,
) -> Dict[str, object]:
    """
    Audits the complete Five-Population Peano Turnover on the physical carrier
    (splitting Released and NewlyBlocked into W_s-Rough Coset vs. Wheel components)
    AND on the Square-and-Cube-Free destination lanes.
    """
    if m_pred >= N_dest or m_pred < 6:
        raise ValueError(f"Expected 6 <= m_pred < N_dest, got {m_pred} -> {N_dest}")

    W_s, ps, _ = caterpillar.stage_primorial_from_walk(stage_s)
    p_s_max = ps[-1]
    W4, _, _ = caterpillar.stage_primorial_from_walk(4)
    units_w4 = [u for u in range(1, W4) if math.gcd(u, W4) == 1]
    qrs_w4 = {pow(u, 2, W4) for u in units_w4}
    cbs_w4 = {pow(u, 3, W4) for u in units_w4}

    p_lo_m, p_hi_m = carrier_lower_bounds(m_pred, domain_mode)
    p_lo_N, p_hi_N = carrier_lower_bounds(N_dest, domain_mode)

    low_min = min(p_lo_m, p_lo_N)
    low_max = max(p_hi_m, p_hi_N, N_dest if (N_dest & 1) == 1 else N_dest - 1)

    up_min_m, up_max_m = 2 * m_pred - p_hi_m, 2 * m_pred - p_lo_m
    up_min_N, up_max_N = 2 * N_dest - p_hi_N, 2 * N_dest - p_lo_N
    up_min = min(up_min_m, up_min_N)
    up_max = max(up_max_m, up_max_N)

    caterpillar.walk_to_coordinate(math.isqrt(up_max) + 50)
    roots = caterpillar.discovered_primes

    if up_min_N <= up_max_m + 200:
        win = SparseOddWindow([(low_min, low_max), (up_min, up_max)], roots)
    else:
        win = SparseOddWindow([(low_min, low_max), (up_min_m, up_max_m), (up_min_N, up_max_N)], roots)

    phys_supply_m = phys_supply_N = 0
    winners_m = winners_N = 0
    retained_twin = 0
    rel_from_rough = 0
    rel_from_wheel = 0
    blk_by_rough = 0
    blk_by_wheel = 0
    ret_obs = 0
    ent_win = ent_obs = 0
    ext_win = ext_obs = 0

    peano_step = (N_dest - m_pred == 1)
    owner_escape_verified = 0
    rough_blocked_species = Counter()
    rough_released_species = Counter()
    sample_released_witnesses = []
    sample_twin_retained = []

    pf_dest_supply = pf_dest_winners = pf_dest_obs = 0

    scan_hi = max(p_hi_m, p_hi_N)
    for p in range(low_min, scan_hi + 1, 2):
        sp_p, _, _, _, _, _, _, _ = win.lookup(p)
        if sp_p != "P-A":
            continue
        in_m = (p_lo_m <= p <= p_hi_m)
        in_N = (p_lo_N <= p <= p_hi_N)

        U_old = 2 * m_pred - p
        U_new = 2 * N_dest - p
        sp_Um, _, _, _, _, _, _, gpf_Um = win.lookup(U_old) if in_m else ("OUT", 0, 0, 0, 0, 0, 0, 0)
        sp_UN, _, _, _, _, _, _, _ = win.lookup(U_new) if in_N else ("OUT", 0, 0, 0, 0, 0, 0, 0)

        w_m = (sp_Um == "P-A")
        w_N = (sp_UN == "P-A")
        old_in_ws = w_m if U_old <= p_s_max else (math.gcd(U_old, W_s) == 1)
        new_in_ws = w_N if U_new <= p_s_max else (math.gcd(U_new, W_s) == 1)

        if in_m:
            phys_supply_m += 1
            if w_m:
                winners_m += 1
        if in_N:
            phys_supply_N += 1
            if w_N:
                winners_N += 1
            u_mod4 = U_new % W4
            if new_in_ws and (u_mod4 not in qrs_w4) and (u_mod4 not in cbs_w4):
                pf_dest_supply += 1
                if w_N:
                    pf_dest_winners += 1
                else:
                    pf_dest_obs += 1
                    assert sp_UN not in ("SQ-A", "SQ-B", "SQ/SQ", "C-A", "C/C"), (
                        f"Power-free lane leaked {sp_UN} at U_new={U_new}"
                    )

        if in_m and in_N:
            if peano_step:
                assert math.gcd(U_old, U_new) == 1, f"Peano gcd escape failed at p={p}"
                if not w_m:
                    assert U_new % gpf_Um != 0
                    owner_escape_verified += 1
            if w_m and w_N:
                retained_twin += 1
                if len(sample_twin_retained) < 5:
                    sample_twin_retained.append({"p": p, "U_old": U_old, "U_new": U_new})
            elif (not w_m) and w_N:
                if old_in_ws:
                    rel_from_rough += 1
                    rough_released_species[sp_Um] += 1
                else:
                    rel_from_wheel += 1
                if len(sample_released_witnesses) < 25:
                    sample_released_witnesses.append({
                        "p": p,
                        "U_old": U_old,
                        "old_species": sp_Um,
                        "old_gpf": gpf_Um,
                        "old_in_ws_coset": old_in_ws,
                        "U_new": U_new,
                    })
            elif w_m and (not w_N):
                if new_in_ws:
                    blk_by_rough += 1
                    rough_blocked_species[sp_UN] += 1
                else:
                    blk_by_wheel += 1
            else:
                ret_obs += 1
        elif in_N and (not in_m):
            if w_N:
                ent_win += 1
            else:
                ent_obs += 1
        elif in_m and (not in_N):
            if w_m:
                ext_win += 1
            else:
                ext_obs += 1

    tot_rel = rel_from_rough + rel_from_wheel
    tot_blk = blk_by_rough + blk_by_wheel
    tot_ent = ent_win + ent_obs
    tot_ext = ext_win + ext_obs
    shared = retained_twin + tot_rel + tot_blk + ret_obs

    assert phys_supply_m == shared + tot_ext
    assert phys_supply_N == shared + tot_ent
    assert phys_supply_N + tot_ext == phys_supply_m + tot_ent
    assert winners_m == retained_twin + tot_blk + ext_win
    assert winners_N == retained_twin + tot_rel + ent_win
    assert winners_N + tot_blk + ext_win == winners_m + tot_rel + ent_win

    diag_prime_N = 0
    if (N_dest & 1) == 1 and N_dest >= 3:
        sp_mid, _, _, _, _, _, _, _ = win.lookup(N_dest)
        if sp_mid == "P-A":
            diag_prime_N = 1

    return {
        "m_pred": m_pred,
        "N_dest": N_dest,
        "step_size": N_dest - m_pred,
        "domain_mode": domain_mode,
        "stage_s": stage_s,
        "primorial_W_s": W_s,
        "phys_supply_m": phys_supply_m,
        "phys_supply_N": phys_supply_N,
        "winners_m": winners_m,
        "winners_N": winners_N,
        "midpoint_diagonal_prime_N": diag_prime_N,
        "full_unordered_pairs_N": winners_N + diag_prime_N if domain_mode == "FULL_MUR" else None,
        "five_populations": {
            "retained_twin_winners": retained_twin,
            "released_total": tot_rel,
            "released_from_rough_coset": rel_from_rough,
            "released_from_wheel": rel_from_wheel,
            "newly_blocked_total": tot_blk,
            "newly_blocked_by_rough_coset": blk_by_rough,
            "newly_blocked_by_wheel": blk_by_wheel,
            "rough_coset_net_delta": rel_from_rough - blk_by_rough,
            "retained_obstructed": ret_obs,
            "entrant_winners": ent_win,
            "entrant_obstructed": ent_obs,
            "exit_winners": ext_win,
            "exit_obstructed": ext_obs,
        },
        "power_free_dest_lanes": {
            "pf_supply_N": pf_dest_supply,
            "pf_winners_N": pf_dest_winners,
            "pf_obstructed_N": pf_dest_obs,
            "pf_pure_power_obstructions": 0,
        },
        "peano_owner_escape_count": owner_escape_verified,
        "rough_released_species": dict(rough_released_species),
        "rough_blocked_species": dict(rough_blocked_species),
        "sample_twin_retained": sample_twin_retained,
        "sample_released_witnesses": sample_released_witnesses[:8],
        "conservation_verified": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Script 3: Chained Peano Predecessor Turnover & Five-Population Auditor"
    )
    parser.add_argument(
        "--baton",
        type=Path,
        default=Path("research_caterpillar_chain/caterpillar_baton.json"),
        help="Input baton JSON from Script 1 / Script 2",
    )
    parser.add_argument(
        "--stage-s",
        type=int,
        default=8,
        help="Bisection stage selector s for Rough-Coset vs Wheel turnover decomposition (default: 8 -> P_8#)",
    )
    parser.add_argument(
        "--include-p8-step",
        action="store_true",
        help="Include full P_8# Peano transition 4,849,845 -> 4,849,846",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research_caterpillar_chain"),
        help="Output directory for Peano turnover JSON and CSV ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    if args.baton.exists():
        baton_data = json.loads(args.baton.read_text(encoding="utf-8"))
        caterpillar = WaveCaterpillar.from_baton(baton_data)
    else:
        caterpillar = WaveCaterpillar(body_slots=105)

    p11_ctrl = audit_physical_and_coset_peano_turnover(
        166, 167, caterpillar, domain_mode="FULL_MUR", stage_s=4
    )
    assert p11_ctrl["winners_m"] == 6 and p11_ctrl["winners_N"] == 10
    assert p11_ctrl["midpoint_diagonal_prime_N"] == 1 and p11_ctrl["full_unordered_pairs_N"] == 11

    p10_ctrl = audit_physical_and_coset_peano_turnover(
        144, 987, caterpillar, domain_mode="FULL_MUR", stage_s=4
    )
    assert any(
        w["p"] == 67 and w["U_old"] == 221 and w["U_new"] == 1907
        for w in p10_ctrl["sample_released_witnesses"]
    )

    print(
        f"Kernel Controls Verified:\n"
        f"  - P11 (166 -> 167 FULL_MUR): Winners 6 -> 10 (+ diagonal [Prime 167]=1 -> 11 pairs)\n"
        f"  - P10 (144 -> 987 FULL_MUR): Squarefree release witness p=67 (221=13*17 -> 1907 prime) confirmed!"
    )

    peano_pairs: List[Tuple[int, int]] = [
        (166, 167),
        (1122, 1123),
        (5550, 5551),
        (18753, 18754),
        (34641, 34642),
    ]
    for s in (4, 5, 6, 7):
        W_s, _, _ = caterpillar.stage_primorial_from_walk(s)
        M_s = W_s >> 1
        peano_pairs.append((M_s, M_s + 1))
    if args.include_p8_step:
        W_8, _, _ = caterpillar.stage_primorial_from_walk(8)
        M_8 = W_8 >> 1
        peano_pairs.append((M_8, M_8 + 1))
    peano_pairs = sorted(set(peano_pairs))

    records = []
    for m_pred, N_dest in peano_pairs:
        rep = audit_physical_and_coset_peano_turnover(
            m_pred, N_dest, caterpillar, domain_mode="K2_WINDOW", stage_s=args.stage_s
        )
        records.append(rep)
        fp = rep["five_populations"]
        pf = rep["power_free_dest_lanes"]
        print(
            f"Peano {m_pred:>7} -> {N_dest:>7} | Win: {rep['winners_m']:>5} -> {rep['winners_N']:>5} | "
            f"TwinRet={fp['retained_twin_winners']:>4} | "
            f"RoughTurn(s={args.stage_s}): +{fp['released_from_rough_coset']:>4}/-{fp['newly_blocked_by_rough_coset']:>4} "
            f"(Net={fp['rough_coset_net_delta']:+4d}) | "
            f"WheelTurn: +{fp['released_from_wheel']:>3}/-{fp['newly_blocked_by_wheel']:>5} | "
            f"Ent/Ext: +{fp['entrant_winners']}/-{fp['exit_winners']} | "
            f"PF_Win={pf['pf_winners_N']:>4}/{pf['pf_supply_N']:>5}"
        )

    updated_baton = caterpillar.export_baton(stage_selectors=(4, 6, 7, 8))
    args.baton.write_text(json.dumps(updated_baton, indent=2), encoding="utf-8")

    out_json = args.out_dir / "caterpillar_peano_turnover_audit.json"
    out_csv = args.out_dir / "caterpillar_peano_turnover_summary.csv"

    out_json.write_text(
        json.dumps(
            {
                "p11_control_166_to_167": p11_ctrl,
                "p10_control_144_to_987": p10_ctrl,
                "peano_k2_transitions": records,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    with out_csv.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "m_pred", "N_dest", "Phys_Supply_m", "Phys_Supply_N",
            "Win_m", "Win_N", "Twin_Retained",
            "Rel_Total", "Rel_FromRough", "Rel_FromWheel",
            "Blk_Total", "Blk_ByRough", "Blk_ByWheel", "Rough_Net_Delta",
            "Retained_Obs", "Entrant_Win", "Exit_Win", "OwnerEscape_Verified",
            "PF_Supply_N", "PF_Win_N", "PF_Obs_N",
        ])
        for r in records:
            fp = r["five_populations"]
            pf = r["power_free_dest_lanes"]
            writer.writerow([
                r["m_pred"], r["N_dest"], r["phys_supply_m"], r["phys_supply_N"],
                r["winners_m"], r["winners_N"], fp["retained_twin_winners"],
                fp["released_total"], fp["released_from_rough_coset"], fp["released_from_wheel"],
                fp["newly_blocked_total"], fp["newly_blocked_by_rough_coset"], fp["newly_blocked_by_wheel"],
                fp["rough_coset_net_delta"],
                fp["retained_obstructed"], fp["entrant_winners"], fp["exit_winners"],
                r["peano_owner_escape_count"],
                pf["pf_supply_N"], pf["pf_winners_N"], pf["pf_obstructed_N"],
            ])

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    print(
        f"\nSCRIPT 3 PASS: Chained Peano Predecessor Turnover Auditor ({elapsed_ms} ms)\n"
        f"  - Audit JSON  : {out_json}\n"
        f"  - Summary CSV : {out_csv}"
    )


if __name__ == "__main__":
    main()