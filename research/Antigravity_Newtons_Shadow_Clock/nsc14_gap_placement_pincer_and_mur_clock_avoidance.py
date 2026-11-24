#!/usr/bin/env python3
"""
NSC-14: Why Is the MUR Bitmap Always True?
Gap-Placement Asymmetry, Stage 1 -> Stage 2 (Q_M, C_M, F_3) Pincer on Centered
3-Coupling MUR Frames (W--, W-+, W++), Terminating Newton Breakpoints,
Cross-Lag LPF-Owner / 4-Slot Turnover, and Minimal Replay Stencils Across Maximal Gaps.

Pure Python standard library (zero external dependencies).
Strictly isolated in ExactFlickerTheorem/research/Antigravity_Newtons_Shadow_Clock/.
ZERO upper-prime oracle used to build any Stage 1/2 certificate; post-hoc audit only.
"""

import bisect
import heapq
import json
import math
import time
from array import array
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

OUT_JSON = Path(__file__).resolve().parent / "nsc14_results.json"


def sieve_bytes(limit: int) -> bytearray:
    p = bytearray(b"\x01") * (limit + 1)
    p[0] = p[1] = 0
    for q in range(2, math.isqrt(limit) + 1):
        if p[q]:
            p[q * q :: q] = bytearray(len(range(q * q, limit + 1, q)))
    return p


def spf_array(limit: int) -> array:
    spf = array("I", range(limit + 1))
    for q in range(2, math.isqrt(limit) + 1):
        if spf[q] == q:
            for m in range(q * q, limit + 1, q):
                if spf[m] == m:
                    spf[m] = q
    return spf


def burau_energy(pts: list[int]) -> int:
    return sum((pts[i + 1] - pts[i]) ** 2 for i in range(len(pts) - 1))


def qm_energy(M: int, pts: list[int]) -> int:
    m4 = 4 * M * M
    return sum((pts[i + 1] - pts[i]) ** 2 * (m4 + (pts[i] + pts[i + 1]) ** 2) for i in range(len(pts) - 1))


def f3_energy(M: int, pts: list[int]) -> int:
    m8 = 8 * M * M
    return sum((pts[i + 1] - pts[i]) ** 2 * (m8 + (pts[i] + pts[i + 1]) ** 2) for i in range(len(pts) - 1))


def cm_energy_frac(M: int, pts: list[int]) -> Fraction:
    m2 = M * M
    m4 = 4 * m2
    tot = Fraction(0, 1)
    for i in range(len(pts) - 1):
        x, y = pts[i], pts[i + 1]
        tot += Fraction(m4 * (y - x) ** 2, (m2 + x * x) * (m2 + y * y))
    return tot


def greedy_cap_floor_int(gap_energies: list[int], deficit: int) -> int:
    if deficit <= 0 or not gap_energies:
        return 0
    heap = [(-e / 2.0, e, 1) for e in gap_energies if e > 0]
    heapq.heapify(heap)
    acc = Fraction(0, 1)
    k = 0
    while heap and acc < deficit:
        _, e, step = heapq.heappop(heap)
        acc += Fraction(e, step * (step + 1))
        k += 1
        nxt = step + 1
        heapq.heappush(heap, (-e / (nxt * (nxt + 1)), e, nxt))
    return k


def greedy_cap_floor_frac(gap_energies: list[Fraction], deficit: Fraction) -> int:
    if deficit <= 0 or not gap_energies:
        return 0
    heap = [(-float(e) / 2.0, i, e, 1) for i, e in enumerate(gap_energies) if e > 0]
    heapq.heapify(heap)
    acc = Fraction(0, 1)
    k = 0
    while heap and acc < deficit:
        _, i, e, step = heapq.heappop(heap)
        acc += e / (step * (step + 1))
        k += 1
        nxt = step + 1
        heapq.heappush(heap, (-float(e) / (nxt * (nxt + 1)), i, e, nxt))
    return k


def run_experiment_a():
    t0 = time.time()
    M_ranges = [
        ("M~3k", range(3000, 3036)),
        ("M~10k", range(10000, 10036)),
        ("M~30k", range(30000, 30036)),
    ]
    max_E = 2 * 30036
    is_p = sieve_bytes(max_E)
    spf = spf_array(max_E)
    primes_all = [i for i in range(2, max_E + 1) if is_p[i]]

    summary = {}
    for label, m_rng in M_ranges:
        stats_raw = defaultdict(int)
        stats_pruned = defaultdict(int)
        coupling_stats = {
            "W--": defaultdict(int),
            "W-+": defaultdict(int),
            "W++": defaultdict(int),
        }
        placement_asymmetry = {
            "matched_cells": 0,
            "R_more_uniform_burau": 0,
            "R_outward_qm_wins": 0,
            "R_inward_cm_wins": 0,
            "qm_cm_disagree": 0,
        }
        examples = []

        for M in m_rng:
            E = 2 * M
            z_sq = math.isqrt(M)
            e_mod6 = E % 6
            if e_mod6 == 4:
                coup = "W--"
                rail_pairs = [(5, 5)]
            elif e_mod6 == 0:
                coup = "W-+"
                rail_pairs = [(5, 1), (1, 5)]
            else:
                coup = "W++"
                rail_pairs = [(1, 1)]

            p_band = [p for p in primes_all if z_sq < p <= math.isqrt(2 * M)]
            all_p_hi = [p for p in primes_all if z_sq < p < 2 * M]

            for r_lo_mod6, r_hi_mod6 in rail_pairs:
                R_all = []
                # Fast scan using spf[b] > z_sq (exact equivalence to z_sq-roughness!)
                for a in range(5, M):
                    if a % 6 != r_lo_mod6 or not is_p[a] or math.gcd(a, M) != 1:
                        continue
                    r = M - a
                    b = M + r
                    if spf[b] > z_sq:
                        R_all.append(r)
                R_all.reverse()  # sorted ascending by r

                S_raw_set = set()
                S_pruned_set = set()
                for p in p_band:
                    q_min = max(p, (M // p) + 1)
                    q_max = (2 * M - 5) // p
                    if q_min > q_max:
                        continue
                    i0 = bisect.bisect_left(all_p_hi, q_min)
                    i1 = bisect.bisect_right(all_p_hi, q_max)
                    for idx_q in range(i0, i1):
                        q = all_p_hi[idx_q]
                        b = p * q
                        if b % 6 != r_hi_mod6 or math.gcd(b, M) != 1:
                            continue
                        r = b - M
                        S_raw_set.add(r)
                        a = E - b
                        if a >= 5 and math.gcd(a, 210) == 1:
                            S_pruned_set.add(r)

                S_raw = sorted(S_raw_set)
                S_pruned = sorted(S_pruned_set)

                n_cells = 16
                step = (M - 2) / n_cells
                for ci in range(n_cells):
                    lo_c = int(round(ci * step))
                    hi_c = int(round((ci + 1) * step))
                    if hi_c <= lo_c + 2:
                        continue
                    iR0 = bisect.bisect_right(R_all, lo_c)
                    iR1 = bisect.bisect_left(R_all, hi_c)
                    Rc = R_all[iR0:iR1]
                    if not Rc:
                        continue
                    for tag, S_list, st_dict in [("raw", S_raw, stats_raw), ("pruned", S_pruned, stats_pruned)]:
                        iS0 = bisect.bisect_right(S_list, lo_c)
                        iS1 = bisect.bisect_left(S_list, hi_c)
                        Sc = S_list[iS0:iS1]
                        st_dict["nonempty_cells"] += 1
                        if len(Rc) > len(Sc):
                            st_dict["count_certified"] += 1
                            if tag == "pruned":
                                coupling_stats[coup]["count_certified"] += 1
                            continue
                        st_dict["count_inconclusive"] += 1
                        if tag == "pruned":
                            coupling_stats[coup]["count_inconclusive"] += 1
                        actual_w = len(set(Rc) - set(Sc))
                        if actual_w > 0:
                            st_dict["inconclusive_with_true_witness"] += 1
                            if tag == "pruned":
                                coupling_stats[coup]["inconclusive_with_true_witness"] += 1

                        Rp = [lo_c] + Rc + [hi_c]
                        Sp = [lo_c] + Sc + [hi_c]
                        dR = max(Rp[i + 1] - Rp[i] for i in range(len(Rp) - 1))
                        dS = max(Sp[i + 1] - Sp[i] for i in range(len(Sp) - 1))
                        eR = burau_energy(Rp)
                        eS = burau_energy(Sp)
                        qmR = qm_energy(M, Rp)
                        qmS = qm_energy(M, Sp)
                        f3R = f3_energy(M, Rp)
                        f3S = f3_energy(M, Sp)
                        cmR = cm_energy_frac(M, Rp)
                        cmS = cm_energy_frac(M, Sp)

                        old_burau = (dR < dS) or (eR < dS * dS)
                        tot_burau = (eR < eS)
                        qm_win = (qmR < qmS)
                        cm_win = (cmR < cmS)
                        f3_win = (f3R < f3S)
                        any_g233 = tot_burau or qm_win or cm_win or f3_win

                        if old_burau or any_g233:
                            assert actual_w > 0, f"Soundness failure at E={E}, cell=({lo_c},{hi_c})!"

                        if old_burau:
                            st_dict["rescued_old_burau"] += 1
                        if tot_burau:
                            st_dict["rescued_total_burau"] += 1
                        if qm_win:
                            st_dict["rescued_qm"] += 1
                        if cm_win:
                            st_dict["rescued_cm"] += 1
                        if f3_win:
                            st_dict["rescued_f3"] += 1
                        if any_g233:
                            st_dict["rescued_any_g233"] += 1
                            if not old_burau:
                                st_dict["new_rescues_beyond_old_burau"] += 1
                            if (qm_win or cm_win or f3_win) and (not old_burau) and (not tot_burau):
                                st_dict["pure_placement_rescues_beyond_burau"] += 1
                                if tag == "pruned" and len(examples) < 5:
                                    qm_gaps = [
                                        (Sp[i + 1] - Sp[i]) ** 2 * (4 * M * M + (Sp[i] + Sp[i + 1]) ** 2)
                                        for i in range(len(Sp) - 1)
                                    ]
                                    k_qm = greedy_cap_floor_int(qm_gaps, qmS - qmR) if qm_win else 0
                                    cm_gaps = [
                                        Fraction(4 * M * M * (Sp[i + 1] - Sp[i]) ** 2, (M * M + Sp[i] ** 2) * (M * M + Sp[i + 1] ** 2))
                                        for i in range(len(Sp) - 1)
                                    ]
                                    k_cm = greedy_cap_floor_frac(cm_gaps, cmS - cmR) if cm_win else 0
                                    examples.append({
                                        "E": E,
                                        "coupling": coup,
                                        "cell": [lo_c, hi_c],
                                        "R": Rc,
                                        "S_pruned": Sc,
                                        "actual_w": actual_w,
                                        "qm_win": qm_win,
                                        "cm_win": cm_win,
                                        "f3_win": f3_win,
                                        "k_qm": k_qm,
                                        "k_cm": k_cm,
                                    })
                        if tag == "pruned":
                            if any_g233:
                                coupling_stats[coup]["rescued_any_g233"] += 1
                            if old_burau:
                                coupling_stats[coup]["rescued_old_burau"] += 1
                            if len(Rc) == len(Sc) and actual_w > 0:
                                placement_asymmetry["matched_cells"] += 1
                                if eR < eS:
                                    placement_asymmetry["R_more_uniform_burau"] += 1
                                if qm_win:
                                    placement_asymmetry["R_outward_qm_wins"] += 1
                                if cm_win:
                                    placement_asymmetry["R_inward_cm_wins"] += 1
                                if qm_win != cm_win:
                                    placement_asymmetry["qm_cm_disagree"] += 1

        summary[label] = {
            "S_raw": dict(stats_raw),
            "S_pruned_W210": dict(stats_pruned),
            "by_coupling_pruned": {k: dict(v) for k, v in coupling_stats.items()},
            "matched_count_placement_asymmetry": placement_asymmetry,
            "pure_placement_examples": examples,
        }

    return {"runtime_s": round(time.time() - t0, 2), "scales": summary}


def run_experiment_b():
    t0 = time.time()
    H_lim = 400_000
    is_p = sieve_bytes(H_lim)
    spf = spf_array(H_lim)

    # B1: Cross-lag LPF-owner persistence & 4-slot coprime exclusion on 8! & 9!
    turnover_res = {}
    for N, H, W_sub in [(8, 40320, 10080), (9, 362880, 20000)]:
        donors = [a for a in range(241, W_sub, 2) if is_p[a]]
        E0 = H + 2
        targets = [E0 + 2 * s for s in range(60)]
        W_list = []
        lpf_maps = []
        for E in targets:
            w = 0
            mp = {}
            for a in donors:
                b = E - a
                if is_p[b]:
                    w += 1
                else:
                    mp[a] = int(spf[b])
            W_list.append(w)
            lpf_maps.append(mp)

        step_stats = {}
        for delta, d_idx in [(2, 1), (4, 2), (6, 3), (8, 4), (12, 6)]:
            same_owner_hits = 0
            same_owner_ext_ge5 = 0
            total_both_blocked = 0
            released_to_prime = 0
            newly_blocked = 0
            for i in range(len(targets) - d_idx):
                m1, m2 = lpf_maps[i], lpf_maps[i + d_idx]
                for a in donors:
                    b1, b2 = a in m1, a in m2
                    if b1 and not b2:
                        released_to_prime += 1
                    elif not b1 and b2:
                        newly_blocked += 1
                    elif b1 and b2:
                        total_both_blocked += 1
                        if m1[a] == m2[a]:
                            same_owner_hits += 1
                            if m1[a] >= 5:
                                same_owner_ext_ge5 += 1
            step_stats[f"delta_+{delta}"] = {
                "same_owner_all": same_owner_hits,
                "same_owner_ge5": same_owner_ext_ge5,
                "both_blocked": total_both_blocked,
                "released_to_prime": released_to_prime,
                "newly_blocked": newly_blocked,
                "same_owner_ge5_pct": round(100.0 * same_owner_ext_ge5 / max(1, total_both_blocked), 4),
            }
        turnover_res[f"{N}fact"] = {
            "H": H,
            "n_donors": len(donors),
            "min_W": min(W_list),
            "max_W": max(W_list),
            "steps": step_stats,
        }

    # B2: Terminating Newton Energy Breakpoint Density
    M0 = 10_000
    lo_r, hi_r = 5000, 5625
    fixed_donors = [a for a in range(M0 - hi_r, M0 - lo_r) if is_p[a] and a % 6 == 5]
    q_int_seq = []
    for dm in range(10):
        M = M0 + dm
        pts = [M - a for a in reversed(fixed_donors)]
        q_int_seq.append(qm_energy(M, pts))
    d1 = [q_int_seq[i + 1] - q_int_seq[i] for i in range(len(q_int_seq) - 1)]
    d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
    d3 = [d2[i + 1] - d2[i] for i in range(len(d2) - 1)]
    assert all(x == 0 for x in d3), "Terminating Newton Δ^3 == 0 failed!"

    prev_S = None
    swaps_per_step = []
    sizes_S = []
    for dm in range(30):
        M = M0 + dm
        z_sq = math.isqrt(M)
        Sc = set()
        for r in range(lo_r + 1, hi_r):
            b = M + r
            if b % 6 != 5:
                continue
            if not is_p[b] and spf[b] > z_sq:
                Sc.add(b)  # track physical upper semiprime identity!
        sizes_S.append(len(Sc))
        if prev_S is not None:
            swaps_per_step.append(len(Sc ^ prev_S))
        prev_S = Sc

    newton_bp = {
        "M0": M0,
        "tile_radius": [lo_r, hi_r],
        "fixed_donors_count": len(fixed_donors),
        "exact_delta3_zero_verified": all(x == 0 for x in d3),
        "mean_S_size_in_tile": round(sum(sizes_S) / len(sizes_S), 2),
        "mean_phys_S_swaps_per_M_step": round(sum(swaps_per_step) / len(swaps_per_step), 2),
    }

    # B3: Minimal Backward-Replay Stencil |J_min| Across Record Prime Gaps (ForwardBitmapStepping)
    all_p = [i for i in range(2, H_lim + 1) if is_p[i]]
    record_gaps = []
    best_g = 0
    for i in range(len(all_p) - 1):
        g = all_p[i + 1] - all_p[i]
        if g > best_g and all_p[i] >= 113:
            best_g = g
            record_gaps.append((all_p[i], all_p[i + 1], g))

    stencil_results = []
    for P, Q, g in record_gaps:
        n_shifts = g // 2
        cand_j = [j for j in range(min(400, (P - 3) // 2)) if is_p[P - 2 * j]]
        cov = {}
        for j in cand_j:
            hits = {s for s in range(n_shifts) if is_p[3 + 2 * (s + j)]}
            if hits:
                cov[j] = hits
        uncovered = set(range(n_shifts))
        chosen = []
        while uncovered:
            best_j = max(cov.keys(), key=lambda j: (len(cov[j] & uncovered), -j))
            chosen.append(best_j)
            uncovered -= cov[best_j]
        for s in range(n_shifts):
            assert any(is_p[P - 2 * j] and is_p[3 + 2 * (s + j)] for j in chosen)
        stencil_results.append({
            "P": P,
            "Q": Q,
            "gap": g,
            "n_shifts": n_shifts,
            "min_stencil_size_greedy": len(chosen),
            "chosen_j": chosen,
            "max_lower_translate": 3 + 2 * (n_shifts - 1 + max(chosen)),
            "shifts_per_prime": round(n_shifts / len(chosen), 2),
        })

    return {
        "runtime_s": round(time.time() - t0, 2),
        "cross_lag_lpf_turnover": turnover_res,
        "terminating_newton_breakpoints": newton_bp,
        "record_gap_minimal_stencils": stencil_results,
    }


def main():
    t0 = time.time()
    print("=== NSC-14A: Stage 1 (W210) -> Stage 2 (Q_M, C_M, F_3) Gap-Placement Pincer on Centered 3-Coupling MUR ===")
    exp_a = run_experiment_a()
    print(f"Done ({exp_a['runtime_s']}s):")
    for sc, d in exp_a["scales"].items():
        r = d["S_raw"]
        p = d["S_pruned_W210"]
        asym = d["matched_count_placement_asymmetry"]
        print(f"  [{sc}]")
        print(
            f"    S_raw   : nonempty={r.get('nonempty_cells',0)}, cnt_cert={r.get('count_certified',0)}, "
            f"inconc={r.get('count_inconclusive',0)} (trueW={r.get('inconclusive_with_true_witness',0)}) | "
            f"oldB={r.get('rescued_old_burau',0)}, totB={r.get('rescued_total_burau',0)}, "
            f"Q_M={r.get('rescued_qm',0)}, C_M={r.get('rescued_cm',0)}, F3={r.get('rescued_f3',0)}, "
            f"ANY_G233={r.get('rescued_any_g233',0)} (+{r.get('new_rescues_beyond_old_burau',0)} over oldB, "
            f"pure_place={r.get('pure_placement_rescues_beyond_burau',0)})"
        )
        print(
            f"    S_pruned: nonempty={p.get('nonempty_cells',0)}, cnt_cert={p.get('count_certified',0)}, "
            f"inconc={p.get('count_inconclusive',0)} (trueW={p.get('inconclusive_with_true_witness',0)}) | "
            f"oldB={p.get('rescued_old_burau',0)}, totB={p.get('rescued_total_burau',0)}, "
            f"Q_M={p.get('rescued_qm',0)}, C_M={p.get('rescued_cm',0)}, F3={p.get('rescued_f3',0)}, "
            f"ANY_G233={p.get('rescued_any_g233',0)} (+{p.get('new_rescues_beyond_old_burau',0)} over oldB, "
            f"pure_place={p.get('pure_placement_rescues_beyond_burau',0)})"
        )
        print(f"    Matched-count placement asymmetry: {asym}")
        print(f"    By coupling (pruned): {d['by_coupling_pruned']}")

    print("\n=== NSC-14B: Cross-Lag LPF Turnover, Terminating Newton Breakpoints & Record-Gap Stencils ===")
    exp_b = run_experiment_b()
    print(f"Done ({exp_b['runtime_s']}s):")
    for k, v in exp_b["cross_lag_lpf_turnover"].items():
        print(f"  Turnover {k} (min_W={v['min_W']}): " + ", ".join(
            f"{sk}: same>=5={sv['same_owner_ge5']} ({sv['same_owner_ge5_pct']}%)" for sk, sv in v["steps"].items()
        ))
    print(f"  Terminating Newton breakpoints: {exp_b['terminating_newton_breakpoints']}")
    print("  Record-gap minimal replay stencils (ForwardBitmapStepping):")
    for s in exp_b["record_gap_minimal_stencils"]:
        print(
            f"    gap={s['gap']:3d} [{s['P']}..{s['Q']}] ({s['n_shifts']:3d} shifts) -> "
            f"|J_min|={s['min_stencil_size_greedy']} primes ({s['shifts_per_prime']} shifts/prime, max_lo={s['max_lower_translate']})"
        )

    out = {
        "script": "nsc14_gap_placement_pincer_and_mur_clock_avoidance.py",
        "total_runtime_s": round(time.time() - t0, 2),
        "experiment_a_stage1_stage2_pincer": exp_a,
        "experiment_b_mur_clock_turnover_and_stencils": exp_b,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"\nSaved receipt to {OUT_JSON} (total {out['total_runtime_s']}s)")


if __name__ == "__main__":
    main()
