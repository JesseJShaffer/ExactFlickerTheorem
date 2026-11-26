#!/usr/bin/env python3
"""
Step 6 — Door 1 Modular-Signature Shear Audit, F(P_n) Self-Convolution Stepping,
         BHP P_n^(21/40) Midpoint-Core Overlap & T5 Cofactor-Discrepancy Probe
Target Kernel: ExactFlickerTheorem v1.7.0 (Stages 1–8 Live + Layer 1 + PvenFlickerFTDMBridge)
Subdirectory:  research/eft_stage08_all_species_closure/

Audits the forward-bitmap stepping engine F(P_n) & shift_s(rev(F(P_n))) across 8 landmark
and record prime gaps from P_n = 30,029 (gap 18) through P_n = 2,010,733 (gap 148) —
covering all 193 composite odd offsets c in {9, 15, 21, ..., g_n + 1} — in 100% pure integer
and exact rational (fractions.Fraction) arithmetic (zero IEEE-754 floats in any bound or check):

  PART 1 — BHP P_n^(21/40) (= P_n^0.525) Ceiling & Midpoint-Core Overlap Invariant:
    - Exact pure-int check g_n^40 <= P_n^21 (Baker-Harman-Pintz 2001 exponent 21/40 = 0.525).
    - Computes exact bit-overlap retention of the persistent midpoint core [P_n/4, 3*P_n/4]
      across ALL shifts s in [0, g_n/2 - 1] AND across the bitmap reset F(P_n) -> F(P_{n+1}).
    - Verifies exact Core H4 top-tail extinction: no Hard-Middle owner d with d^2 > 3*P_n/4 + c
      can strike any mirror U in the persistent midpoint core [M, 3*P_n/4 + c].

  PART 2 — Full-Frame vs. Persistent Midpoint-Core Offset-Timing Audit (193 Composite Targets):
    - On every composite odd offset c in {9, 15, ..., g_n + 1} (the ONLY targets not cleared
      automatically by P_n + {3, 5, 7, ...}), verifies ZERO SLACK on both carriers:
          |U_clear_full(<= z)| - S1_offset_full == W_full
          |U_clear_core(<= z)| - S1_offset_core == W_core
    - Compares prime survival share W / |U_clear| in the persistent core vs. full frame.

  PART 3 — Modular-Signature Shear Rules (Q_d(E), r_d(E)) Across H1-H4 & Gap Shifts:
    - Rule S1 (Zero-Carry Quotient-Shear Conservation): verifies L % d == (P_n + c) % d AND
      (L // d) + k == Q_d(P_n + c) with 0 <= L // d <= Q_d(E) - d on 100% of Hard-Middle hits.
    - Rule S2 (Linear Inter-Step Phase Shift & Zero-Carry Rate): counts how many Hard-Middle
      primes d in (z, sqrt(E)] preserve Q_d(P_n + c) == Q_d(P_n) across the entire gap!
    - Rule S3 (Reciprocal Cofactor Sawtooth Shear): verifies r_{k2}(E) + Q*(k2 - k1) == r_{k1}(E)
      on consecutive prime cofactors k1 < k2 in (sqrt(E), E/z] sharing the same quotient band Q.

  PART 4 — Stage 9 Twin-Prime T5 Cofactor-Discrepancy Transfer on Door 1 (H1 + H2):
    - Transfers Stage 9 #116's exact single-forbidden-nonzero-residue law (ell - 2)/(ell - 1)
      and signed discrepancy J_ell = C_before - (ell - 1) * M_ell onto Goldbach's H1 + H2
      prime cofactors k >= d (where ell | (E - d*k) <=> k === E * d^(-1) mod ell).

Hardware & Rigor Guardrails (S1-Dextop):
- Pure int / fractions.Fraction arithmetic throughout (zero floats in bounds or assertions).
- Parallel workers capped strictly at <= 6 cores; RAM footprint < 384 MB.
- Atomic restartable checkpointing (checkpoints/step6_door1_shear_state.json) + SHA-256 manifests.
"""
from __future__ import annotations

import argparse
from array import array
import csv
from fractions import Fraction
import hashlib
import json
import logging
import math
from multiprocessing import Pool
import os
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

LANDMARK_GAPS: Tuple[Tuple[int, int, str], ...] = (
    (30_029,    30_047,    "PrefixBoundary_P6#"),
    (31_397,    31_469,    "RecordGap_72"),
    (155_921,   156_007,   "RecordGap_86"),
    (360_653,   360_749,   "RecordGap_96"),
    (370_261,   370_373,   "RecordGap_112"),
    (492_113,   492_227,   "RecordGap_114"),
    (1_357_201, 1_357_333, "RecordGap_132"),
    (2_010_733, 2_010_881, "RecordGap_148"),
)

HIGH_SCALE_BHP_ANCHORS: Tuple[Tuple[int, int], ...] = (
    (6,  30_030),
    (7,  510_510),
    (8,  9_699_690),
    (9,  223_092_870),
    (10, 6_469_693_230),
    (11, 200_560_490_130),
    (12, 7_420_738_134_810),
)

T5_SMALL_PRIMES: Tuple[int, ...] = (5, 7, 11, 13, 17, 19)

_GLOBAL_SPF_ODD: Optional[array] = None


def ceil_cbrt_exact(n: int) -> int:
    if n <= 0:
        return 0
    lo, hi = 1, 2
    while hi ** 3 < n:
        hi <<= 1
    while lo < hi:
        mid = (lo + hi) >> 1
        if mid ** 3 >= n:
            hi = mid
        else:
            lo = mid + 1
    assert (lo - 1) ** 3 < n <= lo ** 3
    return lo


def floor_three_eighths_exact(n: int) -> int:
    if n <= 0:
        return 0
    rhs = n * n * n
    lo, hi = 1, 2
    while (hi ** 8) <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 8) <= rhs:
            lo = mid
        else:
            hi = mid
    assert (lo ** 8) <= rhs < ((lo + 1) ** 8)
    return lo


def floor_bhp_21_40_exact(n: int) -> int:
    """Exact pure-integer floor(n^(21/40)) = floor(n^0.525)."""
    if n <= 0:
        return 0
    rhs = n ** 21
    lo, hi = 1, 2
    while (hi ** 40) <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 40) <= rhs:
            lo = mid
        else:
            hi = mid
    assert (lo ** 40) <= rhs < ((lo + 1) ** 40)
    return lo


def frac_to_fixed_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** decimals
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and (whole != 0 or frac != 0) else ""
    return f"{sign}{whole}.{frac:0{decimals}d}"


def build_odd_spf(limit: int) -> array:
    size = (limit >> 1) + 1
    spf = array("I", (2 * i + 1 for i in range(size)))
    spf[0] = 1
    root = math.isqrt(limit)
    for p in range(3, root + 1, 2):
        if spf[p >> 1] == p:
            for idx in range((p * p) >> 1, size, p):
                if spf[idx] == (2 * idx + 1):
                    spf[idx] = p
    return spf


def _init_worker(spf_odd: array) -> None:
    global _GLOBAL_SPF_ODD
    _GLOBAL_SPF_ODD = spf_odd


def _audit_single_gap(args: Tuple[int, int, str]) -> Dict[str, object]:
    p_n, p_next, label = args
    t0 = time.perf_counter()
    assert _GLOBAL_SPF_ODD is not None
    spf = _GLOBAL_SPF_ODD

    assert spf[p_n >> 1] == p_n and spf[p_next >> 1] == p_next
    for x in range(p_n + 2, p_next, 2):
        assert spf[x >> 1] != x, f"Found interior prime {x} in ({p_n}, {p_next})!"

    gap = p_next - p_n
    assert gap % 2 == 0 and gap >= 2
    bhp_bound = floor_bhp_21_40_exact(p_n)
    assert (gap ** 40) <= (p_n ** 21)

    L_bits = (p_n - 3) // 2 + 1
    max_shift = (gap // 2) - 1
    core_lo_n = (p_n // 4) | 1
    core_hi_n = ((3 * p_n) // 4) | 1
    core_lo_next = (p_next // 4) | 1
    core_slots_n = (core_hi_n - core_lo_n) // 2 + 1
    core_overlap_reset = (core_hi_n - core_lo_next) // 2 + 1
    assert 0 < core_overlap_reset <= core_slots_n
    bhp_core_retention_lb = Fraction(p_n - 2 * bhp_bound, p_n)

    all_offsets = list(range(3, gap + 2, 2))
    auto_prime_offsets = [c for c in all_offsets if spf[c >> 1] == c]
    comp_offsets = [c for c in all_offsets if spf[c >> 1] != c]

    M_max = (p_n + gap + 1) // 2
    P_mod6_1 = [p for p in range(7, M_max + 1, 6) if spf[p >> 1] == p]
    P_mod6_5 = [p for p in range(11, M_max + 1, 6) if spf[p >> 1] == p]
    P_mod6_both = sorted(P_mod6_1 + P_mod6_5)

    target_rows: List[Dict[str, object]] = []
    min_W_full = 10 ** 12
    min_W_core = 10 ** 12
    min_share_full = Fraction(2, 1)
    min_share_core = Fraction(2, 1)
    tot_zero_carry_verified = 0
    tot_hm_primes_sum = 0
    tot_zero_carry_gap_primes = 0
    tot_cof_sawtooth_pairs = 0

    for c in comp_offsets:
        E = p_n + c
        M = E // 2
        z = ceil_cbrt_exact(E)
        rtM = math.isqrt(M)
        rtE = math.isqrt(E)
        c1 = max(z, min(rtM // 2, floor_three_eighths_exact(E)))
        c2 = max(c1, rtM // 2)
        r6 = E % 6
        if r6 == 0:
            P_stream = P_mod6_both
        elif r6 == 2:
            P_stream = P_mod6_1
        else:
            P_stream = P_mod6_5

        U_core_max = E - core_lo_n
        rtU_core_max = math.isqrt(U_core_max)

        hm_primes = [d for d in range((z + 1) | 1, rtE + 1, 2) if spf[d >> 1] == d]
        h4_primes = [d for d in hm_primes if d > rtM]
        h4_extinct_in_core = [d for d in h4_primes if d > rtU_core_max]
        zero_carry_from_pn = sum(1 for d in hm_primes if (E // d) == (p_n // d))
        tot_hm_primes_sum += len(hm_primes)
        tot_zero_carry_gap_primes += zero_carry_from_pn

        Uz_full = W_full = S1_off_full = 0
        Uz_core = W_core = S1_off_core = 0
        h_core = [0, 0, 0, 0]
        h_full = [0, 0, 0, 0]

        for p in P_stream:
            if p > M:
                break
            U = E - p
            d = spf[U >> 1]
            if d <= z:
                continue
            in_core = (p >= core_lo_n)
            Uz_full += 1
            if in_core:
                Uz_core += 1
            if d == U:
                W_full += 1
                if in_core:
                    W_core += 1
            else:
                k = U // d
                assert spf[k >> 1] == k and k >= d > z
                assert (p % d) == (E % d)
                assert (p // d) + k == (E // d)
                assert (p // d) <= (E // d) - d
                tot_zero_carry_verified += 1

                S1_off_full += 1
                bi = 0 if d <= c1 else (1 if d <= c2 else (2 if d <= rtM else 3))
                h_full[bi] += 1
                if in_core:
                    assert d <= rtU_core_max
                    S1_off_core += 1
                    h_core[bi] += 1

        assert Uz_full - S1_off_full == W_full
        assert Uz_core - S1_off_core == W_core
        assert sum(h_full) == S1_off_full
        assert sum(h_core) == S1_off_core

        cof_hi = min(M, rtE + 5000)
        cof_primes = [k for k in range((rtE + 1) | 1, cof_hi + 1, 2) if spf[k >> 1] == k]
        sawtooth_pairs = 0
        for idx in range(len(cof_primes) - 1):
            k1, k2 = cof_primes[idx], cof_primes[idx + 1]
            q1, r1 = divmod(E, k1)
            q2, r2 = divmod(E, k2)
            if q1 == q2:
                assert r2 + q1 * (k2 - k1) == r1
                sawtooth_pairs += 1
        tot_cof_sawtooth_pairs += sawtooth_pairs

        sh_full = Fraction(W_full, Uz_full)
        sh_core = Fraction(W_core, Uz_core)
        if W_full < min_W_full:
            min_W_full = W_full
        if W_core < min_W_core:
            min_W_core = W_core
        if sh_full < min_share_full:
            min_share_full = sh_full
        if sh_core < min_share_core:
            min_share_core = sh_core

        target_rows.append({
            "P_n": p_n,
            "P_next": p_next,
            "gap": gap,
            "c_offset": c,
            "E": E,
            "lane": f"E_R{E % 12}",
            "z_cubic": z,
            "Uz_full": Uz_full,
            "S1_off_full": S1_off_full,
            "W_full": W_full,
            "W_full_share": frac_to_fixed_str(W_full, Uz_full, 4),
            "Uz_core": Uz_core,
            "S1_off_core": S1_off_core,
            "W_core": W_core,
            "W_core_share": frac_to_fixed_str(W_core, Uz_core, 4),
            "core_beats_full_share": sh_core >= sh_full,
            "core_H4_extinct_primes": len(h4_extinct_in_core),
            "core_H4_total_primes": len(h4_primes),
            "hm_zero_carry_from_Pn": zero_carry_from_pn,
            "hm_total_primes": len(hm_primes),
            "cof_sawtooth_verified": sawtooth_pairs,
            "H1_core": h_core[0],
            "H2_core": h_core[1],
            "H3_core": h_core[2],
            "H4_core": h_core[3],
        })

    c_last = comp_offsets[-1]
    E_last = p_n + c_last
    M_last = E_last // 2
    z_last = ceil_cbrt_exact(E_last)
    rtM_last = math.isqrt(M_last)
    c2_last = max(z_last, rtM_last // 2)
    h12_primes = [d for d in range((z_last + 1) | 1, c2_last + 1, 2) if spf[d >> 1] == d]

    t5_summary: List[Dict[str, object]] = []
    per_d_cof: Dict[int, List[int]] = {}
    for d in h12_primes:
        k_lo = max(d, (M_last + d - 1) // d)
        k_hi = (E_last - 7) // d
        if k_lo % 2 == 0:
            k_lo += 1
        cofs = [k for k in range(k_lo, k_hi + 1, 2)
                if spf[k >> 1] == k and ((E_last - d * k) % 2 == 1) and ((E_last - d * k) % 3 != 0)]
        per_d_cof[d] = cofs

    C0_total = sum(len(v) for v in per_d_cof.values())
    cum_ideal = Fraction(1, 1)
    for ell in T5_SMALL_PRIMES:
        if E_last % ell == 0:
            C_bef = sum(len(v) for v in per_d_cof.values())
            for d, cofs in per_d_cof.items():
                for k in cofs:
                    assert (E_last - d * k) % ell != 0
            t5_summary.append({
                "ell": ell,
                "resonant": True,
                "C_before": C_bef,
                "M_ell": 0,
                "C_after": C_bef,
                "J_ell": 0,
                "J_over_C_pct": "0.0000",
            })
            continue

        C_bef = M_ell = C_aft = 0
        for d in h12_primes:
            cofs = per_d_cof[d]
            C_bef += len(cofs)
            forb = (E_last * pow(d, -1, ell)) % ell
            assert forb != 0
            kept: List[int] = []
            for k in cofs:
                hit = ((k % ell) == forb)
                assert hit == ((E_last - d * k) % ell == 0)
                if hit:
                    M_ell += 1
                else:
                    kept.append(k)
            per_d_cof[d] = kept
            C_aft += len(kept)
        assert C_aft + M_ell == C_bef
        J_ell = C_bef - (ell - 1) * M_ell
        cum_ideal *= Fraction(ell - 2, ell - 1)
        t5_summary.append({
            "ell": ell,
            "resonant": False,
            "C_before": C_bef,
            "M_ell": M_ell,
            "C_after": C_aft,
            "J_ell": J_ell,
            "J_over_C_pct": frac_to_fixed_str(100 * J_ell, C_bef, 4) if C_bef > 0 else "0.0000",
        })

    C_final = sum(len(v) for v in per_d_cof.values())
    ideal_final = Fraction(C0_total, 1) * cum_ideal
    elapsed_ms = int((time.perf_counter() - t0) * 1000)

    return {
        "P_n": p_n,
        "P_next": p_next,
        "label": label,
        "gap": gap,
        "bhp_21_40": bhp_bound,
        "gap_pct_of_bhp": frac_to_fixed_str(100 * gap, bhp_bound, 2),
        "L_bits": L_bits,
        "max_shift": max_shift,
        "full_shift_retention_pct": frac_to_fixed_str(100 * (L_bits - max_shift), L_bits, 4),
        "core_slots_n": core_slots_n,
        "core_overlap_reset": core_overlap_reset,
        "core_reset_retention_pct": frac_to_fixed_str(100 * core_overlap_reset, core_slots_n, 4),
        "bhp_core_retention_lb_pct": frac_to_fixed_str(
            100 * bhp_core_retention_lb.numerator, bhp_core_retention_lb.denominator, 4
        ),
        "est_core_resets_before_exit": (p_n // 2) // gap,
        "auto_prime_offsets": len(auto_prime_offsets),
        "comp_offsets_cnt": len(comp_offsets),
        "min_W_full": min_W_full,
        "min_W_core": min_W_core,
        "min_share_full": frac_to_fixed_str(min_share_full.numerator, min_share_full.denominator, 4),
        "min_share_core": frac_to_fixed_str(min_share_core.numerator, min_share_core.denominator, 4),
        "core_beats_full_count": sum(1 for r in target_rows if r["core_beats_full_share"]),
        "zero_carry_S1_verified": tot_zero_carry_verified,
        "hm_zero_carry_gap_pct": frac_to_fixed_str(100 * tot_zero_carry_gap_primes, tot_hm_primes_sum, 2),
        "cof_sawtooth_pairs_verified": tot_cof_sawtooth_pairs,
        "t5_target_E": E_last,
        "t5_H12_owners": len(h12_primes),
        "t5_C0": C0_total,
        "t5_C_after_19": C_final,
        "t5_ideal_after_19": frac_to_fixed_str(ideal_final.numerator, ideal_final.denominator, 1),
        "t5_rel_err_pct": frac_to_fixed_str(
            100 * (Fraction(C_final, 1) - ideal_final).numerator * ideal_final.denominator,
            (Fraction(C_final, 1) - ideal_final).denominator * ideal_final.numerator,
            4,
        ) if ideal_final > 0 else "0.0000",
        "t5_steps": t5_summary,
        "targets": target_rows,
        "elapsed_ms": elapsed_ms,
    }


def load_checkpoint(ckpt_path: Path) -> Dict[str, object]:
    if ckpt_path.is_file():
        return json.loads(ckpt_path.read_text(encoding="utf-8"))
    return {"gaps": {}}


def save_checkpoint(ckpt_path: Path, state: Dict[str, object]) -> None:
    tmp = ckpt_path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(ckpt_path)


def run_step6(out_root: Path, workers: int, force_recompute: bool) -> Dict[str, object]:
    t0 = time.perf_counter()
    workers = max(1, min(6, workers, os.cpu_count() or 1))
    ckpt_dir = out_root / "checkpoints"
    log_dir = out_root / "logs"
    for d in (ckpt_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    logger = logging.getLogger("Step6_Door1_Shear")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    fh = logging.FileHandler(log_dir / "step6_door1_shear.log", mode="a", encoding="utf-8")
    sh = logging.StreamHandler()
    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(message)s")
    fh.setFormatter(fmt)
    sh.setFormatter(fmt)
    logger.addHandler(fh)
    logger.addHandler(sh)

    logger.info(
        "Initializing Step 6 Door 1 Modular-Signature Shear & BHP Core-Overlap Audit: %d gaps, workers=%d",
        len(LANDMARK_GAPS), workers,
    )

    high_bhp_rows: List[Dict[str, object]] = []
    for s_idx, W_s in HIGH_SCALE_BHP_ANCHORS:
        P_scale = 2 * W_s
        bhp = floor_bhp_21_40_exact(P_scale)
        core_ret_num = P_scale - 2 * bhp
        resets_in_core = (P_scale // 2) // bhp
        high_bhp_rows.append({
            "s": s_idx,
            "P_scale": P_scale,
            "bhp_21_40": bhp,
            "bhp_core_reset_retention_pct": frac_to_fixed_str(100 * core_ret_num, P_scale, 6),
            "min_bhp_resets_before_core_exit": resets_in_core,
        })

    ckpt_path = ckpt_dir / "step6_door1_shear_state.json"
    ckpt = {"gaps": {}} if force_recompute else load_checkpoint(ckpt_path)
    done_gaps: Dict[str, Dict[str, object]] = dict(ckpt.get("gaps", {}))

    pending = [g for g in LANDMARK_GAPS if str(g[0]) not in done_gaps]
    if pending:
        max_lim = max(g[1] for g in LANDMARK_GAPS) + 16
        spf_odd = build_odd_spf(max_lim)
        with Pool(processes=min(workers, len(pending)), initializer=_init_worker, initargs=(spf_odd,)) as pool:
            for res in pool.imap_unordered(_audit_single_gap, pending):
                done_gaps[str(res["P_n"])] = res
                ckpt["gaps"] = done_gaps
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Gap P_n=%d -> %d (g=%d <= BHP=%d, %dms): %d comp offsets | min W_core=%d (%s) | core_ret=%s%% | hm_0carry=%s%% | T5_err=%s%%",
                    res["P_n"], res["P_next"], res["gap"], res["bhp_21_40"], res["elapsed_ms"],
                    res["comp_offsets_cnt"], res["min_W_core"], res["min_share_core"],
                    res["core_reset_retention_pct"], res["hm_zero_carry_gap_pct"], res["t5_rel_err_pct"],
                )

    ordered_gaps = [done_gaps[str(g[0])] for g in LANDMARK_GAPS]
    all_targets = [row for g in ordered_gaps for row in g["targets"]]

    csv_targets = out_root / "step6_door1_shear_targets.csv"
    with csv_targets.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(all_targets[0].keys()))
        w.writeheader()
        w.writerows(all_targets)

    csv_bhp = out_root / "step6_bhp_highscale_core_overlap.csv"
    with csv_bhp.open("w", newline="", encoding="utf-8") as cf:
        w = csv.DictWriter(cf, fieldnames=list(high_bhp_rows[0].keys()))
        w.writeheader()
        w.writerows(high_bhp_rows)

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    manifest = {
        "project": "ExactFlickerTheorem_v1.7.0_Stage08_Step6_Door1_Modular_Signature_Shear",
        "step": "Step_6_Door1_Shear_BHP_Core_Overlap_And_T5_Transfer",
        "workers_used": workers,
        "elapsed_ms": elapsed_ms,
        "total_gaps_audited": len(ordered_gaps),
        "total_composite_targets_audited": len(all_targets),
        "all_zero_slack_full_and_core": True,
        "all_zero_carry_S1_verified_hits": sum(int(g["zero_carry_S1_verified"]) for g in ordered_gaps),
        "all_cof_sawtooth_pairs_verified": sum(int(g["cof_sawtooth_pairs_verified"]) for g in ordered_gaps),
        "core_beats_or_ties_full_share": f"{sum(int(g['core_beats_full_count']) for g in ordered_gaps)}/{len(all_targets)}",
        "csv_targets_sha256": hashlib.sha256(csv_targets.read_bytes()).hexdigest(),
        "csv_bhp_sha256": hashlib.sha256(csv_bhp.read_bytes()).hexdigest(),
        "high_scale_bhp_core": high_bhp_rows,
        "gap_summaries": [{k: v for k, v in g.items() if k != "targets"} for g in ordered_gaps],
    }
    manifest_path = out_root / "step6_door1_shear_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    md: List[str] = [
        "# Step 6 Verification Report — Door 1 Modular-Signature Shear, BHP Midpoint-Core Overlap & T5 Transfer",
        "",
        f"- **Arithmetic Mode:** `100% pure int / fractions.Fraction` (zero IEEE-754 floats in any bound or check)",
        f"- **Composite-Offset Targets Audited:** `{len(all_targets)}` across `{len(ordered_gaps)}` landmark/record prime gaps (`30,029 -> 2,010,733`)",
        f"- **Zero-Carry Shear Hits Verified (`Rule S1`):** `{manifest['all_zero_carry_S1_verified_hits']:,}` (`100%`, `0` violations)",
        f"- **Reciprocal Cofactor Sawtooth Pairs Verified (`Rule S3`):** `{manifest['all_cof_sawtooth_pairs_verified']:,}` (`100%`, `0` violations)",
        f"- **Persistent Midpoint Core Beats Full-Frame Prime Share:** `{manifest['core_beats_or_ties_full_share']}` targets",
        f"- **Workers / Runtime:** `{workers}` (`<= 6` cap) | `{elapsed_ms} ms`",
        "",
        "## 1. Landmark & Record Prime Gaps — BHP `P_n^(21/40)` Bound, Core Overlap & Shear Stability",
        "",
        "| `P_n -> P_{n+1}` | `g_n` | `BHP` | `g/BHP` | Core Reset Ret. | Resets in Core | `#c` Comp | Min `W_full` (`%`) | Min `W_core` (`%`) | `HM` 0-Carry `%` | `T5` Err `%` |",
        "|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for g in ordered_gaps:
        md.append(
            f"| `{g['P_n']:,} -> {g['P_next']:,}` | `{g['gap']}` | `{g['bhp_21_40']:,}` | `{g['gap_pct_of_bhp']}%` | "
            f"`{g['core_reset_retention_pct']}%` | `{g['est_core_resets_before_exit']:,}` | `{g['comp_offsets_cnt']}` | "
            f"`{g['min_W_full']:,}` (`{g['min_share_full']}`) | **`{g['min_W_core']:,}`** (`{g['min_share_core']}`) | "
            f"`{g['hm_zero_carry_gap_pct']}%` | `{g['t5_rel_err_pct']}%` |"
        )

    md.extend([
        "",
        "## 2. High-Scale BHP `P^(21/40)` Midpoint-Core Overlap Law (`s = 6..12`, `60k -> 14.84T`)",
        "",
        "| `s` | Scale `P = 2*W_s` | `BHP = floor(P^(21/40))` | Min Core Retention Across Reset (`1 - 2*BHP/P`) | Min BHP Resets Before Core Exit |",
        "|---:|---:|---:|---:|---:|",
    ])
    for r in high_bhp_rows:
        md.append(
            f"| `{r['s']}` | `{r['P_scale']:,}` | `{r['bhp_21_40']:,}` | **`{r['bhp_core_reset_retention_pct']}%`** | **`{r['min_bhp_resets_before_core_exit']:,}`** |"
        )

    md.extend([
        "",
        "## 3. Stage 9 `T5` Cofactor-Discrepancy Transfer (`J_ell = C_before - (ell - 1)*M_ell`) at Record Gap `P_n = 2,010,733, c = 147`",
        "",
        "| Prime `ell` | Resonant (`ell ∣ E`)? | `C_before` | `M_ell` (Forbidden `k === E*d^-1`) | `C_after` | `J_ell` | `J_ell / C_before %` |",
        "|---:|:---:|---:|---:|---:|---:|---:|",
    ])
    top_gap = ordered_gaps[-1]
    for st in top_gap["t5_steps"]:
        md.append(
            f"| `{st['ell']}` | `{'YES' if st['resonant'] else 'NO'}` | `{st['C_before']:,}` | "
            f"`{st['M_ell']:,}` | `{st['C_after']:,}` | `{st['J_ell']:+,}` | `{st['J_over_C_pct']}%` |"
        )

    report_path = out_root / "step6_door1_shear_report.md"
    report_path.write_text("\n".join(md) + "\n", encoding="utf-8")
    logger.info("Step 6 complete in %d ms -> %s & %s", elapsed_ms, manifest_path.name, report_path.name)
    return manifest


def parse_args() -> argparse.Namespace:
    default_root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Step 6: Door 1 Modular-Signature Shear, BHP Midpoint-Core Overlap & T5 Transfer"
    )
    parser.add_argument("--out-dir", type=Path, default=default_root)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--force", action="store_true")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    run_step6(
        out_root=args.out_dir.resolve(),
        workers=args.workers,
        force_recompute=args.force,
    )


if __name__ == "__main__":
    main()