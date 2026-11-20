#!/usr/bin/env python3
"""
Step 1 Precomputation — Full 5UP + ExactSpecies14 + PseudoSpecies9 + MUR Window Space
Target Kernel: ExactFlickerTheorem v1.7.0 (Stages 1–8 Live, #001–#114)
Subdirectory:  research/eft_stage08_all_species_closure/

Core Mandate ("All Numbers Matter — Zero Sieve Discard"):
1) Space 1 (5UP Cardinal Spine, X = 1..N_max):
   Decodes EVERY integer X with zero omitted coordinates across UnitProcession,
   SquaresProcession (PoS_max <= isqrt(X)), ScaleInvariantProcession, OmegaProcession,
   CanonicalRSC (R * S^2 * C^3 = A_sq * T_abs^2), IndexedRSC5Tuple (k, j, j0, ell, c0, s; B),
   ExactSpecies14 (#027), PseudoSpecies9 (#029), TriadicOccupancy8 (#029),
   PrimeEXSpecies9 (#021), Model-A/B Pseudo-Ranks (rho_A, rho_B, #028),
   Mod-12 Klein Rails (#030), Wave-Shear-Lighthouse (A = 30030, #088), and Stage Cosets (#039).
2) Space 2 (Bilateral MUR Window Alignment Tensor, M > 30,030):
   Retains 100% of physical odd MUR chords R_M = {0 <= r <= M - 3 : (M - r) odd}
   (|R_M| = (M - 1) // 2, zero chords discarded) and aligns ALL 13x13 ExactSpecies14
   and ALL 8x8 PseudoSpecies9 cells across:
   - Greedy Primorial Step-Down Cascade (510510 -> 30030 -> 2310 -> 210 -> 30 -> 6 -> Tip < 3 odds),
   - Five Variable MUR Windows (Full_Odd, Mod6_Ge7 + 3Div + LowerBoundary, SubHalf 2r < M,
     Mirrored Quarter A=4, B=1, and Mirrored Third A=6, B=1),
   - Complete Disjoint Pair-First-Owner + Cubic-Frontier Stratification of R_M.

Hardware & Rigor Guardrails (S1-Dextop):
- Pure integer arithmetic throughout (zero floats, zero math.log, zero heuristics).
- Parallel workers capped strictly at <= 6 cores; RAM footprint < 512 MB.
- Isolated per-chunk disk streaming (Parquet zstd if pyarrow available, else CSV) +
  restartable JSON checkpoints to prevent I/O race conditions and minimize NVMe wear.
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter
import csv
import hashlib
import json
import logging
import math
from multiprocessing import Pool
import os
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

try:
    import pyarrow as pa
    import pyarrow.parquet as pq
    HAS_PYARROW = True
except ImportError:
    HAS_PYARROW = False

EXACT_SPECIES_14: Tuple[str, ...] = (
    "UNIT", "P_A", "P_B", "SQ_A", "SQ_B", "SQ_SQ",
    "C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C",
    "P_SQ", "P_C", "SQ_C", "P_SQ_C",
)
EXACT14_IDX: Dict[str, int] = {name: i for i, name in enumerate(EXACT_SPECIES_14)}

PSEUDO_SPECIES_9: Tuple[str, ...] = (
    "PS_UNIT", "PS_PA", "PS_PB", "PS_SQ", "PS_C",
    "PS_P_SQ", "PS_P_C", "PS_SQ_C", "PS_P_SQ_C",
)
PSEUDO9_IDX: Dict[str, int] = {name: i for i, name in enumerate(PSEUDO_SPECIES_9)}

TRIADIC_8: Tuple[str, ...] = (
    "UnitNeutral", "PurePrime", "PureSquare", "PureCube",
    "SqPlusPrime", "CbPlusPrime", "CbPlusSq", "FullTriadic",
)
TRIADIC8_IDX: Dict[str, int] = {name: i for i, name in enumerate(TRIADIC_8)}

PRIMEEX_9: Tuple[str, ...] = (
    "BelowTwo", "Prime", "MixedSemiprime", "PrimeSquare",
    "ThreeFactorSquarefree", "SquareLikeThreeFactor", "PrimeCube",
    "HigherSquarefreeComplex", "HigherRepeatedComplex",
)
PRIMEEX9_IDX: Dict[str, int] = {name: i for i, name in enumerate(PRIMEEX_9)}

STAGE_PRIMES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19)
PRIMORIAL_CASCADE: Tuple[Tuple[int, int], ...] = (
    (17, 510510),
    (13, 30030),
    (11, 2310),
    (7, 210),
    (5, 30),
    (3, 6),
)
OCTAVE_MINIMA_EVENS: Tuple[int, ...] = (
    65498, 125912, 253508, 519602, 1042136, 2090584,
)

SPACE1_COLUMNS: Tuple[str, ...] = (
    "X", "parity", "unit_Y", "unit_Z", "pos_Y", "pos_Z", "gpf", "gpf_cof",
    "scale_Y", "scale_Z", "small_omega", "big_omega", "delta", "tau",
    "R", "S", "C", "A_sq", "T_abs",
    "k", "j", "j0", "ell", "c0", "s", "B", "pure_pk",
    "exact14_id", "pseudo9_id", "triadic8_id", "primeex9_id",
    "rho_A", "rho_B", "mod12_rail", "chiral_omega", "chi4",
    "wave_quot_30030", "wave_slot_30030", "sqrt_d_peeled", "sqrt_q_shear",
    "stage_coset_depth",
)

_GLOBAL_SPF_ODD: Optional[array] = None


def ceil_cbrt_exact(n: int) -> int:
    if n <= 0:
        return 0
    lo, hi = 1, math.isqrt(n) + 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid >= n:
            hi = mid
        else:
            lo = mid + 1
    assert (lo - 1) ** 3 < n <= lo ** 3
    return lo


def closed_form_chords_ge7(E: int) -> int:
    # Exact match to #031 SixRail_EvenSpecies.closedFormChordCountGe7
    if E % 2 != 0 or E < 14:
        return 0
    k = E // 12
    rem = E % 12
    if rem == 0:
        return 2 * (k - 1)
    if rem == 4:
        return k - 1
    if rem == 6:
        return 2 * k - 1
    return k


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


def local_rsc_registers(e: int) -> Tuple[int, int, int, int, int]:
    cb = min(e & 1, e >> 1)
    lin = (e & 1) - cb
    sq = (e >> 1) - cb
    sq_ind = 1 if sq >= 1 else 0
    sh_ind = sq_ind * cb
    return lin, sq, cb, sq_ind, sh_ind


def decode_integer_row(n: int, spf_odd: array, anchor_A: int = 30030) -> Tuple[int, ...]:
    if n == 1:
        return (
            1, 1, 1, 1, 1, 1, 1, 1,
            0, 0, 0, 0, 0, 1,
            1, 1, 1, 1, 1,
            0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0,
            0, 0, 1, 0, 1,
            0, 1, 1, 1,
            8,
        )

    pf: List[Tuple[int, int]] = []
    tmp = n
    if (tmp & 1) == 0:
        e2 = (tmp & -tmp).bit_length() - 1
        pf.append((2, e2))
        tmp >>= e2
    while tmp > 1:
        p = spf_odd[tmp >> 1]
        e = 0
        while tmp % p == 0:
            tmp //= p
            e += 1
        pf.append((p, e))

    lpf = pf[0][0]
    gpf = pf[-1][0]
    unit_Z = n // lpf
    gpf_cof = n // gpf

    # Exact Procession of Squares: max {d | n : d <= isqrt(n)}
    divs = [1]
    for p, e in pf:
        pe = 1
        added: List[int] = []
        for _ in range(e):
            pe *= p
            for d0 in divs:
                added.append(d0 * pe)
        divs.extend(added)
    tau = len(divs)
    root_n = math.isqrt(n)
    pos_Y = max(d for d in divs if d <= root_n)
    pos_Z = n // pos_Y

    scale_Y = n.bit_length() - 1
    scale_Z = n - (1 << scale_Y)

    R = S = C = 1
    k = j = ell = s = B = 0
    small_omega = len(pf)
    big_omega = 0
    chiral_omega = 0
    sqrt_d_peeled = 1

    for p, e in pf:
        big_omega += e
        if p % 6 == 5:
            chiral_omega += e
        if p <= root_n:
            sqrt_d_peeled *= (p ** e)
        lin, sq, cb, sq_ind, sh_ind = local_rsc_registers(e)
        if lin:
            R *= p
        if sq:
            S *= (p ** sq)
        if cb:
            C *= p
        k += lin
        j += sq_ind
        ell += cb
        s += sh_ind
        B += sq

    j0 = j - s
    c0 = ell - s
    delta = big_omega - small_omega
    A_sq = R * C
    T_abs = S * C
    pure_pk = k if (j == 0 and ell == 0) else 0

    # ExactSpecies14 (#027)
    if j == 0 and ell == 0:
        e14 = 1 if k == 1 else 2
    elif k == 0 and ell == 0:
        e14 = (3 if B == 1 else 4) if j == 1 else 5
    elif k == 0 and j0 == 0:
        if ell == 1:
            e14 = 6 if s == 0 else (7 if B == 1 else 8)
        else:
            e14 = 9
    elif ell == 0:
        e14 = 10
    elif j0 == 0:
        e14 = 11
    elif k == 0:
        e14 = 12
    else:
        e14 = 13

    # PseudoSpecies9 & TriadicOccupancy8 (#029)
    if j == 0 and ell == 0:
        ps9 = 1 if k == 1 else 2
        tr8 = 1
    elif k == 0 and ell == 0:
        ps9, tr8 = 3, 2
    elif k == 0 and j == 0:
        ps9, tr8 = 4, 3
    elif ell == 0:
        ps9, tr8 = 5, 4
    elif j == 0:
        ps9, tr8 = 6, 5
    elif k == 0:
        ps9, tr8 = 7, 6
    else:
        ps9, tr8 = 8, 7

    # PrimeEXSpecies9 (#021)
    if big_omega == 1:
        pex9 = 1
    elif big_omega == 2:
        pex9 = 2 if delta == 0 else 3
    elif big_omega == 3:
        pex9 = 4 if delta == 0 else (5 if delta == 1 else 6)
    else:
        pex9 = 7 if delta == 0 else 8

    rho_A = k + B + 2 * ell
    rho_B = k + ell + (1 if (B + ell) > 0 else 0)
    mod12_rail = (n % 12) if ((n & 1) == 1 and n % 3 != 0) else 0
    chi4 = 0 if ((n & 1) == 0) else (1 if (n & 3) == 1 else -1)
    wave_quot, wave_slot = divmod(n, anchor_A)
    sqrt_q_shear = n // sqrt_d_peeled

    stage_depth = 0
    for s_idx, p_st in enumerate(STAGE_PRIMES, start=1):
        if lpf <= p_st:
            break
        stage_depth = s_idx

    return (
        n, n & 1, lpf, unit_Z, pos_Y, pos_Z, gpf, gpf_cof,
        scale_Y, scale_Z, small_omega, big_omega, delta, tau,
        R, S, C, A_sq, T_abs,
        k, j, j0, ell, c0, s, B, pure_pk,
        e14, ps9, tr8, pex9,
        rho_A, rho_B, mod12_rail, chiral_omega, chi4,
        wave_quot, wave_slot, sqrt_d_peeled, sqrt_q_shear,
        stage_depth,
    )


def verify_kernel_crosswalk_fixtures(spf_odd: array) -> Dict[str, object]:
    expected = {
        1:    (1,  1,  1, "UNIT",     "PS_UNIT",   "UnitNeutral", 0, 0),
        13:   (13, 1,  1, "P_A",      "PS_PA",     "PurePrime",   1, 1),
        30:   (30, 1,  1, "P_B",      "PS_PB",     "PurePrime",   3, 3),
        32:   (1,  2,  2, "SQ_A_C_A", "PS_SQ_C",   "CbPlusSq",    3, 2),
        36:   (1,  6,  1, "SQ_SQ",    "PS_SQ",     "PureSquare",  2, 1),
        72:   (1,  3,  2, "SQ_C",     "PS_SQ_C",   "CbPlusSq",    3, 2),
        75:   (3,  5,  1, "P_SQ",     "PS_P_SQ",   "SqPlusPrime", 2, 2),
        81:   (1,  9,  1, "SQ_B",     "PS_SQ",     "PureSquare",  2, 1),
        96:   (3,  2,  2, "P_C",      "PS_P_SQ_C", "FullTriadic", 4, 3),
        128:  (1,  4,  2, "SQ_B_C_A", "PS_SQ_C",   "CbPlusSq",    4, 2),
        288:  (1,  6,  2, "SQ_C",     "PS_SQ_C",   "CbPlusSq",    4, 2),
        315:  (35, 3,  1, "P_SQ",     "PS_P_SQ",   "SqPlusPrime", 3, 3),
        360:  (5,  3,  2, "P_SQ_C",   "PS_P_SQ_C", "FullTriadic", 4, 3),
        540:  (5,  2,  3, "P_SQ_C",   "PS_P_SQ_C", "FullTriadic", 4, 3),
        1859: (11, 13, 1, "P_SQ",     "PS_P_SQ",   "SqPlusPrime", 2, 2),
        4725: (7,  5,  3, "P_SQ_C",   "PS_P_SQ_C", "FullTriadic", 4, 3),
    }
    checked = {}
    for n, exp in expected.items():
        row = decode_integer_row(n, spf_odd)
        R, S, C = row[14], row[15], row[16]
        A_sq, T_abs = row[17], row[18]
        assert R * (S * S) * (C * C * C) == n
        assert A_sq * (T_abs * T_abs) == n
        assert math.gcd(T_abs, A_sq) == C
        got = (
            R, S, C,
            EXACT_SPECIES_14[row[27]],
            PSEUDO_SPECIES_9[row[28]],
            TRIADIC_8[row[29]],
            row[31], row[32],
        )
        assert got == exp, f"Fixture mismatch at n={n}: got {got} != {exp}"
        checked[str(n)] = {
            "RSC": [R, S, C],
            "ExactSpecies14": got[3],
            "PseudoSpecies9": got[4],
            "Triadic8": got[5],
            "rho_A": got[6],
            "rho_B": got[7],
        }
    return checked


def _write_space1_chunk(args: Tuple[int, int, int, str, bool]) -> Dict[str, object]:
    chunk_id, lo, hi, out_dir_str, use_parquet = args
    assert _GLOBAL_SPF_ODD is not None
    spf_odd = _GLOBAL_SPF_ODD
    out_dir = Path(out_dir_str)
    rows = [decode_integer_row(n, spf_odd) for n in range(lo, hi + 1)]

    e14_counts = [0] * 14
    ps9_counts = [0] * 9
    up_pos_pincer_matches = 0
    for r in rows:
        n = r[0]
        assert r[2] * r[3] == n and r[4] * r[5] == n
        assert r[14] * (r[15] ** 2) * (r[16] ** 3) == n
        assert r[17] * (r[18] ** 2) == n
        assert r[19] + r[21] + r[22] == r[10]
        assert r[19] + 2 * r[25] + 3 * r[22] == r[11]
        e14_counts[r[27]] += 1
        ps9_counts[r[28]] += 1
        if n > 4 and r[11] >= 2:
            lhs = (r[2] == r[4])
            rhs = (r[11] == 2) or (r[27] == EXACT14_IDX["C_A"])
            assert lhs == rhs, f"UP-PoS pincer violation at n={n}"
            if lhs:
                up_pos_pincer_matches += 1

    if use_parquet and HAS_PYARROW:
        fpath = out_dir / f"space1_chunk_{chunk_id:04d}.parquet"
        cols = list(zip(*rows))
        table = pa.table(
            {col_name: col_vals for col_name, col_vals in zip(SPACE1_COLUMNS, cols)}
        )
        pq.write_table(table, fpath, compression="zstd")
    else:
        fpath = out_dir / f"space1_chunk_{chunk_id:04d}.csv"
        with fpath.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.writer(fh)
            writer.writerow(SPACE1_COLUMNS)
            writer.writerows(rows)

    sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
    return {
        "chunk_id": chunk_id,
        "lo": lo,
        "hi": hi,
        "rows": len(rows),
        "file": fpath.name,
        "sha256": sha,
        "exact14_counts": {
            EXACT_SPECIES_14[i]: e14_counts[i] for i in range(14) if e14_counts[i] > 0
        },
        "pseudo9_counts": {
            PSEUDO_SPECIES_9[i]: ps9_counts[i] for i in range(9) if ps9_counts[i] > 0
        },
        "up_pos_pincer_matches": up_pos_pincer_matches,
    }


def select_space2_midpoints(max_n: int, spf_odd: array) -> List[Tuple[int, str]]:
    max_m = max_n // 2
    candidates: List[Tuple[int, str]] = []

    def is_odd_prime(x: int) -> bool:
        return x >= 3 and (x & 1) == 1 and spf_odd[x >> 1] == x

    def is_residual(m: int) -> bool:
        return m > 30030 and (not is_odd_prime(m)) and (not is_odd_prime(2 * m - 3))

    for m in range(30031, min(30049, max_m + 1)):
        if is_residual(m):
            candidates.append((m, "BoundaryAbove30030"))
    if 31637 <= max_m and is_residual(31637):
        candidates.append((31637, "SubSqrtChannelBenchmark_E63274"))
    for E_min in OCTAVE_MINIMA_EVENS:
        m_min = E_min // 2
        if m_min <= max_m and is_residual(m_min):
            candidates.append((m_min, f"OctaveMinimum_E{E_min}"))

    top_anchor = max_m - (max_m % 6)
    for offset in range(6):
        m_try = top_anchor - offset
        while m_try > 30050 and not is_residual(m_try):
            m_try -= 6
        if m_try > 30050 and is_residual(m_try):
            candidates.append((m_try, f"TopScale_E_{(2 * m_try) % 12}"))

    seen = set()
    deduped: List[Tuple[int, str]] = []
    for m, tag in sorted(candidates, key=lambda x: x[0]):
        if m not in seen:
            seen.add(m)
            deduped.append((m, tag))
    return deduped


def _audit_single_midpoint_space2(args: Tuple[int, str, str]) -> Dict[str, object]:
    M, tag, out_dir_str = args
    assert _GLOBAL_SPF_ODD is not None
    spf_odd = _GLOBAL_SPF_ODD
    E = 2 * M
    z = ceil_cbrt_exact(E)

    r_start = 0 if (M & 1) == 1 else 1
    radii = list(range(r_start, M - 2, 2))
    total_chords = len(radii)
    assert total_chords == (M - 1) // 2

    cascade_defs: List[Tuple[str, int, int]] = []
    rem = total_chords
    cur = 0
    for p_s, W_s in PRIMORIAL_CASCADE:
        half_w = W_s // 2
        q_blk = rem // half_w
        if q_blk > 0:
            span = q_blk * half_w
            cascade_defs.append((f"P_{p_s}#({W_s})x{q_blk}", cur, cur + span))
            cur += span
            rem -= span
    if rem > 0:
        cascade_defs.append((f"UnsyncTip({rem}_odds)", cur, cur + rem))
        cur += rem
    assert cur == total_chords

    r_qtr_center = M - (E // 4)
    K_qtr = M // 4
    r_thd_center = M - (E // 3)
    K_thd = M // 6

    e14_mat: Counter[Tuple[str, str]] = Counter()
    ps9_mat: Counter[Tuple[str, str]] = Counter()
    rhoA_mat: Counter[Tuple[int, int]] = Counter()
    rhoB_mat: Counter[Tuple[int, int]] = Counter()

    mod6_rail_ge7_total = 0
    mod6_rail_ge7_pp = 0
    mod6_rail_ge7_ps_sq_rk1 = 0
    lower_3_5_total = 0
    lower_3_5_pp = 0
    threeven_3div_total = 0
    threeven_3div_ps_sq_rk1 = 0

    win_counts = {
        "Full_Odd_MUR": [0, 0, 0],
        "Mod6_Rail_Ge7": [0, 0, 0],
        "SubHalf_2r_lt_M": [0, 0, 0],
        "Mirrored_Quarter_A4_B1": [0, 0, 0],
        "Mirrored_Third_A6_B1": [0, 0, 0],
    }

    stratum_counts: Counter[str] = Counter()
    cubic_3x3: Counter[Tuple[str, str]] = Counter()
    cascade_rows: List[Dict[str, object]] = []
    r_to_block = [0] * total_chords
    for b_i, (_, i0, i1) in enumerate(cascade_defs):
        for idx in range(i0, i1):
            r_to_block[idx] = b_i
        cascade_rows.append({
            "block": cascade_defs[b_i][0],
            "chords": i1 - i0,
            "PP": 0,
            "rhoB_1_1": 0,
            "PS_SQ_any": 0,
            "PS_PB_PB": 0,
            "CubicCore_Tz": 0,
        })

    for idx, r in enumerate(radii):
        L = M - r
        U = M + r
        rowL = decode_integer_row(L, spf_odd)
        rowU = decode_integer_row(U, spf_odd)

        spL = EXACT_SPECIES_14[rowL[27]]
        spU = EXACT_SPECIES_14[rowU[27]]
        psL = PSEUDO_SPECIES_9[rowL[28]]
        psU = PSEUDO_SPECIES_9[rowU[28]]
        rAL, rAU = rowL[31], rowU[31]
        rBL, rBU = rowL[32], rowU[32]

        is_pp = int(spL == "P_A" and spU == "P_A")
        is_rk1 = int(rBL == 1 and rBU == 1)

        e14_mat[(spL, spU)] += 1
        ps9_mat[(psL, psU)] += 1
        rhoA_mat[(rAL, rAU)] += 1
        rhoB_mat[(rBL, rBU)] += 1

        b_rec = cascade_rows[r_to_block[idx]]
        b_rec["PP"] += is_pp
        b_rec["rhoB_1_1"] += is_rk1
        if "SQ" in psL or "SQ" in psU:
            b_rec["PS_SQ_any"] += 1
        if psL == "PS_PB" and psU == "PS_PB":
            b_rec["PS_PB_PB"] += 1

        win_counts["Full_Odd_MUR"][0] += 1
        win_counts["Full_Odd_MUR"][1] += is_pp
        win_counts["Full_Odd_MUR"][2] += is_rk1

        if L < 7:
            lower_3_5_total += 1
            lower_3_5_pp += is_pp
        elif (L % 3 != 0) and (U % 3 != 0):
            mod6_rail_ge7_total += 1
            mod6_rail_ge7_pp += is_pp
            if is_rk1 and not is_pp:
                mod6_rail_ge7_ps_sq_rk1 += 1
            win_counts["Mod6_Rail_Ge7"][0] += 1
            win_counts["Mod6_Rail_Ge7"][1] += is_pp
            win_counts["Mod6_Rail_Ge7"][2] += is_rk1
        else:
            threeven_3div_total += 1
            if is_rk1 and not is_pp:
                threeven_3div_ps_sq_rk1 += 1

        if 2 * r < M:
            win_counts["SubHalf_2r_lt_M"][0] += 1
            win_counts["SubHalf_2r_lt_M"][1] += is_pp
            win_counts["SubHalf_2r_lt_M"][2] += is_rk1
        if abs(r - r_qtr_center) <= K_qtr:
            win_counts["Mirrored_Quarter_A4_B1"][0] += 1
            win_counts["Mirrored_Quarter_A4_B1"][1] += is_pp
            win_counts["Mirrored_Quarter_A4_B1"][2] += is_rk1
        if abs(r - r_thd_center) <= K_thd:
            win_counts["Mirrored_Third_A6_B1"][0] += 1
            win_counts["Mirrored_Third_A6_B1"][1] += is_pp
            win_counts["Mirrored_Third_A6_B1"][2] += is_rk1

        lpfL, lpfU = rowL[2], rowU[2]
        if L > z and lpfL > z and lpfU > z:
            stratum_counts["1_CubicCore_Tz"] += 1
            b_rec["CubicCore_Tz"] += 1
            c_tagL = "P_A" if spL == "P_A" else ("SQ_A" if spL == "SQ_A" else "PureP2")
            c_tagU = "P_A" if spU == "P_A" else ("SQ_A" if spU == "SQ_A" else "PureP2")
            if c_tagL == "PureP2":
                assert rowL[26] == 2, f"Cubic core violation on L={L}: sp={spL}, pure_pk={rowL[26]}"
            if c_tagU == "PureP2":
                assert rowU[26] == 2, f"Cubic core violation on U={U}: sp={spU}, pure_pk={rowU[26]}"
            cubic_3x3[(c_tagL, c_tagU)] += 1
        elif L <= z and spL == "P_A":
            if spU == "P_A":
                stratum_counts["2_SmallPrimeSelf_Witness"] += 1
            else:
                stratum_counts[f"3_SmallPrimeSelf_BlockedBy_{psU}"] += 1
        else:
            cands = []
            if spL != "P_A" and lpfL <= z:
                cands.append(lpfL)
            if spU != "P_A" and lpfU <= z:
                cands.append(lpfU)
            assert len(cands) >= 1
            q_owner = min(cands)
            bucket = f"p={q_owner}" if q_owner <= 13 else "p_in_(13..z]"
            stratum_counts[f"4_PairFirstOwner_{bucket}"] += 1

    assert sum(e14_mat.values()) == total_chords
    assert sum(ps9_mat.values()) == total_chords
    assert sum(rhoA_mat.values()) == total_chords
    assert sum(rhoB_mat.values()) == total_chords
    assert lower_3_5_total + mod6_rail_ge7_total + threeven_3div_total == total_chords
    assert mod6_rail_ge7_total == closed_form_chords_ge7(E)
    assert sum(stratum_counts.values()) == total_chords
    assert sum(b["chords"] for b in cascade_rows) == total_chords

    if (E % 12) in (4, 10):
        assert mod6_rail_ge7_ps_sq_rk1 == 0, f"Unexpected PS_SQ on R5/R11 at E={E}"

    T_z = stratum_counts["1_CubicCore_Tz"]
    CL_z = sum(
        cubic_3x3[(a, b)]
        for a in ("SQ_A", "PureP2")
        for b in ("P_A", "SQ_A", "PureP2")
    )
    CU_z = sum(
        cubic_3x3[(a, b)]
        for a in ("P_A", "SQ_A", "PureP2")
        for b in ("SQ_A", "PureP2")
    )
    CC_z = sum(
        cubic_3x3[(a, b)]
        for a in ("SQ_A", "PureP2")
        for b in ("SQ_A", "PureP2")
    )
    PP_z = cubic_3x3[("P_A", "P_A")]
    assert T_z - (CL_z + CU_z) + CC_z == PP_z
    assert PP_z + stratum_counts["2_SmallPrimeSelf_Witness"] == e14_mat[("P_A", "P_A")]

    unsync_tip_odds = (
        int(cascade_rows[-1]["chords"])
        if str(cascade_rows[-1]["block"]).startswith("UnsyncTip")
        else 0
    )

    payload = {
        "M": M,
        "E": E,
        "tag": tag,
        "mod12_lane": f"E_R{E % 12}",
        "z_cubic": z,
        "total_odd_chords": total_chords,
        "closed_form_A_ge7": mod6_rail_ge7_total,
        "lower_3_5_chords": lower_3_5_total,
        "threeven_3div_chords": threeven_3div_total,
        "total_PP_witnesses": e14_mat[("P_A", "P_A")],
        "rhoB_1_1_total": rhoB_mat[(1, 1)],
        "mod6_rail_ge7_ps_sq_rk1": mod6_rail_ge7_ps_sq_rk1,
        "threeven_3div_ps_sq_rk1": threeven_3div_ps_sq_rk1,
        "cubic_3x3": {
            "T_z": T_z,
            "CL_z": CL_z,
            "CU_z": CU_z,
            "CC_z": CC_z,
            "pigeonhole_floor_no_CC": T_z - (CL_z + CU_z),
            "PP_z": PP_z,
            "cells": {f"{a}_x_{b}": cnt for (a, b), cnt in sorted(cubic_3x3.items())},
        },
        "windows": {
            wname: {"chords": vals[0], "PP": vals[1], "rhoB_1_1": vals[2]}
            for wname, vals in win_counts.items()
        },
        "primorial_cascade_blocks": cascade_rows,
        "disjoint_strata": dict(sorted(stratum_counts.items())),
        "populated_exact14_cells": len(e14_mat),
        "populated_pseudo9_cells": len(ps9_mat),
        "exact14_matrix": {f"{a}_x_{b}": cnt for (a, b), cnt in sorted(e14_mat.items())},
        "pseudo9_matrix": {f"{a}_x_{b}": cnt for (a, b), cnt in sorted(ps9_mat.items())},
    }

    out_file = Path(out_dir_str) / f"mur_space2_M{M:07d}_E{E:07d}.json"
    out_file.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    sha = hashlib.sha256(out_file.read_bytes()).hexdigest()

    return {
        "M": M,
        "E": E,
        "tag": tag,
        "lane": f"E_R{E % 12}",
        "total_chords": total_chords,
        "A_ge7": mod6_rail_ge7_total,
        "PP_total": e14_mat[("P_A", "P_A")],
        "rhoB_1_1": rhoB_mat[(1, 1)],
        "rail_ps_sq_leak": mod6_rail_ge7_ps_sq_rk1,
        "threeven_ps_sq_leak": threeven_3div_ps_sq_rk1,
        "T_z": T_z,
        "CL_plus_CU": CL_z + CU_z,
        "CC_z": CC_z,
        "cubic_floor_no_CC": T_z - (CL_z + CU_z),
        "PP_subhalf": win_counts["SubHalf_2r_lt_M"][1],
        "PP_qtr_A4_B1": win_counts["Mirrored_Quarter_A4_B1"][1],
        "PP_thd_A6_B1": win_counts["Mirrored_Third_A6_B1"][1],
        "unsync_tip_odds": unsync_tip_odds,
        "e14_cells": len(e14_mat),
        "ps9_cells": len(ps9_mat),
        "file": out_file.name,
        "sha256": sha,
    }


def load_checkpoint(ckpt_path: Path) -> Dict[str, object]:
    if ckpt_path.is_file():
        return json.loads(ckpt_path.read_text(encoding="utf-8"))
    return {"completed_space1_chunks": {}, "completed_space2_midpoints": {}}


def save_checkpoint(ckpt_path: Path, state: Dict[str, object]) -> None:
    tmp = ckpt_path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(ckpt_path)


def run_step1(
    max_n: int, chunk_size: int, workers: int, out_root: Path, force_csv: bool
) -> Dict[str, object]:
    t0 = time.perf_counter()
    workers = max(1, min(6, workers, os.cpu_count() or 1))
    space1_dir = out_root / "space1_5up_cardinal_chunks"
    space2_dir = out_root / "space2_mur_window_ledgers"
    ckpt_dir = out_root / "checkpoints"
    log_dir = out_root / "logs"
    for d in (space1_dir, space2_dir, ckpt_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    logger = logging.getLogger("Step1_5UP_MUR")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    fh = logging.FileHandler(log_dir / "step1_precompute.log", mode="a", encoding="utf-8")
    sh = logging.StreamHandler()
    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(message)s")
    fh.setFormatter(fmt)
    sh.setFormatter(fmt)
    logger.addHandler(fh)
    logger.addHandler(sh)

    use_parquet = HAS_PYARROW and (not force_csv)
    logger.info(
        "Initializing Step 1 Precompute: max_n=%d, chunk_size=%d, workers=%d (cap<=6), format=%s",
        max_n, chunk_size, workers, "parquet(zstd)" if use_parquet else "csv",
    )

    spf_odd = build_odd_spf(max(max_n, 5000))
    fixture_report = verify_kernel_crosswalk_fixtures(spf_odd)
    logger.info("Verified 16/16 ExactFlickerTheorem v1.7.0 crosswalk fixtures (CC-6 & SpecSheet 3.0).")

    ckpt_path = ckpt_dir / "step1_state.json"
    ckpt = load_checkpoint(ckpt_path)
    done_chunks: Dict[str, Dict[str, object]] = dict(ckpt.get("completed_space1_chunks", {}))
    done_midpoints: Dict[str, Dict[str, object]] = dict(ckpt.get("completed_space2_midpoints", {}))

    chunk_tasks: List[Tuple[int, int, int, str, bool]] = []
    num_chunks = (max_n + chunk_size - 1) // chunk_size
    for cid in range(num_chunks):
        lo = cid * chunk_size + 1
        hi = min((cid + 1) * chunk_size, max_n)
        if str(cid) not in done_chunks:
            chunk_tasks.append((cid, lo, hi, str(space1_dir), use_parquet))

    logger.info(
        "Space 1: %d total chunks (%d pending, %d cached).",
        num_chunks, len(chunk_tasks), len(done_chunks),
    )
    if chunk_tasks:
        with Pool(processes=workers, initializer=_init_worker, initargs=(spf_odd,)) as pool:
            for res in pool.imap_unordered(_write_space1_chunk, chunk_tasks):
                done_chunks[str(res["chunk_id"])] = res
                ckpt["completed_space1_chunks"] = done_chunks
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Space 1 chunk %04d [%d..%d] written (%s, UP-PoS pincer=%d).",
                    res["chunk_id"], res["lo"], res["hi"], res["file"], res["up_pos_pincer_matches"],
                )

    global_e14: Counter[str] = Counter()
    global_ps9: Counter[str] = Counter()
    total_space1_rows = 0
    total_up_pos_pincer = 0
    for cid in range(num_chunks):
        cinfo = done_chunks[str(cid)]
        total_space1_rows += int(cinfo["rows"])
        total_up_pos_pincer += int(cinfo["up_pos_pincer_matches"])
        for k_sp, v_cnt in cinfo["exact14_counts"].items():
            global_e14[k_sp] += int(v_cnt)
        for k_ps, v_cnt in cinfo["pseudo9_counts"].items():
            global_ps9[k_ps] += int(v_cnt)

    assert total_space1_rows == max_n
    assert sum(global_e14.values()) == max_n
    assert sum(global_ps9.values()) == max_n
    shared_pc_diff = global_e14["P_C"] - global_ps9["PS_P_C"]
    shared_psqc_diff = global_ps9["PS_P_SQ_C"] - global_e14["P_SQ_C"]
    assert shared_pc_diff == shared_psqc_diff, (
        f"CC-6 shared-source shift mismatch: {shared_pc_diff} != {shared_psqc_diff}"
    )

    targets = select_space2_midpoints(max_n, spf_odd)
    pending_m = [(m, tag, str(space2_dir)) for m, tag in targets if str(m) not in done_midpoints]
    logger.info(
        "Space 2: %d residual midpoints M > 30,030 selected (%d pending).",
        len(targets), len(pending_m),
    )

    if pending_m:
        with Pool(processes=workers, initializer=_init_worker, initargs=(spf_odd,)) as pool:
            for m_res in pool.imap_unordered(_audit_single_midpoint_space2, pending_m):
                done_midpoints[str(m_res["M"])] = m_res
                ckpt["completed_space2_midpoints"] = done_midpoints
                save_checkpoint(ckpt_path, ckpt)
                logger.info(
                    "Space 2 M=%d (E=%d, %s): |R_M|=%d, PP=%d, T_z=%d, Floor=%d, Tip=%d.",
                    m_res["M"], m_res["E"], m_res["lane"], m_res["total_chords"],
                    m_res["PP_total"], m_res["T_z"], m_res["cubic_floor_no_CC"],
                    m_res["unsync_tip_odds"],
                )

    ordered_m_rows = [done_midpoints[str(m)] for m, _ in targets]
    csv_summary_path = out_root / "space2_midpoints_summary.csv"
    if ordered_m_rows:
        fieldnames = list(ordered_m_rows[0].keys())
        with csv_summary_path.open("w", newline="", encoding="utf-8") as cf:
            writer = csv.DictWriter(cf, fieldnames=fieldnames)
            writer.writeheader()
            writer.writerows(ordered_m_rows)

    elapsed = round(time.perf_counter() - t0, 3)
    manifest = {
        "project": "ExactFlickerTheorem_v1.7.0_Stage08_AllSpecies_Precompute",
        "step": "Step_1_Two_Space_Precomputation",
        "max_n": max_n,
        "chunk_size": chunk_size,
        "num_space1_chunks": num_chunks,
        "workers_used": workers,
        "storage_format": "parquet_zstd" if use_parquet else "csv",
        "elapsed_seconds": elapsed,
        "verified_16_crosswalk_fixtures": fixture_report,
        "space1_total_rows": total_space1_rows,
        "space1_up_pos_pincer_matches": total_up_pos_pincer,
        "space1_exactspecies14_totals": {
            sp: global_e14[sp] for sp in EXACT_SPECIES_14 if global_e14[sp] > 0
        },
        "space1_pseudospecies9_totals": {
            ps: global_ps9[ps] for ps in PSEUDO_SPECIES_9 if global_ps9[ps] > 0
        },
        "cc6_shared_source_j0_zero_shift": shared_pc_diff,
        "space2_midpoint_count": len(ordered_m_rows),
        "space2_midpoints": ordered_m_rows,
    }
    manifest_path = out_root / "step1_master_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    md_lines = [
        "# Step 1 Verification Report — Full 5UP + ExactSpecies14 + PseudoSpecies9 + MUR Space",
        "",
        f"- **Range Decoded (`Space 1`):** `1 <= X <= {max_n:,}` (`{num_chunks}` chunks, `0` integers omitted)",
        f"- **Format & Workers:** `{'parquet (zstd)' if use_parquet else 'csv'}` | `workers = {workers}` (`<= 6` cap) | `elapsed = {elapsed:.3f}s`",
        f"- **Crosswalk Fixtures Verified:** `16 / 16` (`CC-6` & `SpecSheet 3.0` §3.1)",
        f"- **`CC-6` Shared-Source Identity (`P_C - PS_P_C == PS_P_SQ_C - P_SQ_C`):** `{shared_pc_diff:,}`",
        f"- **`#086` UP–PoS Pincer Matches (`unit_Y == pos_Y`):** `{total_up_pos_pincer:,}`",
        "",
        "## Space 2 — Residual Midpoints Above Constructive `30,030` Prefix",
        "",
        "| M | E = 2M | Lane | |R_M| | A_ge7 | PP | rhoB(1,1) | Rail PS_SQ | 3Div PS_SQ | T_z | T_z - (CL+CU) | PP_SubHalf | PP_Qtr | Tip |",
        "|---:|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in ordered_m_rows:
        md_lines.append(
            f"| {r['M']:,} | {r['E']:,} | {r['lane']} | {r['total_chords']:,} | "
            f"{r['A_ge7']:,} | {r['PP_total']:,} | {r['rhoB_1_1']:,} | "
            f"{r['rail_ps_sq_leak']:,} | {r['threeven_ps_sq_leak']:,} | "
            f"{r['T_z']:,} | {r['cubic_floor_no_CC']:,} | "
            f"{r['PP_subhalf']:,} | {r['PP_qtr_A4_B1']:,} | {r['unsync_tip_odds']} |"
        )
    (out_root / "step1_verification_report.md").write_text(
        "\n".join(md_lines) + "\n", encoding="utf-8"
    )
    logger.info(
        "Step 1 complete in %.3fs -> %s & %s",
        elapsed, manifest_path.name, csv_summary_path.name,
    )
    return manifest


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Step 1 Precomputation: Full 5UP + ExactSpecies14 + PseudoSpecies9 + MUR Space"
    )
    parser.add_argument(
        "--max-n", type=int, default=524288,
        help="Maximum integer X in Space 1 (default: 524288; use 2097152 for all 15 octave minima)",
    )
    parser.add_argument(
        "--chunk-size", type=int, default=65536,
        help="Rows per Space 1 disk chunk (default: 65536)",
    )
    parser.add_argument(
        "--workers", type=int, default=6,
        help="Parallel worker processes, strictly capped at 6 (default: 6)",
    )
    parser.add_argument(
        "--out-dir", type=Path, default=Path(__file__).resolve().parent,
        help="Output directory (default: directory containing this script)",
    )
    parser.add_argument(
        "--force-csv", action="store_true",
        help="Write CSV chunks even when pyarrow is installed",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if args.max_n < 60072:
        raise ValueError("--max-n must be >= 60072 so residual midpoints M > 30030 are covered.")
    if args.chunk_size < 1024:
        raise ValueError("--chunk-size must be >= 1024.")
    run_step1(
        max_n=args.max_n,
        chunk_size=args.chunk_size,
        workers=args.workers,
        out_root=args.out_dir.resolve(),
        force_csv=args.force_csv,
    )


if __name__ == "__main__":
    main()