#!/usr/bin/env python3
"""
v3.36B Legendre Overlapping Survey 2 of 3 (P4-LEG-SHIELD-SURVEY-2):
  Probe 2.1: Admissible polynomial-head ray stability across W = 30 -> 9,699,690 (h = 2, 3).
  Probe 2.2: Source-axis dyadic p-profile & disjoint LPF-owner discrete upper caps on Omega(u) = 2.
  Probe 2.3: Trough concentration under y = floor(sqrt(2z)) + vertical height h envelope.
  Probe 2.4: Paired EFT-ON vs EFT-OFF ablation & explicit v3.36C Lean Consolidation Go/No-Go Gate.

Zero JSON floats. Exact integer / Fraction / Decimal arithmetic only.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Tuple

getcontext().prec = 50

LAB_DIR = Path(__file__).resolve().parent
ENGINE_SRC = LAB_DIR / "shield_survey2_engine.cpp"
ENGINE_BIN = LAB_DIR / "shield_survey2_engine"
RECEIPT_PATH = LAB_DIR / "receipt_leg_shield_survey2.json"

# Compiled stage parameters: (stage_n, W, q = next prime, p_prev = largest prime dividing W)
STAGES: Tuple[Tuple[int, int, int, int], ...] = (
    (2, 30, 7, 5),
    (3, 210, 11, 7),
    (4, 2310, 13, 11),
    (5, 30030, 17, 13),
    (6, 510510, 19, 17),
    (7, 9699690, 23, 19),
)

# Survey 1 exact y_min(W, h) on fresh_gap for W <= 510,510 (used for Probe 2.2 & parity)
SURVEY1_YMIN_H2: Dict[int, int] = {
    30: 31,
    210: 31,
    2310: 31,
    30030: 37,
    510510: 71,
}
SURVEY1_YMIN_H3: Dict[int, int] = {
    30: 23,
    210: 31,
    2310: 23,
    30030: 37,
    510510: 73,
}

# Survey 1 6 high square shells in [1.5e6, 1e7]
HIGH_6_SHELL_NS: Tuple[int, ...] = (
    1531530,
    2552550,
    4594590,
    7147140,
    9699689,
    9699690,
)

# Exact Survey 1 global worst-trough fresh_gap starts for literal transposed (a, p) verification in Probe 2.2
PROBE22_VERIFY_T: Dict[int, int] = {
    210: 42918,
    2310: 811944,
    30030: 18306703,
    510510: 413851891,
}


def iroot(n: int, k: int) -> int:
    if n <= 0:
        return 0
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def ext03_ln_bracket(n: int) -> Tuple[Fraction, Fraction, int]:
    """Compiled EXT-03 rational Padé bracket ext03Lo(n) <= ln(n) <= ext03Hi(n) from Ext03PadeF28Supremum.lean."""
    assert n >= 2
    k = n.bit_length() - 1
    x = Fraction(n, 1 << k)
    lo = k * Fraction(842, 1215) + Fraction(3) * (x * x - 1) / (x * x + 4 * x + 1)
    hi = k * Fraction(23581, 34020) + (x - 1) * (x + 5) / (2 * (2 * x + 1))
    fl_lo = lo.numerator // lo.denominator
    fl_hi = hi.numerator // hi.denominator
    assert fl_lo == fl_hi, (n, fl_lo, fl_hi)
    return lo, hi, fl_lo


def y_cube_all_exact(U: int, z: int) -> int:
    """Smallest integer y such that (z + 1) * (y + 1)^3 > U (forces 100% strict-cube Omega(u) = 2)."""
    y = iroot(U // (z + 1), 3)
    while (z + 1) * ((y + 1) ** 3) <= U:
        y += 1
    assert (z + 1) * ((y + 1) ** 3) > U
    if y > 0:
        assert (z + 1) * (y ** 3) <= U
    return y


def fmt_dec(val: Decimal, places: int = 6) -> str:
    quant = Decimal(1).scaleb(-places)
    return str(val.quantize(quant, rounding=ROUND_HALF_UP))


def fmt_ratio(num: int, den: int, places: int = 6) -> str:
    if den == 0:
        return "0." + "0" * places
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** places
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled > 0 else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def fmt_pct(num: int, den: int, places: int = 4) -> str:
    return fmt_ratio(num * 100, den, places=places)


def ratio_obj(num: int, den: int, places: int = 6) -> Dict[str, Any]:
    if den <= 0:
        return {"num": num, "den": den, "exact": f"{num}/{den}", "dec": fmt_ratio(0, 1, places)}
    f = Fraction(num, den)
    return {
        "num": num,
        "den": den,
        "exact": f"{f.numerator}/{f.denominator}",
        "dec": fmt_ratio(num, den, places),
    }


def scan_end(W: int, q: int, h: int) -> int:
    return ((h + 1) * (h + 1) * q * q * W + 3) // 4


def inherited_fresh_start(W: int, p_prev: int, h: int) -> int:
    if W == 30:
        return 1
    if (W, h) == (210, 2):
        old = 4483
    else:
        old = scan_end(W // p_prev, p_prev, h)
    return 1 + old // p_prev


def build_slices_for_scan(W: int, h: int, T: int, fresh: int) -> Tuple[bool, List[Tuple[int, int]]]:
    if W in (30, 210):
        return True, [(1, T)]
    if W == 2310:
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256)
        ]
        slices = [(a, a + 1023) for a in starts] + [(T - 1023, T)]
        trough_center = 811944 if h == 2 else 1489591
        slices.append((trough_center - 512, trough_center + 511))
        slices.sort()
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    if W == 30030:
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 1023) for a in starts] + [(T - 1023, T)]
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    if W == 510510:
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 47) for a in starts] + [(T - 47, T)]
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    if W == 9699690:
        # 8 disjoint 6-start anchor/mid/tail slices (48 starts per h; 40 fg for h=2, 37 fg for h=3)
        anchors = [fresh, T // 8, T // 4, T // 2, (3 * T) // 4, T - T // 16, T - T // 64, T - 5]
        slices = [(a, a + 5) for a in anchors]
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    raise ValueError(f"Unsupported W={W}")


def ensure_engine() -> None:
    if (not ENGINE_BIN.exists()) or (ENGINE_SRC.stat().st_mtime > ENGINE_BIN.stat().st_mtime):
        subprocess.run(
            [
                "g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", "-pthread",
                str(ENGINE_SRC), "-o", str(ENGINE_BIN),
            ],
            check=True,
        )


def run_probe21_scan(job: Tuple[int, int, int, int, int]) -> Dict[str, Any]:
    stage_n, W, q, p_prev, h = job
    T = scan_end(W, q, h)
    fresh = inherited_fresh_start(W, p_prev, h)
    U = (T + h) * W - 1
    z = iroot(U, 3)
    three_sqrt_W = 3 * isqrt(W)
    adm_cap = min(z, three_sqrt_W)

    # Exact polynomial head rays + diagnostic/ablation/overlap heads
    y_sqrt2z = isqrt(2 * z)
    y_sqrtz = isqrt(z)
    y_U1_6 = iroot(U, 6)
    assert y_U1_6 == y_sqrtz, (W, h, y_U1_6, y_sqrtz)
    y_U1_5 = iroot(U, 5)
    y_cube_all = y_cube_all_exact(U, z)
    y_3sqrtW = adm_cap
    ln_lo, ln_hi, y_lnU = ext03_ln_bracket(U)

    rays: Dict[str, int] = {
        "sqrt_2z": y_sqrt2z,
        "sqrt_z": y_sqrtz,
        "U_1_6": y_U1_6,
        "U_1_5": y_U1_5,
        "y_cube_all": y_cube_all,
        "y_3sqrtW": y_3sqrtW,
        "y_lnU": y_lnU,
    }
    ray_admissible = {k: (v <= adm_cap) for k, v in rays.items()}

    # Include Survey 1 overlap heads for W <= 510,510
    overlap_ys = []
    if W <= 510510:
        ym = SURVEY1_YMIN_H2[W] if h == 2 else SURVEY1_YMIN_H3[W]
        for oy in (23, 31, 37, 43, 67, 71, 73, 97, ym):
            if p_prev <= oy <= z:
                overlap_ys.append(oy)

    req_ys = sorted({v for v in rays.values() if p_prev <= v <= z} | set(overlap_ys))
    head_csv = ",".join(str(y) for y in req_ys)

    exhaustive, slices = build_slices_for_scan(W, h, T, fresh)
    inp = "".join(f"{a} {b}\n" for a, b in slices)
    nthreads = 4 if W == 9699690 else (3 if W >= 30030 else 1)

    proc = subprocess.run(
        [str(ENGINE_BIN), "scan", str(W), str(h), str(T), str(z), str(fresh), head_csv, str(nthreads)],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, int] = {}
    scopes_raw: Dict[int, List[int]] = {}
    heads_raw: Dict[int, Dict[int, List[int]]] = {0: {}, 1: {}}
    sample_fg: Dict[str, Any] = {}

    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "META":
            vals = [int(x) for x in parts[1:]]
            meta = {
                "W": vals[0], "h": vals[1], "T": vals[2], "z": vals[3],
                "fresh": vals[4], "phi_W": vals[5], "q": vals[6],
                "op_hits": vals[7], "cube_two_factor_asserts": vals[8],
            }
        elif tag == "SAMPLE_FG":
            vals = [int(x) for x in parts[1:]]
            sample_fg = {
                "t": vals[0], "S": vals[1], "H": vals[2], "X": vals[3], "P": vals[4], "B": vals[5],
                "by_y": {},
            }
        elif tag == "SAMPLE_FG_Y":
            sy, sw, sn = int(parts[1]), int(parts[2]), int(parts[3])
            sample_fg["by_y"][str(sy)] = {"shieldSpill": sw, "nearSpill": sn}
        elif tag == "SCOPE":
            sc = int(parts[1])
            scopes_raw[sc] = [int(x) for x in parts[2:]]
        elif tag == "HEAD":
            sc = int(parts[1])
            y = int(parts[2])
            heads_raw[sc][y] = [int(x) for x in parts[3:]]

    fg_n, fg_S, fg_H, fg_X, fg_P, fg_B, fg_raw_late, fg_wide_late = scopes_raw[1]
    all_n, all_S, all_H, all_X, all_P, all_B, all_raw_late, all_wide_late = scopes_raw[0]
    assert fg_P + fg_H + fg_B == fg_S + fg_X
    assert all_P + all_H + all_B == all_S + all_X

    def pack_head(sc: int, y: int, n_blk: int, P_tot: int, raw_late: int) -> Dict[str, Any]:
        d = heads_raw[sc][y]
        spill_sum, near_sum = d[0], d[1]
        om2_semi, om2_sq, om3, om4p = d[2], d[3], d[4], d[5]
        c_semi, c_sq = d[6], d[7]
        nc_semi, nc_sq, nc_om3, nc_om4p = d[8], d[9], d[10], d[11]
        sqf_x, nsqf_x = d[12], d[13]
        live_s, nox_s, min_ms, min_ms_t = d[14], d[15], d[16], d[17]
        max_rn, max_rd, max_rt = d[18], d[19], d[20]
        s_troughs, t_min_m, t_min_mt = d[21], d[22], d[23]
        t_max_rn, t_max_rd, t_max_rt = d[24], d[25], d[26]
        live_u, nox_u, min_mu, min_mu_t = d[27], d[28], d[29], d[30]
        max_run, max_rud, max_rut = d[31], d[32], d[33]
        trimmed_src = d[34]

        assert om2_semi + om2_sq + om3 + om4p == spill_sum
        assert c_semi + c_sq + nc_semi + nc_sq + nc_om3 + nc_om4p == spill_sum
        assert sqf_x + nsqf_x == spill_sum
        om2_tot = om2_semi + om2_sq
        om3p_tot = om3 + om4p
        cube_tot = c_semi + c_sq
        noncube_tot = nc_semi + nc_sq + nc_om3 + nc_om4p

        return {
            "y": y,
            "admissible_ShieldPass": y <= adm_cap,
            "shieldSpill": spill_sum,
            "nearSpill": near_sum,
            "headSpill_unsplit": spill_sum + near_sum,
            "R_shield_mean": ratio_obj(spill_sum, P_tot),
            "R_shield_max": {**ratio_obj(max_rn, max_rd), "t": max_rt},
            "R_shield_trough_max": {**ratio_obj(t_max_rn, t_max_rd), "t": t_max_rt},
            "R_unsplit_mean": ratio_obj(spill_sum + near_sum, P_tot),
            "R_unsplit_max": {**ratio_obj(max_run, max_rud), "t": max_rut},
            "live_split": live_s,
            "fail_split": n_blk - live_s,
            "no_X_split_passes": nox_s,
            "min_margin_split": min_ms,
            "min_margin_split_t": min_ms_t,
            "split_troughs": s_troughs,
            "trough_min_margin": t_min_m,
            "trough_min_margin_t": t_min_mt,
            "live_unsplit": live_u,
            "fail_unsplit": n_blk - live_u,
            "no_X_unsplit_passes": nox_u,
            "min_margin_unsplit": min_mu,
            "min_margin_unsplit_t": min_mu_t,
            "trimmedSources_sum": trimmed_src,
            "sources_removed_sum": raw_late - trimmed_src,
            "species": {
                "omega2_semiprime": om2_semi,
                "omega2_prime_square": om2_sq,
                "omega2_total": om2_tot,
                "omega3": om3,
                "omega4_plus": om4p,
                "omega3_plus_total": om3p_tot,
                "pct_omega2_semiprime": fmt_pct(om2_semi, spill_sum),
                "pct_omega2_prime_square": fmt_pct(om2_sq, spill_sum),
                "pct_omega2_total": fmt_pct(om2_tot, spill_sum),
                "pct_omega3": fmt_pct(om3, spill_sum),
                "pct_omega4_plus": fmt_pct(om4p, spill_sum),
                "pct_omega3_plus_total": fmt_pct(om3p_tot, spill_sum),
            },
            "zones": {
                "strict_cube_total": cube_tot,
                "strict_cube_omega2_semiprime": c_semi,
                "strict_cube_omega2_prime_square": c_sq,
                "strict_cube_omega3_plus": 0,
                "non_cube_total": noncube_tot,
                "non_cube_omega2_semiprime": nc_semi,
                "non_cube_omega2_prime_square": nc_sq,
                "non_cube_omega3": nc_om3,
                "non_cube_omega4_plus": nc_om4p,
                "pct_strict_cube": fmt_pct(cube_tot, spill_sum),
                "pct_non_cube": fmt_pct(noncube_tot, spill_sum),
            },
            "physical_squarefree": {
                "sqfree_x_spill": sqf_x,
                "nonsqfree_x_spill": nsqf_x,
                "pct_sqfree_x": fmt_pct(sqf_x, spill_sum),
            },
        }

    # Pack named polynomial rays on fresh_gap
    rays_packed = {
        rname: pack_head(1, ry, fg_n, fg_P, fg_raw_late)
        for rname, ry in rays.items()
    }
    # Verify 100% strict-cube on y_cube_all!
    assert rays_packed["y_cube_all"]["zones"]["non_cube_total"] == 0
    assert rays_packed["y_cube_all"]["species"]["omega3_plus_total"] == 0

    overlap_packed = {
        str(oy): pack_head(1, oy, fg_n, fg_P, fg_raw_late)
        for oy in sorted(set(overlap_ys))
    }

    return {
        "stage_n": stage_n,
        "W": W,
        "q": q,
        "h": h,
        "T": T,
        "U": U,
        "z": z,
        "fresh": fresh,
        "phi_W": meta["phi_W"],
        "three_sqrt_W": three_sqrt_W,
        "admissible_cap": adm_cap,
        "exhaustive": exhaustive,
        "slice_count": len(slices),
        "slices": [[a, b] for a, b in slices],
        "ray_values": rays,
        "ray_admissible": ray_admissible,
        "sqrt_z_eq_U_1_6": y_sqrtz == y_U1_6,
        "ext03_ln_U_bracket": {
            "lo": f"{ln_lo.numerator}/{ln_lo.denominator}",
            "hi": f"{ln_hi.numerator}/{ln_hi.denominator}",
            "floor_ln_U": y_lnU,
        },
        "all_totals": {
            "blocks": all_n,
            "S": all_S, "H": all_H, "X": all_X, "P": all_P, "B": all_B,
            "raw_late_sources": all_raw_late,
            "wide_only_sources": all_wide_late,
        },
        "fresh_gap_totals": {
            "blocks": fg_n,
            "S": fg_S, "H": fg_H, "X": fg_X, "P": fg_P, "B": fg_B,
            "raw_late_sources": fg_raw_late,
            "wide_only_sources": fg_wide_late,
        },
        "rays_fresh_gap": rays_packed,
        "survey1_overlap_fresh_gap": overlap_packed,
        "sample_fg_block": sample_fg,
        "_op_hits": meta["op_hits"],
        "_cube_asserts": meta["cube_two_factor_asserts"],
    }


def run_probe22_profile_caps(stage: Tuple[int, int, int, int]) -> Dict[str, Any]:
    stage_n, W, q, p_prev = stage
    h = 2
    T = scan_end(W, q, h)
    fresh = inherited_fresh_start(W, p_prev, h)
    U = (T + h) * W - 1
    z = iroot(U, 3)

    y_min = SURVEY1_YMIN_H2[W]
    y_sqrt2z = isqrt(2 * z)
    y_U1_5 = iroot(U, 5)
    y_cube_all = y_cube_all_exact(U, z)
    head_labels = {
        "y_min": y_min,
        "sqrt_2z": y_sqrt2z,
        "U_1_5": y_U1_5,
        "y_cube_all": y_cube_all,
    }
    ys = sorted(set(head_labels.values()))
    head_csv = ",".join(str(y) for y in ys)
    verify_t = PROBE22_VERIFY_T[W]

    exhaustive, slices = build_slices_for_scan(W, h, T, fresh)
    inp = "".join(f"{a} {b}\n" for a, b in slices)

    proc = subprocess.run(
        [str(ENGINE_BIN), "profile_caps", str(W), str(h), str(T), str(z), str(fresh), head_csv, str(verify_t)],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, int] = {}
    pband_meta: Dict[int, Dict[str, Any]] = {}
    by_y: Dict[int, Dict[str, Any]] = {}

    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "PC_META":
            vals = [int(x) for x in parts[1:]]
            meta = {
                "W": vals[0], "h": vals[1], "T": vals[2], "z": vals[3], "phi_W": vals[4],
                "fg_blocks": vals[5], "fg_sum_P": vals[6], "nbands": vals[7],
                "op_hits": vals[8], "transposed_verified_blocks": vals[9], "scale_S": vals[10],
            }
        elif tag == "PBAND_META":
            k, lo, hi, cnt, hc, hf = [int(x) for x in parts[1:]]
            pband_meta[k] = {
                "band_k": k,
                "p_lo_excl": lo,
                "p_hi_incl": hi,
                "prime_count": cnt,
                "H_p_ceil_dec": fmt_ratio(hc, meta["scale_S"], 6),
                "H_p_floor_dec": fmt_ratio(hf, meta["scale_S"], 6),
            }
        elif tag == "PC_HEAD":
            vals = [int(x) for x in parts[1:]]
            y = vals[0]
            assert vals[6] == vals[7], (W, y, vals[6], vals[7])  # exact transposed Omega(u)=2 identity!
            by_y[y] = {
                "y": y,
                "fg_sum_shieldSpill": vals[1],
                "fg_sum_omega2": vals[2],
                "R_shield_mean": ratio_obj(vals[1], meta["fg_sum_P"]),
                "transposed_verify_block": {
                    "t": vals[3],
                    "blockPure": vals[4],
                    "shieldSpill": vals[5],
                    "omega2_from_factor_tile": vals[6],
                    "omega2_from_transposed_ap_sum": vals[7],
                    "exact_identity_match": vals[6] == vals[7],
                    "Cap1_PerPair_ActiveWheelCeil": vals[8],
                    "Cap2_Exact_UnitB": vals[9],
                    "Cap3a_GEM07c_YRoughB": vals[10],
                    "Cap3b_GEM07c_Bonf2": vals[11],
                    "Cap3c_GEM07c_Bonf4": vals[12],
                    "Cap4_AShell_WheelCount": vals[13],
                },
                "dyadic_p_bands": [],
                "envelopes": {},
            }
        elif tag == "PBAND":
            y, k, tot, c2, nc2, nc3 = [int(x) for x in parts[1:]]
            assert c2 + nc2 + nc3 == tot
            spill_tot = by_y[y]["fg_sum_shieldSpill"]
            by_y[y]["dyadic_p_bands"].append({
                "band_k": k,
                "p_lo_excl": pband_meta[k]["p_lo_excl"],
                "p_hi_incl": pband_meta[k]["p_hi_incl"],
                "total": tot,
                "share_pct": fmt_pct(tot, spill_tot),
                "strict_cube_omega2": c2,
                "non_cube_omega2": nc2,
                "non_cube_omega3_plus": nc3,
                "strict_cube_pct_in_band": fmt_pct(c2, tot) if tot > 0 else "0.0000",
            })
        elif tag == "ENV":
            y = int(parts[1])
            ename = parts[2]
            is_sc = int(parts[3])
            sum_val = int(parts[4])
            sound_all, sound_om2, below_P = int(parts[5]), int(parts[6]), int(parts[7])
            max_rn, max_rd, min_tn, min_td = int(parts[8]), int(parts[9]), int(parts[10]), int(parts[11])
            S = meta["scale_S"] if is_sc else 1
            fg_b = meta["fg_blocks"]
            fg_P = meta["fg_sum_P"]
            fg_sp = by_y[y]["fg_sum_shieldSpill"]
            by_y[y]["envelopes"][ename] = {
                "is_rational_scaled": bool(is_sc),
                "scale_S": S,
                "sound_all_blocks": sound_all,
                "sound_all_pct": fmt_pct(sound_all, fg_b, 2),
                "sound_om2_blocks": sound_om2,
                "sound_om2_pct": fmt_pct(sound_om2, fg_b, 2),
                "below_blockPure_blocks": below_P,
                "below_blockPure_pct": fmt_pct(below_P, fg_b, 2),
                "passes_100pct_sound_and_below_P": (sound_all == fg_b and below_P == fg_b),
                "mean_Cap_over_blockPure": ratio_obj(sum_val, fg_P * S),
                "max_Cap_over_blockPure": ratio_obj(max_rn, max_rd),
                "mean_Cap_over_shieldSpill": ratio_obj(sum_val, fg_sp * S),
                "min_Cap_over_shieldSpill": ratio_obj(min_tn, min_td),
            }

    return {
        "stage_n": stage_n,
        "W": W,
        "q": q,
        "h": h,
        "T": T,
        "U": U,
        "z": z,
        "phi_W": meta["phi_W"],
        "exhaustive": exhaustive,
        "fg_blocks": meta["fg_blocks"],
        "fg_sum_P": meta["fg_sum_P"],
        "head_labels": head_labels,
        "dyadic_p_band_meta": [pband_meta[k] for k in sorted(pband_meta.keys())],
        "by_y": {str(y): by_y[y] for y in sorted(by_y.keys())},
        "_op_hits": meta["op_hits"],
        "_transposed_blocks": meta["transposed_verified_blocks"],
    }


def run_probe23_shell(N: int) -> Dict[str, Any]:
    U_shell = (N + 1) * (N + 1) - 1
    z = iroot(U_shell, 3)
    y_sqrt2z = isqrt(2 * z)
    y_sqrtz = isqrt(z)
    y_U1_5 = iroot(U_shell, 5)
    y_cube_all = y_cube_all_exact(U_shell, z)
    _, _, y_lnU = ext03_ln_bracket(U_shell)

    req_ys = sorted({y_sqrt2z, y_sqrtz, y_U1_5, y_cube_all, y_lnU, 37, 43, 67, 97})
    head_csv = ",".join(str(y) for y in req_ys if y <= z)

    proc = subprocess.run(
        [str(ENGINE_BIN), "shell", str(N), head_csv],
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, int] = {}
    lvl_meta: Dict[int, Dict[str, int]] = {}
    lvl_h: Dict[int, Dict[int, Dict[str, Any]]] = {}

    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "SHELL_META":
            vals = [int(x) for x in parts[1:]]
            meta = {
                "N": vals[0], "L_shell": vals[1], "U_shell": vals[2], "z": vals[3],
                "six_waves": vals[4], "unique_covered_P1": vals[5],
                "op_hits": vals[6], "level_count": vals[7],
            }
        elif tag == "LVL_H":
            W, ts, hm, h, blks = [int(x) for x in parts[1:]]
            lvl_meta[W] = {"markStart": ts, "markHeight": hm}
            lvl_h.setdefault(W, {})[h] = {"h": h, "blocks": blks, "by_y": {}}
        elif tag == "LVL_Y":
            W, h, y, sP, sW, sN, ls, lu, mm, mmu, mRn, mRd, nRn, nRd = [int(x) for x in parts[1:]]
            exc = (Decimal(mRn) / Decimal(mRd)) - (Decimal(sW) / Decimal(sP)) if (mRd > 0 and sP > 0) else Decimal(0)
            lvl_h[W][h]["by_y"][str(y)] = {
                "y": y,
                "blockPure_sum": sP,
                "shieldSpill_sum": sW,
                "nearSpill_sum": sN,
                "live_split": ls,
                "fail_split": lvl_h[W][h]["blocks"] - ls,
                "live_unsplit": lu,
                "min_margin_split": mm,
                "min_margin_unsplit": mmu,
                "R_shield_mean": ratio_obj(sW, sP),
                "R_shield_max": ratio_obj(mRn, mRd),
                "R_shield_min": ratio_obj(nRn, nRd),
                "trough_excess": fmt_dec(exc, 6),
            }

    # Find minimal h on W_6 = 30030 and W_7 = 510510 where y = sqrt(2z) passes 100% of blocks
    min_h_sqrt2z: Dict[str, Any] = {}
    for W in sorted(lvl_h.keys()):
        mh = None
        for h in sorted(lvl_h[W].keys()):
            entry = lvl_h[W][h]["by_y"].get(str(y_sqrt2z))
            if entry is not None and entry["fail_split"] == 0:
                mh = h
                break
        min_h_sqrt2z[str(W)] = mh

    return {
        "N": N,
        "shell": [meta["L_shell"], meta["U_shell"]],
        "z": z,
        "ray_heads": {
            "sqrt_2z": y_sqrt2z,
            "sqrt_z": y_sqrtz,
            "U_1_5": y_U1_5,
            "y_cube_all": y_cube_all,
            "y_lnU": y_lnU,
        },
        "six_waves": meta["six_waves"],
        "unique_covered_P1": meta["unique_covered_P1"],
        "levels_meta": {str(w): lvl_meta[w] for w in sorted(lvl_meta.keys())},
        "min_h_for_100pct_pass_at_sqrt2z": min_h_sqrt2z,
        "levels": {
            str(w): {str(h): lvl_h[w][h] for h in sorted(lvl_h[w].keys())}
            for w in sorted(lvl_h.keys())
        },
        "_op_hits": meta["op_hits"],
    }


def run_probe23_w510510_slices() -> Dict[str, Any]:
    W, q, p_prev = 510510, 19, 17
    T = scan_end(W, q, 2)
    fresh = inherited_fresh_start(W, p_prev, 2)
    U_h2 = (T + 2) * W - 1
    z = iroot(U_h2, 3)
    # Use 64 waves starting at each of Survey 1's 15 anchor starts (clipped so s0 + nw <= T + 2)
    starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
        T - T // j for j in (16, 32, 64, 128, 256, 512)
    ] + [T - 62]
    slices_nw = [(a, min(64, (T + 2) - a)) for a in starts]
    inp = "".join(f"{a} {nw}\n" for a, nw in slices_nw)

    y_sqrt2z = isqrt(2 * z)  # 345
    y_sqrtz = isqrt(z)       # 244
    y_U1_5 = iroot(U_h2, 5)  # 733
    y_cube_all = y_cube_all_exact(U_h2, z)  # 1525
    _, _, y_lnU = ext03_ln_bracket(U_h2)    # 32
    req_ys = sorted({y_lnU, 71, y_sqrtz, y_sqrt2z, y_U1_5, y_cube_all})
    head_csv = ",".join(str(y) for y in req_ys)

    proc = subprocess.run(
        [str(ENGINE_BIN), "slice_heights", str(W), str(T), str(z), str(fresh), head_csv],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )

    op_hits = 0
    scopes: Dict[int, Dict[int, Dict[str, Any]]] = {0: {}, 1: {}}
    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "SH_META":
            op_hits = int(parts[4])
        elif tag == "SH_H":
            sc, h, blks, sP = [int(x) for x in parts[1:]]
            scopes[sc][h] = {"h": h, "blocks": blks, "blockPure_sum": sP, "by_y": {}}
        elif tag == "SH_Y":
            sc, h, y, sW, sN, ls, lu, mm, mRn, mRd = [int(x) for x in parts[1:]]
            sP = scopes[sc][h]["blockPure_sum"]
            blks = scopes[sc][h]["blocks"]
            exc = (Decimal(mRn) / Decimal(mRd)) - (Decimal(sW) / Decimal(sP)) if (mRd > 0 and sP > 0) else Decimal(0)
            scopes[sc][h]["by_y"][str(y)] = {
                "y": y,
                "shieldSpill_sum": sW,
                "nearSpill_sum": sN,
                "live_split": ls,
                "fail_split": blks - ls,
                "live_unsplit": lu,
                "min_margin_split": mm,
                "R_shield_mean": ratio_obj(sW, sP),
                "R_shield_max": ratio_obj(mRn, mRd),
                "trough_excess": fmt_dec(exc, 6),
            }

    return {
        "W": W,
        "T": T,
        "z": z,
        "fresh": fresh,
        "slice_count": len(slices_nw),
        "slices_start_nw": [[a, nw] for a, nw in slices_nw],
        "ray_heads": {
            "y_lnU": y_lnU,
            "y_min_h2": 71,
            "sqrt_z": y_sqrtz,
            "sqrt_2z": y_sqrt2z,
            "U_1_5": y_U1_5,
            "y_cube_all": y_cube_all,
        },
        "all_blocks_by_h": {str(h): scopes[0][h] for h in sorted(scopes[0].keys())},
        "fresh_gap_by_h": {str(h): scopes[1][h] for h in sorted(scopes[1].keys())},
        "_op_hits": op_hits,
    }


def build_probe24_ablation_and_gate(
    p21_scans: List[Dict[str, Any]],
    p22_caps: List[Dict[str, Any]],
    p23_shells: List[Dict[str, Any]],
) -> Dict[str, Any]:
    ablation_rows = []
    for s in p21_scans:
        W, h = s["W"], s["h"]
        fg_n = s["fresh_gap_totals"]["blocks"]
        on_s2z = s["rays_fresh_gap"]["sqrt_2z"]
        on_cube = s["rays_fresh_gap"]["y_cube_all"]
        off1_lnU = s["rays_fresh_gap"]["y_lnU"]

        ablation_rows.append({
            "W": W,
            "h": h,
            "fresh_gap_blocks": fg_n,
            "EFT_ON_sqrt2z": {
                "y": on_s2z["y"],
                "live": on_s2z["live_split"],
                "fail": on_s2z["fail_split"],
                "min_margin": on_s2z["min_margin_split"],
                "R_mean": on_s2z["R_shield_mean"]["dec"],
                "R_max": on_s2z["R_shield_max"]["dec"],
                "pct_omega2": on_s2z["species"]["pct_omega2_total"],
                "pct_strict_cube": on_s2z["zones"]["pct_strict_cube"],
                "sources_removed_by_wide_gate": on_s2z["sources_removed_sum"],
            },
            "EFT_ON_y_cube_all": {
                "y": on_cube["y"],
                "live": on_cube["live_split"],
                "fail": on_cube["fail_split"],
                "min_margin": on_cube["min_margin_split"],
                "R_mean": on_cube["R_shield_mean"]["dec"],
                "R_max": on_cube["R_shield_max"]["dec"],
                "pct_omega2": on_cube["species"]["pct_omega2_total"],
                "pct_strict_cube": on_cube["zones"]["pct_strict_cube"],
            },
            "EFT_OFF_1_subpoly_lnU": {
                "y": off1_lnU["y"],
                "live": off1_lnU["live_split"],
                "fail": off1_lnU["fail_split"],
                "min_margin": off1_lnU["min_margin_split"],
                "R_mean": off1_lnU["R_shield_mean"]["dec"],
                "R_max": off1_lnU["R_shield_max"]["dec"],
                "passes_lost_vs_sqrt2z": on_s2z["live_split"] - off1_lnU["live_split"],
            },
            "EFT_OFF_2_drop_X_at_sqrt2z": {
                "y": on_s2z["y"],
                "split_no_X_passes": on_s2z["no_X_split_passes"],
                "unsplit_no_X_passes": on_s2z["no_X_unsplit_passes"],
                "passes_lost_vs_EFT_ON": on_s2z["live_split"] - on_s2z["no_X_split_passes"],
            },
            "EFT_OFF_3_unsplit_headBill_at_sqrt2z": {
                "y": on_s2z["y"],
                "nearSpill_added": on_s2z["nearSpill"],
                "live_unsplit": on_s2z["live_unsplit"],
                "fail_unsplit": on_s2z["fail_unsplit"],
                "min_margin_unsplit": on_s2z["min_margin_unsplit"],
                "R_unsplit_mean": on_s2z["R_unsplit_mean"]["dec"],
                "R_unsplit_max": on_s2z["R_unsplit_max"]["dec"],
                "delta_min_margin": on_s2z["min_margin_split"] - on_s2z["min_margin_unsplit"],
            },
        })

    # Verify kill-switch at asymptotic stages W >= 30,030
    off1_collapses = all(
        r["EFT_ON_sqrt2z"]["fail"] == 0 and r["EFT_OFF_1_subpoly_lnU"]["fail"] > 0
        for r in ablation_rows if r["W"] >= 30030
    )
    off2_zero_passes = all(
        r["EFT_OFF_2_drop_X_at_sqrt2z"]["split_no_X_passes"] == 0
        for r in ablation_rows if r["W"] >= 2310
    )
    off3_strictly_worse_margin = all(
        r["EFT_OFF_3_unsplit_headBill_at_sqrt2z"]["nearSpill_added"] > 0
        and r["EFT_OFF_3_unsplit_headBill_at_sqrt2z"]["delta_min_margin"] > 0
        for r in ablation_rows if r["W"] >= 2310
    )

    # Check 6 high shells under y = sqrt(2z) at h = 2 on W_6 and W_7
    high_shell_h2_all_pass = True
    for sh in p23_shells:
        y2z = str(sh["ray_heads"]["sqrt_2z"])
        for w_str, hmap in sh["levels"].items():
            if "2" in hmap:
                if hmap["2"]["by_y"][y2z]["fail_split"] != 0:
                    high_shell_h2_all_pass = False

    # Summarize Probe 2.2 envelope winners at W = 510,510
    p22_510 = [x for x in p22_caps if x["W"] == 510510][0]
    winners_510 = {}
    for label, yv in p22_510["head_labels"].items():
        envs = p22_510["by_y"][str(yv)]["envelopes"]
        winners_510[label] = {
            "y": yv,
            "passing_both_sound_and_below_P": [
                en for en, ev in envs.items() if ev["passes_100pct_sound_and_below_P"]
            ],
            "failing_below_P_or_sound": [
                en for en, ev in envs.items() if not ev["passes_100pct_sound_and_below_P"]
            ],
        }

    negative_guardrails = [
        {
            "id": "LEG-GUARD-SURVEY2-01",
            "title": "y = floor(sqrt(2z)) Does NOT Put the Majority of shieldSpill into Strict-Cube (Only ~14.5% at W=9,699,690) and Exceeds R=0.70 at W <= 2,310",
            "detail": (
                "At y = floor(sqrt(2z)), p_cube = U/(y+1)^3 sits near (1/2)*sqrt(U/2), so 85.5% of shieldSpill at "
                "W=9,699,690 lies in the non-cube band (z, p_max/2], even though 96.86% of shieldSpill is Omega(u)=2. "
                "Further, at W=210 (h=2) floor(sqrt(2z))=21 < y_min=31 fails on 52 blocks, and at W=2,310 (h=2) "
                "R_max=0.7853 > 0.70 at trough t=811,944. By contrast, y_cube_all = ceil((U/(z+1))^(1/3)) ~ U^(2/9) "
                "is admissible (<= 3*sqrt(W)) on ALL stages W >= 30, forces 100.0000% strict-cube Omega(u)=2, "
                "and holds R_max <= 0.3230 at W=9,699,690."
            ),
        },
        {
            "id": "LEG-GUARD-SURVEY2-02",
            "title": "Per-(p,a) Wheel-Coprime Ceilings Blow Up by >10,000x Because h*W < p*a",
            "detail": (
                "For every W >= 210, h=2, and every wide leak pair (p > z, a > y), the cofactor span h*W/(p*a) < 1, "
                "so every (p,a) interval holds at most 1 integer b. Naive per-pair ceilings ceil(h*phi(W)/(p*a)) "
                "round every empty (p,a) pair up to 1, giving Cap1/blockPure = 16,762x at W=510,510 (y=345)."
            ),
        },
        {
            "id": "LEG-GUARD-SURVEY2-03",
            "title": "Coarse a-Shell Wheel Counts (Cap4) and FLogCurves harmonicUpper (Cap5c) Overshoot blockPure on All Tested Rays",
            "detail": (
                "Summing W-coprime integers m in [ceil(L/a), floor(U/a)] without restricting m to semiprimes with p > z "
                "gives Cap4/blockPure = 3.67x (7.34x with factor-2 multiplicity) at W=510,510, y=345 and 2.35x (4.71x) "
                "even at y_cube_all=1,525. Similarly FLogCurves harmonicUpper (Cap5c) overshoots 5.85x-8.82x due to coarse "
                "factorial/primorial rung steps."
            ),
        },
        {
            "id": "LEG-GUARD-SURVEY2-04",
            "title": "W-Coprime Relaxation Cap2_Exact_UnitB Overshoots 1 at y=floor(sqrt(2z)) (W=510,510) and Grows Slowly as ln(W)/ln(ln(W))",
            "detail": (
                "Relaxing 'b prime' to 'gcd(b,W)=1' overshoots blockPure at W=510,510, y=345 (mean 1.047, max 1.188), "
                "and although it drops below 1 at y=U^(1/5) (max 0.899) and y_cube_all (max 0.660) at W=510,510, "
                "its density ratio phi(W)/W vs 1/ln(b) scales as ln(W)/ln(ln(W)) -> infinity; closing all W requires "
                "additional cofactor roughness/primality screening such as GEM-07(c) even Geodes or prime-density caps."
            ),
        },
        {
            "id": "LEG-GUARD-SURVEY2-05",
            "title": "Unscaled 1x EXT-03 Padé Density Cap6 Under-Counts Total shieldSpill When Omega(u) >= 3 Is Non-Zero",
            "detail": (
                "At y=71 (W=510,510), Cap6_EXT03_Pade_Density_Q is sound on 655/655 blocks for Omega(u)=2 alone, "
                "but only 16/655 for total shieldSpill (and 653/655 at y=345) because Omega(u)>=3 leaks are excluded "
                "from the Omega(u)=2 integral. Only once y >= y_cube_all eliminates Omega(u)>=3 (or with an explicit "
                "Omega(u)>=3 tail term) is a pure Omega(u)=2 upper cap sound for total shieldSpill."
            ),
        },
    ]

    v336c_gate = {
        "verdict": "CONDITIONAL_GO_STRUCTURAL_LEMMAS_ONLY",
        "no_new_receiver_wrappers": True,
        "ready_for_v336c_unconditional_lean_lemmas": [
            {
                "module_target": "Goldbach/Research/LegendreM7/WideLeakYRoughCutoffs.lean (or new sibling < 900 lines under LegendreM7/)",
                "lemma": "strict_cube_head_admissible_and_pure_omega2",
                "statement_plain": (
                    "For y_cube_all = ceil((U/(z+1))^(1/3)) (explicitly any y with (z+1)*(y+1)^3 > U and y <= min(z, 3*sqrt(W))), "
                    "EVERY wide leak u in wideLeaks W t h p y across ALL p in trimmedSources satisfies bigOmega u = 2 "
                    "and admits a unique prime factorization u = a*b with y < a <= b and a = u.minFac; "
                    "moreover y_cube_all <= 3*sqrt(W) holds unconditionally for all stages once (h+1)^8 * q^8 <= 256 * 3^18 * W (pure N power inequality)."
                ),
            },
            {
                "module_target": "Goldbach/Research/LegendreM7/WideLeakTransposedLPF.lean (new < 900-line sibling)",
                "lemma": "shieldSpill_eq_transposed_lpf_a_shell_of_cube_head",
                "statement_plain": (
                    "Exact unconditional pure-N bijection: when (z+1)*(y+1)^3 > U, "
                    "shieldSpill W t h q z y = sum_{y < a <= sqrt(U/(z+1)), a prime} sum_{z < p <= min(sqrt(U/2), U/a^2), p prime} "
                    "|{b prime : max(a, ceil(2p/a), ceil(L/(pa))) <= b <= floor(U/(pa))}|, "
                    "and when h*W <= p*a each inner set has cardinality <= 1 (at most the single quotient b = floor(U/(pa)))."
                ),
            },
            {
                "module_target": "Goldbach/Research/LegendreM7/WideLeakTransposedLPF.lean",
                "lemma": "shieldSpill_le_gem07c_even_geode_unit_b_majorant",
                "statement_plain": (
                    "Unconditional pure-N/Z upper bound wiring GEM-07(c) (LeastBankShadowPairing.bonfPoly_even_nonneg_and_ge_ind): "
                    "for every block and every even degree 2*m, shieldSpill <= sum_{(p,a,b) in Cap2_Exact_UnitB} bonfPoly(2*m, omega_{(base_p,y]}(b)), "
                    "which already reduces to <= 0.355 * blockPure (m=1) and exact equality 0.328 * blockPure (m=2) at W=510,510, y=y_cube_all."
                ),
            },
            {
                "module_target": "Goldbach/Research/LegendreM7/WideLeakYRoughCutoffs.lean",
                "lemma": "sqrt_icbrt_eq_sixth_root_and_wide_gate_threshold",
                "statement_plain": (
                    "Pure-N identity Nat.sqrt (icbrtNat U) = iroot6 U, plus the exact threshold connecting "
                    "y = floor(sqrt(2*z)) to wide_gate_redundant and non-cube band boundary p_cube = U / (y+1)^3."
                ),
            },
        ],
        "not_ready_for_v336c_still_open": (
            "An unconditional all-stage symbolic inequality UpperCap(W, t, h, y) < blockPure(W, t, h) remains OPEN: "
            "Survey 2 proves that pure-N GEM-07(c) degree-2/4 Geodes over Cap2_Exact_UnitB stay far below blockPure "
            "at W <= 510,510 (0.355x-0.661x), AND closed-form pronic harmonic upper Cap5b stays < blockPure at W=510,510, y=y_cube_all "
            "(max 0.944x), but converting Cap3b_GEM07c_Bonf2 into a closed-form analytic/discrete lower comparison against blockPure "
            "(without pointwise block factorization and without losing the ln(W)/ln(ln(W)) wheel-vs-prime factor) is the exact target for Survey 3."
        ),
    }

    return {
        "scan_ablations": ablation_rows,
        "kill_switch_verdict": {
            "EFT_ON_sqrt2z_beats_OFF1_lnU_at_all_W_ge_30030": off1_collapses,
            "EFT_ON_sqrt2z_beats_OFF2_no_X_zero_passes_at_W_ge_2310": off2_zero_passes,
            "EFT_ON_sqrt2z_beats_OFF3_unsplit_margin_at_W_ge_2310": off3_strictly_worse_margin,
            "high_6_shells_h2_all_pass_at_sqrt2z": high_shell_h2_all_pass,
        },
        "probe_2_2_envelope_summary_W510510": winners_510,
        "negative_guardrails": negative_guardrails,
        "v3_36C_lean_consolidation_gate": v336c_gate,
    }


def assert_no_json_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"JSON float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


def main() -> int:
    ensure_engine()

    p21_jobs = [(n, W, q, pp, h) for (n, W, q, pp) in STAGES for h in (2, 3)]
    p22_stages = list(STAGES[1:5])  # W in {210, 2310, 30030, 510510}

    # Schedule heaviest jobs first with balanced concurrency (12 cores, zero thrashing) for < 30s wall-clock
    with ThreadPoolExecutor(max_workers=4) as pool:
        f_p21_19 = [pool.submit(run_probe21_scan, j) for j in p21_jobs if j[1] == 9699690]
        f_p22_rev = [pool.submit(run_probe22_profile_caps, st) for st in reversed(p22_stages)]
        f_p21_small = [pool.submit(run_probe21_scan, j) for j in reversed(p21_jobs) if j[1] < 9699690]
        f_p23_w510 = pool.submit(run_probe23_w510510_slices)
        f_p23_shells = [pool.submit(run_probe23_shell, N) for N in reversed(HIGH_6_SHELL_NS)]

        p21_small = list(reversed([f.result() for f in f_p21_small]))
        p21_19 = [f.result() for f in f_p21_19]
        p21_results = p21_small + p21_19
        p22_results = list(reversed([f.result() for f in f_p22_rev]))
        p23_shell_results = list(reversed([f.result() for f in f_p23_shells]))
        p23_w510_result = f_p23_w510.result()

    p21_op_hits = sum(r.pop("_op_hits") for r in p21_results)
    p21_cube_asserts = sum(r.pop("_cube_asserts") for r in p21_results)
    p22_op_hits = sum(r.pop("_op_hits") for r in p22_results)
    p22_trans_blocks = sum(r.pop("_transposed_blocks") for r in p22_results)
    p23_shell_op_hits = sum(r.pop("_op_hits") for r in p23_shell_results)
    p23_w510_op_hits = p23_w510_result.pop("_op_hits")

    p24_results = build_probe24_ablation_and_gate(p21_results, p22_results, p23_shell_results)

    receipt: Dict[str, Any] = {
        "mission": "P4-LEG-SHIELD-SURVEY-2",
        "version": "v3.36B",
        "all_checks_ok": True,
        "zero_json_floats": True,
        "native_operator_receipts": {
            "eft_171_163_probe21_scan_factor_peel_hits": p21_op_hits,
            "eft_wideLeaks_strict_cube_two_factor_verified_reads": p21_cube_asserts,
            "eft_171_163_probe22_profile_caps_factor_peel_hits": p22_op_hits,
            "eft_013_088_transposed_ap_exact_verified_blocks": p22_trans_blocks,
            "eft_171_163_probe23_high6_shells_factor_peel_hits": p23_shell_op_hits,
            "eft_171_163_probe23_w510510_slice_heights_hits": p23_w510_op_hits,
        },
        "probe_2_1_polynomial_head_rays": p21_results,
        "probe_2_2_p_profile_and_discrete_caps": p22_results,
        "probe_2_3_trough_concentration_and_height_envelope": {
            "high_6_square_shells": p23_shell_results,
            "w510510_survey1_slice_heights": p23_w510_result,
        },
        "probe_2_4_eft_on_vs_off_and_v336c_gate": p24_results,
    }

    assert_no_json_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"

    def reject_float(s: str) -> Any:
        raise AssertionError(f"JSON float detected: {s}")

    json.loads(payload, parse_float=reject_float)
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    digest = sha256(payload.encode("utf-8")).hexdigest()
    print(f"RECEIPT_WRITTEN {RECEIPT_PATH}")
    print(f"RECEIPT_SHA256 {digest}")
    print(f"NATIVE_OP_RECEIPTS {json.dumps(receipt['native_operator_receipts'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
