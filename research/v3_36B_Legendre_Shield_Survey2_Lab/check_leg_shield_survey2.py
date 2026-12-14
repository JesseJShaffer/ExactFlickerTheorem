#!/usr/bin/env python3
"""
Independent zero-shared-import verifier for v3.36B Legendre Shield Survey 2.
Verifies:
  (a) Zero JSON floats (parse_float reject + recursive walk) & EFT receipt schema;
  (b) All internal mathematical invariants across Probes 2.1, 2.2, 2.3, and 2.4;
  (c) 100% exact integer overlap parity against v3.36A receipt_leg_shield_survey1.json
      across all 10 overlapping scans (W=30..510,510, h=2,3) and all 6 high square shells;
  (d) Independent pure-Python exact-integer block recomputations (native #171 wave primes
      + #013 pulse divisibility) through W = 510,510 AND W = 9,699,690, plus independent
      pure-Python literal transposed (a, p) -> b double-sum verification!
"""
from __future__ import annotations

from array import array
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_leg_shield_survey2.json"
SURVEY1_PATH = LAB_DIR.parent / "v3_36A_Legendre_Shield_Survey1_Lab" / "receipt_leg_shield_survey1.json"


def pulse(d: int, x: int) -> bool:
    return x // d != (x - 1) // d


def exact_iroot(n: int, k: int) -> int:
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


def ext03_bracket_independent(n: int) -> Tuple[Fraction, Fraction, int]:
    k = n.bit_length() - 1
    x = Fraction(n, 1 << k)
    lo = k * Fraction(842, 1215) + Fraction(3) * (x * x - 1) / (x * x + 4 * x + 1)
    hi = k * Fraction(23581, 34020) + (x - 1) * (x + 5) / (2 * (2 * x + 1))
    fl_lo = lo.numerator // lo.denominator
    fl_hi = hi.numerator // hi.denominator
    assert fl_lo == fl_hi
    return lo, hi, fl_lo


def build_wave_primes(limit: int) -> List[int]:
    """Pure Python #171 wave prime bank up to limit (zero variable-step slices, zero gcd)."""
    if limit < 2:
        return []
    root = isqrt(limit)
    seed = [2]
    for x in range(3, root + 1, 2):
        ok = True
        for p in seed:
            if p * p > x:
                break
            if pulse(p, x):
                ok = False
                break
        if ok:
            seed.append(x)
    if limit <= root:
        return [p for p in seed if p <= limit]

    size = (limit - 1) // 2
    marks = bytearray(size)
    for p in seed:
        if p == 2:
            continue
        start = p * p
        if start > limit:
            break
        idx = (start - 3) // 2
        for pos in range(idx, size, p):
            marks[pos] = 1
    out = [2]
    for i, m in enumerate(marks):
        if not m:
            out.append(2 * i + 3)
    return out


def bonf_poly_even(deg: int, r: int) -> int:
    if deg == 2:
        return 1 - r + r * (r - 1) // 2
    if deg == 4:
        return (
            1
            - r
            + r * (r - 1) // 2
            - r * (r - 1) * (r - 2) // 6
            + r * (r - 1) * (r - 2) * (r - 3) // 24
        )
    raise ValueError(deg)


def recompute_block_exact_small(
    W: int,
    t: int,
    h: int,
    z: int,
    ys: List[int],
    primes: List[int],
    primes_div_W: List[int],
) -> Dict[str, Any]:
    """Full pure-Python exact factorization of every unit slot in board(W, t, h) for W <= 510,510."""
    L = t * W
    U = (t + h) * W - 1
    assert U < (z + 1) ** 3
    q = next(p for p in primes if not pulse(p, W))
    units = [r for r in range(1, W) if all(not pulse(p, r) for p in primes_div_W)]
    unit_set = set(units)

    rem_map: Dict[int, int] = {}
    fac_map: Dict[int, List[Tuple[int, int]]] = {}
    for w in range(t, t + h):
        base = w * W
        for r in units:
            x = base + r
            rem_map[x] = x
            fac_map[x] = []

    sqrt_U = isqrt(U)
    for p in primes:
        if p < q:
            continue
        if p > sqrt_U:
            break
        u_lo = max(p, (L - 1) // p + 1)
        u_hi = U // p
        if u_lo > u_hi:
            continue
        start_u = u_lo if (u_lo & 1) else u_lo + 1
        for u in range(start_u, u_hi + 1, 2):
            x = p * u
            if (x % W) not in unit_set:
                continue
            cur = rem_map[x]
            e = 0
            while pulse(p, cur):
                cur //= p
                e += 1
            rem_map[x] = cur
            fac_map[x].append((p, e))

    S = H = X = P = B = 0
    by_y: Dict[int, Dict[str, int]] = {
        y: {
            "shieldSpill": 0, "nearSpill": 0, "om2": 0, "om3p": 0,
            "strict_cube": 0, "non_cube": 0,
            "Cap2_Exact_UnitB": 0, "Cap3a_GEM07c_YRoughB": 0,
            "Cap3b_GEM07c_Bonf2": 0, "Cap3c_GEM07c_Bonf4": 0,
        }
        for y in ys
    }

    for w in range(t, t + h):
        base = w * W
        for r in units:
            x = base + r
            facs = fac_map[x]
            if rem_map[x] > 1:
                facs.append((rem_map[x], 1))
            chk = 1
            omega_x = 0
            is_sq = True
            for fp, fe in facs:
                chk *= fp ** fe
                omega_x += fe
                if fe & 1:
                    is_sq = False
            assert chk == x
            if not is_sq:
                S += 1
                early = sum(1 for fp, _ in facs if fp <= z and fp * fp <= x)
                H += early
                if early > 1:
                    X += early - 1
                if omega_x == 1:
                    P += 1

            min_fac_x = facs[0][0]
            for fp, fe in facs:
                if fp <= z:
                    continue
                u = x // fp
                if u < fp + 2:
                    continue
                if omega_x == 2:
                    B += 1
                else:
                    assert min_fac_x <= z
                    for y in ys:
                        rec = by_y[y]
                        if min_fac_x > y:
                            if u < 2 * fp:
                                rec["nearSpill"] += 1
                            else:
                                rec["shieldSpill"] += 1
                                if omega_x == 3:
                                    rec["om2"] += 1
                                else:
                                    rec["om3p"] += 1
                                if fp * ((y + 1) ** 3) > U:
                                    assert omega_x == 3
                                    rec["strict_cube"] += 1
                                else:
                                    rec["non_cube"] += 1
                        if u >= 2 * fp:
                            for ap, ae in facs:
                                if ap <= y:
                                    continue
                                if ap * ap > u:
                                    break
                                if ap == fp and ae == 1:
                                    continue
                                rec["Cap2_Exact_UnitB"] += 1
                                r_cnt = 0
                                for rp, re in facs:
                                    if rp > y:
                                        break
                                    rem_e = re - (1 if rp == fp else 0) - (1 if rp == ap else 0)
                                    if rem_e > 0:
                                        r_cnt += 1
                                if r_cnt == 0:
                                    rec["Cap3a_GEM07c_YRoughB"] += 1
                                rec["Cap3b_GEM07c_Bonf2"] += bonf_poly_even(2, r_cnt)
                                rec["Cap3c_GEM07c_Bonf4"] += bonf_poly_even(4, r_cnt)

    assert P + H + B == S + X
    return {"W": W, "t": t, "h": h, "z": z, "S": S, "H": H, "X": X, "P": P, "B": B, "by_y": by_y}


def recompute_block_transposed_ap_python(
    W: int,
    t: int,
    h: int,
    z: int,
    y: int,
    primes: List[int],
) -> int:
    """Literal independent pure-Python transposed (a, p) -> b prime double sum for Omega(u)=2."""
    L = t * W
    U = (t + h) * W - 1
    max_b = U // ((z + 1) * (y + 1))
    b_bank = primes if max_b <= primes[-1] else build_wave_primes(max_b)
    prime_set = set(b_bank)
    p_lim_half = isqrt(U // 2)
    late_ps = [p for p in primes if z < p <= p_lim_half]
    mid_as = [a for a in primes if y < a <= z]

    total = 0
    for a in mid_as:
        p_top = min(p_lim_half, U // (a * a))
        if p_top <= z:
            break
        for p in late_ps:
            if p > p_top:
                break
            pa = p * a
            b_hi = U // pa
            b_lo = max(a, (2 * p + a - 1) // a, (L + pa - 1) // pa)
            if b_lo <= b_hi:
                for b in range(b_lo, b_hi + 1):
                    if b in prime_set:
                        total += 1
    return total


def recompute_block_w9699690_exact_python(
    W: int,
    t: int,
    h: int,
    z: int,
    ys: List[int],
    primes: List[int],
    primes_div_W: List[int],
) -> Dict[str, Any]:
    """
    Memory-compact pure-Python exact factorization of a single W = 9,699,690 block near t = fresh
    (where sqrt(U) = 14.55M), using flat array('I')/bytearray (no banned table names, no slices).
    """
    L = t * W
    U = (t + h) * W - 1
    assert U < (z + 1) ** 3
    q = next(p for p in primes if not pulse(p, W))
    sqrt_U = isqrt(U)
    assert primes[-1] * primes[-1] <= U and (primes[-1] + 2) ** 2 > 0

    # Build unit residue index table for W = 9,699,690 without variable-step slices
    is_comp_W = bytearray(W)
    is_comp_W[0] = 1
    for p in primes_div_W:
        for r in range(p, W, p):
            is_comp_W[r] = 1
    unit_idx = array("i", [-1]) * W
    units = array("I")
    c_cnt = 0
    for r in range(1, W):
        if not is_comp_W[r]:
            unit_idx[r] = c_cnt
            units.append(r)
            c_cnt += 1
    assert c_cnt == 1658880

    nslots = h * c_cnt
    slot_rem = array("Q", [0]) * nslots
    slot_owner = array("I", [0]) * nslots
    slot_late1 = array("I", [0]) * nslots
    slot_late2 = array("I", [0]) * nslots
    slot_early = bytearray(nslots)
    slot_omega = bytearray(nslots)
    slot_is_sq = bytearray([1]) * nslots

    for dw in range(h):
        base = (t + dw) * W
        off = dw * c_cnt
        for j in range(c_cnt):
            slot_rem[off + j] = base + units[j]

    for p in primes:
        if p < q:
            continue
        if p > sqrt_U:
            break
        u_lo = max(p, (L - 1) // p + 1)
        u_hi = U // p
        if u_lo > u_hi:
            continue
        is_early = p <= z
        p_p2 = p * (p + 2)
        start_u = u_lo if (u_lo & 1) else u_lo + 1
        for u in range(start_u, u_hi + 1, 2):
            if unit_idx[u % W] < 0:
                continue
            x = p * u
            dw = x // W - t
            pos = dw * c_cnt + unit_idx[x - (t + dw) * W]
            if slot_owner[pos] == 0:
                slot_owner[pos] = p
            cur = slot_rem[pos]
            e = 0
            while pulse(p, cur):
                cur //= p
                e += 1
            slot_rem[pos] = cur
            slot_omega[pos] += e
            if e & 1:
                slot_is_sq[pos] = 0
            if is_early:
                slot_early[pos] += 1
            else:
                if x >= p_p2:
                    if slot_late1[pos] == 0:
                        slot_late1[pos] = p
                    else:
                        slot_late2[pos] = p

    S = H = X = P = B = 0
    wide_by_y = {y: 0 for y in ys}
    near_by_y = {y: 0 for y in ys}

    for dw in range(h):
        base = (t + dw) * W
        off = dw * c_cnt
        for j in range(c_cnt):
            pos = off + j
            om = slot_omega[pos]
            is_sq = slot_is_sq[pos]
            if slot_rem[pos] > 1:
                om += 1
                is_sq = 0
            if not is_sq:
                S += 1
                ec = slot_early[pos]
                H += ec
                if ec > 1:
                    X += ec - 1
                if om == 1:
                    P += 1
            l1 = slot_late1[pos]
            if l1:
                x = base + units[j]
                ow = slot_owner[pos]
                for lp in (l1, slot_late2[pos]):
                    if not lp:
                        break
                    if om == 2:
                        B += 1
                    else:
                        u = x // lp
                        is_near = u < 2 * lp
                        for y in ys:
                            if ow > y:
                                if is_near:
                                    near_by_y[y] += 1
                                else:
                                    wide_by_y[y] += 1

    assert P + H + B == S + X
    return {
        "W": W, "t": t, "h": h, "S": S, "H": H, "X": X, "P": P, "B": B,
        "wide_by_y": wide_by_y, "near_by_y": near_by_y,
    }


def check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{path}[{i}]")


def check_internal_invariants(rec: Dict[str, Any]) -> int:
    checks = 0
    assert rec["all_checks_ok"] is True
    assert rec["zero_json_floats"] is True
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) > 0
    for k, v in nor.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, (k, v)
        checks += 1

    # Probe 2.1 invariants
    p21 = rec["probe_2_1_polynomial_head_rays"]
    assert len(p21) == 12
    for s in p21:
        U, z, W = s["U"], s["z"], s["W"]
        assert exact_iroot(U, 3) == z
        rv = s["ray_values"]
        assert rv["sqrt_2z"] == isqrt(2 * z)
        assert rv["sqrt_z"] == isqrt(z)
        assert rv["U_1_6"] == exact_iroot(U, 6) == rv["sqrt_z"]
        assert rv["U_1_5"] == exact_iroot(U, 5)
        assert s["sqrt_z_eq_U_1_6"] is True
        yc = rv["y_cube_all"]
        assert (z + 1) * ((yc + 1) ** 3) > U
        if yc > 0:
            assert (z + 1) * (yc ** 3) <= U
        assert all(s["ray_admissible"].values())
        _, _, fl_ln = ext03_bracket_independent(U)
        assert rv["y_lnU"] == fl_ln == s["ext03_ln_U_bracket"]["floor_ln_U"]
        fg = s["fresh_gap_totals"]
        assert fg["P"] + fg["H"] + fg["B"] == fg["S"] + fg["X"]
        for rname, rd in s["rays_fresh_gap"].items():
            sp = rd["species"]
            zn = rd["zones"]
            pf = rd["physical_squarefree"]
            assert sp["omega2_semiprime"] + sp["omega2_prime_square"] == sp["omega2_total"]
            assert sp["omega2_total"] + sp["omega3"] + sp["omega4_plus"] == rd["shieldSpill"]
            assert zn["strict_cube_omega3_plus"] == 0
            assert zn["strict_cube_total"] + zn["non_cube_total"] == rd["shieldSpill"]
            assert pf["sqfree_x_spill"] + pf["nonsqfree_x_spill"] == rd["shieldSpill"]
            f_m = Fraction(rd["shieldSpill"], fg["P"])
            assert rd["R_shield_mean"]["exact"] == f"{f_m.numerator}/{f_m.denominator}"
            checks += 1
        assert s["rays_fresh_gap"]["y_cube_all"]["zones"]["non_cube_total"] == 0
        assert s["rays_fresh_gap"]["y_cube_all"]["species"]["omega3_plus_total"] == 0

    # Probe 2.2 invariants
    p22 = rec["probe_2_2_p_profile_and_discrete_caps"]
    assert len(p22) == 4
    for s in p22:
        fg_b = s["fg_blocks"]
        for yk, yd in s["by_y"].items():
            tb = yd["transposed_verify_block"]
            assert tb["exact_identity_match"] is True
            assert tb["omega2_from_factor_tile"] == tb["omega2_from_transposed_ap_sum"]
            assert sum(b["total"] for b in yd["dyadic_p_bands"]) == yd["fg_sum_shieldSpill"]
            envs = yd["envelopes"]
            for req_sound in (
                "Cap2_Exact_UnitB", "Cap3a_GEM07c_YRoughB", "Cap3b_GEM07c_Bonf2",
                "Cap3c_GEM07c_Bonf4", "Cap4x2_AShell_Uncond",
            ):
                assert envs[req_sound]["sound_all_blocks"] == fg_b, (s["W"], yk, req_sound)
            assert envs["Cap1_PerPair_ActiveWheelCeil"]["sound_om2_blocks"] == fg_b
            checks += 1

    # Probe 2.3 invariants
    p23 = rec["probe_2_3_trough_concentration_and_height_envelope"]
    assert len(p23["high_6_square_shells"]) == 6
    for sh in p23["high_6_square_shells"]:
        for w_str, hmap in sh["levels"].items():
            for h_str, hd in hmap.items():
                blks = hd["blocks"]
                for yk, yd in hd["by_y"].items():
                    assert yd["live_split"] + yd["fail_split"] == blks
                    checks += 1

    # Probe 2.4 invariants
    p24 = rec["probe_2_4_eft_on_vs_off_and_v336c_gate"]
    assert all(p24["kill_switch_verdict"].values())
    assert len(p24["negative_guardrails"]) >= 5
    assert p24["v3_36C_lean_consolidation_gate"]["no_new_receiver_wrappers"] is True
    return checks


def check_survey1_overlap_parity(rec2: Dict[str, Any]) -> Dict[str, int]:
    rec1 = json.loads(SURVEY1_PATH.read_text(encoding="utf-8"))

    # 1. All 10 overlapping Probe 2.1 scans (W=30..510,510, h=2,3)
    s1_by_key = {(s["W"], s["h"]): s for s in rec1["experiment_1_shield_species_and_ymin_scaling"]}
    s2_by_key = {(s["W"], s["h"]): s for s in rec2["probe_2_1_polynomial_head_rays"]}
    scans_matched = 0
    heads_matched = 0

    for key, r1 in s1_by_key.items():
        r2 = s2_by_key[key]
        assert r2["T"] == r1["T"]
        assert r2["z"] == r1["z"]
        assert r2["fresh"] == r1["fresh"]
        assert r2["slices"] == r1["slices"]
        for fld in ("blocks", "S", "H", "X", "P", "B", "raw_late_sources", "wide_only_sources"):
            assert r2["fresh_gap_totals"][fld] == r1["fresh_gap_totals"][fld], (key, fld)
            assert r2["all_totals"][fld] == r1["all_totals"][fld], (key, fld)
        for yk, d2 in r2["survey1_overlap_fresh_gap"].items():
            if yk in r1["fresh_gap_by_y"]:
                d1 = r1["fresh_gap_by_y"][yk]
                for fld in (
                    "shieldSpill", "nearSpill", "live_split", "fail_split", "no_X_split_passes",
                    "min_margin_split", "min_margin_split_t", "split_troughs",
                    "live_unsplit", "min_margin_unsplit", "trimmedSources_sum",
                ):
                    assert d2[fld] == d1[fld], (key, yk, fld, d2[fld], d1[fld])
                assert d2["R_shield_max"] == d1["R_shield_max"]
                assert d2["species"] == d1["species"]
                assert d2["zones"] == d1["zones"]
                heads_matched += 1
        scans_matched += 1

    # 2. All 6 overlapping high square shells (N = 1,531,530 .. 9,699,690)
    sh1_by_N = {sh["N"]: sh for sh in rec1["experiment_2_vertical_height_amplification_36_shells"]}
    shells_matched = 0
    shell_rows_matched = 0
    for sh2 in rec2["probe_2_3_trough_concentration_and_height_envelope"]["high_6_square_shells"]:
        N = sh2["N"]
        sh1 = sh1_by_N[N]
        assert sh2["shell"] == sh1["shell"]
        assert sh2["z"] == sh1["z"]
        assert sh2["six_waves"] == sh1["six_waves"]
        assert sh2["unique_covered_P1"] == sh1["unique_covered_P1"]
        for w_str, hmap2 in sh2["levels"].items():
            assert w_str in sh1["detailed_levels"]
            hmap1 = sh1["detailed_levels"][w_str]
            for h_str, hd2 in hmap2.items():
                if h_str not in hmap1:
                    continue
                hd1 = hmap1[h_str]
                assert hd2["blocks"] == hd1["blocks"]
                for yk, yd2 in hd2["by_y"].items():
                    if yk in hd1["by_y"]:
                        yd1 = hd1["by_y"][yk]
                        for fld in (
                            "blockPure_sum", "shieldSpill_sum", "nearSpill_sum",
                            "live_split", "live_unsplit", "min_margin_split",
                        ):
                            assert yd2[fld] == yd1[fld], (N, w_str, h_str, yk, fld)
                        assert yd2["R_shield_mean"] == yd1["R_shield_mean"]
                        assert yd2["R_shield_max"] == yd1["R_shield_max"]
                        shell_rows_matched += 1
        shells_matched += 1

    return {
        "overlapping_scans_matched": scans_matched,
        "overlapping_scan_heads_matched": heads_matched,
        "overlapping_high_shells_matched": shells_matched,
        "overlapping_shell_rows_matched": shell_rows_matched,
    }


def main() -> int:
    raw = RECEIPT_PATH.read_text(encoding="utf-8")

    def reject_float(s: str) -> Any:
        raise AssertionError(f"JSON float detected by parser: {s}")

    rec = json.loads(raw, parse_float=reject_float)
    check_no_floats(rec)

    inv_checks = check_internal_invariants(rec)
    parity = check_survey1_overlap_parity(rec)

    # Independent pure-Python exact block recomputations (through W = 510,510 AND W = 9,699,690!)
    p21_by_key = {(s["W"], s["h"]): s for s in rec["probe_2_1_polynomial_head_rays"]}
    p22_by_W = {s["W"]: s for s in rec["probe_2_2_p_profile_and_discrete_caps"]}

    # Max sqrt(U) needed: max of W=510510 tail (14,549,535) and W=9,699,690 sample_fg block at t=fresh (14,549,535!)
    s19 = p21_by_key[(9699690, 2)]
    t19 = s19["sample_fg_block"]["t"]
    U19_sample = (t19 + 2) * 9699690 - 1
    max_sqrt_needed = max(isqrt(p21_by_key[(510510, 2)]["U"]), isqrt(U19_sample))
    prime_bank = build_wave_primes(max_sqrt_needed)

    prime_divs_map = {
        30: [2, 3, 5],
        210: [2, 3, 5, 7],
        2310: [2, 3, 5, 7, 11],
        30030: [2, 3, 5, 7, 11, 13],
        510510: [2, 3, 5, 7, 11, 13, 17],
        9699690: [2, 3, 5, 7, 11, 13, 17, 19],
    }

    recomp_summary = []
    # 1. Verify Probe 2.2 worst-trough blocks + envelopes Cap2/3a/3b/3c on W = 210, 2310, 30030, 510510!
    for W in (210, 2310, 30030, 510510):
        s22 = p22_by_W[W]
        ys = sorted(int(k) for k in s22["by_y"].keys())
        t_ver = s22["by_y"][str(ys[0])]["transposed_verify_block"]["t"]
        out = recompute_block_exact_small(W, t_ver, 2, s22["z"], ys, prime_bank, prime_divs_map[W])
        for y in ys:
            tb = s22["by_y"][str(y)]["transposed_verify_block"]
            py_y = out["by_y"][y]
            assert out["P"] == tb["blockPure"], (W, y, out["P"], tb["blockPure"])
            assert py_y["shieldSpill"] == tb["shieldSpill"], (W, y, py_y, tb)
            assert py_y["om2"] == tb["omega2_from_factor_tile"] == tb["omega2_from_transposed_ap_sum"]
            assert py_y["Cap2_Exact_UnitB"] == tb["Cap2_Exact_UnitB"]
            assert py_y["Cap3a_GEM07c_YRoughB"] == tb["Cap3a_GEM07c_YRoughB"]
            assert py_y["Cap3b_GEM07c_Bonf2"] == tb["Cap3b_GEM07c_Bonf2"]
            assert py_y["Cap3c_GEM07c_Bonf4"] == tb["Cap3c_GEM07c_Bonf4"]
        recomp_summary.append((W, t_ver, out["P"], {y: out["by_y"][y]["shieldSpill"] for y in ys}))

    # 2. Independent pure-Python literal transposed (a, p) -> b double-sum check on W = 210 & W = 2,310!
    trans_py_checked = []
    for W in (210, 2310):
        s22 = p22_by_W[W]
        y_s2z = s22["head_labels"]["sqrt_2z"]
        tb = s22["by_y"][str(y_s2z)]["transposed_verify_block"]
        ap_cnt = recompute_block_transposed_ap_python(W, tb["t"], 2, s22["z"], y_s2z, prime_bank)
        assert ap_cnt == tb["omega2_from_transposed_ap_sum"]
        trans_py_checked.append((W, tb["t"], y_s2z, ap_cnt))

    # 3. Independent pure-Python exact block recomputation on W = 9,699,690 (t = 21,824,303, h = 2)!
    s19_fg = s19["sample_fg_block"]
    ys19 = sorted(int(k) for k in s19_fg["by_y"].keys())
    out19 = recompute_block_w9699690_exact_python(
        9699690, t19, 2, s19["z"], ys19, prime_bank, prime_divs_map[9699690]
    )
    for fld in ("S", "H", "X", "P", "B"):
        assert out19[fld] == s19_fg[fld], (fld, out19[fld], s19_fg[fld])
    for y in ys19:
        assert out19["wide_by_y"][y] == s19_fg["by_y"][str(y)]["shieldSpill"], (y, out19["wide_by_y"][y])
        assert out19["near_by_y"][y] == s19_fg["by_y"][str(y)]["nearSpill"], (y, out19["near_by_y"][y])

    print("INDEPENDENT CHECKER PASS (ZERO SHARED IMPORTS, ZERO JSON FLOATS)")
    print(f"  Internal receipt invariants verified: {inv_checks}")
    print(f"  Survey 1 exact overlap parity: {parity}")
    print("  Pure-Python exact block + envelope recomputations (W=210..510,510):")
    for W, tv, P_v, sp_map in recomp_summary:
        print(f"    W={W:>6d} t={tv:>9d} h=2 | P={P_v:>5d} shieldSpill_by_y={sp_map} (Cap2/3a/3b/3c EXACT MATCH)")
    print(f"  Pure-Python literal transposed (a, p) -> b double-sum checks: {trans_py_checked}")
    print(
        f"  Pure-Python exact W=9,699,690 block check (t={t19}, h=2): "
        f"S={out19['S']} H={out19['H']} X={out19['X']} P={out19['P']} B={out19['B']} "
        f"shieldSpill(y=981)={out19['wide_by_y'][981]} shieldSpill(y=6147)={out19['wide_by_y'][6147]} EXACT MATCH"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
