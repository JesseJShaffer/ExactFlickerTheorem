#!/usr/bin/env python3
"""
Independent zero-shared-import verifier for v3.36A Legendre Shield Survey 1.
Verifies:
  (a) Zero JSON floats & required EFT receipt schema;
  (b) Exact integer parity with receipt_m6.json and receipt_m7a.json across all overlapping
      scans (W=30, 210, 30030 h=2,3 + W=2310 troughs) and all 30 overlapping M6 vertical shells;
  (c) Independent pure-Python exact-integer recomputation of blockPure, shieldSpill,
      cofactor species Omega(u), strict-cube/non-cube zones, physical squarefree split,
      and GEM-07(a) sharedSquarefreeLanes on critical blocks through W = 510,510.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_leg_shield_survey1.json"
M6_PATH = LAB_DIR.parent / "Jh_FirstWaveObstruction" / "receipt_m6.json"
M7A_PATH = LAB_DIR.parent / "LegendreM7ShieldBridge" / "receipt_m7a.json"


def pulse(d: int, x: int) -> bool:
    return x // d != (x - 1) // d


def exact_icbrt(n: int) -> int:
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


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

    # Mark odd composites in [3, limit] via #163 phase stepping (explicit range loop, zero slices)
    size = (limit - 1) // 2  # index i represents odd integer 2*i + 3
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


def unit_residues(W: int, primes_div_W: List[int]) -> List[int]:
    return [r for r in range(1, W) if all(not pulse(p, r) for p in primes_div_W)]


def recompute_block_exact(
    W: int,
    t: int,
    h: int,
    z: int,
    y: int,
    primes: List[int],
    primes_div_W: List[int],
) -> Dict[str, Any]:
    """
    Independent pure-Python exact factorization of every unit slot in board(W, t, h),
    computing blockPure, shieldSpill, nearSpill, S, H, X, B, cofactor species Omega(u),
    strict-cube vs non-cube zone, and squarefree physical address breakdown.
    """
    L = t * W
    U = (t + h) * W - 1
    assert U < (z + 1) ** 3
    q = next(p for p in primes if not pulse(p, W))
    assert y <= z

    # Build unit slots for [L, U]
    units = unit_residues(W, primes_div_W)
    unit_set = set(units)
    # Map x -> [rem, factors_list]
    rem_map: Dict[int, int] = {}
    fac_map: Dict[int, List[Tuple[int, int]]] = {}
    for w in range(t, t + h):
        base = w * W
        for r in units:
            x = base + r
            rem_map[x] = x
            fac_map[x] = []

    # Peel every prime q <= p <= isqrt(U) hitting [L, U]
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
        # Step through odd multiples (or all u in [u_lo, u_hi])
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
    wide_spill = 0
    near_spill = 0
    sp = {"om2_semi": 0, "om2_sq": 0, "om3": 0, "om4p": 0}
    cube_cnt = 0
    noncube_cnt = 0
    sqf_x_cnt = 0
    nsqf_x_cnt = 0
    sqfree_flags: Dict[Tuple[int, int], bool] = {}

    for w in range(t, t + h):
        base = w * W
        for r in units:
            x = base + r
            facs = fac_map[x]
            if rem_map[x] > 1:
                facs.append((rem_map[x], 1))
            # Independent product verification
            chk = 1
            omega_x = 0
            is_sq = True
            is_sqfree = True
            for fp, fe in facs:
                chk *= fp ** fe
                omega_x += fe
                if fe & 1:
                    is_sq = False
                if fe >= 2:
                    is_sqfree = False
            assert chk == x
            sqfree_flags[(w - t, r)] = is_sqfree

            if not is_sq:
                S += 1
                early = sum(1 for fp, _ in facs if fp <= z and fp * fp <= x)
                H += early
                if early > 1:
                    X += early - 1
                if omega_x == 1:
                    P += 1

            # Late sources p > z with p*(p+2) <= x
            lpf_x = facs[0][0]
            for fp, fe in facs:
                if fp <= z:
                    continue
                u = x // fp
                if u < fp + 2:
                    continue
                if omega_x == 2:
                    B += 1
                else:
                    # Composite cofactor u = x / fp; LPF(u) == lpf_x <= z
                    assert lpf_x <= z
                    if lpf_x > y:
                        if u < 2 * fp:
                            near_spill += 1
                        else:
                            wide_spill += 1
                            omega_u = omega_x - 1
                            if omega_u == 2:
                                if u == lpf_x * lpf_x:
                                    sp["om2_sq"] += 1
                                else:
                                    sp["om2_semi"] += 1
                            elif omega_u == 3:
                                sp["om3"] += 1
                            else:
                                sp["om4p"] += 1
                            if fp * ((y + 1) ** 3) > U:
                                assert omega_u == 2
                                cube_cnt += 1
                            else:
                                noncube_cnt += 1
                            if is_sqfree:
                                sqf_x_cnt += 1
                            else:
                                nsqf_x_cnt += 1

    assert P + H + B == S + X
    assert sum(sp.values()) == wide_spill
    assert cube_cnt + noncube_cnt == wide_spill
    assert sqf_x_cnt + nsqf_x_cnt == wide_spill

    shared_sqfree_lanes = sum(
        1 for r in units if all(sqfree_flags[(dw, r)] for dw in range(h))
    )

    return {
        "W": W, "t": t, "h": h, "z": z, "y": y,
        "S": S, "H": H, "X": X, "P": P, "B": B,
        "shieldSpill": wide_spill,
        "nearSpill": near_spill,
        "headSpill": wide_spill + near_spill,
        "species": sp,
        "strict_cube": cube_cnt,
        "non_cube": noncube_cnt,
        "sqfree_x": sqf_x_cnt,
        "nonsqfree_x": nsqf_x_cnt,
        "shared_sqfree_lanes": shared_sqfree_lanes,
        "phi_W": len(units),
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


def check_m6_and_m7a_parity(rec: Dict[str, Any]) -> Dict[str, int]:
    m6 = json.loads(M6_PATH.read_text(encoding="utf-8"))
    m7 = json.loads(M7A_PATH.read_text(encoding="utf-8"))

    exp1_by_key = {(s["W"], s["h"]): s for s in rec["experiment_1_shield_species_and_ymin_scaling"]}
    m6_scans_checked = 0
    m7_scans_checked = 0

    for r6, r7 in zip(m6["results"], m7["scans"]):
        key = (r6["W"], r6["h"])
        s1 = exp1_by_key[key]
        assert s1["T"] == r6["T"] == r7["T"]
        assert s1["z"] == r6["z"] == r7["scanCut"]
        assert s1["fresh"] == r6["fresh"]

        fg6 = r6["groups"]["fresh_gap"]
        # Exact full-slice overlap for W in {30, 210, 30030}
        if r6["W"] in (30, 210, 30030):
            assert s1["slices"] == r6["slices"]
            fg1 = s1["fresh_gap_totals"]
            assert fg1["blocks"] == fg6["n"]
            assert fg1["S"] == fg6["totals"]["S"]
            assert fg1["H"] == fg6["totals"]["H"]
            assert fg1["X"] == fg6["totals"]["X"]
            assert fg1["P"] == fg6["totals"]["P"]
            assert s1["scaling"]["y_min_unsplit"] == fg6["y_min"]
            assert s1["scaling"]["y_min_split"] == fg6["y_near_exact"]

            for yk, b6 in fg6["by_y"].items():
                if yk in s1["fresh_gap_by_y"]:
                    b1 = s1["fresh_gap_by_y"][yk]
                    assert b1["live_unsplit"] == b6["live"]
                    assert b1["no_X_unsplit_passes"] == b6["no_X"]
                    assert b1["min_margin_unsplit"] == b6["min"]
                    assert b1["min_margin_split"] == b6["exact_near"]
                    assert b1["split_troughs"] == b6["split_troughs"]
            m6_scans_checked += 1

            # Exact M7A parity on scope 0 ("all")
            a1 = s1["all_totals"]
            assert a1["blocks"] == r7["blocks"]
            assert a1["raw_late_sources"] == r7["late_source_starts"]
            assert a1["wide_only_sources"] == r7["EFT_OFF_retained"]
            for yk in ("31", "37", "43"):
                p1 = a1["by_y_parity"][yk]
                p7 = r7["by_y"][yk]
                assert p1["shieldSpill"] == p7["wide_leaks"]
                assert p1["nearSpill"] == p7["near_removed"]
                assert p1["zones"]["strict_cube_total"] == p7["strict_cube_hits"]
                assert p1["zones"]["strict_cube_omega2_prime_square"] == p7["prime_squares"]
                assert p1["trimmedSources_sum"] == p7["active_after_both"]
            m7_scans_checked += 1
        else:
            # W = 2310 dense slices explicitly include M6's global worst split trough!
            assert s1["scaling"]["y_min_split"] == fg6["y_near_exact"]
            assert s1["scaling"]["y_min_unsplit"] == fg6["y_min"]
            for yk in ("31", "37", "43"):
                b1 = s1["fresh_gap_by_y"][yk]
                b6 = fg6["by_y"][yk]
                assert b1["min_margin_split"] == b6["exact_near"]
                assert b1["min_margin_split_t"] == b6["near_t"]
            m6_scans_checked += 1

    # Exact parity on ALL 30 M6 vertical shells!
    exp2_by_N = {sh["N"]: sh for sh in rec["experiment_2_vertical_height_amplification_36_shells"]}
    m6_shells_checked = 0
    m6_shell_rows_checked = 0
    for v6 in m6["vertical"]:
        N = v6["N"]
        sh2 = exp2_by_N[N]
        assert sh2["shell"] == v6["shell"]
        assert sh2["z"] == v6["z"]
        assert sh2["unique_covered_P1"] == v6["unique_covered_P1"]
        par_map = {
            (row["W"], row["h"], row["y"]): row for row in sh2["m6_parity_unsplit"]
        }
        for prof in v6["heights"]:
            h = prof["h"]
            y = prof["y"]
            for lvl in prof["levels"]:
                W = lvl["W"]
                row2 = par_map[(W, h, y)]
                assert row2["markStart"] == lvl["t"]
                assert row2["markHeight"] == lvl["waves"]
                assert row2["blocks"] == lvl["blocks"]
                assert row2["positive"] == lvl["positive"]
                assert row2["min_M"] == lvl["min_M"]
                assert row2["max_M"] == lvl["max_M"]
                m6_shell_rows_checked += 1
        m6_shells_checked += 1

    return {
        "m6_scans_checked": m6_scans_checked,
        "m7_scans_checked": m7_scans_checked,
        "m6_shells_checked": m6_shells_checked,
        "m6_shell_level_rows_checked": m6_shell_rows_checked,
    }


def check_internal_receipt_invariants(rec: Dict[str, Any]) -> int:
    checks = 0
    assert rec["all_checks_ok"] is True
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) > 0
    for k, v in nor.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, (k, v)
        checks += 1

    for s in rec["experiment_1_shield_species_and_ymin_scaling"]:
        sc = s["scaling"]
        U = sc["U"]
        # Verify exact fLog(U) bracket: fLog! <= U < (fLog+1)!
        f = 1
        for k in range(1, sc["fLog_U"] + 1):
            f *= k
        assert f <= U < f * (sc["fLog_U"] + 1)
        assert exact_icbrt(U) == s["z"]
        fg = s["fresh_gap_totals"]
        assert fg["P"] + fg["H"] + fg["B"] == fg["S"] + fg["X"]
        for yk, b in s["fresh_gap_by_y"].items():
            sp = b["species"]
            zn = b["zones"]
            pf = b["physical_squarefree"]
            assert sp["omega2_semiprime"] + sp["omega2_prime_square"] == sp["omega2_total"]
            assert sp["omega2_total"] + sp["omega3"] + sp["omega4_plus"] == b["shieldSpill"]
            assert zn["strict_cube_omega3_plus"] == 0
            assert zn["strict_cube_total"] + zn["non_cube_total"] == b["shieldSpill"]
            assert pf["sqfree_x_spill"] + pf["nonsqfree_x_spill"] == b["shieldSpill"]
            # Check exact Fraction string on R_shield_mean
            frac = Fraction(b["shieldSpill"], fg["P"])
            assert b["R_shield_mean"]["exact"] == f"{frac.numerator}/{frac.denominator}"
            checks += 1

    # Verify Exp 3 conservation & bounds
    for s3 in rec["experiment_3_gem07a_squarefree_runs_coupling"]:
        for hk, hv in s3["by_h"].items():
            for yk, by in hv["by_y"].items():
                assert by["shieldSpill_sqfree_x"] + by["shieldSpill_nonsqfree_x"] == by["shieldSpill_all"]
                assert (
                    by["nonsqfree_p_dvd_u_only"] + by["nonsqfree_a2_dvd_u_only"] + by["nonsqfree_both"]
                    == by["shieldSpill_nonsqfree_x"]
                )
                checks += 1

    # Verify Exp 4 kill-switch
    ab = rec["experiment_4_eft_on_vs_off_ablation"]
    assert all(ab["kill_switch_verdict"].values())
    assert ab["EFT_OFF_3_single_ruler_vs_vertical_predecessor_36_shells"]["total_shells"] == 36
    return checks


def main() -> int:
    raw = RECEIPT_PATH.read_text(encoding="utf-8")

    def reject_float(s: str) -> Any:
        raise AssertionError(f"JSON float detected by parser: {s}")

    rec = json.loads(raw, parse_float=reject_float)
    check_no_floats(rec)

    inv_checks = check_internal_receipt_invariants(rec)
    parity = check_m6_and_m7a_parity(rec)

    # Independent pure-Python block recomputation through W = 510,510!
    exp1_by_key = {(s["W"], s["h"]): s for s in rec["experiment_1_shield_species_and_ymin_scaling"]}
    max_U_target = exp1_by_key[(510510, 2)]["scaling"]["U"]
    prime_bank = build_wave_primes(isqrt(max_U_target))

    prime_divs_map = {
        30: [2, 3, 5],
        210: [2, 3, 5, 7],
        2310: [2, 3, 5, 7, 11],
        30030: [2, 3, 5, 7, 11, 13],
        510510: [2, 3, 5, 7, 11, 13, 17],
    }

    recomputed = []
    # Check exact worst-trough / worst-R block at EVERY W from 30 through 510,510 (h=2)!
    for W in (30, 210, 2310, 30030, 510510):
        s = exp1_by_key[(W, 2)]
        z = s["z"]
        y_min = s["scaling"]["y_min_split"]
        b_rec = s["fresh_gap_by_y"][str(y_min)]
        # Recompute the exact max-R block t_worst
        t_worst = b_rec["R_shield_max"]["t"]
        out = recompute_block_exact(W, t_worst, 2, z, y_min, prime_bank, prime_divs_map[W])
        assert out["shieldSpill"] == b_rec["R_shield_max"]["num"], (W, out, b_rec["R_shield_max"])
        assert out["P"] == b_rec["R_shield_max"]["den"], (W, out, b_rec["R_shield_max"])
        # Also verify the exact min_margin_split block if distinct
        t_minm = b_rec["min_margin_split_t"]
        if t_minm != t_worst:
            out2 = recompute_block_exact(W, t_minm, 2, z, y_min, prime_bank, prime_divs_map[W])
            assert out2["P"] - out2["shieldSpill"] == b_rec["min_margin_split"]
        else:
            assert out["P"] - out["shieldSpill"] == b_rec["min_margin_split"]
        recomputed.append(out)

    # Also verify a W = 510,510 failing block at y = 67 (min_margin_split = -340) AND a squarefree h=6 block at W=30030!
    s510 = exp1_by_key[(510510, 2)]
    b510_67 = s510["fresh_gap_by_y"]["67"]
    out_510_67 = recompute_block_exact(
        510510, b510_67["min_margin_split_t"], 2, s510["z"], 67, prime_bank, prime_divs_map[510510]
    )
    assert out_510_67["P"] - out_510_67["shieldSpill"] == b510_67["min_margin_split"]
    assert out_510_67["shieldSpill"] == b510_67["R_shield_max"]["num"] or out_510_67["P"] > 0

    # Verify GEM-07(a) sharedSquarefreeLanes bounds on a sampled h=6 block at W=30,030
    exp3_30030 = [x for x in rec["experiment_3_gem07a_squarefree_runs_coupling"] if x["W"] == 30030][0]
    t_sq = exp3_30030["slices"][0][0]
    out_sq = recompute_block_exact(
        30030, t_sq, 6, exp3_30030["z"], 37, prime_bank, prime_divs_map[30030]
    )
    h6_rec = exp3_30030["by_h"]["6"]
    assert h6_rec["shared_lanes_min"] <= out_sq["shared_sqfree_lanes"] <= h6_rec["shared_lanes_max"]

    print("INDEPENDENT CHECKER PASS (ZERO SHARED IMPORTS, ZERO JSON FLOATS)")
    print(f"  Internal receipt invariants verified: {inv_checks}")
    print(f"  M6/M7A exact parity: {parity}")
    print("  Independent pure-Python exact block recomputations through W=510,510:")
    for r in recomputed:
        print(
            f"    W={r['W']:>6d} t={r['t']:>9d} h={r['h']} y={r['y']:>2d} | "
            f"P={r['P']:>5d} shieldSpill={r['shieldSpill']:>5d} margin={r['P']-r['shieldSpill']:>4d} | "
            f"species={r['species']} cube={r['strict_cube']} noncube={r['non_cube']} "
            f"sqf_x={r['sqfree_x']}/{r['shieldSpill']} shared_sqf_lanes={r['shared_sqfree_lanes']}/{r['phi_W']}"
        )
    print(
        f"    W=510510 t={out_510_67['t']:>9d} h=2 y=67 (failing trough) | "
        f"P={out_510_67['P']} shieldSpill={out_510_67['shieldSpill']} "
        f"margin={out_510_67['P']-out_510_67['shieldSpill']} species={out_510_67['species']}"
    )
    print(
        f"    W= 30030 t={out_sq['t']:>9d} h=6 y=37 (GEM-07a check) | "
        f"shared_sqf_lanes={out_sq['shared_sqfree_lanes']}/{out_sq['phi_W']} "
        f"(receipt range [{h6_rec['shared_lanes_min']}, {h6_rec['shared_lanes_max']}])"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
