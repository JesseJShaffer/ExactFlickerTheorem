#!/usr/bin/env python3
"""
Neon Road Option A Probe (`v3.67`):
Zero-Factorization O(N) Lattice-Annulus `r(x)` + `B_safe` `#016`-Pulse Producer & `yTrim` Collision Geometry
============================================================================================================
Discharges Astra's Point 5 empirically and tests whether thin-annulus lattice geometry
(`N^2 < a^2 + D*b^2 <= N^2 + 2N`) coupled with `yTrim` collisions (`a2^2 - a1^2 = D*(b1^2 - b2^2)`)
and `bSafe` `#016` pulses yields a 100% factorization-free `quadCappedScore` engine and/or a
direct lower bound via `C1 - 2*C2`.

Key Pure-EFT Structural Discovery Verified Here:
  For EVERY `b_rough`-rough shell integer `x = a^2 + D*b^2 in (N^2, N^2 + 2N]` (`b_rough >= 3`),
  any prime `g` dividing both `a` and `b` satisfies `g^2 | x`, `x / g^2 > 1` (by `#143` zero squares
  in open Legendre shells), and `x / g^2 >= b_rough + 1`, forcing:
      `g <= floor(sqrt((N^2 + 2N) / (b_rough + 1))) = b_safe_general(N, b_rough)`
  (which at `b_rough = floor(sqrt(N))` is IDENTICAL to Astra's `bSafe(N)`!).
  Hence ZERO `gcd`, ZERO prime factorization, and ZERO primes above `b_safe_general(N, b_rough)`
  are needed to compute:
    1. Exact primitive chart multiplicity `r(x)` (`full_cells_on_chart`),
    2. Exact `#024` `x2AbsorberAmp` indicator `1 < x2AbsorberAmp(x)` (`S > 1 or C > 1`),
    3. Exact `upperCredit(N, z, B_safe, x)` and `|lowerBand(z, x)|`,
    4. Exact `quadCappedScore(x)` with 0 pointwise composite overpayments!
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Set, Tuple

V365_DIR = Path(__file__).resolve().parent.parent / "OuroborosYTrimAssemblyLab_v365"
if str(V365_DIR) not in sys.path:
    sys.path.insert(0, str(V365_DIR))

from ouroboros_assembly_core import (  # noqa: E402
    chart_accept_fn,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    factor_exponents_from_tower,
    full_cells_on_chart,
    icbrt_nat,
    iroot_7_19,
    lower_upper_bands_z,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
    verify_ytrim_collision_decode,
    x2_absorber_rsc_from_exps,
)

LAB_DIR = Path(__file__).resolve().parent


def b_safe_general(n: int, b_rough: int) -> int:
    """Exact pure-`N` upper bound `floor(sqrt((N^2 + 2N) / (b_rough + 1)))` on ANY prime `g`
    with `g^2 | x` inside `(N^2, N^2 + 2N]` for `b_rough`-rough `x`. Equals Astra's `bSafe(N)`
    when `b_rough == isqrt(N)`!"""
    return math.isqrt((n * n + 2 * n) // (b_rough + 1))


def zero_factor_annulus_quad_score(
    n: int,
    b_rough: int,
    chart_name: str,
    bank: List[int],
    verify_ytrim: bool = False,
) -> Tuple[Dict[int, Dict[str, int]], Dict[str, int]]:
    """
    100% FACTORIZATION-FREE, ZERO-`gcd` PRODUCER:
      - Enumerates lattice points `(a, b)` in the thin annulus `N^2 < a^2 + D*b^2 <= N^2 + 2N`
        (`D = 1` for C5 with `a` odd, `b` even; `D = 3` for C3 with `a, b` opposite parity).
      - Uses ONLY `#016` quotient-window pulses for primes `p <= b_max` (`b_max = b_safe_general(N, b_rough)`):
          (1) screens out `b_rough`-smooth integers (`p <= b_rough`),
          (2) removes non-primitive pairs `(a, b)` where `g | a` and `g | b` AND marks `#024`
              square-absorber addresses `g^2 | x` for `b_rough < g <= b_max`,
          (3) computes `bankPart(z, x)`, `|lowerBand(z, x)|`, and `upperCredit(N, z, b_safe_sqrt, x)`
              strictly from primes `b_rough < p <= b_scan` (`b_scan = b_safe_general(N, isqrt(N))`).
      - ZERO calls to `gcd`, ZERO factorization, ZERO queries to any prime `> b_max`!
    """
    disc_d = 1 if chart_name == "C5" else 3
    lo = n * n + 1
    hi = n * n + 2 * n
    width = hi - lo + 1
    z = icbrt_nat(hi)
    b_sq_max = b_safe_general(n, b_rough)
    b_scan = b_safe_general(n, math.isqrt(n))
    if b_rough < 3:
        raise ValueError("b_rough must be >= 3 for parity & mod-3 exclusion")

    op_counts = {
        "eft_016_pulses": 0,
        "annulus_lattice_points": 0,
        "non_primitive_filtered": 0,
        "x2_absorber_024_hits": 0,
        "ytrim_collisions_checked": 0,
    }

    # Step 1: `#016` quotient-window screen for primes `p <= b_rough`
    excluded = bytearray(width)
    for p in bank:
        if p > b_rough:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            excluded[x - lo] = 1
            op_counts["eft_016_pulses"] += 1

    # Step 2: `#016` square-pulse scan `g^2 | x` for `b_rough < g <= b_sq_max`
    # Every shared prime factor `g` of `(a, b)` AND every `#024` `S > 1 or C > 1` factor MUST hit here!
    sq_owners: Dict[int, List[int]] = {}
    for g in bank:
        if g <= b_rough:
            continue
        if g > b_sq_max:
            break
        g2 = g * g
        k0 = (n * n) // g2 + 1
        k1 = hi // g2
        for k in range(k0, k1 + 1):
            x = g2 * k
            if excluded[x - lo]:
                continue
            op_counts["eft_016_pulses"] += 1
            op_counts["x2_absorber_024_hits"] += 1
            sq_owners.setdefault(x, []).append(g)

    # Step 3: Thin-annulus O(N) lattice scan `N^2 < a^2 + D*b^2 <= N^2 + 2N`
    # For C5 (D=1): `a > 0` odd, `b > 0` even -> unique positive ordered rep per primitive norm class!
    # For C3 (D=3): `a > 0, b > 0` opposite parity (`3 ∤ a` auto-enforced by `excluded`)!
    reps_by_x: Dict[int, List[Tuple[int, int]]] = {}
    b_lim = math.isqrt(hi // disc_d)
    b_start = 2 if disc_d == 1 else 1
    b_step = 2 if disc_d == 1 else 1
    for b in range(b_start, b_lim + 1, b_step):
        rem_lo = lo - disc_d * b * b
        rem_hi = hi - disc_d * b * b
        if rem_hi <= 0:
            break
        a_min = 1 if rem_lo <= 1 else math.isqrt(rem_lo - 1) + 1
        a_max = math.isqrt(rem_hi)
        # Enforce parity: for D=1 `a` is odd; for D=3 `a` has opposite parity to `b`
        want_parity = 1 if disc_d == 1 else ((b + 1) & 1)
        if (a_min & 1) != want_parity:
            a_min += 1
        for a in range(a_min, a_max + 1, 2):
            x = a * a + disc_d * b * b
            if x < lo or x > hi:
                continue
            if excluded[x - lo]:
                continue
            op_counts["annulus_lattice_points"] += 1
            # Primitivity check via `#016` pulse ONLY against `sq_owners.get(x)` (ZERO `gcd`!)
            is_prim = True
            owners = sq_owners.get(x)
            if owners:
                for g in owners:
                    if eft_pulse(g, a) == 1 and eft_pulse(g, b) == 1:
                        is_prim = False
                        op_counts["non_primitive_filtered"] += 1
                        break
            if is_prim:
                reps_by_x.setdefault(x, []).append((a, b))

    # Optional `yTrim` collision decoding verification on colliding primitive pairs
    if verify_ytrim:
        for x, pts in reps_by_x.items():
            if len(pts) >= 2:
                base_pt = pts[0]
                for other_pt in pts[1:]:
                    assert verify_ytrim_collision_decode(base_pt, other_pt, disc_d), (
                        f"yTrim decode failed at N={n} {chart_name} x={x}: {base_pt} vs {other_pt}"
                    )
                    op_counts["ytrim_collisions_checked"] += 1

    # Step 4: Restricted `#016`-pulse `lowerBand` (`b_rough < p <= z`) and `upperCredit` (`z < p <= b_scan`)
    # Track ONLY on active `reps_by_x` addresses!
    d_map: Dict[int, int] = {}
    l_cnt: Dict[int, int] = {}
    for p in bank:
        if p <= b_rough:
            continue
        if p > z:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            if x not in reps_by_x:
                continue
            op_counts["eft_016_pulses"] += 1
            l_cnt[x] = l_cnt.get(x, 0) + 1
            d_val = d_map.get(x, 1) * p
            q = k
            while q % p == 0:
                q //= p
                d_val *= p
            d_map[x] = d_val

    pair_sets: Dict[int, Set[int]] = {}
    for p in bank:
        if p <= z:
            continue
        if p > b_scan:
            break
        k0 = (n * n) // p + 1
        k1 = hi // p
        for k in range(k0, k1 + 1):
            x = p * k
            if x not in reps_by_x:
                continue
            d_val = d_map.get(x, 1)
            if d_val <= 1 or d_val > n:
                continue
            op_counts["eft_016_pulses"] += 1
            u = x // d_val
            if u % p == 0:
                q_part = u // p
                s = pair_sets.setdefault(x, set())
                if z < p <= n:
                    s.add(p)
                if z < q_part <= n:
                    s.add(q_part)

    # Assemble per-address zero-factorization records
    records: Dict[int, Dict[str, int]] = {}
    for x, pts in reps_by_x.items():
        r = len(pts)
        has_sq = 1 if (x in sq_owners) else 0
        d_val = d_map.get(x, 1)
        l_sz = l_cnt.get(x, 0)
        if d_val > n:
            uc = 1 if d_val < x else 0
        else:
            uc = len(pair_sets.get(x, ()))
        quad_term = r * (2 - r)
        sq_pen = 1 if (r == 1 and has_sq == 1) else 0
        loss = r * (r - 2) if r > 2 else 0
        credit = min(4 * l_sz * uc, loss)
        score_cap = quad_term - sq_pen + credit
        score_uncapped = quad_term + 4 * l_sz * uc  # EFT-OFF control: no `#024`, no cap
        records[x] = {
            "r": r,
            "has_sq": has_sq,
            "L": l_sz,
            "Uc": uc,
            "quad_term": quad_term,
            "sq_pen": sq_pen,
            "credit": credit,
            "score_cap": score_cap,
            "score_uncapped": score_uncapped,
        }
    return records, op_counts


def evaluate_shell_option_a(
    n: int,
    b_rough: int,
    chart_name: str,
    bank: List[int],
    verify_ytrim: bool = False,
) -> Dict[str, object]:
    """Compare zero-factorization annulus producer against independent full-factorization reference,
    enforcing pointwise composite <= 0, both zero-prime controls, and EFT-ON vs EFT-OFF ablation."""
    records, op_counts = zero_factor_annulus_quad_score(
        n, b_rough, chart_name, bank, verify_ytrim=verify_ytrim
    )

    # Independent reference via full tower factorization (strictly separate from producer!)
    towers = scan_shell_factor_towers(n, b_rough, bank)
    z = icbrt_nat(n * n + 2 * n)
    mismatches = 0
    pointwise_overpay_on = 0
    pointwise_overpay_off = 0
    primes_chart = 0
    sum_c1 = 0
    sum_c2 = 0
    sum_r2mr = 0
    sum_sq_pen = 0
    sum_credit = 0
    sum_score_phys = 0
    sum_score_deleted = 0
    sum_score_double_even = 0
    sum_score_off_phys = 0
    sum_score_off_deleted = 0
    sum_r_eq1 = 0
    sum_r_eq2 = 0
    sum_r_ge4 = 0

    ref_active: Set[int] = set()
    for x, (tw, cof) in towers.items():
        dp = exact_distinct_primes(tw, cof)
        r_ref = full_cells_on_chart(chart_name, dp)
        if r_ref == 0:
            continue
        ref_active.add(x)
        rec = records.get(x)
        if rec is None:
            mismatches += 1
            continue
        exps = factor_exponents_from_tower(tw, cof)
        _, s_amp, c_amp, _, _ = x2_absorber_rsc_from_exps(exps)
        has_sq_ref = 1 if (s_amp > 1 or c_amp > 1) else 0
        lo_band, hi_band = lower_upper_bands_z(tw, n, z)
        if rec["r"] != r_ref or rec["has_sq"] != has_sq_ref or rec["L"] != len(lo_band):
            mismatches += 1
        if b_rough == math.isqrt(n) and len(lo_band) > 0 and rec["Uc"] != len(hi_band):
            mismatches += 1

        om = exact_omega_mult(tw, cof)
        is_prime = (om == 1)
        if is_prime:
            primes_chart += 1
        else:
            if rec["score_cap"] > 0:
                pointwise_overpay_on += 1
            if rec["score_uncapped"] > 0:
                pointwise_overpay_off += 1

        r = rec["r"]
        sum_c1 += r
        sum_c2 += r * (r - 1) // 2
        sum_r2mr += rec["quad_term"]
        sum_sq_pen += rec["sq_pen"]
        sum_credit += rec["credit"]
        sum_score_phys += rec["score_cap"]
        sum_score_off_phys += rec["score_uncapped"]
        if not is_prime:
            sum_score_deleted += rec["score_cap"]
            sum_score_off_deleted += rec["score_uncapped"]
        if om % 2 == 0:
            sum_score_double_even += 2 * rec["score_cap"]
        if r == 1:
            sum_r_eq1 += 1
        elif r == 2:
            sum_r_eq2 += 1
        else:
            sum_r_ge4 += 1

    # Also check no spurious addresses in zero-factorization producer
    extra = set(records.keys()) - ref_active
    mismatches += len(extra)
    assert sum_r2mr == sum_c1 - 2 * sum_c2, "Algebraic identity sum r(2-r) == C1 - 2*C2 violated!"

    return {
        "N": n,
        "b_rough": b_rough,
        "chart": chart_name,
        "b_safe_gen": b_safe_general(n, b_rough),
        "b_safe_sqrt": b_safe_general(n, math.isqrt(n)),
        "exact_match": (mismatches == 0),
        "mismatches": mismatches,
        "primes_chart": primes_chart,
        "C1_lattice_pts": sum_c1,
        "C2_ytrim_collisions": sum_c2,
        "C1_minus_2C2": sum_r2mr,
        "C2_over_C1": round(sum_c2 / sum_c1, 6) if sum_c1 > 0 else 0.0,
        "r_eq1_count": sum_r_eq1,
        "r_eq2_count": sum_r_eq2,
        "r_ge4_count": sum_r_ge4,
        "sq_pen_024": sum_sq_pen,
        "credit_bSafe": sum_credit,
        "score_cap_phys": sum_score_phys,
        "score_cap_deleted": sum_score_deleted,
        "score_cap_double_even": sum_score_double_even,
        "pointwise_overpay_on": pointwise_overpay_on,
        "eft_off_uncapped_phys": sum_score_off_phys,
        "eft_off_uncapped_deleted": sum_score_off_deleted,
        "pointwise_overpay_off": pointwise_overpay_off,
        "op_counts": op_counts,
    }


def main() -> None:
    t0 = time.perf_counter()
    max_n = 100_000
    bank = recursive_prime_wave_bank(max_n)

    # 1. Dense small-shell verification: N = 30..250 across ALL THREE cutoffs on C5 and C3
    dense_total_runs = 0
    dense_mismatches = 0
    dense_overpay_on = 0
    dense_overpay_off = 0
    dense_c1_2c2_neg_sqrt = 0
    dense_deleted_pos_on = 0
    dense_double_even_pos_on = 0
    dense_witnesses: Dict[str, Dict[str, object]] = {}
    agg_ops = {
        "eft_016_pulses": 0,
        "annulus_lattice_points": 0,
        "non_primitive_filtered": 0,
        "x2_absorber_024_hits": 0,
        "ytrim_collisions_checked": 0,
    }

    for n in range(30, 251):
        cutoffs = [
            ("cbrt", max(3, icbrt_nat(n))),
            ("7_19", max(3, iroot_7_19(n))),
            ("sqrt", math.isqrt(n)),
        ]
        for tag, b in cutoffs:
            for ch in ("C5", "C3"):
                res = evaluate_shell_option_a(n, b, ch, bank, verify_ytrim=(n in (40, 46, 55, 100, 200)))
                dense_total_runs += 1
                dense_mismatches += res["mismatches"]
                dense_overpay_on += res["pointwise_overpay_on"]
                dense_overpay_off += res["pointwise_overpay_off"]
                if tag == "sqrt" and res["C1_minus_2C2"] <= 0:
                    dense_c1_2c2_neg_sqrt += 1
                if res["score_cap_deleted"] > 0:
                    dense_deleted_pos_on += 1
                if res["score_cap_double_even"] > 0:
                    dense_double_even_pos_on += 1
                for k, v in res["op_counts"].items():
                    agg_ops[k] += v
                if n in (40, 46, 55) and tag == "cbrt" and ch == "C5":
                    dense_witnesses[f"N={n}_{tag}_{ch}"] = res

    # 2. Landmark scale ladder (incl. Astra's N = 12,766 witness + 30,030 + 100,000)
    landmarks: List[Dict[str, object]] = []
    for n in (1_000, 12_766, 30_030, 100_000):
        for tag, b in (("cbrt", icbrt_nat(n)), ("7_19", iroot_7_19(n)), ("sqrt", math.isqrt(n))):
            for ch in ("C5", "C3"):
                res = evaluate_shell_option_a(n, b, ch, bank, verify_ytrim=(n <= 12_766))
                res["cutoff_tag"] = tag
                landmarks.append(res)
                for k, v in res["op_counts"].items():
                    agg_ops[k] += v

    elapsed = round(time.perf_counter() - t0, 3)

    # Hard assertions verifying zero-factorization identity & Astra's 5-point checklist
    assert dense_mismatches == 0, f"Dense zero-factorization mismatches: {dense_mismatches}"
    assert dense_overpay_on == 0, f"Pointwise composite overpayments (EFT-ON): {dense_overpay_on}"
    assert dense_deleted_pos_on == 0 and dense_double_even_pos_on == 0
    for lm in landmarks:
        assert lm["exact_match"], f"Landmark mismatch: {lm['N']} {lm['chart']} {lm['cutoff_tag']}"
        assert lm["pointwise_overpay_on"] == 0, f"Landmark overpay: {lm}"
        assert lm["score_cap_deleted"] <= 0 and lm["score_cap_double_even"] <= 0
        if lm["cutoff_tag"] == "sqrt":
            assert lm["score_cap_phys"] == lm["primes_chart"], f"Exact sqrt prime recovery failed at {lm['N']}"

    receipt = {
        "probe": "Option_A_NeonPath1_ZeroFactor_LatticeAnnulus_r_and_yTrim",
        "all_checks_ok": True,
        "elapsed_sec": elapsed,
        "dense_N30_250": {
            "total_runs": dense_total_runs,
            "zero_factor_exact_mismatches": dense_mismatches,
            "pointwise_composite_overpay_EFT_ON": dense_overpay_on,
            "pointwise_composite_overpay_EFT_OFF_uncapped": dense_overpay_off,
            "deleted_control_false_pos": dense_deleted_pos_on,
            "double_even_control_false_pos": dense_double_even_pos_on,
            "raw_C1_minus_2C2_nonpos_at_sqrt": dense_c1_2c2_neg_sqrt,
        },
        "witness_locks": {
            k: {
                "exact_match": v["exact_match"],
                "pointwise_overpay_on": v["pointwise_overpay_on"],
                "pointwise_overpay_off": v["pointwise_overpay_off"],
                "score_cap_phys": v["score_cap_phys"],
                "primes_chart": v["primes_chart"],
            }
            for k, v in dense_witnesses.items()
        },
        "landmarks": [
            {
                "N": lm["N"],
                "tag": lm["cutoff_tag"],
                "chart": lm["chart"],
                "b_rough": lm["b_rough"],
                "b_safe_gen": lm["b_safe_gen"],
                "exact_match": lm["exact_match"],
                "primes": lm["primes_chart"],
                "C1": lm["C1_lattice_pts"],
                "C2": lm["C2_ytrim_collisions"],
                "C2_over_C1": lm["C2_over_C1"],
                "C1_minus_2C2": lm["C1_minus_2C2"],
                "sq_pen": lm["sq_pen_024"],
                "credit": lm["credit_bSafe"],
                "score_cap": lm["score_cap_phys"],
                "deleted": lm["score_cap_deleted"],
                "double_even": lm["score_cap_double_even"],
                "overpay_on": lm["pointwise_overpay_on"],
                "overpay_off": lm["pointwise_overpay_off"],
                "r_split": [lm["r_eq1_count"], lm["r_eq2_count"], lm["r_ge4_count"]],
            }
            for lm in landmarks
        ],
        "native_operator_receipts": agg_ops,
        "eft_on_vs_eft_off_summary": {
            "eft_on_dense_overpays": dense_overpay_on,
            "eft_off_dense_overpays": dense_overpay_off,
            "eft_on_strictly_beats_eft_off": dense_overpay_on < dense_overpay_off,
        },
    }

    out = LAB_DIR / "probe_a_receipt.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PROBE A COMPLETE ({elapsed}s) ===")
    print(f"Dense 30..250 ({dense_total_runs} runs): exact_mismatches={dense_mismatches}, "
          f"EFT-ON overpays={dense_overpay_on}, EFT-OFF overpays={dense_overpay_off}, "
          f"raw (C1-2C2)<=0 at sqrt={dense_c1_2c2_neg_sqrt}/442")
    print("\n--- Landmark Lattice-Annulus Geometry (C1 - 2*C2 vs quadCappedScore vs Primes) ---")
    print(f"{'N':>7} {'cut':>5} {'ch':>3} | {'primes':>6} {'C1':>7} {'C2':>6} {'C2/C1':>7} | {'C1-2C2':>8} {'sqPen':>5} {'credit':>6} | {'capScore':>8} {'del':>6} {'offOv':>5}")
    for lm in receipt["landmarks"]:
        print(
            f"{lm['N']:7d} {lm['tag']:>5} {lm['chart']:>3} | "
            f"{lm['primes']:6d} {lm['C1']:7d} {lm['C2']:6d} {lm['C2_over_C1']:7.4f} | "
            f"{lm['C1_minus_2C2']:8d} {lm['sq_pen']:5d} {lm['credit']:6d} | "
            f"{lm['score_cap']:8d} {lm['deleted']:6d} {lm['overpay_off']:5d}"
        )


if __name__ == "__main__":
    main()
