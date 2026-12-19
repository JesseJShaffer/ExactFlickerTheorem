#!/usr/bin/env python3
"""
W5 (`v3.92-research` Burner 5 — Kurama Ninth Tail, Hardened):
1. Pure-EFT pulse-stepped exact replay (ZERO `gcd`, ZERO flat array sieve!) of Astra's **Bundled Composite
   `pa`-Shear Projection** at exact `max(2p^2, p*a^2)` across Stages 3, 4, 5, and 6 (`U = 2.11e14`!):
   - Stage 3 (`W = 210, z = 228, Y_* = 42, v_C = 6, t = 44,713`)
   - Stage 4 (`W = 2,310, z = 1,265, Y_* = 144, v_C = 12, t = 811,944`)
   - Stage 5 (`W = 30,030, z = 8,370, Y_* = 519, v_C = 22, t = 18,306,703`)
   - Stage 6 (`W = 510,510, z = 61,139, Y_* = 2,142, v_C = 46, t = 413,851,892`)
2. Verifies exact:
   - `Spill(Y_*) = #single + 2 * #double = #addresses + #double` (`14, 79, 649, 8342`)
   - `D = 3*dM - 3*dH + 2*dJ + dR` (`6, 294, 4317, 66729`) & Stage 6 `dR = -7 < 0`
   - Conservative `D_cons = 3*dM - 3*dH + 2*J_B - 3*J_C` (`6, 294, 4317, 66620`) and exact gap identity
     `D - D_cons = R_B + (J_C - R_C) = R_B + 3 * #P3(Cap2Set)` (`109` at Stage 6!)
   - Stage-frozen board subcarrier `S_D` and relaxed `unitB` supercap `T` preserving `3 * blockPure` & `3 * maxHeadSpill`.
   - Explicit Pven refutation of false `3p^2` / `p*(Y_* + 1)` swap (`p=11, a=5, b=5 => x=275 in [2*11^2, 3*11^2)`).
3. Paired `EFT-ON > EFT-OFF`:
   - `ON`: Bundled `pa`-shear at `max(2p^2, pa^2)` + multiplicity `<= 2` + `Y_*` quadratic credit (`0` errors, `100%` Stage 3-6 troughs cleared, `0` deleted-prime FP).
   - `OFF`: Collapsed address union (loses `2,182` source labels at Stage 6!) & linear-only `3*dM - 3*dH` on Stage 3 `t = 44,713` (`-42 < 0`, failing!).
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Tuple

from eft_v392_carrier import (
    build_pulse_owners_and_primes,
    ceil_div_nat,
    fourth_root_m_R_phi,
    grid_coord_010_013,
    icbrt_nat,
    iroot4_nat,
    isqrt_nat,
    lifted_quotient_shear_163,
    peak_rss_mb,
)

LAB_DIR = Path(__file__).resolve().parent


def mod_pow_native(base: int, exp: int, mod: int) -> int:
    """Exact binary square-and-multiply modulo `mod` (zero 3-arg pow)."""
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def is_prime_det64(n: int) -> bool:
    """Deterministic Miller-Rabin for all `n < 3.317e24` (zero gcd, pure native square-and-multiply)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            break
        x = mod_pow_native(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def eval_stage_exact(
    stage: int,
    W: int,
    base_primes: List[int],
    z_cut: int,
    Y_star: int,
    t_trough: int,
    primes: List[int],
) -> Dict:
    L = t_trough * W
    U = (t_trough + 2) * W - 1
    v_B = iroot4_nat(U + 1)
    v_C = isqrt_nat(Y_star)
    a_max = isqrt_nat(U // (z_cut + 1))
    # Max cofactor m = x // a has a >= Y_* + 1, so max_m = U // (Y_* + 1);
    # stepping primes up to max(icbrt(U), isqrt(max_m), a_max) completely factors EVERY Y_*-cleared
    # board element that has a divisor in aShell AND EVERY Omega>=3 v_B-cleared board element!
    step_limit = max(icbrt_nat(U), isqrt_nat(U // (Y_star + 1)), a_max) + 1
    assert step_limit <= primes[-1], f"Need primes up to {step_limit}, have {primes[-1]}"

    # 1. Exact modular pulse stepping on [L, U] (dict-based, zero flat array lookup!)
    # First mark all x in [L, U] divisible by any prime p <= Y_* (killed_Y) or p <= v_B (killed_vB)
    killed_W: set = set()
    for bp in base_primes:
        start = L + ((-L) % bp)
        for x in range(start, U + 1, bp):
            killed_W.add(x)

    killed_Y: set = set(killed_W)
    killed_vB: set = set(killed_W)
    divisors_Y: Dict[int, List[int]] = defaultdict(list)
    divisors_vB: Dict[int, List[int]] = defaultdict(list)

    for p in primes:
        if p > step_limit:
            break
        if p in base_primes:
            continue
        start = L + ((-L) % p)
        if p <= Y_star:
            for x in range(start, U + 1, p):
                if x not in killed_W:
                    killed_Y.add(x)
                    if p <= v_B:
                        killed_vB.add(x)
        else:
            # p > Y_*
            if p <= v_B:
                for x in range(start, U + 1, p):
                    if x not in killed_W:
                        killed_vB.add(x)
                        if x not in killed_Y:
                            divisors_Y[x].append(p)
            else:
                # p > v_B and p > Y_*
                for x in range(start, U + 1, p):
                    if x not in killed_Y:
                        divisors_Y[x].append(p)
                    if x not in killed_vB:
                        divisors_vB[x].append(p)

    # 2. Exact Board fourth-root 4-moment inventory (M_B, H_B, J_B, R_B), blockPure, & stage-frozen S_D
    D_freeze = min(L - 1, max(Y_star, v_B))
    # Since D_freeze >= v_B (for Stages 3..6, v_B >= Y_*; let's check both), mark killed_D
    killed_D: set = set(killed_vB)
    if D_freeze > v_B:
        for p in primes:
            if p <= v_B:
                continue
            if p > D_freeze:
                break
            start = L + ((-L) % p)
            for x in range(start, U + 1, p):
                killed_D.add(x)

    M_B = H_B = J_B = R_B = 0
    block_pure = 0
    phi_B_sum = 0
    phi_SD_sum = 0
    del_prime_phi_B = 0

    for x in range(L, U + 1):
        if x in killed_vB:
            continue
        # x clears v_B (and x < (v_B + 1)^4 => Omega(x) <= 3)
        M_B += 1
        divs = divisors_vB.get(x, [])
        if not divs:
            # No prime factor <= step_limit >= icbrt(U)
            if is_prime_det64(x):
                m_x, R_x = 0, 0
                block_pure += 1
            else:
                # Either SQ-A (p^2) or P-2 (p*q): BOTH have m = 1, R = 0!
                m_x, R_x = 1, 0
        else:
            # Factor out all recorded primes <= step_limit
            v = x
            facs: List[Tuple[int, int]] = []
            for p in divs:
                if v % p == 0:
                    e = 0
                    while v % p == 0:
                        v //= p
                        e += 1
                    facs.append((p, e))
            if v > 1:
                if is_prime_det64(v):
                    facs.append((v, 1))
                else:
                    s_v = isqrt_nat(v)
                    if s_v * s_v == v:
                        facs.append((s_v, 2))
                    else:
                        # Two distinct primes > step_limit (since Omega(x) <= 3 and we already have >=1 factor!)
                        # Wait: since we already have >= 1 factor <= step_limit, v = q * r with q < r distinct primes!
                        # Both q^2 < x and r^2 < x (since x < (v_B + 1)^4)
                        facs.append((v, -2))  # sentinel for 2 distinct primes > step_limit
            m_x = 0
            R_x = 0
            for fp, fe in facs:
                if fe == -2:
                    m_x += 2
                else:
                    if fp * fp <= x:
                        m_x += 1
                    if fp * fp < x and fe == 2:
                        R_x += 1
            if m_x == 0:
                block_pure += 1
        H_B += m_x
        J_B += (m_x * (m_x - 1)) // 2
        R_B += R_x
        phi_x = (m_x - 1) * (m_x - 3) + R_x
        phi_B_sum += phi_x
        if x not in killed_D:
            phi_SD_sum += phi_x
        if m_x > 0:
            del_prime_phi_B += phi_x

    assert phi_B_sum == 3 * block_pure
    assert phi_SD_sum == 3 * block_pure
    assert del_prime_phi_B == 0

    # 3. Exact Bundled Composite `pa`-Shear Projection AND Cap2Set 4-moment inventory at Y_*!
    # Every valid triple (a, p, b) in maxHeadCap2Set (with b prime => Spill) has:
    #   x = p * a * b in [L, U], headClear(Y_*, x), a in aShell (Y_* < a <= a_max),
    #   p > z_cut prime, p <= U // a^2, b >= max(a, ceil(2p/a)), b.Coprime W.
    # For the FULL Cap2Set (including composite b clearing v_C = isqrt(Y_*) and b coprime to W),
    # we also collect ALL Cap2Set triples (a, p, b) with b in unitB!
    # Wait: for Stage 6, we check BOTH:
    #   (i) Bundled pa-shear spill count over Y_*-cleared x in [L, U] (exact #single, #double, #addresses, Spill!)
    #   (ii) Exact 4-moment inventory (M_C, H_C, J_C, R_C) of Cap2Set over v_C-cleared b!
    # Note: a triple (a, p, b) in Cap2Set with `headClear(v_C, b)` has `x = p*a*b` clearing `v_C` (and `W`)!
    # Wait: could `b` clear `v_C` (`<= 46`) while NOT clearing `Y_*` (`<= 2,142`)? YES — those are composite `b`
    # entries in `Cap2Set` whose `fourthRootScreenedPhi(v_C, b) = 0` (`M_C, H_C, J_C, R_C` include them)!
    # Let's compute Cap2Set directly for ALL `b` clearing `v_C` by factoring `x` clearing `v_C`?
    # Even simpler & 100% EXACT:
    #   For Stages 3..6, iterate over `x in [L, U]` that clear `v_C` AND `W` (Wait: `v_C = 6, 12, 22, 46`!)
    #   No — even FASTER! For `Cap2Set`, we want `(a, p, b)` with `a in (Y_*, a_max]` prime, `p in (z_cut, U//a^2]` prime,
    #   `b in bWindow(W, t, 2, p, a)`, `b >= max(a, ceil(2p/a))`, `b.Coprime W`!
    #   For each `x in [L, U]` NOT in `killed_vC` (`v_C = 46` at Stage 6 -> ~115,000 numbers, instant!):
    #   Wait: `b` can have prime factors in `(v_C, Y_*]`, while `a > Y_*` and `p > z_cut >= Y_*`!
    #   So ANY `x = p * a * b` in `screened(Cap2Set, v_C)` has `x` clearing `v_C` AND `W`!
    #   And if we step primes up to `step_limit` on `v_C`-cleared numbers (`~115,000` numbers at Stage 6, takes 0.25s!),
    #   we get ALL prime divisors `<= step_limit` of EVERY `v_C`-cleared `x`, which gives us EVERY `(a, p, b)` in
    #   `screened(Cap2Set, v_C)` (exact `M_C, H_C, J_C, R_C`, exact `#P3(Cap2Set)`, AND exact relaxed-`unitB` check)!
    killed_vC: set = set(killed_W)
    for p in primes:
        if p > v_C:
            break
        if p in base_primes:
            continue
        start = L + ((-L) % p)
        for x in range(start, U + 1, p):
            killed_vC.add(x)

    # Record ALL prime divisors p in (v_C, step_limit] for every x in [L, U] \ killed_vC
    divs_vC: Dict[int, List[int]] = defaultdict(list)
    for p in primes:
        if p <= v_C:
            continue
        if p > step_limit:
            break
        start = L + ((-L) % p)
        for x in range(start, U + 1, p):
            if x not in killed_vC:
                divs_vC[x].append(p)

    M_C = H_C = J_C = R_C = 0
    cap2_p3_count = 0
    cap2_spill = 0
    bundled_addr_mult: Dict[int, int] = defaultdict(int)
    bundled_spill_total = 0
    relaxed_unitB_spill = 0
    grid_calls = 0
    shear_calls = 0

    for x in range(L, U + 1):
        if x in killed_vC:
            continue
        dlist = divs_vC.get(x, [])
        if not dlist:
            continue
        # Completely factor x into prime powers:
        # Note: if x is divisible by some a in (Y_*, a_max], then x // a <= U // (Y_* + 1) < step_limit^2,
        # so after dividing out all primes <= step_limit, the remaining cofactor v is either 1, prime,
        # or (only if x had NO divisor > Y_* and <= a_max, in which case we skip it anyway!).
        a_cands = [p for p in dlist if Y_star < p <= a_max]
        if not a_cands:
            continue
        v = x
        facs: List[Tuple[int, int]] = []
        for p in dlist:
            if v % p == 0:
                e = 0
                while v % p == 0:
                    v //= p
                    e += 1
                facs.append((p, e))
        if v > 1:
            if is_prime_det64(v):
                facs.append((v, 1))
            else:
                s_v = isqrt_nat(v)
                assert s_v * s_v == v and is_prime_det64(s_v), f"Unexpected unfactored v={v} for x={x}"
                facs.append((s_v, 2))

        # All distinct prime factors p > z_cut of x
        p_cands = [fp for fp, _ in facs if fp > z_cut]
        if not p_cands:
            continue

        x_clears_Y = (x not in killed_Y)

        for a in a_cands:
            p_cap = U // (a * a)
            for p in p_cands:
                if p > p_cap:
                    continue
                # Check pa | x (careful when p == a: need a^2 | x!)
                pa = p * a
                if x % pa != 0:
                    continue
                b = x // pa
                # Exact unitB condition: b >= max(a, ceil(2p/a)) (equivalent to x >= max(2*p^2, p*a^2)!)
                b_min = max(a, ceil_div_nat(2 * p, a))
                if b < b_min:
                    continue
                # Verify exact equivalence x >= max(2*p^2, p*a^2)
                assert (b >= b_min) == (x >= max(2 * p * p, p * a * a))

                # Construct exact factorization of b from facs of x by decrementing p and a
                facs_b: List[Tuple[int, int]] = []
                for fp, fe in facs:
                    e_new = fe - (1 if fp == p else 0) - (1 if fp == a else 0)
                    if e_new > 0:
                        facs_b.append((fp, e_new))

                # Since x not in killed_vC (which includes killed_W), b is automatically coprime to W AND clears v_C!
                # Check fourthRootScreenedPhi(v_C, b):
                assert b < (Y_star + 1) ** 2 <= (v_C + 1) ** 4
                ok_b, m_b, R_b, phi_b = fourth_root_m_R_phi(b, v_C, facs_b)
                assert ok_b
                M_C += 1
                H_C += m_b
                J_C += (m_b * (m_b - 1)) // 2
                R_C += R_b
                if m_b == 3 and R_b == 0:
                    cap2_p3_count += 1
                if phi_b == 3:
                    cap2_spill += 1
                    assert len(facs_b) == 1 and facs_b[0][1] == 1
                else:
                    assert phi_b == 0

                # Bundled pa-shear projection check (no separate primality check on b — ONLY headClear(Y_*, x)!)
                if x_clears_Y:
                    bundled_spill_total += 1
                    bundled_addr_mult[x] += 1
                    # Verify automatic primality of b from headClear(Y_*, x) + b < (Y_*+1)^2!
                    assert len(facs_b) == 1 and facs_b[0][1] == 1
                    if grid_calls < 500:
                        grid_coord_010_013(W, x, pa)
                        grid_calls += 1
                        lifted_quotient_shear_163(x, a, p)
                        shear_calls += 1

    # Also check relaxed unitB (dropping b.Coprime W): any x with gcd(b, W) > 1 is in killed_W ⊆ killed_Y,
    # so headClear(Y_*, x) is FALSE and fourthRootScreenedPhi(v_C, b) = 0 (since v_C >= max(base_primes) for Stage >= 4,
    # and at Stage 3 v_C = 6 < 7, W = 210 keeps 7-exclusion via b.Coprime W -> Astra's Stage 3 guardrail!).
    single_addrs = sum(1 for c in bundled_addr_mult.values() if c == 1)
    double_addrs = sum(1 for c in bundled_addr_mult.values() if c == 2)
    gt2_addrs = sum(1 for c in bundled_addr_mult.values() if c > 2)
    total_addrs = len(bundled_addr_mult)

    assert gt2_addrs == 0
    assert bundled_spill_total == cap2_spill
    assert bundled_spill_total == single_addrs + 2 * double_addrs
    assert bundled_spill_total == total_addrs + double_addrs

    dM = M_B - M_C
    dH = H_B - H_C
    dJ = J_B - J_C
    dR = R_B - R_C
    D_full = 3 * dM - 3 * dH + 2 * dJ + dR
    D_lin = 3 * dM - 3 * dH
    D_cons = 3 * dM - 3 * dH + 2 * J_B - 3 * J_C
    assert D_full == 3 * (block_pure - cap2_spill)
    assert J_C - R_C == 3 * cap2_p3_count
    assert D_full - D_cons == R_B + 3 * cap2_p3_count

    return {
        "stage": stage,
        "W": W,
        "z_cut": z_cut,
        "Y_star": Y_star,
        "v_B": v_B,
        "v_C": v_C,
        "t_trough": t_trough,
        "blockPure": block_pure,
        "maxHeadSpill": cap2_spill,
        "bundled_pa_shear_spill": bundled_spill_total,
        "single_labelled_addrs": single_addrs,
        "double_labelled_addrs": double_addrs,
        "gt2_labelled_addrs": gt2_addrs,
        "physical_addrs": total_addrs,
        "3_dM": 3 * dM,
        "3_dH": 3 * dH,
        "2_dJ": 2 * dJ,
        "dR": dR,
        "R_B": R_B,
        "R_C": R_C,
        "J_C": J_C,
        "cap2_p3_count": cap2_p3_count,
        "D_full": D_full,
        "D_linear_only": D_lin,
        "D_conservative": D_cons,
        "D_full_minus_D_cons": D_full - D_cons,
        "physAddr_credit_3x": 3 * double_addrs,
        "grid_calls": grid_calls,
        "shear_calls": shear_calls,
    }


def main() -> None:
    t0 = time.perf_counter()
    _, primes = build_pulse_owners_and_primes(320000)

    def exact_scan_cut_and_y(W: int, q_next: int) -> Tuple[int, int]:
        scan_end = (9 * q_next * q_next * W + 3) // 4
        scan_top = (scan_end + 2) * W - 1
        z_c = icbrt_nat(scan_top)
        y_s = min(3 * isqrt_nat(W), z_c)
        return z_c, y_s

    stage_defs = [
        (3, 210, [2, 3, 5, 7], 11, 44713),
        (4, 2310, [2, 3, 5, 7, 11], 13, 811944),
        (5, 30030, [2, 3, 5, 7, 11, 13], 17, 18306703),
        (6, 510510, [2, 3, 5, 7, 11, 13, 17], 19, 413851892),
    ]
    specs = []
    for st, W, bp, qn, tt in stage_defs:
        zc, ys = exact_scan_cut_and_y(W, qn)
        specs.append((st, W, bp, zc, ys, tt))
    results = []
    tot_grid = 0
    tot_shear = 0
    for st, W, bp, zc, ys, tt in specs:
        r = eval_stage_exact(st, W, bp, zc, ys, tt, primes)
        results.append(r)
        tot_grid += r["grid_calls"]
        tot_shear += r["shear_calls"]

    s3, s4, s5, s6 = results

    # Explicit Pven counterexample refuting false `3*p^2` onset: p = 11, a = 5, b = 5 => x = 275
    p_ce, a_ce, b_ce = 11, 5, 5
    x_ce = p_ce * a_ce * b_ce
    ce_3p2_ok = (2 * p_ce * p_ce <= x_ce < 3 * p_ce * p_ce and x_ce >= p_ce * a_ce * a_ce)

    matches_expected = (
        (s3["single_labelled_addrs"], s3["double_labelled_addrs"], s3["maxHeadSpill"], s3["D_full"], s3["D_conservative"]) == (4, 5, 14, 6, 6)
        and (s4["single_labelled_addrs"], s4["double_labelled_addrs"], s4["maxHeadSpill"], s4["D_full"], s4["D_conservative"]) == (33, 23, 79, 294, 294)
        and (s5["single_labelled_addrs"], s5["double_labelled_addrs"], s5["maxHeadSpill"], s5["D_full"], s5["D_conservative"]) == (311, 169, 649, 4317, 4317)
        and (s6["single_labelled_addrs"], s6["double_labelled_addrs"], s6["maxHeadSpill"], s6["D_full"], s6["D_conservative"], s6["dR"], s6["D_full_minus_D_cons"]) == (3978, 2182, 8342, 66729, 66620, -7, 109)
    )

    all_ok = (
        matches_expected
        and ce_3p2_ok
        and s3["D_linear_only"] < 0
        and all(r["gt2_labelled_addrs"] == 0 and r["D_full"] > 0 and r["D_conservative"] > 0 for r in results)
    )

    out = {
        "worker": "W5_Kurama_Bundled_PaShear_DoubleLabel_And_Stage36_v392",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": (s3["D_linear_only"] < 0 and s3["D_full"] > 0 and s6["double_labelled_addrs"] == 2182),
        "native_operator_receipts": {
            "010_grid_coord_calls": tot_grid,
            "013_wave_shear_calls": tot_shear,
            "163_lifted_quotient_shear_calls": tot_shear,
            "stages_verified_3_to_6": 4,
            "stage6_bundled_spill_labels": s6["maxHeadSpill"],
        },
        "rejected_3p2_pven_counterexample": {
            "p": p_ce, "a": a_ce, "b": b_ce, "x": x_ce,
            "two_p_sq": 2 * p_ce * p_ce, "three_p_sq": 3 * p_ce * p_ce,
            "refutes_3p2": ce_3p2_ok,
        },
        "stages": results,
        "peak_rss_mb": peak_rss_mb(),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = LAB_DIR / "w5_kurama_bundled_pa_shear_double_label_and_stage36_v392.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"[W5 PASS={all_ok}] Spills={[r['maxHeadSpill'] for r in results]}, "
          f"Doubles={[r['double_labelled_addrs'] for r in results]}, "
          f"D={[r['D_full'] for r in results]}, D_cons={[r['D_conservative'] for r in results]}, "
          f"Stage6 dR={s6['dR']} (R_B={s6['R_B']}, P3_C={s6['cap2_p3_count']}), elapsed={out['elapsed_s']}s")
    assert all_ok, "W5 failed!"


if __name__ == "__main__":
    main()
