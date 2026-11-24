#!/usr/bin/env python3
"""
NSC-15: Verification of the Universal 4*B^(2/3) Wide-Band Guarded Fourth-Root
Bipartite Zero-Slack Theorem + 3D Cubic Shell Exact Zero-Slack (All C >= 1!)
+ Fine-Cell (64 & 128 Tile) Stage 1 -> Stage 2 Gap-Placement Pincer (Q_M, C_M, F_3)
on Real Pruned MUR Bitmaps (W--, W-+, W++).

Pure Python stdlib. Strictly isolated in Antigravity_Newtons_Shadow_Clock/.
"""

import bisect
import json
import math
import time
from array import array
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

OUT_JSON = Path(__file__).resolve().parent / "nsc15_results.json"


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


def verify_wide_band_zero_slack():
    """
    Test the Universal Wide-Band Guarded Fourth-Root Bipartite Zero-Slack Theorem:
      For ANY c >= 2, set B_max = (c + 1)^3 - 1, A_lo = (c - 1)*c^2 + 1 (width 4*c^2 + 3*c ~ 4*B^(2/3)!),
      and z = floor(B_max^(1/4)) (so B_max < (z+1)^4).
      Using PROPER-SQUARE-ONSET GUARDED divisors (p^2 <= n):
        M_bip^guard(n) = 1 - |D_A^guard(n)| - |D_B^guard(n)| + |D_A^guard(n)| * |D_B^guard(n)|
      MUST equal 1_prime(n) IDENTICALLY at EVERY SINGLE z-rough integer n in [A_lo, B_max]!
    Also test EVERY 3D Cubic Shell (C^3, (C+1)^3) for ALL C = 1..150 (including C=1!) — ZERO slack!
    """
    t0 = time.time()
    max_B = 151**3  # 3,442,951
    is_p = sieve_bytes(max_B)
    primes = [i for i in range(2, math.isqrt(max_B) + 2) if is_p[i]]

    # 1. Exhaustive verification of 4*c^2 + 3*c wide bands for c = 2..150!
    wide_checked = 0
    wide_mismatches = 0
    total_rough_sites = 0
    total_primes_verified = 0
    for c in range(2, 151):
        B_max = (c + 1) ** 3 - 1
        A_lo = (c - 1) * c * c + 1
        z = int(round(B_max ** 0.25))
        while (z + 1) ** 4 <= B_max:
            z += 1
        while z ** 4 > B_max:
            z -= 1
        assert B_max < (z + 1) ** 4
        sq_B = math.isqrt(B_max)
        width = B_max - A_lo + 1
        # Mark T_z, D_A^guard, D_B^guard on [A_lo..B_max]
        avail = bytearray(b"\x01") * width
        dA = bytearray(width)
        dB = bytearray(width)
        for p in primes:
            if p > sq_B:
                break
            onset = p * p
            first = ((max(A_lo, onset) + p - 1) // p) * p
            if first > B_max:
                continue
            if p <= z:
                for n in range(first, B_max + 1, p):
                    avail[n - A_lo] = 0
            elif p <= c:
                for n in range(first, B_max + 1, p):
                    dA[n - A_lo] += 1
            else:
                for n in range(first, B_max + 1, p):
                    dB[n - A_lo] += 1
        # Also screen prime seeds p <= z that might sit in [A_lo, B_max] (only for tiny c=2 where n=2,3)
        # Note: if n <= z is prime, p^2 > n so avail[n-A_lo]=1, dA=dB=0 => val = 1 == is_p[n]!
        # Wait: what if n = 1? For c >= 2, A_lo = (c-1)*c^2 + 1 >= 5 >= 2!
        for i in range(width):
            if avail[i]:
                total_rough_sites += 1
                a_cnt = dA[i]
                b_cnt = dB[i]
                val = 1 - a_cnt - b_cnt + a_cnt * b_cnt
                pr = is_p[A_lo + i]
                total_primes_verified += pr
                if val != pr:
                    wide_mismatches += 1
        wide_checked += 1

    # 2. Check C = 1 3D cubic shell explicitly (C^3+1 .. (C+1)^3-1 = [2..7]) with guarded divisors!
    c1_mismatches = 0
    for n in range(2, 8):
        # z = 1, c = 1, sq_B = 2: A_mid = empty, B_hi = {2}; guarded: 2^2 = 4 <= n!
        dA_n = 0
        dB_n = 1 if (n % 2 == 0 and 4 <= n) else 0
        val = 1 - dA_n - dB_n + dA_n * dB_n
        if val != is_p[n]:
            c1_mismatches += 1

    # 3. Check a large wide-band checkpoint at c = 200 (B_max = 8,120,600, width = 160,600 — 28 Legendre shells wide!)
    c_big = 200
    B_big = (c_big + 1) ** 3 - 1  # 8,120,600
    A_big = (c_big - 1) * c_big * c_big + 1  # 7,960,001
    w_big = B_big - A_big + 1  # 160,600
    z_big = 53  # 54^4 = 8,503,056 > 8,120,600
    assert B_big < (z_big + 1) ** 4
    sq_big = math.isqrt(B_big)  # 2849
    primes_big = [i for i in range(2, sq_big + 1) if is_p[i]]
    # Verify primes in [A_big, B_big] via segmented sieve
    seg_p = bytearray(b"\x01") * w_big
    avail_big = bytearray(b"\x01") * w_big
    dA_big = bytearray(w_big)
    dB_big = bytearray(w_big)
    for p in primes_big:
        first = ((max(A_big, p * p) + p - 1) // p) * p
        for n in range(first, B_big + 1, p):
            idx = n - A_big
            seg_p[idx] = 0
            if p <= z_big:
                avail_big[idx] = 0
            elif p <= c_big:
                dA_big[idx] += 1
            else:
                dB_big[idx] += 1
    big_mismatches = 0
    big_primes = 0
    big_rough = 0
    big_bip_edges = 0
    for i in range(w_big):
        if avail_big[i]:
            big_rough += 1
            val = 1 - dA_big[i] - dB_big[i] + dA_big[i] * dB_big[i]
            big_bip_edges += dA_big[i] * dB_big[i]
            big_primes += seg_p[i]
            if val != seg_p[i]:
                big_mismatches += 1

    return {
        "runtime_s": round(time.time() - t0, 2),
        "exhaustive_c_2_to_150": {
            "bands_tested": wide_checked,
            "total_rough_sites_tested": total_rough_sites,
            "total_primes_verified": total_primes_verified,
            "mismatches": wide_mismatches,
        },
        "cubic_shell_C1_guarded_mismatches": c1_mismatches,
        "checkpoint_c200": {
            "A_lo": A_big,
            "B_max": B_big,
            "width": w_big,
            "legendre_shells_spanned": round(w_big / (2 * sq_big), 1),
            "z4": z_big,
            "rough_sites": big_rough,
            "exact_primes": big_primes,
            "bipartite_edges": big_bip_edges,
            "mismatches": big_mismatches,
        },
    }


def burau_energy(pts):
    return sum((pts[i + 1] - pts[i]) ** 2 for i in range(len(pts) - 1))


def qm_energy(M, pts):
    m4 = 4 * M * M
    return sum((pts[i + 1] - pts[i]) ** 2 * (m4 + (pts[i] + pts[i + 1]) ** 2) for i in range(len(pts) - 1))


def f3_energy(M, pts):
    m8 = 8 * M * M
    return sum((pts[i + 1] - pts[i]) ** 2 * (m8 + (pts[i] + pts[i + 1]) ** 2) for i in range(len(pts) - 1))


def cm_energy_frac(M, pts):
    m2 = M * M
    m4 = 4 * m2
    tot = Fraction(0, 1)
    for i in range(len(pts) - 1):
        x, y = pts[i], pts[i + 1]
        tot += Fraction(m4 * (y - x) ** 2, (m2 + x * x) * (m2 + y * y))
    return tot


def run_fine_cell_placement_stress():
    """
    Fine-cell (64-tile & 128-tile) Stage 1 (W210 lower-wheel pruned) -> Stage 2
    Two-Sided Gap-Placement Pincer (Q_M, C_M, 3D F_3) on Centered 3-Coupling MUR Frames!
    Specifically measures how often pure GAP PLACEMENT rescues count-tied (|R| <= |S|) cells
    AND measures whether R (prime donors) has systematically better placement than S (pruned catalog).
    """
    t0 = time.time()
    M_list = list(range(10000, 10060)) + list(range(30000, 30060))  # 120 midpoints = 20 full centered cycles
    max_E = 2 * 30060
    is_p = sieve_bytes(max_E)
    spf = spf_array(max_E)
    primes_all = [i for i in range(2, max_E + 1) if is_p[i]]

    res_by_tiles = {}
    for n_cells in (64, 128):
        st = defaultdict(int)
        by_coup = {"W--": defaultdict(int), "W-+": defaultdict(int), "W++": defaultdict(int)}
        examples = []
        for M in M_list:
            E = 2 * M
            z_sq = math.isqrt(M)
            em = E % 6
            if em == 4:
                coup, rails = "W--", [(5, 5)]
            elif em == 0:
                coup, rails = "W-+", [(5, 1), (1, 5)]
            else:
                coup, rails = "W++", [(1, 1)]
            p_band = [p for p in primes_all if z_sq < p <= math.isqrt(2 * M)]
            all_p_hi = [p for p in primes_all if z_sq < p < 2 * M]
            for r_lo_mod6, r_hi_mod6 in rails:
                R_all = []
                for a in range(5, M):
                    if a % 6 != r_lo_mod6 or not is_p[a] or math.gcd(a, M) != 1:
                        continue
                    r = M - a
                    if spf[M + r] > z_sq:
                        R_all.append(r)
                R_all.reverse()
                S_set = set()
                for p in p_band:
                    q_min = max(p, (M // p) + 1)
                    q_max = (2 * M - 5) // p
                    if q_min > q_max:
                        continue
                    i0 = bisect.bisect_left(all_p_hi, q_min)
                    i1 = bisect.bisect_right(all_p_hi, q_max)
                    for iq in range(i0, i1):
                        b = p * all_p_hi[iq]
                        if b % 6 != r_hi_mod6 or math.gcd(b, M) != 1:
                            continue
                        a = E - b
                        if a >= 5 and math.gcd(a, 210) == 1:
                            S_set.add(b - M)
                S_list = sorted(S_set)
                step = (M - 2) / n_cells
                for ci in range(n_cells):
                    lo_c = int(round(ci * step))
                    hi_c = int(round((ci + 1) * step))
                    if hi_c <= lo_c + 2:
                        continue
                    Rc = R_all[bisect.bisect_right(R_all, lo_c) : bisect.bisect_left(R_all, hi_c)]
                    if not Rc:
                        continue
                    Sc = S_list[bisect.bisect_right(S_list, lo_c) : bisect.bisect_left(S_list, hi_c)]
                    st["nonempty"] += 1
                    if len(Rc) > len(Sc):
                        st["count_cert"] += 1
                        continue
                    st["inconc"] += 1
                    by_coup[coup]["inconc"] += 1
                    act = len(set(Rc) - set(Sc))
                    if act > 0:
                        st["inconc_trueW"] += 1
                        by_coup[coup]["inconc_trueW"] += 1
                    Rp = [lo_c] + Rc + [hi_c]
                    Sp = [lo_c] + Sc + [hi_c]
                    dR = max(Rp[i + 1] - Rp[i] for i in range(len(Rp) - 1))
                    dS = max(Sp[i + 1] - Sp[i] for i in range(len(Sp) - 1))
                    eR, eS = burau_energy(Rp), burau_energy(Sp)
                    qmR, qmS = qm_energy(M, Rp), qm_energy(M, Sp)
                    f3R, f3S = f3_energy(M, Rp), f3_energy(M, Sp)
                    cmR, cmS = cm_energy_frac(M, Rp), cm_energy_frac(M, Sp)
                    oldB = (dR < dS) or (eR < dS * dS)
                    totB = eR < eS
                    qmW = qmR < qmS
                    cmW = cmR < cmS
                    f3W = f3R < f3S
                    anyG = totB or qmW or cmW or f3W
                    if oldB or anyG:
                        assert act > 0
                    if oldB:
                        st["oldB"] += 1
                        by_coup[coup]["oldB"] += 1
                    if totB:
                        st["totB"] += 1
                    if qmW:
                        st["qmW"] += 1
                    if cmW:
                        st["cmW"] += 1
                    if f3W:
                        st["f3W"] += 1
                    if anyG:
                        st["anyG"] += 1
                        by_coup[coup]["anyG"] += 1
                        if not oldB:
                            st["gain_over_oldB"] += 1
                        if (qmW or cmW or f3W) and not (oldB or totB):
                            st["pure_placement_gain"] += 1
                            if len(examples) < 6:
                                examples.append({
                                    "E": E, "coup": coup, "cell": [lo_c, hi_c],
                                    "R": Rc, "S": Sc, "act": act,
                                    "qmW": qmW, "cmW": cmW, "f3W": f3W,
                                })
                        if cmW and not qmW:
                            st["cm_only_over_qm"] += 1
                        if qmW and not cmW:
                            st["qm_only_over_cm"] += 1
        res_by_tiles[f"tiles_{n_cells}"] = {
            "stats": dict(st),
            "by_coupling": {k: dict(v) for k, v in by_coup.items()},
            "pure_placement_examples": examples,
        }
    return {"runtime_s": round(time.time() - t0, 2), "results": res_by_tiles}


def main():
    t0 = time.time()
    print("=== NSC-15A: Universal 4*B^(2/3) Wide-Band Guarded Fourth-Root Bipartite Zero-Slack Verification ===")
    rA = verify_wide_band_zero_slack()
    print(json.dumps(rA, indent=2))

    print("\n=== NSC-15B: Fine-Cell (64 & 128 Tile) Stage 1 -> Stage 2 Gap-Placement Pincer on Pruned MUR ===")
    rB = run_fine_cell_placement_stress()
    for k, v in rB["results"].items():
        s = v["stats"]
        inc = s.get("inconc_trueW", 0)
        print(
            f"  {k}: nonempty={s['nonempty']}, count_cert={s['count_cert']}, "
            f"inconc={s['inconc']} (trueW={inc}) | "
            f"oldB={s.get('oldB',0)} ({100*s.get('oldB',0)/max(1,inc):.1f}%) -> "
            f"ANY_G233={s.get('anyG',0)} ({100*s.get('anyG',0)/max(1,inc):.1f}%, +{s.get('gain_over_oldB',0)} over oldB, "
            f"pure_placement={s.get('pure_placement_gain',0)}, qm_only={s.get('qm_only_over_cm',0)}, cm_only={s.get('cm_only_over_qm',0)})"
        )
        print(f"    by_coupling: {v['by_coupling']}")

    out = {
        "script": "nsc15_wide_band_guarded_bipartite_and_fine_placement.py",
        "total_runtime_s": round(time.time() - t0, 2),
        "wide_band_zero_slack": rA,
        "fine_cell_placement_pincer": rB,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(f"\nSaved receipt to {OUT_JSON} (total {out['total_runtime_s']}s)")


if __name__ == "__main__":
    main()
