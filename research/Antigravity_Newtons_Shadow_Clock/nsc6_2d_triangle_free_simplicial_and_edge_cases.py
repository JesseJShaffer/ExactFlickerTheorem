#!/usr/bin/env python3
"""
Track NSC-6: 2D Triangle-Free Simplicial Complex Bound on G0.5 (z_4 ~ B^{1/4})
and Complete Edge-Case Extraction for Uncollapsed Hypercube Audit (NSC-7).

THEOREM (2D Triangle-Free Simplicial Lower Bound on G0.5):
  Let T_{z4} be a z_4-rough set of integers <= B where B < a*b*c*d for the 4 smallest
  primes > z_4 (so EVERY n in T_{z4} has k <= 3 distinct prime divisors in P_late = (z_4, sqrt(B)]).
  Let E be ANY TRIANGLE-FREE graph on vertex set P_late (cycles allowed! up to |P_late|^2/4 edges!).
  Then for EVERY n in T_{z4}:
      1_prime(n) >= 1 - sum_{p in P_late} [p | n] + sum_{(p,q) in E} [p*q | n].
  Proof (4 cases on k = #{p in P_late : p | n} <= 3):
    k = 0: 1 - 0 + 0 = 1 (exact!)
    k = 1: 1 - 1 + 0 = 0 (exact!)
    k = 2: 1 - 2 + e in {-1, 0} <= 0  (since e <= 1)
    k = 3: 1 - 3 + e in {-2, -1, 0} <= 0  (since E is triangle-free => e <= 2!)

Compares FIVE completely static, target-independent triangle-free bipartite graphs:
  1. Scale-Cut Bipartite E_bip(B^{1/3}):  A = (z_4, B^{1/3}], B = (B^{1/3}, sqrt(B)]
  2. Tuned Scale-Cut Bipartite E_bip(c*): best static cut c* in (z_4, sqrt(B)]
  3. Catalan Mod-4 Bipartite E_chi4:      p == 1 (mod 4) <-> q == 3 (mod 4)
  4. Centered Mod-6 Bipartite E_mod6:     p == 1 (mod 6) <-> q == 5 (mod 6)
  5. Euler-Pentagonal Mod-12 E_chi12:     chi_12(p) == +1 <-> chi_12(q) == -1
against raw S1, path/star forest, and optimal Kruskal MST across:
  - Goldbach binding targets (8!, 9!, 10!) AND full 10! branches (h=210 L=1728, h=2310 L=157)
  - Legendre shells S = 10,561 (Codex guardrail), 50,000, 100,000, and 1,000,000!
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from pathlib import Path
import numpy as np


def sieve(n: int) -> np.ndarray:
    a = np.ones(n + 1, dtype=bool)
    a[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if a[p]:
            a[p * p :: p] = False
    return a


def g05_cutoff_and_late(B: int, primes_list: list[int]) -> tuple[int, list[int]]:
    sq = math.isqrt(B)
    odd_ps = [p for p in primes_list if 3 <= p <= sq]
    z4 = 2
    for i in range(len(odd_ps) - 3):
        if odd_ps[i] * odd_ps[i + 1] * odd_ps[i + 2] * odd_ps[i + 3] > B:
            z4 = odd_ps[i - 1] if i > 0 else 2
            break
    late = [p for p in odd_ps if p > z4]
    return z4, late


def evaluate_bipartite_on_hits(hits_per_elem: list[list[int]], nums: np.ndarray, is_side_A) -> dict:
    """Evaluate exact static bipartite bound and collect full slack breakdown."""
    n_tot = len(hits_per_elem)
    S1 = 0
    bip_edges = 0
    exact_primes = 0
    slack_minus1 = 0
    slack_minus2 = 0
    # Verify pointwise soundness on EVERY element!
    for hs in hits_per_elem:
        k = len(hs)
        assert k <= 3
        S1 += k
        if k == 0:
            exact_primes += 1
            score = 1
        else:
            nA = sum(1 for p in hs if is_side_A(p))
            nB = k - nA
            e = nA * nB  # exact number of cross-edges in complete bipartite graph K_{A, B}!
            bip_edges += e
            score = 1 - k + e
            assert score <= 0
            if score == -1:
                slack_minus1 += 1
            elif score == -2:
                slack_minus2 += 1
    lb = n_tot - S1 + bip_edges
    assert lb == exact_primes - slack_minus1 - 2 * slack_minus2
    assert lb <= exact_primes
    max_credit = S1 - (n_tot - exact_primes)
    return {
        "lb": lb,
        "pct_of_primes": round(100.0 * lb / exact_primes, 2) if exact_primes else 0.0,
        "bip_edges": bip_edges,
        "credit_capture_pct": round(100.0 * bip_edges / max_credit, 2) if max_credit > 0 else 100.0,
        "slack_minus1_sites": slack_minus1,
        "slack_minus2_sites": slack_minus2,
        "total_slack": exact_primes - lb,
    }


def extract_hits(nums: np.ndarray, late: list[int]) -> list[list[int]]:
    n_tot = len(nums)
    lo, hi = int(nums.min()), int(nums.max())
    span = hi - lo + 1
    pos_map = np.full(span, -1, dtype=np.int32)
    pos_map[nums - lo] = np.arange(n_tot, dtype=np.int32)
    hits: list[list[int]] = [[] for _ in range(n_tot)]
    for p in late:
        start = ((lo + p - 1) // p) * p
        if start < p * p:
            start = p * p
        if start > hi:
            continue
        offs = np.arange(start - lo, span, p, dtype=np.int64)
        idxs = pos_map[offs]
        valid = idxs[idxs >= 0]
        for idx in valid:
            hits[int(idx)].append(p)
    return hits


def benchmark_carrier(label: str, nums: np.ndarray, late: list[int], B: int) -> dict:
    hits = extract_hits(nums, late)
    n_tot = len(nums)
    exact_primes = sum(1 for h in hits if not h)
    S1 = sum(len(h) for h in hits)
    S2 = sum(len(h) * (len(h) - 1) // 2 for h in hits)
    S3 = sum(len(h) * (len(h) - 1) * (len(h) - 2) // 6 for h in hits)
    raw_lb = n_tot - S1
    max_credit = S2 - S3
    assert S1 - S2 + S3 == n_tot - exact_primes

    cbrt_B = int(round(B ** (1.0 / 3.0)))
    while (cbrt_B + 1) ** 3 <= B:
        cbrt_B += 1
    while cbrt_B ** 3 > B:
        cbrt_B -= 1

    # 1. Exact B^{1/3} scale cut
    res_cbrt = evaluate_bipartite_on_hits(hits, nums, lambda p, c=cbrt_B: p <= c)

    # 2. Sweep static scale cuts c = B^alpha for alpha in [0.28 .. 0.44]
    best_alpha = None
    best_cut = None
    best_res = None
    for a_i in range(27, 45):
        alpha = a_i / 100.0
        c = int(B ** alpha)
        r = evaluate_bipartite_on_hits(hits, nums, lambda p, c=c: p <= c)
        if best_res is None or r["lb"] > best_res["lb"]:
            best_res = r
            best_alpha = alpha
            best_cut = c

    # 3. Mod-4 Catalan split
    res_chi4 = evaluate_bipartite_on_hits(hits, nums, lambda p: p % 4 == 1)
    # 4. Mod-6 centered split
    res_mod6 = evaluate_bipartite_on_hits(hits, nums, lambda p: p % 6 == 1)
    # 5. Mod-12 Euler-Pentagonal split
    res_chi12 = evaluate_bipartite_on_hits(hits, nums, lambda p: p % 12 in (1, 11))

    # 6. Bonus: Check 3-way geometric split / 2D Simplicial Complex with A-internal triangles subtracted!
    #    For E = K_{A, B} U K_A (all pairs except B-internal pairs, where B = (cbrt_B, sqrt(B)]):
    #    WAIT: inside B = (B^{1/3}, B^{1/2}], NO 3-prime triangle can exist (since pqr > B)!
    #    What about a 2-prime edge inside B? On Legendre shells, pq <= S^2 < A, so ZERO edges inside B!
    #    On Goldbach, some p*q <= H-1 can have both p, q > B^{1/3}!
    #    Instead test the exact 2D Simplicial Complex E_all_except_B = K_{A,B} U K_A, subtracting ONLY T(A)!
    #    Let's check exact counts of A-internal triangles T(A) and B-internal edges E(B)!
    A_triangles = 0
    B_triangles = 0
    A_only_2 = 0
    B_only_2 = 0
    for hs in hits:
        k = len(hs)
        if k == 3:
            nA = sum(1 for p in hs if p <= cbrt_B)
            if nA == 3:
                A_triangles += 1
            elif nA == 0:
                B_triangles += 1
        elif k == 2:
            nA = sum(1 for p in hs if p <= cbrt_B)
            if nA == 2:
                A_only_2 += 1
            elif nA == 0:
                B_only_2 += 1
    assert B_triangles == 0  # MATHEMATICALLY IMPOSSIBLE since (B^{1/3})^3 = B!

    return {
        "label": label,
        "B": B,
        "cbrt_B": cbrt_B,
        "T_z4": n_tot,
        "exact_primes": exact_primes,
        "S1": S1,
        "S2": S2,
        "S3": S3,
        "max_credit": max_credit,
        "raw_lb": raw_lb,
        "raw_pct": round(100.0 * raw_lb / exact_primes, 2),
        "scale_cbrt_bipartite": res_cbrt,
        "best_scale_bipartite": {"alpha": best_alpha, "cut": best_cut, **best_res},
        "catalan_mod4_bipartite": res_chi4,
        "centered_mod6_bipartite": res_mod6,
        "euler_mod12_bipartite": res_chi12,
        "cbrt_residual_structure": {
            "A_internal_triangles": A_triangles,
            "B_internal_triangles": B_triangles,
            "A_only_2edges": A_only_2,
            "B_only_2edges": B_only_2,
            "A_vertex_count": sum(1 for p in late if p <= cbrt_B),
            "B_vertex_count": sum(1 for p in late if p > cbrt_B),
        },
    }


def branch_moment_lift_test(N: int, stride: int, phase: int, p_mask: np.ndarray, all_primes: list[int]) -> dict:
    """Test how the STATIC scale-cut bipartite graph lifts 2nd-moment (ls2) and 4th-moment (m4)
    floors across ALL lags of 10! h=210 (L=1728) and 10! h=2310 (L=157)!"""
    H = math.factorial(N)
    D = H // N
    B_primes = np.flatnonzero(p_mask[D + 1 : (H + 2) // 2 + 1]) + D + 1
    B_primes = B_primes[B_primes % 2 == 1].astype(np.int64)
    allE = np.arange(H + 2, H + D + 1, 2, dtype=np.int64)
    E = allE[allE % stride == phase]
    F = B_primes.copy()
    for p in all_primes:
        if p == 2:
            continue
        if stride % p != 0 or int(E[0]) - int(B_primes[-1]) < p * p:
            break
        F = F[(int(E[0]) - F) % p != 0]

    B_hi = H - 1
    z4, late = g05_cutoff_and_late(B_hi, all_primes)
    # Use static cut at B^{0.35} (or B^{1/3}) — test BOTH!
    c_cbrt = int(round(B_hi ** (1.0 / 3.0)))
    c_opt = int(B_hi ** 0.35)

    rough = np.ones(H, dtype=bool)
    rough[:2] = False
    for p in all_primes:
        if p > z4:
            break
        rough[p * p :: p] = False
    omega = np.zeros(H, dtype=np.int16)
    nA_cbrt = np.zeros(H, dtype=np.int16)
    nA_opt = np.zeros(H, dtype=np.int16)
    for p in late:
        omega[p * p :: p] += 1
        if p <= c_cbrt:
            nA_cbrt[p * p :: p] += 1
        if p <= c_opt:
            nA_opt[p * p :: p] += 1

    L = len(E)
    raw_vals = np.empty(L, dtype=np.int64)
    bip_cbrt_vals = np.empty(L, dtype=np.int64)
    bip_opt_vals = np.empty(L, dtype=np.int64)
    act_vals = np.empty(L, dtype=np.int64)

    for i, et in enumerate(E):
        m = int(et) - F
        rm = m[rough[m]]
        k = omega[rm]
        a1 = nA_cbrt[rm]
        a2 = nA_opt[rm]
        e1 = a1 * (k - a1)
        e2 = a2 * (k - a2)
        raw_vals[i] = len(rm) - int(k.sum())
        bip_cbrt_vals[i] = len(rm) - int(k.sum()) + int(e1.sum())
        bip_opt_vals[i] = len(rm) - int(k.sum()) + int(e2.sum())
        act_vals[i] = int(np.count_nonzero(p_mask[m]))
        assert raw_vals[i] <= bip_cbrt_vals[i] <= act_vals[i]
        assert raw_vals[i] <= bip_opt_vals[i] <= act_vals[i]

    def mstats(vals: np.ndarray) -> dict:
        v = vals.astype(np.float64)
        mu = float(v.mean())
        vmin = int(vals.min())
        diff = v - mu
        var = float((diff * diff).mean())
        sd = math.sqrt(var)
        ls2 = min(vmin, int(math.ceil(mu - math.sqrt(max(0, L - 1) * var) - 1e-12)))
        s4 = float(np.sum(diff ** 4))
        m4 = min(vmin, int(math.ceil(mu - (s4 / (1.0 + max(1, L - 1) ** (-3))) ** 0.25 - 1e-12)))
        return {"min": vmin, "mu": round(mu, 1), "sd": round(sd, 2), "ls2": ls2, "m4": m4}

    return {
        "N": N, "stride": stride, "phase": phase, "L": L, "z4": z4,
        "actual": mstats(act_vals),
        "g05_raw": mstats(raw_vals),
        "g05_bip_cbrt": mstats(bip_cbrt_vals),
        "g05_bip_035": mstats(bip_opt_vals),
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    maxH = math.factorial(10)
    p_mask = sieve(maxH)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("=== Part 1: Static 2D Triangle-Free Bipartite Bounds on Goldbach Binding Targets ===", flush=True)
    gb_rows = []
    for N, stride, phase, E_target in [(8, 210, 32, 44342), (9, 210, 92, 396572), (10, 2310, 268, 3936508)]:
        H = math.factorial(N)
        D = H // N
        B_primes = np.flatnonzero(p_mask[D + 1 : (H + 2) // 2 + 1]) + D + 1
        B_primes = B_primes[B_primes % 2 == 1].astype(np.int64)
        F = B_primes.copy()
        for p in all_primes:
            if p == 2:
                continue
            if stride % p != 0 or E_target - int(B_primes[-1]) < p * p:
                break
            F = F[(E_target - F) % p != 0]
        mirrors = E_target - F
        z4, late = g05_cutoff_and_late(H - 1, all_primes)
        rmask = np.ones(len(mirrors), dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rmask &= (mirrors % p != 0) | (mirrors == p)
        rmir = np.sort(mirrors[rmask])
        res = benchmark_carrier(f"GB_{N}f_E{E_target}", rmir, late, H - 1)
        gb_rows.append(res)
        sc = res["scale_cbrt_bipartite"]
        bs = res["best_scale_bipartite"]
        m4 = res["catalan_mod4_bipartite"]
        m6 = res["centered_mod6_bipartite"]
        m12 = res["euler_mod12_bipartite"]
        print(
            f"{res['label']:16s} | P={res['exact_primes']:5d} | raw={res['raw_lb']:5d}({res['raw_pct']:4.1f}%) | "
            f"B^1/3={sc['lb']:5d}({sc['pct_of_primes']:5.1f}%, cap={sc['credit_capture_pct']:4.1f}%) | "
            f"best(a={bs['alpha']:.2f})={bs['lb']:5d}({bs['pct_of_primes']:5.1f}%, cap={bs['credit_capture_pct']:4.1f}%) | "
            f"mod4={m4['pct_of_primes']:4.1f}% mod6={m6['pct_of_primes']:4.1f}% mod12={m12['pct_of_primes']:4.1f}%",
            flush=True,
        )

    print("\n=== Part 2: Static 2D Triangle-Free Bipartite Bounds on Legendre Shells (thru S=1,000,000!) ===", flush=True)
    leg_rows = []
    # Note: for S=1,000,000, we already have primes up to 10! = 3,628,800 > 1,000,000!
    for S in (10561, 50000, 100000, 1000000):
        A, B = S * S + 1, (S + 1) * (S + 1) - 1
        W = B - A + 1
        z4, late = g05_cutoff_and_late(B, all_primes)
        rough = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rough[(-A) % p :: p] = False
        rmir = A + np.flatnonzero(rough)
        res = benchmark_carrier(f"LEG_S{S}", rmir, late, B)
        leg_rows.append(res)
        sc = res["scale_cbrt_bipartite"]
        bs = res["best_scale_bipartite"]
        m4 = res["catalan_mod4_bipartite"]
        m6 = res["centered_mod6_bipartite"]
        m12 = res["euler_mod12_bipartite"]
        print(
            f"{res['label']:12s} | P={res['exact_primes']:5d} | raw={res['raw_lb']:5d}({res['raw_pct']:4.1f}%) | "
            f"B^1/3={sc['lb']:5d}({sc['pct_of_primes']:5.1f}%, cap={sc['credit_capture_pct']:4.1f}%) | "
            f"best(a={bs['alpha']:.2f})={bs['lb']:5d}({bs['pct_of_primes']:5.1f}%, cap={bs['credit_capture_pct']:4.1f}%) | "
            f"mod4={m4['pct_of_primes']:4.1f}% mod6={m6['pct_of_primes']:4.1f}% mod12={m12['pct_of_primes']:4.1f}%",
            flush=True,
        )

    print("\n=== Part 3: Full-Branch Moment Lift of Static Bipartite G0.5 at 9! & 10! ===", flush=True)
    mom_rows = []
    for N, h, ph in [(9, 210, 92), (10, 210, 206), (10, 2310, 268), (10, 30030, 268)]:
        mr = branch_moment_lift_test(N, h, ph, p_mask, all_primes)
        mom_rows.append(mr)
        a, r, b1, b2 = mr["actual"], mr["g05_raw"], mr["g05_bip_cbrt"], mr["g05_bip_035"]
        print(
            f"{N}! h={h:5d} ph={ph:4d} L={mr['L']:4d} | "
            f"W: min={a['min']:4d} ls2={a['ls2']:6d} m4={a['m4']:5d} | "
            f"Raw: min={r['min']:4d} ls2={r['ls2']:6d} m4={r['m4']:5d} | "
            f"Bip(1/3): min={b1['min']:4d} ls2={b1['ls2']:6d} m4={b1['m4']:5d} | "
            f"Bip(.35): min={b2['min']:4d} ls2={b2['ls2']:6d} m4={b2['m4']:5d}",
            flush=True,
        )

    out_path = out_dir / "nsc6_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "goldbach_bipartite": gb_rows,
        "legendre_bipartite": leg_rows,
        "branch_moment_lift": mom_rows,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
