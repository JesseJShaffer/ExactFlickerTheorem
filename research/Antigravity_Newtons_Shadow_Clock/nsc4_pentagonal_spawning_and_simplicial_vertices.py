#!/usr/bin/env python3
"""
Track NSC-4: Pentagonal 0-Carry Spawning Map & Simplicial Shared-Vertex Geometry.

Verifies Jesse's geometric vision ("P-like map stays the same as exponent grows while gaps
expand; different primes/exponents share vertices; do more dimensions help or complicate?"):

  Part 1 — Exact 0-Carry Base-p^{2e} Pentagonal Spawning & Shared-Vertex CRT Laws:
    For P(x) = (x^2 - 1) / 24 on 6-rough odd integers x (gcd(x, 6) = 1):
      - P(p^e * m) = p^{2e} * P(m) + P(p^e)  with  0 <= P(p^e) = (p^{2e} - 1)/24 < p^{2e}  (ZERO CARRY!)
      - Exact prime-power iff detector (UNIQUE residue mod p^{2e}):
            p^e | x   <==>   P(x) mod p^{2e} == P(p^e)
      - Exact zero-carry cofactor peeling:
            floor(P(p^e * m) / p^{2e}) == P(m)
      - Exact commuting hypercube shared-vertex law:
            Phi_p(Phi_q(z)) == Phi_q(Phi_p(z)) == P(p*q*m),  P(p^e * q^f * m) mod (p^{2e} q^{2f}) == P(p^e q^f)
      - Exact repeated squaring operator:
            P(x^2) = 24 * P(x)^2 + 2 * P(x)
      - Exact Goldbach Pythagorean-Pentagonal Right Triangle (a + b = 2M = E, r = (b-a)/2):
            (a*b)^2 + (12 * (P(b) - P(a)))^2 = (12 * (P(a) + P(b)) + 1)^2,  24*(P(b) - P(a)) = (b - a)*E.

  Part 2 — Simplicial Shared-Vertex Census & Dimension Collapse under G0.5 (z_4 ~ B^{1/4}):
    Measures the exact dimension & species breakdown of shared vertices on the Square-Cutoff
    G0.5 carrier (where every surviving composite has <= 3 active late prime axes -> strictly
    <= 2-dimensional simplicial complex: 0-simplices=primes, 1-simplices=edges pq, 2-simplices=triangles pqr,
    ZERO 3-simplices/tetrahedra!):
      - Compares: (a) raw S_1, (b) archived 2-tree path/star forest, (c) OPTIMAL Maximum-Weight
        Spanning Tree (Kruskal MST) acyclic forest on the exact pairwise collision graph,
        and (d) full Euler-Poincare exact C_3 = S_1 - S_2 + S_3 = exact composites!
    Evaluated on BOTH Goldbach binding branches (8!, 9!, 10!) AND Legendre shells (S=10,561, 50,000, 100,000).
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


def P_pent(x: int) -> int:
    assert x % 2 == 1 and x % 3 != 0
    return (x * x - 1) // 24


def verify_pentagonal_zero_carry_laws() -> dict:
    primes_ge5 = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    cofactors = [m for m in range(1, 300) if m % 2 == 1 and m % 3 != 0]

    checks_affine = 0
    checks_iff = 0
    checks_shared = 0
    checks_sq = 0
    checks_pyth = 0

    # 1. Zero-carry affine spawning + exact quotient/remainder peeling + iff detector
    for p in primes_ge5:
        for e in (1, 2, 3):
            pe = p ** e
            mod = pe * pe
            ppe = P_pent(pe)
            assert 0 <= ppe < mod
            for m in cofactors[:80]:
                x = pe * m
                px = P_pent(x)
                assert px == mod * P_pent(m) + ppe
                assert px % mod == ppe
                assert px // mod == P_pent(m)
                checks_affine += 1
        # Verify exact iff over ALL 6-rough x up to 5000 for p^1 and p^2
        for e in (1, 2):
            pe = p ** e
            mod = pe * pe
            ppe = P_pent(pe)
            for x in range(1, 5000):
                if x % 2 == 1 and x % 3 != 0:
                    lhs = (x % pe == 0)
                    rhs = (P_pent(x) % mod == ppe)
                    assert lhs == rhs
                    checks_iff += 1

    # 2. Commuting hypercube shared vertices (p^e * q^f * m)
    for i, p in enumerate(primes_ge5[:6]):
        for q in primes_ge5[i + 1 : 6]:
            for e in (1, 2):
                for f in (1, 2):
                    pe, qf = p ** e, q ** f
                    mod_pq = (pe * qf) ** 2
                    ppq = P_pent(pe * qf)
                    assert 0 <= ppq < mod_pq
                    for m in cofactors[:25]:
                        pm = P_pent(m)
                        # Phi_{p^e}(Phi_{q^f}(pm)) == Phi_{q^f}(Phi_{p^e}(pm))
                        v1 = (pe * pe) * ((qf * qf) * pm + P_pent(qf)) + P_pent(pe)
                        v2 = (qf * qf) * ((pe * pe) * pm + P_pent(pe)) + P_pent(qf)
                        v3 = P_pent(pe * qf * m)
                        assert v1 == v2 == v3
                        assert v3 % mod_pq == ppq
                        assert v3 // mod_pq == pm
                        checks_shared += 1

    # 3. Repeated squaring operator P(x^2) = 24 P(x)^2 + 2 P(x)
    for m in cofactors:
        pm = P_pent(m)
        assert P_pent(m * m) == 24 * pm * pm + 2 * pm
        checks_sq += 1

    # 4. Goldbach Pythagorean-Pentagonal Right Triangle identity
    for a in cofactors[:40]:
        for b in cofactors[:40]:
            if a < b:
                E = a + b
                pa, pb = P_pent(a), P_pent(b)
                dP = pb - pa
                sP = pa + pb
                assert 24 * dP == (b - a) * E
                assert (a * b) ** 2 + (12 * dP) ** 2 == (12 * sP + 1) ** 2
                checks_pyth += 1

    return {
        "zero_carry_affine_checks": checks_affine,
        "exact_iff_detector_checks": checks_iff,
        "commuting_shared_vertex_checks": checks_shared,
        "repeated_squaring_checks": checks_sq,
        "pythagorean_pentagonal_triangle_checks": checks_pyth,
        "all_100pct_exact": True,
    }


def kruskal_mst_weight(edge_weights: dict[tuple[int, int], int]) -> tuple[int, int]:
    """Exact maximum-weight spanning forest weight over active collision edges (p, q) -> weight."""
    parent = {}

    def find(x):
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    total = 0
    edges_used = 0
    for (u, v), w in sorted(edge_weights.items(), key=lambda kv: -kv[1]):
        if w <= 0:
            break
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            total += w
            edges_used += 1
    return total, edges_used


def simplicial_census_of_numbers(nums: np.ndarray, late_primes: list[int], upper_bound: int) -> dict:
    """Given an array of z_4-rough integers `nums` (all <= upper_bound, all prime factors > z_4),
    compute the EXACT simplicial shared-vertex census over active owners `late_primes` (<= sqrt(upper_bound)):
      - 0-simplices (primes, 0 active owners <= sqrt(B))
      - single-axis composites: pure squares p^2, prime-power cubes p^3, semiprimes p*r (r > sqrt(B))
      - 1-simplices (2 shared active axes <= sqrt(B)): pq (distinct), p^2*q
      - 2-simplices (3 shared active axes <= sqrt(B)): pqr
      - 3-simplices (>= 4 shared active axes): MUST BE 0 by G0.5!
      - Compare raw S1, path/star forest, OPTIMAL Kruskal MST forest, and exact Euler-Poincare S1 - S2 + S3!
    """
    n_tot = len(nums)
    # Build factor list of active owners (p <= sqrt(B)) for each element in nums
    # Fast map: value -> index (or list of indices if repeated, though nums are distinct!)
    # Use segmented marking on [min_v, max_v] if compact, else direct divisibility by active primes
    lo, hi = int(nums.min()), int(nums.max())
    span = hi - lo + 1
    pos_map = np.full(span, -1, dtype=np.int32)
    pos_map[nums - lo] = np.arange(n_tot, dtype=np.int32)

    hits_per_elem: list[list[int]] = [[] for _ in range(n_tot)]
    for p in late_primes:
        start = ((lo + p - 1) // p) * p
        if start < p * p:
            start = p * p
        if start > hi:
            continue
        # Step through multiples of p in [start, hi]
        offs = np.arange(start - lo, span, p, dtype=np.int64)
        idxs = pos_map[offs]
        valid = idxs[idxs >= 0]
        for idx in valid:
            hits_per_elem[int(idx)].append(p)

    # Classify exact simplicial dimension & species
    dim_counts = defaultdict(int)  # number of active distinct prime divisors <= sqrt(B)
    species_counts = defaultdict(int)
    edge_weights = defaultdict(int)
    S1 = 0
    S2 = 0
    S3 = 0

    for i, hs in enumerate(hits_per_elem):
        k = len(hs)
        dim_counts[k] += 1
        S1 += k
        if k >= 2:
            S2 += k * (k - 1) // 2
            for a in range(k):
                for b in range(a + 1, k):
                    edge_weights[(hs[a], hs[b])] += 1
        if k >= 3:
            S3 += k * (k - 1) * (k - 2) // 6

        val = int(nums[i])
        if k == 0:
            species_counts["prime_0simplex"] += 1
        elif k == 1:
            p = hs[0]
            if val == p * p:
                species_counts["pure_square_p2"] += 1
            elif val == p * p * p:
                species_counts["pure_cube_p3"] += 1
            elif val % (p * p) == 0:
                species_counts["higher_pow_p2r_single_axis"] += 1
            else:
                species_counts["semiprime_pr_single_axis"] += 1
        elif k == 2:
            p, q = hs[0], hs[1]
            if val == p * q:
                species_counts["semiprime_pq_edge_1simplex"] += 1
            elif val % (p * p) == 0 or val % (q * q) == 0:
                species_counts["p2q_edge_1simplex"] += 1
            else:
                species_counts["pqr_edge_1simplex_r_gt_sqrt"] += 1
        elif k == 3:
            species_counts["pqr_triangle_2simplex"] += 1
        else:
            species_counts["dim_ge_3_simplex"] += 1

    # Compare forest strategies:
    # (a) path of consecutive late primes
    path_w = sum(edge_weights.get((late_primes[i], late_primes[i + 1]), 0) for i in range(len(late_primes) - 1))
    # (b) star centered on smallest late prime
    star_w = sum(edge_weights.get((late_primes[0], q), 0) for q in late_primes[1:]) if late_primes else 0
    # (c) OPTIMAL Kruskal MST acyclic forest!
    mst_w, mst_edges = kruskal_mst_weight(edge_weights)

    exact_primes = dim_counts[0]
    exact_comp = n_tot - exact_primes
    assert dim_counts.get(4, 0) == 0 and sum(v for k, v in dim_counts.items() if k >= 4) == 0
    # Verify Euler-Poincare C3 = S1 - S2 + S3 == exact_comp IDENTICALLY!
    assert S1 - S2 + S3 == exact_comp
    raw_lb = n_tot - S1
    path_star_lb = n_tot - S1 + max(path_w, star_w)
    mst_lb = n_tot - S1 + mst_w
    assert raw_lb <= path_star_lb <= mst_lb <= exact_primes

    # Note: maximum theoretical forest credit on a graph with S2 edges and S3 triangles
    # at each site is sum_i max(0, k_i - 1) = (S1 - exact_comp) = S2 - S3!
    max_possible_collision_credit = S2 - S3
    mst_capture_pct = round(100.0 * mst_w / max_possible_collision_credit, 2) if max_possible_collision_credit > 0 else 100.0
    ps_capture_pct = round(100.0 * max(path_w, star_w) / max_possible_collision_credit, 2) if max_possible_collision_credit > 0 else 100.0

    return {
        "T_z4_card": n_tot,
        "exact_primes": exact_primes,
        "exact_composites": exact_comp,
        "S1": S1,
        "S2_shared_edges": S2,
        "S3_shared_triangles": S3,
        "S4_tetrahedra": 0,
        "euler_poincare_C3_exact": True,
        "distinct_active_edge_types": len(edge_weights),
        "raw_lb": raw_lb,
        "path_star_forest_lb": path_star_lb,
        "mst_forest_lb": mst_lb,
        "mst_edges_used": mst_edges,
        "raw_pct": round(100.0 * raw_lb / exact_primes, 2) if exact_primes else 0.0,
        "path_star_pct": round(100.0 * path_star_lb / exact_primes, 2) if exact_primes else 0.0,
        "mst_pct": round(100.0 * mst_lb / exact_primes, 2) if exact_primes else 0.0,
        "collision_credit_needed": max_possible_collision_credit,
        "path_star_credit": max(path_w, star_w),
        "mst_credit": mst_w,
        "path_star_credit_capture_pct": ps_capture_pct,
        "mst_credit_capture_pct": mst_capture_pct,
        "species_breakdown": dict(species_counts),
    }


def g05_cutoff_and_late(B: int, primes_list: list[int]) -> tuple[int, list[int]]:
    odd_ps = [p for p in primes_list if p >= 3 and p <= math.isqrt(B)]
    z4 = 2
    for i in range(len(odd_ps) - 3):
        if odd_ps[i] * odd_ps[i + 1] * odd_ps[i + 2] * odd_ps[i + 3] > B:
            z4 = odd_ps[i - 1] if i > 0 else 2
            break
    late = [p for p in odd_ps if p > z4]
    return z4, late


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent

    print("=== Part 1: Verifying Exact 0-Carry Base-p^{2e} Pentagonal Spawning Laws ===", flush=True)
    pent_laws = verify_pentagonal_zero_carry_laws()
    print(f"VERIFIED 100% EXACT: {pent_laws}", flush=True)

    maxH = math.factorial(10)
    p_mask = sieve(maxH)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("\n=== Part 2A: Goldbach G0.5 Simplicial Shared-Vertex Census & Optimal MST Forest ===", flush=True)
    gb_rows = []
    # Exact binding targets from 8!, 9!, 10!
    gb_targets = [
        (8, 210, 32, 44342),
        (9, 210, 92, 396572),     # binding target in 9! mod 210 lane 92
        (10, 2310, 268, 3936508), # exact Codex/v2 binding target in 10! mod 2310 phase 268
    ]
    for N, stride, phase, E_target in gb_targets:
        H = math.factorial(N)
        D = H // N
        B_primes = np.flatnonzero(p_mask[D + 1 : (H + 2) // 2 + 1]) + D + 1
        B_primes = B_primes[B_primes % 2 == 1].astype(np.int64)
        # Filter absorbed primes dividing stride
        F = B_primes.copy()
        for p in all_primes:
            if p == 2:
                continue
            if stride % p != 0 or E_target - int(B_primes[-1]) < p * p:
                break
            F = F[(E_target - F) % p != 0]
        mirrors = E_target - F
        z4, late = g05_cutoff_and_late(H - 1, all_primes)
        # Keep z4-rough mirrors
        rmask = np.ones(len(mirrors), dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rmask &= (mirrors % p != 0) | (mirrors == p)
        rmir = np.sort(mirrors[rmask])
        cens = simplicial_census_of_numbers(rmir, late, H - 1)
        cens.update({"N": N, "stride": stride, "phase": phase, "E": E_target, "z4": z4, "late_owners": len(late)})
        gb_rows.append(cens)
        print(
            f"GB {N}! E={E_target:7d} (z4={z4:2d}, |late|={len(late):3d}) | "
            f"T={cens['T_z4_card']:5d} P={cens['exact_primes']:4d} | "
            f"S1={cens['S1']:5d} S2={cens['S2_shared_edges']:4d} S3={cens['S3_shared_triangles']:2d} S4=0 | "
            f"raw={cens['raw_lb']:4d}({cens['raw_pct']:4.1f}%) "
            f"psFor={cens['path_star_forest_lb']:4d}({cens['path_star_pct']:4.1f}%) "
            f"MST={cens['mst_forest_lb']:4d}({cens['mst_pct']:4.1f}%) "
            f"[MST captures {cens['mst_credit_capture_pct']}% of collisions!]",
            flush=True,
        )

    print("\n=== Part 2B: Legendre G0.5 Simplicial Shared-Vertex Census & Optimal MST Forest ===", flush=True)
    leg_rows = []
    for S in (10561, 50000, 100000):
        A, B = S * S + 1, (S + 1) * (S + 1) - 1
        W = B - A + 1
        z4, late = g05_cutoff_and_late(B, all_primes)
        rough = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z4:
                break
            rough[(-A) % p :: p] = False
        rmir = A + np.flatnonzero(rough)
        cens = simplicial_census_of_numbers(rmir, late, B)
        cens.update({"S": S, "z4": z4, "late_owners": len(late)})
        leg_rows.append(cens)
        print(
            f"LEG S={S:6d} (z4={z4:3d}, |late|={len(late):4d}) | "
            f"T={cens['T_z4_card']:5d} P={cens['exact_primes']:4d} | "
            f"S1={cens['S1']:5d} S2={cens['S2_shared_edges']:4d} S3={cens['S3_shared_triangles']:2d} S4=0 | "
            f"raw={cens['raw_lb']:4d}({cens['raw_pct']:4.1f}%) "
            f"psFor={cens['path_star_forest_lb']:4d}({cens['path_star_pct']:4.1f}%) "
            f"MST={cens['mst_forest_lb']:4d}({cens['mst_pct']:4.1f}%) "
            f"[MST captures {cens['mst_credit_capture_pct']}% of collisions!]",
            flush=True,
        )

    out_path = out_dir / "nsc4_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "pentagonal_zero_carry_laws": pent_laws,
        "goldbach_simplicial_census": gb_rows,
        "legendre_simplicial_census": leg_rows,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
