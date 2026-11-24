#!/usr/bin/env python3
r"""
Track NSC-10: Ptolemy's Almagest-Harmonics Gudermannian Unification, Two-Sided
(Q_M, C_M, F_3) Greedy Diminishing-Capacity Energy Pincer & Terminating Newton Evolution.

Investigates:
  1. Exact algebraic verification (100% exact Fraction / integer arithmetic):
     - Pythagorean Semicircle Q_M(r, s) = (s - r)^2 * (4*M^2 + (r + s)^2) insertion drop
       >= 6*M^2*(r2 - r1)*(r3 - r2) > 0 on [-M, M].
     - Ptolemaic Unit-Circle C_M(r, s) = 4*M^2*(s - r)^2 / ((M^2 + r^2)*(M^2 + s^2))
       insertion drop = 8*M^2*(y - x)*(z - y)*(M^2 + x*z) / ((M^2+x^2)(M^2+y^2)(M^2+z^2)) >= 0.
     - 3D Euclidean-Cone Lift F_3(r) = (M^2 - r^2, 2*M*r, M^2 + r^2) in Z^3 insertion drop
       >= 4*M^2*(r2 - r1)*(r3 - r2) > 0 (weights Extremis 3x vs. 2x for 2D Q_M).
     - Modular Gaussian Pole Law: for odd prime q nmid M, endpoint strikes q | (M +- r)
       lock z_M(r) === +-i (mod q), with 0 denominator poles for inert q == 3 (mod 4)
       vs. exact 2 poles r === +-j*M (mod q) for Pythagorean primes q == 1 (mod 4).
     - Gudermannian Almagest-Harmonics Bijection:
         z_M(r) = (H/C) + i*(g/C) = (a*b + i*12*dP) / (12*sP + 1),
         tan(theta/2) = r/M = tanh(0.5 * ln(b/a)),   sec(theta) + tan(theta) = b/a.
     - Terminating Newton Energy Evolution between membership changes:
         Delta_M^3(Burau) = 0, Delta_M^3(Q_M_interior) = 0, Delta_M^5(Q_M_anchored) = 0.
  2. Greedy Cauchy-Schwarz Diminishing-Capacity Cardinality Producer (k_min <= |R \ S|):
     For any vector embedding F: [-M, M] -> R^d with nonnegative chord inner products,
         delta_F = E_F(S) - E_F(R) <= sum_j e_{F,j} * k_j / (k_j + 1).
     Because marginal gain e_{F,j} / ((k_j+1)*(k_j+2)) is strictly decreasing, a max-heap
     computes the EXACT minimum surviving cardinality k_min >= 0 guaranteed by delta_F!
     Evaluated across:
       (a) Centered 3-Coupling Goldbach frame B_i = (6i-1, 6i+1) (W_--, W_-+, W_++)
           against exact upper-composite AND near-saturated prospective catalogs (|S| >= |R|);
       (b) Legendre Open Shells (S^2, (S+1)^2) around S = 100..10,561.
"""
from __future__ import annotations

import heapq
import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np


def sieve(n: int) -> np.ndarray:
    a = np.ones(n + 1, dtype=bool)
    a[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if a[p]:
            a[p * p :: p] = False
    return a


def verify_exact_algebra_and_gudermannian(all_primes: list[int]) -> dict:
    """100% exact Fraction & modular checks of Q_M, C_M, F_3, Gaussian poles, Gudermannian, & Newton."""
    # 1. Insertion drops on [-M, M] for Q_M, C_M, F_3
    drop_checks = 0
    for M in (10, 15, 21, 30):
        pts = list(range(-M, M + 1, max(1, M // 5)))
        if pts[-1] != M:
            pts.append(M)
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                for k in range(j + 1, len(pts)):
                    x, y, z = pts[i], pts[j], pts[k]
                    # Q_M
                    qm = lambda a, b: (b - a) ** 2 * (4 * M * M + (a + b) ** 2)
                    dq = qm(x, z) - qm(x, y) - qm(y, z)
                    dq_exact = 2 * (y - x) * (z - y) * (4 * M * M + (x + y) * (y + z))
                    assert dq == dq_exact and dq >= 6 * M * M * (y - x) * (z - y) > 0
                    # C_M (exact Fraction)
                    cm = lambda a, b: Fraction(4 * M * M * (b - a) ** 2, (M * M + a * a) * (M * M + b * b))
                    dc = cm(x, z) - cm(x, y) - cm(y, z)
                    dc_exact = Fraction(
                        8 * M * M * (y - x) * (z - y) * (M * M + x * z),
                        (M * M + x * x) * (M * M + y * y) * (M * M + z * z),
                    )
                    assert dc == dc_exact and dc >= 0
                    # 3D Cone F_3(r) = (M^2 - r^2, 2Mr, M^2 + r^2)
                    f3 = lambda a, b: (b - a) ** 2 * (4 * M * M + 2 * (a + b) ** 2)
                    df3 = f3(x, z) - f3(x, y) - f3(y, z)
                    df3_exact = 2 * (y - x) * (z - y) * (4 * M * M + 2 * (x + y) * (y + z))
                    assert df3 == df3_exact and df3 >= 4 * M * M * (y - x) * (z - y) > 0
                    drop_checks += 1

    # 2. Modular Gaussian Pole Law: z_M(r) === +-i (mod q) for odd prime q nmid M
    pole_checks = 0
    inert_zero_denom_poles = 0
    pyth_two_denom_poles = 0
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for M in range(1, q):
            denom_zeros = [r for r in range(q) if (M * M + r * r) % q == 0]
            if q % 4 == 3:
                assert len(denom_zeros) == 0
                inert_zero_denom_poles += 1
            else:
                assert len(denom_zeros) == 2
                pyth_two_denom_poles += 1
            # Check strike r === M (mod q) => q | (M - r) => z_M(r) = (0 + i*2M^2)/(2M^2) = +i
            # and strike r === -M (mod q) => q | (M + r) => z_M(r) = -i
            for sgn in (1, -1):
                r = (sgn * M) % q
                re_num = (M * M - r * r) % q
                im_num = (2 * M * r) % q
                den = (M * M + r * r) % q
                assert den % q != 0
                inv_d = pow(den, -1, q)
                assert (re_num * inv_d) % q == 0
                assert (im_num * inv_d) % q == (sgn % q)
                pole_checks += 1

    # 3. Gudermannian Almagest-Harmonics Bijection on 6-rough prime pairs
    ps = [p for p in all_primes if 5 <= p <= 150]
    gud_checks = 0
    max_gud_err = 0.0
    for i, a in enumerate(ps):
        for b in ps[i + 1 :]:
            M = Fraction(a + b, 2)
            r = Fraction(b - a, 2)
            H = Fraction(2 * a * b, a + b)
            g = Fraction(b - a, 1)
            C = Fraction(a * a + b * b, a + b)
            Pa = (a * a - 1) // 24
            Pb = (b * b - 1) // 24
            # Exact rational z_M(r) = (M^2 - r^2)/(M^2 + r^2) + i*(2Mr)/(M^2 + r^2)
            re_z = (M * M - r * r) / (M * M + r * r)
            im_z = (2 * M * r) / (M * M + r * r)
            assert re_z == H / C and im_z == g / C
            assert re_z == Fraction(a * b, 12 * (Pa + Pb) + 1)
            assert im_z == Fraction(12 * (Pb - Pa), 12 * (Pa + Pb) + 1)
            # Exact Gudermannian float check: theta = atan2(im_z, re_z)
            theta = math.atan2(float(im_z), float(re_z))
            log_pitch = math.log(b / a)
            e1 = abs(math.tan(theta / 2.0) - float(r / M))
            e2 = abs(math.tanh(0.5 * log_pitch) - float(r / M))
            e3 = abs((1.0 / math.cos(theta) + math.tan(theta)) - (b / a))
            e4 = abs(math.log(1.0 / math.cos(theta) + math.tan(theta)) - log_pitch)
            max_gud_err = max(max_gud_err, e1, e2, e3, e4)
            gud_checks += 1

    # 4. Terminating Newton Energy Evolution between membership changes
    # Fixed lower set A_pts inside [3, M_0], stepping M = M_0 .. M_0 + 8
    A_pts = [5, 7, 11, 13, 19, 23, 29, 37]
    M0 = 50
    burau_seq, qm_int_seq, qm_anch_seq = [], [], []
    for M in range(M0, M0 + 9):
        rs = sorted([M - a for a in A_pts])  # positive radii
        rs_anch = [0] + rs + [M]
        burau_seq.append(sum((rs_anch[i + 1] - rs_anch[i]) ** 2 for i in range(len(rs_anch) - 1)))
        qm_int_seq.append(
            sum((rs[i + 1] - rs[i]) ** 2 * (4 * M * M + (rs[i] + rs[i + 1]) ** 2) for i in range(len(rs) - 1))
        )
        qm_anch_seq.append(
            sum(
                (rs_anch[i + 1] - rs_anch[i]) ** 2 * (4 * M * M + (rs_anch[i] + rs_anch[i + 1]) ** 2)
                for i in range(len(rs_anch) - 1)
            )
        )

    def nth_diff(seq: list[int], n: int) -> list[int]:
        cur = list(seq)
        for _ in range(n):
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        return cur

    assert all(v == 0 for v in nth_diff(burau_seq, 3))
    assert all(v == 0 for v in nth_diff(qm_int_seq, 3))
    assert all(v == 0 for v in nth_diff(qm_anch_seq, 5))

    return {
        "insertion_drop_checks_QM_CM_F3": drop_checks,
        "modular_gaussian_pole_checks": pole_checks,
        "inert_q3mod4_zero_denom_pole_cases": inert_zero_denom_poles,
        "pythagorean_q1mod4_two_denom_pole_cases": pyth_two_denom_poles,
        "gudermannian_almagest_harmonics_checks": gud_checks,
        "gudermannian_max_err": float(f"{max_gud_err:.2e}"),
        "newton_Delta3_Burau_zero": True,
        "newton_Delta3_QM_interior_zero": True,
        "newton_Delta5_QM_anchored_zero": True,
    }


def chord_energies(pts: list[int], M: int) -> dict[str, list[float]]:
    """Compute consecutive gap energies under 1D Burau, 2D Q_M, 2D C_M, and 3D F_3."""
    M2 = float(M * M)
    b_e, q_e, c_e, f3_e = [], [], [], []
    for i in range(len(pts) - 1):
        r, s = float(pts[i]), float(pts[i + 1])
        d2 = (s - r) * (s - r)
        rs2 = (r + s) * (r + s)
        b_e.append(d2)
        q_e.append(d2 * (4.0 * M2 + rs2))
        c_e.append(4.0 * M2 * d2 / ((M2 + r * r) * (M2 + s * s)))
        f3_e.append(d2 * (4.0 * M2 + 2.0 * rs2))
    return {"Burau": b_e, "QM": q_e, "CM": c_e, "F3": f3_e}


def greedy_min_survivors(E_R: float, S_gap_energies: list[float], tol: float = 1e-12) -> int:
    r"""
    Exact minimum k = |R \ S| guaranteed by Cauchy-Schwarz diminishing capacity:
        delta = sum(S_gap_energies) - E_R <= sum_j e_j * k_j / (k_j + 1).
    Uses a max-heap over marginal gains e_j / ((k_j+1)*(k_j+2)).
    Returns 0 if delta <= 0 (does not certify).
    """
    E_S = sum(S_gap_energies)
    delta = E_S - E_R
    if delta <= tol * max(1.0, E_S):
        return 0
    # Max-heap storing (-gain, e_j, k_j)
    heap = [(-e / 2.0, e, 0) for e in S_gap_energies if e > 0]
    heapq.heapify(heap)
    acc = 0.0
    k_tot = 0
    while heap and acc < delta - tol * max(1.0, E_S):
        neg_g, e, kj = heapq.heappop(heap)
        acc += -neg_g
        kj += 1
        k_tot += 1
        next_g = e / ((kj + 1) * (kj + 2))
        heapq.heappush(heap, (-next_g, e, kj))
    return k_tot


def run_goldbach_centered_pincer_audit(p_mask: np.ndarray) -> dict:
    """
    Evaluate the 4-geometry greedy diminishing-capacity pincer (Burau, Q_M, C_M, F_3)
    inside the Centered 3-Coupling frame B_i = (6i-1, 6i+1) across all 6 Mod-12 rails,
    under BOTH:
      (A) Exact upper-composite subset S_exact = {r in R : E - (M - r) composite} (verifies
          cardinality extraction power k_min vs. true W(E) across couplings W_--, W_-+, W_++);
      (B) Near-saturated adversarial prospective catalogs S_sat (adding non-R odd decoys to
          S_exact so |S_sat| >= |R| and raw cardinality |R| - |S| <= 0 fails!), testing genuine
          geometric rescue rates & head-to-head ordering pincer (Q_M vs. C_M vs. F_3).
    """
    exact_rows = []
    anchors = [
        ("6! = 720", 720),
        ("7! = 5040", 5040),
        ("8! = 40320", 40320),
    ]
    for label, H in anchors:
        for mod12 in (0, 2, 4, 6, 8, 10):
            E = H + mod12
            M = E // 2
            # Lower 6-rough primes a in [5, M] -> radii r = M - a in [0, M-5]
            a_arr = np.flatnonzero(p_mask[5 : M + 1]) + 5
            a_arr = a_arr[(a_arr % 6 == 1) | (a_arr % 6 == 5)]
            # Split into centered 3-couplings by (a mod 6, (E-a) mod 6):
            couplings = {}
            for a in a_arr:
                a_int = int(a)
                b_int = E - a_int
                if b_int % 6 not in (1, 5):
                    continue
                c_key = f"W_{'-' if a_int % 6 == 5 else '+'}{'-' if b_int % 6 == 5 else '+'}"
                couplings.setdefault(c_key, []).append(a_int)

            for c_key, a_list in sorted(couplings.items()):
                if len(a_list) < 5:
                    continue
                # Radii r = M - a sorted ascending inside [0, M]
                R_core = sorted(M - a for a in a_list)
                R_anch = [0] + R_core + [M]
                S_core = [r for r in R_core if not p_mask[M + r]]
                S_anch = [0] + S_core + [M]
                true_W = len(R_core) - len(S_core)
                eR = chord_energies(R_anch, M)
                eS = chord_energies(S_anch, M)
                k_exact = {
                    g: greedy_min_survivors(sum(eR[g]), eS[g]) for g in ("Burau", "QM", "CM", "F3")
                }
                exact_rows.append({
                    "anchor": label, "E": E, "mod12": mod12, "coupling": c_key,
                    "R_len": len(R_core), "S_len": len(S_core), "true_W": true_W,
                    "k_min_exact": k_exact,
                    "best_k_min": max(k_exact.values()),
                })

    # Part B: Near-saturated cell stress test (where |S_prosp| == |R| or |R| + 2, so raw card <= 0!)
    # Construct S_prosp by taking true composites S_core and injecting decoy composite radii
    # outside R (e.g. composite a in [5, M] whose mirror b = E-a is composite or rough) matching |S| = |R|.
    rescue_stats = {
        "total_saturated_cells": 0,
        "rescued_Burau": 0,
        "rescued_QM": 0,
        "rescued_CM": 0,
        "rescued_F3": 0,
        "rescued_any": 0,
        "QM_only_over_Burau": 0,
        "CM_only_over_Burau": 0,
        "F3_only_over_QM": 0,
        "CM_and_QM_complementary": 0,
        "sample_rescues": [],
    }
    for E in range(1200, 3600, 12):
        for off in (0, 2, 4, 6, 8, 10):
            Et = E + off
            M = Et // 2
            # Windowed local cell: 120-wide slice in lower arm [M - 240, M] (midpoint) and [5, 245] (extremis)
            for zone_name, lo_a, hi_a in (("Midpoint_cell", M - 240, M), ("Extremis_cell", 5, 245)):
                a_primes = [a for a in range(max(5, lo_a), min(M, hi_a) + 1) if p_mask[a] and (Et - a) % 6 in (1, 5)]
                if len(a_primes) < 4:
                    continue
                R_core = sorted(M - a for a in a_primes)
                a_anchor_lo, a_anchor_hi = M - hi_a, M - lo_a
                R_anch = [a_anchor_lo] + R_core + [a_anchor_hi]
                S_true = [r for r in R_core if not p_mask[M + r]]
                true_W = len(R_core) - len(S_true)
                if true_W == 0:
                    continue
                # Prospective catalog S_prosp: ALL composite upper mirrors in cell (including non-prime lower a!)
                # filtered to 6-rough lower a so |S_prosp| >= |R_core| often happens!
                S_all_rough_comp = sorted(
                    M - a for a in range(max(5, lo_a), min(M, hi_a) + 1)
                    if (a % 6 in (1, 5)) and ((Et - a) % 6 in (1, 5)) and (not p_mask[Et - a])
                )
                # Trim/keep near-saturated catalog with |S_prosp| >= |R_core| (so raw cardinality fails!)
                if len(S_all_rough_comp) < len(R_core):
                    continue
                # Take subset of size = len(R_core) containing S_true + closest composite decoys (hardest case!)
                decoys = [r for r in S_all_rough_comp if r not in set(S_true)]
                need = len(R_core) - len(S_true)
                # Pick decoys clustered at one edge (realistic non-uniform shadow burst)
                S_prosp = sorted(S_true + decoys[:need])
                S_anch = [a_anchor_lo] + S_prosp + [a_anchor_hi]

                eR = chord_energies(R_anch, M)
                eS = chord_energies(S_anch, M)
                ks = {g: greedy_min_survivors(sum(eR[g]), eS[g]) for g in ("Burau", "QM", "CM", "F3")}
                rescue_stats["total_saturated_cells"] += 1
                for g in ("Burau", "QM", "CM", "F3"):
                    if ks[g] >= 1:
                        rescue_stats[f"rescued_{g}"] += 1
                if any(v >= 1 for v in ks.values()):
                    rescue_stats["rescued_any"] += 1
                    if len(rescue_stats["sample_rescues"]) < 8:
                        rescue_stats["sample_rescues"].append({
                            "E": Et, "zone": zone_name, "R_len": len(R_core), "S_len": len(S_prosp),
                            "true_W": true_W, "k_min": ks,
                        })
                if ks["QM"] >= 1 and ks["Burau"] == 0:
                    rescue_stats["QM_only_over_Burau"] += 1
                if ks["CM"] >= 1 and ks["Burau"] == 0:
                    rescue_stats["CM_only_over_Burau"] += 1
                if ks["F3"] >= 1 and ks["QM"] == 0:
                    rescue_stats["F3_only_over_QM"] += 1
                if (ks["QM"] >= 1) != (ks["CM"] >= 1):
                    rescue_stats["CM_and_QM_complementary"] += 1

    return {"centered_exact_rows": exact_rows, "saturated_cell_rescue_stats": rescue_stats}


def run_legendre_shell_pincer_audit(all_primes: list[int]) -> list[dict]:
    r"""
    Test (Burau, Q_M, C_M, F_3) greedy diminishing-capacity cardinality producer
    on Legendre Open Shells (S^2, (S+1)^2) using z_4-rough carrier R = T_z and exact
    composite set S = T_z \ Primes (radius r = n - (S^2 + S) in [-S, S], M_shell = S).
    """
    rows = []
    for S in (100, 316, 1000, 6715, 10561):
        A = S * S + 1
        B = (S + 1) * (S + 1) - 1
        W = B - A + 1
        z = math.isqrt(S)
        rough = np.ones(W, dtype=bool)
        for p in all_primes:
            if p > z:
                break
            rough[(-A) % p :: p] = False
        is_comp = np.zeros(W, dtype=bool)
        for p in all_primes:
            if p <= z:
                continue
            if p > S:
                break
            is_comp[(-A) % p :: p] = True

        # Local shell midpoint M_loc = S (coordinates r = (n - (S^2 + S)) in [-S+1, S])
        R_idx = np.flatnonzero(rough)
        R_pts = [-S] + [int(A + i - (S * S + S)) for i in R_idx] + [S]
        S_idx = np.flatnonzero(rough & is_comp)
        S_pts = [-S] + [int(A + i - (S * S + S)) for i in S_idx] + [S]
        true_pi = len(R_idx) - len(S_idx)
        eR = chord_energies(R_pts, S)
        eS = chord_energies(S_pts, S)
        ks = {g: greedy_min_survivors(sum(eR[g]), eS[g]) for g in ("Burau", "QM", "CM", "F3")}
        rows.append({
            "S": S, "T_z": len(R_idx), "true_pi": true_pi, "k_min": ks,
            "best_pct_of_pi": round(100.0 * max(ks.values()) / true_pi, 2),
        })
    return rows


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    p_mask = sieve(60000)
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]

    print("=== Part 1: Exact Algebra, Gaussian Poles, Gudermannian & Newton Energy Evolution ===", flush=True)
    alg = verify_exact_algebra_and_gudermannian(all_primes)
    print(f"VERIFIED 100% EXACT: {alg}", flush=True)

    print("\n=== Part 2: Goldbach Centered 3-Coupling (Q_M, C_M, F_3) Greedy Cardinality Pincer ===", flush=True)
    gb = run_goldbach_centered_pincer_audit(p_mask)
    # Print 8! summary across 3 couplings
    for row in gb["centered_exact_rows"]:
        if row["anchor"] == "8! = 40320" and row["mod12"] in (0, 2, 4):
            print(
                f"  8!+{row['mod12']:2d} {row['coupling']} | R={row['R_len']:4d} W={row['true_W']:4d} | "
                f"k_min(Burau/QM/CM/F3) = {row['k_min_exact']['Burau']}/{row['k_min_exact']['QM']}/{row['k_min_exact']['CM']}/{row['k_min_exact']['F3']}",
                flush=True,
            )
    rs = gb["saturated_cell_rescue_stats"]
    print(
        f"  Saturated-Cell Stress Test (|S_prosp| == |R|, raw card = 0): "
        f"total={rs['total_saturated_cells']} | rescued any={rs['rescued_any']} "
        f"(Burau={rs['rescued_Burau']}, QM={rs['rescued_QM']}, CM={rs['rescued_CM']}, F3={rs['rescued_F3']}) | "
        f"QM>Burau={rs['QM_only_over_Burau']}, CM>Burau={rs['CM_only_over_Burau']}, "
        f"F3>QM={rs['F3_only_over_QM']}, QM/CM_complementary={rs['CM_and_QM_complementary']}",
        flush=True,
    )

    print("\n=== Part 3: Legendre Open Shell (Q_M, C_M, F_3) Greedy Diminishing-Capacity Pincer ===", flush=True)
    leg = run_legendre_shell_pincer_audit(all_primes)
    for row in leg:
        print(
            f"  S={row['S']:5d} | T_z={row['T_z']:4d} pi={row['true_pi']:4d} | "
            f"k_min(Burau/QM/CM/F3) = {row['k_min']['Burau']}/{row['k_min']['QM']}/{row['k_min']['CM']}/{row['k_min']['F3']} "
            f"(best {row['best_pct_of_pi']:.1f}% of pi)",
            flush=True,
        )

    out_path = out_dir / "nsc10_results.json"
    out_path.write_text(json.dumps({
        "elapsed_s": round(time.monotonic() - t0, 2),
        "exact_algebra_and_gudermannian": alg,
        "goldbach_pincer": gb,
        "legendre_pincer": leg,
    }, indent=2))
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
