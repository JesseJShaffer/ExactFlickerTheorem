#!/usr/bin/env python3
"""
research_secant_hyperbola_pure_p2_cap.py

Step 1-5 Research Engine for the Right-Side Secant-Hyperbola & OFM Shear Cap:
1. Verifies the Hyperbolic Secant Uniqueness Law on u = m^2 - h^2 in [A, B]:
   - Linear difference-of-squares u = (m - h + 1)*(m + h) - (m + h)
   - Opposite parity (m + h) % 2 == 1
   - Unique integer midpoint m in [ceil(sqrt(A + h^2)), floor(sqrt(B + h^2))]
     and unique odd cofactor c in [ceil(A / p1), floor(B / p1)] whenever H <= C_3.
2. Verifies the Cube-Root Cofactor Automatic Primality Theorem:
   - For p1 in (C_3, S] and u = p1 * c <= B, c <= floor(B / q_next) < q_next^2.
   - Therefore gcd(c, C_3#) == 1  <==>  c is a certified prime p2 > sqrt(B)
     (ZERO prime testing above C_3 required!).
3. Verifies the Right-Side Secant-Shear Unification Identity:
   - Right_Demand (SQ-A + Pure P-2 in R_{C3})
       == Raw_OFM_Strikes_(C3,S] - Redundant_C3_Prefix_Shear.
4. Logs CSV and JSON ledgers to ./5up_burau_gpf_gap_research/.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from pathlib import Path
from typing import Dict, List, Tuple


# ============================================================================
# 1. Sieve-Free 5iBER Wave-Horizon Prime Generator & Exact Integer Helpers
# ============================================================================

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    W = 2
    U_W = [1]
    certified_primes = [2]
    for _ in range(3):  # 2 -> 6 -> 30 -> 210
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        next_U: List[int] = []
        for a in U_W:
            struck = (-a * inv_W) % q
            for copy_j in range(q):
                if copy_j != struck:
                    next_U.append(a + copy_j * W)
        next_U.sort()
        U_W = next_U
        W *= q
        certified_primes.append(q)

    small_ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    for u in U_W:
        if u > 1 and u not in u210_comp:
            certified_primes.append(u)
    return W, U_W, certified_primes


def wave_horizon_primes(limit: int) -> List[int]:
    W, U_W, base_primes = primorial_prefix_bootstrap()
    if limit < W:
        return [p for p in base_primes if p <= limit]
    root_limit = math.isqrt(limit)
    active_owners = [p for p in wave_horizon_primes(root_limit) if p > 7]
    max_wave_X = limit // W
    rail_struck = [bytearray(max_wave_X + 1) for _ in range(len(U_W))]

    for q in active_owners:
        inv_W = pow(W, -1, q)
        q_sq = q * q
        for rail_idx, u in enumerate(U_W):
            rail = rail_struck[rail_idx]
            x_phase = (-u * inv_W) % q
            x_sq_min = max(1, (q_sq - u + W - 1) // W)
            x_first = x_sq_min + ((x_phase - x_sq_min) % q)
            if x_first <= max_wave_X:
                cnt = (max_wave_X - x_first) // q + 1
                rail[x_first : max_wave_X + 1 : q] = b"\x01" * cnt

    primes = list(base_primes)
    for X in range(1, max_wave_X + 1):
        base_val = X * W
        for rail_idx, u in enumerate(U_W):
            if not rail_struck[rail_idx][X]:
                val = base_val + u
                if val <= limit:
                    primes.append(val)
    return primes


def integer_cbrt_floor(n: int) -> int:
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        x_next = (2 * x + n // (x * x)) // 3
        if x_next >= x:
            break
        x = x_next
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n - 1) + 1
    assert (r - 1) * (r - 1) < n <= r * r
    return r


def linear_diff_of_squares(m: int, h: int) -> int:
    """
    Lean-compatible degree-1 difference of squares (zero polynomial expansion):
    m^2 - h^2 = 2 * sum_{k=h}^{m} k - (m + h).
    """
    assert m >= h >= 0
    val = (m - h + 1) * (m + h) - (m + h)
    assert val == m * m - h * h
    return val


def is_prime_5iber_horizon(n: int, primes_up_to_sqrt: List[int]) -> bool:
    if n < 2:
        return False
    for p in primes_up_to_sqrt:
        if p * p > n:
            break
        if n % p == 0:
            return n == p
    return True


# ============================================================================
# 2. Audit Secant-Hyperbola & Automatic Cofactor Primality on Gap 282
# ============================================================================

def analyze_window_secant_shear(
    p_n: int,
    A: int,
    B: int,
    primes_pool: List[int],
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    assert A % 2 == 1 and B % 2 == 1 and A <= B
    H = (B - A) // 2 + 1
    S = math.isqrt(B)
    C3 = integer_cbrt_floor(B)
    q_next = next(p for p in primes_pool if p > C3)

    # Verify cube-root horizon laws:
    # 1) q_next^3 > B
    # 2) max possible cofactor floor(B / q_next) < q_next^2
    assert q_next ** 3 > B
    max_cofactor = B // q_next
    assert max_cofactor < q_next * q_next

    primes_c3 = [p for p in primes_pool if 3 <= p <= C3]
    primes_post_c3 = [p for p in primes_pool if C3 < p <= S]

    # Left-Side Supply: odd slots in J surviving all primes p <= C3
    odd_slots = [A + 2 * i for i in range(H)]
    r_c3_slots = [
        u for u in odd_slots if all(u % p != 0 for p in primes_c3)
    ]
    left_supply = len(r_c3_slots)

    # Scan all primes p1 in (C3, S] via OFM phase lock
    raw_ofm_strikes = 0
    redundant_c3_shear = 0
    certified_secant_hits: List[Dict[str, object]] = []
    sq_a_hits = 0
    pure_p2_hits = 0

    for p1 in primes_post_c3:
        inv2 = (p1 + 1) >> 1
        j0 = ((-A) * inv2) % p1
        # Verify single-bit OFM occupancy whenever H <= C3 < p1
        if H <= C3:
            assert (H // p1) == 0
            assert len(range(j0, H, p1)) <= 1

        for idx in range(j0, H, p1):
            u = A + 2 * idx
            c = u // p1
            raw_ofm_strikes += 1
            # Check if cofactor c is divisible by any prime <= C3
            c_coprime_c3 = all(c % p != 0 for p in primes_c3)
            if not c_coprime_c3:
                redundant_c3_shear += 1
            else:
                # AUTOMATIC PRIMALITY THEOREM CHECK:
                # Because c <= floor(B / q_next) < q_next^2 and gcd(c, C3#) == 1,
                # c MUST be prime without testing any divisor > C3!
                assert c < q_next * q_next
                assert is_prime_5iber_horizon(c, primes_pool), (
                    f"Automatic primality theorem violated at u={u}, p1={p1}, c={c}"
                )
                assert p1 <= c

                # Secant-hyperbola parameters u = m^2 - h^2
                m = (c + p1) // 2
                h = (c - p1) // 2
                assert linear_diff_of_squares(m, h) == u
                assert ((m + h) & 1) == 1  # Opposite parity of m and h

                # Hyperbolic midpoint interval [ceil(sqrt(A + h^2)), floor(sqrt(B + h^2))]
                m_min = isqrt_ceil(A + h * h)
                m_max = math.isqrt(B + h * h)
                m_width = m_max - m_min + 1
                assert m_min <= m <= m_max

                # Cofactor interval I_{p1} = [ceil(A / p1), floor(B / p1)]
                c_min = (A + p1 - 1) // p1
                c_max = B // p1
                odd_cofactors_in_slice = [
                    x for x in range(c_min, c_max + 1) if (x & 1) == 1
                ]

                if H <= C3:
                    assert m_width == 1 and m == m_min == m_max
                    assert odd_cofactors_in_slice == [c]

                species = "SQ-A" if p1 == c else "Pure P-2"
                if species == "SQ-A":
                    sq_a_hits += 1
                else:
                    pure_p2_hits += 1

                # Reciprocity verification: u // p1 == c and u // c == p1
                assert (u // p1) == c and (u // c) == p1 and (u % c) == (u % p1) == 0

                certified_secant_hits.append({
                    "u": u,
                    "offset_from_p": u - p_n,
                    "species": species,
                    "Y_sq_p1": p1,
                    "Z_sq_p2": c,
                    "secant_m": m,
                    "secant_h": h,
                    "m_plus_h_odd": ((m + h) & 1) == 1,
                    "m_min_hyperbola": m_min,
                    "m_max_hyperbola": m_max,
                    "m_hyperbola_width": m_width,
                    "odd_cofactor_candidates_in_slice": len(odd_cofactors_in_slice),
                    "c_below_q_next_sq": c < q_next * q_next,
                })

    right_demand = sq_a_hits + pure_p2_hits
    assert raw_ofm_strikes == redundant_c3_shear + right_demand

    # Verify exact Two-Sided Boundary Identity against true primes in J
    primes_in_J = [u for u in r_c3_slots if is_prime_5iber_horizon(u, primes_pool)]
    assert left_supply - right_demand == len(primes_in_J), (
        f"Boundary mismatch: {left_supply} - {right_demand} != {len(primes_in_J)}"
    )

    certified_secant_hits.sort(key=lambda r: int(r["u"]))
    summary = {
        "p_n": p_n,
        "window": [A, B],
        "H_odd_slots": H,
        "C3_cbrt": C3,
        "q_next_above_C3": q_next,
        "q_next_sq_frontier": q_next * q_next,
        "max_possible_cofactor_B_div_q_next": max_cofactor,
        "cofactor_strictly_below_q_next_sq": max_cofactor < q_next * q_next,
        "S_sqrt": S,
        "primes_in_post_C3_band": len(primes_post_c3),
        "raw_OFM_strikes_post_C3": raw_ofm_strikes,
        "redundant_C3_prefix_shear": redundant_c3_shear,
        "RIGHT_SIDE_SQ_A": sq_a_hits,
        "RIGHT_SIDE_Pure_P2": pure_p2_hits,
        "RIGHT_SIDE_Total_Demand": right_demand,
        "LEFT_SIDE_RC3_Supply": left_supply,
        "NET_MARGIN_Primes_in_J": len(primes_in_J),
        "automatic_cofactor_primality_verified": True,
        "secant_shear_unification_holds": True,
    }
    return summary, certified_secant_hits


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Secant-Hyperbola & Cube-Root Automatic Cofactor Primality Research Engine"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("5up_burau_gpf_gap_research"),
        help="Output directory for JSON and CSV ledgers",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    # Precompute wave-horizon primes up to needed square-root ceiling
    primes_pool = wave_horizon_primes(25_000)

    # 1. Exact Audit of Gap 282 (436,273,009 -> 436,273,291, H = 140)
    gap282_summary, gap282_secants = analyze_window_secant_shear(
        436_273_009, 436_273_011, 436_273_289, primes_pool
    )
    assert gap282_summary["raw_OFM_strikes_post_C3"] == 71
    assert gap282_summary["redundant_C3_prefix_shear"] == 49
    assert gap282_summary["RIGHT_SIDE_Pure_P2"] == 22
    assert gap282_summary["LEFT_SIDE_RC3_Supply"] == 22
    assert gap282_summary["NET_MARGIN_Primes_in_J"] == 0

    csv_path = args.out_dir / "gap282_secant_hyperbola_22slots.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "u",
            "offset_from_p",
            "species",
            "Y_sq_p1",
            "Z_sq_p2",
            "secant_m",
            "secant_h",
            "m_plus_h_odd",
            "m_min_hyperbola",
            "m_max_hyperbola",
            "m_hyperbola_width",
            "odd_cofactor_candidates_in_slice",
            "c_below_q_next_sq",
        ])
        for row in gap282_secants:
            writer.writerow([
                row["u"],
                row["offset_from_p"],
                row["species"],
                row["Y_sq_p1"],
                row["Z_sq_p2"],
                row["secant_m"],
                row["secant_h"],
                row["m_plus_h_odd"],
                row["m_min_hyperbola"],
                row["m_max_hyperbola"],
                row["m_hyperbola_width"],
                row["odd_cofactor_candidates_in_slice"],
                row["c_below_q_next_sq"],
            ])

    # 2. Sweep Local Relative Windows J(p_n) = [p_n + 2, p_n + 2*H] at H = ceil((ln p_n)^2)
    test_primes = [101, 503, 1009, 5003, 10007, 50021, 100003, 436_273_009]
    sweep_rows: List[Dict[str, object]] = []
    for p_n in test_primes:
        H = max(4, int(math.ceil(1.0 * (math.log(p_n) ** 2))))
        A = p_n + 2
        B = p_n + 2 * H
        summary, _ = analyze_window_secant_shear(p_n, A, B, primes_pool)
        sweep_rows.append(summary)

    payload = {
        "gap282_secant_shear_audit": gap282_summary,
        "cramer_window_secant_shear_sweep": sweep_rows,
    }
    json_path = args.out_dir / "secant_hyperbola_pure_p2_sweep.json"
    json_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print("=== SECANT-HYPERBOLA & AUTOMATIC COFACTOR PRIMALITY VERIFICATION PASS ===")
    print(
        f"Gap-282 (H=140, C_3={gap282_summary['C3_cbrt']}, q_next={gap282_summary['q_next_above_C3']}): "
        f"max_cofactor={gap282_summary['max_possible_cofactor_B_div_q_next']} "
        f"< q_next^2={gap282_summary['q_next_sq_frontier']}"
    )
    print(
        f"  Primes in (758, 20887] = {gap282_summary['primes_in_post_C3_band']} | "
        f"Raw OFM Strikes = {gap282_summary['raw_OFM_strikes_post_C3']} "
        f"- Redundant C_3 Shear = {gap282_summary['redundant_C3_prefix_shear']} "
        f"==> Exact Right Demand = {gap282_summary['RIGHT_SIDE_Total_Demand']} "
        f"(All 22 slots have m_hyperbola_width == 1)"
    )
    print("\nCramer-Scale Relative Window Sweep (H = ceil((ln p_n)^2)):")
    for r in sweep_rows:
        print(
            f"  p_n={r['p_n']:>10} | H={r['H_odd_slots']:>3} | "
            f"RawOFM={r['raw_OFM_strikes_post_C3']:>3} - RedShear={r['redundant_C3_prefix_shear']:>3} "
            f"== RightDemand={r['RIGHT_SIDE_Total_Demand']:>2} | "
            f"LeftSupply={r['LEFT_SIDE_RC3_Supply']:>2} ==> Primes={r['NET_MARGIN_Primes_in_J']:>2}"
        )
    print(f"\nSaved -> {csv_path.resolve()} and {json_path.resolve()}")


if __name__ == "__main__":
    main()