#!/usr/bin/env python3
"""
research_p_next_burau_gpf_gap_closure.py

5-Step Research Path Engine:
1. Creates ./5up_burau_gpf_gap_research/ and precomputes:
   - 3D Space A: Commuting Burau-TDM LPF Projector & Step-Coalescence Space
   - 3D Space B: Page 13-14 GPF Quotient-Cofactor & Exact Species Space
2. Evaluates exact shrinkage T_37 = 52 -> B_37 = 43 on Gap 282 (436,273,009 -> 436,273,291).
3. Verifies the Post-Cube-Root Commuting Burau Orthogonality Theorem (C_3 = floor(B^(1/3)))
   and Linear Difference-of-Squares Square-Shell Guard (zero polynomial expansion).
4. Sweeps local relative prime-gap windows J(p_n) = [p_n + 2, p_n + 2H] to log
   exact R_{C3}(J) vs. orthogonal Pure P-2 cofactor-slice counts.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 1. Sieve-Free 5iBER Wave-Horizon Prime & Quotient-Shear Engine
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
    if n < 0:
        raise ValueError("n must be >= 0")
    if n == 0:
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


def linear_diff_of_squares(B: int, A: int) -> int:
    """
    Lean-compatible degree-1 difference of squares:
    B^2 - A^2 = 2 * sum_{k=A}^{B} k - (A + B)  for B >= A.
    Avoids polynomial expansion of (A + d)^2.
    """
    assert B >= A >= 0
    # Arithmetic progression sum of linear terms k from A to B:
    count = B - A + 1
    two_sum_k = count * (A + B)
    val = two_sum_k - (A + B)
    assert val == B * B - A * A
    return val


def classify_13_species(k: int, j0: int, ell: int, s: int, B: int) -> str:
    if k == 0 and j0 == 0 and ell == 0:
        return "UNIT"
    if j0 == 0 and ell == 0:
        return "P-A" if k == 1 else "P-B"
    if k == 0 and ell == 0:
        if j0 == 1:
            return "SQ-A" if B == 1 else "SQ-B"
        return "SQ/SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C-A"
            return "SQ-A/C-A" if B == 1 else "SQ-B/C-A"
        return "C/C"
    if k >= 1 and j0 >= 1 and ell == 0:
        return "P/SQ"
    if k >= 1 and j0 == 0 and ell >= 1:
        return "P/C"
    if k == 0 and j0 >= 1 and ell >= 1:
        return "SQ/C"
    return "P/SQ/C"


@dataclass(frozen=True)
class SlotComparisonRecord:
    u: int
    offset_from_p: int
    species_13: str
    pure_pk: Optional[str]
    indexed_tag: str
    factors: Tuple[Tuple[int, int], ...]
    lpf: int
    gpf: int
    quotient_cofactor_m: int
    survives_Q37: bool
    survives_C3: bool
    active_owners_gt37_le_sqrtB: Tuple[int, ...]
    projector_multiplicity_T37: int
    overlap_contribution: int


def decompose_odd_window_5iber(
    A: int, B: int, primes_up_to_sqrtB: List[int]
) -> List[Dict[str, object]]:
    assert A % 2 == 1 and B % 2 == 1 and A <= B
    n_slots = (B - A) // 2 + 1
    q_shear = [A + 2 * i for i in range(n_slots)]
    factors: List[List[Tuple[int, int]]] = [[] for _ in range(n_slots)]

    for q in primes_up_to_sqrtB:
        if q == 2:
            continue
        pe = q
        e = 1
        while pe <= B:
            i0 = ((-A) * ((pe + 1) >> 1)) % pe
            for idx in range(i0, n_slots, pe):
                q_shear[idx] //= q
                if e == 1:
                    factors[idx].append((q, 1))
                else:
                    factors[idx][-1] = (q, e)
            pe *= q
            e += 1

    out: List[Dict[str, object]] = []
    for idx in range(n_slots):
        u = A + 2 * idx
        rem = q_shear[idx]
        if rem > 1:
            factors[idx].append((rem, 1))
        fac = tuple(factors[idx])
        k = j = j0 = ell = s = B_amp = 0
        R = S = C = 1
        for p, e in fac:
            if e == 1:
                R *= p
                k += 1
            elif (e & 1) == 0:
                b_i = e // 2
                S *= p ** b_i
                j += 1
                j0 += 1
                B_amp += b_i
            else:
                b_i = (e - 3) // 2
                C *= p
                ell += 1
                if b_i > 0:
                    S *= p ** b_i
                    j += 1
                    s += 1
                    B_amp += b_i
        assert R * (S * S) * (C * C * C) == u
        sp13 = classify_13_species(k, j0, ell, s, B_amp)
        pure_pk = f"Pure P-{k}" if sp13 == "P-B" else None
        out.append({
            "u": u,
            "factors": fac,
            "species_13": sp13,
            "pure_pk": pure_pk,
            "indexed_tag": f"P{k}/SQ{j}(j0={j0})/C{ell}[s{s};B{B_amp}]",
            "lpf": fac[0][0],
            "gpf": fac[-1][0],
            "cofactor_m": u // fac[-1][0],
        })
    return out


# ============================================================================
# 2. Step 1 & 2: Precompute 3D Spaces & Audit Gap-282 T_37=52 -> B_37=43
# ============================================================================

def audit_gap282_burau_and_gpf(out_dir: Path) -> Dict[str, object]:
    p_lo = 436_273_009
    p_hi = 436_273_291
    A = p_lo + 2
    B = p_hi - 2
    Q = 37
    S_sqrt = math.isqrt(B)
    C3_cbrt = integer_cbrt_floor(B)

    # Verify single square shell via linear difference of squares (no poly expansion)
    shell_span = linear_diff_of_squares(S_sqrt + 1, S_sqrt)
    assert S_sqrt * S_sqrt < A <= B < S_sqrt * S_sqrt + shell_span

    primes_sqrt = wave_horizon_primes(S_sqrt + 100)
    primes_le_S = [p for p in primes_sqrt if p <= S_sqrt]
    q_next_C3 = next(p for p in primes_sqrt if p > C3_cbrt)

    decomposed = decompose_odd_window_5iber(A, B, primes_le_S)
    assert len(decomposed) == 140

    # 3D Space A (Commuting Burau-TDM Projector & Coalescence Energy)
    # Track survivor steps and quadratic energy E = sum(Delta_i^2)
    survivors_Q37 = [d for d in decomposed if d["lpf"] > Q]
    survivors_C3 = [d for d in decomposed if d["lpf"] > C3_cbrt]

    # Compute Burau step-coalescence energy from Q=37 -> C_3=758 -> S=20887
    pts_Q37 = [p_lo] + [d["u"] for d in survivors_Q37] + [p_hi]
    deltas_Q37 = [pts_Q37[i + 1] - pts_Q37[i] for i in range(len(pts_Q37) - 1)]
    energy_Q37 = sum(d * d for d in deltas_Q37)

    pts_C3 = [p_lo] + [d["u"] for d in survivors_C3] + [p_hi]
    deltas_C3 = [pts_C3[i + 1] - pts_C3[i] for i in range(len(pts_C3) - 1)]
    energy_C3 = sum(d * d for d in deltas_C3)

    #Sequential step coalescence check: (d1 + d2)^2 - (d1^2 + d2^2) = 2*d1*d2
    cur_pts = list(pts_Q37)
    coalescence_gain_to_C3 = 0
    for d in survivors_Q37:
        if d["lpf"] <= C3_cbrt:
            u_val = d["u"]
            idx = cur_pts.index(u_val)
            d1 = cur_pts[idx] - cur_pts[idx - 1]
            d2 = cur_pts[idx + 1] - cur_pts[idx]
            coalescence_gain_to_C3 += 2 * d1 * d2
            cur_pts.pop(idx)
    assert energy_Q37 + coalescence_gain_to_C3 == energy_C3

    # Commuting Projector Trace on R_37
    prime_hits_on_R37: Dict[int, List[int]] = defaultdict(list)
    slot_records: List[SlotComparisonRecord] = []
    overlap_by_species: Counter[str] = Counter()
    multiplicity_hist: Counter[int] = Counter()

    for d in decomposed:
        u = d["u"]
        surv_37 = d["lpf"] > Q
        surv_c3 = d["lpf"] > C3_cbrt
        owners_gt37 = tuple(
            p for p, _ in d["factors"] if Q < p <= S_sqrt
        )
        if surv_37:
            for p in owners_gt37:
                prime_hits_on_R37[p].append(u)
            mult = len(owners_gt37)
            ov = mult - 1
            multiplicity_hist[mult] += 1
            if ov > 0:
                key = d["pure_pk"] if d["pure_pk"] else d["species_13"]
                overlap_by_species[key] += ov
        else:
            mult = 0
            ov = 0

        slot_records.append(
            SlotComparisonRecord(
                u=u,
                offset_from_p=u - p_lo,
                species_13=d["species_13"],
                pure_pk=d["pure_pk"],
                indexed_tag=d["indexed_tag"],
                factors=d["factors"],
                lpf=d["lpf"],
                gpf=d["gpf"],
                quotient_cofactor_m=d["cofactor_m"],
                survives_Q37=surv_37,
                survives_C3=surv_c3,
                active_owners_gt37_le_sqrtB=owners_gt37,
                projector_multiplicity_T37=mult,
                overlap_contribution=ov,
            )
        )

    T_37 = sum(len(v) for v in prime_hits_on_R37.values())
    B_37 = len(survivors_Q37)
    total_overlaps = T_37 - B_37

    assert B_37 == 43, f"Expected |R_37| = 43, got {B_37}"
    assert T_37 == 52, f"Expected T_37 = 52, got {T_37}"
    assert total_overlaps == 9, f"Expected 9 overlaps, got {total_overlaps}"
    assert overlap_by_species["Pure P-2"] == 0, "Pure P-2 must have 0 overlaps!"

    # Verify Post-Cube-Root Commuting Burau Orthogonality on R_{C3}
    post_c3_hits: Dict[int, List[int]] = defaultdict(list)
    for d in survivors_C3:
        assert d["pure_pk"] == "Pure P-2", f"Expected Pure P-2 in R_C3, got {d}"
        owners_post_c3 = [p for p, _ in d["factors"] if C3_cbrt < p <= S_sqrt]
        assert len(owners_post_c3) == 1, "Orthogonality violated in R_C3!"
        post_c3_hits[owners_post_c3[0]].append(d["u"])
        assert S_sqrt < d["gpf"] <= B // q_next_C3

    T_C3_on_RC3 = sum(len(v) for v in post_c3_hits.values())
    B_C3_on_RC3 = len(survivors_C3)
    assert T_C3_on_RC3 == B_C3_on_RC3 == 22, (
        f"Expected T_C3_on_RC3 == B_C3_on_RC3 == 22, got {T_C3_on_RC3}, {B_C3_on_RC3}"
    )

    # Resonant chords Delta u = 2*k*q in R_37
    resonant_chords = {
        str(p): {
            "hits": hits,
            "chord_diffs": [hits[i + 1] - hits[i] for i in range(len(hits) - 1)],
            "k_multipliers": [
                (hits[i + 1] - hits[i]) // (2 * p) for i in range(len(hits) - 1)
            ],
        }
        for p, hits in sorted(prime_hits_on_R37.items())
        if len(hits) >= 2
    }

    # Write CSV slot-by-slot ledger
    csv_path = out_dir / "gap282_slot_by_slot_comparison.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow([
            "u",
            "offset_from_p",
            "species_13",
            "pure_pk",
            "indexed_tag",
            "lpf",
            "gpf",
            "quotient_cofactor_m",
            "survives_Q37",
            "survives_C3_758",
            "active_owners_gt37_le_sqrtB",
            "projector_multiplicity_T37",
            "overlap_contribution",
        ])
        for rec in slot_records:
            writer.writerow([
                rec.u,
                rec.offset_from_p,
                rec.species_13,
                rec.pure_pk or "",
                rec.indexed_tag,
                rec.lpf,
                rec.gpf,
                rec.quotient_cofactor_m,
                rec.survives_Q37,
                rec.survives_C3,
                ";".join(map(str, rec.active_owners_gt37_le_sqrtB)),
                rec.projector_multiplicity_T37,
                rec.overlap_contribution,
            ])

    summary = {
        "window": [A, B],
        "endpoints": [p_lo, p_hi],
        "gap_size": p_hi - p_lo,
        "odd_interior_slots": len(decomposed),
        "square_shell_S": S_sqrt,
        "linear_diff_of_squares_span": shell_span,
        "single_square_shell_verified": True,
        "cube_root_horizon_C3": C3_cbrt,
        "next_prime_above_C3": q_next_C3,
        "gpf_ceiling_on_RC3": B // q_next_C3,
        "R_37_survivors": B_37,
        "T_37_raw_projector_trace": T_37,
        "exact_overlap_T37_minus_B37": total_overlaps,
        "multiplicity_histogram_on_R37": dict(multiplicity_hist),
        "overlap_breakdown_by_species": dict(overlap_by_species),
        "resonant_chords_in_R37": resonant_chords,
        "R_C3_survivors_gt_758": B_C3_on_RC3,
        "T_C3_trace_on_RC3": T_C3_on_RC3,
        "post_cube_root_overlaps": T_C3_on_RC3 - B_C3_on_RC3,
        "burau_step_energy": {
            "E_at_Q37": energy_Q37,
            "coalescence_gain_2_d1_d2_to_C3": coalescence_gain_to_C3,
            "E_at_C3": energy_C3,
            "E_at_full_closure": (p_hi - p_lo) ** 2,
        },
    }

    json_path = out_dir / "gap282_t37_shrinkage_ledger.json"
    json_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    return summary


# ============================================================================
# 3. Step 3 & 4: Local Relative Gap Bound Sweep J(p_n) = [p_n + 2, p_n + 2H]
# ============================================================================

def sweep_local_relative_gap_windows(out_dir: Path) -> Dict[str, object]:
    """
    Tests the generalized local relative prime-gap formulation across primes p_n:
    At window width H(p_n) = ceil(c * (ln p_n)^2), compares:
      - |R_{C3}(J(p_n))| (slots surviving p <= floor(B^(1/3)))
      - Orthogonal Pure P-2 strikes from C_3 < p_1 <= floor(B^(1/2))
      - Exact prime count in J(p_n): pi(J) = |R_{C3}(J)| - N_{SQ-A}(R_{C3}) - T_{C3->S}(R_{C3})
    """
    test_primes = [101, 503, 1009, 5003, 10007, 50021, 100003, 436_273_009]
    max_B = max(p + 2 * int(math.ceil((math.log(p) ** 2))) + 20 for p in test_primes)
    primes_pool = wave_horizon_primes(math.isqrt(max_B) + 500)

    records = []
    for p_n in test_primes:
        H = max(4, int(math.ceil(1.0 * (math.log(p_n) ** 2))))
        A = p_n + 2
        B = p_n + 2 * H
        S = math.isqrt(B)
        C3 = integer_cbrt_floor(B)
        primes_le_S = [p for p in primes_pool if p <= S]

        decomposed = decompose_odd_window_5iber(A, B, primes_le_S)
        r_c3 = [d for d in decomposed if d["lpf"] > C3]
        sq_a_in_rc3 = sum(1 for d in r_c3 if d["species_13"] == "SQ-A")
        pure_p2_in_rc3 = sum(1 for d in r_c3 if d["pure_pk"] == "Pure P-2")
        primes_in_J = sum(1 for d in decomposed if d["species_13"] == "P-A")

        # Verify exact post-cube-root partition identity:
        # |R_{C3}(J)| == primes_in_J + sq_a_in_rc3 + pure_p2_in_rc3
        assert len(r_c3) == primes_in_J + sq_a_in_rc3 + pure_p2_in_rc3

        records.append({
            "p_n": p_n,
            "H_odd_slots": H,
            "window": [A, B],
            "C3_cbrt": C3,
            "S_sqrt": S,
            "R_C3_survivors": len(r_c3),
            "SQ_A_in_RC3": sq_a_in_rc3,
            "orthogonal_Pure_P2_in_RC3": pure_p2_in_rc3,
            "certified_primes_in_J": primes_in_J,
            "exact_partition_holds": True,
        })

    out_payload = {"relative_window_sweep": records}
    out_path = out_dir / "local_relative_gap_bound_sweep.json"
    out_path.write_text(json.dumps(out_payload, indent=2), encoding="utf-8")
    return out_payload


def main() -> None:
    parser = argparse.ArgumentParser(
        description="5UP Commuting Burau-TDM & GPF Cofactor Prime-Gap Research Engine"
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("5up_burau_gpf_gap_research"),
        help="Research output subdirectory",
    )
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    gap282_rep = audit_gap282_burau_and_gpf(args.out_dir)
    sweep_rep = sweep_local_relative_gap_windows(args.out_dir)

    print("=== STEP 1-5 RESEARCH VERIFICATION COMPLETE ===")
    print(
        f"Gap-282 [{gap282_rep['window'][0]}, {gap282_rep['window'][1]}]: "
        f"|R_37|={gap282_rep['R_37_survivors']}, T_37={gap282_rep['T_37_raw_projector_trace']}, "
        f"Overlaps={gap282_rep['exact_overlap_T37_minus_B37']} "
        f"({gap282_rep['overlap_breakdown_by_species']})"
    )
    print(
        f"Post-Cube-Root Orthogonality (C_3={gap282_rep['cube_root_horizon_C3']}): "
        f"|R_C3|={gap282_rep['R_C3_survivors_gt_758']}, "
        f"T_C3={gap282_rep['T_C3_trace_on_RC3']}, "
        f"Overlaps={gap282_rep['post_cube_root_overlaps']}, "
        f"GPF_max={gap282_rep['gpf_ceiling_on_RC3']}"
    )
    print(
        f"Burau Quadratic Step Energy: E(Q=37)={gap282_rep['burau_step_energy']['E_at_Q37']} "
        f"+ Coalescence(2*d1*d2)={gap282_rep['burau_step_energy']['coalescence_gain_2_d1_d2_to_C3']} "
        f"== E(C_3)={gap282_rep['burau_step_energy']['E_at_C3']}"
    )
    print(f"Logs written to: {args.out_dir.resolve()}")


if __name__ == "__main__":
    main()