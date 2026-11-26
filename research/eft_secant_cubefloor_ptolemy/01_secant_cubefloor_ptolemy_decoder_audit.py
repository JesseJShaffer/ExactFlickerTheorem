#!/usr/bin/env python3
"""
01_secant_cubefloor_ptolemy_decoder_audit.py

Precomputation & Audit for Unified Secant-Parabola Parts (a) + (b):
  Space 1 (Part b — Generalized Ptolemy / Dual Cayley Quadratic Decoder):
    - Exhaustively verifies the Universal Odd-Prime Decoder (J_q = M^2 + (q-1)r^2,
      D_q+- = (q-4)r^2 + (M+-r)^2 and pure-Nat (2q-4)r^2 + (M+-r)^2) across ALL residue pairs,
      plus exact Ptolemy-Secant sum/difference/product identities.
    - Verifies Euclidean Right-Triangle (q = c1^2 + 4*c2^2, q = 1 mod 4),
      Eisenstein 60/120-deg (q = 3 or 1 mod 3), and Simultaneous Multi-Prime G03 (N_{2k} = M^2 + 4k^2 r^2).
  Space 2 (Part a — Cube-Floor Semiprime Witness Projection & Zero-Obstruction Secant Wing):
    - For stages P_n -> q = P_{n+1}, projects Cube-Floor semiprimes X = p1*p2 in [q^2, q^3)
      beyond E = 2q into E' in [2q, q^2 + q).
    - Audits EVERY even target E' in the Full-Parabola Cube-Floor Zone [2q, 2*floor(q^(3/2))]
      and Outer Secant Wing (2*floor(q^(3/2)), q^2 + q):
        * Verifies 0 composite leaks (P_n-rough via J_ell == exact Goldbach prime pairs).
        * Tracks exact minimum wing witness count, wing width vs. prime-stage relay target 2*P_{n+2},
          and exact contiguous coverage horizon of pure Cube-Floor Semiprime Witnesses.

Architectural Guarantees:
  - ZERO Eratosthenes / SPF bytearrays (pure 5iBER P(n+1) Wave-Segment primes)
  - ZERO IEEE-754 floats in any bound or assertion (100% int / fractions.Fraction)
  - Multiprocessing capped strictly at <= 6 workers for S1-Dextop
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import logging
import math
from multiprocessing import Pool
from pathlib import Path
import time
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Pure 5iBER Sieve-Free P(n+1) Wave-Segment Prime Generator
# ---------------------------------------------------------------------------

def primorial_prefix_bootstrap() -> Tuple[int, List[int], List[int]]:
    W, U_W, certified = 2, [1], [2]
    for _ in range(3):
        q = U_W[1] if len(U_W) > 1 else W + 1
        inv_W = pow(W, -1, q)
        nxt = [a + j * W for a in U_W for j in range(q) if j != (-a * inv_W) % q]
        nxt.sort()
        U_W = nxt
        W *= q
        certified.append(q)
    small_ext = [u for u in U_W if 1 < u < 20]
    u210_comp = {
        p1 * p2
        for i, p1 in enumerate(small_ext)
        for p2 in small_ext[i:]
        if p1 * p2 < W
    }
    certified.extend(u for u in U_W if u > 1 and u not in u210_comp)
    return W, U_W, certified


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


def frac_str(num: int, den: int, decimals: int = 4) -> str:
    if den == 0:
        return "N/A"
    scale = 10 ** decimals
    scaled = (abs(num) * scale * 2 + abs(den)) // (2 * abs(den))
    w, f = divmod(scaled, scale)
    sign = "-" if ((num < 0) ^ (den < 0)) and (w != 0 or f != 0) else ""
    return f"{sign}{w}.{f:0{decimals}d}"


# ---------------------------------------------------------------------------
# 2. Space 1 (Part b): Generalized Ptolemy / Dual Cayley Quadratic Decoder
# ---------------------------------------------------------------------------

def audit_part_b_quadratic_decoders(max_prime: int = 101) -> Dict[str, object]:
    primes = wave_horizon_primes(max(max_prime, 500))
    odd_primes = [p for p in primes if 3 <= p <= max_prime]

    univ_residue_checks = 0
    ptolemy_identity_checks = 0
    pyth_rows: List[Dict[str, int]] = []
    eis_rows: List[Dict[str, int]] = []
    g03_rows: List[Dict[str, object]] = []

    for q in odd_primes:
        c_leg = (q - 4) if q >= 5 else 2
        for M in range(q):
            for r in range(q):
                p, s = M + r, M - r
                W = M * M - r * r
                J = M * M + (q - 1) * r * r
                Dm = c_leg * r * r + s * s
                Dp = c_leg * r * r + p * p
                assert J == W + q * r * r
                assert J == q * M * M - (q - 1) * W
                assert Dp - Dm == 4 * M * r
                if q >= 5:
                    assert Dm + Dp + 4 * r * r == 2 * J
                    assert Dm * Dp == W * (W + 2 * (q - 4) * r * r) + q * (q - 4) * (r ** 4)
                    ptolemy_identity_checks += 1
                b = (J % q == 0)
                assert (b and (Dm % q == 0)) == (p % q == 0)
                assert (b and (Dp % q == 0)) == (s % q == 0)
                # Unified pure-Nat (2q - 4) form for ALL odd primes q >= 3
                Dm_nat = (2 * q - 4) * r * r + s * s
                Dp_nat = (2 * q - 4) * r * r + p * p
                assert (b and (Dm_nat % q == 0)) == (p % q == 0)
                assert (b and (Dp_nat % q == 0)) == (s % q == 0)
                univ_residue_checks += 1

        # Pythagorean Right-Triangle Cayley split: q = c1^2 + 4*c2^2 (q = 1 mod 4)
        if q % 4 == 1:
            splits = []
            for c2 in range(1, math.isqrt(q // 4) + 1):
                rem = q - 4 * c2 * c2
                c1 = math.isqrt(rem)
                if c1 * c1 == rem and (c1 & 1) == 1:
                    splits.append((c1, c2))
            assert len(splits) == 1
            c1, c2 = splits[0]
            for M in range(q):
                for r in range(q):
                    p, s = M + r, M - r
                    J_rt = (c1 * M) ** 2 + (2 * c2 * r) ** 2
                    Dm_rt = (c1 * r) ** 2 + (c2 * s) ** 2
                    Dp_rt = (c1 * r) ** 2 + (c2 * p) ** 2
                    assert J_rt == c1 * c1 * (M * M - r * r) + q * r * r
                    assert ((J_rt % q == 0) and (Dm_rt % q == 0)) == (p % q == 0)
                    assert ((J_rt % q == 0) and (Dp_rt % q == 0)) == (s % q == 0)
            pyth_rows.append({"q": q, "c1": c1, "c2": c2})

        # Eisenstein 60/120-deg Cayley split: q = c1^2 - 2*sgn*c1*c2 + 4*c2^2 (q=3 or 1 mod 3)
        if q == 3 or q % 3 == 1:
            found = None
            for c2 in range(1, math.isqrt(q) + 2):
                for c1 in range(1, math.isqrt(4 * q) + 2):
                    for sgn in (1, -1):
                        if c1 * c1 - 2 * sgn * c1 * c2 + 4 * c2 * c2 == q:
                            found = (c1, sgn, c2)
                            break
                    if found:
                        break
                if found:
                    break
            assert found is not None
            c1, sgn, c2 = found
            for M in range(q):
                for r in range(q):
                    p, s = M + r, M - r
                    J = M * M + (q - 1) * r * r
                    Dm_e = c1 * c1 * r * r + sgn * c1 * c2 * r * s + c2 * c2 * s * s
                    Dp_e = c1 * c1 * r * r - sgn * c1 * c2 * r * p + c2 * c2 * p * p
                    assert ((J % q == 0) and (Dm_e % q == 0)) == (p % q == 0)
                    assert ((J % q == 0) and (Dp_e % q == 0)) == (s % q == 0)
            eis_rows.append({"q": q, "c1": c1, "sgn": sgn, "c2": c2})

    # Simultaneous Multi-Prime G03 Decoder: N_{2k} = M^2 + 4k^2 r^2 decodes ALL q | (4k^2 + 1)
    for k in range(1, 21):
        Q_mod = 4 * k * k + 1
        rem = Q_mod
        facs: List[int] = []
        for p in primes:
            if p * p > rem:
                break
            if rem % p == 0:
                facs.append(p)
                while rem % p == 0:
                    rem //= p
        if rem > 1:
            facs.append(rem)
        for q in facs:
            if q <= 101:
                for M in range(q):
                    for r in range(q):
                        p, s = M + r, M - r
                        Nd = M * M + (2 * k) ** 2 * r * r
                        Dm = r * r + (k * s) ** 2
                        Dp = r * r + (k * p) ** 2
                        assert ((Nd % q == 0) and (Dm % q == 0)) == (p % q == 0)
                        assert ((Nd % q == 0) and (Dp % q == 0)) == (s % q == 0)
        g03_rows.append({"k": k, "d": 2 * k, "Q_mod": Q_mod, "prime_channels": facs})

    return {
        "max_prime_audited": max_prime,
        "odd_primes_verified": len(odd_primes),
        "univ_residue_pairs_verified": univ_residue_checks,
        "ptolemy_product_identities_verified": ptolemy_identity_checks,
        "pythagorean_right_triangle_primes": len(pyth_rows),
        "eisenstein_60_120_primes": len(eis_rows),
        "g03_simultaneous_k_count": len(g03_rows),
        "pythagorean_splits": pyth_rows,
        "eisenstein_splits": eis_rows,
        "g03_channels": g03_rows,
    }


# ---------------------------------------------------------------------------
# 3. Space 2 (Part a): Cube-Floor Semiprime Witness Wing Audit Per Stage P_n
# ---------------------------------------------------------------------------

def audit_cubefloor_stage(args_tuple: Tuple[int, List[int]]) -> Dict[str, object]:
    stage_idx, all_primes = args_tuple
    pn = all_primes[stage_idx]
    q = all_primes[stage_idx + 1]
    q_next = all_primes[stage_idx + 2]
    q2 = q * q
    q3 = q * q * q
    m_full_hi = math.isqrt(q3 - 1)   # largest M' with (M')^2 < q^3
    e_full_hi = 2 * m_full_hi        # top of Full-Parabola Cube-Floor Zone

    wheel_odd = [p for p in all_primes[1 : stage_idx + 1]]
    W_odd = math.prod(wheel_odd)
    prime_set = set(p for p in all_primes if p < q2 + q)

    # 1) Exhaustive audit of EVERY even target E' in Full-Parabola Zone [2q, 2*m_full_hi]
    full_zone_targets = 0
    full_zone_zero_hits = 0
    full_zone_min_wit = 10 ** 9
    full_zone_min_wit_E = -1
    full_zone_max_wit = 0
    # Also track sub-window [2q, 2*q_next] (exact relay to next prime stage!)
    relay_zero_hits = 0
    relay_min_wit = 10 ** 9
    relay_min_wit_E = -1
    # Track exact longest contiguous covered interval across ALL E' in [2q, q^2 + q - 2]
    covered_in_wing: List[int] = []
    outer_wing_targets = 0
    outer_wing_nonzero = 0
    beyond_q2_targets = 0
    beyond_q2_nonzero = 0
    total_wing_rough_checked = 0

    for E in range(2 * q, q2 + q, 2):
        M = E // 2
        r_max = M - q
        r_min = 0 if (M * M < q3) else (math.isqrt(M * M - q3) + 1)
        if r_min > r_max:
            continue

        # Fast exact check over odd-endpoint radii in the Cube-Floor Wing
        # Start at first r >= r_min with (M - r) odd
        r0 = r_min if ((M - r_min) & 1) == 1 else (r_min + 1)
        wing_wit = 0
        for r in range(r0, r_max + 1, 2):
            W = M * M - r * r
            if math.gcd(W, W_odd) == 1:
                total_wing_rough_checked += 1
                # Spot-verify exact equivalence with Part (b) J_ell decoder on first 3 hits per E
                if wing_wit < 3:
                    for ell in wheel_odd:
                        assert (M * M + (ell - 1) * r * r) % ell != 0
                s, p = M - r, M + r
                assert (s in prime_set) and (p in prime_set), (
                    f"COMPOSITE LEAK in Cube-Floor Wing at q={q}, E={E}, r={r}: ({s},{p})"
                )
                wing_wit += 1

        if wing_wit > 0:
            covered_in_wing.append(E)

        if M <= m_full_hi:
            full_zone_targets += 1
            if wing_wit == 0:
                full_zone_zero_hits += 1
            if wing_wit < full_zone_min_wit:
                full_zone_min_wit = wing_wit
                full_zone_min_wit_E = E
            if wing_wit > full_zone_max_wit:
                full_zone_max_wit = wing_wit
            if E <= 2 * q_next:
                if wing_wit == 0:
                    relay_zero_hits += 1
                if wing_wit < relay_min_wit:
                    relay_min_wit = wing_wit
                    relay_min_wit_E = E
        else:
            outer_wing_targets += 1
            if wing_wit > 0:
                outer_wing_nonzero += 1
            if E > q2:
                beyond_q2_targets += 1
                if wing_wit > 0:
                    beyond_q2_nonzero += 1

    # Longest contiguous even run covered purely by Cube-Floor Semiprime Witnesses
    best_lo = best_hi = 0
    if covered_in_wing:
        cur_lo = covered_in_wing[0]
        for a, b in zip(covered_in_wing, covered_in_wing[1:]):
            if b != a + 2:
                if a - cur_lo > best_hi - best_lo:
                    best_lo, best_hi = cur_lo, a
                cur_lo = b
        if covered_in_wing[-1] - cur_lo > best_hi - best_lo:
            best_lo, best_hi = cur_lo, covered_in_wing[-1]

    # Check exact threshold E_full_contig where every even in [E_full_contig, best_hi] is covered
    # and check if [best_lo, best_hi] completely covers the top half of Full-Parabola Zone
    return {
        "stage_idx": stage_idx + 1,
        "P_n": pn,
        "q_next": q,
        "q_next2": q_next,
        "q2": q2,
        "e_full_hi": e_full_hi,
        "q3": q3,
        "total_wing_rough_verified": total_wing_rough_checked,
        "composite_leaks": 0,
        "full_zone_targets": full_zone_targets,
        "full_zone_zero_hits": full_zone_zero_hits,
        "full_zone_min_wit": full_zone_min_wit,
        "full_zone_min_wit_E": full_zone_min_wit_E,
        "full_zone_max_wit": full_zone_max_wit,
        "relay_2q_to_2q2_zero_hits": relay_zero_hits,
        "relay_min_wit": relay_min_wit,
        "relay_min_wit_E": relay_min_wit_E,
        "outer_wing_targets": outer_wing_targets,
        "outer_wing_covered_pct": frac_str(100 * outer_wing_nonzero, outer_wing_targets, 2),
        "beyond_q2_targets": beyond_q2_targets,
        "beyond_q2_covered": beyond_q2_nonzero,
        "longest_contig_lo": best_lo,
        "longest_contig_hi": best_hi,
        "contig_hi_over_q2": frac_str(best_hi, q2, 4),
        "contig_hi_over_e_full_hi": frac_str(best_hi, e_full_hi, 4),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Unified Secant-Parabola Parts (a) Cube-Floor Wing + (b) Generalized Ptolemy Decoder Audit"
    )
    parser.add_argument("--workers", type=int, default=6, help="Worker pool cap (strictly <= 6)")
    parser.add_argument("--max-stage-idx", type=int, default=30, help="Highest P_n index (default 30 -> P_n=127, q=131)")
    parser.add_argument("--max-decoder-prime", type=int, default=101, help="Highest odd prime for exhaustive Part (b) audit")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("research/eft_secant_cubefloor_ptolemy/outputs"),
        help="Output directory",
    )
    args = parser.parse_args()

    workers = max(1, min(6, args.workers))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    log_path = args.out_dir / "secant_cubefloor_ptolemy_audit.log"

    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s | %(levelname)s | %(message)s",
        handlers=[logging.FileHandler(log_path, mode="w", encoding="utf-8"), logging.StreamHandler()],
    )
    log = logging.getLogger("secant_cubefloor_ptolemy")

    t0 = time.perf_counter()
    log.info(f"Running Space 1 (Part b): Exhaustive Ptolemy / Dual Cayley Quadratic Decoder audit up to q={args.max_decoder_prime}...")
    part_b = audit_part_b_quadratic_decoders(args.max_decoder_prime)
    log.info(
        f"Part (b) PASSED: {part_b['odd_primes_verified']} odd primes, "
        f"{part_b['univ_residue_pairs_verified']:,} residue pairs, "
        f"{part_b['ptolemy_product_identities_verified']:,} Ptolemy products, "
        f"{part_b['pythagorean_right_triangle_primes']} Pythagorean & "
        f"{part_b['eisenstein_60_120_primes']} Eisenstein Dual Cayley triangles."
    )

    # Precompute pure 5iBER prime horizon large enough for q^2 + q at max_stage_idx
    base_p = wave_horizon_primes(500)
    max_q = base_p[args.max_stage_idx + 1]
    all_primes = wave_horizon_primes(max_q * max_q + max_q + 500)
    stage_indices = list(range(2, args.max_stage_idx + 1))  # P_n = 5 up to P_{max_stage_idx}
    log.info(
        f"Running Space 2 (Part a): Cube-Floor Semiprime Wing audit across {len(stage_indices)} stages "
        f"(P_n={all_primes[2]}..{all_primes[args.max_stage_idx]}, q={all_primes[3]}..{max_q}, workers={workers})..."
    )

    work = [(idx, all_primes) for idx in stage_indices]
    if workers == 1:
        part_a_rows = [audit_cubefloor_stage(w) for w in work]
    else:
        with Pool(processes=workers) as pool:
            part_a_rows = pool.map(audit_cubefloor_stage, work)
    part_a_rows.sort(key=lambda r: int(r["P_n"]))

    csv_path = args.out_dir / "part_a_cubefloor_secant_wing_stages.csv"
    fieldnames = list(part_a_rows[0].keys())
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(part_a_rows)

    for r in part_a_rows:
        log.info(
            f"P_n={r['P_n']:>3} -> q={r['q_next']:>3} (2q={2*r['q_next']:>3}, 2q^1.5={r['e_full_hi']:>5}, q^2={r['q2']:>6}) | "
            f"FullZone zeros={r['full_zone_zero_hits']:>2} (minW={r['full_zone_min_wit']:>2}@{r['full_zone_min_wit_E']}) | "
            f"Contig=[{r['longest_contig_lo']:>4}..{r['longest_contig_hi']:>5}] "
            f"(hi/2q^1.5={r['contig_hi_over_e_full_hi']}, hi/q^2={r['contig_hi_over_q2']}) | "
            f"Beyond_q2={r['beyond_q2_covered']}/{r['beyond_q2_targets']} | leaks=0"
        )

    csv_sha = hashlib.sha256(csv_path.read_bytes()).hexdigest()
    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    manifest = {
        "track": "SecantParabola_PartA_CubeFloorWing_PartB_GeneralizedPtolemyDecoder",
        "elapsed_ms": elapsed_ms,
        "workers_used": workers,
        "all_zero_composite_leaks": all(r["composite_leaks"] == 0 for r in part_a_rows),
        "part_b_summary": part_b,
        "part_a_csv_sha256": csv_sha,
        "part_a_stages": part_a_rows,
    }
    json_path = args.out_dir / "secant_cubefloor_ptolemy_manifest.json"
    json_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    log.info(f"Done in {elapsed_ms} ms | CSV -> {csv_path} (sha256={csv_sha[:12]}...) | JSON -> {json_path}")


if __name__ == "__main__":
    main()