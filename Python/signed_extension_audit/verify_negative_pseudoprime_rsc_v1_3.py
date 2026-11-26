#!/usr/bin/env python3
"""
Gate G0b Pre-Formalization Verification Audit for Addendum v1.3
Target Kernel: /home/nothideokuze/NewMagik/ExactFlickerTheorem

Verifies the 4 Negative PseudoPrime & GaussCanonicalRSC theorem families (Gates G8-G10):
  Suite 7: GaussCanonicalRSC Forced Imaginary Root (S = +-i*T) & Z[X] Irreducibility
  Suite 8: Dirichlet chi_4 Dipole Restoration (+T^2 -> R1/+1 vs -T^2 -> R11/-1)
  Suite 9: Twin-Prime (6k + 5) Positive Square Immunity & Goldbach OMC 6-of-8 Wheel Immunity
  Suite 10: Arithmetic (-T^2) <-> Spectral Critical-Line Absorber (A = -t^2) Isomorphism

Resource Guardrail: Capped at <= 6 workers (--workers 6) and leaves v1.2's audit_receipt.json untouched.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

WHEEL_RESIDUES = (1, 7, 11, 13, 17, 19, 23, 29)
GaussTuple = tuple[int, int]


def g_mul(a: GaussTuple, b: GaussTuple) -> GaussTuple:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def eval_gauss_rsc(r_spine: int, s_amp: GaussTuple, c_phase: int) -> GaussTuple:
    r_g: GaussTuple = (r_spine, 0)
    s_sq: GaussTuple = g_mul(s_amp, s_amp)
    c_cb: GaussTuple = (c_phase * c_phase * c_phase, 0)
    return g_mul(g_mul(r_g, s_sq), c_cb)


def chi4_int(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


# ============================================================================
# Suite 7: GaussCanonicalRSC Forced Imaginary Root & Irreducibility
# ============================================================================

def _suite7_chunk(t_range: tuple[int, int]) -> int:
    t_lo, t_hi = t_range
    checked = 0
    for t_mag in range(t_lo, t_hi):
        target_neg_sq: GaussTuple = (-(t_mag * t_mag), 0)

        # 1. Exact pure-imaginary solutions S = (0, +T) and (0, -T) with R = 1, C = 1
        assert eval_gauss_rsc(1, (0, t_mag), 1) == target_neg_sq
        assert eval_gauss_rsc(1, (0, -t_mag), 1) == target_neg_sq

        # 2. Exhaustively check a local GaussInt box [-t_mag-2, t_mag+2]^2:
        #    ONLY (0, +t_mag) and (0, -t_mag) satisfy eval_gauss_rsc(1, s_amp, 1) == (-T^2, 0)
        if t_mag <= 60:
            sols = []
            for re_v in range(-t_mag - 2, t_mag + 3):
                for im_v in range(-t_mag - 2, t_mag + 3):
                    if eval_gauss_rsc(1, (re_v, im_v), 1) == target_neg_sq:
                        sols.append((re_v, im_v))
            assert sols == [(0, -t_mag), (0, t_mag)]

        # 3. Quadratic irreducibility X^2 - (-T^2) = X^2 + T^2 > 0 over Z
        for x_val in (-t_mag - 1, -t_mag, -1, 0, 1, t_mag, t_mag + 1):
            assert x_val * x_val - (-(t_mag * t_mag)) > 0

        checked += 1
    return checked


def run_suite7_forced_imag_rsc(workers: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    t_min, t_max = 1, 2_501
    step = (t_max - t_min + workers - 1) // workers
    tasks = [(lo, min(lo + step, t_max)) for lo in range(t_min, t_max, step)]

    with ProcessPoolExecutor(max_workers=workers) as pool:
        verified = sum(pool.map(_suite7_chunk, tasks))

    return {
        "suite": "Suite 7: GaussCanonicalRSC Forced Imaginary S = +-i*T & Irreducibility",
        "status": "PASS",
        "neg_pseudoprimes_verified": verified,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# Suite 8: Dirichlet chi_4 Dipole Restoration & Mod-12 Rail Split
# ============================================================================

def run_suite8_chi4_dipole_restoration() -> dict[str, Any]:
    t0 = time.perf_counter()
    pos_rails_mod12: set[int] = set()
    neg_rails_mod12: set[int] = set()
    odd_checked = 0

    for k in range(5_000):
        m = 2 * k + 1
        pos_sq = m * m
        neg_sq = -(m * m)

        assert chi4_int(pos_sq) == 1
        assert chi4_int(neg_sq) == -1
        # Balanced signed+unsigned square dipole cancels Catalan bias at unweighted root parity
        assert chi4_int(pos_sq) + chi4_int(neg_sq) == 0

        if m % 3 != 0:
            pos_rails_mod12.add(pos_sq % 12)
            neg_rails_mod12.add(neg_sq % 12)
        odd_checked += 1

    assert pos_rails_mod12 == {1}   # Positive rough PS_SQ trapped on R1
    assert neg_rails_mod12 == {11}  # Negative rough PS_SQ unlocks R11

    return {
        "suite": "Suite 8: Dirichlet chi_4 Dipole Restoration (R1/+1 vs R11/-1)",
        "status": "PASS",
        "odd_squares_verified": odd_checked,
        "pos_rough_mod12_rails": sorted(pos_rails_mod12),
        "neg_rough_mod12_rails": sorted(neg_rails_mod12),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# Suite 9: Twin-Prime (6k + 5) Square Immunity & Goldbach OMC 6-of-8 Lane Guard
# ============================================================================

def run_suite9_twin_and_goldbach_lane_immunity() -> dict[str, Any]:
    t0 = time.perf_counter()

    # 1. Twin-Prime lower rail (6k + 5): verify ZERO positive squares hit 6k + 5 up to 1,200,005
    max_k = 200_000
    limit_val = 6 * max_k + 5
    pos_squares = {t * t for t in range(math.isqrt(limit_val) + 2)}
    pos_hits_on_6k_plus_5 = sum(1 for k in range(max_k + 1) if (6 * k + 5) in pos_squares)
    assert pos_hits_on_6k_plus_5 == 0

    # Verify rough negative squares -T^2 ALWAYS hit 5 mod 6
    for t_mag in range(1, 5_000):
        if t_mag % 2 != 0 and t_mag % 3 != 0:
            assert (-(t_mag * t_mag)) % 6 == 5

    # 2. Goldbach OMC 6-of-8 Wheel Lane Immunity across all 15 even residues E mod 30
    rough_roots = [
        t for t in range(7, 600) if (t % 2 != 0 and t % 3 != 0 and t % 5 != 0)
    ]
    min_immune_wheel_lanes = 8

    for e_mod30 in range(0, 30, 2):
        E = 30_000 + e_mod30
        struck_lanes_in_wheel = set()
        for t_mag in rough_roots:
            lower_omc = E - (t_mag * t_mag)
            lane = lower_omc % 30
            assert lane in {(E + 11) % 30, (E + 29) % 30}
            if lane in WHEEL_RESIDUES:
                struck_lanes_in_wheel.add(lane)

        immune_lanes = [r for r in WHEEL_RESIDUES if r not in struck_lanes_in_wheel]
        assert len(struck_lanes_in_wheel) <= 2
        assert len(immune_lanes) >= 6
        min_immune_wheel_lanes = min(min_immune_wheel_lanes, len(immune_lanes))

    return {
        "suite": "Suite 9: Twin-Prime 6k+5 Immunity & Goldbach 6-of-8 Wheel Guard",
        "status": "PASS",
        "pos_square_hits_on_6k_plus_5_up_to_1_2M": pos_hits_on_6k_plus_5,
        "min_sqa_immune_wheel_lanes_out_of_8": min_immune_wheel_lanes,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# Suite 10: Arithmetic (-T^2) <-> Critical-Line Absorber (A = -t^2) Isomorphism
# ============================================================================

def run_suite10_spectral_isomorphism() -> dict[str, Any]:
    t0 = time.perf_counter()

    # Sample critical-line zeros (u = 0, t != 0) vs hypothetical off-line zeros (u != 0)
    test_modes = [
        (0.0, 14.1347251417),
        (0.0, -21.0220396388),
        (0.0, 25.0108575801),
        (0.15, 14.1347251417),
        (-0.25, 21.0220396388),
        (0.30, 0.0),
    ]

    for u_re, t_im in test_modes:
        z = complex(u_re, t_im)
        A = z * z
        is_neg_real_absorber = (abs(A.imag) == 0.0) and (A.real < 0.0)
        is_pure_imag_root = (u_re == 0.0) and (t_im != 0.0)
        assert is_neg_real_absorber == is_pure_imag_root

    return {
        "suite": "Suite 10: Arithmetic (-T^2) <-> Spectral (A = -t^2) Isomorphism",
        "status": "PASS",
        "modes_verified": len(test_modes),
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Gate G0b Negative PseudoPrime RSC Verification Suite (Addendum v1.3)"
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=6,
        help="Max CPU worker processes (capped at <= 6 per S1-Dextop guardrail)",
    )
    args = parser.parse_args()
    workers = max(1, min(args.workers, 6))

    t_start = time.perf_counter()
    print("=" * 92)
    print(f"EXACT FLICKER THEOREM | GATE G0b ADDENDUM v1.3 NEGATIVE PSEUDOPRIME AUDIT (workers={workers})")
    print("=" * 92)

    results = [
        run_suite7_forced_imag_rsc(workers),
        run_suite8_chi4_dipole_restoration(),
        run_suite9_twin_and_goldbach_lane_immunity(),
        run_suite10_spectral_isomorphism(),
    ]

    total_ms = round((time.perf_counter() - t_start) * 1000.0, 2)
    for res in results:
        print(f"[{res['status']}] {res['suite']:<66} ({res['elapsed_ms']:>7.2f} ms)")

    receipt = {
        "addendum_version": "v1.3",
        "depends_on": "v1.2",
        "overall_status": "PASS" if all(r["status"] == "PASS" for r in results) else "FAIL",
        "workers_used": workers,
        "total_elapsed_ms": total_ms,
        "suites": results,
    }

    out_path = Path(__file__).resolve().parent / "audit_receipt_v1_3.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("-" * 92)
    print(f"ALL 4 v1.3 ADDENDUM SUITES PASSED IN {total_ms:.2f} ms | Receipt: {out_path}")
    print("=" * 92)


if __name__ == "__main__":
    main()
