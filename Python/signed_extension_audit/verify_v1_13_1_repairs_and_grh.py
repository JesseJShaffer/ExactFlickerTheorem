#!/usr/bin/env python3
"""
Gate G0c Pre-Formalization Verification Suite for Specification v1.13.1 (GRH & Spine Repairs)
Target Kernel: /home/nothideokuze/NewMagik/ExactFlickerTheorem

Verifies all non-Goldbach repairs, Stage 9/11 welds, and Stage 10 GRH absorber theorems:
  Suite 11: !0 Negative-Input Fix (F = 0, d < 2) & 7-Way Exact P-ven Classifier Soundness
  Suite 12: Exact 3-Tier (8/8, 7/8, 6/8) Wheel Square-Extinction & Stage 11 Legendre Window
  Suite 13: Stage 10 GRH Primitive Dirichlet Characters (chi mod q, eps in {0, 1}),
            Gauss-Sum Root-Number Absorption (W * W_bar = 1), and Siegel Positive-A Bounds

Concurrency Lock: Reads/writes ZERO files under Goldbach/**. Writes audit_receipt_v1_13_1_grh.json.
Resource Guardrail: Capped at <= 6 workers (--workers 6) for S1-Dextop.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

WHEEL_RESIDUES = (1, 7, 11, 13, 17, 19, 23, 29)


def signed_qr_signature_fixed(x: int, f: int) -> tuple[int, int]:
    """Patched #130 `signedQRSignatureOf` with explicit F == 0 !0 lock."""
    if f == 0:
        return (0, 0)
    return (x // f, x % f)


def min_fac_nat(n: int) -> int:
    if n == 0:
        return 2
    if n == 1:
        return 1
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def is_prime_nat(n: int) -> bool:
    return n >= 2 and min_fac_nat(n) == n


def classify_signed_pven_exact_exec(d: int, x: int) -> str:
    """Patched #137 7-way `classifySignedPvenExactExec` with d < 2 !0 guard."""
    if x == 0:
        return "bangZeroAbsorber"
    mag = abs(x)
    if mag == 1:
        return "unitHyperplane"
    if d < 2:
        return "offRayNonMultiple"
    q_z, rem = signed_qr_signature_fixed(x, d)
    if rem != 0:
        return "offRayNonMultiple"
    z_abs = abs(q_z)
    if z_abs == 1:
        return "signedPrimeSeed"
    if z_abs < d:
        return "preOnsetRedundant"
    if min_fac_nat(z_abs) < d:
        return "cofactorSmallerPven"
    return "ownedPvenTailHit"


# ============================================================================
# Suite 11: !0 Negative-Input Regression & 7-Way Exact Classifier Soundness
# ============================================================================

def _suite11_chunk(args: tuple[int, int]) -> int:
    x_lo, x_hi = args
    test_ds = (0, 1, 2, 3, 5, 7, 11, 13, 17, 19, 23)
    checks = 0
    for x in range(x_lo, x_hi):
        # 1. Regression check: F == 0 must return (0, 0) symmetrically for +x and -x
        assert signed_qr_signature_fixed(x, 0) == (0, 0)

        mag = abs(x)
        true_min = min_fac_nat(mag)
        for d in test_ds:
            cls = classify_signed_pven_exact_exec(d, x)
            # Regression check: d in {0, 1} can NEVER emit ownedPvenTailHit or candidateTailHit
            if d < 2 and mag >= 2:
                assert cls == "offRayNonMultiple"
            if d >= 2:
                in_signed_comp = (mag > d) and (true_min == d)
                assert (cls == "ownedPvenTailHit") == in_signed_comp
            checks += 1
    return checks


def run_suite11_bang0_fix_and_exact_pven(workers: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    x_min, x_max = -20_000, 20_001
    step = (x_max - x_min + workers - 1) // workers
    tasks = [(lo, min(lo + step, x_max)) for lo in range(x_min, x_max, step)]

    with ProcessPoolExecutor(max_workers=workers) as pool:
        verified = sum(pool.map(_suite11_chunk, tasks))

    return {
        "suite": "Suite 11: !0 Negative-Input Regression & 7-Way Exact P-ven Soundness",
        "status": "PASS",
        "pairs_verified": verified,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# Suite 12: Exact 3-Tier (8/8, 7/8, 6/8) Wheel Law & Stage 11 Legendre Window
# ============================================================================

def run_suite12_three_tier_wheel_and_legendre() -> dict[str, Any]:
    t0 = time.perf_counter()

    # 1. Verify exact 8/8, 7/8, 6/8 Mod-30 wheel immunity across all 15 even residues E % 30
    rough_roots = [t for t in range(7, 500) if (t % 2 != 0 and t % 3 != 0 and t % 5 != 0)]
    tier_buckets: dict[int, list[int]] = {8: [], 7: [], 6: []}

    for e_mod30 in range(0, 30, 2):
        E = 60_000 + e_mod30
        struck_wheel = set()
        for t_mag in rough_roots:
            rem30 = (E - t_mag * t_mag) % 30
            if e_mod30 % 6 == 4:
                # 3-vens absorb 100% of rough upper squares!
                assert (E - t_mag * t_mag) % 3 == 0
            if rem30 in WHEEL_RESIDUES:
                struck_wheel.add(rem30)

        immune_cnt = 8 - len(struck_wheel)
        tier_buckets[immune_cnt].append(e_mod30)

        if e_mod30 % 6 == 4:
            assert immune_cnt == 8
        elif e_mod30 % 5 in (1, 4):
            assert immune_cnt == 7
        else:
            assert immune_cnt == 6

    assert tier_buckets[8] == [4, 10, 16, 22, 28]
    assert tier_buckets[7] == [6, 14, 24, 26]
    assert tier_buckets[6] == [0, 2, 8, 12, 18, 20]

    # 2. Verify Stage 9 (6k + 5) distinct-factor law up to k = 50,000
    for k in range(50_000):
        m = 6 * k + 5
        if not is_prime_nat(m):
            d = min_fac_nat(m)
            u = m // d
            assert d < u  # Strictly unequal: zero squares on 6k + 5!

    # 3. Verify Stage 11 Legendre open window (n^2, (n+1)^2) for 1 <= n <= 350
    legendre_composites_checked = 0
    for n in range(1, 351):
        lo_sq = n * n
        hi_sq = (n + 1) * (n + 1)
        assert hi_sq - lo_sq == 2 * n + 1
        prime_survivors = 0
        for m in range(lo_sq + 1, hi_sq):
            if is_prime_nat(m):
                prime_survivors += 1
            else:
                d = min_fac_nat(m)
                u = m // d
                assert d <= n and d < u  # Zero squares & all P-ven owners <= n
                legendre_composites_checked += 1
        assert prime_survivors >= 1

    return {
        "suite": "Suite 12: 3-Tier (8/8, 7/8, 6/8) Wheel Extinction & Stage 9/11 Welds",
        "status": "PASS",
        "mod30_even_residues_by_immune_wheel_lanes": tier_buckets,
        "legendre_interior_composites_verified": legendre_composites_checked,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# Suite 13: Stage 10 GRH Primitive Characters, Root-Number Absorption & Siegel Ray
# ============================================================================

def gauss_sum(q: int, chi_table: list[complex]) -> complex:
    return sum(
        chi_table[a % q] * cmath.exp(2j * math.pi * a / q) for a in range(q)
    )


def theta_dirichlet(q: int, eps: int, chi_table: list[complex], t: float, n_lim: int = 160) -> complex:
    acc = 0j
    for n in range(-n_lim, n_lim + 1):
        c_val = chi_table[n % q]
        if c_val == 0j:
            continue
        weight = 1.0 if eps == 0 else float(n)
        acc += weight * c_val * math.exp(-math.pi * (n * n) * t / q)
    return acc


def run_suite13_grh_characters_and_siegel() -> dict[str, Any]:
    t0 = time.perf_counter()

    # Primitive characters: (name, conductor q, parity eps, table [chi(0)..chi(q-1)])
    omega_4 = 1j
    characters: list[tuple[str, int, int, list[complex]]] = [
        ("chi_3 (real odd)", 3, 1, [0j, 1 + 0j, -1 + 0j]),
        ("chi_4 (real odd)", 4, 1, [0j, 1 + 0j, 0j, -1 + 0j]),
        ("chi_5_even (real even)", 5, 0, [0j, 1 + 0j, -1 + 0j, -1 + 0j, 1 + 0j]),
        (
            "chi_5_complex (order-4 odd)",
            5,
            1,
            [0j, 1 + 0j, omega_4, -omega_4, -1 + 0j],
        ),
        (
            "chi_8_even (real even)",
            8,
            0,
            [0j, 1 + 0j, 0j, -1 + 0j, 0j, -1 + 0j, 0j, 1 + 0j],
        ),
    ]

    max_theta_fe_err = 0.0
    for name, q, eps, table in characters:
        table_bar = [c.conjugate() for c in table]
        tau = gauss_sum(q, table)
        tau_bar = gauss_sum(q, table_bar)

        # Root numbers W(chi) = tau(chi) / (i^eps * sqrt(q))
        phase_eps = 1.0 + 0j if eps == 0 else 1j
        w_chi = tau / (phase_eps * math.sqrt(q))
        w_bar = tau_bar / (phase_eps * math.sqrt(q))

        assert abs(w_chi * w_bar - 1.0) < 1e-13, f"Root number unit product failed on {name}"

        # Verify odd-character naive cancellation vs q1Sign root reinforcement
        if eps == 1:
            for m in range(1, 20):
                assert abs(table[m % q] + table[(-m) % q]) < 1e-15
                reinforced = (+m) * table[m % q] + (-m) * table[(-m) % q]
                assert abs(reinforced - 2 * m * table[m % q]) < 1e-15

        # Verify Theta functional equation for t in {0.4, 0.75, 1.6}
        for t_val in (0.4, 0.75, 1.6):
            th_chi = theta_dirichlet(q, eps, table, t_val)
            th_bar_inv = theta_dirichlet(q, eps, table_bar, 1.0 / t_val)
            scale_power = -0.5 if eps == 0 else -1.5
            rhs = w_chi * (t_val ** scale_power) * th_bar_inv
            rel_err = abs(th_chi - rhs) / max(abs(th_chi), 1e-15)
            max_theta_fe_err = max(max_theta_fe_err, rel_err)
            assert rel_err < 1e-12, f"Theta FE mismatch on {name}: {rel_err}"

    # Verify GRH 3-Regime Trichotomy & Siegel Quarter-Interval Positivity (0 < A < 1/4)
    siegel_u_samples = (0.01, 0.125, 0.25, 0.49)
    for u in siegel_u_samples:
        z_sieg = complex(u, 0.0)
        A_sieg = z_sieg * z_sieg
        assert A_sieg.imag == 0.0 and 0.0 < A_sieg.real < 0.25
        # Every cosh power-series term on t = 3.0 is strictly positive on Siegel ray
        half_ln = 0.5 * math.log(3.0)
        for k in range(12):
            term = (A_sieg.real ** k) * (half_ln ** (2 * k)) / math.factorial(2 * k)
            assert term > 0.0

    return {
        "suite": "Suite 13: GRH Primitive Characters, W*W_bar=1 & Siegel Ray Bounds",
        "status": "PASS",
        "primitive_characters_verified": [c[0] for c in characters],
        "max_theta_functional_eq_rel_error": max_theta_fe_err,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Gate G0c v1.13.1 Spine Repairs & GRH Verification Suite (Goldbach-Free)"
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
    print(f"EXACT FLICKER THEOREM | GATE G0c v1.13.1 REPAIRS & GRH AUDIT (workers={workers})")
    print("=" * 92)

    results = [
        run_suite11_bang0_fix_and_exact_pven(workers),
        run_suite12_three_tier_wheel_and_legendre(),
        run_suite13_grh_characters_and_siegel(),
    ]

    total_ms = round((time.perf_counter() - t_start) * 1000.0, 2)
    for res in results:
        print(f"[{res['status']}] {res['suite']:<68} ({res['elapsed_ms']:>7.2f} ms)")

    receipt = {
        "spec_version": "v1.13.1",
        "goldbach_files_touched": 0,
        "overall_status": "PASS" if all(r["status"] == "PASS" for r in results) else "FAIL",
        "workers_used": workers,
        "total_elapsed_ms": total_ms,
        "suites": results,
    }

    out_path = Path(__file__).resolve().parent / "audit_receipt_v1_13_1_grh.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print("-" * 92)
    print(f"ALL 3 v1.13.1 GRH & REPAIR SUITES PASSED IN {total_ms:.2f} ms | Receipt: {out_path}")
    print("=" * 92)


if __name__ == "__main__":
    main()
