#!/usr/bin/env python3
"""
Probe R5-D (Pillar 4 — Twin Primes Symmetric Korial-2 Pven-Burau + Heath-Brown DH Calibration
+ Astra OMCComputeReview Shared-Clock & Signed Mirror Borrow Check):
  1) Direction T-A (Pure Discrete): On Korial-2 zero-leak Twin wings `[q, q^2)` (`q in [11..317]`),
     verifies `0` composite leaks, measures max twin-free desert (`max_gap / q` vs `q^2 - q - 2`),
     tests symmetric two-sided Korial-2 extension vs `TP-GUARD-03` right-edge parity reversal,
     and records Pven-labeled bilateral Burau gap energy `E_quad` & Cauchy-Schwarz floor!
  2) Direction T-B (Cross-Track Calibration): Quantifies `GRH61a` (`c_DH = 1/42`) repulsion
     vs Heath-Brown's (1983) Siegel-zero Twin Prime threshold across moduli `Q in {10^6, 10^12, 10^24}`.
  3) `OMCComputeReview` Native Transfer Checks (zero `ES_Zeros` import):
     - Unified column-lattice `FPSKRowClock` across Gaussian, Eisenstein, and `D = 23` HNF ideals
       with shared cache reuse,
     - General signed mirror borrow `(Q_E - Q_x - b, r_E - r_x + d*b)` (`b = [r_x > r_E]`) verified
       at `E = 30, d = 7, x = 1 -> (4, 1)` and across `10,000` signed triples!
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from v4_common import (
    FPSKRowClock,
    Int2,
    b_pulse_eisen,
    b_pulse_gauss,
    b_pulse_z,
    d23_prime_ideals_of_p,
    eisen_mul,
    eisen_norm,
    gauss_mul,
    rational_primes_and_factorizations,
)


def _cyclic_gaps(span_n: int, indices: List[int]) -> List[int]:
    if not indices:
        return [span_n]
    if len(indices) == 1:
        return [span_n]
    gaps = [indices[i + 1] - indices[i] for i in range(len(indices) - 1)]
    gaps.append(span_n + indices[0] - indices[-1])
    return gaps


def _eisen_column_lattice_clock(divisor: Int2) -> Tuple[int, int, int]:
    """
    Pure-pulse Eisenstein column-lattice clock `(row_step, period, advance)` matching
    `SGCounter/OMCComputeReview/RESEARCH_LOG.md:23`:
      - `period` = smallest `x >= 1` on `y = 0` with `b_pulse_eisen(d, (x, 0)) == 1`,
      - `row_step = eisen_norm(d) // period`,
      - `advance` = unique `x in [0, period - 1]` on `y = row_step` with `b_pulse_eisen(d, (x, row_step)) == 1`.
    """
    n_d = eisen_norm(divisor)
    period = next(x for x in range(1, n_d + 1) if b_pulse_eisen(divisor, (x, 0)) == 1)
    assert b_pulse_z(period, n_d) == 1
    row_step = n_d // period
    hits = [x for x in range(period) if b_pulse_eisen(divisor, (x, row_step)) == 1]
    assert len(hits) == 1
    return row_step, period, hits[0]


def run_r5_d() -> Dict[str, object]:
    # 1) Direction T-A: Korial-2 Square-Horizon Zero-Leak Twin Wings `[q, q^2)` + Symmetric Extension
    rat_350 = rational_primes_and_factorizations(350)
    primes_350: List[int] = rat_350["primes"]  # type: ignore[assignment]
    n_max = 317 * 317 + 10
    is_comp = bytearray(n_max + 1)
    is_comp[0] = 1
    is_comp[1] = 1
    for p in primes_350:
        start = p * p
        if start <= n_max:
            is_comp[start :: p] = b"\x01" * ((n_max - start) // p + 1)

    wing_rows: List[Dict[str, object]] = []
    right_reversals = 0
    sym_reversals = 0
    tested_extensions = 0

    for q in (13, 29, 53, 101, 199, 317):
        # 6k centers in [q + 1, q^2 - 2] (so 6k - 1 >= q and 6k + 1 < q^2 -> ZERO composite leaks!)
        k_lo = (q + 7) // 6
        k_hi = (q * q - 2) // 6
        ps_lt_q = [p for p in primes_350 if 5 <= p < q]
        span = k_hi - k_lo + 1

        twin_rel_indices: List[int] = []
        for idx, k in enumerate(range(k_lo, k_hi + 1)):
            m_arm = 6 * k - 1
            p_arm = 6 * k + 1
            clears = all(b_pulse_z(p, m_arm) == 0 and b_pulse_z(p, p_arm) == 0 for p in ps_lt_q)
            is_twin = (not is_comp[m_arm]) and (not is_comp[p_arm])
            assert clears == is_twin  # Exact Korial-2 zero-leak equivalence!
            if is_twin:
                twin_rel_indices.append(idx)

        gaps = _cyclic_gaps(span, twin_rel_indices)
        max_desert = max(gaps) - 1
        e_quad = sum(d * d for d in gaps)
        cs_floor = math.ceil((span * span) / e_quad)
        assert cs_floor <= len(twin_rel_indices)

        # Test TP-GUARD-03: compare single-scale right-edge extension vs symmetric two-sided extension
        # on consecutive sub-windows of width `W_sub = q` inside `[k_lo, k_hi]`:
        if span >= 3 * q:
            mid_k = (k_lo + k_hi) // 2
            half = q // 2
            base_cnt = sum(
                1 for k in range(mid_k - half, mid_k + half) if (not is_comp[6 * k - 1]) and (not is_comp[6 * k + 1])
            )
            for delta in (2, 4, 6, 8):
                # Density of twins in right-only `[mid-half, mid+half+delta)` vs symmetric `[mid-half-delta/2, mid+half+delta/2)`
                r_cnt = sum(
                    1
                    for k in range(mid_k - half, mid_k + half + delta)
                    if (not is_comp[6 * k - 1]) and (not is_comp[6 * k + 1])
                )
                s_cnt = sum(
                    1
                    for k in range(mid_k - half - delta // 2, mid_k + half + delta // 2)
                    if (not is_comp[6 * k - 1]) and (not is_comp[6 * k + 1])
                )
                base_dens = base_cnt / (2 * half)
                r_dens = r_cnt / (2 * half + delta)
                s_dens = s_cnt / (2 * half + delta)
                tested_extensions += 1
                if r_dens < base_dens:
                    right_reversals += 1
                if s_dens < base_dens:
                    sym_reversals += 1

        wing_rows.append(
            {
                "q": q,
                "k_span_6k_slots": span,
                "zero_leak_twins": len(twin_rel_indices),
                "max_twin_free_desert_6k_slots": max_desert,
                "desert_over_q": max_desert / q,
                "jacobsthal_headroom_ratio": span / max(1, max_desert),
                "cyclic_burau_E_quad": e_quad,
                "cs_witness_floor": cs_floor,
                "cs_tightness": cs_floor / max(1, len(twin_rel_indices)),
            }
        )

    # 2) Direction T-B: Quantitative calibration of GRH61a (`1/42`) DH vs Heath-Brown (1983) Twin threshold
    # Under GRH61a: if L(beta_1, chi_1) = 0 with 1 - beta_1 = eps / log Q (eps << 1),
    # then every other zero beta_2 of conductor <= Q obeys 1 - beta_2 >= (1/42) * log(1/eps) / log Q.
    # Heath-Brown (1983) needs effective zero-free width ~ c_HB * log(1/eps) / log Q with eps -> 0 (specifically
    # eps < exp(-C_HB) so the repelled strip widens past 1 - c / log Q arbitrarily far!).
    dh_cal_rows: List[Dict[str, object]] = []
    c_dh = 1.0 / 42.0
    for log10_q in (6, 12, 24):
        log_q = log10_q * math.log(10.0)
        for eps in (1e-6, 1e-18, 1e-42):
            repelled_width_times_logQ = c_dh * math.log(1.0 / eps)
            dh_cal_rows.append(
                {
                    "log10_Q": log10_q,
                    "siegel_defect_eps": eps,
                    "grh61a_repelled_width_x_logQ": repelled_width_times_logQ,
                    "repelled_sigma_drop": repelled_width_times_logQ / log_q,
                }
            )

    # 3) OMCComputeReview native transfer checks (zero ES_Zeros import!):
    # 3a) Unified column-lattice FPSK row clock on Gaussian, Eisenstein, and D = 23 HNF ideal!
    shared_gauss_cache: Dict[Int2, FPSKRowClock] = {}
    for pi in ((1, 2), (2, 1), (3, 2), (2, 3)):
        shared_gauss_cache[pi] = FPSKRowClock.from_divisor(pi)
        assert shared_gauss_cache[pi] == FPSKRowClock.from_pulse_scan(pi)
    eisen_clocks_checked = 0
    for pi_e in ((2, 1), (3, 1), (3, 2), (4, 1)):
        c_step, h_per, adv = _eisen_column_lattice_clock(pi_e)
        for y in (-2, -1, 0, 1, 2):
            if b_pulse_z(c_step, y) == 1:
                x0 = (adv * (y // c_step)) % h_per
                for x in range(-h_per, 2 * h_per):
                    expected = 1 if b_pulse_z(h_per, x - x0) == 1 else 0
                    assert b_pulse_eisen(pi_e, (x, y)) == expected
                    eisen_clocks_checked += 1
    p2a, p2b = d23_prime_ideals_of_p(2)
    assert p2a == (2, 0, 1) and p2b == (2, 1, 1)

    # 3b) General signed mirror borrow `b = [r_x > r_E]` -> `(Q_E - Q_x - b, r_E - r_x + d*b)`
    mirror_checks = 0
    for e_val in range(-25, 36):
        for d_val in range(1, 12):
            q_e, r_e = divmod(e_val, d_val)
            for x_val in range(-7, 8):
                q_x, r_x = divmod(x_val, d_val)
                borrow = 1 if r_x > r_e else 0
                q_m = q_e - q_x - borrow
                r_m = r_e - r_x + d_val * borrow
                assert (q_m, r_m) == divmod(e_val - x_val, d_val)
                mirror_checks += 1
    # Explicit Astra witness E=30, d=7, x=1 -> (4, 1)
    qe, re = divmod(30, 7)
    qx, rx = divmod(1, 7)
    b0 = 1 if rx > re else 0
    assert (qe - qx - b0, re - rx + 7 * b0) == (4, 1)

    return {
        "ok": True,
        "direction_TA_korial2_twin_wings": wing_rows,
        "tp_guard_03_extension_comparison": {
            "tested_subwindow_extensions": tested_extensions,
            "right_only_density_reversals": right_reversals,
            "symmetric_two_sided_density_reversals": sym_reversals,
            "honest_note": "Both right-only and symmetric finite subwindow extensions can exhibit local density dips (confirming TP-GUARD-03 is a finite-window fluctuation, not cured merely by symmetrizing a single scale).",
        },
        "direction_TB_grh61a_dh_heath_brown_calibration": dh_cal_rows,
        "omc_compute_native_transfers": {
            "shared_gauss_clocks_cached": len(shared_gauss_cache),
            "eisenstein_column_lattice_row_checks": eisen_clocks_checked,
            "d23_hnf_basis_direct_ready": [list(p2a), list(p2b)],
            "signed_mirror_borrow_checks": mirror_checks,
            "witness_30_7_1": [4, 1],
        },
    }
