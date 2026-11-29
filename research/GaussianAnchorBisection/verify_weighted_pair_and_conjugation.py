#!/usr/bin/env python3
"""
Weighted Pair Identity, v=1 Support, and GAM-GUARD-3 Scope Verifier (Stdlib Only)
=================================================================================

Standalone companion check under research/GaussianAnchorBisection/ verifying
Astra's three refinements without modifying Codex's existing `check_bisection.py`
or `bisection_receipt.json`:

  Check A: Exact `(1, v - 1, -v)` term-support for `v in (0, 1, -1)` (`v = 0`
           uses scales `{1, p}`, `v = 1` uses `{1, p^2}`, only `v = -1` uses all
           three `{1, p, p^2}`) + exact 2-term `S_{Wp}^{(1)}(R)` trace update.
  Check B: Placement-first weighted pair identity on `V = (-5, 5) = (1+i)(0, 5)`
           (`25` pairs, `50` characters): full tile, `N(z) <= 4` (`0` pairs /
           `13` unmatched = `+5`), `N(z) <= 9` (`4` canceling complete pairs +
           `21` unmatched = `-3`), split `1 + 2i` invariance (`0` on opposite modes),
           and ramified `1 + i` pulse (`0 -> +25` checkerboard sum).
  Check C: `GAM-GUARD-3` scope separation: rational & conjugation-closed cosets
           (`S = S_bar`) obey same-prefix Schwarz conjugation directly, whereas
           asymmetric prefixes (`S = {1 + 2i}`) obey conjugate-prefix duality
           (`S -> S_bar`), verified in both discrete `v in {-1, 0, 1}` local orders
           and full-address directional Jacobi `theta_1(pi * z; i)`.
"""

from __future__ import annotations

import cmath
import json
import math
import sys
from pathlib import Path
from typing import Callable, Dict, List, Tuple

ROOT_RESEARCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT_RESEARCH / "ImaginaryPrimePulseGenerator"))
sys.path.insert(0, str(ROOT_RESEARCH / "GamorialContinuance"))

from verify_2d_prime_generator import (  # type: ignore  # noqa: E402
    Int2,
    b_pulse_gauss,
    gauss_add,
    gauss_conj,
    gauss_mul,
    gauss_norm,
    gauss_qr,
    gauss_sub,
    normalize_q1,
    q1_elements_up_to_norm,
    voronoi_tile,
)
from verify_gamorial_continuance import (  # type: ignore  # noqa: E402
    divisor_weights_w2,
    jacobi_theta1_gauss,
    stage_trace_s,
)


# ---------------------------------------------------------------------------
# Check A: (1, v - 1, -v) Term-Support & v = 1 2-Term Squarefree Trace Update
# ---------------------------------------------------------------------------


def run_check_a() -> Dict[str, object]:
    primes = [2, 3, 5, 7]
    for p in primes:
        w0 = divisor_weights_w2([p], 0)
        w1 = divisor_weights_w2([p], 1)
        wm1 = divisor_weights_w2([p], -1)
        assert w0 == [(1, 1), (p, -1)]
        assert w1 == [(1, 1), (p * p, -1)]
        assert wm1 == [(1, 1), (p, -2), (p * p, 1)]

    ps: List[int] = []
    r_grid = [0.5, 1.0, 4.0, 20.0]
    v1_checks = 0
    max_v1_err = 0.0
    for p in primes:
        ps_next = ps + [p]
        for r in r_grid:
            lhs = stage_trace_s(ps_next, 1, r)
            rhs = stage_trace_s(ps, 1, r) - stage_trace_s(ps, 1, r / (p * p))
            err = abs(lhs - rhs)
            max_v1_err = max(max_v1_err, err)
            assert err < 1e-12
            v1_checks += 1
        ps = ps_next

    return {
        "ok": True,
        "primes_support_verified": primes,
        "v0_term_count": 2,
        "v1_term_count": 2,
        "vm1_term_count": 3,
        "v1_two_term_trace_checks": v1_checks,
        "max_v1_two_term_trace_err": max_v1_err,
    }


# ---------------------------------------------------------------------------
# Check B: Placement-First Weighted Pair Identity & N(z) <= 9 Mixed Clip
# ---------------------------------------------------------------------------


def _parity(z: Int2) -> int:
    return 1 if (z[0] + z[1]) % 2 == 0 else -1


def run_check_b() -> Dict[str, object]:
    w_half: Int2 = (0, 5)
    period: Int2 = gauss_mul((1, 1), w_half)  # (-5, 5), N = 50
    assert period == (-5, 5) and gauss_norm(period) == 50
    size = 50

    tile = voronoi_tile(period)
    base_tile = voronoi_tile(w_half)
    pairs: List[Tuple[Int2, Int2]] = []
    for a in base_tile:
        _, x = gauss_qr(a, period)
        _, y = gauss_qr(gauss_add(a, w_half), period)
        pairs.append((x, y))
    assert len(pairs) == 25

    k_checker: Int2 = (5, 0)
    assert k_checker in tile

    # Verify checkerboard character chi_{k_checker}(z) == parity(z) across all 50 slots
    def char_val(k: Int2, z: Int2) -> complex:
        phase_num = gauss_mul(gauss_mul(k, gauss_conj(period)), z)[0]
        return cmath.exp(2j * math.pi * (phase_num % size) / float(size))

    for z in tile:
        cv = char_val(k_checker, z)
        assert abs(cv.imag) < 1e-12 and round(cv.real) == _parity(z)

    observables: Dict[str, Callable[[Int2], int]] = {
        "full_tile": lambda z: 1,
        "disk_norm_le_4": lambda z: 1 if gauss_norm(z) <= 4 else 0,
        "disk_norm_le_9": lambda z: 1 if gauss_norm(z) <= 9 else 0,
        "split_prime_1p2i_pulse": lambda z: b_pulse_gauss((1, 2), z),
        "ramified_1pi_pulse": lambda z: b_pulse_gauss((1, 1), z),
    }

    identity_checks = 0
    max_pair_identity_err = 0.0
    opposite_mode_zero_checks_split = 0

    for name, fn in observables.items():
        for k in tile:
            eps = -1 if ((k[0] + k[1]) % 2 == 1) else 1
            direct_sum = sum(char_val(k, z) * fn(z) for z in tile)
            paired_sum = sum(char_val(k, x) * (fn(x) + eps * fn(y)) for x, y in pairs)
            err = abs(direct_sum - paired_sum)
            max_pair_identity_err = max(max_pair_identity_err, err)
            assert err < 1e-11
            identity_checks += 1
            if name == "split_prime_1p2i_pulse" and eps == -1:
                assert abs(direct_sum) < 1e-11
                opposite_mode_zero_checks_split += 1

    # Verify exact split invariance vs ramified anti-invariance on every pair
    assert all(b_pulse_gauss((1, 2), x) == b_pulse_gauss((1, 2), y) for x, y in pairs)
    assert all(b_pulse_gauss((1, 1), x) + b_pulse_gauss((1, 1), y) == 1 for x, y in pairs)

    # Check N(z) <= 4 vs N(z) <= 9 decomposition into complete pairs + unmatched slots
    def clip_decomposition(norm_lim: int) -> Dict[str, int]:
        fn = lambda z: 1 if gauss_norm(z) <= norm_lim else 0
        complete_pairs = 0
        complete_pair_checker_sum = 0
        unmatched_slots = 0
        unmatched_checker_sum = 0
        unmatched_even = 0
        unmatched_odd = 0
        for x, y in pairs:
            fx, fy = fn(x), fn(y)
            if fx == 1 and fy == 1:
                complete_pairs += 1
                complete_pair_checker_sum += _parity(x) * (1 - 1)
            elif fx + fy == 1:
                slot = x if fx == 1 else y
                p_val = _parity(slot)
                unmatched_slots += 1
                unmatched_checker_sum += p_val
                if p_val == 1:
                    unmatched_even += 1
                else:
                    unmatched_odd += 1
        total_sum = sum(_parity(z) * fn(z) for z in tile)
        assert total_sum == complete_pair_checker_sum + unmatched_checker_sum
        return {
            "norm_limit": norm_lim,
            "active_slots": sum(fn(z) for z in tile),
            "complete_pairs": complete_pairs,
            "unmatched_slots": unmatched_slots,
            "unmatched_even": unmatched_even,
            "unmatched_odd": unmatched_odd,
            "total_checkerboard_sum": total_sum,
        }

    clip_4 = clip_decomposition(4)
    clip_9 = clip_decomposition(9)
    assert clip_4["complete_pairs"] == 0 and clip_4["unmatched_slots"] == 13 and clip_4["total_checkerboard_sum"] == 5
    assert clip_9["complete_pairs"] == 4 and clip_9["unmatched_slots"] == 21
    assert (clip_9["unmatched_even"], clip_9["unmatched_odd"], clip_9["total_checkerboard_sum"]) == (9, 12, -3)

    # Ramified (1 + i) pulse breaks pair equality and moves full-tile checkerboard sum 0 -> +25
    full_checker = sum(_parity(z) for z in tile)
    ramified_checker = sum(_parity(z) * b_pulse_gauss((1, 1), z) for z in tile)
    assert full_checker == 0 and ramified_checker == 25

    return {
        "ok": True,
        "pair_identity_checks": identity_checks,
        "max_pair_identity_err": max_pair_identity_err,
        "opposite_mode_zero_checks_split_1p2i": opposite_mode_zero_checks_split,
        "clip_norm_4": clip_4,
        "clip_norm_9": clip_9,
        "ramified_1pi_checkerboard_sum": ramified_checker,
    }


# ---------------------------------------------------------------------------
# Check C: GAM-GUARD-3 Scope (Rational & Closed S = S_bar vs Asymmetric S)
# ---------------------------------------------------------------------------


def _local_order_gauss(v: int, prefix: List[Int2], alpha: Int2) -> int:
    acc = 1
    for pi in prefix:
        if b_pulse_gauss(pi, alpha) == 1:
            pi2 = gauss_mul(pi, pi)
            if b_pulse_gauss(pi2, alpha) == 1:
                return 0
            acc *= v
    return acc


def run_check_c() -> Dict[str, object]:
    pts = [(1, 0)] + q1_elements_up_to_norm(200)
    conj_q1 = lambda z: normalize_q1(gauss_conj(z))

    s_asym: List[Int2] = [(1, 2)]
    s_asym_bar: List[Int2] = [conj_q1(p) for p in s_asym]  # [(2, 1)]
    s_closed: List[Int2] = [(1, 1), (1, 2), (2, 1), (3, 0)]

    discrete_checks = 0
    for alpha in pts:
        alpha_bar = conj_q1(alpha)
        for v in (-1, 0, 1):
            assert _local_order_gauss(v, s_asym, alpha) == _local_order_gauss(v, s_asym_bar, alpha_bar)
            assert _local_order_gauss(v, s_closed, alpha) == _local_order_gauss(v, s_closed, alpha_bar)
            discrete_checks += 2

    # Confirm asymmetric prefix fails same-prefix conjugation at (1, 2) vs (2, 1)
    assert _local_order_gauss(0, s_asym, (1, 2)) == 0
    assert _local_order_gauss(0, s_asym, (2, 1)) == 1

    # Analytic directional check on z_samples
    z_samples = [complex(1.3, 0.7), complex(0.498, -0.155) + 0.75j]

    def h_asym(z: complex) -> complex:
        return jacobi_theta1_gauss(z) / jacobi_theta1_gauss(z / complex(1, 2))

    def h_asym_bar(z: complex) -> complex:
        return jacobi_theta1_gauss(z) / jacobi_theta1_gauss(z / complex(1, -2))

    def h_closed(z: complex) -> complex:
        num = jacobi_theta1_gauss(z) * jacobi_theta1_gauss(z / 5.0)
        den = jacobi_theta1_gauss(z / complex(1, 2)) * jacobi_theta1_gauss(z / complex(1, -2))
        return num / den

    min_asym_same_prefix_err = min(abs(h_asym(z.conjugate()) - h_asym(z).conjugate()) for z in z_samples)
    max_asym_dual_prefix_err = max(abs(h_asym_bar(z.conjugate()) - h_asym(z).conjugate()) for z in z_samples)
    max_closed_same_prefix_err = max(abs(h_closed(z.conjugate()) - h_closed(z).conjugate()) for z in z_samples)

    assert min_asym_same_prefix_err > 0.05
    assert max_asym_dual_prefix_err < 1e-11
    assert max_closed_same_prefix_err < 1e-11

    return {
        "ok": True,
        "discrete_local_order_checks": discrete_checks,
        "analytic_z_samples": len(z_samples),
        "asym_same_prefix_min_residual": min_asym_same_prefix_err,
        "asym_dual_prefix_max_residual": max_asym_dual_prefix_err,
        "closed_coset_same_prefix_max_residual": max_closed_same_prefix_err,
    }


def main() -> None:
    receipt = {
        "check_A_term_support_and_v1": run_check_a(),
        "check_B_weighted_pair_and_mixed_clip": run_check_b(),
        "check_C_gam_guard_3_prefix_scope": run_check_c(),
    }
    receipt["all_checks_ok"] = all(sec["ok"] for sec in receipt.values())

    out_path = Path(__file__).resolve().parent / "weighted_pair_conjugation_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": receipt["all_checks_ok"], "receipt_path": str(out_path)}, indent=2))
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
