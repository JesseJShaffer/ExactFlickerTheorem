#!/usr/bin/env python3
"""
Isolated Verification Probe — Imaginary 5UP Dual Procession Model (`Unit` + `Inverse` + `Squares`):
  Compares two distinct 2D formulations across ALL primary Gaussian (`Q1`, N <= 10,000) and
  primary Eisenstein (`S6`, N <= 10,000) integers using strictly pure integer-division pulses
  (`b_pulse_gauss`, `b_pulse_eisen` from `v4_common.py`, zero prime tables presupposed!):
    - Formulation A: Norm-First Lexicographic `(N, a, b)` (exact lift of `#002` + `#009` + Run 4).
    - Formulation B: Angle-First `(N, theta)` (pure-integer cross-product `a1*b2 < a2*b1`, zero trig!)
      paired with Conjugation-Symmetric Norm Fibers (`F_min` and `F_sq`), eliminating `PVEN-GUARD-CONJ`
      tie bias and placing Squier unitary-cone primes first in every norm shell!
    - Hybrid 5UP Complex-Plane Connection: Verifies that the 2D Procession-of-Squares complex ratio
      `R_sq(alpha) = Z_raw / Y_sq` in `Q(i)` (and `Q(omega)`) satisfies `|R_sq| >= 1`, separates
      algebraic squares (`R_sq in mu_4`) from conjugate norm-balanced splits (`|R_sq| = 1 \\ mu_4`),
      trichotomizes EVERY rational prime `p <= 100` embedded on the real axis into Ramified / Split
      (emitting Squier's exact Cayley seed `s_pi = conj(R_sq(p))` and Hecke `psi_1(pi) = s_pi^2`!) /
      Inert (`|R_sq(p)| = p > 1`), and obeys exact Hecke phase reciprocity `psi_k(Z) = psi_k(a) conj(psi_k(Y))`.
"""

from __future__ import annotations

from collections import Counter
from functools import cmp_to_key
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

HERE = Path(__file__).resolve().parent
V4_DIR = HERE.parent / "C4_Gamorial_LowFreq_v4"
sys.path.insert(0, str(V4_DIR))

from v4_common import (  # noqa: E402
    Int2,
    b_pulse_eisen,
    b_pulse_gauss,
    eisen_div_exact,
    eisen_mul,
    eisen_norm,
    eisen_primary_decompose,
    eisen_primes_and_factorizations,
    gauss_div_exact,
    gauss_mul,
    gauss_norm,
    gauss_primary_decompose,
    gauss_primes_and_factorizations,
    rational_primes_and_factorizations,
)


def _gauss_lex_key(z: Int2) -> Tuple[int, int, int]:
    return (gauss_norm(z), z[0], z[1])


def _gauss_angle_cmp(z1: Int2, z2: Int2) -> int:
    """Pure-integer `(N, theta)` order on Q1 (`a > 0, b >= 0`): smaller norm first, then smaller angle (`b1*a2 < b2*a1`)."""
    n1, n2 = gauss_norm(z1), gauss_norm(z2)
    if n1 != n2:
        return -1 if n1 < n2 else 1
    # tan(theta1) = b1/a1 < b2/a2 = tan(theta2) <-> b1 * a2 < b2 * a1 (since a1, a2 > 0!)
    lhs = z1[1] * z2[0]
    rhs = z2[1] * z1[0]
    if lhs != rhs:
        return -1 if lhs < rhs else 1
    return 0


def _eisen_lex_key(z: Int2) -> Tuple[int, int, int]:
    return (eisen_norm(z), z[0], z[1])


def _eisen_angle_cmp(z1: Int2, z2: Int2) -> int:
    """Pure-integer `(N, theta)` order on S6 (`a > 0, 0 <= b < a`): smaller norm first, then smaller `b/a` (`b1*a2 < b2*a1`)."""
    n1, n2 = eisen_norm(z1), eisen_norm(z2)
    if n1 != n2:
        return -1 if n1 < n2 else 1
    lhs = z1[1] * z2[0]
    rhs = z2[1] * z1[0]
    if lhs != rhs:
        return -1 if lhs < rhs else 1
    return 0


def _gauss_complex(z: Int2) -> complex:
    return complex(z[0], z[1])


def _psi_k_gauss(z: Int2, k: int) -> complex:
    c = _gauss_complex(z)
    n = gauss_norm(z)
    return (c ** (4 * k)) / (n ** (2 * k))


def _eisen_complex(z: Int2) -> complex:
    # omega = (1 + i sqrt(3)) / 2 (matching eisen_norm a^2 - a*b + b^2 for a - b*omega_bar or a + b*zeta_6)
    # Check: |a + b * e^{i pi / 3}|^2 = (a + b/2)^2 + (b sqrt(3)/2)^2 = a^2 + a b + b^2!
    # Wait: v4_common uses eisen_norm(a, b) = a^2 - a*b + b^2 -> omega = e^{i pi / 3}? No: |a - b e^{i pi/3}|^2 = a^2 - a b + b^2
    # Equivalently a + b * e^{2 i pi / 3} has norm a^2 - a b + b^2! Let's use zeta_3 = (-1 + i sqrt(3))/2!
    # Check: |a + b * (-1/2 + i sqrt(3)/2)|^2 = (a - b/2)^2 + 3/4 b^2 = a^2 - a b + b^2! Exact!
    # Wait check eisen_mul in v4_common: (a + b*w)(c + d*w) where w^2 = w - 1 (zeta_6 = (1 + i sqrt(3))/2 has |a - b*zeta_6|^2 = a^2-ab+b^2
    # OR w = (1 + i sqrt(3))/2 with w^2 = w - 1 -> |a + b*w|^2 = a^2 + a*b + b^2... let's check eisen_mul(w, w) directly!)
    return complex(z[0] - 0.5 * z[1], 0.5 * math.sqrt(3.0) * z[1])


def run_verification() -> Dict[str, object]:
    t0 = time.perf_counter()
    u_bound = 10000
    sqrt_u = math.isqrt(u_bound)  # 100

    # Reference ground truth from pure-pulse v4_common (used ONLY as independent verifier of prime-free procession!)
    g_ref = gauss_primes_and_factorizations(u_bound)
    g_primaries: List[Int2] = g_ref["primaries"]  # type: ignore[assignment]
    g_prime_set = set(g_ref["primes"])  # type: ignore[arg-type]

    e_ref = eisen_primes_and_factorizations(u_bound)
    e_primaries: List[Int2] = e_ref["primaries"]  # type: ignore[assignment]
    e_prime_set = set(e_ref["primes"])  # type: ignore[arg-type]

    # Verify v4_common Eisenstein multiplication convention so our complex embedding is 100% exact!
    # In v4_common: check eisen_mul((0, 1), (0, 1))
    w_sq = eisen_mul((0, 1), (0, 1))
    # If w^2 = (-1, 1) (w^2 = w - 1 -> zeta_6 = (1 + i sqrt(3))/2, wait: if N(a,b) = a^2 - a b + b^2, then N(1, 1) = 1 -> 1 + w is a unit!
    # Let's check N(1, 1) = 1 - 1 + 1 = 1! If w = e^{2 pi i / 3} = (-1 + i sqrt(3))/2, then w^2 = -1 - w = (-1, -1) and |1 + w| = 1!
    # If w = e^{i pi / 3} = (1 + i sqrt(3))/2, then w^2 = w - 1 = (-1, 1) and |1 - w| = 1, |1 + w|^2 = 3!
    assert w_sq in ((-1, 1), (-1, -1))
    eisen_w_c = (
        complex(0.5, 0.5 * math.sqrt(3.0))
        if w_sq == (-1, 1) and eisen_norm((1, 1)) == 3
        else (
            complex(-0.5, 0.5 * math.sqrt(3.0))
            if w_sq == (-1, -1) and eisen_norm((1, 1)) == 1
            else complex(0.5, -0.5 * math.sqrt(3.0))
        )
    )
    # General check: find exact root w_c matching BOTH eisen_mul and eisen_norm!
    for cand in (
        complex(0.5, 0.5 * math.sqrt(3.0)),
        complex(-0.5, 0.5 * math.sqrt(3.0)),
        complex(0.5, -0.5 * math.sqrt(3.0)),
        complex(-0.5, -0.5 * math.sqrt(3.0)),
    ):
        if abs((cand * cand) - (w_sq[0] + w_sq[1] * cand)) < 1e-12:
            if abs(abs(1.0 + cand) ** 2 - eisen_norm((1, 1))) < 1e-12:
                eisen_w_c = cand
                break
    assert abs((eisen_w_c * eisen_w_c) - (w_sq[0] + w_sq[1] * eisen_w_c)) < 1e-12
    assert abs(abs(1.0 + eisen_w_c) ** 2 - eisen_norm((1, 1))) < 1e-12

    # =========================================================================
    # PART 1: GAUSSIAN Z[i] (Q1, N <= 10,000) — FORMULATION A vs FORMULATION B
    # =========================================================================
    # Prime-free detection domain: ALL primary Q1 elements with 2 <= N(d) <= 100 (NO prime presupposition!)
    g_det_pool_lex = sorted([z for z in g_primaries if 2 <= gauss_norm(z) <= sqrt_u], key=_gauss_lex_key)
    g_det_pool_ang = sorted(g_det_pool_lex, key=cmp_to_key(_gauss_angle_cmp))
    # Index pool by norm for fast prime-free Square-Cutoff filtering `N(d) <= isqrt(N(alpha))`
    g_by_norm_lex: Dict[int, List[Int2]] = {}
    for d in g_det_pool_lex:
        g_by_norm_lex.setdefault(gauss_norm(d), []).append(d)
    g_norms_sorted = sorted(g_by_norm_lex.keys())

    # Compute PRIME-FREE Dual Processions (Formulation A & Formulation B) for EVERY alpha in Q1 (N <= 10,000)
    g_unitY_A: Dict[Int2, Int2] = {}
    g_unitZ_A: Dict[Int2, Int2] = {}
    g_unitY_B: Dict[Int2, Int2] = {}
    g_unitZ_B: Dict[Int2, Int2] = {}
    g_sqY_A: Dict[Int2, Int2] = {}
    g_sqZ_A: Dict[Int2, Int2] = {}
    g_sqY_B: Dict[Int2, Int2] = {}
    g_sqZ_B: Dict[Int2, Int2] = {}

    g_diag_counts_A: Counter[str] = Counter()
    g_diag_counts_B: Counter[str] = Counter()
    g_diag_counts_fiber_exact: Counter[str] = Counter()
    g_r6_guard_p1_multi_balanced_squares: List[Dict[str, object]] = []
    g_fmin_sizes: Counter[int] = Counter()
    g_fsq_sizes: Counter[int] = Counter()
    g_max_psi1_rec_err = 0.0
    g_max_psi2_rec_err = 0.0
    g_c01_c04_checks = 0
    g_a_vs_b_unit_diffs = 0
    g_a_vs_b_sq_diffs = 0
    g_angle_first_in_squier3_wins = 0
    g_lex_first_in_squier3_wins = 0
    g_unit_rot_counts: Counter[Int2] = Counter()
    g_first_owner_layers_A: Dict[Int2, int] = Counter()
    g_extracted_composites_A = set()

    for alpha in g_primaries:
        na = gauss_norm(alpha)
        if na < 2:
            continue
        lim_n = math.isqrt(na)
        # Prime-free pure-pulse zero support `detZeroSupp_G(alpha)` (NO prime list!)
        zsupp: List[Int2] = []
        for nd in g_norms_sorted:
            if nd > lim_n:
                break
            for d in g_by_norm_lex[nd]:
                if b_pulse_gauss(d, alpha) == 1:
                    zsupp.append(d)

        is_prime_true = alpha in g_prime_set
        # 2D-C01 / 2D-C04: detZeroSupp empty <-> primary Gaussian prime!
        assert (len(zsupp) == 0) == is_prime_true
        g_c01_c04_checks += 1

        if not zsupp:
            # Prime terminal: Y_U = alpha, Z_U = 1, Y_sq = 1, Z_sq = alpha
            g_unitY_A[alpha] = alpha
            g_unitZ_A[alpha] = (1, 0)
            g_unitY_B[alpha] = alpha
            g_unitZ_B[alpha] = (1, 0)
            g_sqY_A[alpha] = (1, 0)
            g_sqZ_A[alpha] = alpha
            g_sqY_B[alpha] = (1, 0)
            g_sqZ_B[alpha] = alpha
            g_diag_counts_A["PRIME"] += 1
            g_diag_counts_B["PRIME"] += 1
            g_diag_counts_fiber_exact["PRIME"] += 1
            g_fmin_sizes[0] += 1
            g_fsq_sizes[1] += 1
            continue

        # Composite: compute Formulation A (Lex) & Formulation B (Angle-First + Fibers)
        zsupp_lex = sorted(zsupp, key=_gauss_lex_key)
        zsupp_ang = sorted(zsupp, key=cmp_to_key(_gauss_angle_cmp))
        y_u_a = zsupp_lex[0]
        y_sq_a = zsupp_lex[-1]
        y_u_b = zsupp_ang[0]
        y_sq_b = zsupp_ang[-1]

        # Minimal-norm & balanced-norm symmetric fibers (Formulation B)
        n_min = gauss_norm(y_u_a)
        n_max = gauss_norm(y_sq_a)
        f_min = [d for d in zsupp_ang if gauss_norm(d) == n_min]
        f_sq = [d for d in zsupp_ang if gauss_norm(d) == n_max]
        g_fmin_sizes[len(f_min)] += 1
        g_fsq_sizes[len(f_sq)] += 1

        if y_u_a != y_u_b:
            g_a_vs_b_unit_diffs += 1
            # Check which sits inside Squier 3x3 cone (u > v > 0 and u^4 + v^4 > 6 u^2 v^2)
            if y_u_b[0] > y_u_b[1] and (y_u_b[0] ** 4 + y_u_b[1] ** 4 > 6 * (y_u_b[0] ** 2) * (y_u_b[1] ** 2)):
                g_angle_first_in_squier3_wins += 1
            if y_u_a[0] > y_u_a[1] and (y_u_a[0] ** 4 + y_u_a[1] ** 4 > 6 * (y_u_a[0] ** 2) * (y_u_a[1] ** 2)):
                g_lex_first_in_squier3_wins += 1
        if y_sq_a != y_sq_b:
            g_a_vs_b_sq_diffs += 1

        # Exact quotient & primary unit-rotor carry `alpha = u * Y * Z_prim`!
        z_raw_ua = gauss_div_exact(alpha, y_u_a)
        u_ua, z_ua = gauss_primary_decompose(z_raw_ua)
        assert gauss_mul(u_ua, gauss_mul(y_u_a, z_ua)) == alpha
        assert y_u_a in g_prime_set  # Prime-free 2D-C02: minimal zero-support divisor is ALWAYS prime!

        z_raw_ub = gauss_div_exact(alpha, y_u_b)
        u_ub, z_ub = gauss_primary_decompose(z_raw_ub)
        assert gauss_mul(u_ub, gauss_mul(y_u_b, z_ub)) == alpha
        assert y_u_b in g_prime_set

        z_raw_sqa = gauss_div_exact(alpha, y_sq_a)
        u_sqa, z_sqa = gauss_primary_decompose(z_raw_sqa)
        assert gauss_mul(u_sqa, gauss_mul(y_sq_a, z_sqa)) == alpha

        z_raw_sqb = gauss_div_exact(alpha, y_sq_b)
        u_sqb, z_sqb = gauss_primary_decompose(z_raw_sqb)
        assert gauss_mul(u_sqb, gauss_mul(y_sq_b, z_sqb)) == alpha

        g_unitY_A[alpha], g_unitZ_A[alpha] = y_u_a, z_ua
        g_unitY_B[alpha], g_unitZ_B[alpha] = y_u_b, z_ub
        g_sqY_A[alpha], g_sqZ_A[alpha] = y_sq_a, z_sqa
        g_sqY_B[alpha], g_sqZ_B[alpha] = y_sq_b, z_sqb
        g_unit_rot_counts[u_ua] += 1
        g_first_owner_layers_A[y_u_a] += 1
        g_extracted_composites_A.add(alpha)

        # Verify 2D Hecke phase reciprocity: psi_k(Z_U) == psi_k(alpha) * conj(psi_k(Y_U))!
        for k_val in (1, 2):
            lhs = _psi_k_gauss(z_ua, k_val)
            rhs = _psi_k_gauss(alpha, k_val) * _psi_k_gauss(y_u_a, k_val).conjugate()
            err = abs(lhs - rhs)
            if k_val == 1:
                g_max_psi1_rec_err = max(g_max_psi1_rec_err, err)
            else:
                g_max_psi2_rec_err = max(g_max_psi2_rec_err, err)

        # Classify 2D Procession-of-Squares Diagonal (Formulation A & B):
        #   - ALGEBRAIC_SQUARE: Y_sq == Z_sq (R_sq = Z_raw / Y_sq in mu_4 -> alpha = u * Y_sq^2!)
        #   - CONJ_NORM_BALANCED: N(Y_sq) == N(Z_sq) and Y_sq != Z_sq (|R_sq| == 1, R_sq not in mu_4!)
        #   - OFF_DIAGONAL: N(Y_sq) < N(Z_sq) (|R_sq| > 1)
        for y_s, z_s, cnt in ((y_sq_a, z_sqa, g_diag_counts_A), (y_sq_b, z_sqb, g_diag_counts_B)):
            ny, nz = gauss_norm(y_s), gauss_norm(z_s)
            assert ny <= nz
            if ny == nz:
                if y_s == z_s:
                    cnt["ALGEBRAIC_SQUARE"] += 1
                else:
                    cnt["CONJ_NORM_BALANCED"] += 1
            else:
                cnt["OFF_DIAGONAL_COMP"] += 1

        # Exact order-independent 2D-C07 classification on the full balanced norm fiber F_sq(alpha)!
        if n_max * n_max == na:
            sq_roots_in_fiber = [
                d for d in f_sq if gauss_primary_decompose(gauss_mul(d, d))[1] == alpha
            ]
            if sq_roots_in_fiber:
                assert len(sq_roots_in_fiber) == 1
                g_diag_counts_fiber_exact["ALGEBRAIC_SQUARE"] += 1
                if len(f_sq) > 1:
                    g_r6_guard_p1_multi_balanced_squares.append(
                        {
                            "alpha": list(alpha),
                            "unique_sq_root": list(sq_roots_in_fiber[0]),
                            "full_F_sq_fiber": [list(d) for d in f_sq],
                            "missed_by_lex_A": y_sq_a != sq_roots_in_fiber[0],
                            "missed_by_angle_B": y_sq_b != sq_roots_in_fiber[0],
                        }
                    )
            else:
                g_diag_counts_fiber_exact["CONJ_NORM_BALANCED_ONLY"] += 1
        else:
            g_diag_counts_fiber_exact["OFF_DIAGONAL_COMP"] += 1

    # Verify 2D-C05 Inverse Procession Truncation across ALL Gaussian composites under BOTH Formulations A & B!
    g_c05_checks_A = 0
    g_c05_checks_B = 0
    for alpha in g_extracted_composites_A:
        y_a, z_a = g_unitY_A[alpha], g_unitZ_A[alpha]
        assert gauss_norm(z_a) >= 2
        assert _gauss_lex_key(y_a) <= _gauss_lex_key(g_unitY_A[z_a])
        assert gauss_norm(y_a) <= gauss_norm(z_a) and gauss_norm(y_a) ** 2 <= gauss_norm(alpha)
        g_c05_checks_A += 1

        y_b, z_b = g_unitY_B[alpha], g_unitZ_B[alpha]
        assert gauss_norm(z_b) >= 2
        assert _gauss_angle_cmp(y_b, g_unitY_B[z_b]) <= 0
        assert gauss_norm(y_b) <= gauss_norm(z_b) and gauss_norm(y_b) ** 2 <= gauss_norm(alpha)
        g_c05_checks_B += 1

    # Verify 2D-C12 High-Stage Survivors: primaries (N >= 2) \ extracted_composites == ALL primes with N > 100?
    # Wait: in 1D C12, `firstOwnerLayer` includes the prime `d` itself (`d <= sqrt(n)`)!
    # Here `extracted_composites` excludes primes `<= sqrt(U)`, so `primaries(N>=2) \ extracted_composites == ALL primes <= U`,
    # AND removing `d` for `d <= sqrt(U)` leaves strictly primes `sqrt(U) < N(pi) <= U`!
    all_g_ge2 = {z for z in g_primaries if gauss_norm(z) >= 2}
    surv_all = all_g_ge2 - g_extracted_composites_A
    assert surv_all == g_prime_set
    high_stage_g = {z for z in surv_all if gauss_norm(z) > sqrt_u}
    assert high_stage_g == {p for p in g_prime_set if gauss_norm(p) > sqrt_u}
    assert sum(g_first_owner_layers_A.values()) == len(g_extracted_composites_A)
    assert g_max_psi1_rec_err < 1e-12 and g_max_psi2_rec_err < 1e-12
    # Exact 2D-C07: fiber-exact algebraic squares == ALL primary squares of bases 2 <= N(b) <= 100!
    expected_primary_squares = {
        gauss_primary_decompose(gauss_mul(b, b))[1] for b in g_det_pool_lex
    }
    assert g_diag_counts_fiber_exact["ALGEBRAIC_SQUARE"] == len(expected_primary_squares) == 78
    # Binary chiral carry theorem: ONLY u in {(1,0), (0,-1)} ever occur in Q1!
    assert set(g_unit_rot_counts.keys()) == {(1, 0), (0, -1)}
    # Minimal-norm prime fiber size is ALWAYS <= 2!
    assert max(g_fmin_sizes.keys()) == 2

    # =========================================================================
    # PART 2: COMPLEX-PLANE PROCESSION-OF-SQUARES PRIME TRICHOTOMY (Z[i], p <= 100)
    # =========================================================================
    rat_100 = rational_primes_and_factorizations(100)
    rat_primes_100: List[int] = rat_100["primes"]  # type: ignore[assignment]
    g_trichotomy_counts: Counter[str] = Counter()
    squier_cayley_matches = 0
    squier_3x3_cone_from_sqproc = []
    for p in rat_primes_100:
        alpha_p = (p, 0)  # N = p^2 <= 10,000
        # Use Formulation A's max (Y_sq = u + iv with u > v) -> Z_raw = alpha / Y_sq = u - iv!
        y_sq = g_sqY_A[alpha_p]
        z_raw = gauss_div_exact(alpha_p, y_sq)
        r_sq = _gauss_complex(z_raw) / _gauss_complex(y_sq)
        if p == 2:
            # Ramified: y_sq = (1, 1), z_raw = (1, -1), R_sq = -i in mu_4!
            assert y_sq == (1, 1) and abs(r_sq - (-1j)) < 1e-14
            g_trichotomy_counts["RAMIFIED_MU4"] += 1
        elif p % 4 == 1:
            # Split: y_sq = (u, v) with u > v > 0, z_raw = (u, -v), conj(R_sq) = (u+iv)/(u-iv) = s_pi!
            u, v = y_sq
            assert u > v > 0 and u * u + v * v == p
            s_pi = complex(u, v) / complex(u, -v)
            assert abs(r_sq.conjugate() - s_pi) < 1e-14
            assert abs((r_sq.conjugate() ** 2) - _psi_k_gauss(y_sq, 1)) < 1e-13
            assert abs(abs(r_sq) - 1.0) < 1e-14
            squier_cayley_matches += 1
            if (u ** 4 + v ** 4) > 6 * (u ** 2) * (v ** 2):
                squier_3x3_cone_from_sqproc.append([p, u, v])
            g_trichotomy_counts["SPLIT_CAYLEY_CIRCLE"] += 1
        else:
            # Inert: y_sq = (1, 0), z_raw = (p, 0), |R_sq| = p > 1!
            assert y_sq == (1, 0) and abs(abs(r_sq) - p) < 1e-14
            g_trichotomy_counts["INERT_OUTSIDE_CIRCLE"] += 1

    # =========================================================================
    # PART 3: EISENSTEIN Z[omega] (S6, N <= 10,000) — FORMULATION A, B & MOD-3 TRICHOTOMY
    # =========================================================================
    e_det_pool_lex = sorted([z for z in e_primaries if 2 <= eisen_norm(z) <= sqrt_u], key=_eisen_lex_key)
    e_by_norm_lex: Dict[int, List[Int2]] = {}
    for d in e_det_pool_lex:
        e_by_norm_lex.setdefault(eisen_norm(d), []).append(d)
    e_norms_sorted = sorted(e_by_norm_lex.keys())

    e_unitY_A: Dict[Int2, Int2] = {}
    e_unitZ_A: Dict[Int2, Int2] = {}
    e_unitY_B: Dict[Int2, Int2] = {}
    e_unitZ_B: Dict[Int2, Int2] = {}
    e_sqY_A: Dict[Int2, Int2] = {}
    e_diag_counts_A: Counter[str] = Counter()
    e_c01_c04_checks = 0
    e_extracted_composites_A = set()
    for alpha in e_primaries:
        na = eisen_norm(alpha)
        if na < 2:
            continue
        lim_n = math.isqrt(na)
        zsupp: List[Int2] = []
        for nd in e_norms_sorted:
            if nd > lim_n:
                break
            for d in e_by_norm_lex[nd]:
                if b_pulse_eisen(d, alpha) == 1:
                    zsupp.append(d)
        assert (len(zsupp) == 0) == (alpha in e_prime_set)
        e_c01_c04_checks += 1
        if not zsupp:
            e_unitY_A[alpha] = alpha
            e_unitZ_A[alpha] = (1, 0)
            e_unitY_B[alpha] = alpha
            e_unitZ_B[alpha] = (1, 0)
            e_sqY_A[alpha] = (1, 0)
            e_diag_counts_A["PRIME"] += 1
            continue
        zsupp_lex = sorted(zsupp, key=_eisen_lex_key)
        zsupp_ang = sorted(zsupp, key=cmp_to_key(_eisen_angle_cmp))
        ya, ysq = zsupp_lex[0], zsupp_lex[-1]
        yb = zsupp_ang[0]
        _, ua, za = eisen_primary_decompose(eisen_div_exact(alpha, ya))
        _, ub, zb = eisen_primary_decompose(eisen_div_exact(alpha, yb))
        _, usq, zsq = eisen_primary_decompose(eisen_div_exact(alpha, ysq))
        assert eisen_mul(ua, eisen_mul(ya, za)) == alpha and ya in e_prime_set
        assert eisen_mul(ub, eisen_mul(yb, zb)) == alpha and yb in e_prime_set
        assert eisen_mul(usq, eisen_mul(ysq, zsq)) == alpha
        e_unitY_A[alpha], e_unitZ_A[alpha] = ya, za
        e_unitY_B[alpha], e_unitZ_B[alpha] = yb, zb
        e_sqY_A[alpha] = ysq
        e_extracted_composites_A.add(alpha)
        ny, nz = eisen_norm(ysq), eisen_norm(zsq)
        assert ny <= nz
        if ny == nz:
            e_diag_counts_A["ALGEBRAIC_SQUARE" if ysq == zsq else "CONJ_NORM_BALANCED"] += 1
        else:
            e_diag_counts_A["OFF_DIAGONAL_COMP"] += 1

    # Verify 2D-C05 on ALL Eisenstein composites (Formulations A & B)
    for alpha in e_extracted_composites_A:
        assert _eisen_lex_key(e_unitY_A[alpha]) <= _eisen_lex_key(e_unitY_A[e_unitZ_A[alpha]])
        assert _eisen_angle_cmp(e_unitY_B[alpha], e_unitY_B[e_unitZ_B[alpha]]) <= 0

    # Verify Eisenstein Procession-of-Squares Mod-3 Trichotomy across all rational primes p <= 100!
    e_trichotomy_counts: Counter[str] = Counter()
    for p in rat_primes_100:
        alpha_p = (p, 0)
        y_sq = e_sqY_A[alpha_p]
        z_raw = eisen_div_exact(alpha_p, y_sq)
        r_sq = (z_raw[0] + z_raw[1] * eisen_w_c) / (y_sq[0] + y_sq[1] * eisen_w_c)
        if p == 3:
            # Ramified: |R_sq| == 1 and R_sq^6 == 1!
            assert abs(abs(r_sq) - 1.0) < 1e-13 and abs((r_sq ** 6) - 1.0) < 1e-12
            e_trichotomy_counts["RAMIFIED_MU6"] += 1
        elif p % 3 == 1:
            # Split: |R_sq| == 1 and R_sq^6 != 1 (nontrivial Eisenstein Cayley circle!)
            assert abs(abs(r_sq) - 1.0) < 1e-13 and abs((r_sq ** 6) - 1.0) > 1e-3
            e_trichotomy_counts["SPLIT_CAYLEY_CIRCLE"] += 1
        else:
            # Inert: y_sq = (1, 0), |R_sq| == p > 1!
            assert y_sq == (1, 0) and abs(abs(r_sq) - p) < 1e-13
            e_trichotomy_counts["INERT_OUTSIDE_CIRCLE"] += 1

    elapsed = time.perf_counter() - t0
    receipt = {
        "run_id": "Run6-Imaginary-5UP-DualProcessions-v1",
        "elapsed_seconds": elapsed,
        "gaussian_Q1_N_le_10000": {
            "total_ge2_addresses_checked": g_c01_c04_checks,
            "c01_c04_prime_free_exact_matches": g_c01_c04_checks,
            "c05_inverse_truncation_A_exact": g_c05_checks_A,
            "c05_inverse_truncation_B_exact": g_c05_checks_B,
            "c12_high_stage_primes_gt_100": len(high_stage_g),
            "squares_diagonal_classification_A": dict(g_diag_counts_A),
            "squares_diagonal_classification_B": dict(g_diag_counts_B),
            "squares_diagonal_classification_fiber_exact_2D_C07": dict(g_diag_counts_fiber_exact),
            "r6_guard_p1_multi_balanced_squares": g_r6_guard_p1_multi_balanced_squares,
            "formulation_A_vs_B_unit_diffs": g_a_vs_b_unit_diffs,
            "formulation_A_vs_B_sq_diffs": g_a_vs_b_sq_diffs,
            "squier_3x3_cone_first_pick_angle_B_vs_lex_A": {
                "angle_first_B_picks_cone": g_angle_first_in_squier3_wins,
                "lex_first_A_picks_cone": g_lex_first_in_squier3_wins,
            },
            "symmetric_fiber_F_min_size_histogram": {str(k): v for k, v in sorted(g_fmin_sizes.items())},
            "symmetric_fiber_F_sq_size_histogram": {str(k): v for k, v in sorted(g_fsq_sizes.items())},
            "unit_rotor_carry_distribution_A": {str(list(k)): v for k, v in sorted(g_unit_rot_counts.items())},
            "max_hecke_psi1_reciprocity_err": g_max_psi1_rec_err,
            "max_hecke_psi2_reciprocity_err": g_max_psi2_rec_err,
            "real_axis_primes_le_100_trichotomy": dict(g_trichotomy_counts),
            "split_primes_exact_squier_cayley_seed_matches": squier_cayley_matches,
            "squier_3x3_cone_primes_extracted_from_R_sq": squier_3x3_cone_from_sqproc,
        },
        "eisenstein_S6_N_le_10000": {
            "total_ge2_addresses_checked": e_c01_c04_checks,
            "c05_inverse_truncation_A_and_B_exact": len(e_extracted_composites_A),
            "squares_diagonal_classification_A": dict(e_diag_counts_A),
            "real_axis_primes_le_100_mod3_trichotomy": dict(e_trichotomy_counts),
        },
        "all_checks_ok": True,
    }
    out_path = HERE / "imaginary_5up_dual_processions_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": True, "elapsed_seconds": elapsed, "receipt_path": str(out_path)}, indent=2))
    return receipt


if __name__ == "__main__":
    run_verification()
