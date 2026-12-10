#!/usr/bin/env python3
"""
Run 50 `T9-E` Probe — Crescent `#085` Normalized Pencil, Beltrami Shear Congruence,
Folded Reciprocal Absorber `v(s)` & Bernstein Moments, and Gaussian `Q1` Complex-Flicker
(`probe_r50_t9e_crescent085_folded_bernstein_gaussian.py`).

Strict `NFF-LAW-2c+` compliance:
- Pure Python-3 stdlib + `run50_native_tail9_engine` (`M0`) only.
- 0 floating-point literals, 0 `float()` calls, 0 JSON floats.
- 0 `pow(a, b, m)` 3-arg calls (pure `m0.mod_pow_iter`).
- 0 `gcd`, 0 Euclidean `while` swaps, 0 variable-step slices, 0 flat `lpf`/`spf` tables.
- Target primality / factorization checks in Track 3 strictly quarantined inside `postopen_verify_*`.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_LAB_DIR = Path(__file__).resolve().parent
if str(_LAB_DIR) not in sys.path:
    sys.path.insert(0, str(_LAB_DIR))

import run50_native_tail9_engine as m0  # noqa: E402

Rat = m0.Rat
CRat = Tuple[Rat, Rat]
GaussInt = Tuple[int, int]

_SMALL_PRIMES: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


# ---------------------------------------------------------------------------
# Pure Integer Rational & Complex-Rational Helpers (0 floats, 0 gcd)
# ---------------------------------------------------------------------------


def rat_reduce_factors(r: Rat, extra_factors: Sequence[int] = ()) -> Rat:
    """Deterministic prime/known-factor reduction with zero `gcd` and zero Euclidean `while`."""
    num, den = m0.rat_make(r[0], r[1])
    if num == 0 or den == 1:
        return (num, den)
    for f in extra_factors:
        if f > 1:
            while num % f == 0 and den % f == 0:
                num //= f
                den //= f
            if den == 1:
                return (num, 1)
    for p in _SMALL_PRIMES:
        while num % p == 0 and den % p == 0:
            num //= p
            den //= p
        if den == 1:
            return (num, 1)
    return (num, den)


def rat_abs(a: Rat) -> Rat:
    return (-a[0], a[1]) if a[0] < 0 else (a[0], a[1])


def rat_min(a: Rat, b: Rat) -> Rat:
    return a if m0.rat_le(a, b) else b


def crat_make(re: Rat, im: Rat, extra_factors: Sequence[int] = ()) -> CRat:
    return (rat_reduce_factors(re, extra_factors), rat_reduce_factors(im, extra_factors))


def crat_add(a: CRat, b: CRat, extra_factors: Sequence[int] = ()) -> CRat:
    return (
        rat_reduce_factors(m0.rat_add(a[0], b[0]), extra_factors),
        rat_reduce_factors(m0.rat_add(a[1], b[1]), extra_factors),
    )


def crat_sub(a: CRat, b: CRat, extra_factors: Sequence[int] = ()) -> CRat:
    return (
        rat_reduce_factors(m0.rat_sub(a[0], b[0]), extra_factors),
        rat_reduce_factors(m0.rat_sub(a[1], b[1]), extra_factors),
    )


def crat_mul(a: CRat, b: CRat, extra_factors: Sequence[int] = ()) -> CRat:
    re = m0.rat_sub(m0.rat_mul(a[0], b[0]), m0.rat_mul(a[1], b[1]))
    im = m0.rat_add(m0.rat_mul(a[0], b[1]), m0.rat_mul(a[1], b[0]))
    return (rat_reduce_factors(re, extra_factors), rat_reduce_factors(im, extra_factors))


def crat_conj(a: CRat) -> CRat:
    return (a[0], m0.rat_neg(a[1]))


def crat_norm_sq(a: CRat, extra_factors: Sequence[int] = ()) -> Rat:
    return rat_reduce_factors(
        m0.rat_add(m0.rat_mul(a[0], a[0]), m0.rat_mul(a[1], a[1])),
        extra_factors,
    )


def crat_div(a: CRat, b: CRat, extra_factors: Sequence[int] = ()) -> CRat:
    ns = crat_norm_sq(b, extra_factors)
    if ns[0] == 0:
        raise ZeroDivisionError("Complex rational division by zero")
    num_c = crat_mul(a, crat_conj(b), extra_factors)
    return (
        rat_reduce_factors(m0.rat_div(num_c[0], ns), extra_factors),
        rat_reduce_factors(m0.rat_div(num_c[1], ns), extra_factors),
    )


def crat_eq(a: CRat, b: CRat) -> bool:
    return m0.rat_eq(a[0], b[0]) and m0.rat_eq(a[1], b[1])


def crat_pow(a: CRat, exp: int, extra_factors: Sequence[int] = ()) -> CRat:
    if exp < 0:
        raise ValueError("exp must be >= 0")
    res: CRat = ((1, 1), (0, 1))
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = crat_mul(res, base, extra_factors)
        base = crat_mul(base, base, extra_factors)
        e >>= 1
    return res


def crat_is_real(a: CRat) -> bool:
    return a[1][0] == 0


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    kk = k if k <= n - k else n - k
    num = 1
    den = 1
    for i in range(1, kk + 1):
        num *= n - kk + i
        den *= i
    return num // den


# ---------------------------------------------------------------------------
# Track 1: Normalized Circle Pencil & Beltrami Shear Congruence (`C34-G1, G2, G9`)
# ---------------------------------------------------------------------------


def guard_crescent_domain(sigma: Rat, t: Rat, require_h_nonzero: bool = False) -> Rat:
    """`C34-G2`: Reject `s == 0`, `u(s) == 1`, and (when required) `h = 2*sigma - 1 == 0`."""
    s_norm_sq = m0.rat_add(m0.rat_mul(sigma, sigma), m0.rat_mul(t, t))
    if s_norm_sq[0] == 0:
        raise m0.AntiDriftViolation("C34-G2 violation: s == 0 excluded from Crescent #085 domain")
    h = m0.rat_sub(m0.rat_mul((2, 1), sigma), (1, 1))
    if require_h_nonzero and h[0] == 0:
        raise m0.AntiDriftViolation("C34-G2 violation: h = 2*sigma - 1 == 0 singular for Beltrami shear")
    return h


def u085_crat(s: CRat) -> CRat:
    """`#085` unit-disk coordinate `u(s) = 1 - 1/s`."""
    guard_crescent_domain(s[0], s[1], require_h_nonzero=False)
    one_c: CRat = ((1, 1), (0, 1))
    u = crat_sub(one_c, crat_div(one_c, s))
    if crat_eq(u, one_c):
        raise m0.AntiDriftViolation("C34-G2 violation: u(s) == 1 excluded")
    return u


def mobius_w_crat(s: CRat) -> CRat:
    """`#085` Möbius reciprocal `w(s) = (1 - s) / s`."""
    guard_crescent_domain(s[0], s[1], require_h_nonzero=False)
    one_c: CRat = ((1, 1), (0, 1))
    return crat_div(crat_sub(one_c, s), s)


def pencil_defect_direct(u: CRat, r: Rat) -> Rat:
    """Direct geometric circle-pencil defect `D_r(u) = |u - (1 - r)|^2 - r^2`."""
    center: CRat = (m0.rat_sub((1, 1), r), (0, 1))
    diff = crat_sub(u, center)
    return m0.rat_sub(crat_norm_sq(diff), m0.rat_mul(r, r))


def beltrami_shear_matrix(t: Rat, h: Rat) -> Tuple[Rat, Rat, Rat, Rat]:
    """
    2D Beltrami shear matrix `B(t, h) = [[1/h, -2t/h], [-2t/h, h + 4t^2/h]]` for `h > 0`.
    Returns `(b00, b01, b10, b11)`.
    """
    if h[0] <= 0:
        raise m0.AntiDriftViolation(f"C34-G2/G9 violation: Beltrami shear requires h > 0, got {h}")
    b00 = m0.rat_div((1, 1), h)
    b01 = m0.rat_div(m0.rat_mul((-2, 1), t), h)
    b10 = b01
    t_sq = m0.rat_mul(t, t)
    b11 = m0.rat_add(h, m0.rat_div(m0.rat_mul((4, 1), t_sq), h))
    return (b00, b01, b10, b11)


def beltrami_quad_form(mat: Tuple[Rat, Rat, Rat, Rat], x: Rat, y: Rat) -> Rat:
    b00, b01, b10, b11 = mat
    t1 = m0.rat_mul(m0.rat_mul(x, x), b00)
    t2 = m0.rat_mul(m0.rat_mul(x, y), m0.rat_add(b01, b10))
    t3 = m0.rat_mul(m0.rat_mul(y, y), b11)
    return m0.rat_add(m0.rat_add(t1, t2), t3)


def track1_crescent_pencil_and_beltrami(meter: m0.OperatorMeter) -> Dict[str, Any]:
    sigmas: List[Rat] = [
        (1, 4),
        (3, 8),
        (1, 2),
        (5, 8),
        (3, 4),
        (7, 8),
        (9, 10),
        (5, 4),
    ]
    heights: List[Rat] = [
        (0, 1),
        (1, 1),
        (12, 1),
        (10**6, 1),
        (10**12, 1),
        (10**18, 1),
        (10**24, 1),
    ]
    radii: List[Rat] = [(1, 2), (1, 1), (3, 2), (2, 1)]
    dilations: List[Rat] = [(2, 1), (3, 2), (5, 1), (10**6, 1)]

    pencil_checks = 0
    height_1e24_checks = 0
    dilation_checks = 0
    two_circle_checks = 0
    beltrami_det_one_checks = 0
    beltrami_quad_checks = 0
    schur_aggregate_checks = 0

    for sigma in sigmas:
        for t in heights:
            s: CRat = (sigma, t)
            u = u085_crat(s)
            w = mobius_w_crat(s)
            # Check u(s) = -w(s)
            neg_w: CRat = (m0.rat_neg(w[0]), m0.rat_neg(w[1]))
            if not crat_eq(u, neg_w):
                raise AssertionError(f"u(s) != -w(s) at s={s}")

            # R = |1 - u|^2 = 1 / (sigma^2 + t^2)
            one_c: CRat = ((1, 1), (0, 1))
            r_geom = crat_norm_sq(crat_sub(one_c, u))
            s_ns = crat_norm_sq(s)
            r_formula = m0.rat_div((1, 1), s_ns)
            if not m0.rat_eq(r_geom, r_formula):
                raise AssertionError(f"R mismatch at s={s}")

            # D_o = -D_1, D_i = D_{1/2}, D_o + 2*D_i == R, D_o / R == 2*sigma - 1
            d_1 = pencil_defect_direct(u, (1, 1))
            d_half = pencil_defect_direct(u, (1, 2))
            d_o = m0.rat_neg(d_1)
            d_i = d_half
            if not m0.rat_eq(m0.rat_add(d_o, m0.rat_mul((2, 1), d_i)), r_formula):
                raise AssertionError(f"D_o + 2 D_i != R at s={s}")
            two_sigma_m1 = m0.rat_sub(m0.rat_mul((2, 1), sigma), (1, 1))
            if not m0.rat_eq(m0.rat_div(d_o, r_formula), two_sigma_m1):
                raise AssertionError(f"D_o / R != 2*sigma - 1 at s={s}")

            for r in radii:
                d_r_direct = pencil_defect_direct(u, r)
                d_r_formula = m0.rat_mul(
                    m0.rat_sub((1, 1), m0.rat_mul((2, 1), m0.rat_mul(r, sigma))),
                    r_formula,
                )
                if not m0.rat_eq(d_r_direct, d_r_formula):
                    raise AssertionError(f"D_r identity failed at s={s}, r={r}")
                pencil_checks += 1
                if t[0] == 10**24:
                    height_1e24_checks += 1

                # k-dilation law: u(ks) = 1 + (u(s)-1)/k and k^2 * D_{r/k}(u(ks)) == D_r(u(s))
                for k in dilations:
                    ks: CRat = (m0.rat_mul(k, sigma), m0.rat_mul(k, t))
                    u_ks = u085_crat(ks)
                    u_ks_expected = crat_add(
                        one_c,
                        crat_div(crat_sub(u, one_c), (k, (0, 1))),
                    )
                    if not crat_eq(u_ks, u_ks_expected):
                        raise AssertionError(f"u(ks) dilation failed at s={s}, k={k}")
                    r_over_k = m0.rat_div(r, k)
                    d_dil = m0.rat_mul(m0.rat_mul(k, k), pencil_defect_direct(u_ks, r_over_k))
                    if not m0.rat_eq(d_dil, d_r_direct):
                        raise AssertionError(f"k^2 D_(r/k)(u(ks)) != D_r(u(s)) at s={s}, r={r}, k={k}")
                    dilation_checks += 1
                    if t[0] == 10**24:
                        height_1e24_checks += 1

            # Two-radius R recovery
            for i in range(len(radii)):
                for j in range(i + 1, len(radii)):
                    r1, r2 = radii[i], radii[j]
                    d1 = pencil_defect_direct(u, r1)
                    d2 = pencil_defect_direct(u, r2)
                    r_rec = m0.rat_div(
                        m0.rat_sub(m0.rat_mul(r2, d1), m0.rat_mul(r1, d2)),
                        m0.rat_sub(r2, r1),
                    )
                    if not m0.rat_eq(r_rec, r_formula):
                        raise AssertionError(f"Two-circle R recovery failed at s={s}, r1={r1}, r2={r2}")
                    two_circle_checks += 1
                    if t[0] == 10**24:
                        height_1e24_checks += 1

            meter.record_op("crescent_pencil_eval", count=1, prim_ops=24)

    # C34-G1 height-compression witness at sigma = 3/4, t = 10^24
    s_comp: CRat = ((3, 4), (10**24, 1))
    u_comp = u085_crat(s_comp)
    r_comp = m0.rat_div((1, 1), crat_norm_sq(s_comp))
    d1_comp = pencil_defect_direct(u_comp, (1, 1))
    do_over_r_comp = m0.rat_div(m0.rat_neg(d1_comp), r_comp)
    c34_g1_compression_verified = (
        m0.rat_eq(do_over_r_comp, (1, 2))
        and m0.rat_lt(rat_abs(d1_comp), (1, 10**47))
    )
    if not c34_g1_compression_verified:
        raise AssertionError("C34-G1 height compression witness failed")

    # C34-G2 domain singularity guards (s=0 and h=0 rejected)
    singular_guards_caught = 0
    for bad_fn in (
        lambda: guard_crescent_domain((0, 1), (0, 1), require_h_nonzero=False),
        lambda: u085_crat(((0, 1), (0, 1))),
        lambda: guard_crescent_domain((1, 2), (5, 1), require_h_nonzero=True),
        lambda: beltrami_shear_matrix((1, 1), (0, 1)),
    ):
        try:
            bad_fn()
        except m0.AntiDriftViolation:
            singular_guards_caught += 1
    if singular_guards_caught != 4:
        raise AssertionError("C34-G2 domain guard failed to reject singular points")

    # Beltrami shear congruence B(t, h) for h > 0
    h_vals: List[Rat] = [(1, 4), (1, 2), (3, 4), (1, 1), (5, 3)]
    vec_samples: List[Tuple[Rat, Rat]] = [
        ((1, 1), (0, 1)),
        ((0, 1), (1, 1)),
        ((3, 2), (-1, 3)),
        ((2 * 10**12, 1), (1, 1)),
    ]
    for h in h_vals:
        inv_h = m0.rat_div((1, 1), h)
        min_h = rat_min(h, inv_h)
        for t in heights:
            mat = beltrami_shear_matrix(t, h)
            b00, b01, b10, b11 = mat
            if not m0.rat_eq(b01, b10):
                raise AssertionError("Beltrami matrix not symmetric")
            det_b = m0.rat_sub(m0.rat_mul(b00, b11), m0.rat_mul(b01, b10))
            if not m0.rat_eq(det_b, (1, 1)):
                raise AssertionError(f"det B(t, h) != 1 at t={t}, h={h}: got {det_b}")
            beltrami_det_one_checks += 1
            for vx, vy in vec_samples:
                qb = beltrami_quad_form(mat, vx, vy)
                shear_x = m0.rat_sub(vx, m0.rat_mul((2, 1), m0.rat_mul(t, vy)))
                qb_formula = m0.rat_add(
                    m0.rat_div(m0.rat_mul(shear_x, shear_x), h),
                    m0.rat_mul(h, m0.rat_mul(vy, vy)),
                )
                if not m0.rat_eq(qb, qb_formula) or not m0.rat_le((0, 1), qb):
                    raise AssertionError(f"Q_B congruence/PSD failed at t={t}, h={h}")
                adapted_norm_sq = m0.rat_add(m0.rat_mul(shear_x, shear_x), m0.rat_mul(vy, vy))
                adapted_lb = m0.rat_mul(min_h, adapted_norm_sq)
                if not m0.rat_le(adapted_lb, qb):
                    raise AssertionError("Shear-adapted lower bound failed")
                beltrami_quad_checks += 1
            meter.record_op("beltrami_shear_eval", count=1, prim_ops=16)

    # Positive aggregate Schur determinant identity: det(sum w_i B(t_i, h_i)) == S*P + 4*(S*V - M^2)
    agg_cases = [
        [((1, 1), (1, 2), (0, 1)), ((2, 1), (3, 4), (5, 1))],
        [((1, 3), (1, 4), (2, 1)), ((2, 3), (3, 2), (7, 1)), ((1, 1), (5, 4), (10**12, 1))],
    ]
    for grp in agg_cases:
        agg = ((0, 1), (0, 1), (0, 1), (0, 1))
        s_acc = (0, 1)
        m_acc = (0, 1)
        p_acc = (0, 1)
        v_acc = (0, 1)
        for w_i, h_i, t_i in grp:
            b_i = beltrami_shear_matrix(t_i, h_i)
            agg = (
                m0.rat_add(agg[0], m0.rat_mul(w_i, b_i[0])),
                m0.rat_add(agg[1], m0.rat_mul(w_i, b_i[1])),
                m0.rat_add(agg[2], m0.rat_mul(w_i, b_i[2])),
                m0.rat_add(agg[3], m0.rat_mul(w_i, b_i[3])),
            )
            w_over_h = m0.rat_div(w_i, h_i)
            s_acc = m0.rat_add(s_acc, w_over_h)
            m_acc = m0.rat_add(m_acc, m0.rat_mul(w_over_h, t_i))
            p_acc = m0.rat_add(p_acc, m0.rat_mul(w_i, h_i))
            v_acc = m0.rat_add(v_acc, m0.rat_mul(w_over_h, m0.rat_mul(t_i, t_i)))
        det_agg = m0.rat_sub(m0.rat_mul(agg[0], agg[3]), m0.rat_mul(agg[1], agg[2]))
        schur_rhs = m0.rat_add(
            m0.rat_mul(s_acc, p_acc),
            m0.rat_mul((4, 1), m0.rat_sub(m0.rat_mul(s_acc, v_acc), m0.rat_mul(m_acc, m_acc))),
        )
        if not m0.rat_eq(det_agg, schur_rhs) or not m0.rat_lt((0, 1), det_agg):
            raise AssertionError("Positive weighted Beltrami Schur determinant failed")
        schur_aggregate_checks += 1

    # Mandatory C34-G9 Indefinite Counterexample: B(0, 1/2) - B(0, 3/4) = diag(2/3, -1/4), det = -1/6 < 0
    b_half = beltrami_shear_matrix((0, 1), (1, 2))
    b_three_quarter = beltrami_shear_matrix((0, 1), (3, 4))
    b_diff = (
        m0.rat_sub(b_half[0], b_three_quarter[0]),
        m0.rat_sub(b_half[1], b_three_quarter[1]),
        m0.rat_sub(b_half[2], b_three_quarter[2]),
        m0.rat_sub(b_half[3], b_three_quarter[3]),
    )
    det_diff = m0.rat_sub(m0.rat_mul(b_diff[0], b_diff[3]), m0.rat_mul(b_diff[1], b_diff[2]))
    q_diff_10 = beltrami_quad_form(b_diff, (1, 1), (0, 1))
    q_diff_01 = beltrami_quad_form(b_diff, (0, 1), (1, 1))
    indefinite_verified = (
        m0.rat_eq(b_diff[0], (2, 3))
        and m0.rat_eq(b_diff[1], (0, 1))
        and m0.rat_eq(b_diff[2], (0, 1))
        and m0.rat_eq(b_diff[3], (-1, 4))
        and m0.rat_eq(det_diff, (-1, 6))
        and m0.rat_lt(det_diff, (0, 1))
        and m0.rat_lt((0, 1), q_diff_10)
        and m0.rat_lt(q_diff_01, (0, 1))
    )
    if not indefinite_verified:
        raise AssertionError("C34-G9 Beltrami signed difference counterexample failed")

    return {
        "pencil_checks": pencil_checks,
        "height_1e24_checks_passed": height_1e24_checks,
        "dilation_checks": dilation_checks,
        "two_circle_checks": two_circle_checks,
        "singular_guards_caught": singular_guards_caught,
        "c34_g1_compression_verified": c34_g1_compression_verified,
        "beltrami_det_one_checks": beltrami_det_one_checks,
        "beltrami_quad_checks": beltrami_quad_checks,
        "schur_aggregate_checks": schur_aggregate_checks,
        "beltrami_signed_diff_indefinite_verified": indefinite_verified,
        "signed_diff_diag": [list(b_diff[0]), list(b_diff[3])],
        "signed_diff_det": list(det_diff),
    }


# ---------------------------------------------------------------------------
# Track 2: Folded Absorber `v(s)` & Genus-Zero `Xi(w)` Bernstein Receiver (`C34-G7, G8`)
# ---------------------------------------------------------------------------


def folded_absorber_v(s: CRat, extra_factors: Sequence[int] = ()) -> CRat:
    """Folded reciprocal absorber `v(s) = 1 / (4 * s * (1 - s))`."""
    one_c: CRat = ((1, 1), (0, 1))
    if crat_eq(s, ((0, 1), (0, 1))) or crat_eq(s, one_c):
        raise m0.AntiDriftViolation("Folded absorber v(s) singular at s = 0 or s = 1")
    denom = crat_mul(((4, 1), (0, 1)), crat_mul(s, crat_sub(one_c, s), extra_factors), extra_factors)
    return crat_div(one_c, denom, extra_factors)


def folded_product_coeffs(atoms: Sequence[Tuple[CRat, int]], extra_factors: Sequence[int] = ()) -> List[Rat]:
    """
    Expand `Xi(w) = prod_j (1 - v_j * w)^{m_j} = sum_{n=0}^D a_n w^n` (conjugate-symmetric atoms
    have exact real rational coefficients `a_n`).
    """
    poly: List[CRat] = [((1, 1), (0, 1))]
    for v_j, mult in atoms:
        for _ in range(mult):
            new_poly: List[CRat] = [((0, 1), (0, 1))] * (len(poly) + 1)
            for idx, coeff in enumerate(poly):
                new_poly[idx] = crat_add(new_poly[idx], coeff, extra_factors)
                term = crat_mul(coeff, v_j, extra_factors)
                new_poly[idx + 1] = crat_sub(new_poly[idx + 1], term, extra_factors)
            poly = new_poly
    real_coeffs: List[Rat] = []
    for c in poly:
        if not crat_is_real(c):
            raise ValueError(f"Non-real folded polynomial coefficient {c}: atoms not conjugation-invariant")
        real_coeffs.append(rat_reduce_factors(c[0], extra_factors))
    return real_coeffs


def newton_girard_moments(a_coeffs: Sequence[Rat], max_ell: int, extra_factors: Sequence[int] = ()) -> List[Rat]:
    """
    Exact Newton-Girard recurrence from `F(w) = sum_{n >= 0} a_n w^n` (`a_0 = 1`):
      `M_{n+1} = -(n+1) * a_{n+1} - sum_{j=1}^n a_j * M_{n-j+1}`
    Returns list `[M_1, M_2, ..., M_{max_ell}]` (0-indexed: `M[ell - 1] = M_ell`).
    """
    if not a_coeffs or not m0.rat_eq(a_coeffs[0], (1, 1)):
        raise ValueError("Normalized folded product requires a_0 == 1")
    moments: List[Rat] = []
    deg = len(a_coeffs) - 1
    for n in range(max_ell):
        idx = n + 1
        a_next = a_coeffs[idx] if idx <= deg else (0, 1)
        acc = m0.rat_mul((-idx, 1), a_next)
        lim = n if n <= deg else deg
        for j in range(1, lim + 1):
            acc = m0.rat_sub(acc, m0.rat_mul(a_coeffs[j], moments[n - j]))
        moments.append(rat_reduce_factors(acc, extra_factors))
    return moments


def bernstein_weights(moments: Sequence[Rat], deg: int, extra_factors: Sequence[int] = ()) -> List[Rat]:
    """
    Bernstein receiver weights of degree `deg`:
      `H_{n,k} = binom(n, k) * sum_{r=0}^{n-k} (-1)^r * binom(n-k, r) * M_{k+r+1}`
    Requires `len(moments) >= deg + 1`.
    """
    if len(moments) < deg + 1:
        raise ValueError("Insufficient moments for Bernstein degree")
    out: List[Rat] = []
    for k in range(deg + 1):
        c_nk = _binom(deg, k)
        s_acc = (0, 1)
        for r in range(deg - k + 1):
            c_nkr = _binom(deg - k, r)
            sign = -1 if (r & 1) else 1
            term = m0.rat_mul((sign * c_nkr, 1), moments[k + r])
            s_acc = m0.rat_add(s_acc, term)
        out.append(rat_reduce_factors(m0.rat_mul((c_nk, 1), s_acc), extra_factors))
    return out


def fold_central_orbit_guarded(central_order: int, allow_odd_strip: bool) -> Dict[str, Any]:
    """
    `C34-G7` Central Orbit Parity Guard:
    Even order `2m -> m` folds directly at `v = 1`.
    Odd order `2m + 1` MUST strip the forced central factor `(s - 1/2)` first (`allow_odd_strip=True`);
    blind halving is rejected with `AntiDriftViolation`.
    """
    if central_order < 0:
        raise ValueError("central_order must be >= 0")
    if central_order % 2 == 1 and not allow_odd_strip:
        raise m0.AntiDriftViolation(
            f"C34-G7 violation: blind halving of odd central order {central_order} without stripping s=1/2"
        )
    forced_central_factor = central_order % 2
    remaining_even = central_order - forced_central_factor
    return {
        "input_central_order": central_order,
        "forced_central_factor_stripped": forced_central_factor,
        "folded_v1_order": remaining_even // 2,
    }


def track2_folded_absorber_and_bernstein(bank_small: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    # 1. Reflection invariance, (2 - u - u^-1)/4 == v(s), conjugation covariance, and h=0 support iff
    test_points: List[Tuple[CRat, bool]] = [
        (((1, 2), (0, 1)), True),
        (((1, 2), (1, 1)), True),
        (((1, 2), (7, 1)), True),
        (((1, 2), (10**12, 1)), True),
        (((1, 2), (10**24, 1)), True),
        (((2, 3), (0, 1)), False),
        (((3, 4), (1, 2)), False),
        (((3, 4), (10**24, 1)), False),
    ]
    one_c: CRat = ((1, 1), (0, 1))
    two_c: CRat = ((2, 1), (0, 1))
    four_c: CRat = ((4, 1), (0, 1))
    absorber_checks = 0

    for s, expected_crit in test_points:
        s_refl = crat_sub(one_c, s)
        v1 = folded_absorber_v(s)
        v2 = folded_absorber_v(s_refl)
        if not crat_eq(v1, v2):
            raise AssertionError(f"v(s) != v(1-s) at s={s}")
        v_conj = folded_absorber_v(crat_conj(s))
        if not crat_eq(v_conj, crat_conj(v1)):
            raise AssertionError(f"v(conj(s)) != conj(v(s)) at s={s}")
        u = u085_crat(s)
        u_inv = crat_div(one_c, u)
        v_from_u = crat_div(crat_sub(two_c, crat_add(u, u_inv)), four_c)
        if not crat_eq(v1, v_from_u):
            raise AssertionError(f"(2 - u - u^-1)/4 != 1/(4s(1-s)) at s={s}")

        is_in_01 = crat_is_real(v1) and m0.rat_lt((0, 1), v1[0]) and m0.rat_le(v1[0], (1, 1))
        if is_in_01 != expected_crit:
            raise AssertionError(f"Critical-line support equivalence failed at s={s}")
        absorber_checks += 1
        meter.record_op("folded_absorber_eval", count=1, prim_ops=20)

    # 2. C34-G7 Odd-parity central guard + synthetic 13-root -> 7-atom orbit table
    blind_odd_rejected = False
    try:
        fold_central_orbit_guarded(3, allow_odd_strip=False)
    except m0.AntiDriftViolation:
        blind_odd_rejected = True
    stripped_odd = fold_central_orbit_guarded(3, allow_odd_strip=True)
    even_fold = fold_central_orbit_guarded(2, allow_odd_strip=False)
    # 6 off-center orbits (orders 2,2,2,1,1,3, each size 2 -> 12 roots, sum 22) + 1 central root order 2 -> 13 roots, sum 24
    # Folded atoms: 7, folded product order sum: 2+2+2+1+1+3+1 = 12
    orbit_orders = [(2, 2), (2, 2), (2, 2), (2, 1), (2, 1), (2, 3), (1, 2)]
    unfolded_roots = sum(sz for sz, _ in orbit_orders)
    unfolded_order_sum = sum(sz * mult for sz, mult in orbit_orders)
    folded_atoms_cnt = len(orbit_orders)
    folded_order_sum = sum(mult if sz == 2 else fold_central_orbit_guarded(mult, allow_odd_strip=False)["folded_v1_order"] for sz, mult in orbit_orders)
    odd_guard_verified = (
        blind_odd_rejected
        and stripped_odd["forced_central_factor_stripped"] == 1
        and stripped_odd["folded_v1_order"] == 1
        and even_fold["folded_v1_order"] == 1
        and unfolded_roots == 13
        and unfolded_order_sum == 24
        and folded_atoms_cnt == 7
        and folded_order_sum == 12
    )
    if not odd_guard_verified:
        raise AssertionError("C34-G7 central orbit parity guard verification failed")

    # 3. Synthetic Genus-Zero Xi(w) Newton-Girard & Bernstein Receiver Cases (`FOLDED_SPECTRAL_MOMENTS.json` parity)
    deg_max = 16
    bernstein_checks = 0
    ng_checks = 0

    def _run_spectral_case(
        name: str, atoms: Sequence[Tuple[CRat, int]], extra_factors: Sequence[int]
    ) -> Dict[str, Any]:
        nonlocal bernstein_checks, ng_checks
        a_coeffs = folded_product_coeffs(atoms, extra_factors)
        moments_ng = newton_girard_moments(a_coeffs, deg_max + 1, extra_factors)
        # Verify Newton-Girard matches direct power sums sum_j m_j v_j^ell
        for ell in range(1, deg_max + 2):
            direct = ((0, 1), (0, 1))
            for v_j, m_j in atoms:
                p_j = crat_pow(v_j, ell, extra_factors)
                direct = crat_add(direct, crat_mul(((m_j, 1), (0, 1)), p_j, extra_factors), extra_factors)
            if not crat_is_real(direct) or not m0.rat_eq(direct[0], moments_ng[ell - 1]):
                raise AssertionError(f"Newton-Girard mismatch in {name} at ell={ell}")
            ng_checks += 1
        neg_cnt = 0
        first_neg: Optional[Tuple[int, int]] = None
        deg16_min_num_sign = 1
        for n in range(1, deg_max + 1):
            h_row = bernstein_weights(moments_ng, n, extra_factors)
            for k, val in enumerate(h_row):
                bernstein_checks += 1
                if val[0] < 0:
                    neg_cnt += 1
                    if first_neg is None:
                        first_neg = (n, k)
                    if n == deg_max:
                        deg16_min_num_sign = -1
            # Verify sum_k H_{n,k} == M_1
            row_sum = (0, 1)
            for val in h_row:
                row_sum = rat_reduce_factors(m0.rat_add(row_sum, val), extra_factors)
            if not m0.rat_eq(row_sum, moments_ng[0]):
                raise AssertionError(f"Bernstein partition of unity failed in {name} at deg={n}")
        meter.record_op("newton_girard_bernstein_eval", count=1, prim_ops=(deg_max + 1) * (deg_max + 2))
        return {
            "name": name,
            "a_coeffs_len": len(a_coeffs),
            "negative_count_up_to_16": neg_cnt,
            "first_negative": list(first_neg) if first_neg is not None else None,
            "deg16_all_positive": (deg16_min_num_sign > 0 and all(
                val[0] > 0 for val in bernstein_weights(moments_ng, deg_max, extra_factors)
            )),
            "moments": moments_ng,
        }

    # Case A: critical_line (atoms in (0, 1])
    crit_atoms: List[Tuple[CRat, int]] = [
        (((1, 1), (0, 1)), 1),
        (((1, 5), (0, 1)), 2),
        (((1, 197), (0, 1)), 1),
    ]
    res_crit = _run_spectral_case("critical_line", crit_atoms, (5, 197))

    # Case B: real_offline (v = 4/3 > 1)
    real_off_atoms: List[Tuple[CRat, int]] = [(((4, 3), (0, 1)), 2)]
    res_real_off = _run_spectral_case("real_offline", real_off_atoms, (3,))

    # Case C: complex_offline (v = (268 +- 64i)/4745)
    c_off_atoms: List[Tuple[CRat, int]] = [
        (((268, 4745), (64, 4745)), 1),
        (((268, 4745), (-64, 4745)), 1),
    ]
    res_comp_off = _run_spectral_case("complex_offline", c_off_atoms, (4745,))

    # Case D: cosmic_offline height t = 10^24, sigma = 3/4 (s = 3/4 + i * 10^24)
    # v(3/4 + i * 10^24) = (64*10^48 + 12 +- 32*10^24 i) / (256*10^96 + 160*10^48 + 9)
    s_cosmic: CRat = ((3, 4), (10**24, 1))
    v_cosmic = folded_absorber_v(s_cosmic)
    d_cosmic = v_cosmic[0][1]
    cosmic_atoms: List[Tuple[CRat, int]] = [
        (v_cosmic, 1),
        (crat_conj(v_cosmic), 1),
    ]
    res_cosmic = _run_spectral_case("cosmic_offline_1e24", cosmic_atoms, (d_cosmic,))

    # Mandatory C34-G8 negative control verification on cosmic_offline_1e24:
    # 1. All finite Bernstein weights H_{n,k} for 1 <= n <= 16 are strictly positive (`negative_count_up_to_16 == 0`).
    # 2. Yet v_cosmic is off-line (`Im(v_cosmic) != 0`), AND:
    #    - Isolating linear witness M_2 - alpha * M_1 = -2 * beta^2 < 0
    #    - Nonnegative quadratic-on-[0,1] witness (x - alpha)^2 gives M_3 - 2*alpha*M_2 + alpha^2*M_1 = -2*alpha*beta^2 < 0
    #      (proving no positive measure on [0, 1] can represent M_ell, hence higher-degree H_{n,k} MUST fail!)
    alpha_c = v_cosmic[0]
    beta_c = v_cosmic[1]
    m1_c, m2_c, m3_c = res_cosmic["moments"][0], res_cosmic["moments"][1], res_cosmic["moments"][2]
    linear_witness = rat_reduce_factors(m0.rat_sub(m2_c, m0.rat_mul(alpha_c, m1_c)), (d_cosmic,))
    expected_lin = rat_reduce_factors(m0.rat_mul((-2, 1), m0.rat_mul(beta_c, beta_c)), (d_cosmic,))
    quad_witness = rat_reduce_factors(
        m0.rat_add(
            m0.rat_sub(m3_c, m0.rat_mul((2, 1), m0.rat_mul(alpha_c, m2_c))),
            m0.rat_mul(m0.rat_mul(alpha_c, alpha_c), m1_c),
        ),
        (d_cosmic,),
    )
    expected_quad = rat_reduce_factors(
        m0.rat_mul((-2, 1), m0.rat_mul(alpha_c, m0.rat_mul(beta_c, beta_c))),
        (d_cosmic,),
    )
    neg_control_1e24_caught = (
        res_crit["negative_count_up_to_16"] == 0
        and res_real_off["first_negative"] == [1, 0]
        and res_comp_off["first_negative"] == [6, 6]
        and res_cosmic["negative_count_up_to_16"] == 0
        and bool(res_cosmic["deg16_all_positive"])
        and (not crat_is_real(v_cosmic))
        and m0.rat_eq(linear_witness, expected_lin)
        and linear_witness[0] < 0
        and m0.rat_eq(quad_witness, expected_quad)
        and quad_witness[0] < 0
    )
    if not neg_control_1e24_caught:
        raise AssertionError("C34-G8 height-1e24 Bernstein negative control check failed")

    # 4. Exact rational prime-power Dirichlet coefficient mapping a_n -> M_ell -> H_{n,k}
    # (a) Critical-line prime-power atom product over #171 primes p <= 13: v_p = 1/(1 + p^2) in (0, 1)
    pp_primes = [p for p in bank_small if p <= 13]
    pp_atoms: List[Tuple[CRat, int]] = [
        (((1, 1 + p * p), (0, 1)), 1) for p in pp_primes
    ]
    pp_factors = tuple(1 + p * p for p in pp_primes)
    pp_a = folded_product_coeffs(pp_atoms, pp_factors)
    pp_m = newton_girard_moments(pp_a, 7, pp_factors)
    pp_h6 = bernstein_weights(pp_m, 6, pp_factors)
    pp_atom_all_pos = all(val[0] > 0 for val in pp_h6)

    # (b) Direct prime-power Dirichlet chi_{-4} polynomial truncation F_chi(w) = 1 + sum_{n=1}^6 a_n w^n
    # where a_n = chi_{-4}(p^e) / (n+1)^2 if n+1 = p^e else 0 (using m0.chiral_lane for p != 2)
    dirichlet_a: List[Rat] = [(1, 1)]
    for n in range(1, 7):
        idx = n + 1
        pp_val = (0, 1)
        for p in pp_primes:
            tmp = idx
            while tmp % p == 0:
                tmp //= p
            if tmp == 1:
                if p == 2:
                    chi = 0
                else:
                    lane = m0.chiral_lane(idx, meter=meter)
                    chi = 1 if lane == "W+" else -1
                pp_val = (chi, idx * idx)
                break
        dirichlet_a.append(pp_val)
    dirichlet_m = newton_girard_moments(dirichlet_a, 7)
    dirichlet_h6 = bernstein_weights(dirichlet_m, 6)

    return {
        "absorber_checks": absorber_checks,
        "odd_parity_central_guard_verified": odd_guard_verified,
        "newton_girard_checks": ng_checks,
        "bernstein_weight_checks": bernstein_checks,
        "negative_control_1e24_caught": neg_control_1e24_caught,
        "cases": {
            "critical_line_neg": res_crit["negative_count_up_to_16"],
            "real_offline_first_neg": res_real_off["first_negative"],
            "complex_offline_first_neg": res_comp_off["first_negative"],
            "cosmic_1e24_deg16_neg": res_cosmic["negative_count_up_to_16"],
            "cosmic_1e24_quad_witness_neg": quad_witness[0] < 0,
        },
        "prime_power_dirichlet_deg6": {
            "pp_atom_h6_all_pos": pp_atom_all_pos,
            "dirichlet_chi4_a_len": len(dirichlet_a),
            "dirichlet_chi4_h6_neg_count": sum(1 for v in dirichlet_h6 if v[0] < 0),
        },
        "uniform_all_degree_L_positivity_open": True,
    }


# ---------------------------------------------------------------------------
# Track 3: Gaussian `Q1` Complex-Flicker Overcount Elimination (`C34-G6`)
# ---------------------------------------------------------------------------


def gauss_mul(a: GaussInt, b: GaussInt) -> GaussInt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_pow(a: GaussInt, e: int) -> GaussInt:
    res: GaussInt = (1, 0)
    base = a
    k = e
    while k > 0:
        if k & 1:
            res = gauss_mul(res, base)
        base = gauss_mul(base, base)
        k >>= 1
    return res


def gauss_norm_sq(a: GaussInt) -> int:
    return a[0] * a[0] + a[1] * a[1]


def gauss_divides(pi: GaussInt, z: GaussInt) -> bool:
    a, b = pi
    x, y = z
    n = a * a + b * b
    return (x * a + y * b) % n == 0 and (y * a - x * b) % n == 0


def gauss_quotient(z: GaussInt, pi: GaussInt) -> GaussInt:
    a, b = pi
    x, y = z
    n = a * a + b * b
    re = x * a + y * b
    im = y * a - x * b
    if re % n != 0 or im % n != 0:
        raise ValueError(f"{pi} does not divide {z}")
    return (re // n, im // n)


def gauss_norm_conj(z: GaussInt) -> GaussInt:
    """`gaussNormConj z = gaussPrimaryPart (gaussConj z)` on `Q1` (`x > 0, y >= 0`)."""
    x, y = z
    if x <= 0 or y < 0:
        raise ValueError(f"Expected primary Q1 Gaussian integer, got {z}")
    return (x, 0) if y == 0 else (y, x)


def gauss_primary_decompose(z: GaussInt) -> Tuple[GaussInt, GaussInt]:
    """Return `(u, primary)` with `u in {1, -1, i, -i}`, `primary in Q1`, `u * primary == z`."""
    x, y = z
    if x == 0 and y == 0:
        raise ValueError("0 has no primary decomposition")
    if x > 0 and y >= 0:
        return ((1, 0), (x, y))
    if x <= 0 and y > 0:
        return ((0, 1), (y, -x))
    if x < 0 and y <= 0:
        return ((-1, 0), (-x, -y))
    return ((0, -1), (-y, x))


def build_primary_gaussian_primes_from_bank(
    rational_bank: Sequence[int], norm_limit: int, meter: m0.OperatorMeter
) -> List[GaussInt]:
    """
    Reconstruct primary `Q1` Gaussian primes with `N(pi) <= norm_limit` strictly from
    `#171`-generated rational primes and `m0.chiral_lane` (`W+` splits, `W-` inert).
    """
    gprimes: List[GaussInt] = []
    for p in rational_bank:
        if p > norm_limit:
            break
        if p == 2:
            gprimes.append((1, 1))
        else:
            lane = m0.chiral_lane(p, meter=meter)
            if lane == "W-":
                if p * p <= norm_limit:
                    gprimes.append((p, 0))
            elif lane == "W+":
                lim_a = m0.isqrt(p // 2)
                for a in range(1, lim_a + 1):
                    rem = p - a * a
                    b = m0.isqrt(rem)
                    if b * b == rem and a < b:
                        gprimes.append((a, b))
                        gprimes.append((b, a))
                        break
    gprimes.sort(key=lambda z: (z[0] * z[0] + z[1] * z[1], z[0], z[1]))
    return gprimes


def gauss_pow_clock(pi: GaussInt, e: int, meter: m0.OperatorMeter) -> Tuple[int, int, int]:
    """
    Pure zero-`gcd` `gaussPowClock(pi, e) = (row_step, period, advance)` matching
    `ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge.gaussPowClock` for primary Gaussian prime `pi`.
    """
    if e == 0:
        return (1, 1, 0)
    a, b = pi
    if b == 0:
        # Inert rational prime p == 3 mod 4: pi^e = (p^e, 0)
        pe = a ** e
        return (pe, pe, 0)
    if a == 1 and b == 1:
        # Ramified prime (1 + i): (1 + i)^e has row_step = 2^(e // 2), q = 2 if e odd else 1
        g = 1 << (e >> 1)
        q = 2 if (e & 1) else 1
        slope = 1 if (e & 1) else 0
        return (g, g * q, slope * g)
    # Split prime p == 1 mod 4: pi^e = (dx, dy) is primitive (gcd(dx, dy) == 1), q = p^e
    p = a * a + b * b
    dx, dy = gauss_pow(pi, e)
    q = p ** e
    phi_q = (p ** (e - 1)) * (p - 1)
    # Modular inverse dy^{-1} mod p^e via Euler totient and pure iterative mod_pow_iter (0 gcd!)
    inv_dy = m0.mod_pow_iter(dy % q, phi_q - 1, q, meter=meter)
    slope = (dx * inv_dy) % q
    return (1, q, slope)


def column_lattice_row_scan(clk: Tuple[int, int, int], x: int, y: int) -> bool:
    row_step, period, advance = clk
    return (y % row_step == 0) and ((x - advance * (y // row_step)) % period == 0)


def postopen_verify_gaussian_q1_box(
    gprimes: Sequence[GaussInt], meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    STRICTLY QUARANTINED post-open verifier for `Q1(32) = {(x, y) : 1 <= x <= 32, 0 <= y <= 32, x^2+y^2 >= 2}`
    and `gaussPowClock_timing_offset` bindings.
    """
    cells: List[GaussInt] = [
        (x, y) for x in range(1, 33) for y in range(0, 33) if x * x + y * y >= 2
    ]
    gprime_set = set(gprimes)
    gprime_norms = [(pi, gauss_norm_sq(pi)) for pi in gprimes]

    primes_in_box = 0
    composites_in_box = 0
    proper_source_hits = 0
    full_records = 0
    exponent_depth_mass = 0
    conj_support_checks = 0
    same_norm_ties = 0
    conj_flips = 0

    for z in cells:
        nz = gauss_norm_sq(z)
        if z in gprime_set:
            primes_in_box += 1
        else:
            composites_in_box += 1

        divs: List[Tuple[GaussInt, int]] = []
        for pi, npi in gprime_norms:
            if npi > nz:
                break
            if gauss_divides(pi, z):
                if npi * npi <= nz:
                    proper_source_hits += 1
                exp = 0
                cur = z
                while gauss_divides(pi, cur):
                    cur = gauss_quotient(cur, pi)
                    exp += 1
                divs.append((pi, exp))
                full_records += 1
                exponent_depth_mass += exp

        lpf = divs[0][0]
        min_norm = gauss_norm_sq(lpf)
        if sum(1 for pi, _ in divs if gauss_norm_sq(pi) == min_norm) > 1:
            same_norm_ties += 1

        zc = gauss_norm_conj(z)
        zc_n = gauss_norm_sq(zc)
        zc_divs: List[Tuple[GaussInt, int]] = []
        for pi, npi in gprime_norms:
            if npi > zc_n:
                break
            if gauss_divides(pi, zc):
                exp_c = 0
                cur_c = zc
                while gauss_divides(pi, cur_c):
                    cur_c = gauss_quotient(cur_c, pi)
                    exp_c += 1
                zc_divs.append((pi, exp_c))

        # Check full conjugation support transport: (pi, e) | z <=> (normConj(pi), e) | normConj(z)
        trans_ok = sorted((gauss_norm_conj(pi), e) for pi, e in divs) == sorted(zc_divs)
        if not trans_ok:
            raise AssertionError(f"Conjugation support transport failed at {z}")
        conj_support_checks += 1

        lpf_c = zc_divs[0][0]
        if lpf_c != gauss_norm_conj(lpf):
            conj_flips += 1

    # Explicit 5 = (1+2i)(2+i)(-i) control
    prod_5 = gauss_mul(gauss_mul((1, 2), (2, 1)), (0, -1))
    normlex_12_lt_21 = (gauss_norm_sq((1, 2)), 1, 2) < (gauss_norm_sq((2, 1)), 2, 1)
    if prod_5 != (5, 0) or not normlex_12_lt_21:
        raise AssertionError("5 = (1+2i)(2+i)(-i) normlex control failed")

    # Bind gaussPowClock_timing_offset on representative primary Gaussian primes (ramified, inert, split)
    clock_samples = [(1, 1), (3, 0), (1, 2), (2, 1), (3, 2), (2, 3), (7, 0), (1, 4), (4, 1)]
    clock_offset_checks = 0
    unit_carry_checks = 0
    units: Tuple[GaussInt, ...] = ((1, 0), (-1, 0), (0, 1), (0, -1))
    for pi in clock_samples:
        npi = gauss_norm_sq(pi)
        prev_clk: Optional[Tuple[int, int, int]] = None
        for e in range(0, 4):
            clk = gauss_pow_clock(pi, e, meter=meter)
            r_step, per, adv = clk
            if not (0 < r_step and 0 < per and adv < per and per * r_step == npi ** e):
                raise AssertionError(f"gaussPowClock spec failed for pi={pi}, e={e}: {clk}")
            pi_e = gauss_pow(pi, e)
            # Verify columnLatticeRowScan matches exact Gaussian divisibility & unit invariance
            for x in range(-4, 10):
                for y in range(-4, 10):
                    hit_clk = column_lattice_row_scan(clk, x, y)
                    hit_div = gauss_divides(pi_e, (x, y))
                    if hit_clk != hit_div:
                        raise AssertionError(f"rowScan != divides at pi={pi}, e={e}, (x,y)=({x},{y})")
                    if e >= 1 and prev_clk is not None and hit_clk and not column_lattice_row_scan(prev_clk, x, y):
                        raise AssertionError(f"Power monotonicity failed at pi={pi}, e={e}")
            for u in units:
                u_pi_e = gauss_mul(u, pi_e)
                u_back, prim = gauss_primary_decompose(u_pi_e)
                if gauss_mul(u_back, prim) != u_pi_e:
                    raise AssertionError("Primary decompose roundtrip failed")
                unit_carry_checks += 1
            if e >= 1 and prev_clk is not None:
                pr, pp, pa = prev_clk
                if (
                    r_step % pr != 0
                    or per % pp != 0
                    or (adv - pa * (r_step // pr)) % pp != 0
                ):
                    raise AssertionError(f"gaussPowClock_timing_offset alignment failed at pi={pi}, e={e}")
                clock_offset_checks += 1
            prev_clk = clk

    duplicates_removed = proper_source_hits - composites_in_box
    meter.record_op("postopen_verify_gaussian_q1_box", count=1, prim_ops=len(cells) * 40)
    return {
        "cells": len(cells),
        "prime_bank_len": len(gprimes),
        "primes_in_box": primes_in_box,
        "composites_in_box": composites_in_box,
        "proper_source_hits": proper_source_hits,
        "duplicates_removed": duplicates_removed,
        "full_records": full_records,
        "exponent_depth_mass": exponent_depth_mass,
        "conj_support_checks": conj_support_checks,
        "same_norm_ties": same_norm_ties,
        "conjugation_flips": conj_flips,
        "clock_offset_checks": clock_offset_checks,
        "unit_carry_checks": unit_carry_checks,
        "norm5_tie_witness_ok": True,
    }


def track3_gaussian_q1_complex_flicker(meter: m0.OperatorMeter) -> Dict[str, Any]:
    bank_2048 = m0.generate_primes_up_to(2048, meter=meter)
    gprimes = build_primary_gaussian_primes_from_bank(bank_2048, 2048, meter=meter)
    meter.record_op("gaussian_q1_flicker_clock", count=1, prim_ops=len(gprimes))
    verified = postopen_verify_gaussian_q1_box(gprimes, meter=meter)
    if (
        verified["cells"] != 1055
        or verified["prime_bank_len"] != 306
        or verified["primes_in_box"] != 217
        or verified["composites_in_box"] != 838
        or verified["proper_source_hits"] != 1323
        or verified["duplicates_removed"] != 485
        or verified["full_records"] != 2130
        or verified["exponent_depth_mass"] != 2828
        or verified["conjugation_flips"] != 24
    ):
        raise AssertionError(f"Gaussian Q1(32) counts mismatch: {verified}")
    return verified


# ---------------------------------------------------------------------------
# Main Runner & Receipt Emitter
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def run_t9e_probe(receipt_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.perf_counter_ns()
    meter = m0.OperatorMeter()

    bank_small = m0.generate_primes_up_to(100, meter=meter)
    t1 = track1_crescent_pencil_and_beltrami(meter=meter)
    t2 = track2_folded_absorber_and_bernstein(bank_small=bank_small, meter=meter)
    t3 = track3_gaussian_q1_complex_flicker(meter=meter)

    crosscheck_t9_e: Dict[str, Any] = {
        "r50_crescent_pencil_height_1e24_checks_passed": t1["height_1e24_checks_passed"],
        "r50_beltrami_shear_det_one_checks": t1["beltrami_det_one_checks"],
        "r50_beltrami_signed_diff_indefinite_verified": bool(t1["beltrami_signed_diff_indefinite_verified"]),
        "r50_folded_bernstein_1e24_negative_control_caught": bool(t2["negative_control_1e24_caught"]),
        "r50_folded_odd_parity_central_guard_verified": bool(t2["odd_parity_central_guard_verified"]),
        "r50_gaussian_Q1_duplicates_removed": t3["duplicates_removed"],
        "r50_gaussian_Q1_conjugation_flips": t3["conjugation_flips"],
        "r50_p37d_jet_credit_spent": 0,
    }

    checks: Dict[str, bool] = {
        "crescent_pencil_height_1e24_positive": crosscheck_t9_e["r50_crescent_pencil_height_1e24_checks_passed"] > 0,
        "c34_g1_compression_verified": bool(t1["c34_g1_compression_verified"]),
        "c34_g2_singular_guards_caught": t1["singular_guards_caught"] == 4,
        "beltrami_det_one_positive": crosscheck_t9_e["r50_beltrami_shear_det_one_checks"] > 0,
        "beltrami_schur_aggregates_ok": t1["schur_aggregate_checks"] > 0,
        "c34_g9_beltrami_signed_diff_indefinite": crosscheck_t9_e["r50_beltrami_signed_diff_indefinite_verified"],
        "c34_g7_folded_odd_parity_guard": crosscheck_t9_e["r50_folded_odd_parity_central_guard_verified"],
        "c34_g8_height_1e24_negative_control": crosscheck_t9_e["r50_folded_bernstein_1e24_negative_control_caught"],
        "prime_power_dirichlet_mapped": bool(t2["prime_power_dirichlet_deg6"]["pp_atom_h6_all_pos"]),
        "uniform_all_degree_L_kept_open": bool(t2["uniform_all_degree_L_positivity_open"]),
        "c34_g6_gaussian_Q1_1055_cells": t3["cells"] == 1055,
        "c34_g6_gaussian_Q1_1323_hits": t3["proper_source_hits"] == 1323,
        "c34_g6_gaussian_Q1_838_composites": t3["composites_in_box"] == 838,
        "c34_g6_gaussian_Q1_485_duplicates": crosscheck_t9_e["r50_gaussian_Q1_duplicates_removed"] == 485,
        "c34_g6_gaussian_Q1_217_primes": t3["primes_in_box"] == 217,
        "c34_g6_gaussian_Q1_24_flips": crosscheck_t9_e["r50_gaussian_Q1_conjugation_flips"] == 24,
        "gauss_pow_clock_timing_offsets_ok": t3["clock_offset_checks"] > 0 and t3["unit_carry_checks"] > 0,
        "p37d_jet_credit_zero": crosscheck_t9_e["r50_p37d_jet_credit_spent"] == 0,
    }

    all_ok = all(checks.values())
    meter_snap = meter.snapshot()
    results_payload: Dict[str, Any] = {
        "schema_id": "R50_T9E_RECEIPT_V1",
        "checks": checks,
        "track1_crescent_beltrami": t1,
        "track2_folded_bernstein": t2,
        "track3_gaussian_q1": t3,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "T9_E_crescent085_folded_bernstein_gaussian",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "crosscheck_T9_E": crosscheck_t9_e,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    if receipt_path is not None:
        receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return receipt


if __name__ == "__main__":
    out_path = _LAB_DIR / "r50_t9e_receipt.json"
    rec = run_t9e_probe(receipt_path=out_path)
    print(
        json.dumps(
            {
                "module": rec["module"],
                "all_checks_ok": rec["all_checks_ok"],
                "op_count": rec["op_count"],
                "elapsed_ms_str": rec["elapsed_ms_str"],
                "crosscheck_T9_E": rec["crosscheck_T9_E"],
                "results_sha256": rec["results_sha256"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    raise SystemExit(0 if rec["all_checks_ok"] else 1)
