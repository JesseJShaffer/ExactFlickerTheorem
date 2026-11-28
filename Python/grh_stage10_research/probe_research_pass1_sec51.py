#!/usr/bin/env python3
"""
Phase II Pass 1 — R4-Sec51 Adversarial Falsifier & Guardrail Stress-Tester
for RH/GRH §5(1) & PrefixGoal candidates P1-R1 through P1-R5.

Strict compliance:
- NO int(float(...)) or int(gmpy2.mpfr(...)) on coordinates, bins, or indices.
- High-precision mpmath (dps = 60..80) + exact Python int / fractions.Fraction.
- Reports honest breaking points, sign flips, and guardrail thresholds.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
from mpmath.libmp.libhyper import NoConvergence

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "probe_research_pass1_sec51.json"


def fstr(x: mp.mpf | mp.mpc, digits: int = 16) -> str:
    return mp.nstr(x, digits)


# ---------------------------------------------------------------------------
# Shared Theta Kernels & Spectral Moments (dps = 80)
# ---------------------------------------------------------------------------

def phi_xi(u: mp.mpf) -> mp.mpf:
    x1 = mp.pi * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 100):
        x = x1 * (m * m)
        t = (4 * x * x - 6 * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 2 * mp.exp(u / 2) * s


def phi_xi_deriv(u: mp.mpf) -> mp.mpf:
    x1 = mp.pi * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 100):
        x = x1 * (m * m)
        # d/du [e^{u/2} (4x^2 - 6x) e^{-x}] = e^{u/2} (-8x^3 + 30x^2 - 15x) e^{-x}
        t = (-8 * x * x * x + 30 * x * x - 15 * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 2 * mp.exp(u / 2) * s


def phi_xi_deriv2(u: mp.mpf) -> mp.mpf:
    x1 = mp.pi * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 100):
        x = x1 * (m * m)
        # Q(x) = -8x^3 + 30x^2 - 15x; d/du [e^{u/2} Q(x) e^{-x}]
        # = e^{u/2} [1/2 Q(x) + 2x (Q'(x) - Q(x))] e^{-x}
        # Q'(x) = -24x^2 + 60x - 15
        # 2x(Q' - Q) = 2x(8x^3 - 54x^2 + 75x - 15) = 16x^4 - 108x^3 + 150x^2 - 30x
        # + 1/2 Q = -4x^3 + 15x^2 - 7.5x
        # = 16x^4 - 112x^3 + 165x^2 - 37.5x
        t = (16 * x**4 - 112 * x**3 + 165 * x**2 - mp.mpf("37.5") * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 2 * mp.exp(u / 2) * s


def phi_chi4(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 4) * mp.exp(2 * u)
    s = mp.mpf(0)
    for k in range(160):
        m = 2 * k + 1
        t = ((-1) ** k) * m * mp.exp(-(m * m) * x1)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("1.5") * u) * s


def phi_chi4_deriv(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 4) * mp.exp(2 * u)
    s = mp.mpf(0)
    for k in range(160):
        m = 2 * k + 1
        x = (m * m) * x1
        t = ((-1) ** k) * m * (mp.mpf("1.5") - 2 * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("1.5") * u) * s


def phi_chi4_deriv2(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 4) * mp.exp(2 * u)
    s = mp.mpf(0)
    for k in range(160):
        m = 2 * k + 1
        x = (m * m) * x1
        # d/du [e^{1.5 u} (1.5 - 2x) e^{-x}] = e^{1.5 u} (2.25 - 10x + 4x^2) e^{-x}
        t = ((-1) ** k) * m * (mp.mpf("2.25") - 10 * x + 4 * x * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("1.5") * u) * s


def phi_chi12(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 12) * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 240):
        r = m % 12
        sgn = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
        if not sgn:
            continue
        x = (m * m) * x1
        t = sgn * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("0.5") * u) * s


def phi_chi12_deriv(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 12) * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 240):
        r = m % 12
        sgn = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
        if not sgn:
            continue
        x = (m * m) * x1
        t = sgn * (mp.mpf("0.5") - 2 * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("0.5") * u) * s


def phi_chi12_deriv2(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 12) * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 240):
        r = m % 12
        sgn = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
        if not sgn:
            continue
        x = (m * m) * x1
        # d/du [e^{0.5 u} (0.5 - 2x) e^{-x}] = e^{0.5 u} (0.25 - 6x + 4x^2) e^{-x}
        t = sgn * (mp.mpf("0.25") - 6 * x + 4 * x * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-95"):
            break
    return 4 * mp.exp(mp.mpf("0.5") * u) * s


def poly_mul(a: list[mp.mpf], b: list[mp.mpf]) -> list[mp.mpf]:
    out = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a: list[mp.mpf], b: list[mp.mpf]) -> list[mp.mpf]:
    n = max(len(a), len(b))
    out = [mp.mpf(0)] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, y in enumerate(b):
        out[i] += y
    return out


def poly_deriv(a: list[mp.mpf]) -> list[mp.mpf]:
    if len(a) <= 1:
        return [mp.mpf(0)]
    return [mp.mpf(k) * a[k] for k in range(1, len(a))]


def poly_eval(a: list[mp.mpf], x: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    acc = a[-1]
    for c in reversed(a[:-1]):
        acc = acc * x + c
    return acc


def mp_poly_roots(coeffs_asc: list[mp.mpf], extraprec: int = 60, maxsteps: int = 1200, retry: bool = False) -> list[mp.mpc]:
    desc = list(reversed(coeffs_asc))
    while len(desc) > 1 and desc[0] == 0:
        desc.pop(0)
    if len(desc) <= 1:
        return []
    try:
        return mp.polyroots(desc, maxsteps=maxsteps, extraprec=extraprec)
    except NoConvergence:
        if not retry:
            raise
        return mp.polyroots(desc, maxsteps=max(maxsteps + 600, 1800), extraprec=max(extraprec + 25, 75))


def count_nonreal(roots: list[mp.mpc], tol: mp.mpf | None = None) -> int:
    if tol is None:
        tol = mp.mpf("1e-25")
    return sum(1 for r in roots if abs(mp.im(r)) > tol)


# ---------------------------------------------------------------------------
# P1-R1: Linear-Capacity (D2) Hermite-Shift Multi-Donor Theorem
# ---------------------------------------------------------------------------

def d2_ab_decomposition(d: int, h: mp.mpf, vs: list[mp.mpf]) -> tuple[list[mp.mpf], list[mp.mpf]]:
    """
    Exact linear decomposition d2Recurrence(d, h, d*beta, vs) = A(Y) + beta * B(Y)
    since d2Recurrence starts at Y^2 + (d*beta)/h^2 = Y^2 + beta (when h = sqrt(d)).
    """
    delta = h / mp.mpf(d)
    eta = (h * h) / mp.mpf(d)
    A = [mp.mpf(0), mp.mpf(0), mp.mpf(1)]
    B = [mp.mpf(1)]
    lin_1_minus_delta = [mp.mpf(1), -delta]
    for j, v in enumerate(vs):
        c0 = v + mp.mpf(j + 2) * delta
        c1 = -(eta + v * delta)
        mult = [c0, c1]
        A = poly_add(poly_mul(lin_1_minus_delta, poly_deriv(A)), poly_mul(mult, A))
        B = poly_add(poly_mul(lin_1_minus_delta, poly_deriv(B)), poly_mul(mult, B))
    return A, B


def sturm_all_simple_real(coeffs_asc: list[mp.mpf]) -> bool:
    """Fast Sturm sequence check: returns True iff all deg(P) roots are simple and real."""
    p = list(coeffs_asc)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    deg = len(p) - 1
    if deg <= 0:
        return True
    if deg == 1:
        return True
    # Normalize leading coeff to +1
    def norm_poly(a: list[mp.mpf]) -> list[mp.mpf]:
        b = list(a)
        while len(b) > 1 and abs(b[-1]) <= mp.mpf("1e-34"):
            b.pop()
        if len(b) == 1 and abs(b[0]) <= mp.mpf("1e-34"):
            return []
        m = max(abs(x) for x in b)
        if m == 0:
            return []
        return [x / m for x in b]

    s0 = norm_poly(p)
    s1 = norm_poly(poly_deriv(s0))
    seq = [s0]
    if s1:
        seq.append(s1)
    while len(seq[-1]) > 1:
        a = list(seq[-2])
        b = seq[-1]
        db = len(b) - 1
        while len(a) - 1 >= db and len(a) > 0:
            da = len(a) - 1
            factor = a[-1] / b[-1]
            shift = da - db
            for j in range(db + 1):
                a[j + shift] -= factor * b[j]
            a.pop()
        # Strip near-zero high terms
        while a and abs(a[-1]) <= mp.mpf("1e-32"):
            a.pop()
        if not a:
            break
        nxt = norm_poly([-c for c in a])
        if not nxt:
            break
        seq.append(nxt)

    # Count distinct real roots = V(-inf) - V(+inf)
    def sign_changes(signs: list[int]) -> int:
        cnt = 0
        prev = 0
        for sg in signs:
            if sg != 0:
                if prev != 0 and sg != prev:
                    cnt += 1
                prev = sg
        return cnt

    s_plus = []
    s_minus = []
    for f in seq:
        df = len(f) - 1
        sg = 1 if f[-1] > 0 else -1
        s_plus.append(sg)
        s_minus.append(sg if (df % 2 == 0) else -sg)
    distinct_real = sign_changes(s_minus) - sign_changes(s_plus)
    return distinct_real == deg


def find_beta_max(d: int, vs: list[mp.mpf]) -> dict:
    h = mp.sqrt(mp.mpf(d))
    A, B = d2_ab_decomposition(d, h, vs)

    def is_hyperbolic(beta_val: mp.mpf) -> bool:
        P = poly_add(A, [beta_val * c for c in B])
        return sturm_all_simple_real(P)

    # At beta = 0, A(Y) may have a multiple root (e.g. Y = 0 when v_i = 0); check small +-eps with Sturm
    nr0 = 0 if (sturm_all_simple_real(A) or is_hyperbolic(mp.mpf("1e-10"))) else 2

    if nr0 > 0:
        lo = mp.mpf(-1)
        while not is_hyperbolic(lo) and lo > -mp.mpf(10) ** 5:
            lo *= 2
        if not is_hyperbolic(lo):
            return {"beta_0_hyperbolic": False, "beta_max": None, "status": "always_nonreal_down_to_-1e5"}
        hi = mp.mpf(0)
        for _ in range(28):
            mid = (lo + hi) / 2
            if is_hyperbolic(mid):
                lo = mid
            else:
                hi = mid
        return {"beta_0_hyperbolic": False, "beta_max": float(lo), "beta_max_str": fstr(lo, 12)}

    lo = mp.mpf(0)
    hi = mp.mpf(2)
    while is_hyperbolic(hi) and hi < mp.mpf(10) ** 5:
        hi *= 2
    if is_hyperbolic(hi):
        return {"beta_0_hyperbolic": True, "beta_max": float(hi), "status": "hyperbolic_above_1e5"}
    for _ in range(28):
        mid = (lo + hi) / 2
        if is_hyperbolic(mid):
            lo = mid
        else:
            hi = mid
    return {"beta_0_hyperbolic": True, "beta_max": float(lo), "beta_max_str": fstr(lo, 12)}


def run_p1_r1() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 45
    ks = [1, 2, 4, 8, 12, 16]

    # (a) v_i = 0 at d = 100 and d = 10^4
    part_a = {}
    for d in [100, 10000]:
        rows = []
        for k in ks:
            expected = k if (k % 2 == 0) else (k + 1)
            res = find_beta_max(d, [mp.mpf(0)] * k)
            rows.append({
                "k": k,
                "expected_limit": expected,
                "beta_max": res["beta_max"],
                "diff_from_limit": res["beta_max"] - expected if res["beta_max"] is not None else None,
            })
        part_a[str(d)] = rows

    # (b) Symmetric [-V, V] vs One-Sided [0, V] at d = 10^4 (and V=2 at d=100)
    Vs = [mp.mpf("0.5"), mp.mpf(1), mp.mpf(2), mp.mpf(4), mp.mpf(8)]
    part_b_sym = {}
    part_b_one_sided = {}
    part_b_neg_one_sided = {}
    for V in Vs:
        v_key = fstr(V, 4)
        sym_rows = []
        one_rows = []
        neg_rows = []
        for k in ks:
            if k == 1:
                vs_sym = [mp.mpf(0)]
                vs_one = [V]
                vs_neg = [-V]
            else:
                vs_sym = [-V + 2 * V * mp.mpf(i) / (k - 1) for i in range(k)]
                vs_one = [V * mp.mpf(i) / (k - 1) for i in range(k)]
                vs_neg = [-V * mp.mpf(i) / (k - 1) for i in range(k)]
            r_sym = find_beta_max(10000, vs_sym)
            r_one = find_beta_max(10000, vs_one)
            r_neg = find_beta_max(10000, vs_neg)
            sym_rows.append({"k": k, **r_sym})
            one_rows.append({"k": k, **r_one})
            neg_rows.append({"k": k, **r_neg})
        part_b_sym[v_key] = sym_rows
        part_b_one_sided[v_key] = one_rows
        part_b_neg_one_sided[v_key] = neg_rows

    # (c) Actual mpmath.zetazero(j) donors near t in {50, 100} at d = 2t^2, 4t^2, 8t^2
    # Compute first 45 zetazeros once
    zz = [mp.im(mp.zetazero(j)) for j in range(1, 50)]
    part_c = {}
    for t_val in [50, 100]:
        t_mp = mp.mpf(t_val)
        # Sort zeros by distance |gamma_j - t|
        nearest = sorted(zz, key=lambda g: abs(g - t_mp))
        t_rows = {}
        for mult in [2, 4, 8]:
            d = mult * t_val * t_val
            h = mp.sqrt(mp.mpf(d))
            m_rows = []
            for k in ks:
                chosen = sorted(nearest[:k])
                # v_j = h * (gamma_j^2 / t^2 - 1)
                vs = [h * ((g * g) / (t_mp * t_mp) - 1) for g in chosen]
                res = find_beta_max(d, vs)
                m_rows.append({
                    "k": k,
                    "v_min": float(min(vs)),
                    "v_max": float(max(vs)),
                    "sum_1_over_v2": float(sum(1 / (v * v) for v in vs if abs(v) > 1e-12)),
                    **res,
                })
            t_rows[f"d={d} ({mult}t^2)"] = m_rows
        part_c[f"t={t_val}"] = t_rows

    mp.mp.dps = old_dps
    return {
        "part_a_v_zero": part_a,
        "part_b_symmetric_d10000": part_b_sym,
        "part_b_one_sided_pos_d10000": part_b_one_sided,
        "part_b_one_sided_neg_d10000": part_b_neg_one_sided,
        "part_c_zetazero_donors": part_c,
    }


# ---------------------------------------------------------------------------
# P1-R2: Square-Coordinate Log-Concavity & IBP Critical-Point Margin (dps = 80)
# ---------------------------------------------------------------------------

def trapz_moments(fn, umax: str, npts: int, max_k: int) -> list[mp.mpf]:
    h = mp.mpf(umax) / npts
    us = [j * h for j in range(npts + 1)]
    vals = [fn(u) for u in us]
    ms = []
    for k in range(max_k + 1):
        s = mp.mpf("0.5") * (vals[0] if k == 0 else mp.mpf(0))
        for j in range(1, npts):
            s += (us[j] ** (2 * k)) * vals[j]
        s += mp.mpf("0.5") * ((us[-1] ** (2 * k)) * vals[-1])
        ms.append(s * h)
    return ms


def assoc_laguerre_Q_eval(m_minus_1: int, n: int, y: mp.mpf) -> mp.mpf:
    # Q_{m-1}^{(n+1/2)}(y) = sum_{j=0}^{m-1} (-1)^j C(m-1, j) (4^j a_{n+j} / a_n) y^j
    # Note: 4^j a_{n+j}/a_n = 1 / prod_{r=0}^{j-1} (n + r + 1/2)
    s = mp.mpf(1)
    term = mp.mpf(1)
    for j in range(1, m_minus_1 + 1):
        term *= -mp.mpf(m_minus_1 - j + 1) * y / (mp.mpf(j) * (mp.mpf(n + j) - mp.mpf("0.5")))
        s += term
    return s


def run_p1_r2() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 80
    max_m = 22

    # Grid for IBP verification & spectral moments
    h_xi = mp.mpf("3.8") / 260
    us_xi = [j * h_xi for j in range(261)]
    xi_vals = [phi_xi(u) for u in us_xi]
    xi_dvals = [phi_xi_deriv(u) for u in us_xi]

    def gamma_from_moments(ms: list[mp.mpf]) -> list[mp.mpf]:
        return [ms[k] * mp.factorial(k) / mp.factorial(2 * k) for k in range(len(ms))]

    def recip_jensen_asc(gamma: list[mp.mpf], m: int, n: int = 0) -> list[mp.mpf]:
        # A_{m,n}(t) = sum_{j=0}^m C(m, j) gamma_{n + m - j} t^j
        return [mp.binomial(m, j) * gamma[n + m - j] for j in range(m + 1)]

    def critical_points_and_values(gamma: list[mp.mpf], m: int, roots_Am1: list[mp.mpc], ex: int = 45) -> dict:
        Am = recip_jensen_asc(gamma, m, 0)
        Am1 = recip_jensen_asc(gamma, m - 1, 0)
        nr_crit = count_nonreal(roots_Am1, mp.mpf("1e-35"))
        real_crits = sorted([mp.re(r) for r in roots_Am1 if abs(mp.im(r)) <= mp.mpf("1e-35")], reverse=True)
        # s_i = -r_i in increasing order: 0 < s_1 < s_2 < ... < s_{m-1}
        # Only valid when all critical points are real and negative!
        s_list = [-r for r in real_crits if r < 0]
        all_crit_neg_real = (nr_crit == 0 and len(s_list) == m - 1)
        # Polish s_i with 5 Newton steps on Am1(-s)
        Am2 = poly_deriv(Am1)
        s_polished = []
        for s in s_list:
            for _ in range(5):
                fv = poly_eval(Am1, -s)
                dfv = -poly_eval(Am2, -s)
                if abs(dfv) > 0:
                    s -= fv / dfv
            s_polished.append(s)

        # Evaluate A_{m,0}(-s_i) first! If all_crit_neg_real and alternating signs hold,
        # IVT guarantees m strictly interlacing negative real roots (nr_Am = 0) with Newton+bisection!
        flipped_indices = []
        mu_vals = []
        rel_floor_vals = []
        for idx, s_i in enumerate(s_polished, start=1):
            val = poly_eval(Am, -s_i)
            signed_val = ((-1) ** idx) * val
            if signed_val <= 0:
                flipped_indices.append(idx)
            mu_ibp = signed_val / (gamma[0] * (s_i ** m))
            rel_floor = signed_val / gamma[m]
            mu_vals.append(mu_ibp)
            rel_floor_vals.append(rel_floor)

        if all_crit_neg_real and not flipped_indices and s_polished:
            s_hi = max(mp.mpf(2) * s_polished[-1], mp.mpf(1))
            while (((-1) ** m) * poly_eval(Am, -s_hi)) <= 0:
                s_hi *= 2
            pts = [mp.mpf(0)] + s_polished + [s_hi]
            Am_d = poly_deriv(Am)
            roots_Am_list = []
            for j in range(m):
                a_br, b_br = pts[j], pts[j + 1]
                fa_br = poly_eval(Am, -a_br)
                for _ in range(12):
                    mid = (a_br + b_br) / 2
                    fm_br = poly_eval(Am, -mid)
                    if fa_br * fm_br <= 0:
                        b_br = mid
                    else:
                        a_br, fa_br = mid, fm_br
                s_cur = (a_br + b_br) / 2
                for _ in range(7):
                    fv = poly_eval(Am, -s_cur)
                    dfv = -poly_eval(Am_d, -s_cur)
                    if abs(dfv) == 0:
                        break
                    s_next = s_cur - fv / dfv
                    if a_br < s_next < b_br:
                        s_cur = s_next
                    else:
                        s_cur = (a_br + b_br) / 2
                roots_Am_list.append(mp.mpc(-s_cur, 0))
            roots_Am = roots_Am_list
            nr_Am = 0
        else:
            roots_Am = mp_poly_roots(Am, extraprec=ex, maxsteps=1200, retry=True)
            nr_Am = count_nonreal(roots_Am, mp.mpf("1e-35"))

        return {
            "m": m,
            "nr_Am": nr_Am,
            "roots_Am": roots_Am,
            "all_crit_neg_real": all_crit_neg_real,
            "s_list": s_polished,
            "flipped_indices": flipped_indices,
            "min_mu_ibp": float(min(mu_vals)) if mu_vals else None,
            "min_mu_ibp_idx": (mu_vals.index(min(mu_vals)) + 1) if mu_vals else None,
            "min_rel_floor": float(min(rel_floor_vals)) if rel_floor_vals else None,
            "Am": Am,
        }

    # Exact R_f(0^+) = -Phi''(0) / (2 Phi(0))
    Rf0 = {
        "xi": -phi_xi_deriv2(mp.mpf(0)) / (2 * phi_xi(mp.mpf(0))),
        "chi4": -phi_chi4_deriv2(mp.mpf(0)) / (2 * phi_chi4(mp.mpf(0))),
        "chi12": -phi_chi12_deriv2(mp.mpf(0)) / (2 * phi_chi12(mp.mpf(0))),
    }

    # Precompute R_f(v) helpers to find crossing v_*(s_i) where R_f(v) = 1/(4 s_i)
    def Rf_func(fam_name: str, v: mp.mpf, t_shift: mp.mpf = mp.mpf(0)) -> mp.mpf:
        u = mp.sqrt(v)
        if fam_name == "xi":
            return -t_shift - phi_xi_deriv(u) / (2 * u * phi_xi(u))
        elif fam_name == "chi4":
            return -phi_chi4_deriv(u) / (2 * u * phi_chi4(u))
        else:
            return -phi_chi12_deriv(u) / (2 * u * phi_chi12(u))

    def solve_v_star(fam_name: str, target: mp.mpf, rf0: mp.mpf, t_shift: mp.mpf = mp.mpf(0)) -> mp.mpf | None:
        if target <= rf0:
            return None
        saved_dps = mp.mp.dps
        mp.mp.dps = 30
        lo = mp.mpf("1e-12")
        hi = mp.mpf("0.1")
        while Rf_func(fam_name, hi, t_shift) < target and hi < mp.mpf(25):
            hi *= 2
        if Rf_func(fam_name, hi, t_shift) < target:
            mp.mp.dps = saved_dps
            return hi
        for _ in range(45):
            mid = (lo + hi) / 2
            if Rf_func(fam_name, mid, t_shift) < target:
                lo = mid
            else:
                hi = mid
        ans = (lo + hi) / 2
        mp.mp.dps = saved_dps
        return ans

    families_cfg = [
        ("xi", phi_xi, "3.8", 220, mp.mpf(0)),
        ("chi4", phi_chi4, "4.5", 200, mp.mpf(0)),
        ("chi12", phi_chi12, "4.5", 200, mp.mpf(0)),
        ("xi_t-5", lambda u: mp.exp(-5 * u * u) * phi_xi(u), "3.5", 180, mp.mpf(-5)),
        ("xi_t-15", lambda u: mp.exp(-15 * u * u) * phi_xi(u), "3.0", 180, mp.mpf(-15)),
        ("xi_t-22", lambda u: mp.exp(-22 * u * u) * phi_xi(u), "2.8", 180, mp.mpf(-22)),
    ]

    fam_results = {}
    ibp_checks = []
    for fname, fn, umax, npts, t_sh in families_cfg:
        ms = trapz_moments(fn, umax, npts, max_m)
        gam = gamma_from_moments(ms)
        rf0 = Rf0[fname] - t_sh if fname in Rf0 else Rf0["xi"] - t_sh
        base_fam = "xi" if fname.startswith("xi") else fname
        rows = []
        mp.mp.dps = 80
        ex = 45
        prev_roots = mp_poly_roots(recip_jensen_asc(gam, 4, 0), extraprec=ex, maxsteps=1200, retry=True)
        for m in range(5, max_m + 1):
            info = critical_points_and_values(gam, m, prev_roots, ex=ex)
            prev_roots = info["roots_Am"]
            s_list = info["s_list"]
            no_cross_idx = []
            cross_idx = []
            v_stars = {}
            for idx, s_i in enumerate(s_list, start=1):
                inv4s = 1 / (4 * s_i)
                if inv4s < rf0:
                    no_cross_idx.append(idx)
                else:
                    cross_idx.append(idx)
                    if m in (5, 10, 13, 18, 22) and idx in (1, len(s_list), len(no_cross_idx) + 1):
                        vs_val = solve_v_star(base_fam, inv4s, rf0, t_sh)
                        v_stars[str(idx)] = float(vs_val) if vs_val is not None else None
            rows.append({
                "m": m,
                "nr_Am": info["nr_Am"],
                "all_crit_neg_real": info["all_crit_neg_real"],
                "flipped_indices": info["flipped_indices"],
                "s1": float(s_list[0]) if s_list else None,
                "s_last": float(s_list[-1]) if s_list else None,
                "min_mu_ibp": info["min_mu_ibp"],
                "min_mu_ibp_idx": info["min_mu_ibp_idx"],
                "min_rel_floor": info["min_rel_floor"],
                "indices_1_over_4s_lt_Rf0": no_cross_idx,
                "indices_with_crossing_v_star_gt_0": cross_idx,
                "sample_v_stars": v_stars,
            })

            # IBP verification for xi (t=0) at m in {5, 10, 13, 18, 22}
            # Note: polyaEvenWeight 0 = 1 (NOT gam[0] = M_0), per assocLaguerreQ_critical_point_ibp!
            if fname == "xi" and m in (5, 10, 13, 18, 22):
                max_ibp_rel_err = mp.mpf(0)
                for idx in (1, (m - 1) // 2 + 1, m - 1):
                    s_i = s_list[idx - 1]
                    lhs = (mp.mpf(m) - mp.mpf("0.5")) * poly_eval(info["Am"], -s_i) / ((-s_i) ** m)
                    # RHS = - int_0^inf ((u^2/(4s)) Phi(u) + (u/2) Phi'(u)) Q_{m-1}^{(1/2)}(u^2/(4s)) du
                    integ = mp.mpf(0)
                    for j in range(1, 260):
                        u_j = us_xi[j]
                        y_j = (u_j * u_j) / (4 * s_i)
                        f_j = (y_j * xi_vals[j] + (u_j / 2) * xi_dvals[j]) * assoc_laguerre_Q_eval(m - 1, 0, y_j)
                        integ += f_j
                    u_end = us_xi[-1]
                    y_end = (u_end * u_end) / (4 * s_i)
                    integ += mp.mpf("0.5") * (y_end * xi_vals[-1] + (u_end / 2) * xi_dvals[-1]) * assoc_laguerre_Q_eval(m - 1, 0, y_end)
                    rhs = -(integ * h_xi)
                    rel_err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
                    if rel_err > max_ibp_rel_err:
                        max_ibp_rel_err = rel_err
                ibp_checks.append({"m": m, "max_rel_err": fstr(max_ibp_rel_err, 6)})

        fam_results[fname] = {
            "Rf0": float(rf0),
            "Rf0_str": fstr(rf0, 20),
            "rows_m5_to_22": rows,
        }
        mp.mp.dps = 80

    mp.mp.dps = old_dps
    return {
        "families": fam_results,
        "xi_ibp_numerical_verification": ibp_checks,
    }


# ---------------------------------------------------------------------------
# P1-R3: Riesz-alpha (alpha in {1, 2, 3}) Combined Prime-Rail Equivalence
# ---------------------------------------------------------------------------

def find_lfunc_zeros_from_grid(fn, umax: str, npts: int, Tmax: float) -> list[mp.mpf]:
    h = mp.mpf(umax) / npts
    us = [j * h for j in range(npts + 1)]
    vals = [fn(u) for u in us]

    def F(t: mp.mpf) -> mp.mpf:
        s = mp.mpf("0.5") * vals[0] + mp.mpf("0.5") * vals[-1] * mp.cos(t * us[-1])
        for j in range(1, npts):
            s += vals[j] * mp.cos(t * us[j])
        return s * h

    ts = []
    dt = mp.mpf("0.2")
    t = mp.mpf("0.2")
    prev = F(t)
    while t < mp.mpf(Tmax):
        t2 = t + dt
        cur = F(t2)
        if prev * cur <= 0:
            a, b, fa = t, t2, prev
            for _ in range(30):
                m = (a + b) / 2
                fm = F(m)
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            ts.append((a + b) / 2)
        t, prev = t2, cur
    return ts


def run_p1_r3() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 50

    # 1. Explicit-formula constants A_1, A_2, A_3 from zeros up to T = 100 + tail check
    # For chi4 and chi12 we use dps=55 so e^{-pi*T/4} ~ 1e-34 stays well above underflow
    mp.mp.dps = 55
    zeros_xi = [mp.im(mp.zetazero(j)) for j in range(1, 51)]  # first 50 zetazeros up to t ~ 143.1
    zeros_chi4 = find_lfunc_zeros_from_grid(phi_chi4, "4.5", 150, 100.0)
    zeros_chi12 = find_lfunc_zeros_from_grid(phi_chi12, "4.5", 150, 100.0)
    mp.mp.dps = 50

    # Each zero gamma > 0 corresponds to conjugate pair rho = 1/2 +- i*gamma (factor of 2!)
    # A_alpha = sum_q lambda_q * 2 * sum_{gamma_q > 0} (alpha - 1)! / |prod_{j=0}^alpha (1/2 + j + i gamma_q)|
    A_partial = {}
    A_tail_est = {}
    for alpha in (1, 2, 3):
        fac = mp.factorial(alpha - 1)
        total = mp.mpf(0)
        for lam_q, zlist in [(mp.mpf(1), zeros_xi), (mp.mpf("0.5"), zeros_chi4), (mp.mpf("0.5"), zeros_chi12)]:
            sub = mp.mpf(0)
            for g in zlist:
                prod_sq = mp.mpf(1)
                for j in range(alpha + 1):
                    prod_sq *= ((mp.mpf("0.5") + j) ** 2 + g * g)
                sub += fac / mp.sqrt(prod_sq)
            total += 2 * lam_q * sub
        # Asymptotic tail estimate above T_q: N_q(u) ~ (u/pi) log(qu/(2pi e)) => int_T^inf 1/(pi u^{alpha+1}) log(qu/(2pi)) du
        tail = mp.mpf(0)
        for lam_q, q, Tq in [(mp.mpf(1), 1, zeros_xi[-1]), (mp.mpf("0.5"), 4, mp.mpf(100)), (mp.mpf("0.5"), 12, mp.mpf(100))]:
            # 2 * lam_q * (alpha-1)! * int_Tq^inf (1/pi) log(q u / (2 pi)) / u^{alpha+1} du
            tail += 2 * lam_q * fac / (mp.pi * alpha * (Tq ** alpha)) * (mp.log(q * Tq / (2 * mp.pi)) + mp.mpf(1) / alpha)
        A_partial[str(alpha)] = float(total)
        A_tail_est[str(alpha)] = float(tail)

    # 2. Exact integer prime-power sieve up to N_max = 420 * 7^4 = 1,008,420
    mp.mp.dps = 35
    WAVE = 420
    N_max = WAVE * (7 ** 4)  # 1,008,420 (> 10^6 and includes 420 * 6^4 = 544,320)
    is_prime = bytearray([1]) * (N_max + 1)
    is_prime[0] = is_prime[1] = 0
    for p in range(2, math.isqrt(N_max) + 1):
        if is_prime[p]:
            is_prime[p * p : N_max + 1 : p] = bytearray(len(range(p * p, N_max + 1, p)))

    w_table = [0] * 12
    w_table[1] = 2
    w_table[5] = 1
    w_table[11] = 1

    # Event list of active prime powers (pk, w * log(p))
    events = []
    for p in range(2, N_max + 1):
        if is_prime[p]:
            lp = mp.log(p)
            pk = p
            while pk <= N_max:
                w = w_table[pk % 12]
                if w:
                    events.append((pk, w * lp))
                pk *= p
    events.sort(key=lambda t: t[0])

    anchors = [WAVE * (m ** 4) for m in range(1, 7)]
    extra_ckpts = [8444, 8445, 8446, 544320, 1000000, N_max]
    ckpt_set = set(anchors) | set(extra_ckpts)

    block_edges = [WAVE * (m ** 4) for m in range(1, 8)]
    eval_points = set(ckpt_set) | set(range(2, 20001, 2))
    for m in range(1, 7):
        lo_b, hi_b = block_edges[m - 1], block_edges[m]
        stride = 4 if m <= 2 else (40 if m <= 4 else 200)
        eval_points.update(range(lo_b, hi_b, stride))
    # Also include even grid up to 1,008,420 at stride 200 to track last_neg_even_A_full
    eval_points.update(range(20002, N_max + 1, 200))
    sorted_targets = sorted(eval_points)

    S0 = mp.mpf(0)
    S1 = mp.mpf(0)
    S2 = mp.mpf(0)
    S3 = mp.mpf(0)

    log43 = mp.log(mp.mpf(4) / 3)
    checkpoints = {}
    last_neg_even_zero = {1: None, 2: None, 3: None}
    last_neg_even_log43 = {1: None, 2: None, 3: None}
    last_neg_even_A = {1: None, 2: None, 3: None}
    last_neg_even_A_full = {1: None, 2: None, 3: None}

    block_sum_sq = {m: {1: mp.mpf(0), 2: mp.mpf(0), 3: mp.mpf(0)} for m in range(1, 7)}
    block_min_res = {m: {1: mp.inf, 2: mp.inf, 3: mp.inf} for m in range(1, 7)}
    block_cnt = {m: 0 for m in range(1, 7)}
    cur_block = 0
    ev_idx = 0
    n_ev = len(events)

    A_tot = {a: mp.mpf(str(A_partial[str(a)])) + mp.mpf(str(A_tail_est[str(a)])) for a in (1, 2, 3)}

    for x in sorted_targets:
        while ev_idx < n_ev and events[ev_idx][0] <= x:
            pk, val = events[ev_idx]
            pk_mp = mp.mpf(pk)
            S0 += val
            S1 += pk_mp * val
            pk2 = pk_mp * pk_mp
            S2 += pk2 * val
            S3 += pk2 * pk_mp * val
            ev_idx += 1

        while cur_block < 6 and x >= block_edges[cur_block]:
            cur_block += 1

        x_mp = mp.mpf(x)
        sx = mp.sqrt(x_mp)
        x2 = x_mp * x_mp
        x3 = x2 * x_mp
        phi1 = x_mp * S0 - S1
        phi2 = x2 * S0 - 2 * x_mp * S1 + S2
        phi3 = x3 * S0 - 3 * x2 * S1 + 3 * x_mp * S2 - S3
        R = {1: phi1 / x_mp, 2: phi2 / (2 * x2), 3: phi3 / (3 * x3)}
        res = {
            1: (R[1] - x_mp / 2) / sx,
            2: (R[2] - x_mp / 6) / sx,
            3: (R[3] - x_mp / 12) / sx,
        }
        if x % 2 == 0:
            for a in (1, 2, 3):
                if res[a] < -A_tot[a]:
                    last_neg_even_A_full[a] = x
            if x <= 20000:
                for a in (1, 2, 3):
                    if res[a] < 0:
                        last_neg_even_zero[a] = x
                    if res[a] < -log43:
                        last_neg_even_log43[a] = x
                    if res[a] < -A_tot[a]:
                        last_neg_even_A[a] = x
        if x in ckpt_set:
            checkpoints[str(x)] = {
                "x": x,
                "phi": {str(a): float([phi1, phi2, phi3][a - 1]) for a in (1, 2, 3)},
                "R": {str(a): float(R[a]) for a in (1, 2, 3)},
                "norm_residual": {str(a): float(res[a]) for a in (1, 2, 3)},
            }
        if 1 <= cur_block <= 6:
            stride = 4 if cur_block <= 2 else (40 if cur_block <= 4 else 200)
            if (x - block_edges[cur_block - 1]) % stride == 0:
                block_cnt[cur_block] += 1
                for a in (1, 2, 3):
                    block_sum_sq[cur_block][a] += res[a] * res[a]
                    if res[a] < block_min_res[cur_block][a]:
                        block_min_res[cur_block][a] = res[a]

    block_l2 = []
    for m in range(1, 7):
        cnt = block_cnt[m]
        block_l2.append({
            "m": m,
            "interval": [block_edges[m - 1], block_edges[m]],
            "samples": cnt,
            "rms_residual": {str(a): float(mp.sqrt(block_sum_sq[m][a] / cnt)) for a in (1, 2, 3)},
            "min_residual": {str(a): float(block_min_res[m][a]) for a in (1, 2, 3)},
        })

    mp.mp.dps = old_dps
    return {
        "explicit_formula_constants": {
            "A_partial": A_partial,
            "A_tail_est": A_tail_est,
            "A_total_est": {str(a): float(A_tot[a]) for a in (1, 2, 3)},
            "log_4_over_3": float(log43),
            "zero_counts_used": {"xi": len(zeros_xi), "chi4": len(zeros_chi4), "chi12": len(zeros_chi12)},
        },
        "last_even_failures_up_to_20000": {
            "below_main_term_R_lt_x_over_a_ap1": {str(a): last_neg_even_zero[a] for a in (1, 2, 3)},
            "below_minus_log43_sqrt_x": {str(a): last_neg_even_log43[a] for a in (1, 2, 3)},
            "below_minus_A_alpha_sqrt_x": {str(a): last_neg_even_A[a] for a in (1, 2, 3)},
        },
        "last_even_below_minus_A_alpha_sqrt_x_full_range": {str(a): last_neg_even_A_full[a] for a in (1, 2, 3)},
        "checkpoints": checkpoints,
        "block_L2_variance": block_l2,
    }


# ---------------------------------------------------------------------------
# P1-R4: Swept Unit-Disk Jensen-Fubini Second-Moment Sum y_rho^2
# ---------------------------------------------------------------------------

def run_p1_r4() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 30

    # First 30 zetazero ordinates t in [14, 102]
    t_zeros = [mp.im(mp.zetazero(j)) for j in range(1, 31)]
    base_zeros = [mp.mpc(t, 0) for t in t_zeros]

    # Smooth C^2 bump phi(c) on [15, 45], 0 outside
    def phi_bump(c: mp.mpf) -> mp.mpf:
        if c <= 15 or c >= 45:
            return mp.mpf(0)
        u = (c - 15) * (45 - c) / mp.mpf(225)
        return u * u * u

    phi_25 = phi_bump(mp.mpf(25))

    def exact_swept_loss(zeros_list: list[mp.mpc]) -> mp.mpf:
        total = mp.mpf(0)
        for rho in zeros_list:
            x = mp.re(rho)
            y = abs(mp.im(rho))
            if x + 1 <= 15 or x - 1 >= 45:
                continue
            if y < 1:
                dx1 = mp.sqrt(1 - y * y)
                a1, b1 = max(mp.mpf(15), x - dx1), min(mp.mpf(45), x + dx1)
                if b1 > a1:
                    total += mp.quad(phi_bump, [a1, b1])
            if y < mp.mpf("0.5"):
                dx2 = mp.sqrt(mp.mpf("0.25") - y * y)
                for shift in (mp.mpf("-0.5"), mp.mpf("0.5")):
                    a2, b2 = max(mp.mpf(15), x + shift - dx2), min(mp.mpf(45), x + shift + dx2)
                    if b2 > a2:
                        total -= mp.quad(phi_bump, [a2, b2])
        return total

    Nc_ext = 140
    dc_ext = mp.mpf(32) / Nc_ext
    cs_ext = [mp.mpf(14) + (j + mp.mpf("0.5")) * dc_ext for j in range(Nc_ext)]
    w_c_ext = [phi_bump(c) * dc_ext for c in cs_ext]
    w_pm_ext = [(phi_bump(c + mp.mpf("0.5")) + phi_bump(c - mp.mpf("0.5"))) * dc_ext for c in cs_ext]

    # Fine c-grid on full [14, 46] for analytic formula, and locally refined c-grid around 25 for 2D extra_zeros
    Nc_fine = 1600
    dc_fine = mp.mpf(32) / Nc_fine
    cs_fine = [mp.mpf(14) + (j + mp.mpf("0.5")) * dc_fine for j in range(Nc_fine)]
    w_c_fine = [phi_bump(c) * dc_fine for c in cs_fine]
    w_pm_fine = [(phi_bump(c + mp.mpf("0.5")) + phi_bump(c - mp.mpf("0.5"))) * dc_fine for c in cs_fine]

    cs_loc = []
    w_c_loc = []
    w_pm_loc = []
    for a_seg, b_seg, n_seg in [(mp.mpf(14), mp.mpf("23.5"), 20), (mp.mpf("23.5"), mp.mpf("26.5"), 120), (mp.mpf("26.5"), mp.mpf(46), 40)]:
        d_seg = (b_seg - a_seg) / n_seg
        for j in range(n_seg):
            c = a_seg + (j + mp.mpf("0.5")) * d_seg
            cs_loc.append(c)
            w_c_loc.append(phi_bump(c) * d_seg)
            w_pm_loc.append((phi_bump(c + mp.mpf("0.5")) + phi_bump(c - mp.mpf("0.5"))) * d_seg)

    Nt = 20
    dth = mp.pi / Nt
    exp_ith = [mp.exp(mp.mpc(0, (k + mp.mpf("0.5")) * dth)) for k in range(Nt)]

    Nt_fine = 28
    dth_fine = mp.pi / Nt_fine
    exp_ith_fine = [mp.exp(mp.mpc(0, (k + mp.mpf("0.5")) * dth_fine)) for k in range(Nt_fine)]

    def circ_avg_J(
        r: mp.mpf,
        zeros_list: list[mp.mpc],
        cs_grid: list[mp.mpf],
        wc_grid: list[mp.mpf],
        wpm_grid: list[mp.mpf],
        exp_grid: list[mp.mpc],
    ) -> tuple[mp.mpf, mp.mpf]:
        inv_rho2 = [1 / (rho * rho) for rho in zeros_list]
        j_phi = mp.mpf(0)
        j_pm = mp.mpf(0)
        nt_len = len(exp_grid)
        for i_c, c in enumerate(cs_grid):
            wc0 = wc_grid[i_c]
            wc1 = wpm_grid[i_c]
            if wc0 == 0 and wc1 == 0:
                continue
            avg_th = mp.mpf(0)
            for eith in exp_grid:
                w = c + r * eith
                w2 = w * w
                prod_mag = mp.mpf(1)
                for ir2 in inv_rho2:
                    prod_mag *= abs(1 - w2 * ir2)
                avg_th += mp.log(prod_mag)
            avg_th /= nt_len
            j_phi += wc0 * avg_th
            j_pm += wc1 * avg_th
        return j_phi, j_pm

    def circ_avg_analytic_batch(r_list: list[mp.mpf], zeros_list: list[mp.mpc]) -> dict[mp.mpf, tuple[mp.mpf, mp.mpf]]:
        """Evaluate J_analytic(r) on fine c-grid (dc=0.01) computing distances once."""
        out_phi = {r: mp.mpf(0) for r in r_list}
        out_pm = {r: mp.mpf(0) for r in r_list}
        lrs = {r: mp.log(r) for r in r_list}
        const_sub = sum(2 * mp.log(abs(rho)) for rho in zeros_list)
        # Pre-filter zeros that can ever lie near [14, 46] + 2
        near_zeros = [rho for rho in zeros_list if abs(mp.re(rho)) <= 49]
        far_zeros = [rho for rho in zeros_list if abs(mp.re(rho)) > 49]
        for i_c, c in enumerate(cs_fine):
            wc0 = w_c_fine[i_c]
            wc1 = w_pm_fine[i_c]
            if wc0 == 0 and wc1 == 0:
                continue
            far_val = -const_sub
            for rho in far_zeros:
                far_val += mp.log(abs(c - rho)) + mp.log(abs(c + rho))
            # Near zeros could fall inside disk of radius r <= 2
            dists = []
            for rho in near_zeros:
                dm = abs(c - rho)
                dp = abs(c + rho)
                if dm < 2 or dp < 2:
                    dists.append((dm, dp))
                else:
                    far_val += mp.log(dm) + mp.log(dp)
            for r in r_list:
                val = far_val
                lr = lrs[r]
                for dm, dp in dists:
                    val += (lr if dm < r else mp.log(dm)) + (lr if dp < r else mp.log(dp))
                out_phi[r] += wc0 * val
                out_pm[r] += wc1 * val
        return {r: (out_phi[r], out_pm[r]) for r in r_list}

    mp.mp.dps = 16
    eps_list = [mp.mpf("0.1"), mp.mpf("0.05")]
    all_radii = []
    for eps in eps_list:
        all_radii.extend([1 + eps, 1 - eps, mp.mpf("0.5") + eps, mp.mpf("0.5") - eps])
    base_cache_num = {
        r: circ_avg_J(r, base_zeros, cs_ext, w_c_ext, w_pm_ext, exp_ith)
        for r in all_radii
    }
    base_cache_ana = circ_avg_analytic_batch(all_radii, base_zeros)

    cases_y0 = [mp.mpf(0), mp.mpf("0.25"), mp.mpf("0.1"), mp.mpf("0.02")]
    results = []
    for y0 in cases_y0:
        extra_zeros = [mp.mpc(25, y0), mp.mpc(25, -y0)] if y0 > 0 else []
        zeros_cur = base_zeros + extra_zeros
        S_exact = exact_swept_loss(zeros_cur)
        if y0 > 0:
            approx_3y02 = 2 * phi_25 * 3 * y0 * y0
            exact_fubini_pair = 2 * phi_25 * (6 * y0 * y0 / (mp.sqrt(1 - y0 * y0) + mp.sqrt(1 - 4 * y0 * y0)))
            extra_num = {
                r: circ_avg_J(r, extra_zeros, cs_loc, w_c_loc, w_pm_loc, exp_ith_fine)
                for r in all_radii
            }
            extra_ana = circ_avg_analytic_batch(all_radii, extra_zeros)
        else:
            approx_3y02 = mp.mpf(0)
            exact_fubini_pair = mp.mpf(0)
            extra_num = {r: (mp.mpf(0), mp.mpf(0)) for r in all_radii}
            extra_ana = {r: (mp.mpf(0), mp.mpf(0)) for r in all_radii}

        fd_records = []
        for eps in eps_list:
            def get_num(r_val: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
                b0, b1 = base_cache_num[r_val]
                e0, e1 = extra_num[r_val]
                return b0 + e0, b1 + e1

            def get_ana(r_val: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
                b0, b1 = base_cache_ana[r_val]
                e0, e1 = extra_ana[r_val]
                return b0 + e0, b1 + e1

            j1p, _ = get_num(1 + eps)
            j1m, _ = get_num(1 - eps)
            j0hp, jhp = get_num(mp.mpf("0.5") + eps)
            j0hm, jhm = get_num(mp.mpf("0.5") - eps)

            S_num_shifted = 1 * (j1p - j1m) / (2 * eps) - mp.mpf("0.5") * (jhp - jhm) / (2 * eps)
            S_num_unshifted = 1 * (j1p - j1m) / (2 * eps) - 2 * mp.mpf("0.5") * (j0hp - j0hm) / (2 * eps)

            a1p, _ = get_ana(1 + eps)
            a1m, _ = get_ana(1 - eps)
            _, ahp = get_ana(mp.mpf("0.5") + eps)
            _, ahm = get_ana(mp.mpf("0.5") - eps)
            S_ana_fd = 1 * (a1p - a1m) / (2 * eps) - mp.mpf("0.5") * (ahp - ahm) / (2 * eps)

            fd_records.append({
                "eps": float(eps),
                "S_circ_2D_shifted": float(S_num_shifted),
                "S_circ_2D_unshifted": float(S_num_unshifted),
                "S_circ_analytic_theta_fd": float(S_ana_fd),
                "residual_2D_vs_exact": float(S_num_shifted - S_exact),
                "residual_ana_fd_vs_exact": float(S_ana_fd - S_exact),
                "implied_3y02_est": float(S_num_shifted / (2 * phi_25)),
            })

        results.append({
            "y0": float(y0),
            "phi_at_25": float(phi_25),
            "S_exact_swept": float(S_exact),
            "expected_2_phi25_3y02": float(approx_3y02),
            "expected_2_phi25_fubini_pair": float(exact_fubini_pair),
            "three_y0_sq": float(3 * y0 * y0),
            "finite_diff_comparisons": fd_records,
        })

    mp.mp.dps = old_dps
    return {"grid": {"Nc_ext": Nc_ext, "Nc_fine": Nc_fine, "Nt": Nt, "Nt_fine": Nt_fine}, "cases": results}


# ---------------------------------------------------------------------------
# P1-R5: B_{p,K} Multiplicative Even-Join Ladder & Bakry-Emery Variance
# ---------------------------------------------------------------------------

def b_pk_kernel(p: int, K: int, u: mp.mpf) -> mp.mpf:
    eu = mp.exp(2 * u)
    emu = mp.exp(-2 * u)
    val = 4 * mp.exp(-(p * mp.pi / 12) * mp.cosh(2 * u))
    for j in range(1, K + 1):
        val *= ((1 - mp.exp(-2 * mp.pi * j * eu)) * (1 - mp.exp(-2 * mp.pi * j * emu))) ** (mp.mpf(p) / 2)
    return val


def exact_neg_d4_log_bpk(p: int, K: int, u: mp.mpf) -> mp.mpf:
    """
    Exact analytical -(d/du)^4 log B_{p,K}(u):
    log B_{p,K}(u) = log 4 - (p pi/12) cosh(2u) + (p/2) sum_{j=1}^K [g(2 pi j e^{2u}) + g(2 pi j e^{-2u})],
    where g(x) = log(1 - e^{-x}).
    Note (d/du)^4 cosh(2u) = 16 cosh(2u).
    For g(c e^{2u}), d/du = 2 x d/dx, so (d/du)^4 g(x) = 16 (x d/dx)^4 g(x).
    With g'(x) = 1/(e^x - 1) = y:
      theta g = x / (e^x - 1).
    Let's differentiate exactly in x using e = e^x:
      theta(e^x) = x e^x.
    Using exact quotient rule via Taylor or explicit polynomial in (x, e^x):
    Even simpler: evaluate exact Taylor expansion of log(1 - exp(-c e^{2(u + h)})) to order 4 via dual/jet arithmetic!
    """
    # Jet of order 4: [f(u), f'(u), f''(u)/2!, f'''(u)/3!, f''''(u)/4!]
    def jet_mul(a: list[mp.mpf], b: list[mp.mpf]) -> list[mp.mpf]:
        c = [mp.mpf(0)] * 5
        for i in range(5):
            for j in range(5 - i):
                c[i + j] += a[i] * b[j]
        return c

    def jet_exp(a: list[mp.mpf]) -> list[mp.mpf]:
        # a[0] = v, a = v + delta -> exp(v) * exp(delta)
        ev = mp.exp(a[0])
        d = [mp.mpf(0), a[1], a[2], a[3], a[4]]
        d2 = jet_mul(d, d)
        d3 = jet_mul(d2, d)
        d4 = jet_mul(d3, d)
        res = [mp.mpf(0)] * 5
        res[0] = ev
        for i in range(1, 5):
            res[i] = ev * (d[i] + d2[i] / 2 + d3[i] / 6 + d4[i] / 24)
        return res

    def jet_log1m(a: list[mp.mpf]) -> list[mp.mpf]:
        # log(1 - (v + delta)) = log(1-v) + log(1 - delta/(1-v))
        v = a[0]
        denom = 1 - v
        r = [mp.mpf(0), -a[1] / denom, -a[2] / denom, -a[3] / denom, -a[4] / denom]
        r2 = jet_mul(r, r)
        r3 = jet_mul(r2, r)
        r4 = jet_mul(r3, r)
        res = [mp.mpf(0)] * 5
        res[0] = mp.log(denom)
        for i in range(1, 5):
            res[i] = r[i] - r2[i] / 2 + r3[i] / 3 - r4[i] / 4
        return res

    # Leading term: -(p pi/12) cosh(2u) => -(d/du)^4 = +(p pi/12) * 16 cosh(2u)
    neg_d4 = (mp.mpf(p) * mp.pi / 12) * 16 * mp.cosh(2 * u)
    # Jet of 2(u + h) is [2u, 2, 0, 0, 0]; jet of -2(u + h) is [-2u, -2, 0, 0, 0]
    jp = jet_exp([2 * u, mp.mpf(2), mp.mpf(0), mp.mpf(0), mp.mpf(0)])
    jm = jet_exp([-2 * u, mp.mpf(-2), mp.mpf(0), mp.mpf(0), mp.mpf(0)])
    for j in range(1, K + 1):
        c = 2 * mp.pi * j
        xp = [-c * x for x in jp]
        xm = [-c * x for x in jm]
        lp = jet_log1m(jet_exp(xp))
        lm = jet_log1m(jet_exp(xm))
        # 4th derivative is 24 * coeff[4]
        neg_d4 -= (mp.mpf(p) / 2) * 24 * (lp[4] + lm[4])
    return neg_d4


def hankel_det(seq: list[mp.mpf], m: int) -> mp.mpf:
    # det(seq[i+j])_{0<=i,j<=m}
    M = mp.matrix(m + 1, m + 1)
    for i in range(m + 1):
        for j in range(m + 1):
            M[i, j] = seq[i + j]
    return mp.det(M)


def run_p1_r5() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 80

    # --- 5A: B_{p,K} stress test ---
    Ks = [0, 1, 2, 3, 5, 10]
    test_5a = {}
    for p in (1, 3):
        umax = "4.6" if p == 1 else "4.0"
        p_rows = []
        for K in Ks:
            ms = trapz_moments(lambda u: b_pk_kernel(p, K, u), umax, 300, 18)
            gam = [ms[k] * mp.factorial(k) / mp.factorial(2 * k) for k in range(19)]
            # Check Jensen roots for d = 2..18
            first_nonreal_d = None
            nonreal_counts = {}
            for d in range(2, 19):
                J = [mp.binomial(d, k) * gam[k] for k in range(d + 1)]
                if sturm_all_simple_real(J):
                    nr = 0
                else:
                    rts = mp_poly_roots(J, extraprec=40, maxsteps=1200, retry=True)
                    nr = count_nonreal(rts, mp.mpf("1e-30"))
                if nr > 0:
                    nonreal_counts[str(d)] = nr
                    if first_nonreal_d is None:
                        first_nonreal_d = d

            # Hankel minors of gamma (and M) for m = 1..8
            hankel_gamma_min = mp.inf
            hankel_gamma_neg = []
            hankel_M_neg = []
            for m in range(1, 9):
                hg = hankel_det(gam, m)
                hm = hankel_det(ms, m)
                if hg < hankel_gamma_min:
                    hankel_gamma_min = hg
                if hg <= 0:
                    hankel_gamma_neg.append(m)
                if hm <= 0:
                    hankel_M_neg.append(m)

            # Exact min_{u in [0, 2]} -(log B_{p,K})^{(4)}(u)
            min_d4 = mp.inf
            min_u = mp.mpf(0)
            for idx in range(0, 201):
                u = mp.mpf(idx) / 100
                val = exact_neg_d4_log_bpk(p, K, u)
                if val < min_d4:
                    min_d4 = val
                    min_u = u
            # Refine near min_u
            a_r = max(mp.mpf(0), min_u - mp.mpf("0.02"))
            b_r = min(mp.mpf(2), min_u + mp.mpf("0.02"))
            for idx in range(0, 41):
                u = a_r + (b_r - a_r) * idx / 40
                val = exact_neg_d4_log_bpk(p, K, u)
                if val < min_d4:
                    min_d4 = val
                    min_u = u

            p_rows.append({
                "K": K,
                "M0": fstr(ms[0], 12),
                "M18": fstr(ms[18], 12),
                "first_nonreal_jensen_d_le_18": first_nonreal_d,
                "nonreal_jensen_counts": nonreal_counts,
                "hankel_gamma_neg_orders": hankel_gamma_neg,
                "hankel_M_neg_orders": hankel_M_neg,
                "min_neg_d4_log_B_on_0_2": float(min_d4),
                "min_neg_d4_u": float(min_u),
                "log_d4_turns_negative": bool(min_d4 < 0),
            })
        test_5a[f"p={p}"] = p_rows

    # --- 5B: Bakry-Emery variance & saddle-point 0F1 smearing ---
    bakry_rows = {}
    ns_bakry = [10, 20, 40, 80]
    grids = {
        "xi": ("3.8", 280, phi_xi),
        "chi4": ("4.5", 320, phi_chi4),
        "chi12": ("4.5", 320, phi_chi12),
    }
    pre_grids = {}
    for fname, (umax, npts, fn) in grids.items():
        h = mp.mpf(umax) / npts
        us = [j * h for j in range(npts + 1)]
        vals = [fn(u) for u in us]
        pre_grids[fname] = (h, us, vals)
        f_rows = []
        for n in ns_bakry:
            # Z_n = int u^{2n} Phi(u) du, m1 = int u^{2n+1} Phi(u) du / Z_n, m2 = int u^{2n+2} Phi(u) du / Z_n
            def moment_pow(p_pow: int) -> mp.mpf:
                s = mp.mpf("0.5") * ((us[-1] ** p_pow) * vals[-1])
                for j in range(1, npts):
                    s += (us[j] ** p_pow) * vals[j]
                return s * h
            Zn = moment_pow(2 * n)
            mu_n = moment_pow(2 * n + 1) / Zn
            m2_n = moment_pow(2 * n + 2) / Zn
            var_n = m2_n - mu_n * mu_n
            f_rows.append({
                "n": n,
                "mu_n": float(mu_n),
                "var_n": float(var_n),
                "var_times_n": float(var_n * n),
                "mu2_over_2np1": float((mu_n * mu_n) / (2 * n + 1)),
                "var_over_mu2_2np1": float(var_n / ((mu_n * mu_n) / (2 * n + 1))),
            })
        bakry_rows[fname] = f_rows

    # Test saddle-point 0F1 approximation vs exact J^{d,20}(-r/d) and F^{(20)}(-r) for n = 20, d in {100, 200, 400}
    h_x, us_x, vals_x = pre_grids["xi"]
    n0 = 20
    # Compute exact moments M_20..M_420 for xi
    ms_xi_420 = [mp.mpf(0)] * 421
    for k in range(20, 421):
        s = mp.mpf("0.5") * ((us_x[-1] ** (2 * k)) * vals_x[-1])
        for j in range(1, len(us_x) - 1):
            s += (us_x[j] ** (2 * k)) * vals_x[j]
        ms_xi_420[k] = s * h_x
    gam_xi_420 = [mp.mpf(0)] * 421
    for k in range(20, 421):
        gam_xi_420[k] = ms_xi_420[k] * mp.factorial(k) / mp.factorial(2 * k)

    # p_20 weights
    p20_w = [mp.mpf("0.5") * (us_x[-1] ** 40) * vals_x[-1]]
    Z20 = ms_xi_420[20]
    mu20 = mp.mpf(bakry_rows["xi"][1]["mu_n"])
    var20 = mp.mpf(bakry_rows["xi"][1]["var_n"])
    sig20 = mp.sqrt(var20)

    p20_pts = [(us_x[j], (us_x[j] ** 40) * vals_x[j]) for j in range(2, len(us_x) - 1, 2) if mp.mpf("0.65") <= us_x[j] <= mp.mpf("2.8")]

    def hyp0f1(b: mp.mpf, z: mp.mpf) -> mp.mpf:
        # Use besselj relation for negative z = -x < 0: 0F1(; b; -x) = Gamma(b) x^{(1-b)/2} J_{b-1}(2 sqrt(x))
        if z < 0:
            x = -z
            sx = 2 * mp.sqrt(x)
            return mp.gamma(b) * (x ** ((1 - b) / 2)) * mp.besselj(b - 1, sx)
        return mp.hyper([], [b], z)

    def exact_Fn_ratio(r: mp.mpf) -> mp.mpf:
        b = mp.mpf("20.5")
        s = mp.mpf(0)
        for u, w_u in p20_pts:
            s += w_u * hyp0f1(b, -r * u * u / 4)
        return s * (2 * h_x) / Z20

    def saddle_0f1(r: mp.mpf) -> mp.mpf:
        return hyp0f1(mp.mpf("20.5"), -r * mu20 * mu20 / 4)

    def gauss_smeared_0f1(r: mp.mpf) -> mp.mpf:
        b = mp.mpf("20.5")
        pts = 32
        lo = max(mp.mpf("0.01"), mu20 - 5 * sig20)
        hi = mu20 + 5 * sig20
        dh = (hi - lo) / pts
        acc = mp.mpf(0)
        norm = mp.mpf(0)
        for i in range(pts + 1):
            u = lo + i * dh
            wt = mp.exp(-((u - mu20) ** 2) / (2 * var20)) * (mp.mpf("0.5") if i in (0, pts) else mp.mpf(1))
            acc += wt * hyp0f1(b, -r * u * u / 4)
            norm += wt
        return acc / norm

    mp.mp.dps = 18
    r_grid = [mp.mpf(1)] + [mp.mpf(r) for r in range(40, 4001, 40)]
    Fn_vals = [exact_Fn_ratio(r) for r in r_grid]
    sad_vals = [saddle_0f1(r) for r in r_grid]
    gsm_vals = [gauss_smeared_0f1(r) for r in r_grid]

    probe_srs = [mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("2.0"), mp.mpf("5.0")]
    probe_rs = [sr / var20 for sr in probe_srs]
    probe_Fn = [exact_Fn_ratio(rt) for rt in probe_rs]
    probe_sad = [saddle_0f1(rt) for rt in probe_rs]
    probe_gsm = [gauss_smeared_0f1(rt) for rt in probe_rs]

    saddle_test = {}
    for d in (100, 200, 400):
        J_norm = [mp.binomial(d, k) * (gam_xi_420[20 + k] / gam_xi_420[20]) for k in range(d + 1)]

        def eval_J_r(r_val: mp.mpf) -> mp.mpf:
            return poly_eval(J_norm, -r_val / d)

        sc_J = sc_Fn = sc_sad = sc_gsm = 0
        first_zeros = {}
        prev_J = eval_J_r(r_grid[0])
        missed_or_extra = []
        for idx in range(1, len(r_grid)):
            r_prev = r_grid[idx - 1]
            r_cur = r_grid[idx]
            cJ = eval_J_r(r_cur)
            if prev_J * cJ < 0:
                sc_J += 1
                if "J" not in first_zeros:
                    first_zeros["J"] = float((r_prev + r_cur) / 2)
            fn_flip = Fn_vals[idx - 1] * Fn_vals[idx] < 0
            sad_flip = sad_vals[idx - 1] * sad_vals[idx] < 0
            gsm_flip = gsm_vals[idx - 1] * gsm_vals[idx] < 0
            if fn_flip:
                sc_Fn += 1
                if "Fn" not in first_zeros:
                    first_zeros["Fn"] = float((r_prev + r_cur) / 2)
            if sad_flip:
                sc_sad += 1
                if "saddle_0f1" not in first_zeros:
                    first_zeros["saddle_0f1"] = float((r_prev + r_cur) / 2)
            if gsm_flip:
                sc_gsm += 1
                if "gauss_smeared" not in first_zeros:
                    first_zeros["gauss_smeared"] = float((r_prev + r_cur) / 2)
            if fn_flip != sad_flip or (prev_J * cJ < 0) != sad_flip:
                missed_or_extra.append({
                    "r": float(r_cur),
                    "sigma2_r": float(var20 * r_cur),
                    "J_flip": bool(prev_J * cJ < 0),
                    "Fn_flip": fn_flip,
                    "sad_flip": sad_flip,
                })
            prev_J = cJ

        smearing_probes = []
        for k_p, (sr, rt) in enumerate(zip(probe_srs, probe_rs)):
            smearing_probes.append({
                "sigma2_r": float(sr),
                "r": float(rt),
                "J_val": fstr(eval_J_r(rt), 8),
                "Fn_val": fstr(probe_Fn[k_p], 8),
                "saddle_0f1": fstr(probe_sad[k_p], 8),
                "gauss_smeared_0f1": fstr(probe_gsm[k_p], 8),
            })

        saddle_test[f"d={d}"] = {
            "r_range": [1, 4000],
            "sign_changes_J": sc_J,
            "sign_changes_Fn": sc_Fn,
            "sign_changes_saddle_0f1": sc_sad,
            "sign_changes_gauss_smeared": sc_gsm,
            "first_zeros_approx": first_zeros,
            "mismatch_sample_count": len(missed_or_extra),
            "first_5_mismatches": missed_or_extra[:5],
            "smearing_probes": smearing_probes,
        }

    mp.mp.dps = old_dps
    return {
        "test_5A_B_pK_ladder": test_5a,
        "test_5B_bakry_emery_variance": bakry_rows,
        "test_5B_saddle_0f1_vs_exact_n20": saddle_test,
    }


def main() -> None:
    t_start = time.time()
    out = {}

    for name, fn in [
        ("P1_R1", run_p1_r1),
        ("P1_R2", run_p1_r2),
        ("P1_R3", run_p1_r3),
        ("P1_R4", run_p1_r4),
        ("P1_R5", run_p1_r5),
    ]:
        t0 = time.time()
        res = fn()
        dt = round(time.time() - t0, 3)
        out[name] = {"elapsed_s": dt, **res}
        print(f"[{name}] finished in {dt}s", flush=True)

    out["total_elapsed_s"] = round(time.time() - t_start, 3)
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"All 5 sections written to {OUT_JSON} in {out['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
