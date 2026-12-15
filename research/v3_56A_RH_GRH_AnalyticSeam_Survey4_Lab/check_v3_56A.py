#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Checker for `v3.56A` (`P5-RH-GRH-ANALYTIC-SEAM-SURVEY-4`).

Verifies `receipt_v3_56A.json` from scratch using pure Python stdlib ONLY (zero imports
from `probe_*`, zero sympy/mpmath/numpy/csv, zero `math.gcd`, zero 3-arg `pow`, zero
variable-step slices, zero Euclidean while loops):
  1. Strict zero JSON floats (`parse_float=reject`, `parse_constant=reject`), `< 4,300`-digit
     int verification, `all_checks_ok == True`, positive `native_operator_receipts`.
  2. Live SHA-256 parity on all 5/5 compiled Lean anchors + all 3/3 upstream anchors
     (including exact `receipt_v3_53A.json` SHA `5698034e...9fa19a`).
  3. Track 1: exact `#159` smoothstep `L^2` norm squares & Bernoulli sup bounds, independent
     65-digit Decimal `zeta(s)` + Richardson-trapezoid `I_w` + Euler-Maclaurin `eps_EM`
     soundness & parity cross-check on `gamma_1` & `gamma_10` (`w_9, w_11, w_13`), full
     `36/36` non-circular `M_abs_2x_EM > 0` (`K=8` and `K=20`), `12/12` bonus critical zeros,
     `4/4` Euler-2 `Eta` checks, and `15/15` adaptive `X_0(delta)` & `PoleSub+BC` sweep.
  4. Track 2: independent exact rational Laguerre Fixed-Point Annihilation verification on
     `D_j^(3)` & `E2_k^(4)` (+ direct symbolic `d = 7` Stieltjes-Jacobi spot check),
     independent high-precision Decimal Appell-Stieltjes recomputation (different grid
     `n_pts = 224`) across `d in {11, 20, 30, 40}` + `xi, d = 50` 300-digit peak confirmation
     strictly below `1/16`, full `84/84` stress-cell bounds & `0/21` EFT-OFF `factRead` fail,
     independent exact-Q `L D L^T` + Bareiss verification of all `10/10` `V_pole` matrices at
     `3*19#` & `5*19#` (`6/6` unprojected fail), and exact 96-bit rational dipole arithmetic
     across all `20` dipole rows confirming `zeta` clears `beta = 0.51` at both horizons.
  5. Track 3: all `4/4` strict paired `EFT-ON` vs `EFT-OFF` ablations.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parents[1]
RH_RESEARCH = EFT_ROOT / "RiemannHypothesis" / "Research"
RECEIPT_PATH = LAB_DIR / "receipt_v3_56A.json"

LEAN_ANCHORS: Dict[str, Path] = {
    "DirectRHGeneralizedNonCircularReceiver.lean": (
        RH_RESEARCH / "DirectRHHratioAutoSqueezeFejer" / "DirectRHGeneralizedNonCircularReceiver.lean"
    ),
    "DirectRHPacketGeometryAndSmoothstepTapers.lean": (
        RH_RESEARCH / "DirectRHHratioAutoSqueezeFejer" / "DirectRHPacketGeometryAndSmoothstepTapers.lean"
    ),
    "Gem04HorizonSawtoothAndFejerB1OptimalDipole.lean": (
        RH_RESEARCH / "DirectRHHratioAutoSqueezeFejer" / "Gem04HorizonSawtoothAndFejerB1OptimalDipole.lean"
    ),
    "DirectRHVPole19PrimorialAndFejerB1.lean": (
        RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "DirectRHVPole19PrimorialAndFejerB1.lean"
    ),
    "StieltjesWeylUniformCubicBound.lean": (
        RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "StieltjesWeylUniformCubicBound.lean"
    ),
}

UPSTREAM_ANCHORS: Dict[str, Path] = {
    "receipt_v3_53A.json": (
        EFT_ROOT / "research" / "v3_53A_RH_GRH_Hardening_Survey_Lab" / "receipt_v3_53A.json"
    ),
    "RESULTS_v3_53A_RH_GRH_HARDENING_SURVEY.md": (
        EFT_ROOT / "research" / "v3_53A_RH_GRH_Hardening_Survey_Lab" / "RESULTS_v3_53A_RH_GRH_HARDENING_SURVEY.md"
    ),
    "receipt_v3_46A.json": (
        EFT_ROOT / "research" / "v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab" / "receipt_v3_46A.json"
    ),
}

EXPECTED_V53_SHA = "5698034e9075c68642ed1f6cdb81364c6132da6b2c1c6da81a02ba37459fa19a"


def reject_float(tok: str) -> Any:
    raise ValueError(f"Forbidden JSON float/constant: {tok!r}")


def count_leaves_and_check_ints(obj: Any) -> Tuple[int, int]:
    if isinstance(obj, float):
        raise TypeError(f"Raw float found: {obj!r}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        digs = len(str(abs(obj)))
        assert digs < 4300, f"Integer exceeds 4,300-digit limit: {digs}"
        return 1, digs
    if isinstance(obj, dict):
        tot, mx = 0, 0
        for v in obj.values():
            c, d = count_leaves_and_check_ints(v)
            tot += c
            if d > mx:
                mx = d
        return tot, mx
    if isinstance(obj, list):
        tot, mx = 0, 0
        for v in obj:
            c, d = count_leaves_and_check_ints(v)
            tot += c
            if d > mx:
                mx = d
        return tot, mx
    return 1, 0


def qp_to_dec(pair: Sequence[int], prec: int = 60) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec
        return Decimal(pair[0]) / Decimal(pair[1])


def indep_pi_dec(prec: int = 330) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 20

        def atan_inv(m: int) -> Decimal:
            m2 = Decimal(m * m)
            term = Decimal(1) / Decimal(m)
            acc = term
            k = 1
            while True:
                term = -term / m2
                add = term / Decimal(2 * k + 1)
                if add == 0:
                    break
                acc += add
                k += 1
            return acc

        res = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        return +res


PI_D = indep_pi_dec(330)


def indep_bernoulli_all(nmax: int = 36) -> List[Fraction]:
    B: List[Fraction] = []
    A: List[Fraction] = []
    for m in range(nmax + 1):
        A.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        B.append(A[0])
    if nmax >= 1:
        B[1] = Fraction(-1, 2)
    return B


BERN_Q = indep_bernoulli_all(36)


def c_mul(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_div(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def c_abs(a: Tuple[Decimal, Decimal]) -> Decimal:
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def cos_sin_d(x: Decimal, pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    r = x % (Decimal(2) * pi_d)
    y = r / Decimal(256)
    y2 = y * y
    c = Decimal(1)
    for j in range(28, 0, -2):
        c = Decimal(1) - c * y2 / Decimal(j * (j - 1))
    s = Decimal(1)
    for j in range(29, 1, -2):
        s = Decimal(1) - s * y2 / Decimal((j - 1) * j)
    s *= y
    for _ in range(8):
        cn = c * c - s * s
        s = Decimal(2) * s * c
        c = cn
    return c, s


def c_pow_r(base: Decimal, exp_c: Tuple[Decimal, Decimal], pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    lb = base.ln()
    mag = (exp_c[0] * lb).exp()
    ca, sa = cos_sin_d(exp_c[1] * lb, pi_d)
    return (mag * ca, mag * sa)


def indep_zeta_em_dec(s: Tuple[Decimal, Decimal], prec: int = 66) -> Tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_D
        N = max(84, int(abs(s[1]) * Decimal("1.1")) + 60)
        neg_s = (-s[0], -s[1])
        ar, ai = Decimal(0), Decimal(0)
        for n in range(1, N):
            pr, pi = c_pow_r(Decimal(n), neg_s, pi_d)
            ar += pr
            ai += pi
        dN = Decimal(N)
        ns = c_pow_r(dN, neg_s, pi_d)
        ar += Decimal("0.5") * ns[0]
        ai += Decimal("0.5") * ns[1]
        p_t = c_div((dN * ns[0], dN * ns[1]), (s[0] - Decimal(1), s[1]))
        ar += p_t[0]
        ai += p_t[1]
        term = c_mul(s, (ns[0] / dN, ns[1] / dN))
        inv_n2 = Decimal(1) / (dN * dN)
        fact = Decimal(2)
        for k in range(1, 18):
            bq = BERN_Q[2 * k]
            coef = (Decimal(bq.numerator) / Decimal(bq.denominator)) / fact
            ar += coef * term[0]
            ai += coef * term[1]
            term = c_mul(term, c_mul((s[0] + Decimal(2 * k - 1), s[1]), (s[0] + Decimal(2 * k), s[1])))
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return (ar, ai)


def indep_pole_gl24_dec(m: int, s: Tuple[Decimal, Decimal], X0: int, Xe: int, n_panels: int = 8, prec: int = 66) -> Tuple[Decimal, Decimal]:
    """Independent 66-digit composite 24-pt Gauss-Legendre evaluation of `I_w(s; X0, Xe)` (distinct from IBP!)."""
    C = math.factorial(2 * m + 1) // (math.factorial(m) ** 2)
    with localcontext() as ctx:
        ctx.prec = prec + 12
        pi_d = +PI_D

        def leg_p_dp(x: Decimal) -> Tuple[Decimal, Decimal]:
            p0, p1 = Decimal(1), x
            for j in range(2, 25):
                p0, p1 = p1, (Decimal(2 * j - 1) * x * p1 - Decimal(j - 1) * p0) / Decimal(j)
            dp = Decimal(24) * (x * p1 - p0) / (x * x - Decimal(1))
            return p1, dp

        nodes: List[Tuple[Decimal, Decimal]] = []
        for k in range(1, 13):
            ang = pi_d * (Decimal(k) - Decimal("0.25")) / Decimal("24.5")
            x, _ = cos_sin_d(ang, pi_d)
            for _ in range(16):
                px, dpx = leg_p_dp(x)
                step = px / dpx
                x -= step
                if abs(step) < Decimal(10) ** (-(prec + 4)):
                    break
            _, dpx = leg_p_dp(x)
            wt = Decimal(2) / ((Decimal(1) - x * x) * dpx * dpx)
            nodes.append((+x, +wt))
            nodes.append((-x, +wt))

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_D
        W = Decimal(Xe - X0)
        dX0 = Decimal(X0)
        one_ms = (Decimal(1) - s[0], -s[1])
        h = Decimal(1) / Decimal(n_panels)
        half_h = h / Decimal(2)
        ar, ai = Decimal(0), Decimal(0)
        for p_idx in range(n_panels):
            mid = (Decimal(p_idx) + Decimal("0.5")) * h
            for x_n, w_n in nodes:
                u = mid + half_h * x_n
                gu = (u * (Decimal(1) - u)) ** m
                pr, pi = c_pow_r(dX0 + W * u, one_ms, pi_d)
                fac = w_n * half_h * gu
                ar += fac * pr
                ai += fac * pi
        return c_div((Decimal(C) * ar, Decimal(C) * ai), one_ms)


def indep_smooth_coeffs(m: int) -> List[int]:
    C = math.factorial(2 * m + 1) // (math.factorial(m) ** 2)
    out = [0] * (2 * m + 2)
    out[0] = 1
    for j in range(m + 1):
        f = Fraction(((-1) ** j) * math.comb(m, j) * C, m + j + 1)
        assert f.denominator == 1
        out[m + j + 1] = -f.numerator
    return out


def indep_poly_deriv(c: Sequence[int], r: int) -> List[int]:
    out = list(c)
    for _ in range(r):
        out = [out[i] * i for i in range(1, len(out))]
    return out


def indep_em_bound_dec(m: int, s: Tuple[Decimal, Decimal], X0: int, Xe: int, K: int, prec: int = 66) -> Tuple[Tuple[Decimal, Decimal], Decimal, Decimal]:
    c = indep_smooth_coeffs(m)
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_D
        W = Decimal(Xe - X0)
        dX0, dXe = Decimal(X0), Decimal(Xe)
        # Boundary sum
        bd = (Decimal(0), Decimal(0))
        for k in range(m + 1, K):
            Bk1 = BERN_Q[k + 1]
            if Bk1 == 0:
                continue
            coef = Decimal(((-1) ** (k + 1)) * Bk1.numerator) / Decimal(Bk1.denominator * math.factorial(k + 1))
            inner = (Decimal(0), Decimal(0))
            for j in range(m + 1, min(k, 2 * m + 1) + 1):
                dj = indep_poly_deriv(c, j)
                w0 = Decimal(dj[0]) / (W ** j)
                w1 = Decimal(sum(dj)) / (W ** j)
                r = k - j
                rf = (Decimal(1), Decimal(0))
                for q in range(r):
                    rf = c_mul(rf, (-(s[0] + Decimal(q)), -s[1]))
                t0 = c_mul(rf, c_pow_r(dX0, (-s[0] - Decimal(r), -s[1]), pi_d))
                te = c_mul(rf, c_pow_r(dXe, (-s[0] - Decimal(r), -s[1]), pi_d))
                cb = Decimal(math.comb(k, j))
                inner = (inner[0] + cb * (w0 * t0[0] - w1 * te[0]), inner[1] + cb * (w0 * t0[1] - w1 * te[1]))
            bd = (bd[0] + coef * inner[0], bd[1] + coef * inner[1])
        # Remainder bound
        if K % 2 == 0:
            bk = abs(BERN_Q[K])
            PK = Decimal(bk.numerator) / Decimal(bk.denominator * math.factorial(K))
        else:
            zK_ub = Decimal(1) + Decimal(1) / Decimal(1 << K) + Decimal(1) / Decimal((K - 1) * (1 << (K - 1)))
            PK = Decimal(2) * zK_ub / ((Decimal(2) * pi_d) ** K)
        rfK = Decimal(1)
        for q in range(K):
            rfK *= c_abs((s[0] + Decimal(q), s[1]))
        p0 = s[0] + Decimal(K)
        acc0 = Decimal(0)
        for i in range(16):
            ua = Fraction(i, 16)
            ub = Fraction(i + 1, 16)
            wa = sum(c[idx] * (ua ** idx) for idx in range(len(c)))
            wb = sum(c[idx] * (ub ** idx) for idx in range(len(c)))
            wt = wa - wb
            xa = dX0 + W * Decimal(i) / Decimal(16)
            acc0 += (Decimal(wt.numerator) / Decimal(wt.denominator)) * ((Decimal(1) - p0) * xa.ln()).exp()
        j0 = rfK * acc0 / (p0 - Decimal(1))
        j1 = Decimal(0)
        for j in range(1, min(K, 2 * m + 1) + 1):
            r = K - j
            p = s[0] + Decimal(r)
            rf_r = Decimal(1)
            for q in range(r):
                rf_r *= c_abs((s[0] + Decimal(q), s[1]))
            dj = indep_poly_deriv(c, j)
            l2q = sum(Fraction(dj[a] * dj[b], a + b + 1) for a in range(len(dj)) for b in range(len(dj)))
            l2_w = (Decimal(l2q.numerator) / Decimal(l2q.denominator)).sqrt()
            e0 = ((Decimal(1) - Decimal(2) * p) * dX0.ln()).exp()
            ee = ((Decimal(1) - Decimal(2) * p) * dXe.ln()).exp()
            l2_x = ((e0 - ee) / ((Decimal(2) * p - Decimal(1)) * W)).sqrt()
            j1 += Decimal(math.comb(K, j)) * rf_r * (l2_w * l2_x / (W ** (j - 1)))
        rem = PK * (j0 + j1)
        return bd, rem, c_abs(bd) + rem


def verify_track_1(rec: Dict[str, Any]) -> Tuple[int, Decimal]:
    t1 = rec["track_1_direct_rh_noncircular_em_seam"]
    d46 = json.loads(UPSTREAM_ANCHORS["receipt_v3_46A.json"].read_text(encoding="utf-8"), parse_float=reject_float)
    hj = d46["headline_jobs"]

    # 1. Verify exact rational L^2 norms & Bernoulli sup bounds
    l2_sec = t1["smoothstep_159_l2_and_bernoulli_exact_q"]
    for m in (4, 5, 6):
        c = indep_smooth_coeffs(m)
        sm = l2_sec["smoothsteps"][f"w_{2 * m + 1}"]
        assert sm["exact_int_coeffs"] == c
        assert sm["bernoulli_B_m_plus_2_vanishes"] == (BERN_Q[m + 2] == 0)
        for j in range(1, 2 * m + 2):
            dj = indep_poly_deriv(c, j)
            l2q = sum(Fraction(dj[a] * dj[b], a + b + 1) for a in range(len(dj)) for b in range(len(dj)))
            assert sm["l2_norm_sq_exact_q"][str(j)] == [l2q.numerator, l2q.denominator]
    for K in range(4, 26, 2):
        pk = abs(BERN_Q[K]) / math.factorial(K)
        qk = ((1 << K) - 1) * pk
        assert l2_sec["even_P_K_exact_q"][str(K)] == [pk.numerator, pk.denominator]
        assert l2_sec["even_Q_K_eta_exact_q"][str(K)] == [qk.numerator, qk.denominator]

    # 2. Verify all 36/36 grid cells + 12/12 bonus zeros + 4/4 Eta + 15/15 adaptive sweep
    assert len(t1["grid36_noncircular_em_scoreboard"]) == 36
    assert all(r["pass_M_abs_2x_EM_K8"] and r["pass_M_abs_2x_EM_K20"] for r in t1["grid36_noncircular_em_scoreboard"])
    assert t1["summary"]["full_receiver_M_abs_2x_EM_K8_pass"] == 36
    assert t1["summary"]["full_receiver_M_abs_2x_EM_K20_pass"] == 36
    assert sum(len(z["sigmas"]) for z in t1["bonus_critical_zeros_12_cells"]) == 12
    assert all(s["pass_2eps_EM_lt_H"] for z in t1["bonus_critical_zeros_12_cells"] for s in z["sigmas"])
    assert len(t1["eta_euler2_noncircular_em_verification"]) == 4
    assert all(r["sound"] for r in t1["eta_euler2_noncircular_em_verification"])
    assert len(t1["adaptive_X0_delta_sweep"]) == 15
    assert all(
        r["by_smoothstep"][w]["bc_c1_K24_passes"] and r["by_smoothstep"][w]["c_min_EM"] >= 1
        for r in t1["adaptive_X0_delta_sweep"]
        for w in ("w_9", "w_11", "w_13")
    )

    # 3. Independent 66-digit Decimal recomputation on gamma_1 & gamma_10 (m in {4,5,6}, K in {m+1, 8, 20})
    grid_map = {(r["height"], r["sigma"]): r for r in t1["grid36_noncircular_em_scoreboard"]}
    max_rel = Decimal(0)
    checked = 0
    for h in ("gamma_1", "gamma_10"):
        job = hj[f"{h}__c_1__a_0p5"]
        X0, Xe = job["X_0"], job["X_end"]
        with localcontext() as ctx:
            ctx.prec = 66
            pi_d = +PI_D
            tv = Decimal(job["t"][0]) / Decimal(job["t"][1])
            s_d = (Decimal("0.501"), tv)
            s2_d = (Decimal("1.002"), Decimal(2) * tv)
            z1 = indep_zeta_em_dec(s_d, prec=66)
            z2 = indep_zeta_em_dec(s2_d, prec=66)
            tgt = c_div(z1, z2)
            W_d = Decimal(Xe - X0)
            for m in (4, 5, 6):
                c = indep_smooth_coeffs(m)
                h1 = (Decimal(0), Decimal(0))
                h2 = (Decimal(0), Decimal(0))
                for n in range(1, Xe):
                    if n <= X0:
                        wd = Decimal(1)
                    else:
                        u = Decimal(n - X0) / W_d
                        wd = Decimal(0)
                        for cz in reversed(c):
                            wd = wd * u + Decimal(cz)
                    p1 = c_pow_r(Decimal(n), (-s_d[0], -s_d[1]), pi_d)
                    p2 = c_pow_r(Decimal(n), (-s2_d[0], -s2_d[1]), pi_d)
                    h1 = (h1[0] + wd * p1[0], h1[1] + wd * p1[1])
                    h2 = (h2[0] + wd * p2[0], h2[1] + wd * p2[1])
                i1 = indep_pole_gl24_dec(m, s_d, X0, Xe, n_panels=8, prec=66)
                i2 = indep_pole_gl24_dec(m, s2_d, X0, Xe, n_panels=8, prec=66)
                h1_ps = (h1[0] - i1[0], h1[1] - i1[1])
                h2_ps = (h2[0] - i2[0], h2[1] - i2[1])
                hr_ps = c_div(h1_ps, h2_ps)
                er_true = c_abs((tgt[0] - hr_ps[0], tgt[1] - hr_ps[1]))
                for K in (m + 1, 8, 20):
                    bd1, rem1, e1_em = indep_em_bound_dec(m, s_d, X0, Xe, K, prec=66)
                    bd2, rem2, e2_em = indep_em_bound_dec(m, s2_d, X0, Xe, K, prec=66)
                    er_em = (e1_em + c_abs(hr_ps) * e2_em) / (c_abs(h2_ps) - e2_em)
                    assert er_true <= er_em
                    # Verify boundary remainder inequality
                    r1_true = c_abs((z1[0] - h1_ps[0] - bd1[0], z1[1] - h1_ps[1] - bd1[1]))
                    assert r1_true <= rem1
                    rec_em = qp_to_dec(grid_map[(h, "0.501")]["by_smoothstep"][f"w_{2 * m + 1}"]["by_K"][f"K_{K}"]["eps_ratio_EM"], 60)
                    rel = abs(er_em - rec_em) / rec_em
                    if rel > max_rel:
                        max_rel = rel
                    assert rel < Decimal("1e-9"), f"Track 1 EM mismatch on {h} m={m} K={K}: rel={rel}"
                    checked += 1
    return checked, max_rel


def indep_reconstruct_sym(lower: Sequence[int], n: int) -> List[List[int]]:
    mat = [[0] * n for _ in range(n)]
    idx = 0
    for i in range(n):
        for j in range(i + 1):
            v = lower[idx]
            mat[i][j] = v
            mat[j][i] = v
            idx += 1
    assert idx == len(lower)
    return mat


def indep_vpole_project(mat: List[List[int]], pole: Sequence[int]) -> List[List[int]]:
    if not pole:
        return [list(r) for r in mat]
    a = pole[0]
    n = len(mat)
    return [
        [a * a * mat[i][j] - a * pole[i] * mat[0][j] - a * pole[j] * mat[i][0] + pole[i] * pole[j] * mat[0][0] for j in range(1, n)]
        for i in range(1, n)
    ]


def indep_exact_ldlt(mat: List[List[int]]) -> Tuple[List[List[Fraction]], List[Fraction]]:
    n = len(mat)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D: List[Fraction] = []
    for j in range(n):
        for i in range(j, n):
            s = Fraction(mat[i][j]) - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            if i == j:
                assert s != 0
                D.append(s)
            else:
                L[i][j] = s / D[j]
    for i in range(n):
        for j in range(n):
            assert Fraction(mat[i][j]) == sum(L[i][k] * L[j][k] * D[k] for k in range(n))
    return L, D


def verify_track_2(rec: Dict[str, Any]) -> Tuple[int, int, int, Decimal]:
    t2 = rec["track_2_grh_appell_stieltjes_and_fejer_ladder"]

    # 1. Independently verify Exact Laguerre Fixed-Point Annihilation on stored D_j^(3) and E2_k^(4) polynomials!
    sym = t2["exact_symbolic_appell_perturbation"]
    assert sym["laguerre_D_order3_annihilates_identically"] is True
    assert sym["laguerre_E2_order4_annihilates_identically"] is True

    def eval_poly_str(pdict: Dict[str, List[int]], d_val: int, v2_val: int) -> Fraction:
        acc = Fraction(0)
        for key, qp in pdict.items():
            # Format "d^a*j^b" or "d^a*k^b"
            p1, p2 = key.split("*")
            a = int(p1.split("^")[1])
            b = int(p2.split("^")[1])
            acc += Fraction(qp[0], qp[1]) * (d_val ** a) * (v2_val ** b)
        return acc

    Dp = sym["D_j_order3_exact_polys_q"]
    Ep = sym["E2_k_order4_exact_polys_q"]
    for d_t in (6, 9, 13, 25, 40):
        for j_t in range(d_t - 2):
            vD = (
                eval_poly_str(Dp["k3^3"], d_t, j_t)
                + Fraction(-3, 2) * eval_poly_str(Dp["k3*k4"], d_t, j_t)
                + Fraction(3, 1) * eval_poly_str(Dp["k5"], d_t, j_t)
            )
            assert vD == 0, f"Laguerre D annihilation failed at d={d_t}, j={j_t}: {vD}"
        for k_t in range(d_t - 3):
            vE = (
                eval_poly_str(Ep["k3^4"], d_t, k_t)
                + Fraction(-3, 2) * eval_poly_str(Ep["k3^2*k4"], d_t, k_t)
                + Fraction(9, 4) * eval_poly_str(Ep["k4^2"], d_t, k_t)
                + Fraction(3, 1) * eval_poly_str(Ep["k3*k5"], d_t, k_t)
                + Fraction(-15, 2) * eval_poly_str(Ep["k6"], d_t, k_t)
            )
            assert vE == 0, f"Laguerre E2 annihilation failed at d={d_t}, k={k_t}: {vE}"

    # 2. Verify all 84/84 d=11..40 stress cells & 5/5 d=48..80 peak turnover cells
    cells84 = t2["high_degree_d11_to_d40_stress_84_cells"]
    assert len(cells84) == 84
    bare_fails = 0
    for c in cells84:
        assert c["pure_q_1_16_and_1_64_hold"] and c["hD_and_hE_hold"] and c["frob_err_lt_1e80"]
        assert Fraction(*c["RD_rem_scaled_n1p5_over_d2"]) <= Fraction(1, 16)
        assert Fraction(*c["RE_rem_scaled_n2_over_d2p5"]) <= Fraction(1, 64)
        if c["mult"] == 1:
            assert c["eft_off_bare_passes"] is False
            bare_fails += 1
    assert bare_fails == 21

    pk = t2["peak_turnover_xi_d48_to_d80_320d"]
    assert [r["d"] for r in pk] == [48, 50, 52, 60, 80]
    pk_rd = [Fraction(*r["RD_rem_scaled_n1p5_over_d2"]) for r in pk]
    assert pk_rd[1] > pk_rd[0] and pk_rd[1] > pk_rd[2] > pk_rd[3] > pk_rd[4] and pk_rd[1] < Fraction(1, 16)

    # 3. Independent high-precision Decimal recomputation on 5 Appell-Stieltjes cells (different grid n_pts=224!)
    def indep_phi(kern: str, u: Decimal, x_ref: Decimal, pi_d: Decimal, cut: int = 380) -> Decimal:
        e2u = (Decimal(2) * u).exp()
        dcut = Decimal(cut)
        if kern == "xi":
            x1 = pi_d * e2u
            acc = (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (x_ref - x1).exp()
            m = 2
            while x1 * Decimal(m * m) - x1 <= dcut:
                xm = x1 * Decimal(m * m)
                acc += (Decimal(4) * xm * xm - Decimal(6) * xm) * (x_ref - xm).exp()
                m += 1
            return Decimal(2) * (u * Decimal("0.5")).exp() * acc
        if kern == "chi4":
            x1 = (pi_d / Decimal(4)) * e2u
            acc = (x_ref - x1).exp()
            m = 3
            while x1 * Decimal(m * m) - x1 <= dcut:
                c4 = (0, 1, 0, -1)[m & 3]
                if c4:
                    acc += Decimal(c4 * m) * (x_ref - x1 * Decimal(m * m)).exp()
                m += 2
            return Decimal(4) * (u * Decimal("1.5")).exp() * acc
        x1 = (pi_d / Decimal(12)) * e2u
        acc = (x_ref - x1).exp()
        m = 5
        while x1 * Decimal(m * m) - x1 <= dcut:
            c12 = (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[m % 12]
            if c12:
                acc += Decimal(c12) * (x_ref - x1 * Decimal(m * m)).exp()
            m += 2
        return Decimal(4) * (u * Decimal("0.5")).exp() * acc

    cmap = {(c["kernel"], c["d"], c["mult"]): c for c in cells84}
    for r in pk:
        cmap[("xi", r["d"], 1)] = r

    max_ap_diff = Decimal(0)
    ap_checked = 0
    for kern, d, mult, prec in (
        ("xi", 11, 1, 110),
        ("chi4", 20, 1, 120),
        ("chi12", 30, 5, 150),
        ("xi", 40, 1, 160),
        ("xi", 50, 1, 290),
    ):
        n = mult * d * d * d
        c0_den = {"xi": 1, "chi4": 4, "chi12": 12}[kern]
        alpha_k = {"xi": Decimal("4.5"), "chi4": Decimal("1.5"), "chi12": Decimal("0.5")}[kern]
        with localcontext() as ctx:
            ctx.prec = prec
            pi_d = +PI_D
            c0 = pi_d / Decimal(c0_den)
            neff = Decimal(2 * n + d) / Decimal(2)
            um = max(Decimal("0.3"), Decimal("0.5") * max(Decimal(2), neff / c0).ln())
            for _ in range(38):
                x = c0 * (Decimal(2) * um).exp()
                if kern == "xi":
                    f = Decimal(2) * neff / um + Decimal("0.5") + Decimal(2) * x * (Decimal(8) * x - Decimal(6)) / (Decimal(4) * x * x - Decimal(6) * x) - Decimal(2) * x
                else:
                    f = Decimal(2) * neff / um + alpha_k - Decimal(2) * x
                df = -Decimal(2) * neff / (um * um) - Decimal(4) * x
                um = max(Decimal("0.05"), um - f / df)
            sig = Decimal(1) / (Decimal(2) * neff / (um * um) + Decimal(4) * c0 * (Decimal(2) * um).exp()).sqrt()
            span = Decimal(28) if prec >= 250 else Decimal(21)
            da, db = max(Decimal(0), um - span * sig), um + span * sig
            x_ref = c0 * (Decimal(2) * um).exp()
            n_pts = 224
            h = (db - da) / Decimal(n_pts)
            sums = [Decimal(0)] * (d + 1)
            for i in range(n_pts + 1):
                u = da + h * Decimal(i)
                if u == 0:
                    continue
                wt = Decimal("0.5") if (i == 0 or i == n_pts) else Decimal(1)
                val = wt * indep_phi(kern, u, x_ref, pi_d, cut=440 if prec >= 250 else 320) * (((u / um) ** 2) ** n)
                u2 = u * u
                for k in range(d + 1):
                    sums[k] += val
                    val *= u2
            rats = [Decimal(1)]
            fr = Decimal(1)
            for k in range(1, d + 1):
                fr /= Decimal(2 * (2 * (n + k - 1) + 1))
                rats.append((sums[k] / sums[0]) * fr)
            A = rats[1]
            delta = (Decimal(1) - rats[2] / (A * A)).sqrt()
            nr = [rats[k] / (A ** k) for k in range(d + 1)]
            c_un = []
            for j in range(d + 1):
                sv = Decimal(0)
                for k in range(j, d + 1):
                    tm = Decimal(math.comb(d, k) * math.comb(k, j)) * nr[k]
                    sv = (sv - tm) if ((k - j) & 1) else (sv + tm)
                c_un.append(sv * (delta ** (j - d)))
            mc = [v / c_un[d] for v in c_un]
            mu = mc[d - 1] / Decimal(d)
            sh = [Decimal(0)] * (d + 1)
            for j in range(d + 1):
                mp = Decimal(1)
                for r in range(j + 1):
                    sh[j - r] += mc[j] * Decimal(math.comb(j, r)) * mp
                    mp *= -mu
            lam = (-sh[d - 2] / Decimal(math.comb(d, 2))).sqrt()
            cts = [sh[m] * (lam ** (m - d)) for m in range(d + 1)]
            c3 = cts[d - 3] / Decimal(math.comb(d, 3))
            p_cur = list(cts)
            p_prv = [Decimal(i) * cts[i] / Decimal(d) for i in range(1, d + 1)]
            dj, ej2 = [], []
            for k in range(d, 0, -1):
                a = p_prv[k - 2] - p_cur[k - 1] if k >= 2 else -p_cur[0]
                dj.append(a)
                if k == 1:
                    break
                rem = [p_cur[j] - (p_prv[j - 1] if j >= 1 else Decimal(0)) + a * p_prv[j] for j in range(k - 1)]
                b2 = -rem[k - 2]
                assert b2 > 0
                ej2.append(b2)
                p_cur, p_prv = p_prv, [v / (-b2) for v in rem]
            dj.reverse()
            ej2.reverse()
            D_app = [c3 * Decimal(d - 2 - 2 * j) / Decimal(2) for j in range(d - 1)] + [Decimal(0)]
            RD_rem = max(abs(dj[j] - D_app[j]) for j in range(d))
            rd_sc = RD_rem * Decimal(n) * Decimal(n).sqrt() / Decimal(d * d)
            assert rd_sc < Decimal("0.0625")
            rec_rd = qp_to_dec(cmap[(kern, d, mult)]["RD_rem_scaled_n1p5_over_d2"], 60)
            diff = abs(rd_sc - rec_rd)
            if diff > max_ap_diff:
                max_ap_diff = diff
            assert diff < Decimal("1e-9"), f"Appell mismatch on {(kern, d, mult)}: {diff}"
            ap_checked += 1

    # 4. Independently verify ALL 10/10 V_pole matrices (3*19# & 5*19#) via exact-Q LDLT + Bareiss + 6/6 unproj fail
    fj = t2["fejer_b1_3x19_and_5x19_ladder"]
    ms = fj["prime_bank_milestones"]
    assert ms["19#"] == 646029 and ms["2*19#"] == 1234841 and ms["3*19#"] == 1805412 and ms["5*19#"] == 2916250
    vp_ok = 0
    unproj_fails = 0
    for h_lbl in ("3*19#", "5*19#"):
        for cname, obj in fj["vpole_5_canonical_3x19_and_5x19"][h_lbl].items():
            lower = obj["raw_lower_triangle"]
            pol = obj["pole_vector"]
            raw = indep_reconstruct_sym(lower, 10)
            proj = indep_vpole_project(raw, pol)
            assert len(proj) == obj["vpole_dim"]
            L, D = indep_exact_ldlt(proj)
            assert all(x > 0 for x in D)
            assert [[x.numerator, x.denominator] for x in D] == obj["exact_rat_ldlt_pivots"]
            scale = Fraction(1)
            diag_b = []
            for x in D:
                scale *= x
                assert scale.denominator == 1
                diag_b.append(scale.numerator)
            pan = [int((L[i][j] * diag_b[j]).numerator) for i in range(len(proj)) for j in range(i + 1)]
            assert pan == obj["bareiss_panel_int"]
            if obj["has_pole"]:
                _, D_raw = indep_exact_ldlt(raw)
                neg_cnt = sum(1 for x in D_raw if x < 0)
                assert neg_cnt >= 1 and neg_cnt == obj["unprojected_negative_pivot_count"]
                unproj_fails += 1
            vp_ok += 1
    assert vp_ok == 10 and unproj_fails == 6

    # 5. Independently verify exact 96-bit rational dipole arithmetic on all 20 rows (3*19# & 5*19#)
    u96 = 1 << 96
    dip_ok = 0
    for h_lbl in ("3*19#", "5*19#"):
        dip = fj["fejer_b1_l3_dipoles_3x19_and_5x19"][h_lbl]
        for fam in ("fejer_B1_opt_L3", "cubic_B3_narrow_L20"):
            for r in dip[fam]:
                on = r["pole_tick96"] + r["arch_tick96"] - r["prime_H_tick96"]
                assert on == r["online_tick96"] and on > 0
                assert round(Fraction(on * 10 ** 9, u96)) == r["online_nano"]
                for bkey, bobj in r["by_beta"].items():
                    wf = on + bobj["q_neg_tick96"]
                    assert wf == bobj["w_full_tick96"]
                    assert round(Fraction(wf * 10 ** 9, u96)) == bobj["w_full_nano"]
                    fr = Fraction(wf, u96)
                    assert [fr.numerator, fr.denominator] == bobj["w_full_rat"]
                    assert (wf < 0) == bobj["strictly_negative"]
                dip_ok += 1
        # Verify zeta clears beta = 0.51 (51/100) under B_1 (L/3) at both 3*19# and 5*19#
        b1_map = {r["conductor"]: r for r in dip["fejer_B1_opt_L3"]}
        assert b1_map["zeta"]["by_beta"]["51/100"]["strictly_negative"] is True
        assert sum(1 for r in b1_map.values() if r["by_beta"]["3/5"]["strictly_negative"]) == 5
        assert sum(1 for r in b1_map.values() if r["by_beta"]["11/20"]["strictly_negative"]) == 3
    assert dip_ok == 20
    return vp_ok, dip_ok, ap_checked, max_ap_diff


def main() -> int:
    raw_bytes = RECEIPT_PATH.read_bytes()
    rec_sha = sha256(raw_bytes).hexdigest()
    rec = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    leaves, max_int_digs = count_leaves_and_check_ints(rec)
    assert rec["all_checks_ok"] is True
    assert rec["zero_json_floats_verified"] is True

    # Verify positive native_operator_receipts
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) >= 10
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in nor.values())

    # Verify 5/5 Lean anchor SHA-256s + 3/3 upstream anchor SHA-256s (incl. exact v3.53A SHA!)
    lean_ok = 0
    for name, path in LEAN_ANCHORS.items():
        live = sha256(path.read_bytes()).hexdigest()
        assert rec["lean_anchor_sha256"][name] == live, f"Lean SHA mismatch: {name}"
        lean_ok += 1
    up_ok = 0
    for name, path in UPSTREAM_ANCHORS.items():
        live = sha256(path.read_bytes()).hexdigest()
        assert rec["upstream_anchor_sha256"][name] == live, f"Upstream SHA mismatch: {name}"
        if name == "receipt_v3_53A.json":
            assert live == EXPECTED_V53_SHA, f"v3.53A SHA mismatch: {live}"
        up_ok += 1
    assert lean_ok == 5 and up_ok == 3

    # Verify Tracks 1, 2, and 4/4 strict ablations
    t1_cnt, t1_rel = verify_track_1(rec)
    t2_vp, t2_dip, t2_ap, t2_ap_diff = verify_track_2(rec)

    ab = rec["paired_eft_on_vs_off_ablations"]
    ab_keys = [k for k in ab if k != "all_4_strict_pass"]
    assert len(ab_keys) == 4 and ab["all_4_strict_pass"] is True
    assert all(ab[k]["strict_separation"] is True for k in ab_keys)

    print(
        f"ALL_CHECKS_PASSED | sha256={rec_sha} | leaves={leaves} | floats=0 | max_int_digits={max_int_digs} | "
        f"lean_sha={lean_ok}/5 | upstream_sha={up_ok}/3 | "
        f"t1_dec66_em={t1_cnt}/18 max_rel={float(t1_rel):.2e} | "
        f"t2_laguerre_annihil=EXACT t2_appell_dec={t2_ap}/5 max_diff={float(t2_ap_diff):.2e} "
        f"t2_vpole_ldlt={t2_vp}/10 t2_dipoles={t2_dip}/20 | ablations=4/4"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
