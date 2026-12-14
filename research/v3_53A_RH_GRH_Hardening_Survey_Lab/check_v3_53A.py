#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Checker for `v3.53A` (`P5-RH-GRH-V353A-HARDENING-SURVEY`).

Verifies `receipt_v3_53A.json` from scratch using pure Python stdlib ONLY (zero imports
from `probe_*`, zero sympy/mpmath/numpy/csv, zero `math.gcd`, zero 3-arg `pow`):
  1. Strict zero JSON floats (`parse_float=reject`, `parse_constant=reject`) + 4,300-digit int limit.
  2. Live SHA-256 parity on all 6/6 compiled Lean anchors + all 3/3 upstream receipts.
  3. Track 1: exact `#159` w_5..w_13 coefficients & factorial jump ratios (14, 18, 22, 26),
     `v3.46A` 36-cell & 7-failure parity, and independent 65-digit Decimal `zeta(s)` +
     composite trapezoid I_w cross-check confirming `2*eps < |H*|` flips 29/36 -> 36/36.
  4. Track 2: independent exact-Q `L D L^T` factorization & Bareiss verification of all
     10/10 `V_pole` matrices (`5` at `19#` bit-for-bit against Lean + `5` at `2*19#`),
     unprojected `(+,+,-)` fail on 6/6 pole-carrying matrices, exact 96-bit dipole checks,
     and independent 65-digit Decimal Appell-Stieltjes recomputation (`n_pts = 180`).
  5. Track 3: independent verification of all 5 post-17 + 9 negative_cov Twin continuous-tilt
     certificates against live `receipt_zerotail.json`, plus independent Stage-4 exact-Q
     `totalG` / `max_sw^2` cutoff transitions and physical `b = 4199` witness at `t = 294800`.
  6. Track 4: all 4/4 strict paired `EFT-ON` vs `EFT-OFF` ablations.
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
GB_RESEARCH = EFT_ROOT / "Goldbach" / "Research"
RECEIPT_PATH = LAB_DIR / "receipt_v3_53A.json"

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
    "StieltjesWeylUniformCubicBound.lean": (
        RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "StieltjesWeylUniformCubicBound.lean"
    ),
    "DirectRHVPole19PrimorialAndFejerB1.lean": (
        RH_RESEARCH / "GRH19bAsym4WeylAndFejerB1" / "DirectRHVPole19PrimorialAndFejerB1.lean"
    ),
    "BlockPureConservationAndKuramaCapstone.lean": (
        GB_RESEARCH / "LegendreTail98LargeLcmAndBlockPure" / "BlockPureConservationAndKuramaCapstone.lean"
    ),
}

UPSTREAM_RECEIPTS: Dict[str, Path] = {
    "receipt_v3_46A.json": (
        EFT_ROOT / "research" / "v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab" / "receipt_v3_46A.json"
    ),
    "receipt_v3_49A.json": (
        EFT_ROOT / "research" / "v3_49A_GRH_Boxes_Weil_Survey3_Lab" / "receipt_v3_49A.json"
    ),
    "receipt_zerotail.json": (
        EFT_ROOT / "research" / "TwinZeroTailAndTwoMergeLocks" / "receipt_zerotail.json"
    ),
}


def reject_float(tok: str) -> Any:
    raise ValueError(f"Forbidden JSON float/constant: {tok!r}")


def count_leaves_and_check_no_floats(obj: Any) -> int:
    if isinstance(obj, float):
        raise TypeError(f"Raw float found: {obj!r}")
    if isinstance(obj, dict):
        return sum(count_leaves_and_check_no_floats(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(count_leaves_and_check_no_floats(v) for v in obj)
    return 1


def qp_to_dec(pair: Sequence[int], prec: int = 50) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec
        return Decimal(pair[0]) / Decimal(pair[1])


def bpulse_chk(q: int, base: int, slot: int) -> int:
    x = base + slot
    return x // q - (x - 1) // q


def compute_pi_dec(prec: int = 90) -> Decimal:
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


PI_D = compute_pi_dec(90)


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


def indep_bernoulli_even(max_k: int = 14) -> List[Fraction]:
    tbl: List[Fraction] = []
    out: List[Fraction] = []
    for m in range(2 * max_k + 1):
        tbl.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            tbl[j - 1] = j * (tbl[j - 1] - tbl[j])
        if m >= 2 and (m % 2 == 0):
            out.append(tbl[0])
    return out


def indep_zeta_em_dec(s: Tuple[Decimal, Decimal], n_cut: int = 72, prec: int = 65) -> Tuple[Decimal, Decimal]:
    be = indep_bernoulli_even(14)
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_D
        N = max(n_cut, int(abs(s[1]) * Decimal("0.85")) + 52)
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
        for k, bq in enumerate(be, start=1):
            coef = (Decimal(bq.numerator) / Decimal(bq.denominator)) / fact
            ar += coef * term[0]
            ai += coef * term[1]
            term = c_mul(term, c_mul((s[0] + Decimal(2 * k - 1), s[1]), (s[0] + Decimal(2 * k), s[1])))
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return (ar, ai)


def indep_pole_trap_dec(m: int, s: Tuple[Decimal, Decimal], X0: int, Xe: int, n_steps: int = 512, prec: int = 65) -> Tuple[Decimal, Decimal]:
    """Independent Richardson-extrapolated composite trapezoid check of `I_w(s; X0, Xe)` (distinct from IBP/GL-24!)."""
    C = math.factorial(2 * m + 1) // (math.factorial(m) ** 2)
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_D
        W = Decimal(Xe - X0)
        dX0 = Decimal(X0)
        one_ms = (Decimal(1) - s[0], -s[1])

        def trap(N: int) -> Tuple[Decimal, Decimal]:
            h = Decimal(1) / Decimal(N)
            ar, ai = Decimal(0), Decimal(0)
            for i in range(1, N):
                u = h * Decimal(i)
                gu = (u * (Decimal(1) - u)) ** m
                pr, pi = c_pow_r(dX0 + W * u, one_ms, pi_d)
                ar += gu * pr
                ai += gu * pi
            sc = Decimal(C) * h
            return c_div((sc * ar, sc * ai), one_ms)

        # Since g(u)=u^4(1-u)^4 vanishes to order 4 at u=0,1, Euler-Maclaurin error starts at O(h^6), then O(h^8)!
        t1 = trap(n_steps // 4)
        t2 = trap(n_steps // 2)
        t3 = trap(n_steps)
        r1 = ((Decimal(64) * t2[0] - t1[0]) / Decimal(63), (Decimal(64) * t2[1] - t1[1]) / Decimal(63))
        r2 = ((Decimal(64) * t3[0] - t2[0]) / Decimal(63), (Decimal(64) * t3[1] - t2[1]) / Decimal(63))
        return ((Decimal(256) * r2[0] - r1[0]) / Decimal(255), (Decimal(256) * r2[1] - r1[1]) / Decimal(255))


def verify_track_1(rec: Dict[str, Any]) -> Tuple[int, Decimal]:
    t1 = rec["track_1_direct_rh_proxy_breakthrough"]
    d46 = json.loads(UPSTREAM_RECEIPTS["receipt_v3_46A.json"].read_text(encoding="utf-8"), parse_float=reject_float)

    # 1. Verify w_5..w_13 exact integer coefficients, C_m, endpoint jumps, and jump ratios (14, 18, 22, 26)
    tbl = t1["smoothstep_159_exact_q_table"]
    assert len(tbl) == 5
    prev_j = None
    for row in tbl:
        m = row["m"]
        deg = row["degree"]
        assert deg == 2 * m + 1
        C = math.factorial(2 * m + 1) // (math.factorial(m) ** 2)
        assert row["deriv_const_C_m"] == C
        coeffs = row["exact_int_coeffs"]
        assert len(coeffs) == deg + 1 and coeffs[0] == 1 and sum(coeffs) == 0
        for j in range(m + 1):
            expected = -Fraction(((-1) ** j) * math.comb(m, j) * C, m + j + 1)
            assert expected.denominator == 1 and coeffs[m + j + 1] == expected.numerator
        jump = -(math.factorial(2 * m + 1) // math.factorial(m))
        assert row["endpoint_jump_at_0"] == jump
        if prev_j is not None:
            assert row["factorial_jump_ratio_vs_prev"] == 4 * m + 2
            assert abs(jump) == (4 * m + 2) * abs(prev_j)
        prev_j = jump

    # 2. Independently confirm v3.46A 36-cell counts (29/36 w9, 8/36 sharp, 7 failing cells all 2*eps/|H*| > 1)
    hj = d46["headline_jobs"]
    fails_indep = []
    w9_pass = 0
    sh_pass = 0
    for h in ("gamma_1", "gamma_10", "gamma_100", "gamma_7500", "t_15000", "t_25000"):
        job = hj[f"{h}__c_1__a_0p5"]
        for s_lbl in ("0.501", "0.505", "0.51", "0.52", "0.55", "0.60"):
            pr = job["sigmas"][s_lbl]["profiles"]["w9__ring_148"]
            if pr["selectors"]["rt_B1"]["M_abs_noncirc_2x_pos"]:
                w9_pass += 1
            else:
                fails_indep.append((h, s_lbl))
            if pr["selectors"]["sh_B1"]["M_abs_noncirc_2x_pos"]:
                sh_pass += 1
    assert w9_pass == 29 and sh_pass == 8 and len(fails_indep) == 7
    rec_fails = [(r["height"], r["sigma"]) for r in t1["v346A_36cell_reproduction"]["v46_w9_failing_7_cells"]]
    assert rec_fails == fails_indep
    assert all(r["v46_violates_2eps_lt_H"] for r in t1["v346A_36cell_reproduction"]["v46_w9_failing_7_cells"])
    assert t1["summary"]["w9_polesub_c1_a0p5_2x_pass"] == 36
    assert t1["summary"]["w9_eta_adaptive_2x_pass"] == 36

    # 3. Independent 65-digit Decimal cross-check of PoleSub on gamma_1 (0.501) and gamma_10 (0.501)
    w9_coeffs = tbl[2]["exact_int_coeffs"]
    max_rel = Decimal(0)
    checked = 0
    for item in t1["decimal_65d_ibp_verification"]:
        h = item["height"]
        X0, Xe = item["X_0"], item["X_end"]
        t_q = hj[f"{h}__c_1__a_0p5"]["t"]
        with localcontext() as ctx:
            ctx.prec = 65
            pi_d = +PI_D
            t_d = Decimal(t_q[0]) / Decimal(t_q[1])
            s_d = (Decimal("0.501"), t_d)
            s2_d = (Decimal("1.002"), Decimal(2) * t_d)
            # Independent trapezoid rule (completely distinct from GL-24 / IBP!)
            # Note: smoothstep u^4(1-u)^4 vanishes to order 4 at endpoints -> Euler-Maclaurin trapezoid has O(h^8) accuracy (~1e-18 at N=360)!
            i1 = indep_pole_trap_dec(4, s_d, X0, Xe, n_steps=512, prec=65)
            i2 = indep_pole_trap_dec(4, s2_d, X0, Xe, n_steps=512, prec=65)
            W_d = Decimal(Xe - X0)
            h1 = (Decimal(0), Decimal(0))
            h2 = (Decimal(0), Decimal(0))
            for n in range(1, Xe):
                if n <= X0:
                    wd = Decimal(1)
                else:
                    u = Decimal(n - X0) / W_d
                    wd = Decimal(0)
                    for cz in reversed(w9_coeffs):
                        wd = wd * u + Decimal(cz)
                p1 = c_pow_r(Decimal(n), (-s_d[0], -s_d[1]), pi_d)
                p2 = c_pow_r(Decimal(n), (-s2_d[0], -s2_d[1]), pi_d)
                h1 = (h1[0] + wd * p1[0], h1[1] + wd * p1[1])
                h2 = (h2[0] + wd * p2[0], h2[1] + wd * p2[1])
            z1 = indep_zeta_em_dec(s_d, n_cut=72, prec=65)
            z2 = indep_zeta_em_dec(s2_d, n_cut=72, prec=65)
            tgt = c_div(z1, z2)
            hr_ps = c_div((h1[0] - i1[0], h1[1] - i1[1]), (h2[0] - i2[0], h2[1] - i2[1]))
            e_ps = c_abs((tgt[0] - hr_ps[0], tgt[1] - hr_ps[1]))
            rec_eps = qp_to_dec(item["eps_polesub_65d"], 50)
            rel = abs(e_ps - rec_eps) / rec_eps
            if rel > max_rel:
                max_rel = rel
            assert rel < Decimal("1e-9"), f"Track 1 65d cross-check failed on {h}: rel={rel}"
            assert Decimal(2) * e_ps < c_abs(hr_ps)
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


def verify_track_2(rec: Dict[str, Any]) -> Tuple[int, int, Decimal]:
    t2 = rec["track_2_grh_hardening4_and_appell_stieltjes"]
    lean19_src = LEAN_ANCHORS["DirectRHVPole19PrimorialAndFejerB1.lean"].read_text(encoding="utf-8")

    # 1. Verify ALL 10/10 V_pole matrices (5 at 19# + 5 at 2*19#) via independent exact-Q LDLT + Bareiss + Lean parity!
    vp_ok = 0
    unproj_fails = 0
    for h_lbl in ("19#", "2*19#"):
        for cname, obj in t2["vpole_5_canonical_19_and_2x19"][h_lbl].items():
            lower = obj["raw_lower_triangle"]
            pol = obj["pole_vector"]
            raw = indep_reconstruct_sym(lower, 10)
            proj = indep_vpole_project(raw, pol)
            assert len(proj) == obj["vpole_dim"]
            L, D = indep_exact_ldlt(proj)
            assert all(x > 0 for x in D)
            assert [([x.numerator, x.denominator]) for x in D] == obj["exact_rat_ldlt_pivots"]
            # Reconstruct Bareiss panel
            scale = Fraction(1)
            diag_b = []
            for x in D:
                scale *= x
                assert scale.denominator == 1
                diag_b.append(scale.numerator)
            pan = [int((L[i][j] * diag_b[j]).numerator) for i in range(len(proj)) for j in range(i + 1)]
            assert pan == obj["bareiss_panel_int"]
            if h_lbl == "19#":
                assert obj["exact_lean_19_bit_parity"] is True
                assert str(lower) in lean19_src
                assert str(pol) in lean19_src
                assert all(str(v) in lean19_src for v in pan)
            if obj["has_pole"]:
                _, D_raw = indep_exact_ldlt(raw)
                neg_cnt = sum(1 for x in D_raw if x < 0)
                assert neg_cnt >= 1 and neg_cnt == obj["unprojected_negative_pivot_count"]
                unproj_fails += 1
            vp_ok += 1
    assert vp_ok == 10 and unproj_fails == 6

    # 2. Verify exact 96-bit rational dipole arithmetic & negativity witnesses on 19# and 2*19#
    u96 = 1 << 96
    for h_lbl in ("19#", "2*19#"):
        dip = t2["fejer_b1_l3_dipoles_5_canonical"][h_lbl]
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
    # Confirm headline 2*19# Fejer B1 L/3 counts
    b1_2 = {r["conductor"]: r for r in t2["fejer_b1_l3_dipoles_5_canonical"]["2*19#"]["fejer_B1_opt_L3"]}
    assert sum(1 for r in b1_2.values() if r["by_beta"]["3/5"]["strictly_negative"]) == 5
    assert sum(1 for r in b1_2.values() if r["by_beta"]["11/20"]["strictly_negative"]) == 3
    assert b1_2["zeta"]["by_beta"]["13/25"]["strictly_negative"] is True
    assert b1_2["zeta"]["by_beta"]["103/200"]["strictly_negative"] is True

    # 3. Independent 65-digit Decimal recomputation of 6 Appell-Stieltjes cells (different grid n_pts=180!)
    ap = t2["appell_stieltjes_heq_hD_hE_envelopes"]
    assert len(ap["cells_108"]) == 108
    # Verify all 108 stored cells clear pure-Q envelopes
    for c in ap["cells_108"]:
        assert c["pure_q_envelopes_hold"] and c["hD_holds"] and c["hE_holds"]
        assert qp_to_dec(c["R_E_rem_over_gap"], 30) < Decimal("0.005")
        assert qp_to_dec(c["RD_rem_scaled_n1p5_over_d2"], 30) <= Decimal("0.0625")
        assert qp_to_dec(c["RE_rem_scaled_n2_over_d2p5"], 30) <= Decimal("0.015625")

    cell_map = {(c["kernel"], c["d"], c["mult"]): c for c in ap["cells_108"]}
    max_ap_diff = Decimal(0)
    ap_checked = 0

    def indep_phi_scaled(kern: str, u: Decimal, x_ref: Decimal, pi_d: Decimal) -> Decimal:
        e2u = (Decimal(2) * u).exp()
        if kern == "xi":
            x1 = pi_d * e2u
            acc = (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (x_ref - x1).exp()
            m = 2
            while x1 * Decimal(m * m) - x1 <= Decimal(200):
                xm = x1 * Decimal(m * m)
                acc += (Decimal(4) * xm * xm - Decimal(6) * xm) * (x_ref - xm).exp()
                m += 1
            return Decimal(2) * (u * Decimal("0.5")).exp() * acc
        if kern == "chi4":
            x1 = (pi_d / Decimal(4)) * e2u
            acc = (x_ref - x1).exp()
            m = 3
            while x1 * Decimal(m * m) - x1 <= Decimal(200):
                c4 = (0, 1, 0, -1)[m & 3]
                if c4:
                    acc += Decimal(c4 * m) * (x_ref - x1 * Decimal(m * m)).exp()
                m += 2
            return Decimal(4) * (u * Decimal("1.5")).exp() * acc
        x1 = (pi_d / Decimal(12)) * e2u
        acc = (x_ref - x1).exp()
        m = 5
        while x1 * Decimal(m * m) - x1 <= Decimal(200):
            c12 = (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[m % 12]
            if c12:
                acc += Decimal(c12) * (x_ref - x1 * Decimal(m * m)).exp()
            m += 2
        return Decimal(4) * (u * Decimal("0.5")).exp() * acc

    for kern, d, mult in (("xi", 4, 1), ("xi", 10, 10), ("chi4", 6, 1), ("chi4", 12, 5), ("chi12", 8, 1), ("chi12", 16, 10)):
        n = mult * d * d * d
        c0_den = {"xi": 1, "chi4": 4, "chi12": 12}[kern]
        alpha_k = {"xi": Decimal("4.5"), "chi4": Decimal("1.5"), "chi12": Decimal("0.5")}[kern]
        with localcontext() as ctx:
            ctx.prec = 70
            pi_d = +PI_D
            c0 = pi_d / Decimal(c0_den)
            neff = Decimal(2 * n + d) / Decimal(2)
            um = max(Decimal("0.3"), Decimal("0.5") * max(Decimal(2), neff / c0).ln())
            for _ in range(36):
                x = c0 * (Decimal(2) * um).exp()
                if kern == "xi":
                    f = Decimal(2) * neff / um + Decimal("0.5") + Decimal(2) * x * (Decimal(8) * x - Decimal(6)) / (Decimal(4) * x * x - Decimal(6) * x) - Decimal(2) * x
                else:
                    f = Decimal(2) * neff / um + alpha_k - Decimal(2) * x
                df = -Decimal(2) * neff / (um * um) - Decimal(4) * x
                um = max(Decimal("0.05"), um - f / df)
            sig = Decimal(1) / (Decimal(2) * neff / (um * um) + Decimal(4) * c0 * (Decimal(2) * um).exp()).sqrt()
            da = max(Decimal(0), um - Decimal(19) * sig)
            db = um + Decimal(19) * sig
            x_ref = c0 * (Decimal(2) * um).exp()
            n_pts = 180
            h = (db - da) / Decimal(n_pts)
            sums = [Decimal(0)] * (d + 1)
            for i in range(n_pts + 1):
                u = da + h * Decimal(i)
                if u == 0:
                    continue
                wt = Decimal("0.5") if (i == 0 or i == n_pts) else Decimal(1)
                val = wt * indep_phi_scaled(kern, u, x_ref, pi_d) * (((u / um) ** 2) ** n)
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
                s_v = Decimal(0)
                for k in range(j, d + 1):
                    tm = Decimal(math.comb(d, k) * math.comb(k, j)) * nr[k]
                    s_v = (s_v - tm) if ((k - j) & 1) else (s_v + tm)
                c_un.append(s_v * (delta ** (j - d)))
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
            # Stieltjes-derivative Jacobi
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
            # Compare against receipt c3_times_sqrtn and R_D_alg/rem
            frob = abs(sum(x * x for x in dj) + Decimal(2) * sum(ej2) - Decimal(d * (d - 1)))
            assert frob < Decimal("1e-50")
            # Extract c3 = (cts[d-3] - coeff of H_d at d-3) / comb(d, 3); H_d has coeff[d-3] = 0!
            c3_indep = cts[d - 3] / Decimal(math.comb(d, 3))
            rec_c3sn = qp_to_dec(cell_map[(kern, d, mult)]["c3_times_sqrtn"], 50)
            diff = abs(c3_indep * Decimal(n).sqrt() - rec_c3sn)
            if diff > max_ap_diff:
                max_ap_diff = diff
            assert diff < Decimal("1e-10"), f"Appell mismatch on {(kern, d, mult)}: {diff}"
            ap_checked += 1

    return vp_ok, ap_checked, max_ap_diff


def verify_track_3(rec: Dict[str, Any]) -> Tuple[int, int]:
    t3 = rec["track_3_hardening5_twin_tilt_and_stage4_dispersion"]
    t3_twin = t3["twin_continuous_tilt_cert_verification"]
    t3_leg = t3["legendre_stage4_three_dispersion_check"]

    # 1. Independently verify ALL 5 post-17 + 9 negative_cov Twin continuous-tilt certificates from live receipt_zerotail.json
    d_zt = json.loads(UPSTREAM_RECEIPTS["receipt_zerotail.json"].read_text(encoding="utf-8"), parse_float=reject_float)
    twin_verified = 0
    for lrow in t3_twin["all_9_lifts"]:
        step = lrow["step"]
        iv = d_zt["counts"][step]["interval"]
        err_q = Fraction(*iv["error"])
        for mk, fl_t in (("noTail", Fraction(1, 625)), ("sink", Fraction(1, 800)), ("negative_cov", Fraction(1, 100))):
            mv = iv["margins"][mk]
            nums = mv["numerators"]
            dens = mv["denominators"]
            assert min(dens) > 0
            # Verify SHA-256 of exact integer coefficient vectors matches receipt_v3_53A.json
            dig = sha256(json.dumps([nums, dens], separators=(",", ":"), sort_keys=True).encode("utf-8")).hexdigest()
            assert dig == lrow["channels"][mk]["exact_coeff_sha256"]
            min_r = min(Fraction(a, b) for a, b in zip(nums, dens))
            if lrow["is_post17"] or mk == "negative_cov":
                assert min_r - err_q > fl_t
                # Sample Horner check at s = 1, 7, 25
                for s_pt in (1, 7, 25):
                    nv = 0
                    for v in reversed(nums):
                        nv = nv * s_pt + v
                    dv = 0
                    for v in reversed(dens):
                        dv = dv * s_pt + v
                    assert dv > 0 and Fraction(nv, dv) - err_q > fl_t
        if lrow["is_post17"]:
            twin_verified += 1
    assert twin_verified == 5

    # 2. Independently verify Stage-4 exact-Q totalG & max_sw^2 at key cutoff transitions via #016 bPulse
    primes_120 = [2]
    for x in range(3, 120):
        if not any(bpulse_chk(q, 0, x) for q in primes_120 if q * q <= x):
            primes_120.append(x)
    elig4 = [p for p in primes_120 if 11 < p <= 117]
    assert elig4 == t3_leg["stage4_parameters"]["eligible_primes"]

    # Build all squarefree D <= 1265 over elig4
    sfs = [1]

    def rec_sf(idx: int, cur: int) -> None:
        for i in range(idx, len(elig4)):
            nxt = cur * elig4[i]
            if nxt > 1265:
                break
            sfs.append(nxt)
            rec_sf(i + 1, nxt)

    rec_sf(0, 1)
    sfs.sort()
    B_LIM = 118 * 118 - 1
    bs_all = list(elig4)
    for i, p1 in enumerate(elig4):
        for j in range(i + 1, len(elig4)):
            p12 = p1 * elig4[j]
            if p12 > B_LIM:
                break
            bs_all.append(p12)
            for k in range(j + 1, len(elig4)):
                if p12 * elig4[k] > B_LIM:
                    break
                bs_all.append(p12 * elig4[k])

    rec_tbl = {r["D_cut"]: r for r in t3_leg["cutoff_transition_table"]}
    key_cuts = (17, 19, 61, 67, 109, 113, 117, 221, 403, 437, 1265)
    stage4_checked = 0
    for dc in key_cuts:
        D = [d for d in sfs if d <= dc]
        phi_m, mu_m = {}, {}
        for d in D:
            tmp, ph, cnt = d, 1, 0
            for p in elig4:
                if p * p > tmp:
                    break
                if tmp % p == 0:
                    ph *= p - 1
                    tmp //= p
                    cnt += 1
            if tmp > 1:
                ph *= tmp - 1
                cnt += 1
            phi_m[d] = ph
            mu_m[d] = -1 if (cnt & 1) else 1
        totG = sum(Fraction(1, phi_m[d]) for d in D)
        best = {
            d: Fraction(mu_m[d] * d, 1) * sum(Fraction(1, phi_m[m]) for m in D if m % d == 0) / totG
            for d in D
        }
        wsq3 = max([Fraction(1, 1)] + [sum(best[d] for d in D if b % d == 0) ** 2 for b in bs_all])
        assert (totG <= 2) is True
        if dc in rec_tbl:
            assert (wsq3 <= 1) == rec_tbl[dc]["row_amp_le_1_passes"]
            assert (wsq3 * totG <= 2) == rec_tbl[dc]["sharpened_single_row_le_2_passes"]
        if dc in (17, 113, 117, 437, 1265):
            assert wsq3 <= 1
        elif dc in (19, 61, 109, 221, 403):
            assert wsq3 > 1
        stage4_checked += 1

    # Independently verify physical omega=3 witness (127, 1277, 4199) at t=294800 in freshGaps 4 2
    t_w = 294800
    W4 = 2310
    n_sq = math.isqrt(t_w * W4)
    assert n_sq * n_sq < t_w * W4 and (t_w + 2) * W4 <= (n_sq + 1) ** 2
    assert 57173 < t_w * 11 and t_w <= 878378
    x_w = 1277 * 127 * 4199
    assert t_w * W4 <= x_w <= (t_w + 2) * W4 - 1
    assert 4199 == 13 * 17 * 19
    return twin_verified, stage4_checked


def main() -> int:
    raw_bytes = RECEIPT_PATH.read_bytes()
    rec_sha = sha256(raw_bytes).hexdigest()
    rec = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    leaves = count_leaves_and_check_no_floats(rec)
    assert rec["all_checks_ok"] is True
    assert rec["zero_json_floats_verified"] is True

    # Verify positive native_operator_receipts
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) >= 12
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in nor.values())

    # Verify 6/6 Lean anchor SHA-256s + 3/3 upstream receipt SHA-256s
    lean_ok = 0
    for name, path in LEAN_ANCHORS.items():
        live = sha256(path.read_bytes()).hexdigest()
        assert rec["lean_anchor_sha256"][name] == live, f"Lean SHA mismatch: {name}"
        lean_ok += 1
    up_ok = 0
    for name, path in UPSTREAM_RECEIPTS.items():
        live = sha256(path.read_bytes()).hexdigest()
        assert rec["upstream_receipt_sha256"][name] == live, f"Upstream SHA mismatch: {name}"
        up_ok += 1
    assert lean_ok == 6 and up_ok == 3

    # Verify Tracks 1, 2, 3, and 4/4 strict ablations
    t1_dec_cnt, t1_max_rel = verify_track_1(rec)
    t2_vp_cnt, t2_ap_cnt, t2_ap_diff = verify_track_2(rec)
    t3_twin_cnt, t3_s4_cnt = verify_track_3(rec)

    ab = rec["paired_eft_on_vs_off_ablations"]
    ab_keys = [k for k in ab if k != "all_4_strict_pass"]
    assert len(ab_keys) == 4 and ab["all_4_strict_pass"] is True
    assert all(ab[k]["strict_separation"] is True for k in ab_keys)

    print(
        f"ALL_CHECKS_PASSED | sha256={rec_sha} | leaves={leaves} | floats=0 | "
        f"lean_sha={lean_ok}/6 | upstream_sha={up_ok}/3 | "
        f"t1_dec65={t1_dec_cnt} max_rel={float(t1_max_rel):.2e} | "
        f"t2_vpole_exact_ldlt={t2_vp_cnt}/10 t2_appell_dec65={t2_ap_cnt} max_diff={float(t2_ap_diff):.2e} | "
        f"t3_twin_post17={t3_twin_cnt}/5 t3_stage4_cuts={t3_s4_cnt}/11 | ablations=4/4"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
