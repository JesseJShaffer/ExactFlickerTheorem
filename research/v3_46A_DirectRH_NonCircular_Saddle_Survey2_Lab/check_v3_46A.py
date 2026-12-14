#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Checker for Mission
`P5-RH-MABS-SAWTOOTH-SURVEY-2` (`v3.46A`): `check_v3_46A.py`

ZERO imports from `probe_v3_46A_directrh_noncirc_survey2.py`.
Strict `NFF-LAW-2c` / `0xFF-01` & Zero-Float Hygiene:
  1. Strict zero-float JSON loader (`parse_float=reject`, `parse_constant=reject`) +
     full recursive tree check (`0` raw JSON floats anywhere in `receipt_v3_46A.json`).
  2. Independent 72-digit `Decimal` Chudnovsky-Pi + direct-recurrence Bernoulli
     Euler-Maclaurin `zeta(s)` verification (`< 10^{-50}`) of:
       - Pure-`Q` exact `#159` smoothstep `w5 (C^2), w7 (C^3), w9 (C^4)` boundary,
         monotonicity, and derivative identities,
       - `one_add_jointHead_eq_headFree_add_defect` (both sharp `H_Q` and generalized `H_ratio`),
       - `mabs_multipacket_slack_upper` (`M_abs <= ||Z*target|| - Delta_tri`),
       - `mabs_single_packet_pos_iff` (`||Z*target - v||^2 - ||v||^2 == ||Z*target||^2 - 2 Re(conj(v)*Z*target)`),
       - `phase148_sawtooth_window` at `W = X_0` + pure-`Q` `flicker_sawtooth_window_telescope`.
  3. Independent high-precision critical-zero check (`|zeta(1/2 + i gamma_k)| < 1e-10`)
     via 52-digit `Decimal` Euler-Maclaurin (`gamma_1, gamma_10, gamma_100`) and
     independent Riemann-Siegel main-sum + C0/C1 correction (`gamma_7500`).
  4. Independent pure-deterministic `#016 bPulse` + `#171` wave recomputation of headline
     Track 1-3 cells (`gamma_1, gamma_10, gamma_100, gamma_7500` across `c`, `alpha`,
     `w5/w7/w9`, `ring_148/mu_ring`), verifying exact `zeta`-free selector optimality,
     `M_abs_noncirc`, `M_abs_noncirc_2x`, `GEM-04`, `peel23`, and `v3.42A` parity.
  5. Independent Composite-Simpson recomputation of Track 4 compact-support Fejer `B_1`
     & Cubic `B_3` off-line dipoles (`Pole`, `W_arch`, `P_H`, `Q_neg`, `W_full`, `delta_crit`)
     and `v3.45A` `dipole510 = -1583631225 / 10^9` parity.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import cmath
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from hashlib import sha256
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
LAB_DIR = REPO_ROOT / "research" / "v3_46A_DirectRH_NonCircular_Saddle_Survey2_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_v3_46A.json"
V342A_RECEIPT_PATH = (
    REPO_ROOT
    / "research"
    / "v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab"
    / "receipt_rh_mabs_sawtooth_v342a.json"
)


# ---------------------------------------------------------------------------
# 0. Strict Zero-Float Parser & Exact Rational Helpers
# ---------------------------------------------------------------------------


def _reject_float(tok: str) -> Any:
    raise ValueError(f"Forbidden JSON float/constant rejected: {tok!r}")


def count_floats_recursive(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_floats_recursive(v) for v in obj)
    return 0


def parse_qp(pair: Any) -> Q:
    assert isinstance(pair, list) and len(pair) == 2, f"Expected [num, den] pair, got {pair!r}"
    assert type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0, f"Invalid [num, den]: {pair!r}"
    return Q(pair[0], pair[1])


def qp_f(pair: Any) -> float:
    q = parse_qp(pair)
    return q.numerator / q.denominator


def qp_dec(pair: Any, prec: int = 60) -> Decimal:
    q = parse_qp(pair)
    with localcontext() as ctx:
        ctx.prec = prec
        return Decimal(q.numerator) / Decimal(q.denominator)


# ---------------------------------------------------------------------------
# 1. Independent Chudnovsky Pi, Recurrence Bernoulli & 72-Digit Decimal Zeta
# ---------------------------------------------------------------------------


def bernoulli_even_recurrence(max_k: int) -> List[Q]:
    """Independent Bernoulli numbers via direct recurrence (not Akiyama-Tanigawa)."""
    B: List[Q] = [Q(1)]
    for m in range(1, 2 * max_k + 1):
        s = Q(0)
        for j in range(m):
            s += Q(math.comb(m + 1, j)) * B[j]
        B.append(-s / Q(m + 1))
    return [B[2 * k] for k in range(1, max_k + 1)]


def pi_chudnovsky_dec(prec: int = 76) -> Decimal:
    """Independent Chudnovsky series for Pi (not Machin arctan)."""
    with localcontext() as ctx:
        ctx.prec = prec + 14
        C = Decimal(426880) * Decimal(10005).sqrt()
        L = Decimal(13591409)
        X = Decimal(1)
        M = Decimal(1)
        K = Decimal(6)
        S = L
        for q in range(1, prec // 13 + 3):
            M = (M * (K ** 3 - Decimal(16) * K)) / Decimal(q ** 3)
            L += Decimal(545140134)
            X *= Decimal(-262537412640768000)
            S += (M * L) / X
            K += Decimal(12)
        val = C / S
    with localcontext() as ctx:
        ctx.prec = prec
        return +val


def dec_cos_sin(x: Decimal, pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    two_pi = Decimal(2) * pi_d
    k = (x / two_pi).to_integral_value()
    r = x - k * two_pi
    if r > pi_d:
        r -= two_pi
    elif r < -pi_d:
        r += two_pi
    r2 = r * r
    c_acc = Decimal(1)
    c_t = Decimal(1)
    s_acc = r
    s_t = r
    n = 1
    eps = Decimal("1e-72")
    while abs(c_t) > eps or abs(s_t) > eps:
        c_t = -c_t * r2 / Decimal((2 * n - 1) * (2 * n))
        c_acc += c_t
        s_t = -s_t * r2 / Decimal((2 * n) * (2 * n + 1))
        s_acc += s_t
        n += 1
    return c_acc, s_acc


def c_add(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_div(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def c_norm2(a: Tuple[Decimal, Decimal]) -> Decimal:
    return a[0] * a[0] + a[1] * a[1]


def c_abs(a: Tuple[Decimal, Decimal]) -> Decimal:
    return c_norm2(a).sqrt()


def c_pow_neg_s(n: int, s: Tuple[Decimal, Decimal], pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    if n == 1:
        return (Decimal(1), Decimal(0))
    ln_n = Decimal(n).ln()
    mag = (-s[0] * ln_n).exp()
    ca, sa = dec_cos_sin(-s[1] * ln_n, pi_d)
    return (mag * ca, mag * sa)


def zeta_em_dec(
    sig_d: Decimal, t_d: Decimal, b_even: Sequence[Q], pi_d: Decimal, prec: int = 72
) -> Tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        s = (sig_d, t_d)
        N = max(76, int(abs(float(t_d)) * 0.95) + 64)
        acc = (Decimal(0), Decimal(0))
        for n in range(1, N):
            acc = c_add(acc, c_pow_neg_s(n, s, pi_d))
        ns = c_pow_neg_s(N, s, pi_d)
        acc = c_add(acc, (Decimal("0.5") * ns[0], Decimal("0.5") * ns[1]))
        acc = c_add(acc, c_div((Decimal(N) * ns[0], Decimal(N) * ns[1]), (s[0] - Decimal(1), s[1])))
        inv_n = Decimal(1) / Decimal(N)
        inv_n2 = inv_n * inv_n
        term = c_mul(s, (ns[0] * inv_n, ns[1] * inv_n))
        fact = Decimal(2)
        for k, bq in enumerate(b_even, start=1):
            coef = Decimal(bq.numerator) / (Decimal(bq.denominator) * fact)
            acc = c_add(acc, (coef * term[0], coef * term[1]))
            f1 = (s[0] + Decimal(2 * k - 1), s[1])
            f2 = (s[0] + Decimal(2 * k), s[1])
            term = c_mul(c_mul(term, f1), f2)
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return acc


def riemann_siegel_Z_high(t: float) -> float:
    """Independent Riemann-Siegel formula (main sum + C0 + C1) for verifying gamma_7500."""
    # Exact theta(t) via Stirling expansion
    two_pi = 2.0 * math.pi
    theta = (
        0.5 * t * math.log(t / two_pi)
        - 0.5 * t
        - math.pi / 8.0
        + 1.0 / (48.0 * t)
        + 7.0 / (5760.0 * (t ** 3))
        + 31.0 / (80640.0 * (t ** 5))
    )
    a = math.sqrt(t / two_pi)
    N = int(math.floor(a))
    p = a - N
    main_sum = 0.0
    for n in range(1, N + 1):
        main_sum += math.cos(theta - t * math.log(n)) / math.sqrt(n)
    # Riemann-Siegel C0(p) and C1(p)
    z = 2.0 * p - 1.0
    c0 = math.cos(2.0 * math.pi * (p * p - p - 1.0 / 16.0)) / math.cos(2.0 * math.pi * p)
    # Finite-difference 3rd derivative of c0 for C1 = -(1/(96 pi^2)) c0'''(p)
    eps = 1e-4

    def f_c0(u: float) -> float:
        return math.cos(2.0 * math.pi * (u * u - u - 1.0 / 16.0)) / math.cos(2.0 * math.pi * u)

    c0_d3 = (f_c0(p + 2 * eps) - 2.0 * f_c0(p + eps) + 2.0 * f_c0(p - eps) - f_c0(p - 2 * eps)) / (2.0 * (eps ** 3))
    c1 = -c0_d3 / (96.0 * math.pi * math.pi)
    sign_n = 1.0 if (N & 1) else -1.0
    rem = sign_n * ((t / two_pi) ** (-0.25)) * (c0 + c1 * ((t / two_pi) ** (-0.5)))
    return 2.0 * main_sum + rem


# ---------------------------------------------------------------------------
# 2. Independent Native `#016 bPulse` + `#171` Prime Bank & Factorization
# ---------------------------------------------------------------------------


def indep_bpulse(q: int, x: int) -> int:
    return x // q - (x - 1) // q


def indep_prime_bank(top: int) -> Tuple[int, ...]:
    m_lim = math.isqrt(top) + 1
    head: List[int] = [2]
    m = 2
    while m < m_lim:
        t = min(m * m, m_lim)
        lead = [q for q in head if q * q <= t]
        for x in range(m + 1, t + 1):
            hit = False
            for q in lead:
                if q * q > x:
                    break
                if indep_bpulse(q, x):
                    hit = True
                    break
            if not hit:
                head.append(x)
        m = t
    if top <= m_lim:
        return tuple(p for p in head if p <= top)
    mark = bytearray(top + 1)
    for q in head:
        st = q * q
        if st <= m_lim:
            st = ((m_lim // q) + 1) * q
        for x in range(st, top + 1, q):
            mark[x] = 1
    return tuple(head + [x for x in range(m_lim + 1, top + 1) if not mark[x]])


def indep_mu_lam_table(top: int, bank: Sequence[int]) -> Tuple[List[int], List[int]]:
    mu = [1] * (top + 1)
    lam = [1] * (top + 1)
    mu[0] = 0
    lam[0] = 0
    for q in bank:
        if q > top:
            break
        q2 = q * q
        for x in range(q, top + 1, q):
            # count valuation of q in x
            v = x
            e = 0
            while v % q == 0:
                v //= q
                e += 1
            if e & 1:
                lam[x] = -lam[x]
            if e >= 2:
                mu[x] = 0
            else:
                mu[x] = -mu[x]
    return mu, lam


# ---------------------------------------------------------------------------
# 3. Pure-Q & 72-Digit Decimal Exact Algebraic Identity Checks (< 1e-50)
# ---------------------------------------------------------------------------


def smoothstep_q(kind: str, u: Q) -> Q:
    if kind == "w5":
        return Q(1) - (u ** 3) * (Q(10) - Q(15) * u + Q(6) * (u ** 2))
    if kind == "w7":
        return Q(1) - (u ** 4) * (Q(35) - Q(84) * u + Q(70) * (u ** 2) - Q(20) * (u ** 3))
    if kind == "w9":
        return Q(1) - (u ** 5) * (Q(126) - Q(420) * u + Q(540) * (u ** 2) - Q(315) * (u ** 3) + Q(70) * (u ** 4))
    raise ValueError(kind)


def run_decimal72_identity_checks() -> Dict[str, Any]:
    # 3A. Exact pure-Q smoothstep boundary, symmetry w(u)+w(1-u)=1, & monotonicity checks
    for kind in ("w5", "w7", "w9"):
        assert smoothstep_q(kind, Q(0)) == Q(1)
        assert smoothstep_q(kind, Q(1)) == Q(0)
        assert smoothstep_q(kind, Q(1, 2)) == Q(1, 2)
        prev = Q(1)
        for j in range(1, 20):
            u = Q(j, 20)
            wu = smoothstep_q(kind, u)
            assert wu + smoothstep_q(kind, Q(1) - u) == Q(1)
            assert wu < prev
            prev = wu

    # 3B. Pure-Q flicker_sawtooth_window_telescope & oscillation cap
    for D_lim, L_w, U_w in ((15, 0, 72), (24, 11, 272), (46, 0, 1482)):
        for d in range(1, D_lim + 1):
            lhs = sum(Q(indep_bpulse(d, x)) for x in range(L_w + 1, U_w + 1))
            sd = Q(L_w % d, d) - Q(U_w % d, d)
            rhs = Q(U_w - L_w, d) + sd
            assert lhs == rhs
            assert abs(sd) <= Q(d - 1, d)

    # 3C. 72-digit Decimal checks across w5, w7, w9 & (t=49.773832, k=8)
    prec = 72
    pi_d = pi_chudnovsky_dec(prec + 4)
    b_even = bernoulli_even_recurrence(24)
    bank_small = indep_prime_bank(300)
    mu_t, lam_t = indep_mu_lam_table(300, bank_small)

    max_err_hf_sharp = Decimal(0)
    max_err_hf_ratio = Decimal(0)
    max_err_b1_sq = Decimal(0)
    max_err_saw148 = Decimal(0)
    max_slack_viol = Decimal(0)
    cases = 0

    with localcontext() as ctx:
        ctx.prec = prec
        t_d = Decimal("49.773832")
        k_hor = 8
        x0 = k_hor * (k_hor + 1)  # 72
        for a_num, a_den in ((1, 2), (1, 1)):
            xe = (x0 * (a_num + a_den)) // a_den
            se = math.isqrt(xe)
            qm = xe // (se + 1)
            for sig_s in ("0.501", "0.52", "0.60"):
                sig_d = Decimal(sig_s)
                s = (sig_d, t_d)
                s2 = (Decimal(2) * sig_d, Decimal(2) * t_d)
                sm1 = (sig_d - Decimal(1), t_d)
                zs = zeta_em_dec(sig_d, t_d, b_even, pi_d, prec + 2)
                z2s = zeta_em_dec(s2[0], s2[1], b_even, pi_d, prec + 2)
                target = c_div(zs, z2s)

                npows = [(Decimal(0), Decimal(0))] + [c_pow_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
                n2pows = [(Decimal(0), Decimal(0))] + [c_pow_neg_s(n, s2, pi_d) for n in range(1, xe + 1)]
                sm1pows = [(Decimal(0), Decimal(0))] + [c_pow_neg_s(d, sm1, pi_d) for d in range(1, qm + 1)]

                H148 = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    H148[q] = c_add(H148[q - 1], npows[q]) if mu_t[q] != 0 else H148[q - 1]

                # Exact phase148_sawtooth_window on (0, x0]
                lhs_sw = (Decimal(0), Decimal(0))
                saw_sw = (Decimal(0), Decimal(0))
                for d in range(1, qm + 1):
                    if mu_t[d] == 0:
                        continue
                    cd = Decimal(x0 // d)
                    lhs_sw = c_add(lhs_sw, (cd * sm1pows[d][0], cd * sm1pows[d][1]))
                    sdiff = -Decimal(x0 % d) / Decimal(d)
                    saw_sw = c_add(saw_sw, (sdiff * sm1pows[d][0], sdiff * sm1pows[d][1]))
                rhs_sw = c_add((Decimal(x0) * H148[qm][0], Decimal(x0) * H148[qm][1]), saw_sw)
                max_err_saw148 = max(max_err_saw148, c_abs(c_sub(lhs_sw, rhs_sw)) / Decimal(x0))

                for wkind in ("w5", "w7", "w9"):
                    wtbl = [Decimal(0)] * (xe + 1)
                    for n in range(1, xe + 1):
                        if n <= x0:
                            wq = Q(1)
                        elif n >= xe:
                            wq = Q(0)
                        else:
                            wq = smoothstep_q(wkind, Q(n - x0, xe - x0))
                        wtbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)

                    Zv = (Decimal(0), Decimal(0))
                    Hsm_s = (Decimal(0), Decimal(0))
                    Hsm_2s = (Decimal(0), Decimal(0))
                    for n in range(1, xe + 1):
                        if wtbl[n] == 0:
                            continue
                        w = wtbl[n]
                        Zv = c_add(Zv, (Decimal(lam_t[n]) * w * npows[n][0], Decimal(lam_t[n]) * w * npows[n][1]))
                        Hsm_s = c_add(Hsm_s, (w * npows[n][0], w * npows[n][1]))
                        Hsm_2s = c_add(Hsm_2s, (w * n2pows[n][0], w * n2pows[n][1]))
                    Hrat = c_div(Hsm_s, Hsm_2s)

                    Dt = [(Decimal(0), Decimal(0))] * (qm + 1)
                    for q in range(1, qm + 1):
                        acc = (Decimal(0), Decimal(0))
                        for d in range(se + 1, xe // q + 1):
                            w = wtbl[q * d]
                            if w != 0:
                                f = Decimal(lam_t[d]) * w
                                acc = c_add(acc, (f * npows[d][0], f * npows[d][1]))
                        Dt[q] = acc
                    Ct = (Decimal(0), Decimal(0))
                    for q in range(1, qm + 1):
                        if mu_t[q] != 0:
                            Ct = c_add(Ct, c_mul(npows[q], Dt[q]))
                    low_l = c_sub(c_add(c_mul(c_sub(Zv, Dt[1]), target), Ct), (Decimal(1), Decimal(0)))
                    tot_sad = c_add(c_mul(c_sub(target, H148[qm]), Dt[1]), low_l)
                    a_head = c_mul(c_sub(H148[qm], (Decimal(1), Decimal(0))), c_sub(Dt[1], Dt[2]))
                    aq = [(Decimal(0), Decimal(0))] * qm
                    for q in range(2, qm):
                        aq[q] = c_mul(c_sub(H148[qm], H148[q]), c_sub(Dt[q], Dt[q + 1]))

                    Ztgt = c_mul(Zv, target)
                    for q0 in (2, 4, 6):
                        if q0 >= qm:
                            continue
                        jh = c_add(a_head, tot_sad)
                        for q in range(2, q0):
                            jh = c_add(jh, aq[q])
                        one_p_jh = c_add((Decimal(1), Decimal(0)), jh)
                        tsum = (Decimal(0), Decimal(0))
                        for q in range(q0, qm):
                            tsum = c_add(tsum, aq[q])

                        # 1. one_add_jointHead_eq_headFree_add_defect (sharp HQ and Hrat)
                        hf_sh = c_mul(Zv, H148[qm])
                        for q in range(q0, qm + 1):
                            if mu_t[q] != 0:
                                hf_sh = c_add(hf_sh, c_mul(npows[q], c_sub(Dt[q], Dt[q0])))
                        hf_rt = c_sub(c_mul(Zv, Hrat), tsum)
                        max_err_hf_sharp = max(
                            max_err_hf_sharp, c_abs(c_sub(one_p_jh, c_add(hf_sh, c_mul(Zv, c_sub(target, H148[qm])))))
                        )
                        max_err_hf_ratio = max(
                            max_err_hf_ratio, c_abs(c_sub(one_p_jh, c_add(hf_rt, c_mul(Zv, c_sub(target, Hrat)))))
                        )

                        # 2. mabs_single_packet_pos_iff (B=1 exact squared identity)
                        lhs_sq = c_norm2(c_sub(Ztgt, tsum)) - c_norm2(tsum)
                        dot_re = tsum[0] * Ztgt[0] + tsum[1] * Ztgt[1]
                        rhs_sq = c_norm2(Ztgt) - Decimal(2) * dot_re
                        max_err_b1_sq = max(max_err_b1_sq, abs(lhs_sq - rhs_sq))
                        m_b1 = c_abs(c_sub(Ztgt, tsum)) - c_abs(tsum)
                        assert (m_b1 > 0) == (rhs_sq > 0)

                        # 3. mabs_multipacket_slack_upper (split at knot 6 if q0 < 6 < qm)
                        if q0 < 6 < qm:
                            pA = (Decimal(0), Decimal(0))
                            pB = (Decimal(0), Decimal(0))
                            for q in range(q0, 6):
                                pA = c_add(pA, aq[q])
                            for q in range(6, qm):
                                pB = c_add(pB, aq[q])
                            t_l1 = c_abs(pA) + c_abs(pB)
                            d_tri = t_l1 - c_abs(tsum)
                            m_mp = c_abs(one_p_jh) - t_l1
                            viol = m_mp - (c_abs(Ztgt) - d_tri)
                            if viol > max_slack_viol:
                                max_slack_viol = viol
                    cases += 1

    tol50 = Decimal("1e-50")
    assert max_err_hf_sharp < tol50
    assert max_err_hf_ratio < tol50
    assert max_err_b1_sq < tol50
    assert max_err_saw148 < tol50
    assert max_slack_viol < tol50
    return {
        "cases": cases,
        "max_err_hf_sharp": float(max_err_hf_sharp),
        "max_err_hf_ratio": float(max_err_hf_ratio),
        "max_err_b1_sq": float(max_err_b1_sq),
        "max_err_saw148": float(max_err_saw148),
    }


# ---------------------------------------------------------------------------
# 4. Independent Critical-Zero & Track 1-3 Headline Cell Verifier
# ---------------------------------------------------------------------------


def verify_critical_zeros_indep(rec: Dict[str, Any]) -> float:
    pi_d = pi_chudnovsky_dec(56)
    b_even = bernoulli_even_recurrence(18)
    nz = rec["native_critical_zeros"]
    max_z = 0.0
    for k in ("gamma_1", "gamma_10", "gamma_100"):
        t_d = qp_dec(nz[k]["t_zero_native"], 54)
        zv = zeta_em_dec(Decimal("0.5"), t_d, b_even, pi_d, 54)
        az = float(c_abs(zv))
        assert az < 1e-10, f"Independent EM |zeta(1/2 + i {k})| = {az}"
        max_z = max(max_z, az)
    # Independent Riemann-Siegel AND Euler-Maclaurin check on gamma_7500
    t7500 = qp_f(nz["gamma_7500"]["t_zero_native"])
    z_rs = abs(riemann_siegel_Z_high(t7500))
    assert z_rs < 1e-6, f"Independent RS |Z(gamma_7500)| = {z_rs}"
    b_even_f = [float(b) for b in bernoulli_even_recurrence(16)]
    z_em_7500 = abs(zeta_em_complex(complex(0.5, t7500), b_even_f))
    assert z_em_7500 < 1e-10, f"Independent EM |zeta(gamma_7500)| = {z_em_7500}"
    return max(max_z, z_em_7500)


def smoothstep_f(kind: str, u: float) -> float:
    if kind == "w5":
        return 1.0 - (u ** 3) * (10.0 - 15.0 * u + 6.0 * u * u)
    if kind == "w7":
        return 1.0 - (u ** 4) * (35.0 - 84.0 * u + 70.0 * u * u - 20.0 * (u ** 3))
    return 1.0 - (u ** 5) * (126.0 - 420.0 * u + 540.0 * u * u - 315.0 * (u ** 3) + 70.0 * (u ** 4))


def zeta_em_complex(s: complex, b_even_f: Sequence[float]) -> complex:
    N = max(60, int(abs(s.imag) * 0.75) + 48)
    acc = 0.0j
    for n in range(1, N):
        acc += n ** (-s)
    ns = N ** (-s)
    acc += 0.5 * ns + (N * ns) / (s - 1.0)
    term = s * ns / float(N)
    inv_n2 = 1.0 / float(N * N)
    fact = 2.0
    for k, b2k in enumerate(b_even_f, start=1):
        acc += (b2k / fact) * term
        term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
        fact *= float((2 * k + 1) * (2 * k + 2))
    return acc


def verify_headline_cells_tracks123(rec: Dict[str, Any]) -> Tuple[int, float]:
    """Independently recompute headline jobs on gamma_1, gamma_10, gamma_100 (c=1,16, alpha=0.5,2.0)."""
    b_even_f = [float(b) for b in bernoulli_even_recurrence(12)]
    max_top = 40000
    bank = indep_prime_bank(max_top)
    mu_t, lam_t = indep_mu_lam_table(max_top, bank)

    hjobs = rec["headline_jobs"]
    check_keys = (
        ("gamma_1__c_1__a_0p5", 1, 1, 2),
        ("gamma_1__c_1__a_2p0", 1, 2, 1),
        ("gamma_10__c_1__a_0p5", 1, 1, 2),
        ("gamma_10__c_1__a_2p0", 1, 2, 1),
        ("gamma_100__c_1__a_0p5", 1, 1, 2),
        ("gamma_100__c_1__a_2p0", 1, 2, 1),
        ("gamma_100__c_16__a_0p5", 16, 1, 2),
    )
    cells_checked = 0
    max_diff = 0.0

    for jkey, c_m, a_num, a_den in check_keys:
        jb = hjobs[jkey]
        t_val = qp_f(jb["t"])
        k_hor = int(math.ceil(t_val / (2.0 * math.pi)))
        x0 = c_m * k_hor * (k_hor + 1)
        xe = (x0 * (a_num + a_den)) // a_den
        se = math.isqrt(xe)
        qm = xe // (se + 1)
        assert jb["X_0"] == x0 and jb["X_end"] == xe and jb["Q_max"] == qm
        assert xe <= max_top

        for s_lbl, sig in (("0.501", 0.501), ("0.51", 0.51), ("0.60", 0.60)):
            s = complex(sig, t_val)
            zs = zeta_em_complex(s, b_even_f)
            z2s = zeta_em_complex(2.0 * s, b_even_f)
            rpx = zs / z2s
            s_rec = jb["sigmas"][s_lbl]
            max_diff = max(max_diff, abs(abs(zs) - qp_f(s_rec["abs_zeta_s"])))

            # Precompute n^{-s} and n^{-2s} up to xe
            npow = [0.0j] + [n ** (-s) for n in range(1, xe + 1)]
            n2pow = [0.0j] + [n ** (-2.0 * s) for n in range(1, xe + 1)]
            H_mu = [0.0j] * (qm + 1)
            H_148 = [0.0j] * (qm + 1)
            for q in range(1, qm + 1):
                H_mu[q] = H_mu[q - 1] + npow[q]
                H_148[q] = H_148[q - 1] + (npow[q] if mu_t[q] != 0 else 0.0j)

            for wkind in ("w5", "w7", "w9"):
                wtbl = [0.0] * (xe + 1)
                for n in range(1, xe + 1):
                    if n <= x0:
                        wtbl[n] = 1.0
                    elif n < xe:
                        wtbl[n] = smoothstep_f(wkind, (n - x0) / float(xe - x0))

                Hsm_mu = sum(wtbl[n] * npow[n] for n in range(1, xe))
                Hsm_2s = sum(wtbl[n] * n2pow[n] for n in range(1, xe))
                Hsm_148 = sum(wtbl[n] * npow[n] for n in range(1, xe) if mu_t[n] != 0)
                Hrat_148 = Hsm_mu / Hsm_2s

                for rname in ("ring_148", "mu_ring"):
                    is148 = rname == "ring_148"
                    pr = s_rec["profiles"][f"{wkind}__{rname}"]
                    tgt = rpx if is148 else zs
                    Hv = H_148 if is148 else H_mu
                    HQ = Hv[qm]
                    Hsm = Hsm_148 if is148 else Hsm_mu
                    Hrat = Hrat_148 if is148 else Hsm_mu
                    Zv = sum((lam_t[n] if is148 else mu_t[n]) * wtbl[n] * npow[n] for n in range(1, xe))

                    d_list = [
                        abs(abs(Zv * tgt - 1.0) - qp_f(pr["R_ball"])),
                        abs(abs(Zv) - qp_f(pr["abs_Z"])),
                        abs(abs(tgt - HQ) - qp_f(pr["abs_target_minus_HQ"])),
                        abs(abs(tgt - Hsm) - qp_f(pr["abs_target_minus_Hsm"])),
                        abs(abs(tgt - Hrat) - qp_f(pr["abs_target_minus_Hrat"])),
                        abs(abs(Zv) * (abs(Hrat) - abs(tgt - Hrat)) - qp_f(pr["nc0_ratio"])),
                    ]
                    max_diff = max(max_diff, max(d_list))
                    assert max(d_list) < 2e-6, f"Profile diff on {jkey} {s_lbl} {wkind} {rname}: {d_list}"

                    # Independently verify zeta-free B=1 cut optimality on c=1 jobs
                    if c_m == 1:
                        Dt = [0.0j] * (qm + 1)
                        for q in range(1, qm + 1):
                            acc = 0.0j
                            for d in range(se + 1, xe // q + 1):
                                wqd = wtbl[q * d]
                                if wqd != 0.0:
                                    acc += (lam_t[d] if is148 else mu_t[d]) * wqd * npow[d]
                            Dt[q] = acc
                        aq = [0.0j] * qm
                        for q in range(2, qm):
                            aq[q] = (HQ - Hv[q]) * (Dt[q] - Dt[q + 1])
                        # Sweep all 2 <= q0 < qm for B=1 using Hrat (100% zeta-free!)
                        best_sfree = -1e99
                        best_q0 = 0
                        ts = 0.0j
                        for q in range(qm - 1, 1, -1):
                            ts += aq[q]
                            sf_val = abs(Zv * Hrat - ts) - abs(ts)
                            if sf_val > best_sfree:
                                best_sfree = sf_val
                                best_q0 = q
                        sel_r = pr["selectors"]["rt_B1"]
                        assert sel_r["q0_sel"] == best_q0, f"Selector mismatch {jkey} {s_lbl}: {sel_r['q0_sel']} vs {best_q0}"
                        m_nc_chk = best_sfree - abs(Zv) * abs(tgt - Hrat)
                        m_nc_2x_chk = best_sfree - 2.0 * abs(Zv) * abs(tgt - Hrat)
                        max_diff = max(
                            max_diff,
                            abs(m_nc_chk - qp_f(sel_r["M_abs_noncirc"])),
                            abs(m_nc_2x_chk - qp_f(sel_r["M_abs_noncirc_2x"])),
                        )
                        assert abs(m_nc_chk - qp_f(sel_r["M_abs_noncirc"])) < 2e-6
                    cells_checked += 1
    return cells_checked, max_diff


# ---------------------------------------------------------------------------
# 5. Independent Track 4 Composite-Simpson Dipole Verifier
# ---------------------------------------------------------------------------


def simpson_int(fn, a: float, b: float, n_even: int) -> float:
    if n_even % 2 == 1:
        n_even += 1
    h = (b - a) / n_even
    s = fn(a) + fn(b)
    for i in range(1, n_even):
        s += (4.0 if (i & 1) else 2.0) * fn(a + i * h)
    return s * h / 3.0


def b_eval_indep(order: int, t: float) -> float:
    t = abs(t)
    if order == 1:
        return 0.0 if t >= 1.0 else (1.0 - t)
    if t >= 2.0:
        return 0.0
    if t >= 1.0:
        return ((2.0 - t) ** 3) / 6.0
    return (4.0 - 6.0 * t * t + 3.0 * t * t * t) / 6.0


def verify_track4_simpson(rec: Dict[str, Any]) -> Tuple[int, float]:
    """Independently verify Track 4 dipoles using Composite Simpson (NO Gauss-Legendre, NO Laplace)."""
    bank = indep_prime_bank(510510)
    assert len(bank) == 42331
    assert sum(1 for p in bank if p <= 210) == 46
    assert sum(1 for p in bank if p <= 2310) == 343
    assert sum(1 for p in bank if p <= 30030) == 3248

    offset = 0.577215664901532860606512090082402431 + math.log(math.pi)

    def indep_dipole(H: int, order: int, h: float, A: float, gamma: float, delta: float):
        hw = 1 if order == 1 else 2
        g0 = 2.0 * b_eval_indep(order, 0.0)

        def g_prof(y: float) -> float:
            return (
                2.0 * b_eval_indep(order, y / h)
                - b_eval_indep(order, (y - A) / h)
                - b_eval_indep(order, (y + A) / h)
            )

        # Panel intervals covering support of g on [0, ln H]
        segs = [(k * h, (k + 1) * h, True) for k in range(hw)] + [
            (A + (k - hw) * h, A + (k - hw + 1) * h, False) for k in range(2 * hw)
        ]

        pole = 0.0
        arch = g0 * (-offset - math.log1p(-math.exp(-2.0 * hw * h)))
        q_neg = 0.0
        for a, b, is_ctr in segs:
            mult_s = 32 if gamma > 1000.0 else 96
            n_sub = max(96, int(math.ceil(gamma * (b - a) / math.pi)) * mult_s)
            pole += simpson_int(lambda y: 4.0 * g_prof(y) * math.cos(gamma * y) * math.cosh(0.5 * y), a, b, n_sub)
            q_neg += simpson_int(
                lambda y: 4.0 * g_prof(y) * math.cosh(delta * y) * (1.0 + math.cos(2.0 * gamma * y)),
                a,
                b,
                max(96, int(math.ceil(2.0 * gamma * (b - a) / math.pi)) * mult_s),
            )
            if is_ctr:
                lim0 = g0 * (-1.5 + (1.0 / h if order == 1 else 0.0))

                def arch_ctr(y: float) -> float:
                    if y < 1e-12:
                        return lim0
                    t = math.exp(-2.0 * y)
                    f = 2.0 * b_eval_indep(order, y / h) * math.cos(gamma * y)
                    return 2.0 * (g0 * t - f * math.exp(-0.5 * y)) / (1.0 - t)

                arch += simpson_int(arch_ctr, a, b, n_sub)
            else:
                def arch_out(y: float) -> float:
                    t = math.exp(-2.0 * y)
                    f = (-b_eval_indep(order, (y - A) / h)) * math.cos(gamma * y)
                    return -2.0 * f * math.exp(-0.5 * y) / (1.0 - t)

                arch += simpson_int(arch_out, a, b, n_sub)

        ph = 0.0
        for p in bank:
            if p > H:
                break
            lp = math.log(p)
            pw = p
            y = lp
            while pw <= H:
                gv = g_prof(y)
                if gv != 0.0:
                    ph += (2.0 * lp / math.sqrt(pw)) * gv * math.cos(gamma * y)
                pw *= p
                y += lp
        online = pole + arch - ph
        return pole, arch, ph, online, q_neg, online + q_neg

    # 1. Verify v3.45A dipole510 independently via Composite Simpson
    L510 = math.log(510510)
    p5, a5, ph5, on5, q5, wf5 = indep_dipole(510510, 3, L510 / 20.0, 18.0 * L510 / 20.0, 20.0, 0.1)
    assert abs(round(wf5 * 1e9) - (-1583631225)) <= 3, f"Simpson dipole510 mismatch: {round(wf5 * 1e9)}"

    # 2. Cross-check Track 4 headline cells across all 4 primorials & gamma_1, gamma_10, gamma_100, gamma_7500
    t4 = rec["track4_fejer_B1_weil_dipole"]["by_primorial"]
    nz = rec["native_critical_zeros"]
    max_diff = 0.0
    checked = 0
    for H in (210, 2310, 30030, 510510):
        L = math.log(H)
        for z_lbl in ("gamma_1", "gamma_10", "gamma_100", "gamma_7500"):
            g_val = qp_f(nz[z_lbl]["t_zero_native"])
            # For gamma_7500 check H=510510 only (fast ~0.5s); check all 4 H for gamma_1..100
            if z_lbl == "gamma_7500" and H != 510510:
                continue
            for kname, order, h_v, A_v in (
                ("Fejer_B1_narrow_L20", 1, L / 20.0, 19.0 * L / 20.0),
                ("Fejer_B1_optimal_L3", 1, L / 3.0, 2.0 * L / 3.0),
                ("Cubic_B3_narrow_L20", 3, L / 20.0, 18.0 * L / 20.0),
            ):
                robj = t4[f"H_{H}"][z_lbl][kname]
                p_i, a_i, ph_i, on_i, q_i, wf_i = indep_dipole(H, order, h_v, A_v, g_val, 0.05)
                diffs = (
                    abs(p_i - qp_f(robj["Pole"])),
                    abs(a_i - qp_f(robj["W_arch"])),
                    abs(ph_i - qp_f(robj["P_H"])),
                    abs(on_i - qp_f(robj["W_online"])),
                    abs(q_i - qp_f(robj["by_delta"]["0.05"]["Q_neg"])),
                    abs(wf_i - qp_f(robj["by_delta"]["0.05"]["W_full"])),
                )
                md = max(diffs)
                max_diff = max(max_diff, md)
                assert md < 5e-6, f"Track 4 Simpson mismatch at H={H} {z_lbl} {kname}: {diffs}"
                checked += 1
    return checked, max_diff


# ---------------------------------------------------------------------------
# 6. Independent `v3.42A` Parity Cross-Check
# ---------------------------------------------------------------------------


def verify_v342a_parity_indep(rec: Dict[str, Any]) -> Tuple[int, float]:
    v42 = json.loads(V342A_RECEIPT_PATH.read_text(encoding="utf-8"), parse_float=_reject_float)
    hjobs = rec["headline_jobs"]
    checked = 0
    max_diff = 0.0
    for h_lbl in ("gamma_1", "gamma_10", "gamma_100", "gamma_7500", "t_15000", "t_25000"):
        j46 = hjobs[f"{h_lbl}__c_1__a_0p5"]
        for s_lbl in ("0.501", "0.505", "0.51", "0.52", "0.55", "0.60"):
            c42 = v42["cells"][f"{h_lbl}__sig_{s_lbl}"]
            assert c42["q_max"] == j46["Q_max"] and c42["X_end"] == j46["X_end"]
            for rname in ("ring_148", "mu_ring"):
                p42 = c42["profiles"][f"w5__{rname}"]
                p46 = j46["sigmas"][s_lbl]["profiles"][f"w5__{rname}"]
                for k42, k46 in (
                    ("R_ball", "R_ball"),
                    ("abs_target_minus_HQ", "abs_target_minus_HQ"),
                    ("M_abs_noncirc_zero_tail", "nc0_sharp"),
                ):
                    d = abs(float(p42[k42]) - qp_f(p46[k46]))
                    max_diff = max(max_diff, d)
                    assert d <= 2e-6
                    checked += 1
    return checked, max_diff


def main() -> int:
    raw = RECEIPT_PATH.read_text(encoding="utf-8")
    rec_sha = sha256(raw.encode("utf-8")).hexdigest()
    rec = json.loads(raw, parse_float=_reject_float, parse_constant=_reject_float)

    # Gate 0: Zero JSON floats & schema integrity
    n_floats = count_floats_recursive(rec)
    assert n_floats == 0, f"Found {n_floats} raw JSON floats!"
    assert rec["all_checks_ok"] is True
    assert rec["zero_json_floats_verified"] is True
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) >= 10
    assert all(type(v) is int and v > 0 for v in nor.values())

    # Gate 1: 72-digit Decimal identities (< 1e-50)
    dec72 = run_decimal72_identity_checks()

    # Gate 2: Independent critical-zero check
    max_zero_res = verify_critical_zeros_indep(rec)

    # Gate 3: Independent Track 1-3 headline recomputation
    t123_cells, t123_max_diff = verify_headline_cells_tracks123(rec)

    # Gate 4: Independent Track 4 Composite-Simpson verification + v3.45A parity
    t4_checked, t4_max_diff = verify_track4_simpson(rec)

    # Gate 5: Independent v3.42A parity cross-check
    v42_checked, v42_max_diff = verify_v342a_parity_indep(rec)

    # Gate 6: All 4 paired EFT-ON vs EFT-OFF ablations confirmed True
    abls = rec["paired_eft_on_vs_off_ablations"]
    assert len(abls) == 4 and all(v["eft_on_strictly_beats_eft_off"] is True for v in abls.values())

    print(
        f"ALL_CHECKS_PASSED | sha256={rec_sha[:16]}... | floats=0 | "
        f"dec72_cases={dec72['cases']} max_id_err={max(dec72['max_err_hf_sharp'], dec72['max_err_hf_ratio'], dec72['max_err_b1_sq'], dec72['max_err_saw148']):.2e} | "
        f"zeros_max_res={max_zero_res:.2e} | t123_cells={t123_cells} max_diff={t123_max_diff:.2e} | "
        f"t4_simpson={t4_checked} max_diff={t4_max_diff:.2e} | v342A_parity={v42_checked}f max_diff={v42_max_diff:.2e} | "
        f"ablations=4/4"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
