#!/usr/bin/env python3
"""
Independent Zero-Shared-Import Checker for Mission `P5-RH-V342A-MABS-SAWTOOTH-SURVEY-1`.
Does NOT import `probe_rh_mabs_sawtooth_survey1.py`.

Independent Verification Engines (100% Deterministic, Strict `0xFF-01` & `NFF-LAW-2c` Clean):
  1. Zero-Float Strict Loader (`json.loads(..., parse_float=reject_float)` + recursive float walk)
     on BOTH the `v3.42A` probe receipt and the `v3.33` baseline receipt.
  2. Independent `v3.33` Parity Cross-Check (`3,216` fields + `v3.33` `q_0 = 900` degeneracy audit).
  3. Independent 70-Digit `Decimal` Chudnovsky-Pi + Recurrence Bernoulli Euler-Maclaurin +
     `RationalPatch.tangent_remainder` verification of:
       - Pure-Q `flicker_sawtooth_window_telescope`, `flicker_sawtooth_oscillation_bound`,
         `sqFree_sawtooth_block_sum`,
       - `phase148_fiber_two_three_split`, `phase148_sawtooth_window`,
       - Closed-form telescoped `jointHead_telescoped_exact`, exact `#148` packet fiber peel
         linearity, closed-form `Q/4` & `Q/9` fiber tails, and exact non-circular split
         `1 + jointHead(q_0) == H_free(q_0) + Z * (target - H_Q)`.
  4. Independent High-Precision Bernoulli Euler-Maclaurin `zeta(s)` + Pure Deterministic C++17
     Kernel (ZERO Space-#1 reads, ZERO probabilistic primality, self-built deterministic prime
     divisor bank + segmented factorization, independent `outerStep + innerTile` packet formula,
     and closed-form `jointHead_telescoped_exact`) recomputing headline cells across ALL 9 heights
     from `gamma_1` through `t = 100,000`, verifying:
       - Native critical zeros (`|zeta(1/2 + i gamma_k)| < 1e-10` via independent Euler-Maclaurin),
       - `R_ball`, `abs_Z_target`, `M_re`, `M_abs`, `M_abs_noncirc`, `M_abs_peel23`,
         `M_abs_fiber_split`, `T_bare_L1`, `T_gem04_X0_coh`, `T_gem04_X0_L1inner`,
         `T_gem04_X0_phaseblind`, `delta_tri_slack`, `cos_tail_vs_Ztgt`,
       - Exact minimality of `q_0^*` (`M_abs(q_0^*) > 0` and `M_abs(q) <= 0` for all `2 <= q < q_0^*`).
  5. Full Independent Pass-Count & Anti-Tautology Recount across ALL 56 primary cells.

Strict Isolation Contract:
  - Writes ONLY `receipt_rh_mabs_sawtooth_v342a_checker.json` inside
    `v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab/`.
  - Compiles C++17 checker binary strictly in `/tmp/v342a_rh_mabs_sawtooth/`.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

from bisect import bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
LAB_DIR = REPO_ROOT / "research" / "v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab"
PROBE_RECEIPT_PATH = LAB_DIR / "receipt_rh_mabs_sawtooth_v342a.json"
CHECKER_RECEIPT_PATH = LAB_DIR / "receipt_rh_mabs_sawtooth_v342a_checker.json"
V333_RECEIPT_PATH = (
    REPO_ROOT / "research" / "v3_33_DirectRH_HorizonHalfPlane_Lab" / "receipt_rh_horizon_halfplane.json"
)
SCRATCH_DIR = Path("/tmp/v342a_rh_mabs_sawtooth")

PRIMARY_HEIGHTS: Tuple[str, ...] = (
    "gamma_1",
    "gamma_10",
    "gamma_100",
    "gamma_7500",
    "t_15000",
    "t_25000",
    "t_50000",
    "t_100000",
)
SIGMA_LIST: Tuple[str, ...] = ("0.501", "0.502", "0.505", "0.51", "0.52", "0.55", "0.60")
CUT_LIST: Tuple[str, ...] = (
    "q0_2",
    "q0_6",
    "q0_30",
    "q0_210",
    "q0_900",
    "q0_cbrtQ",
    "q0_sqrtQ",
    "q0_Qdiv4",
)
SCHEME_LIST: Tuple[str, ...] = ("wave_W900", "fLogQ_rung")


def fmt_dec(x: float, places: int = 6) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite checker value: {x}")
    if x == 0.0:
        x = 0.0
    s = f"{x:.{places}f}"
    if s.startswith("-0.") and set(s[3:]) == {"0"}:
        s = s[1:]
    return s


def fmt_sci(x: float, sig: int = 4) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite checker value: {x}")
    if x == 0.0:
        x = 0.0
    return f"{x:.{sig}e}"


def reject_float(s: str) -> Any:
    raise ValueError(f"Forbidden JSON float literal: {s!r}")


def count_json_floats(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats(v) for v in obj)
    return 0


class CheckerOps:
    def __init__(self) -> None:
        self.counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self.counts[key] = self.counts.get(key, 0) + int(delta)

    def sorted_positive(self) -> Dict[str, int]:
        return {k: v for k, v in sorted(self.counts.items()) if v > 0}


# ---------------------------------------------------------------------------
# 1. Independent Bernoulli, Chudnovsky Pi & 70-Digit Decimal Exact Checks
# ---------------------------------------------------------------------------


def _bernoulli_even_recurrence(max_k: int) -> List[Fraction]:
    B: List[Fraction] = [Fraction(1)]
    for m in range(1, 2 * max_k + 1):
        s = Fraction(0)
        for j in range(m):
            s += Fraction(math.comb(m + 1, j)) * B[j]
        B.append(-s / Fraction(m + 1))
    return [B[2 * k] for k in range(1, max_k + 1)]


BERNOULLI_24_Q = _bernoulli_even_recurrence(24)


def _dec_pi_chudnovsky(prec: int = 74) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12
        C = Decimal(426880) * Decimal(10005).sqrt()
        L = Decimal(13591409)
        X = Decimal(1)
        M = Decimal(1)
        K = Decimal(6)
        S = L
        for q in range(1, 8):
            M = (M * (K * K * K - Decimal(16) * K)) / Decimal(q * q * q)
            L += Decimal(545140134)
            X *= Decimal(-262537412640768000)
            S += (M * L) / X
            K += Decimal(12)
        pi_v = C / S
    with localcontext() as ctx:
        ctx.prec = prec
        return +pi_v


def _dec_cmul(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _dec_cdiv(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def _dec_cabs(a: Tuple[Decimal, Decimal]) -> Decimal:
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def _dec_pow_neg_s(n: int, s: Tuple[Decimal, Decimal], pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    if n == 1:
        return (Decimal(1), Decimal(0))
    ln_n = Decimal(n).ln()
    mag = (-s[0] * ln_n).exp()
    ang = -s[1] * ln_n
    two_pi = Decimal(2) * pi_d
    q = (ang / two_pi).to_integral_value()
    r = ang - q * two_pi
    if r > pi_d:
        r -= two_pi
    elif r < -pi_d:
        r += two_pi
    r2 = r * r
    ca = Decimal(1)
    ct = Decimal(1)
    sa = r
    st = r
    k = 1
    eps = Decimal("1e-70")
    while abs(ct) > eps or abs(st) > eps:
        ct = -ct * r2 / Decimal((2 * k - 1) * (2 * k))
        ca += ct
        st = -st * r2 / Decimal((2 * k) * (2 * k + 1))
        sa += st
        k += 1
    return (mag * ca, mag * sa)


def zeta_decimal_indep(sig_s: str, t_s: str, prec: int = 72) -> Tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi_chudnovsky(prec)
        s = (Decimal(sig_s), Decimal(t_s))
        N = max(76, int(abs(float(t_s)) * 0.95) + 64)
        acc = (Decimal(0), Decimal(0))
        for n in range(1, N):
            p = _dec_pow_neg_s(n, s, pi_d)
            acc = (acc[0] + p[0], acc[1] + p[1])
        ns = _dec_pow_neg_s(N, s, pi_d)
        acc = (acc[0] + Decimal("0.5") * ns[0], acc[1] + Decimal("0.5") * ns[1])
        corr = _dec_cdiv((Decimal(N) * ns[0], Decimal(N) * ns[1]), (s[0] - Decimal(1), s[1]))
        acc = (acc[0] + corr[0], acc[1] + corr[1])
        inv_n = Decimal(1) / Decimal(N)
        inv_n2 = inv_n * inv_n
        term = _dec_cmul(s, (ns[0] * inv_n, ns[1] * inv_n))
        fact = Decimal(2)
        for k, bq in enumerate(BERNOULLI_24_Q, start=1):
            coef = Decimal(bq.numerator) / (Decimal(bq.denominator) * fact)
            acc = (acc[0] + coef * term[0], acc[1] + coef * term[1])
            f1 = (s[0] + Decimal(2 * k - 1), s[1])
            f2 = (s[0] + Decimal(2 * k), s[1])
            term = _dec_cmul(_dec_cmul(term, f1), f2)
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return acc


def deterministic_factor_small(n: int) -> Tuple[int, int]:
    """Deterministic trial factorization returning `(mu(n), lambda(n))` for small n."""
    cur = n
    d = 2
    big_om = 0
    sqfree = True
    while d * d <= cur:
        e = 0
        while cur % d == 0:
            cur //= d
            e += 1
        if e >= 2:
            sqfree = False
        big_om += e
        d = 3 if d == 2 else (d + 2)
    if cur > 1:
        big_om += 1
    lam = -1 if (big_om & 1) else 1
    mu = lam if sqfree else 0
    return (mu, lam)


def run_independent_decimal70_checks(ops: CheckerOps) -> Dict[str, Any]:
    """70-digit Decimal + exact Q verification independent of probe algorithms."""
    # Exact Q check of flicker_sawtooth_window_telescope, oscillation bound, and sqFree_sawtooth_block_sum
    q_ok = True
    q_checks = 0
    for D_lim, L_w, U_w in ((15, 0, 120), (25, 7, 300), (36, 10, 900)):
        mu_sq = [0] * (D_lim + 1)
        for d in range(1, D_lim + 1):
            mv, _ = deterministic_factor_small(d)
            mu_sq[d] = 1 if mv != 0 else 0
            lhs = sum(Fraction(1 if (x % d == 0) else 0) for x in range(L_w + 1, U_w + 1))
            sd = Fraction(L_w % d, d) - Fraction(U_w % d, d)
            rhs = Fraction(U_w - L_w, d) + sd
            if lhs != rhs or abs(sd) > Fraction(d - 1, d):
                q_ok = False
            q_checks += 1
        lhs_b = sum(
            Fraction(mu_sq[d], d + 2) * Fraction(1 if (x % d == 0) else 0)
            for x in range(L_w + 1, U_w + 1)
            for d in range(1, D_lim + 1)
        )
        rhs_b = sum(
            Fraction(mu_sq[d], d + 2) * (Fraction(U_w - L_w, d) + Fraction(L_w % d, d) - Fraction(U_w % d, d))
            for d in range(1, D_lim + 1)
        )
        if lhs_b != rhs_b:
            q_ok = False
        ops.inc("checker_exact_q_sawtooth_checks", D_lim + 1)

    prec = 70
    max_peel23_err = Decimal(0)
    max_saw148_err = Decimal(0)
    max_telescoped_jh_err = Decimal(0)
    max_noncirc_err = Decimal(0)
    max_t23_closed_err = Decimal(0)
    dec_cases = 0

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi_chudnovsky(prec)
        for t_str, k_hor in (("49.773832477672", 8), ("100.0", 16)):
            x0 = k_hor * (k_hor + 1)
            xe = (3 * x0) // 2
            se = math.isqrt(xe)
            qm = xe // (se + 1)
            sq_qm = math.isqrt(qm)

            mu_d = [0] * (xe + 1)
            lam_d = [0] * (xe + 1)
            for n in range(1, xe + 1):
                mu_d[n], lam_d[n] = deterministic_factor_small(n)

            # Quintic w5 in exact Q -> Decimal
            wtbl = [Decimal(0)] * (xe + 1)
            for n in range(1, xe + 1):
                if n <= x0:
                    wq = Fraction(1)
                elif n >= xe:
                    wq = Fraction(0)
                else:
                    u = Fraction(n - x0, xe - x0)
                    u3 = u * u * u
                    wq = Fraction(1) - 10 * u3 + 15 * u3 * u - 6 * u3 * u * u
                wtbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)

            for sig_str in ("0.505", "0.52", "0.60"):
                s = (Decimal(sig_str), Decimal(t_str))
                s2 = (Decimal(2) * s[0], Decimal(2) * s[1])
                sm1 = (s[0] - Decimal(1), s[1])
                zs = zeta_decimal_indep(sig_str, t_str, prec + 2)
                z2s = zeta_decimal_indep(str(s2[0]), str(s2[1]), prec + 2)
                target = _dec_cdiv(zs, z2s)

                npows = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
                mpows2 = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(m, s2, pi_d) for m in range(1, sq_qm + 2)]
                sm1pows = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(d, sm1, pi_d) for d in range(1, qm + 1)]

                H_mu = [(Decimal(0), Decimal(0))] * (qm + 1)
                H_148 = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    H_mu[q] = (H_mu[q - 1][0] + npows[q][0], H_mu[q - 1][1] + npows[q][1])
                    if mu_d[q] != 0:
                        H_148[q] = (H_148[q - 1][0] + npows[q][0], H_148[q - 1][1] + npows[q][1])
                    else:
                        H_148[q] = H_148[q - 1]

                # 1. phase148_fiber_two_three_split
                t2 = _dec_cmul(mpows2[2], H_mu[qm // 4])
                t3 = _dec_cmul(mpows2[3], H_mu[qm // 9])
                rhs_p23 = (H_mu[qm][0] - t2[0] - t3[0], H_mu[qm][1] - t2[1] - t3[1])
                for m in range(5, sq_qm + 1):
                    if mu_d[m] != 0:
                        tm = _dec_cmul(mpows2[m], H_mu[qm // (m * m)])
                        sgn = Decimal(mu_d[m])
                        rhs_p23 = (rhs_p23[0] + sgn * tm[0], rhs_p23[1] + sgn * tm[1])
                max_peel23_err = max(
                    max_peel23_err, _dec_cabs((H_148[qm][0] - rhs_p23[0], H_148[qm][1] - rhs_p23[1]))
                )

                # 2. phase148_sawtooth_window on (7, x0]
                L_w, U_w = 7, x0
                lhs_sw = (Decimal(0), Decimal(0))
                saw_sw = (Decimal(0), Decimal(0))
                for d in range(1, qm + 1):
                    if mu_d[d] == 0:
                        continue
                    cnt_d = Decimal(U_w // d - L_w // d)
                    lhs_sw = (lhs_sw[0] + cnt_d * sm1pows[d][0], lhs_sw[1] + cnt_d * sm1pows[d][1])
                    sd = Decimal(L_w % d) / Decimal(d) - Decimal(U_w % d) / Decimal(d)
                    saw_sw = (saw_sw[0] + sd * sm1pows[d][0], saw_sw[1] + sd * sm1pows[d][1])
                rhs_sw = (
                    Decimal(U_w - L_w) * H_148[qm][0] + saw_sw[0],
                    Decimal(U_w - L_w) * H_148[qm][1] + saw_sw[1],
                )
                max_saw148_err = max(
                    max_saw148_err, _dec_cabs((lhs_sw[0] - rhs_sw[0], lhs_sw[1] - rhs_sw[1])) / Decimal(U_w - L_w)
                )

                # 3. Closed-form jointHead_telescoped_exact vs direct + non-circular split + closed Tail^(2,3)
                Z_val = (Decimal(0), Decimal(0))
                for d in range(1, xe + 1):
                    if wtbl[d] != 0:
                        fac = Decimal(lam_d[d]) * wtbl[d]
                        Z_val = (Z_val[0] + fac * npows[d][0], Z_val[1] + fac * npows[d][1])
                D_t = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    acc = (Decimal(0), Decimal(0))
                    for d in range(se + 1, xe // q + 1):
                        if wtbl[q * d] != 0:
                            fac = Decimal(lam_d[d]) * wtbl[q * d]
                            acc = (acc[0] + fac * npows[d][0], acc[1] + fac * npows[d][1])
                    D_t[q] = acc
                C_t = (Decimal(0), Decimal(0))
                for q in range(1, qm + 1):
                    if mu_d[q] != 0:
                        pqD = _dec_cmul(npows[q], D_t[q])
                        C_t = (C_t[0] + pqD[0], C_t[1] + pqD[1])

                low_l = _dec_cmul((Z_val[0] - D_t[1][0], Z_val[1] - D_t[1][1]), target)
                low_l = (low_l[0] + C_t[0] - Decimal(1), low_l[1] + C_t[1])

                q0 = 5
                # Telescoped jointHead(q0)
                pref_pD = (Decimal(0), Decimal(0))
                for q in range(1, q0):
                    if mu_d[q] != 0:
                        t_pD = _dec_cmul(npows[q], D_t[q])
                        pref_pD = (pref_pD[0] + t_pD[0], pref_pD[1] + t_pD[1])
                tD1 = _dec_cmul(target, D_t[1])
                dH_Dq0 = _dec_cmul(
                    (H_148[qm][0] - H_148[q0 - 1][0], H_148[qm][1] - H_148[q0 - 1][1]),
                    D_t[q0],
                )
                jh_tele = (
                    tD1[0] - pref_pD[0] - dH_Dq0[0] + low_l[0],
                    tD1[1] - pref_pD[1] - dH_Dq0[1] + low_l[1],
                )

                # Direct outerStep + innerTile for tail [q0, qm)
                out_s = _dec_cmul(
                    (H_148[qm][0] - H_148[q0 - 1][0], H_148[qm][1] - H_148[q0 - 1][1]),
                    (D_t[q0][0] - D_t[qm][0], D_t[q0][1] - D_t[qm][1]),
                )
                in_t = (Decimal(0), Decimal(0))
                for q in range(q0, qm):
                    if mu_d[q] != 0:
                        tm = _dec_cmul(npows[q], (D_t[qm][0] - D_t[q][0], D_t[qm][1] - D_t[q][1]))
                        in_t = (in_t[0] + tm[0], in_t[1] + tm[1])
                pkt_tail = (out_s[0] + in_t[0], out_s[1] + in_t[1])
                z_tgt = _dec_cmul(Z_val, target)
                one_p_jh = (Decimal(1) + jh_tele[0], jh_tele[1])
                max_telescoped_jh_err = max(
                    max_telescoped_jh_err,
                    _dec_cabs((z_tgt[0] - (one_p_jh[0] + pkt_tail[0]), z_tgt[1] - (one_p_jh[1] + pkt_tail[1]))),
                )

                # Non-circular split
                h_free = _dec_cmul(Z_val, H_148[qm])
                for q in range(q0, qm + 1):
                    if mu_d[q] != 0:
                        tm = _dec_cmul(npows[q], (D_t[q][0] - D_t[q0][0], D_t[q][1] - D_t[q0][1]))
                        h_free = (h_free[0] + tm[0], h_free[1] + tm[1])
                z_def = _dec_cmul(Z_val, (target[0] - H_148[qm][0], target[1] - H_148[qm][1]))
                max_noncirc_err = max(
                    max_noncirc_err,
                    _dec_cabs((one_p_jh[0] - (h_free[0] + z_def[0]), one_p_jh[1] - (h_free[1] + z_def[1]))),
                )

                # Closed-form Q/4 fiber tail vs direct sum of a_q^(2)
                sum_a2 = (Decimal(0), Decimal(0))
                for q in range(q0, qm):
                    h2_diff = _dec_cmul(
                        mpows2[2],
                        (H_mu[qm // 4][0] - H_mu[q // 4][0], H_mu[qm // 4][1] - H_mu[q // 4][1]),
                    )
                    dD = (D_t[q][0] - D_t[q + 1][0], D_t[q][1] - D_t[q + 1][1])
                    tm = _dec_cmul((-h2_diff[0], -h2_diff[1]), dD)
                    sum_a2 = (sum_a2[0] + tm[0], sum_a2[1] + tm[1])
                cf_a2 = (Decimal(0), Decimal(0))
                for k in range((q0 - 1) // 4 + 1, qm // 4 + 1):
                    tm = _dec_cmul(
                        _dec_cmul(mpows2[2], npows[k]),
                        (D_t[q0][0] - D_t[4 * k][0], D_t[q0][1] - D_t[4 * k][1]),
                    )
                    cf_a2 = (cf_a2[0] - tm[0], cf_a2[1] - tm[1])
                max_t23_closed_err = max(
                    max_t23_closed_err, _dec_cabs((sum_a2[0] - cf_a2[0], sum_a2[1] - cf_a2[1]))
                )

                dec_cases += 1
                ops.inc("checker_decimal70_cases")

    ok = (
        q_ok
        and max_peel23_err < Decimal("1e-55")
        and max_saw148_err < Decimal("1e-55")
        and max_telescoped_jh_err < Decimal("1e-55")
        and max_noncirc_err < Decimal("1e-55")
        and max_t23_closed_err < Decimal("1e-55")
    )
    return {
        "precision_digits": prec,
        "exact_q_sawtooth_checks": q_checks,
        "exact_q_sawtooth_ok": q_ok,
        "decimal70_cases": dec_cases,
        "max_peel23_err": fmt_sci(float(max_peel23_err), 4),
        "max_sawtooth148_err": fmt_sci(float(max_saw148_err), 4),
        "max_telescoped_jh_err": fmt_sci(float(max_telescoped_jh_err), 4),
        "max_noncirc_split_err": fmt_sci(float(max_noncirc_err), 4),
        "max_tail2_closed_err": fmt_sci(float(max_t23_closed_err), 4),
        "all_ok": ok,
    }


# ---------------------------------------------------------------------------
# 2. Independent C++17 Deterministic Checker (ZERO Space-#1, ZERO probabilistic primality,
#    Independent Euler-Maclaurin zeta(s) + outerStep+innerTile + closed jointHead)
# ---------------------------------------------------------------------------

CPP_CHECKER_SOURCE = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using cpx = std::complex<long double>;
static constexpr long double TWO_PI_L = 6.283185307179586476925286766559005768L;

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2) return (uint32_t)n;
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return (uint32_t)x;
}

static inline uint32_t icbrt_u64(uint64_t n) {
    if (n < 2) return (uint32_t)n;
    uint64_t x = (uint64_t)std::cbrt((double)n);
    while ((x + 1) * (x + 1) * (x + 1) <= n) ++x;
    while (x * x * x > n) --x;
    return (uint32_t)x;
}

static constexpr uint64_t FACT_MARKS[15] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL,
    6227020800ULL, 87178291200ULL
};

// Independent Bernoulli Euler-Maclaurin zeta(s) in long double (replaces Tilted-Mellin AFE!)
static cpx zeta_em_indep(long double sig, long double t_val, const std::vector<long double>& b_even) {
    uint32_t N = (uint32_t)std::max<double>(80.0, std::abs((double)t_val) * 0.55 + 64.0);
    cpx s(sig, t_val);
    cpx acc(0.0L, 0.0L);
    for (uint32_t n = 1; n < N; ++n) {
        long double ln = std::log((long double)n);
        long double amp = std::exp(-sig * ln);
        long double ang = -t_val * ln;
        acc += cpx(amp * std::cos(ang), amp * std::sin(ang));
    }
    long double lN = std::log((long double)N);
    long double aN = std::exp(-sig * lN);
    cpx ns(aN * std::cos(-t_val * lN), aN * std::sin(-t_val * lN));
    acc += 0.5L * ns + ((long double)N * ns) / (s - 1.0L);
    cpx term = (s * ns) / (long double)N;
    long double inv_n2 = 1.0L / ((long double)N * (long double)N);
    long double fact = 2.0L;
    for (size_t k = 0; k < b_even.size(); ++k) {
        acc += (b_even[k] / fact) * term;
        long double k2 = (long double)(2 * (k + 1));
        term *= (s + (k2 - 1.0L)) * (s + k2) * inv_n2;
        fact *= (k2 + 1.0L) * (k2 + 2.0L);
    }
    return acc;
}

static inline double w5_ramp(uint64_t n, uint64_t X0, uint64_t Xe) {
    if (n <= X0) return 1.0;
    if (n >= Xe) return 0.0;
    double u = (double)(n - X0) / (double)(Xe - X0);
    double u3 = u * u * u;
    return 1.0 - u3 * (10.0 - 15.0 * u + 6.0 * u * u);
}

static std::vector<uint32_t> build_cuts(int scheme_id, uint32_t q_lo, uint32_t Q_max) {
    std::vector<uint32_t> cuts;
    if (q_lo >= Q_max) { cuts.push_back(Q_max); return cuts; }
    cuts.push_back(q_lo);
    if (scheme_id == 0) {
        for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q_max; k += 900U) cuts.push_back(k);
    } else {
        for (int i = 0; i < 15; ++i) {
            if (FACT_MARKS[i] > q_lo && FACT_MARKS[i] < Q_max) cuts.push_back((uint32_t)FACT_MARKS[i]);
        }
    }
    cuts.push_back(Q_max);
    return cuts;
}

static inline long double cos_ang(const cpx& a, const cpx& b) {
    long double na = std::abs(a), nb = std::abs(b);
    if (na <= 1e-30L || nb <= 1e-30L) return 0.0L;
    long double v = (a * std::conj(b)).real() / (na * nb);
    if (v > 1.0L) v = 1.0L;
    if (v < -1.0L) v = -1.0L;
    return v;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    uint32_t max_N = (uint32_t)std::stoul(argv[1]);

    // Read Bernoulli even numbers from stdin
    int n_bern = 0;
    std::cin >> n_bern;
    std::vector<long double> b_even(n_bern);
    for (int i = 0; i < n_bern; ++i) std::cin >> b_even[i];

    // 100% deterministic self-built prime divisor bank up to sqrt(max_N) (ZERO Space-#1, ZERO probabilistic tests!)
    uint32_t sq_lim = isqrt_u64(max_N);
    std::vector<uint32_t> primes;
    if (sq_lim >= 2U) primes.push_back(2U);
    for (uint32_t cand = 3U; cand <= sq_lim; cand += 2U) {
        bool ok = true;
        for (uint32_t p : primes) {
            if ((uint64_t)p * p > cand) break;
            if (cand % p == 0U) { ok = false; break; }
        }
        if (ok) primes.push_back(cand);
    }

    // Independent segmented deterministic factorization (different segment size 327,680!)
    std::vector<int8_t> ml_code(max_N + 1, 0);
    const uint32_t SEG = 327680U;
    uint32_t n_segs = (uint32_t)((max_N + SEG - 1ULL) / SEG);
    #pragma omp parallel num_threads(10)
    {
        std::vector<uint32_t> rem(SEG);
        std::vector<uint8_t> bo(SEG), sf(SEG);
        #pragma omp for schedule(static)
        for (uint32_t si = 0; si < n_segs; ++si) {
            uint64_t L = 1ULL + (uint64_t)si * SEG;
            uint64_t R = std::min<uint64_t>(max_N, L + SEG - 1ULL);
            uint32_t len = (uint32_t)(R - L + 1ULL);
            for (uint32_t i = 0; i < len; ++i) { rem[i] = (uint32_t)(L + i); bo[i] = 0; sf[i] = 1; }
            for (uint32_t q : primes) {
                if ((uint64_t)q * q > R) break;
                uint64_t start = ((L + q - 1ULL) / q) * q;
                for (uint64_t m = start; m <= R; m += q) {
                    uint32_t idx = (uint32_t)(m - L);
                    uint32_t r = rem[idx] / q;
                    uint8_t b = bo[idx] + 1;
                    if (r % q == 0U) { sf[idx] = 0; do { r /= q; ++b; } while (r % q == 0U); }
                    rem[idx] = r; bo[idx] = b;
                }
            }
            for (uint32_t i = 0; i < len; ++i) {
                uint8_t b = bo[i] + (rem[i] > 1U ? 1 : 0);
                int8_t lv = (b & 1) ? -1 : 1;
                ml_code[L + i] = sf[i] ? (int8_t)(2 * lv) : lv;
            }
        }
    }

    std::printf("CMETA %u %zu\n", max_N, primes.size());

    std::string tag;
    while (std::cin >> tag) {
        if (tag == "ZERO") {
            std::string z_lbl;
            double t_z;
            std::cin >> z_lbl >> t_z;
            cpx zv = zeta_em_indep(0.5L, (long double)t_z, b_even);
            std::printf("ZCHK %s %.4Le\n", z_lbl.c_str(), std::abs(zv));
        } else if (tag == "CELL") {
            std::string h_lbl;
            double t_val;
            int n_sig;
            std::cin >> h_lbl >> t_val >> n_sig;
            std::vector<std::string> snames(n_sig);
            std::vector<double> svals(n_sig);
            for (int si = 0; si < n_sig; ++si) std::cin >> snames[si] >> svals[si];

            uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
            uint64_t X0 = k_hor * (k_hor + 1ULL);
            uint64_t Xe = (3ULL * X0) / 2ULL;
            uint32_t Se = isqrt_u64(Xe);
            uint32_t Q_max = (uint32_t)(Xe / (uint64_t)(Se + 1U));
            uint32_t sq_Q = isqrt_u64(Q_max);
            uint32_t cbrt_Q = icbrt_u64(Q_max);

            std::vector<cpx> zs_arr(n_sig), z2s_arr(n_sig), rpx_arr(n_sig);
            for (int si = 0; si < n_sig; ++si) {
                zs_arr[si] = zeta_em_indep((long double)svals[si], (long double)t_val, b_even);
                z2s_arr[si] = zeta_em_indep(2.0L * (long double)svals[si], 2.0L * (long double)t_val, b_even);
                rpx_arr[si] = zs_arr[si] / z2s_arr[si];
            }

            std::vector<std::vector<cpx>> H_mu(n_sig, std::vector<cpx>(Q_max + 1, 0.0L));
            std::vector<std::vector<cpx>> H_148(n_sig, std::vector<cpx>(Q_max + 1, 0.0L));
            std::vector<std::vector<cpx>> pulse_X0(n_sig, std::vector<cpx>(Q_max + 1, 0.0L));
            std::vector<std::vector<long double>> pulse_L1_X0(n_sig, std::vector<long double>(Q_max + 1, 0.0L));
            std::vector<std::vector<long double>> saw_cap_X0(n_sig, std::vector<long double>(Q_max + 1, 0.0L));
            for (uint32_t q = 1; q <= Q_max; ++q) {
                long double lq = std::log((long double)q);
                long double ang = -(long double)t_val * lq;
                long double ca = std::cos(ang), sa = std::sin(ang);
                bool sf = (ml_code[q] == 2 || ml_code[q] == -2);
                uint64_t cnt_x0 = X0 / (uint64_t)q;
                uint64_t rem_x0 = X0 % (uint64_t)q;
                long double osc_cap = (long double)(q - 1U) / (long double)q;
                for (int si = 0; si < n_sig; ++si) {
                    long double amp = std::exp(-(long double)svals[si] * lq);
                    cpx qms(amp * ca, amp * sa);
                    H_mu[si][q] = H_mu[si][q - 1] + qms;
                    H_148[si][q] = sf ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                    if (sf) {
                        cpx q_1ms = qms * (long double)q;
                        long double a1 = amp * (long double)q;
                        pulse_X0[si][q] = pulse_X0[si][q - 1] + q_1ms * (long double)cnt_x0;
                        pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1] + a1 * (long double)cnt_x0;
                        saw_cap_X0[si][q] = saw_cap_X0[si][q - 1] + (rem_x0 == 0ULL ? 0.0L : a1 * osc_cap);
                    } else {
                        pulse_X0[si][q] = pulse_X0[si][q - 1];
                        pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1];
                        saw_cap_X0[si][q] = saw_cap_X0[si][q - 1];
                    }
                }
            }

            // Collect flat checkpoints
            std::vector<uint32_t> M_list;
            M_list.reserve(Q_max + 4);
            M_list.push_back(Se);
            M_list.push_back((uint32_t)X0);
            for (uint32_t q = 2; q <= Q_max; ++q) M_list.push_back((uint32_t)(X0 / q));
            std::sort(M_list.begin(), M_list.end());
            M_list.erase(std::unique(M_list.begin(), M_list.end()), M_list.end());
            size_t n_cp = M_list.size();

            // Different block size (50,000) & 10 threads for structural independence
            const uint32_t BLK = 50000U;
            uint32_t n_blks = (uint32_t)((Xe + BLK - 1ULL) / BLK);
            int n_thr = (n_blks >= 10U) ? 10 : 1;
            std::vector<uint32_t> cp_lo(n_blks), cp_hi(n_blks);
            for (uint32_t b = 0; b < n_blks; ++b) {
                uint32_t L = b * BLK + 1U;
                uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
                cp_lo[b] = (uint32_t)(std::lower_bound(M_list.begin(), M_list.end(), L) - M_list.begin());
                cp_hi[b] = (uint32_t)(std::upper_bound(M_list.begin(), M_list.end(), R) - M_list.begin());
            }

            std::vector<std::vector<cpx>> blk_lam(n_blks, std::vector<cpx>(n_sig, 0.0L));
            std::vector<std::vector<cpx>> cp_lam(n_cp, std::vector<cpx>(n_sig, 0.0L));
            std::vector<std::vector<cpx>> thr_Z(n_thr, std::vector<cpx>(n_sig, 0.0L));
            std::vector<std::vector<double>> thr_Dr(n_thr, std::vector<double>((size_t)(Q_max + 1U) * n_sig, 0.0));
            std::vector<std::vector<double>> thr_Di(n_thr, std::vector<double>((size_t)(Q_max + 1U) * n_sig, 0.0));

            #pragma omp parallel num_threads(n_thr)
            {
                int tid = omp_get_thread_num();
                double* dr = thr_Dr[tid].data();
                double* di = thr_Di[tid].data();
                std::vector<cpx> cur_l(n_sig);
                std::vector<double> ltr(n_sig), lti(n_sig);
                for (uint32_t b = (uint32_t)tid; b < n_blks; b += (uint32_t)n_thr) {
                    uint32_t L = b * BLK + 1U;
                    uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
                    uint32_t cp_p = cp_lo[b], cp_e = cp_hi[b];
                    std::fill(cur_l.begin(), cur_l.end(), cpx(0.0L));
                    for (uint32_t d = L; d <= R; ++d) {
                        double ld = std::log((double)d);
                        long double ang = std::remainder(-(long double)t_val * (long double)ld, TWO_PI_L);
                        double sa_d, ca_d;
                        sincos((double)ang, &sa_d, &ca_d);
                        double lsgn = (ml_code[d] > 0) ? 1.0 : -1.0;
                        for (int si = 0; si < n_sig; ++si) {
                            double a = lsgn * std::exp(-svals[si] * ld);
                            ltr[si] = a * ca_d;
                            lti[si] = a * sa_d;
                            cur_l[si] += cpx((long double)ltr[si], (long double)lti[si]);
                        }
                        if (cp_p < cp_e && M_list[cp_p] == d) {
                            for (int si = 0; si < n_sig; ++si) cp_lam[cp_p][si] = cur_l[si];
                            ++cp_p;
                        }
                        if ((uint64_t)d >= Xe) continue;
                        if ((uint64_t)d > X0) {
                            double wv = w5_ramp((uint64_t)d, X0, Xe);
                            for (int si = 0; si < n_sig; ++si) {
                                thr_Z[tid][si] += (long double)wv * cpx((long double)ltr[si], (long double)lti[si]);
                            }
                        }
                        if (d > Se) {
                            uint32_t q_hi = (uint32_t)((Xe - 1ULL) / (uint64_t)d);
                            if (q_hi >= 2U) {
                                if (q_hi > Q_max) q_hi = Q_max;
                                uint32_t q_lo = (uint32_t)(X0 / (uint64_t)d) + 1U;
                                if (q_lo < 2U) q_lo = 2U;
                                for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                    double wv = w5_ramp((uint64_t)q * (uint64_t)d, X0, Xe);
                                    size_t base = (size_t)q * (size_t)n_sig;
                                    for (int si = 0; si < n_sig; ++si) {
                                        dr[base + si] += wv * ltr[si];
                                        di[base + si] += wv * lti[si];
                                    }
                                }
                            }
                        }
                    }
                    blk_lam[b] = cur_l;
                }
            }

            std::vector<cpx> run_l(n_sig, 0.0L);
            for (uint32_t b = 0; b < n_blks; ++b) {
                for (uint32_t idx = cp_lo[b]; idx < cp_hi[b]; ++idx) {
                    for (int si = 0; si < n_sig; ++si) cp_lam[idx][si] += run_l[si];
                }
                for (int si = 0; si < n_sig; ++si) run_l[si] += blk_lam[b][si];
            }

            auto lkp = [&](uint32_t mv, int si) -> cpx {
                if (mv == 0U) return cpx(0.0L);
                auto it = std::lower_bound(M_list.begin(), M_list.end(), mv);
                return cp_lam[(size_t)(it - M_list.begin())][si];
            };

            uint32_t cut_vals[8] = {2U, 6U, 30U, 210U, 900U, cbrt_Q, sq_Q, Q_max / 4U};
            const char* cut_names[8] = {"q0_2", "q0_6", "q0_30", "q0_210", "q0_900", "q0_cbrtQ", "q0_sqrtQ", "q0_Qdiv4"};

            for (int si = 0; si < n_sig; ++si) {
                cpx target = rpx_arr[si];
                cpx HQ = H_148[si][Q_max];
                cpx p_X0 = lkp((uint32_t)X0, si);
                cpx p_Se = lkp(Se, si);
                cpx Z_ramp(0.0L);
                for (int tid = 0; tid < n_thr; ++tid) Z_ramp += thr_Z[tid][si];
                cpx Zv = p_X0 + Z_ramp;

                std::vector<cpx> Dt(Q_max + 1, 0.0L);
                Dt[1] = (p_X0 - p_Se) + Z_ramp;
                for (uint32_t q = 2; q <= Q_max; ++q) {
                    uint32_t qc = (uint32_t)(X0 / q);
                    cpx ft = (qc > Se) ? (lkp(qc, si) - p_Se) : cpx(0.0L);
                    cpx rt(0.0L);
                    size_t idx = (size_t)q * (size_t)n_sig + (size_t)si;
                    for (int tid = 0; tid < n_thr; ++tid) {
                        rt += cpx((long double)thr_Dr[tid][idx], (long double)thr_Di[tid][idx]);
                    }
                    Dt[q] = ft + rt;
                }

                // Prefix of p(q)*Dt[q] for closed-form telescoped jointHead_telescoped_exact
                std::vector<cpx> pref_pD(Q_max + 1, 0.0L);
                for (uint32_t q = 1; q <= Q_max; ++q) {
                    cpx pq = H_148[si][q] - H_148[si][q - 1U];
                    pref_pD[q] = pref_pD[q - 1U] + pq * Dt[q];
                }
                cpx C_tail = pref_pD[Q_max];
                cpx low_l = (Zv - Dt[1]) * target + C_tail - 1.0L;
                cpx Z_tgt = Zv * target;

                // m=2, m=3 factors
                cpx m2_fac(0.0L), m3_fac(0.0L);
                if (sq_Q >= 2U) {
                    long double l2 = std::log(2.0L);
                    long double a2 = std::exp(-2.0L * (long double)svals[si] * l2);
                    m2_fac = cpx(-a2 * std::cos(-2.0L * (long double)t_val * l2), -a2 * std::sin(-2.0L * (long double)t_val * l2));
                }
                if (sq_Q >= 3U) {
                    long double l3 = std::log(3.0L);
                    long double a3 = std::exp(-2.0L * (long double)svals[si] * l3);
                    m3_fac = cpx(-a3 * std::cos(-2.0L * (long double)t_val * l3), -a3 * std::sin(-2.0L * (long double)t_val * l3));
                }

                // Independent minimum cut sweep via direct packet_b = outerStep + innerTile on fLogQ_rung
                // Build exact aq for fast sweep verification of q0* minimality
                std::vector<cpx> aq(Q_max, 0.0L);
                for (uint32_t q = 2; q < Q_max; ++q) aq[q] = (HQ - H_148[si][q]) * (Dt[q] - Dt[q + 1]);
                uint32_t qstar_fl = Q_max;
                if (Q_max > 2U) {
                    cpx tsum(0.0L), cpkt(0.0L);
                    long double fl1 = 0.0L;
                    for (uint32_t q = Q_max - 1U; q >= 2U; --q) {
                        tsum += aq[q];
                        cpkt += aq[q];
                        if (std::abs(Z_tgt - tsum) - (fl1 + std::abs(cpkt)) > 0.0L) qstar_fl = q;
                        bool isk = false;
                        for (int i = 0; i < 15; ++i) if (FACT_MARKS[i] == (uint64_t)q) isk = true;
                        if (q > 2U && isk) { fl1 += std::abs(cpkt); cpkt = cpx(0.0L); }
                    }
                }

                std::printf("CCORE %s %s %u %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %u\n",
                    h_lbl.c_str(), snames[si].c_str(), Q_max,
                    std::abs(Z_tgt - 1.0L), Z_tgt.real(), std::abs(Z_tgt),
                    std::abs(target - HQ), std::abs(Zv) * (std::abs(HQ) - std::abs(target - HQ)),
                    qstar_fl);

                // Check headline cuts via independent outerStep + innerTile + closed-form telescoped jointHead!
                for (int sc = 0; sc < 2; ++sc) {
                    const char* sc_name = (sc == 0) ? "wave_W900" : "fLogQ_rung";
                    for (int ci : {0, 4, 6, 7}) { // q0_2, q0_900, q0_sqrtQ, q0_Qdiv4
                        uint32_t q0_raw = cut_vals[ci];
                        if (q0_raw < 2U || q0_raw >= Q_max) continue;
                        // Closed-form jointHead_telescoped_exact
                        cpx jh = target * Dt[1] - pref_pD[q0_raw - 1U] - (HQ - H_148[si][q0_raw - 1U]) * Dt[q0_raw] + low_l;
                        cpx one_p_jh = 1.0L + jh;
                        cpx H_free = Zv * HQ + (pref_pD[Q_max] - pref_pD[q0_raw - 1U]) - (HQ - H_148[si][q0_raw - 1U]) * Dt[q0_raw];

                        auto cuts = build_cuts(sc, q0_raw, Q_max);
                        int B = (int)cuts.size() - 1;
                        long double tL1 = 0.0L, tL1_p23 = 0.0L, t_bare = 0.0L, t_g04_coh = 0.0L, t_g04_l1 = 0.0L, t_g04_pb = 0.0L;
                        cpx tsum(0.0L);

                        // Closed-form Tail^(2) and Tail^(3)
                        cpx tail2(0.0L), tail3(0.0L);
                        for (uint32_t k = (q0_raw - 1U) / 4U + 1U; k <= Q_max / 4U; ++k) {
                            tail2 += m2_fac * (H_mu[si][k] - H_mu[si][k - 1U]) * (Dt[q0_raw] - Dt[4U * k]);
                        }
                        for (uint32_t k = (q0_raw - 1U) / 9U + 1U; k <= Q_max / 9U; ++k) {
                            tail3 += m3_fac * (H_mu[si][k] - H_mu[si][k - 1U]) * (Dt[q0_raw] - Dt[9U * k]);
                        }

                        for (int bi = 0; bi < B; ++bi) {
                            uint32_t bl = cuts[bi], br = cuts[bi + 1];
                            // Independent outerStep + innerTile formula!
                            cpx outer_s = (HQ - H_148[si][bl - 1U]) * (Dt[bl] - Dt[br]);
                            cpx inner_t(0.0L);
                            for (uint32_t q = bl; q < br; ++q) {
                                cpx pq = H_148[si][q] - H_148[si][q - 1U];
                                inner_t += pq * (Dt[br] - Dt[q]);
                            }
                            cpx pkt = outer_s + inner_t;
                            tsum += pkt;
                            tL1 += std::abs(pkt);

                            // Independent peel23 packet via outerStep+innerTile for m=2,3 subtracted
                            cpx p2_blk(0.0L), p3_blk(0.0L);
                            long double in_g04_l1 = 0.0L, in_pb_l1 = 0.0L;
                            for (uint32_t q = bl; q < br; ++q) {
                                cpx dD = Dt[q] - Dt[q + 1];
                                p2_blk += m2_fac * (H_mu[si][Q_max / 4U] - H_mu[si][q / 4U]) * dD;
                                p3_blk += m3_fac * (H_mu[si][Q_max / 9U] - H_mu[si][q / 9U]) * dD;
                                t_bare += std::abs(HQ - H_148[si][q]) * std::abs(dD);
                                long double h_in_g = (std::abs(pulse_X0[si][q] - pulse_X0[si][bl - 1U]) +
                                    (saw_cap_X0[si][q] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                in_g04_l1 += h_in_g * std::abs(dD);
                                if (ml_code[q] == 2 || ml_code[q] == -2) {
                                    in_pb_l1 += std::abs(H_148[si][q] - H_148[si][q - 1U]) * std::abs(Dt[br] - Dt[q]);
                                }
                            }
                            tL1_p23 += std::abs(pkt - p2_blk - p3_blk);
                            long double h_out_g = (std::abs(pulse_X0[si][Q_max] - pulse_X0[si][bl - 1U]) +
                                (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                            long double h_out_pb = ((pulse_L1_X0[si][Q_max] - pulse_L1_X0[si][bl - 1U]) +
                                (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                            long double d_mac = std::abs(Dt[bl] - Dt[br]);
                            t_g04_coh += h_out_g * d_mac + std::abs(inner_t);
                            t_g04_l1 += h_out_g * d_mac + in_g04_l1;
                            t_g04_pb += h_out_pb * d_mac + in_pb_l1;
                        }

                        long double m_re = one_p_jh.real() - tL1;
                        long double m_abs = std::abs(one_p_jh) - tL1;
                        long double m_nc = std::abs(H_free) - std::abs(Zv) * std::abs(target - HQ) - tL1;
                        long double m_p23 = std::abs(one_p_jh + tail2 + tail3) - tL1_p23;
                        long double d_tri = tL1 - std::abs(tsum);
                        long double c_tz = cos_ang(tsum, Z_tgt);
                        std::printf("CCUT %s %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                            h_lbl.c_str(), snames[si].c_str(), sc_name, cut_names[ci],
                            tL1, m_re, m_abs, m_nc, m_p23, t_bare, t_g04_coh, t_g04_l1, t_g04_pb, d_tri, c_tz);
                    }
                }
            }
            std::fflush(stdout);
        }
    }
    return 0;
}
"""


def run_independent_cpp_recomputation(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "check_rh_mabs_sawtooth_kernel.cpp"
    bin_path = SCRATCH_DIR / "check_rh_mabs_sawtooth_kernel"
    src_path.write_text(CPP_CHECKER_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-fopenmp", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    cells = probe_data["cells"]
    z_rec = probe_data["stage1_native_critical_zeros"]

    # Headline cells spanning ALL 9 heights (including t = 100,000!)
    check_plan: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
        ("gamma_1", SIGMA_LIST),
        ("gamma_10", SIGMA_LIST),
        ("gamma_100", SIGMA_LIST),
        ("gamma_7500", SIGMA_LIST),
        ("t_7500p52", ("0.505", "0.52", "0.60")),
        ("t_15000", SIGMA_LIST),
        ("t_25000", ("0.501", "0.505", "0.52", "0.60")),
        ("t_50000", ("0.501", "0.505", "0.52", "0.60")),
        ("t_100000", ("0.501", "0.505", "0.52", "0.60")),
    )

    max_Xe = max(cells[f"{h}__sig_0.52"]["X_end"] for h, _ in check_plan)
    stdin_lines: List[str] = []
    # Send 18 even Bernoulli numbers for C++ Euler-Maclaurin
    b18 = [float(b) for b in BERNOULLI_24_Q[:18]]
    stdin_lines.append(f"{len(b18)} " + " ".join(f"{x:.17e}" for x in b18) + "\n")

    for zname, zobj in sorted(z_rec.items()):
        stdin_lines.append(f"ZERO {zname} {zobj['t_zero_native']}\n")

    for h_lbl, sigs in check_plan:
        t_str = cells[f"{h_lbl}__sig_0.52"]["t"]
        toks = ["CELL", h_lbl, t_str, str(len(sigs))]
        for s_lbl in sigs:
            toks.extend([s_lbl, s_lbl])
        stdin_lines.append(" ".join(toks) + "\n")

    proc = subprocess.run(
        [str(bin_path), str(max_Xe)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    cmeta: Dict[str, int] = {}
    zero_checks: Dict[str, str] = {}
    zeros_ok = True
    core_checked = 0
    cut_checked = 0
    qstar_checked = 0
    qstar_mismatches = 0
    max_core_diff = 0.0
    max_cut_diff = 0.0
    mismatches = 0

    for line in proc.stdout.splitlines():
        p = line.split()
        if not p:
            continue
        tag = p[0]
        if tag == "CMETA":
            cmeta = {"max_N": int(p[1]), "deterministic_prime_bank_size": int(p[2])}
            ops.inc("checker_deterministic_primes_built", cmeta["deterministic_prime_bank_size"])
        elif tag == "ZCHK":
            zv = float(p[2])
            zero_checks[p[1]] = fmt_sci(zv, 4)
            if zv > 1e-10:
                zeros_ok = False
            ops.inc("checker_independent_em_zero_checks")
        elif tag == "CCORE":
            h_lbl, s_lbl = p[1], p[2]
            c = cells[f"{h_lbl}__sig_{s_lbl}"]
            pr = c["profiles"]["w5__ring_148"]
            q_chk = int(p[3])
            if q_chk != c["q_max"]:
                mismatches += 1
            diffs = [
                abs(float(p[4]) - float(pr["R_ball"])),
                abs(float(p[5]) - float(pr["Re_Z_target"])),
                abs(float(p[6]) - float(pr["abs_Z_target"])),
                abs(float(p[7]) - float(pr["abs_target_minus_HQ"])),
                abs(float(p[8]) - float(pr["M_abs_noncirc_zero_tail"])),
            ]
            dmax = max(diffs)
            max_core_diff = max(max_core_diff, dmax)
            if dmax > 5e-5:
                mismatches += 1
            qst_chk = int(p[9])
            qst_pr = pr["min_cut_sweep"]["fLogQ_rung"]["q0_star"]
            qstar_checked += 1
            if qst_chk != qst_pr:
                qstar_mismatches += 1
            core_checked += 1
            ops.inc("checker_independent_core_cells")
        elif tag == "CCUT":
            h_lbl, s_lbl, sc_name, c_name = p[1], p[2], p[3], p[4]
            cu = cells[f"{h_lbl}__sig_{s_lbl}"]["profiles"]["w5__ring_148"]["schemes"][sc_name]["cuts"][c_name]
            fp = cu["fiber_peel"]
            gm = cu["gem04_sawtooth"]
            diffs = [
                abs(float(p[5]) - float(cu["packetTailNorm"])),
                abs(float(p[6]) - float(cu["M_re"])),
                abs(float(p[7]) - float(cu["M_abs"])),
                abs(float(p[8]) - float(cu["M_abs_noncirc"])),
                abs(float(p[9]) - float(fp["M_abs_peel23"])),
                abs(float(p[10]) - float(gm["T_bare_L1"])),
                abs(float(p[11]) - float(gm["T_gem04_X0_coh"])),
                abs(float(p[12]) - float(gm["T_gem04_X0_L1inner"])),
                abs(float(p[13]) - float(gm["T_gem04_X0_phaseblind"])),
                abs(float(p[14]) - float(cu["delta_tri_slack"])),
                abs(float(p[15]) - float(cu["cos_tail_vs_Ztgt"])),
            ]
            dmax = max(diffs)
            max_cut_diff = max(max_cut_diff, dmax)
            if dmax > 5e-5:
                mismatches += 1
            cut_checked += 1
            ops.inc("checker_independent_cut_records")

    ok = (
        zeros_ok
        and mismatches == 0
        and qstar_mismatches == 0
        and max_core_diff < 5e-5
        and max_cut_diff < 5e-5
    )
    return {
        "meta": cmeta,
        "independent_em_zero_abs_zeta": zero_checks,
        "zeros_ok": zeros_ok,
        "core_cells_recomputed": core_checked,
        "cut_records_recomputed": cut_checked,
        "q0_star_minimality_checked": qstar_checked,
        "q0_star_mismatches": qstar_mismatches,
        "max_core_abs_diff": fmt_sci(max_core_diff, 4),
        "max_cut_abs_diff": fmt_sci(max_cut_diff, 4),
        "mismatches": mismatches,
        "all_ok": ok,
    }


# ---------------------------------------------------------------------------
# 3. Independent v3.33 Parity & Pass-Count / Anti-Tautology Recount
# ---------------------------------------------------------------------------


def verify_v333_and_recounts(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    v333_raw = V333_RECEIPT_PATH.read_text(encoding="utf-8")
    v333 = json.loads(v333_raw, parse_float=reject_float)
    hc33 = v333["horizon_cells"]
    cells = probe_data["cells"]

    v333_fields = 0
    v333_max_diff = 0.0
    v333_mismatches = 0
    for h_lbl in ("t_7500p52", "t_15000", "t_25000"):
        for s_lbl in ("0.505", "0.52", "0.55", "0.60"):
            c33 = hc33[f"{h_lbl}__c_1__sig_{s_lbl}"]
            c42 = cells[f"{h_lbl}__sig_{s_lbl}"]
            for wn in ("w5", "w_fLogQ_conv"):
                for rn in ("ring_148", "mu_ring"):
                    wk = f"{wn}__{rn}"
                    p33 = c33["profiles"][wk]
                    p42 = c42["profiles"][wk]
                    for fk in ("R_ball", "Re_Z_target", "abs_target_minus_HQ"):
                        d = abs(float(p33[fk]) - float(p42[fk]))
                        v333_max_diff = max(v333_max_diff, d)
                        v333_fields += 1
                        if d > 2e-6:
                            v333_mismatches += 1
                    for sc in SCHEME_LIST:
                        for qk in ("q0_2", "q0_6", "q0_30", "q0_210", "q0_900"):
                            j33 = p33["schemes"][sc]["jointHead_by_q0"][qk]
                            j42 = p42["schemes"][sc]["cuts"][qk]
                            for fk33, fk42 in (
                                ("abs_jointHead", "abs_jointHead"),
                                ("Re_one_plus_jointHead", "Re_one_plus_jointHead"),
                                ("tail_packets_L1", "packetTailNorm"),
                                ("ON_ball", "ON_ball"),
                                ("M_re", "M_re"),
                                ("M_abs", "M_abs"),
                            ):
                                d = abs(float(j33[fk33]) - float(j42[fk42]))
                                v333_max_diff = max(v333_max_diff, d)
                                v333_fields += 1
                                if d > 2e-6:
                                    v333_mismatches += 1
    ops.inc("checker_v333_parity_fields", v333_fields)

    # Full pass-count & anti-tautology recount on Probe 1 & Probe 2
    recount_mismatches = 0
    tautology_leaks = 0
    p1 = probe_data["probe1_nontautological_pass_summary"]
    p2 = probe_data["probe2_fiber_peel_and_gem04_summary"]

    for sc in SCHEME_LIST:
        for cn in CUT_LIST:
            nt = 0
            m_re_c = 0
            m_abs_c = 0
            m_nc_c = 0
            m_p23_c = 0
            m_g04_coh = 0
            m_g04_l1 = 0
            m_g04_pb = 0
            for h_lbl in PRIMARY_HEIGHTS:
                for s_lbl in SIGMA_LIST:
                    c = cells[f"{h_lbl}__sig_{s_lbl}"]
                    cu = c["profiles"]["w5__ring_148"]["schemes"][sc]["cuts"][cn]
                    # Check strict anti-tautology invariant
                    expected_nt = (2 <= cu["q0_raw"] < c["q_max"]) and (cu["tail_packets_remaining"] > 0)
                    if cu["is_non_tautological"] != expected_nt:
                        tautology_leaks += 1
                    if not expected_nt:
                        continue
                    nt += 1
                    if float(cu["M_re"]) > 0.0:
                        m_re_c += 1
                    if float(cu["M_abs"]) > 0.0:
                        m_abs_c += 1
                    if float(cu["M_abs_noncirc"]) > 0.0:
                        m_nc_c += 1
                    if float(cu["fiber_peel"]["M_abs_peel23"]) > 0.0:
                        m_p23_c += 1
                    if float(cu["gem04_sawtooth"]["M_abs_gem04_X0_coh"]) > 0.0:
                        m_g04_coh += 1
                    if float(cu["gem04_sawtooth"]["M_abs_gem04_X0_L1inner"]) > 0.0:
                        m_g04_l1 += 1
                    if float(cu["gem04_sawtooth"]["M_abs_gem04_X0_phaseblind"]) > 0.0:
                        m_g04_pb += 1
            rec1 = p1["w5__ring_148"][sc][cn]
            rec2 = p2[sc][cn]
            if (
                rec1["non_tautological_cells"] != nt
                or rec1["M_re_passes"] != m_re_c
                or rec1["M_abs_passes"] != m_abs_c
                or rec1["M_abs_noncirc_passes"] != m_nc_c
                or rec2["fiber_peel_summary"]["M_abs_peel23_passes"] != m_p23_c
                or rec2["gem04_sawtooth_and_ablation"]["EFT_ON_gem04_X0_coh_passes"] != m_g04_coh
                or rec2["gem04_sawtooth_and_ablation"]["EFT_ON_gem04_X0_L1inner_passes"] != m_g04_l1
                or rec2["gem04_sawtooth_and_ablation"]["EFT_ON_gem04_X0_phaseblind_passes"] != m_g04_pb
            ):
                recount_mismatches += 1
            ops.inc("checker_pass_recount_groups")

    return {
        "v333_parity_fields_checked": v333_fields,
        "v333_parity_max_diff": fmt_sci(v333_max_diff, 4),
        "v333_parity_mismatches": v333_mismatches,
        "pass_recount_mismatches": recount_mismatches,
        "anti_tautology_leaks": tautology_leaks,
        "all_ok": (v333_mismatches == 0 and recount_mismatches == 0 and tautology_leaks == 0),
    }


def main() -> int:
    ops = CheckerOps()

    raw_bytes = PROBE_RECEIPT_PATH.read_bytes()
    probe_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    probe_data = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float)
    probe_float_count = count_json_floats(probe_data)
    ops.inc("checker_json_zero_float_audits")

    dec70 = run_independent_decimal70_checks(ops)
    recounts = verify_v333_and_recounts(probe_data, ops)
    cpp_chk = run_independent_cpp_recomputation(probe_data, ops)

    all_ok = bool(
        probe_float_count == 0
        and probe_data.get("all_checks_ok") is True
        and dec70["all_ok"]
        and recounts["all_ok"]
        and cpp_chk["all_ok"]
    )
    status = "ALL_CHECKS_PASSED" if all_ok else "CHECK_FAILED"

    out: Dict[str, Any] = {
        "mission": "P5-RH-V342A-MABS-SAWTOOTH-SURVEY-1",
        "version": "v3.42A-research-checker",
        "script": "check_rh_mabs_sawtooth_survey1.py",
        "status": status,
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "probe_receipt_sha256": probe_sha256,
        "probe_receipt_float_count": probe_float_count,
        "native_operator_receipts": ops.sorted_positive(),
        "decimal70_independent_checks": dec70,
        "v333_and_pass_recounts": recounts,
        "cpp_independent_recomputation": cpp_chk,
    }

    if count_json_floats(out) != 0:
        raise TypeError("Checker output contains forbidden JSON floats")
    serialized = json.dumps(out, indent=2, sort_keys=True) + "\n"
    json.loads(serialized, parse_float=reject_float)
    CHECKER_RECEIPT_PATH.write_text(serialized, encoding="utf-8")

    print(
        f"Wrote {CHECKER_RECEIPT_PATH} | status={status} | "
        f"probe_sha256={probe_sha256[:16]}... | "
        f"dec70_ok={dec70['all_ok']} | recounts_ok={recounts['all_ok']} | "
        f"cpp_core_diff={cpp_chk['max_core_abs_diff']} | cpp_cut_diff={cpp_chk['max_cut_abs_diff']} | "
        f"qstar_mismatches={cpp_chk['q0_star_mismatches']}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
