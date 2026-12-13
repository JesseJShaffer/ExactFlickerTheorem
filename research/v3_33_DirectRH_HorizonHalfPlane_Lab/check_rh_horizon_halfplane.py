#!/usr/bin/env python3
"""
Independent Checker for Mission `v3.33` Direct Original RH (`RH-SEAM-Z2Z1`) Horizon & Half-Plane Probe:
Does NOT import `probe_rh_horizon_halfplane.py`.

Independent Engines Used:
  1. Chudnovsky `pi` + recurrence Bernoulli numbers + `RationalPatch.tangent_remainder`
     (`k + 2s/(2w-1) - (a*s)^2/mix`) for 68-digit `Decimal` verification of:
       - `sqFree_harmonicPartial_mobius_shift` (`32` cases: `t in {14.134725, 100}` x `c in {1,2,4,9}` x `4` sigmas)
       - `complete_error`, closed-form telescoped `jointHead(2)`, exact half-plane identity
         `Re(Z*target) = Re(1 + jointHead(2)) + Re(packet_all)`, and `NORM_FULL` (`lowError = 0`)
         (`96` cases across `w5`/`w_fLogQ_conv` and `#148`/`mu`-ring).
  2. Independent Bernoulli Euler-Maclaurin `zeta(s)` across ALL 8 heights up to `t = 25,000`
     (completely replacing Tilted-Mellin AFE).
  3. Independent C++17 zero-array `mmap` Space-#1 + recursive Miller-Rabin classifier + direct
     `outerStep + innerTile` packet evaluation + closed-form telescoped `jointHead(q_0)`
     (`target*D_1 - sum_{q=1}^{q0-1} p(q)*D_q - (H_Q - H_{q0-1})*D_{q0} + lowError`) verifying:
       - ALL 32 `c = 1` Part 1 cells (`100%` of Part 1, including independent pass-count recount)
       - Headline Part 2 horizon trajectories (`c in {1, 2, 4, 9, 16}` at `t in {14.13, 100, 1000, 7500.52, 15000}`,
         `c in {1, 2, 4, 9}` at `t = 12500`, `c in {1, 2, 4}` at `t = 20000`, `c in {1, 4}` at `t = 25000`)
       - ALL 120/120 Part 3 Mobius `m^2`-shift fiber decomposition rows (`c in {1, 2, 4, 9, 16, 81}`).

Strict Hygiene:
  - Writes ONLY `receipt_rh_horizon_halfplane_checker.json` inside `v3_33_DirectRH_HorizonHalfPlane_Lab/`.
  - C++17 checker binary compiled strictly in `/tmp/v333_rh_horizon_halfplane/`.
  - `sys.dont_write_bytecode = True`, `sort_keys=True`, ZERO JSON floats, ZERO wall-clock timestamps.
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
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.ref.space_access import EFTSpace  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import isqrt_exact  # noqa: E402

LAB_DIR = REPO_ROOT / "research" / "v3_33_DirectRH_HorizonHalfPlane_Lab"
PROBE_RECEIPT_PATH = LAB_DIR / "receipt_rh_horizon_halfplane.json"
CHECKER_RECEIPT_PATH = LAB_DIR / "receipt_rh_horizon_halfplane_checker.json"
SCRATCH_DIR = Path("/tmp/v333_rh_horizon_halfplane")

CHECK_HEIGHT_SPECS: Tuple[Tuple[str, float, Tuple[int, ...]], ...] = (
    ("t_14p134725", 14.134725, (1, 2, 4, 9, 16)),
    ("t_100", 100.0, (1, 2, 4, 9, 16)),
    ("t_1000", 1000.0, (1, 2, 4, 9, 16)),
    ("t_7500p52", 7500.52, (1, 2, 4, 9, 16)),
    ("t_12500", 12500.0, (1, 2, 4, 9)),
    ("t_15000", 15000.0, (1, 2, 4, 9, 16)),
    ("t_20000", 20000.0, (1, 2, 4)),
    ("t_25000", 25000.0, (1, 4)),
)
SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.505", 0.505),
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
)
WEIGHT_NAMES: Tuple[str, ...] = ("w5", "w_fLogQ_conv")
RING_NAMES: Tuple[str, ...] = ("ring_148", "mu_ring")
FIBER_HEIGHTS: Tuple[str, ...] = ("t_1000", "t_12500", "t_15000", "t_20000", "t_25000")
FIBER_HORIZONS: Tuple[int, ...] = (1, 2, 4, 9, 16, 81)


def fmt_dec(x: float, places: int = 6) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite value: {x}")
    if x == 0.0:
        x = 0.0
    s = f"{x:.{places}f}"
    if s.startswith("-0.") and set(s[3:]) == {"0"}:
        s = s[1:]
    return s


def fmt_sci(x: float, sig: int = 4) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite value: {x}")
    if x == 0.0:
        x = 0.0
    return f"{x:.{sig}e}"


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
# 1. Independent Bernoulli, Chudnovsky Pi, Tangent-Remainder fLogQ & 68-Digit Decimal
# ---------------------------------------------------------------------------


def _bernoulli_even_indep(max_k: int) -> List[Fraction]:
    B: List[Fraction] = [Fraction(1)]
    for m in range(1, 2 * max_k + 1):
        s = Fraction(0)
        for j in range(m):
            s += Fraction(math.comb(m + 1, j)) * B[j]
        B.append(-s / Fraction(m + 1))
    return [B[2 * k] for k in range(1, max_k + 1)]


BERNOULLI_24_Q = _bernoulli_even_indep(24)
BERNOULLI_16_F = [float(b) for b in BERNOULLI_24_Q[:16]]


def zeta_em_complex(s: complex, ops: CheckerOps) -> complex:
    ops.inc("checker_bernoulli_em_zeta_evals")
    N = max(56, int(abs(s.imag) * 0.45) + 48)
    acc = 0.0j
    for n in range(1, N):
        acc += n ** (-s)
    ns = N ** (-s)
    acc += 0.5 * ns + (N * ns) / (s - 1.0)
    term = s * ns / float(N)
    inv_n2 = 1.0 / float(N * N)
    fact = 2.0
    for k, b2k in enumerate(BERNOULLI_16_F, start=1):
        acc += (b2k / fact) * term
        term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
        fact *= float((2 * k + 1) * (2 * k + 2))
    return acc


def _dec_pi_chudnovsky(prec: int = 72) -> Decimal:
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
    eps = Decimal("1e-68")
    while abs(ct) > eps or abs(st) > eps:
        ct = -ct * r2 / Decimal((2 * k - 1) * (2 * k))
        ca += ct
        st = -st * r2 / Decimal((2 * k) * (2 * k + 1))
        sa += st
        k += 1
    return (mag * ca, mag * sa)


def zeta_decimal_indep(sig_s: str, t_s: str, prec: int = 70) -> Tuple[Decimal, Decimal]:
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


def build_rulers_space1(size: int, ops: CheckerOps) -> Dict[str, List[int]]:
    sp = EFTSpace()
    facts = [1]
    for k in range(1, size + 1):
        facts.append(facts[-1] * k)
    primes: List[int] = []
    n = 2
    while len(primes) < size:
        if sp.cardinal(n).is_prime:
            primes.append(n)
        n += 1
    ops.inc("checker_space1_prime_reads", n - 2)
    wheels = [1]
    for p in primes:
        wheels.append(wheels[-1] * p)
    return {"fLogQ": facts, "pLogQ": wheels}


def curve_tangent_remainder_q(marks: Sequence[int], x: Fraction, ops: CheckerOps) -> Fraction:
    k = bisect_right(marks, x.numerator // x.denominator) - 1
    w = Fraction(marks[k + 1] - marks[k])
    v = Fraction(marks[k + 2] - marks[k + 1])
    s = x - Fraction(marks[k])
    a = Fraction(1, int(w) * (2 * int(w) - 1))
    b = Fraction(2 * int(v) - 2 * int(w) - 1, int(w) * (2 * int(v) - 1))
    mix = a * s + b * (w - s)
    ops.inc("checker_tangent_remainder_evals")
    return Fraction(k) + Fraction(2, 2 * int(w) - 1) * s - (a * s * a * s) / mix


def check_decimal68_independent(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    sp = EFTSpace()
    rulers = build_rulers_space1(14, ops)
    p_dec = probe_data["decimal66_exact_identities"]["cases"]
    prec = 68
    max_shift_err = Decimal(0)
    max_ce_err = Decimal(0)
    max_hp_err = Decimal(0)
    max_nf_err = Decimal(0)
    max_probe_diff = 0.0
    shift_checked = 0
    ce_checked = 0

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi_chudnovsky(prec)
        spec_list = (
            ("t_14p134725", "14.134725", 3, (1, 2, 4, 9), (1, 2, 4, 9)),
            ("t_100", "100.0", 16, (1, 2, 4, 9), (1, 2)),
        )
        for h_lbl, t_s, k_hor, c_shift_list, c_ce_list in spec_list:
            x0_base = k_hor * (k_hor + 1)
            max_xe = (3 * max(c_ce_list) * x0_base) // 2
            max_q = 0
            for cm in c_shift_list:
                xe_c = (3 * cm * x0_base) // 2
                se_c = isqrt_exact(xe_c)
                max_q = max(max_q, xe_c // (se_c + 1))
            n_lim = max(max_xe, max_q)
            mu_d = [0] * (n_lim + 1)
            lam_d = [0] * (n_lim + 1)
            for n in range(1, n_lim + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            ops.inc("checker_space1_dec68_reads", n_lim)

            sig_cache: Dict[str, Dict[str, Any]] = {}
            for sig_lbl, _ in SIGMAS:
                s = (Decimal(sig_lbl), Decimal(t_s))
                s2 = (Decimal(2) * Decimal(sig_lbl), Decimal(2) * Decimal(t_s))
                zs = zeta_decimal_indep(sig_lbl, t_s, prec + 2)
                z2s = zeta_decimal_indep(str(s2[0]), str(s2[1]), prec + 2)
                rpx = _dec_cdiv(zs, z2s)
                npows = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(n, s, pi_d) for n in range(1, n_lim + 1)]
                mpows2 = [(Decimal(0), Decimal(0))] + [
                    _dec_pow_neg_s(m, s2, pi_d) for m in range(1, isqrt_exact(max_q) + 2)
                ]
                H_mu = [(Decimal(0), Decimal(0))] * (max_q + 1)
                H_148 = [(Decimal(0), Decimal(0))] * (max_q + 1)
                for q in range(1, max_q + 1):
                    H_mu[q] = (H_mu[q - 1][0] + npows[q][0], H_mu[q - 1][1] + npows[q][1])
                    if mu_d[q] != 0:
                        H_148[q] = (H_148[q - 1][0] + npows[q][0], H_148[q - 1][1] + npows[q][1])
                    else:
                        H_148[q] = H_148[q - 1]
                sig_cache[sig_lbl] = {
                    "zs": zs,
                    "rpx": rpx,
                    "npows": npows,
                    "mpows2": mpows2,
                    "H_mu": H_mu,
                    "H_148": H_148,
                }

            for cm in c_shift_list:
                x0 = cm * x0_base
                xe = (3 * x0) // 2
                se = isqrt_exact(xe)
                qm = xe // (se + 1)
                sq_qm = isqrt_exact(qm)

                w_tbls: Dict[str, List[Decimal]] = {}
                if cm in c_ce_list:
                    f0 = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(x0), ops)
                    fe = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(xe), ops)
                    for w_name in WEIGHT_NAMES:
                        tbl = [Decimal(0)] * (xe + 1)
                        for n in range(1, xe + 1):
                            if n <= x0:
                                wq = Fraction(1)
                            elif n >= xe:
                                wq = Fraction(0)
                            elif w_name == "w5":
                                u = Fraction(n - x0, xe - x0)
                                wq = Fraction(1) - u * u * u * (10 - 15 * u + 6 * u * u)
                            else:
                                fn = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(n), ops)
                                wq = Fraction(1) - (fn - f0) / (fe - f0)
                            tbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)
                        w_tbls[w_name] = tbl

                for sig_lbl, _ in SIGMAS:
                    sc = sig_cache[sig_lbl]
                    H_mu = sc["H_mu"]
                    H_148 = sc["H_148"]
                    mpows2 = sc["mpows2"]
                    rhs_sh = (Decimal(0), Decimal(0))
                    for m in range(1, sq_qm + 1):
                        if mu_d[m] != 0:
                            trm = _dec_cmul(mpows2[m], H_mu[qm // (m * m)])
                            if mu_d[m] < 0:
                                trm = (-trm[0], -trm[1])
                            rhs_sh = (rhs_sh[0] + trm[0], rhs_sh[1] + trm[1])
                    err_sh = _dec_cabs((H_148[qm][0] - rhs_sh[0], H_148[qm][1] - rhs_sh[1]))
                    max_shift_err = max(max_shift_err, err_sh)
                    shift_checked += 1
                    ops.inc("checker_decimal68_mobius_shift_checks")

                    p_sig = p_dec[h_lbl]["horizons"][f"c_{cm}"]["sigmas"][f"sig_{sig_lbl}"]
                    max_probe_diff = max(
                        max_probe_diff,
                        abs(float(_dec_cabs(H_148[qm])) - float(p_sig["abs_H_Q_148"])),
                        abs(
                            float(_dec_cabs((sc["rpx"][0] - H_148[qm][0], sc["rpx"][1] - H_148[qm][1])))
                            - float(p_sig["abs_target_minus_HQ_148"])
                        ),
                    )

                    if cm in c_ce_list:
                        npows = sc["npows"]
                        for w_name in WEIGHT_NAMES:
                            wtbl = w_tbls[w_name]
                            for r_name in RING_NAMES:
                                if r_name == "ring_148":
                                    c_sign = lam_d
                                    q_mask = [1 if mu_d[q] != 0 else 0 for q in range(qm + 1)]
                                    target = sc["rpx"]
                                    H_q = H_148
                                else:
                                    c_sign = mu_d
                                    q_mask = [1] * (qm + 1)
                                    target = sc["zs"]
                                    H_q = H_mu

                                Z_val = (Decimal(0), Decimal(0))
                                for d in range(1, xe + 1):
                                    if c_sign[d] and wtbl[d] != 0:
                                        fac = Decimal(c_sign[d]) * wtbl[d]
                                        Z_val = (Z_val[0] + fac * npows[d][0], Z_val[1] + fac * npows[d][1])

                                Dt = [(Decimal(0), Decimal(0))] * (qm + 1)
                                Df = [(Decimal(0), Decimal(0))] * (qm + 1)
                                for q in range(1, qm + 1):
                                    at = (Decimal(0), Decimal(0))
                                    al = (Decimal(0), Decimal(0))
                                    for d in range(1, xe // q + 1):
                                        if c_sign[d] and wtbl[q * d] != 0:
                                            fac = Decimal(c_sign[d]) * wtbl[q * d]
                                            trm = (fac * npows[d][0], fac * npows[d][1])
                                            if d > se:
                                                at = (at[0] + trm[0], at[1] + trm[1])
                                            else:
                                                al = (al[0] + trm[0], al[1] + trm[1])
                                    Dt[q] = at
                                    Df[q] = (al[0] + at[0], al[1] + at[1])

                                C_tail = (Decimal(0), Decimal(0))
                                C_full = (Decimal(0), Decimal(0))
                                for q in range(1, qm + 1):
                                    if q_mask[q]:
                                        pt = _dec_cmul(npows[q], Dt[q])
                                        pf = _dec_cmul(npows[q], Df[q])
                                        C_tail = (C_tail[0] + pt[0], C_tail[1] + pt[1])
                                        C_full = (C_full[0] + pf[0], C_full[1] + pf[1])

                                low_l = _dec_cmul((Z_val[0] - Dt[1][0], Z_val[1] - Dt[1][1]), target)
                                low_l = (low_l[0] + C_tail[0] - Decimal(1), low_l[1] + C_tail[1])

                                # Closed-form telescoped jointHead(2) = (target - 1)*D_1 - (H_Q - 1)*D_2 + lowError
                                t1 = _dec_cmul((target[0] - Decimal(1), target[1]), Dt[1])
                                t2 = _dec_cmul((H_q[qm][0] - Decimal(1), H_q[qm][1]), Dt[2])
                                jh2 = (t1[0] - t2[0] + low_l[0], t1[1] - t2[1] + low_l[1])

                                # outerStep + innerTile over [2, qm) (single tile since qm <= 60 < 900)
                                outer_all = _dec_cmul(
                                    (H_q[qm][0] - H_q[1][0], H_q[qm][1] - H_q[1][1]),
                                    (Dt[2][0] - Dt[qm][0], Dt[2][1] - Dt[qm][1]),
                                )
                                inner_all = (Decimal(0), Decimal(0))
                                for q in range(2, qm):
                                    if q_mask[q]:
                                        trm = _dec_cmul(npows[q], (Dt[qm][0] - Dt[q][0], Dt[qm][1] - Dt[q][1]))
                                        inner_all = (inner_all[0] + trm[0], inner_all[1] + trm[1])
                                pkt_all = (outer_all[0] + inner_all[0], outer_all[1] + inner_all[1])

                                zt = _dec_cmul(Z_val, target)
                                lhs = (zt[0] - Decimal(1), zt[1])
                                err_ce = _dec_cabs((lhs[0] - jh2[0] - pkt_all[0], lhs[1] - jh2[1] - pkt_all[1]))
                                err_hp = abs(zt[0] - ((Decimal(1) + jh2[0]) + pkt_all[0]))
                                m_re_q2 = (Decimal(1) + jh2[0]) - _dec_cabs(pkt_all)

                                Z_nf = _dec_cdiv(Z_val, C_full)
                                lhs_nf = _dec_cmul(Z_nf, target)
                                lhs_nf = (lhs_nf[0] - Decimal(1), lhs_nf[1])
                                sad_nf = _dec_cdiv(
                                    _dec_cmul((target[0] - H_q[qm][0], target[1] - H_q[qm][1]), Df[1]), C_full
                                )
                                ab_nf = (Decimal(0), Decimal(0))
                                for q in range(2, qm + 1):
                                    if q_mask[q]:
                                        trm = _dec_cmul(npows[q], (Df[1][0] - Df[q][0], Df[1][1] - Df[q][1]))
                                        ab_nf = (ab_nf[0] + trm[0], ab_nf[1] + trm[1])
                                ab_nf = _dec_cdiv(ab_nf, C_full)
                                err_nf = _dec_cabs((lhs_nf[0] - ab_nf[0] - sad_nf[0], lhs_nf[1] - ab_nf[1] - sad_nf[1]))

                                max_ce_err = max(max_ce_err, err_ce)
                                max_hp_err = max(max_hp_err, err_hp)
                                max_nf_err = max(max_nf_err, err_nf)
                                ce_checked += 1
                                ops.inc("checker_decimal68_ce_checks")

                                pe = p_sig["complete_error_profiles"][f"{w_name}__{r_name}"]
                                max_probe_diff = max(
                                    max_probe_diff,
                                    abs(float(_dec_cabs(lhs)) - float(pe["R_ball"])),
                                    abs(float(zt[0]) - float(pe["Re_Z_target"])),
                                    abs(float(m_re_q2) - float(pe["M_re_q0_2_wave_W900"])),
                                    abs(float(_dec_cabs(lhs_nf)) - float(pe["R_ball_norm_full"])),
                                )

    return {
        "precision_digits": prec,
        "mobius_shift_cases_verified": shift_checked,
        "complete_error_cases_verified": ce_checked,
        "max_mobius_m2_shift_error": fmt_sci(float(max_shift_err), 4),
        "max_telescoped_complete_error": fmt_sci(float(max_ce_err), 4),
        "max_halfplane_identity_error": fmt_sci(float(max_hp_err), 4),
        "max_norm_full_low0_error": fmt_sci(float(max_nf_err), 4),
        "max_diff_vs_probe": fmt_sci(max_probe_diff, 4),
        "ok": (
            shift_checked == 32
            and ce_checked == 96
            and max_shift_err < Decimal("1e-50")
            and max_ce_err < Decimal("1e-50")
            and max_hp_err < Decimal("1e-50")
            and max_nf_err < Decimal("1e-50")
            and max_probe_diff < 1e-9
        ),
    }


# ---------------------------------------------------------------------------
# 2. Independent C++17 Zero-Array `mmap` + Recursive Miller-Rabin Checker
# ---------------------------------------------------------------------------

CPP_CHECKER_KERNEL = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <fcntl.h>
#include <iostream>
#include <omp.h>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

using cpx = std::complex<long double>;

static inline uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static inline uint64_t powmod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod_u64(res, base, mod);
        base = mulmod_u64(base, base, mod);
        exp >>= 1;
    }
    return res;
}
static bool is_prime_mr3(uint64_t n) {
    if (n < 2) return false;
    if (n == 2 || n == 3 || n == 5 || n == 7) return true;
    if ((n & 1) == 0 || n % 3 == 0 || n % 5 == 0) return false;
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    const uint64_t bases[3] = {2, 7, 61};
    for (uint64_t a : bases) {
        if (a >= n) continue;
        uint64_t x = powmod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static std::pair<bool, int8_t> classify_mmap(
    uint64_t d, const uint8_t* mm, uint64_t lim, const std::vector<uint32_t>& odd_p
) {
    if (d <= lim) {
        uint8_t om = mm[d * 80 + 64], Om = mm[d * 80 + 65];
        return {om == Om, (int8_t)((Om & 1) ? -1 : 1)};
    }
    if ((d & 1) == 0) {
        if ((d & 3) == 0) {
            auto pr = classify_mmap(d >> 2, mm, lim, odd_p);
            return {false, pr.second};
        }
        auto pr = classify_mmap(d >> 1, mm, lim, odd_p);
        return {pr.first, (int8_t)(-pr.second)};
    }
    for (size_t i = 0; i < 16 && i < odd_p.size(); ++i) {
        uint32_t p = odd_p[i];
        if (d % p == 0) {
            uint64_t q = d / p;
            auto pr = classify_mmap(q, mm, lim, odd_p);
            return {pr.first && (q % p != 0), (int8_t)(-pr.second)};
        }
    }
    if (is_prime_mr3(d)) return {true, -1};
    for (size_t i = 16; i < odd_p.size(); ++i) {
        uint32_t p = odd_p[i];
        if ((uint64_t)p * p > d) break;
        if (d % p == 0) {
            uint64_t q = d / p;
            auto pr = classify_mmap(q, mm, lim, odd_p);
            return {pr.first && (q % p != 0), (int8_t)(-pr.second)};
        }
    }
    return {true, -1};
}

static constexpr uint64_t FM[15] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL,
    6227020800ULL, 87178291200ULL
};

struct TRung {
    uint64_t mk, mk1;
    long double kf, w, slope0, a, b;
};
static inline TRung mk_trung(const uint64_t* m, int k) {
    TRung r;
    r.mk = m[k]; r.mk1 = m[k + 1]; r.kf = (long double)k;
    r.w = (long double)(m[k + 1] - m[k]);
    long double v = (long double)(m[k + 2] - m[k + 1]);
    r.slope0 = 2.0L / (2.0L * r.w - 1.0L);
    r.a = 1.0L / (r.w * (2.0L * r.w - 1.0L));
    r.b = (2.0L * v - 2.0L * r.w - 1.0L) / (r.w * (2.0L * v - 1.0L));
    return r;
}
static inline int ridx(const uint64_t* m, int n, uint64_t x) {
    int k = 0;
    while (k + 1 < n && m[k + 1] <= x) ++k;
    return k;
}
static inline long double eval_tr(const TRung& r0, const TRung& r1, uint64_t x) {
    const TRung& r = (x < r0.mk1) ? r0 : r1;
    long double s = (long double)(x - r.mk);
    long double as = r.a * s;
    return r.kf + r.slope0 * s - (as * as) / (as + r.b * (r.w - s));
}

static inline uint32_t isqrt_u(uint64_t n) {
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return (uint32_t)x;
}

static std::vector<uint32_t> build_cuts(int sc, uint32_t q_lo, uint32_t Q) {
    std::vector<uint32_t> c;
    if (q_lo >= Q) { c.push_back(Q); return c; }
    c.push_back(q_lo);
    if (sc == 0) { for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q; k += 900U) c.push_back(k); }
    else if (sc == 1) { for (int i = 0; i < 15; ++i) if (FM[i] > q_lo && FM[i] < Q) c.push_back((uint32_t)FM[i]); }
    c.push_back(Q);
    return c;
}

// Independent packet evaluation via outerStep + innerTile
static inline cpx eval_packet_outer_inner(
    uint32_t l, uint32_t r, const cpx& HQ, const std::vector<cpx>& Hv,
    const std::vector<cpx>& pv, const std::vector<cpx>& Dv
) {
    cpx outer_s = (HQ - Hv[l - 1]) * (Dv[l] - Dv[r]);
    cpx inner_s(0.0L);
    for (uint32_t q = l; q < r; ++q) {
        inner_s += pv[q] * (Dv[r] - Dv[q]);
    }
    return outer_s + inner_s;
}

// Independent closed-form telescoped jointHead(q0):
// target * D_1 - sum_{q=1}^{q0-1} p(q) * D_q - (H_Q - H_{q0-1}) * D_{q0} + lowError
static inline cpx eval_telescoped_jh(
    uint32_t q0_eff, const cpx& target, const cpx& HQ,
    const std::vector<cpx>& Hv, const std::vector<cpx>& pv,
    const std::vector<cpx>& Dv, const cpx& low_err
) {
    cpx pref(0.0L);
    for (uint32_t q = 1; q < q0_eff; ++q) pref += pv[q] * Dv[q];
    return target * Dv[1] - pref - (HQ - Hv[q0_eff - 1]) * Dv[q0_eff] + low_err;
}

struct HSpec {
    uint32_t c_mult;
    uint64_t X0, Xe;
    uint32_t Se, Q;
    TRung fr0, fr1;
    long double f0, inv_df, inv_W;
    void init(uint32_t cm, uint64_t x0_base) {
        c_mult = cm;
        X0 = (uint64_t)cm * x0_base;
        Xe = (3ULL * X0) / 2ULL;
        Se = isqrt_u(Xe);
        Q = (uint32_t)(Xe / (uint64_t)(Se + 1U));
        fr0 = mk_trung(FM, ridx(FM, 15, X0));
        fr1 = mk_trung(FM, ridx(FM, 15, Xe));
        f0 = eval_tr(fr0, fr1, X0);
        inv_df = 1.0L / (eval_tr(fr0, fr1, Xe) - f0);
        inv_W = 1.0L / (long double)(Xe - X0);
    }
    inline void eval_w(uint64_t n, long double out[2]) const {
        long double u = (long double)(n - X0) * inv_W;
        long double u3 = u * u * u;
        out[0] = 1.0L - u3 * (10.0L - 15.0L * u + 6.0L * u * u);
        out[1] = 1.0L - (eval_tr(fr0, fr1, n) - f0) * inv_df;
    }
};

int main() {
    const char* s1_c = "/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid/cardinal_spine.bin";
    const char* s1_p = "/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid/prime_bank.bin";
    int fd = open(s1_c, O_RDONLY);
    struct stat st; fstat(fd, &st);
    const uint8_t* mm = (const uint8_t*)mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint64_t lim = (uint64_t)(st.st_size / 80) - 1;
    int fp = open(s1_p, O_RDONLY);
    struct stat stp; fstat(fp, &stp);
    const uint32_t* pb = (const uint32_t*)mmap(nullptr, stp.st_size, PROT_READ, MAP_PRIVATE, fp, 0);
    std::vector<uint32_t> odd_p;
    for (size_t i = 0; i < (size_t)(stp.st_size / 4) && pb[i] <= 12500U; ++i)
        if (pb[i] >= 3) odd_p.push_back(pb[i]);

    const double sigs[4] = {0.505, 0.52, 0.55, 0.60};
    const char* snames[4] = {"0.505", "0.52", "0.55", "0.60"};
    const char* wnames[2] = {"w5", "w_fLogQ_conv"};
    const char* scnames[2] = {"wave_W900", "fLogQ_rung"};
    const uint32_t q0_list[3] = {2U, 30U, 900U};
    const long double TWO_PI = 6.283185307179586476925286766559005768L;

    std::string tag;
    while (std::cin >> tag) {
        if (tag == "HEIGHT") {
            std::string h_lbl; double t_val; int n_c;
            std::cin >> h_lbl >> t_val >> n_c;
            std::vector<uint32_t> cs(n_c);
            for (int i = 0; i < n_c; ++i) std::cin >> cs[i];
            cpx zs[4], z2s[4], rpx[4];
            for (int si = 0; si < 4; ++si) {
                double zr, zi, z2r, z2i;
                std::cin >> zr >> zi >> z2r >> z2i;
                zs[si] = cpx((long double)zr, (long double)zi);
                z2s[si] = cpx((long double)z2r, (long double)z2i);
                rpx[si] = zs[si] / z2s[si];
            }
            uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI);
            uint64_t x0_base = k_hor * (k_hor + 1ULL);
            std::vector<HSpec> hs(n_c);
            uint64_t Xe_max = 0; uint32_t Q_top = 0;
            for (int ci = 0; ci < n_c; ++ci) {
                hs[ci].init(cs[ci], x0_base);
                if (hs[ci].Xe > Xe_max) Xe_max = hs[ci].Xe;
                if (hs[ci].Q > Q_top) Q_top = hs[ci].Q;
            }

            std::vector<cpx> pv_mu[4], pv_148[4], Hv_mu[4], Hv_148[4];
            for (int si = 0; si < 4; ++si) {
                pv_mu[si].assign(Q_top + 1, 0.0L); pv_148[si].assign(Q_top + 1, 0.0L);
                Hv_mu[si].assign(Q_top + 1, 0.0L); Hv_148[si].assign(Q_top + 1, 0.0L);
            }
            for (uint32_t q = 1; q <= Q_top; ++q) {
                auto cls = classify_mmap(q, mm, lim, odd_p);
                long double lq = std::log((long double)q);
                long double ang = -(long double)t_val * lq;
                long double ca = std::cos(ang), sa = std::sin(ang);
                for (int si = 0; si < 4; ++si) {
                    long double amp = std::exp(-(long double)sigs[si] * lq);
                    cpx qms(amp * ca, amp * sa);
                    pv_mu[si][q] = qms;
                    pv_148[si][q] = cls.first ? qms : cpx(0.0L);
                    Hv_mu[si][q] = Hv_mu[si][q - 1] + pv_mu[si][q];
                    Hv_148[si][q] = Hv_148[si][q - 1] + pv_148[si][q];
                }
            }

            std::vector<uint32_t> M_list;
            for (int ci = 0; ci < n_c; ++ci) {
                M_list.push_back(hs[ci].Se);
                M_list.push_back((uint32_t)hs[ci].X0);
                for (uint32_t q = 2; q <= hs[ci].Q; ++q) M_list.push_back((uint32_t)(hs[ci].X0 / q));
            }
            std::sort(M_list.begin(), M_list.end());
            M_list.erase(std::unique(M_list.begin(), M_list.end()), M_list.end());
            size_t n_cp = M_list.size();

            const uint32_t BLK = 65536U;
            uint32_t n_blks = (uint32_t)((Xe_max + BLK - 1ULL) / BLK);
            int n_thr = (n_blks >= 8U) ? 8 : 1;
            std::vector<uint32_t> cp_lo(n_blks), cp_hi(n_blks);
            for (uint32_t b = 0; b < n_blks; ++b) {
                uint32_t L = b * BLK + 1U;
                uint32_t R = (uint32_t)std::min<uint64_t>(Xe_max, (uint64_t)(b + 1U) * BLK);
                cp_lo[b] = (uint32_t)(std::lower_bound(M_list.begin(), M_list.end(), L) - M_list.begin());
                cp_hi[b] = (uint32_t)(std::upper_bound(M_list.begin(), M_list.end(), R) - M_list.begin());
            }
            std::vector<std::array<cpx, 4>> blk_mu(n_blks), blk_lam(n_blks), cp_mu(n_cp), cp_lam(n_cp);
            struct TB {
                std::vector<std::array<std::array<cpx, 2>, 4>> Z_m, Z_l;
                std::vector<std::vector<cpx>> Dt_m, Dt_l, Dl_m, Dl_l;
            };
            std::vector<TB> tb(n_thr);
            for (int t = 0; t < n_thr; ++t) {
                tb[t].Z_m.assign(n_c, {}); tb[t].Z_l.assign(n_c, {});
                tb[t].Dt_m.resize(n_c * 8); tb[t].Dt_l.resize(n_c * 8);
                tb[t].Dl_m.resize(n_c * 8); tb[t].Dl_l.resize(n_c * 8);
                for (int ci = 0; ci < n_c; ++ci)
                    for (int k = 0; k < 8; ++k) {
                        int sl = ci * 8 + k;
                        tb[t].Dt_m[sl].assign(hs[ci].Q + 1, 0.0L);
                        tb[t].Dt_l[sl].assign(hs[ci].Q + 1, 0.0L);
                        tb[t].Dl_m[sl].assign(hs[ci].Q + 1, 0.0L);
                        tb[t].Dl_l[sl].assign(hs[ci].Q + 1, 0.0L);
                    }
            }

            #pragma omp parallel num_threads(n_thr)
            {
                int tid = omp_get_thread_num();
                TB& my = tb[tid];
                for (uint32_t b = (uint32_t)tid; b < n_blks; b += (uint32_t)n_thr) {
                    uint32_t L = b * BLK + 1U;
                    uint32_t R = (uint32_t)std::min<uint64_t>(Xe_max, (uint64_t)(b + 1U) * BLK);
                    uint32_t cp_p = cp_lo[b], cp_e = cp_hi[b];
                    cpx cm_cur[4] = {}, cl_cur[4] = {};
                    for (uint32_t d = L; d <= R; ++d) {
                        auto cls = classify_mmap(d, mm, lim, odd_p);
                        long double ld = std::log((long double)d);
                        long double ang = std::remainder(-(long double)t_val * ld, TWO_PI);
                        double sd, cd; sincos((double)ang, &sd, &cd);
                        long double lsgn = (cls.second > 0) ? 1.0L : -1.0L;
                        cpx lt[4];
                        for (int si = 0; si < 4; ++si) {
                            long double amp = std::exp(-(long double)sigs[si] * ld);
                            lt[si] = cpx(lsgn * amp * (long double)cd, lsgn * amp * (long double)sd);
                            cl_cur[si] += lt[si];
                            if (cls.first) cm_cur[si] += lt[si];
                        }
                        if (cp_p < cp_e && M_list[cp_p] == d) {
                            for (int si = 0; si < 4; ++si) { cp_mu[cp_p][si] = cm_cur[si]; cp_lam[cp_p][si] = cl_cur[si]; }
                            ++cp_p;
                        }
                        for (int ci = 0; ci < n_c; ++ci) {
                            const HSpec& h = hs[ci];
                            if ((uint64_t)d >= h.Xe) continue;
                            if ((uint64_t)d > h.X0) {
                                long double wv[2]; h.eval_w((uint64_t)d, wv);
                                for (int si = 0; si < 4; ++si)
                                    for (int wi = 0; wi < 2; ++wi) {
                                        my.Z_l[ci][si][wi] += wv[wi] * lt[si];
                                        if (cls.first) my.Z_m[ci][si][wi] += wv[wi] * lt[si];
                                    }
                            }
                            uint32_t q_hi = (uint32_t)((h.Xe - 1ULL) / (uint64_t)d);
                            if (q_hi >= 2U) {
                                if (q_hi > h.Q) q_hi = h.Q;
                                uint32_t q_lo = (uint32_t)(h.X0 / (uint64_t)d) + 1U;
                                if (q_lo < 2U) q_lo = 2U;
                                if (q_lo <= q_hi) {
                                    bool is_t = (d > h.Se);
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        long double wv[2]; h.eval_w((uint64_t)q * (uint64_t)d, wv);
                                        for (int si = 0; si < 4; ++si)
                                            for (int wi = 0; wi < 2; ++wi) {
                                                int sl = (ci * 4 + si) * 2 + wi;
                                                if (is_t) {
                                                    my.Dt_l[sl][q] += wv[wi] * lt[si];
                                                    if (cls.first) my.Dt_m[sl][q] += wv[wi] * lt[si];
                                                } else {
                                                    my.Dl_l[sl][q] += wv[wi] * lt[si];
                                                    if (cls.first) my.Dl_m[sl][q] += wv[wi] * lt[si];
                                                }
                                            }
                                    }
                                }
                            }
                        }
                    }
                    for (int si = 0; si < 4; ++si) { blk_mu[b][si] = cm_cur[si]; blk_lam[b][si] = cl_cur[si]; }
                }
            }

            cpx r_m[4] = {}, r_l[4] = {};
            for (uint32_t b = 0; b < n_blks; ++b) {
                for (uint32_t idx = cp_lo[b]; idx < cp_hi[b]; ++idx)
                    for (int si = 0; si < 4; ++si) { cp_mu[idx][si] += r_m[si]; cp_lam[idx][si] += r_l[si]; }
                for (int si = 0; si < 4; ++si) { r_m[si] += blk_mu[b][si]; r_l[si] += blk_lam[b][si]; }
            }
            auto get_cp = [&](uint32_t m, int si, bool is148) -> cpx {
                if (m == 0) return cpx(0.0L);
                size_t idx = (size_t)(std::lower_bound(M_list.begin(), M_list.end(), m) - M_list.begin());
                return is148 ? cp_lam[idx][si] : cp_mu[idx][si];
            };

            for (int ci = 0; ci < n_c; ++ci) {
                const HSpec& h = hs[ci];
                uint32_t Q = h.Q;
                for (int si = 0; si < 4; ++si) {
                    for (int wi = 0; wi < 2; ++wi) {
                        int sl = (ci * 4 + si) * 2 + wi;
                        for (int ring = 0; ring < 2; ++ring) {
                            bool is148 = (ring == 0);
                            const char* rname = is148 ? "ring_148" : "mu_ring";
                            const auto& Hv = is148 ? Hv_148[si] : Hv_mu[si];
                            const auto& pv = is148 ? pv_148[si] : pv_mu[si];
                            cpx HQ = Hv[Q];
                            cpx target = is148 ? rpx[si] : zs[si];

                            cpx p_X0 = get_cp((uint32_t)h.X0, si, is148);
                            cpx p_Se = get_cp(h.Se, si, is148);
                            cpx zr(0.0L);
                            for (int t = 0; t < n_thr; ++t) zr += is148 ? tb[t].Z_l[ci][si][wi] : tb[t].Z_m[ci][si][wi];
                            cpx Zv = p_X0 + zr;

                            std::vector<cpx> Dt(Q + 1, 0.0L), Df(Q + 1, 0.0L);
                            Dt[1] = (p_X0 - p_Se) + zr;
                            Df[1] = Zv;
                            for (uint32_t q = 2; q <= Q; ++q) {
                                uint32_t qc = (uint32_t)(h.X0 / q);
                                cpx ft = (qc > h.Se) ? (get_cp(qc, si, is148) - p_Se) : cpx(0.0L);
                                cpx fl = (qc < h.Se) ? get_cp(qc, si, is148) : p_Se;
                                cpx rt(0.0L), rl(0.0L);
                                for (int t = 0; t < n_thr; ++t) {
                                    rt += is148 ? tb[t].Dt_l[sl][q] : tb[t].Dt_m[sl][q];
                                    rl += is148 ? tb[t].Dl_l[sl][q] : tb[t].Dl_m[sl][q];
                                }
                                Dt[q] = ft + rt;
                                Df[q] = Dt[q] + fl + rl;
                            }

                            cpx C_tail(0.0L), C_full(0.0L);
                            for (uint32_t q = 1; q <= Q; ++q) {
                                C_tail += pv[q] * Dt[q];
                                C_full += pv[q] * Df[q];
                            }
                            cpx low_l = (Zv - Dt[1]) * target + C_tail - 1.0L;
                            cpx sad_t = (target - HQ) * Dt[1];
                            cpx tot_s = sad_t + low_l;
                            cpx a_head = (HQ - 1.0L) * (Dt[1] - Dt[2]);
                            cpx Zt = Zv * target;
                            cpx lhs = Zt - 1.0L;

                            // Compute via wave_W900 (0) and fLogQ_rung (1) using independent outerStep+innerTile & telescoped jointHead
                            cpx inv_cf = 1.0L / C_full;
                            std::vector<cpx> Dfn(Q + 1, 0.0L);
                            for (uint32_t q = 1; q <= Q; ++q) Dfn[q] = Df[q] * inv_cf;
                            cpx lhs_nf = Dfn[1] * target - 1.0L;

                            std::printf("CHK_CORE %s %u %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                h_lbl.c_str(), h.c_mult, snames[si], wnames[wi], rname,
                                std::abs(lhs), Zt.real(), std::abs(target - HQ), std::abs(tot_s), std::abs(lhs_nf));

                            for (int sc = 0; sc < 2; ++sc) {
                                auto bc = build_cuts(sc, 2U, Q);
                                long double sp_all = 0.0L;
                                for (size_t bi = 0; bi + 1 < bc.size(); ++bi)
                                    sp_all += std::abs(eval_packet_outer_inner(bc[bi], bc[bi + 1], HQ, Hv, pv, Dt));
                                long double off2_b = std::abs(a_head) + sp_all + std::abs(tot_s);

                                long double ob[3], mr[3], ma[3], nfb[3], nfr[3];
                                for (int qi = 0; qi < 3; ++qi) {
                                    uint32_t q0e = std::min(q0_list[qi], Q);
                                    cpx jh = eval_telescoped_jh(q0e, target, HQ, Hv, pv, Dt, low_l);
                                    auto tc = build_cuts(sc, q0e, Q);
                                    long double tL1 = 0.0L;
                                    for (size_t bi = 0; bi + 1 < tc.size(); ++bi)
                                        tL1 += std::abs(eval_packet_outer_inner(tc[bi], tc[bi + 1], HQ, Hv, pv, Dt));
                                    ob[qi] = std::abs(jh) + tL1;
                                    mr[qi] = (1.0L + jh.real()) - tL1;
                                    ma[qi] = std::abs(1.0L + jh) - tL1;

                                    cpx jhnf = eval_telescoped_jh(q0e, target, HQ, Hv, pv, Dfn, cpx(0.0L));
                                    long double nfL1 = 0.0L;
                                    for (size_t bi = 0; bi + 1 < tc.size(); ++bi)
                                        nfL1 += std::abs(eval_packet_outer_inner(tc[bi], tc[bi + 1], HQ, Hv, pv, Dfn));
                                    nfb[qi] = std::abs(jhnf) + nfL1;
                                    nfr[qi] = (1.0L + jhnf.real()) - nfL1;
                                }
                                std::printf("CHK_SC %s %u %s %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                    h_lbl.c_str(), h.c_mult, snames[si], wnames[wi], rname, scnames[sc], off2_b,
                                    ob[0], mr[0], ma[0], ob[1], mr[1], ma[1], ob[2], mr[2], ma[2],
                                    nfb[0], nfr[0], nfb[1], nfr[1], nfb[2], nfr[2]);
                            }
                        }
                    }
                }
            }
            std::fflush(stdout);
        } else if (tag == "FIBER") {
            std::string h_lbl; double t_val; int n_c;
            std::cin >> h_lbl >> t_val >> n_c;
            std::vector<uint32_t> cs(n_c);
            for (int i = 0; i < n_c; ++i) std::cin >> cs[i];
            cpx zs[4], z2s[4], rpx[4];
            for (int si = 0; si < 4; ++si) {
                double zr, zi, z2r, z2i;
                std::cin >> zr >> zi >> z2r >> z2i;
                zs[si] = cpx((long double)zr, (long double)zi);
                z2s[si] = cpx((long double)z2r, (long double)z2i);
                rpx[si] = zs[si] / z2s[si];
            }
            uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI);
            uint64_t x0_base = k_hor * (k_hor + 1ULL);
            std::vector<uint32_t> Qs(n_c);
            uint32_t Q_top = 0;
            for (int ci = 0; ci < n_c; ++ci) {
                uint64_t xe = (3ULL * (uint64_t)cs[ci] * x0_base) / 2ULL;
                uint32_t se = isqrt_u(xe);
                Qs[ci] = (uint32_t)(xe / (uint64_t)(se + 1U));
                if (Qs[ci] > Q_top) Q_top = Qs[ci];
            }
            std::vector<cpx> H_mu[4], H_148[4];
            for (int si = 0; si < 4; ++si) { H_mu[si].assign(Q_top + 1, 0.0L); H_148[si].assign(Q_top + 1, 0.0L); }
            for (uint32_t q = 1; q <= Q_top; ++q) {
                auto cls = classify_mmap(q, mm, lim, odd_p);
                long double lq = std::log((long double)q), ang = -(long double)t_val * lq;
                long double ca = std::cos(ang), sa = std::sin(ang);
                for (int si = 0; si < 4; ++si) {
                    long double amp = std::exp(-(long double)sigs[si] * lq);
                    cpx qms(amp * ca, amp * sa);
                    H_mu[si][q] = H_mu[si][q - 1] + qms;
                    H_148[si][q] = cls.first ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                }
            }
            for (int ci = 0; ci < n_c; ++ci) {
                uint32_t Q = Qs[ci], sqQ = isqrt_u(Q);
                for (int si = 0; si < 4; ++si) {
                    cpx def = rpx[si] - H_148[si][Q];
                    cpx F1(0.0L), F2(0.0L), F3(0.0L), F5(0.0L), F6sq(0.0L), sum_m2(0.0L), sh(0.0L);
                    for (uint32_t m = 1; m <= sqQ; ++m) {
                        auto cls = classify_mmap(m, mm, lim, odd_p);
                        if (!cls.first) continue;
                        long double lm = std::log((long double)m);
                        long double a2 = std::exp(-2.0L * (long double)sigs[si] * lm);
                        long double an2 = -2.0L * (long double)t_val * lm;
                        cpx m2s((long double)cls.second * a2 * std::cos(an2), (long double)cls.second * a2 * std::sin(an2));
                        sum_m2 += m2s;
                        sh += m2s * H_mu[si][Q / (m * m)];
                        cpx fm = m2s * (zs[si] - H_mu[si][Q / (m * m)]);
                        if (m == 1) F1 = fm; else if (m == 2) F2 = fm;
                        else if (m == 3) F3 = fm; else if (m == 5) F5 = fm;
                        else if (m >= 6) F6sq += fm;
                    }
                    cpx Fge6 = F6sq + zs[si] * (1.0L / z2s[si] - sum_m2);
                    std::printf("CHK_FIBER %s %u %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                        h_lbl.c_str(), cs[ci], snames[si],
                        std::abs(def), std::abs(F1), std::abs(F2), std::abs(F3), std::abs(F5), std::abs(Fge6),
                        std::abs(H_148[si][Q] - sh));
                }
            }
            std::fflush(stdout);
        }
    }
    return 0;
}
"""


def run_cpp_independent_checker(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src = SCRATCH_DIR / "check_rh_horizon_halfplane_kernel.cpp"
    exe = SCRATCH_DIR / "check_rh_horizon_halfplane_kernel"
    src.write_text(CPP_CHECKER_KERNEL, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++17", str(src), "-o", str(exe)], check=True)

    zeta_cache: Dict[str, List[Tuple[complex, complex]]] = {}
    stdin_lines: List[str] = []
    for h_lbl, t_val, cs in CHECK_HEIGHT_SPECS:
        z_list: List[Tuple[complex, complex]] = []
        toks = ["HEIGHT", h_lbl, f"{t_val:.12f}", str(len(cs))] + [str(c) for c in cs]
        for _, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_em_complex(s, ops)
            z2s = zeta_em_complex(2.0 * s, ops)
            z_list.append((zs, z2s))
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        zeta_cache[h_lbl] = z_list
        stdin_lines.append(" ".join(toks) + "\n")

    h_map = {h: tv for h, tv, _ in CHECK_HEIGHT_SPECS}
    for h_lbl in FIBER_HEIGHTS:
        toks = ["FIBER", h_lbl, f"{h_map[h_lbl]:.12f}", str(len(FIBER_HORIZONS))] + [str(c) for c in FIBER_HORIZONS]
        for zs, z2s in zeta_cache[h_lbl]:
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        stdin_lines.append(" ".join(toks) + "\n")

    proc = subprocess.run([str(exe)], input="".join(stdin_lines), text=True, capture_output=True, check=True)

    p_cells = probe_data["horizon_cells"]
    p_fibers = probe_data["part3_fiber_decomposition"]

    core_rows = 0
    sc_rows = 0
    fiber_rows = 0
    core_mismatches = 0
    sc_mismatches = 0
    fiber_mismatches = 0
    max_core_diff = 0.0
    max_sc_diff = 0.0
    max_fiber_diff = 0.0
    max_fiber_shift_err = 0.0
    tol = 2e-5

    # Independent recount of c=1 Part 1 headline pass counts
    recount_c1: Dict[str, Dict[str, int]] = {}
    for w_n in WEIGHT_NAMES:
        for r_n in RING_NAMES:
            recount_c1[f"{w_n}__{r_n}"] = {
                "exact_R_ball_lt_1": 0,
                "exact_Re_pos": 0,
                "OFF2_ball_W900": 0,
                "ON_ball_q0_2_W900": 0,
                "ON_re_q0_2_W900": 0,
                "ON_ball_q0_30_W900": 0,
                "ON_re_q0_30_W900": 0,
                "ON_ball_q0_900_W900": 0,
                "ON_re_q0_900_W900": 0,
                "ON_abs_q0_900_W900": 0,
                "ON_re_q0_900_fLogQ": 0,
                "ON_abs_q0_900_fLogQ": 0,
                "NORM_FULL_ON_re_q0_2_W900": 0,
                "NORM_FULL_ON_re_q0_900_W900": 0,
            }

    for line in proc.stdout.splitlines():
        pts = line.split()
        if not pts:
            continue
        if pts[0] == "CHK_CORE":
            h_lbl, c_m, s_lbl, wn, rn = pts[1], int(pts[2]), pts[3], pts[4], pts[5]
            r_b, re_z, t_hq, t_sad, r_nf = (float(pts[6]), float(pts[7]), float(pts[8]), float(pts[9]), float(pts[10]))
            wk = f"{wn}__{rn}"
            p = p_cells[f"{h_lbl}__c_{c_m}__sig_{s_lbl}"]["profiles"][wk]
            diffs = [
                abs(r_b - float(p["R_ball"])),
                abs(re_z - float(p["Re_Z_target"])),
                abs(t_hq - float(p["abs_target_minus_HQ"])),
                abs(t_sad - float(p["abs_totalSaddle"])),
                abs(r_nf - float(p["norm_full"]["R_ball_nf"])),
            ]
            md = max(diffs)
            max_core_diff = max(max_core_diff, md)
            if md > tol:
                core_mismatches += 1
            core_rows += 1
            ops.inc("checker_horizon_core_rows_verified")
            if c_m == 1:
                if r_b < 1.0:
                    recount_c1[wk]["exact_R_ball_lt_1"] += 1
                if re_z > 0.0:
                    recount_c1[wk]["exact_Re_pos"] += 1
        elif pts[0] == "CHK_SC":
            h_lbl, c_m, s_lbl, wn, rn, sc = pts[1], int(pts[2]), pts[3], pts[4], pts[5], pts[6]
            vals = [float(x) for x in pts[7:23]]
            off2_b = vals[0]
            ob2, mr2, ma2, ob30, mr30, ma30, ob9, mr9, ma9 = vals[1:10]
            nfb2, nfr2, nfb30, nfr30, nfb9, nfr9 = vals[10:16]
            wk = f"{wn}__{rn}"
            p = p_cells[f"{h_lbl}__c_{c_m}__sig_{s_lbl}"]["profiles"][wk]
            ps = p["schemes"][sc]
            pnf = p["norm_full"]["schemes"][sc]
            diffs = [
                abs(off2_b - float(ps["OFF2_packet_ball"])),
                abs(ob2 - float(ps["jointHead_by_q0"]["q0_2"]["ON_ball"])),
                abs(mr2 - float(ps["jointHead_by_q0"]["q0_2"]["M_re"])),
                abs(ma2 - float(ps["jointHead_by_q0"]["q0_2"]["M_abs"])),
                abs(ob30 - float(ps["jointHead_by_q0"]["q0_30"]["ON_ball"])),
                abs(mr30 - float(ps["jointHead_by_q0"]["q0_30"]["M_re"])),
                abs(ma30 - float(ps["jointHead_by_q0"]["q0_30"]["M_abs"])),
                abs(ob9 - float(ps["jointHead_by_q0"]["q0_900"]["ON_ball"])),
                abs(mr9 - float(ps["jointHead_by_q0"]["q0_900"]["M_re"])),
                abs(ma9 - float(ps["jointHead_by_q0"]["q0_900"]["M_abs"])),
                abs(nfb2 - float(pnf["q0_2"]["ON_ball"])),
                abs(nfr2 - float(pnf["q0_2"]["M_re"])),
                abs(nfb30 - float(pnf["q0_30"]["ON_ball"])),
                abs(nfr30 - float(pnf["q0_30"]["M_re"])),
                abs(nfb9 - float(pnf["q0_900"]["ON_ball"])),
                abs(nfr9 - float(pnf["q0_900"]["M_re"])),
            ]
            md = max(diffs)
            max_sc_diff = max(max_sc_diff, md)
            if md > tol:
                sc_mismatches += 1
            sc_rows += 1
            ops.inc("checker_scheme_halfplane_rows_verified")
            if c_m == 1:
                if sc == "wave_W900":
                    if off2_b < 1.0:
                        recount_c1[wk]["OFF2_ball_W900"] += 1
                    if ob2 < 1.0:
                        recount_c1[wk]["ON_ball_q0_2_W900"] += 1
                    if mr2 > 0.0:
                        recount_c1[wk]["ON_re_q0_2_W900"] += 1
                    if ob30 < 1.0:
                        recount_c1[wk]["ON_ball_q0_30_W900"] += 1
                    if mr30 > 0.0:
                        recount_c1[wk]["ON_re_q0_30_W900"] += 1
                    if ob9 < 1.0:
                        recount_c1[wk]["ON_ball_q0_900_W900"] += 1
                    if mr9 > 0.0:
                        recount_c1[wk]["ON_re_q0_900_W900"] += 1
                    if ma9 > 0.0:
                        recount_c1[wk]["ON_abs_q0_900_W900"] += 1
                    if nfr2 > 0.0:
                        recount_c1[wk]["NORM_FULL_ON_re_q0_2_W900"] += 1
                    if nfr9 > 0.0:
                        recount_c1[wk]["NORM_FULL_ON_re_q0_900_W900"] += 1
                elif sc == "fLogQ_rung":
                    if mr9 > 0.0:
                        recount_c1[wk]["ON_re_q0_900_fLogQ"] += 1
                    if ma9 > 0.0:
                        recount_c1[wk]["ON_abs_q0_900_fLogQ"] += 1
        elif pts[0] == "CHK_FIBER":
            h_lbl, c_m, s_lbl = pts[1], int(pts[2]), pts[3]
            df, f1, f2, f3, f5, fge6, err_sh = [float(x) for x in pts[4:11]]
            pf = p_fibers[f"{h_lbl}__c_{c_m}__sig_{s_lbl}"]
            diffs = [
                abs(df - float(pf["abs_defect_148"])),
                abs(f1 - float(pf["abs_F_m1"])),
                abs(f2 - float(pf["abs_F_m2"])),
                abs(f3 - float(pf["abs_F_m3"])),
                abs(f5 - float(pf["abs_F_m5"])),
                abs(fge6 - float(pf["abs_F_ge_6"])),
            ]
            md = max(diffs)
            max_fiber_diff = max(max_fiber_diff, md)
            max_fiber_shift_err = max(max_fiber_shift_err, err_sh)
            if md > tol or err_sh > 1e-10:
                fiber_mismatches += 1
            fiber_rows += 1
            ops.inc("checker_fiber_rows_verified")

    # Compare independent c=1 pass-count recount against probe summary
    pass_recount_mismatches = 0
    for wk, rc in recount_c1.items():
        ptot = probe_data["part1_halfplane_summary"]["pass_counts_c1_32cells"][wk]["total_of_32"]
        for k, v in rc.items():
            if ptot[k] != v:
                pass_recount_mismatches += 1

    expected_cells = sum(len(cs) * len(SIGMAS) for _, _, cs in CHECK_HEIGHT_SPECS)
    return {
        "horizon_cells_checked": expected_cells,
        "core_rows_verified": core_rows,
        "scheme_rows_verified": sc_rows,
        "fiber_rows_verified": fiber_rows,
        "core_mismatches": core_mismatches,
        "scheme_mismatches": sc_mismatches,
        "fiber_mismatches": fiber_mismatches,
        "pass_recount_mismatches": pass_recount_mismatches,
        "max_core_diff": fmt_sci(max_core_diff, 4),
        "max_scheme_diff": fmt_sci(max_sc_diff, 4),
        "max_fiber_diff": fmt_sci(max_fiber_diff, 4),
        "max_fiber_m2_shift_err": fmt_sci(max_fiber_shift_err, 4),
        "c1_pass_count_recount": recount_c1,
        "ok": (
            core_rows == expected_cells * 4
            and sc_rows == expected_cells * 8
            and fiber_rows == 120
            and core_mismatches == 0
            and sc_mismatches == 0
            and fiber_mismatches == 0
            and pass_recount_mismatches == 0
        ),
    }


def main() -> int:
    ops = CheckerOps()
    raw_bytes = PROBE_RECEIPT_PATH.read_bytes()
    probe_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    probe_data = json.loads(raw_bytes.decode("utf-8"))
    probe_float_count = count_json_floats(probe_data)
    ops.inc("checker_probe_schema_audits")

    dec68 = check_decimal68_independent(probe_data, ops)
    cpp_chk = run_cpp_independent_checker(probe_data, ops)

    all_ok = bool(
        probe_data.get("all_checks_ok") is True
        and probe_float_count == 0
        and dec68["ok"]
        and cpp_chk["ok"]
    )

    receipt: Dict[str, Any] = {
        "mission": "v3.33-DirectRH-HorizonHalfPlane-IndependentChecker",
        "version": "v3.33-research",
        "script": "check_rh_horizon_halfplane.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "probe_receipt_sha256": probe_sha256,
        "probe_json_float_count": probe_float_count,
        "native_operator_receipts": ops.sorted_positive(),
        "independent_decimal68_verification": dec68,
        "independent_cpp_mmap_verification": cpp_chk,
    }
    if count_json_floats(receipt) != 0:
        raise TypeError("Checker receipt contains raw JSON float!")

    CHECKER_RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"Wrote {CHECKER_RECEIPT_PATH} | all_checks_ok={all_ok} | "
        f"dec68_ok={dec68['ok']} | cpp_ok={cpp_chk['ok']} | "
        f"cells={cpp_chk['horizon_cells_checked']} | fibers={cpp_chk['fiber_rows_verified']} | "
        f"probe_sha256={probe_sha256}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
