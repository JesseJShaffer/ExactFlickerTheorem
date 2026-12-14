#!/usr/bin/env python3
"""
Independent Checker for Mission `v3.32` Direct Original RH (`RH-SEAM-Z2Z1`) Joint Abel-Saddle Probe:
Does NOT import `probe_rh_joint_abel_saddle.py`.

Independent Engines Used:
  1. Chudnovsky `pi` + recurrence Bernoulli numbers + `RationalPatch.tangent_remainder` (`k + 2s/(2w-1) - (a*s)^2/mix`)
     for 60+ digit `Decimal` verification of `complete_error`, `lowError` parity, `jointHead(q_0)`,
     and `normalized_saddle_receiver` (`lowError = 0`) at `t in {14.134725, 100}` across all 4 sigmas.
  2. Independent Bernoulli Euler-Maclaurin `zeta(s)` across ALL 8 heights up to `t = 25,000`
     (completely replacing Tilted-Mellin AFE).
  3. Independent C++17 zero-array `mmap` Space-#1 cofactor classifier + direct `exp/cos/sin(log)`
     + `outerStep + innerTile` packet evaluation + closed-form telescoped `jointHead(q_0)`
     verifying ALL 32 `(sigma, t)` cells (`4` sigmas x `8` heights) x `2` weights x `2` rings
     against `receipt_rh_joint_abel_saddle.json`.

Strict Hygiene:
  - Writes ONLY `receipt_rh_joint_abel_saddle_checker.json` inside `v3_32_DirectRH_JointAbelSaddle_Lab/`.
  - C++17 checker binary compiled strictly in `/tmp/v332_rh_joint_abel_saddle/`.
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

LAB_DIR = REPO_ROOT / "research" / "v3_32_DirectRH_JointAbelSaddle_Lab"
PROBE_RECEIPT_PATH = LAB_DIR / "receipt_rh_joint_abel_saddle.json"
CHECKER_RECEIPT_PATH = LAB_DIR / "receipt_rh_joint_abel_saddle_checker.json"
SCRATCH_DIR = Path("/tmp/v332_rh_joint_abel_saddle")

HEIGHTS: Tuple[Tuple[str, float], ...] = (
    ("t_14p134725", 14.134725),
    ("t_100", 100.0),
    ("t_1000", 1000.0),
    ("t_7500p52", 7500.52),
    ("t_12500", 12500.0),
    ("t_15000", 15000.0),
    ("t_20000", 20000.0),
    ("t_25000", 25000.0),
)
SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.505", 0.505),
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
)
Q0_GRID: Tuple[int, ...] = (2, 6, 30, 210, 900)
SCHEMES: Tuple[str, ...] = ("wave_W900", "wave_W36", "fLogQ_rung", "pLogQ_rung")
WEIGHT_NAMES: Tuple[str, ...] = ("w5", "w_fLogQ_conv")
RING_NAMES: Tuple[str, ...] = ("ring_148", "mu_ring")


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
# 1. Independent Bernoulli, Chudnovsky Pi, Tangent-Remainder fLogQ & 60-Digit Decimal
# ---------------------------------------------------------------------------


def _bernoulli_even_indep(max_k: int) -> List[Fraction]:
    """Exact even Bernoulli numbers via recurrence `sum_{j=0}^m C(m+1, j) B_j = 0`."""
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
    """Independent Bernoulli Euler-Maclaurin Riemann zeta(s) accurate through 2t = 50,000."""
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
    """Independent `RationalPatch.tangent_remainder` form: `k + 2s/(2w-1) - (a*s)^2/(a*s + b*(w-s))`."""
    k = bisect_right(marks, x.numerator // x.denominator) - 1
    w = Fraction(marks[k + 1] - marks[k])
    v = Fraction(marks[k + 2] - marks[k + 1])
    s = x - Fraction(marks[k])
    a = Fraction(1, int(w) * (2 * int(w) - 1))
    b = Fraction(2 * int(v) - 2 * int(w) - 1, int(w) * (2 * int(v) - 1))
    mix = a * s + b * (w - s)
    ops.inc("checker_tangent_remainder_evals")
    return Fraction(k) + Fraction(2, 2 * int(w) - 1) * s - (a * s * a * s) / mix


def check_decimal60_independent(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    sp = EFTSpace()
    rulers = build_rulers_space1(14, ops)
    p_dec = probe_data["part1_decimal60_complete_error"]["cases"]
    prec = 68
    max_ce_err = Decimal(0)
    max_jh_err = Decimal(0)
    max_nf_err = Decimal(0)
    max_probe_diff = 0.0
    checked = 0

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi_chudnovsky(prec)
        for h_lbl, t_s, k_hor in (("t_14p134725", "14.134725", 3), ("t_100", "100.0", 16)):
            x0 = k_hor * (k_hor + 1)
            xe = (3 * x0) // 2
            se = isqrt_exact(xe)
            qm = xe // (se + 1)
            mu_d = [0] * (xe + 1)
            lam_d = [0] * (xe + 1)
            for n in range(1, xe + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            ops.inc("checker_space1_dec60_reads", xe)

            f0 = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(x0), ops)
            fe = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(xe), ops)
            w_tbls: Dict[str, List[Decimal]] = {}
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
                s = (Decimal(sig_lbl), Decimal(t_s))
                zs = zeta_decimal_indep(sig_lbl, t_s, prec + 2)
                z2s = zeta_decimal_indep(
                    str(Decimal(2) * Decimal(sig_lbl)),
                    str(Decimal(2) * Decimal(t_s)),
                    prec + 2,
                )
                rpx = _dec_cdiv(zs, z2s)
                npows = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
                for w_name in WEIGHT_NAMES:
                    wtbl = w_tbls[w_name]
                    for r_name in RING_NAMES:
                        if r_name == "ring_148":
                            c_sign = lam_d
                            q_mask = [1 if mu_d[q] != 0 else 0 for q in range(xe + 1)]
                            target = rpx
                        else:
                            c_sign = mu_d
                            q_mask = [1] * (xe + 1)
                            target = zs

                        H_q = [(Decimal(0), Decimal(0))] * (qm + 1)
                        for q in range(1, qm + 1):
                            if q_mask[q]:
                                H_q[q] = (H_q[q - 1][0] + npows[q][0], H_q[q - 1][1] + npows[q][1])
                            else:
                                H_q[q] = H_q[q - 1]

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

                        low_lean = _dec_cmul((Z_val[0] - Dt[1][0], Z_val[1] - Dt[1][1]), target)
                        low_lean = (low_lean[0] + C_tail[0] - Decimal(1), low_lean[1] + C_tail[1])

                        # Independent telescoped jointHead(2) = (target - 1)*D_1 - (H_Q - 1)*D_2 + lowError
                        t_m1_d1 = _dec_cmul((target[0] - Decimal(1), target[1]), Dt[1])
                        hq_m1_d2 = _dec_cmul((H_q[qm][0] - Decimal(1), H_q[qm][1]), Dt[2])
                        jh2 = (
                            t_m1_d1[0] - hq_m1_d2[0] + low_lean[0],
                            t_m1_d1[1] - hq_m1_d2[1] + low_lean[1],
                        )

                        # Independent outerStep + innerTile packet over [2, qm)
                        # outerStep = (H_Q - H_1) * (Dt[2] - Dt[qm])
                        # innerTile = sum_{q=2}^{qm-1} p(q) * (Dt[qm] - Dt[q])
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

                        lhs = _dec_cmul(Z_val, target)
                        lhs = (lhs[0] - Decimal(1), lhs[1])
                        err_jh = _dec_cabs((lhs[0] - jh2[0] - pkt_all[0], lhs[1] - jh2[1] - pkt_all[1]))
                        max_jh_err = max(max_jh_err, err_jh)

                        # Also check complete_error directly: headP*G2 + pkt_all + saddleTerm + lowError
                        a_head = _dec_cmul(
                            (H_q[qm][0] - Decimal(1), H_q[qm][1]),
                            (Dt[1][0] - Dt[2][0], Dt[1][1] - Dt[2][1]),
                        )
                        sad_t = _dec_cmul((target[0] - H_q[qm][0], target[1] - H_q[qm][1]), Dt[1])
                        tot_sad = (sad_t[0] + low_lean[0], sad_t[1] + low_lean[1])
                        err_ce = _dec_cabs(
                            (lhs[0] - a_head[0] - pkt_all[0] - tot_sad[0], lhs[1] - a_head[1] - pkt_all[1] - tot_sad[1])
                        )
                        max_ce_err = max(max_ce_err, err_ce)

                        # Independent normalized_saddle_receiver (I_full, lowError = 0)
                        Z_nf = _dec_cdiv(Z_val, C_full)
                        lhs_nf = _dec_cmul(Z_nf, target)
                        lhs_nf = (lhs_nf[0] - Decimal(1), lhs_nf[1])
                        sad_nf = _dec_cdiv(_dec_cmul((target[0] - H_q[qm][0], target[1] - H_q[qm][1]), Df[1]), C_full)
                        ab_nf = (Decimal(0), Decimal(0))
                        for q in range(2, qm + 1):
                            if q_mask[q]:
                                trm = _dec_cmul(npows[q], (Df[1][0] - Df[q][0], Df[1][1] - Df[q][1]))
                                ab_nf = (ab_nf[0] + trm[0], ab_nf[1] + trm[1])
                        ab_nf = _dec_cdiv(ab_nf, C_full)
                        err_nf = _dec_cabs((lhs_nf[0] - ab_nf[0] - sad_nf[0], lhs_nf[1] - ab_nf[1] - sad_nf[1]))
                        max_nf_err = max(max_nf_err, err_nf)

                        pe = p_dec[h_lbl]["sigmas"][f"sig_{sig_lbl}"][f"{w_name}__{r_name}"]
                        max_probe_diff = max(
                            max_probe_diff,
                            abs(float(_dec_cabs(lhs)) - float(pe["R_ball"])),
                            abs(float(_dec_cabs(a_head)) - float(pe["abs_headP_G2"])),
                            abs(float(_dec_cabs(tot_sad)) - float(pe["abs_totalSaddle"])),
                            abs(float(_dec_cabs(jh2)) - float(pe["abs_jointHead_q0_2"])),
                            abs(float(_dec_cabs(C_full)) - float(pe["abs_C_full"])),
                            abs(float(_dec_cabs(lhs_nf)) - float(pe["R_ball_norm_full"])),
                        )
                        checked += 1
                        ops.inc("checker_decimal60_cases_verified")

    return {
        "precision_digits": prec,
        "cases_verified": checked,
        "max_complete_error": fmt_sci(float(max_ce_err), 4),
        "max_telescoped_jointHead_error": fmt_sci(float(max_jh_err), 4),
        "max_norm_full_low0_error": fmt_sci(float(max_nf_err), 4),
        "max_diff_vs_probe": fmt_sci(max_probe_diff, 4),
        "ok": (
            checked == 32
            and max_ce_err < Decimal("1e-50")
            and max_jh_err < Decimal("1e-50")
            and max_nf_err < Decimal("1e-50")
            and max_probe_diff < 1e-9
        ),
    }


# ---------------------------------------------------------------------------
# 2. Independent C++17 Zero-Array `mmap` Checker (outerStep+innerTile + Telescoped jointHead)
# ---------------------------------------------------------------------------

CPP_CHECKER_KERNEL = r"""
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <fcntl.h>
#include <iostream>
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

static inline std::pair<bool, int8_t> classify_mmap(
    uint64_t d, const uint8_t* mm, uint64_t lim, const std::vector<uint32_t>& odd_p
) {
    if (d <= lim) {
        uint8_t om = mm[d * 80 + 64], Om = mm[d * 80 + 65];
        return {om == Om, (int8_t)((Om & 1) ? -1 : 1)};
    }
    if ((d & 1) == 0) {
        if ((d & 3) == 0) {
            uint8_t Om = mm[(d >> 2) * 80 + 65];
            return {false, (int8_t)((Om & 1) ? -1 : 1)};
        }
        auto pr = classify_mmap(d >> 1, mm, lim, odd_p);
        return {pr.first, (int8_t)(-pr.second)};
    }
    for (size_t i = 0; i < 12 && i < odd_p.size(); ++i) {
        uint32_t p = odd_p[i];
        if (d % p == 0) {
            uint64_t q = d / p;
            bool sf_q = (mm[q * 80 + 64] == mm[q * 80 + 65]);
            uint8_t Om_q = mm[q * 80 + 65];
            return {sf_q && (q % p != 0), (int8_t)((Om_q & 1) ? 1 : -1)};
        }
    }
    if (is_prime_mr3(d)) return {true, -1};
    for (size_t i = 12; i < odd_p.size(); ++i) {
        uint32_t p = odd_p[i];
        if ((uint64_t)p * p > d) break;
        if (d % p == 0) {
            uint64_t q = d / p;
            bool sf_q = (mm[q * 80 + 64] == mm[q * 80 + 65]);
            uint8_t Om_q = mm[q * 80 + 65];
            return {sf_q && (q % p != 0), (int8_t)((Om_q & 1) ? 1 : -1)};
        }
    }
    return {true, -1};
}

static constexpr uint64_t FM[14] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL, 6227020800ULL
};
static constexpr uint64_t PM[12] = {
    1ULL, 2ULL, 6ULL, 30ULL, 210ULL, 2310ULL, 30030ULL,
    510510ULL, 9699690ULL, 223092870ULL, 6469693230ULL, 200560490130ULL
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

static inline long double cos_ang(const cpx& a, const cpx& b) {
    long double na = std::abs(a), nb = std::abs(b);
    if (na <= 1e-30L || nb <= 1e-30L) return 0.0L;
    long double v = (a * std::conj(b)).real() / (na * nb);
    return std::max(-1.0L, std::min(1.0L, v));
}

static std::vector<uint32_t> build_cuts(int sc, uint32_t q_lo, uint32_t Q) {
    std::vector<uint32_t> c;
    if (q_lo >= Q) { c.push_back(Q); return c; }
    c.push_back(q_lo);
    if (sc == 0) { for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q; k += 900U) c.push_back(k); }
    else if (sc == 1) { for (uint32_t k = (q_lo / 36U + 1U) * 36U; k < Q; k += 36U) c.push_back(k); }
    else if (sc == 2) { for (int i = 0; i < 14; ++i) if (FM[i] > q_lo && FM[i] < Q) c.push_back((uint32_t)FM[i]); }
    else if (sc == 3) { for (int i = 0; i < 12; ++i) if (PM[i] > q_lo && PM[i] < Q) c.push_back((uint32_t)PM[i]); }
    c.push_back(Q);
    return c;
}

// Independent packet evaluation via outerStep + innerTile:
// packet(l, r) = (H_Q - H_{l-1}) * (D[l] - D[r]) + sum_{q=l}^{r-1} p(q) * (D[r] - D[q])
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
    for (size_t i = 0; i < (size_t)(stp.st_size / 4) && pb[i] <= 5500; ++i)
        if (pb[i] >= 3) odd_p.push_back(pb[i]);

    const double sigs[4] = {0.505, 0.52, 0.55, 0.60};
    const char* snames[4] = {"0.505", "0.52", "0.55", "0.60"};
    const char* wnames[2] = {"w5", "w_fLogQ_conv"};
    const char* scnames[4] = {"wave_W900", "wave_W36", "fLogQ_rung", "pLogQ_rung"};
    const uint32_t q0_list[5] = {2U, 6U, 30U, 210U, 900U};
    const long double TWO_PI = 6.283185307179586476925286766559005768L;

    std::string h_lbl;
    double t_val;
    while (std::cin >> h_lbl >> t_val) {
        cpx zs[4], z2s[4], rpx[4];
        for (int si = 0; si < 4; ++si) {
            double zr, zi, z2r, z2i;
            std::cin >> zr >> zi >> z2r >> z2i;
            zs[si] = cpx((long double)zr, (long double)zi);
            z2s[si] = cpx((long double)z2r, (long double)z2i);
            rpx[si] = zs[si] / z2s[si];
        }
        uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI);
        uint64_t X0 = k_hor * (k_hor + 1ULL);
        uint64_t Xe = (3ULL * X0) / 2ULL;
        uint32_t Se = isqrt_u(Xe);
        uint32_t Q = (uint32_t)(Xe / (uint64_t)(Se + 1U));

        TRung fr0 = mk_trung(FM, ridx(FM, 14, X0));
        TRung fr1 = mk_trung(FM, ridx(FM, 14, Xe));
        long double f0 = eval_tr(fr0, fr1, X0), inv_df = 1.0L / (eval_tr(fr0, fr1, Xe) - f0);
        long double inv_W = 1.0L / (long double)(Xe - X0);

        auto eval_w = [&](uint64_t n, long double out[2]) {
            if (n <= X0) { out[0] = 1.0L; out[1] = 1.0L; return; }
            if (n >= Xe) { out[0] = 0.0L; out[1] = 0.0L; return; }
            long double u = (long double)(n - X0) * inv_W;
            long double u3 = u * u * u;
            out[0] = 1.0L - u3 * (10.0L - 15.0L * u + 6.0L * u * u);
            long double uf = (eval_tr(fr0, fr1, n) - f0) * inv_df;
            out[1] = 1.0L - uf;
        };

        std::vector<double> pmu_r[4], pmu_i[4], plam_r[4], plam_i[4];
        for (int si = 0; si < 4; ++si) {
            pmu_r[si].assign(Xe + 1, 0.0); pmu_i[si].assign(Xe + 1, 0.0);
            plam_r[si].assign(Xe + 1, 0.0); plam_i[si].assign(Xe + 1, 0.0);
        }
        std::vector<cpx> pv_mu[4], pv_148[4], Hv_mu[4], Hv_148[4];
        for (int si = 0; si < 4; ++si) {
            pv_mu[si].assign(Q + 1, 0.0L); pv_148[si].assign(Q + 1, 0.0L);
            Hv_mu[si].assign(Q + 1, 0.0L); Hv_148[si].assign(Q + 1, 0.0L);
        }
        cpx Z_mu[4][2] = {}, Z_148[4][2] = {};
        cpx D1_mu[4][2] = {}, D1_148[4][2] = {};

        for (uint32_t x = 1; x <= Xe; ++x) {
            auto cls = classify_mmap(x, mm, lim, odd_p);
            bool sf = cls.first;
            int8_t lv = cls.second;
            long double lx = std::log((long double)x);
            long double ang = -(long double)t_val * lx;
            long double ca = std::cos(ang), sa = std::sin(ang);
            long double wv[2];
            bool in_r = (x > X0 && x < Xe);
            if (in_r) eval_w(x, wv);
            for (int si = 0; si < 4; ++si) {
                long double amp = std::exp(-(long double)sigs[si] * lx);
                long double xr = amp * ca, xi = amp * sa;
                long double lr = (lv > 0) ? xr : -xr, li = (lv > 0) ? xi : -xi;
                long double mr = sf ? lr : 0.0L, mi = sf ? li : 0.0L;
                pmu_r[si][x] = pmu_r[si][x - 1] + (double)mr;
                pmu_i[si][x] = pmu_i[si][x - 1] + (double)mi;
                plam_r[si][x] = plam_r[si][x - 1] + (double)lr;
                plam_i[si][x] = plam_i[si][x - 1] + (double)li;
                if (x <= Q) {
                    cpx xms(xr, xi);
                    pv_mu[si][x] = xms;
                    pv_148[si][x] = sf ? xms : cpx(0.0L);
                    Hv_mu[si][x] = Hv_mu[si][x - 1] + pv_mu[si][x];
                    Hv_148[si][x] = Hv_148[si][x - 1] + pv_148[si][x];
                }
                cpx mt(mr, mi), lt(lr, li);
                if (x <= X0) {
                    for (int wi = 0; wi < 2; ++wi) {
                        Z_mu[si][wi] += mt; Z_148[si][wi] += lt;
                        if (x > Se) { D1_mu[si][wi] += mt; D1_148[si][wi] += lt; }
                    }
                } else if (in_r) {
                    for (int wi = 0; wi < 2; ++wi) {
                        Z_mu[si][wi] += wv[wi] * mt; Z_148[si][wi] += wv[wi] * lt;
                        if (x > Se) { D1_mu[si][wi] += wv[wi] * mt; D1_148[si][wi] += wv[wi] * lt; }
                    }
                }
            }
        }

        std::vector<cpx> Dt_mu[4][2], Dt_148[4][2], Df_mu[4][2], Df_148[4][2];
        for (int si = 0; si < 4; ++si) {
            for (int wi = 0; wi < 2; ++wi) {
                Dt_mu[si][wi].assign(Q + 1, 0.0L); Dt_148[si][wi].assign(Q + 1, 0.0L);
                Df_mu[si][wi].assign(Q + 1, 0.0L); Df_148[si][wi].assign(Q + 1, 0.0L);
                Dt_mu[si][wi][1] = D1_mu[si][wi]; Dt_148[si][wi][1] = D1_148[si][wi];
                Df_mu[si][wi][1] = Z_mu[si][wi]; Df_148[si][wi][1] = Z_148[si][wi];
            }
        }
        for (uint32_t q = 2; q <= Q; ++q) {
            // Tail (Se, Xe/q]
            uint32_t d_x = std::max(Se, (uint32_t)(X0 / q));
            uint32_t d_e = std::max(Se, (uint32_t)((Xe - 1ULL) / q));
            cpx am[4][2], al[4][2];
            for (int si = 0; si < 4; ++si) {
                cpx bm((long double)(pmu_r[si][d_x] - pmu_r[si][Se]), (long double)(pmu_i[si][d_x] - pmu_i[si][Se]));
                cpx bl((long double)(plam_r[si][d_x] - plam_r[si][Se]), (long double)(plam_i[si][d_x] - plam_i[si][Se]));
                for (int wi = 0; wi < 2; ++wi) { am[si][wi] = bm; al[si][wi] = bl; }
            }
            for (uint32_t d = d_x + 1; d <= d_e; ++d) {
                auto cls = classify_mmap(d, mm, lim, odd_p);
                long double wv[2]; eval_w((uint64_t)q * (uint64_t)d, wv);
                long double ld = std::log((long double)d);
                long double ang = -(long double)t_val * ld;
                long double ca = std::cos(ang), sa = std::sin(ang);
                long double lsgn = (cls.second > 0) ? 1.0L : -1.0L;
                for (int si = 0; si < 4; ++si) {
                    long double amp = std::exp(-(long double)sigs[si] * ld);
                    cpx lt(lsgn * amp * ca, lsgn * amp * sa);
                    for (int wi = 0; wi < 2; ++wi) {
                        al[si][wi] += wv[wi] * lt;
                        if (cls.first) am[si][wi] += wv[wi] * lt;
                    }
                }
            }
            // Low [1, Se]
            uint32_t dl_x = std::min(Se, (uint32_t)(X0 / q));
            uint32_t dl_e = std::min(Se, (uint32_t)((Xe - 1ULL) / q));
            cpx lm[4][2], ll[4][2];
            for (int si = 0; si < 4; ++si) {
                cpx bm((long double)pmu_r[si][dl_x], (long double)pmu_i[si][dl_x]);
                cpx bl((long double)plam_r[si][dl_x], (long double)plam_i[si][dl_x]);
                for (int wi = 0; wi < 2; ++wi) { lm[si][wi] = bm; ll[si][wi] = bl; }
            }
            for (uint32_t d = dl_x + 1; d <= dl_e; ++d) {
                auto cls = classify_mmap(d, mm, lim, odd_p);
                long double wv[2]; eval_w((uint64_t)q * (uint64_t)d, wv);
                long double ld = std::log((long double)d);
                long double ang = -(long double)t_val * ld;
                long double ca = std::cos(ang), sa = std::sin(ang);
                long double lsgn = (cls.second > 0) ? 1.0L : -1.0L;
                for (int si = 0; si < 4; ++si) {
                    long double amp = std::exp(-(long double)sigs[si] * ld);
                    cpx lt(lsgn * amp * ca, lsgn * amp * sa);
                    for (int wi = 0; wi < 2; ++wi) {
                        ll[si][wi] += wv[wi] * lt;
                        if (cls.first) lm[si][wi] += wv[wi] * lt;
                    }
                }
            }
            for (int si = 0; si < 4; ++si) {
                for (int wi = 0; wi < 2; ++wi) {
                    Dt_mu[si][wi][q] = am[si][wi]; Dt_148[si][wi][q] = al[si][wi];
                    Df_mu[si][wi][q] = am[si][wi] + lm[si][wi]; Df_148[si][wi][q] = al[si][wi] + ll[si][wi];
                }
            }
        }

        for (int si = 0; si < 4; ++si) {
            for (int wi = 0; wi < 2; ++wi) {
                for (int ring = 0; ring < 2; ++ring) {
                    const bool is148 = (ring == 0);
                    const char* rname = is148 ? "ring_148" : "mu_ring";
                    const auto& Dt = is148 ? Dt_148[si][wi] : Dt_mu[si][wi];
                    const auto& Df = is148 ? Df_148[si][wi] : Df_mu[si][wi];
                    const auto& Hv = is148 ? Hv_148[si] : Hv_mu[si];
                    const auto& pv = is148 ? pv_148[si] : pv_mu[si];
                    const cpx HQ = Hv[Q];
                    const cpx target = is148 ? rpx[si] : zs[si];
                    const cpx Zv = is148 ? Z_148[si][wi] : Z_mu[si][wi];

                    std::vector<cpx> pref_pDt(Q + 1, 0.0L), pref_pDf(Q + 1, 0.0L);
                    for (uint32_t q = 1; q <= Q; ++q) {
                        pref_pDt[q] = pref_pDt[q - 1] + pv[q] * Dt[q];
                        pref_pDf[q] = pref_pDf[q - 1] + pv[q] * Df[q];
                    }
                    cpx C_tail = pref_pDt[Q], C_full = pref_pDf[Q];
                    cpx low_lean = (Zv - Dt[1]) * target + C_tail - 1.0L;
                    cpx sad_t = (target - HQ) * Dt[1];
                    cpx tot_sad = sad_t + low_lean;
                    cpx a_head = (HQ - 1.0L) * (Dt[1] - Dt[2]);
                    cpx T_ab_int = eval_packet_outer_inner(2U, Q, HQ, Hv, pv, Dt);
                    cpx T_ab = a_head + T_ab_int;
                    cpx lhs = Zv * target - 1.0L;
                    long double err_ce = std::abs(lhs - (T_ab + tot_sad));

                    std::printf("CHK_AUTO %s %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                        h_lbl.c_str(), snames[si], wnames[wi], rname,
                        std::abs(lhs), std::abs(a_head), std::abs(T_ab_int), std::abs(T_ab),
                        std::abs(sad_t), std::abs(low_lean), std::abs(tot_sad),
                        cos_ang(T_ab, tot_sad), cos_ang(a_head, tot_sad), err_ce);

                    // Independent closed-form telescoped jointHead(q0):
                    // jointHead(q0) = target * Dt[1] - pref_pDt[q0-1] - (HQ - Hv[q0-1]) * Dt[q0] + low_lean
                    for (int sc = 0; sc < 4; ++sc) {
                        auto base_cuts = build_cuts(sc, 2U, Q);
                        int B = (int)base_cuts.size() - 1;
                        std::vector<cpx> pkts(B, 0.0L);
                        long double sum_p = 0.0L;
                        for (int bi = 0; bi < B; ++bi) {
                            pkts[bi] = eval_packet_outer_inner(base_cuts[bi], base_cuts[bi + 1], HQ, Hv, pv, Dt);
                            sum_p += std::abs(pkts[bi]);
                        }
                        long double off2 = std::abs(a_head) + sum_p + std::abs(tot_sad);
                        long double ends_b = (B <= 1) ? std::abs(lhs)
                            : (std::abs(a_head + pkts[0] + pkts[B - 1] + tot_sad) + (sum_p - std::abs(pkts[0]) - std::abs(pkts[B - 1])));

                        long double jhb[5];
                        for (int qi = 0; qi < 5; ++qi) {
                            uint32_t q0_eff = std::min(q0_list[qi], Q);
                            cpx jh = target * Dt[1] - pref_pDt[q0_eff - 1] - (HQ - Hv[q0_eff - 1]) * Dt[q0_eff] + low_lean;
                            auto tc = build_cuts(sc, q0_eff, Q);
                            long double tL1 = 0.0L;
                            for (size_t bi = 0; bi + 1 < tc.size(); ++bi) {
                                tL1 += std::abs(eval_packet_outer_inner(tc[bi], tc[bi + 1], HQ, Hv, pv, Dt));
                            }
                            jhb[qi] = std::abs(jh) + tL1;
                        }
                        std::printf("CHK_SC %s %s %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                            h_lbl.c_str(), snames[si], wnames[wi], rname, scnames[sc],
                            off2, jhb[0], jhb[1], jhb[2], jhb[3], jhb[4], ends_b);
                    }

                    // Independent NORM_FULL verification for wave_W900 & fLogQ_rung
                    cpx inv_cf = 1.0L / C_full;
                    cpx lhs_nf = (Zv * inv_cf) * target - 1.0L;
                    cpx ah_nf = ((HQ - 1.0L) * (Df[1] - Df[2])) * inv_cf;
                    cpx sad_nf = ((target - HQ) * Df[1]) * inv_cf;
                    for (int sc : {0, 2}) {
                        auto cuts = build_cuts(sc, 2U, Q);
                        int B = (int)cuts.size() - 1;
                        std::vector<cpx> pkts(B, 0.0L);
                        long double sum_p = 0.0L;
                        for (int bi = 0; bi < B; ++bi) {
                            pkts[bi] = eval_packet_outer_inner(cuts[bi], cuts[bi + 1], HQ, Hv, pv, Df) * inv_cf;
                            sum_p += std::abs(pkts[bi]);
                        }
                        long double off2_nf = std::abs(ah_nf) + sum_p + std::abs(sad_nf);
                        long double jh2_nf = std::abs(ah_nf + sad_nf) + sum_p;
                        uint32_t q900 = std::min(900U, Q);
                        cpx jh900_c = (target * Df[1] - pref_pDf[q900 - 1] - (HQ - Hv[q900 - 1]) * Df[q900]) * inv_cf;
                        auto tc9 = build_cuts(sc, q900, Q);
                        long double tL1_9 = 0.0L;
                        for (size_t bi = 0; bi + 1 < tc9.size(); ++bi) {
                            tL1_9 += std::abs(eval_packet_outer_inner(tc9[bi], tc9[bi + 1], HQ, Hv, pv, Df) * inv_cf);
                        }
                        long double jh900_nf = std::abs(jh900_c) + tL1_9;
                        long double ends_nf = (B <= 1) ? std::abs(lhs_nf)
                            : (std::abs(ah_nf + pkts[0] + pkts[B - 1] + sad_nf) + (sum_p - std::abs(pkts[0]) - std::abs(pkts[B - 1])));
                        std::printf("CHK_NF %s %s %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                            h_lbl.c_str(), snames[si], wnames[wi], rname, scnames[sc],
                            std::abs(C_full), std::abs(lhs_nf), off2_nf, jh2_nf, jh900_nf, ends_nf);
                    }
                }
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
"""


def check_32cell_grid_independent(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "check_rh_joint_abel_saddle_kernel.cpp"
    bin_path = SCRATCH_DIR / "check_rh_joint_abel_saddle_kernel"
    src_path.write_text(CPP_CHECKER_KERNEL, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    stdin_lines: List[str] = []
    for h_lbl, t_val in HEIGHTS:
        row = [h_lbl, f"{t_val:.12f}"]
        for _, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_em_complex(s, ops)
            z2s = zeta_em_complex(2.0 * s, ops)
            row.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        stdin_lines.append(" ".join(row) + "\n")

    proc = subprocess.run(
        [str(bin_path)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    p_cells = probe_data["grid_32_cells"]["cells"]
    auto_rows = 0
    sc_rows = 0
    nf_rows = 0
    max_auto_diff = 0.0
    max_sc_diff = 0.0
    max_nf_diff = 0.0
    max_ce_err = 0.0
    mismatches = 0
    tol = 5e-6  # 6-decimal formatting ULP (5e-7) + independent EM vs Tilted-Mellin zeta tolerance

    for line in proc.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == "CHK_AUTO":
            h_lbl, s_lbl, w_name, r_name = parts[1], parts[2], parts[3], parts[4]
            wk = f"{w_name}__{r_name}"
            pa = p_cells[f"{h_lbl}__sig_{s_lbl}"]["autopsy"][wk]
            diffs = [
                abs(float(parts[5]) - float(pa["R_ball"])),
                abs(float(parts[6]) - float(pa["abs_headP_G2"])),
                abs(float(parts[7]) - float(pa["abs_T_Abel_interior"])),
                abs(float(parts[8]) - float(pa["abs_T_Abel"])),
                abs(float(parts[9]) - float(pa["abs_saddleTerm"])),
                abs(float(parts[10]) - float(pa["abs_lowError"])),
                abs(float(parts[11]) - float(pa["abs_totalSaddle"])),
                abs(float(parts[12]) - float(pa["cos_T_Abel_vs_totalSaddle"])),
                abs(float(parts[13]) - float(pa["cos_headP_G2_vs_totalSaddle"])),
            ]
            dmax = max(diffs)
            max_auto_diff = max(max_auto_diff, dmax)
            max_ce_err = max(max_ce_err, float(parts[14]))
            if dmax > tol:
                mismatches += 1
            auto_rows += 1
            ops.inc("checker_autopsy_rows_verified")
        elif tag == "CHK_SC":
            h_lbl, s_lbl, w_name, r_name, sc = parts[1], parts[2], parts[3], parts[4], parts[5]
            wk = f"{w_name}__{r_name}"
            ps = p_cells[f"{h_lbl}__sig_{s_lbl}"]["mechanism_a"][wk]["schemes"][sc]
            jh = ps["jointHead_by_q0"]
            diffs = [
                abs(float(parts[6]) - float(ps["OFF2_packet_ball"])),
                abs(float(parts[7]) - float(jh["q0_2"]["bound_jointHead"])),
                abs(float(parts[8]) - float(jh["q0_6"]["bound_jointHead"])),
                abs(float(parts[9]) - float(jh["q0_30"]["bound_jointHead"])),
                abs(float(parts[10]) - float(jh["q0_210"]["bound_jointHead"])),
                abs(float(parts[11]) - float(jh["q0_900"]["bound_jointHead"])),
                abs(float(parts[12]) - float(ps["ON_jointEnds"])),
            ]
            dmax = max(diffs)
            max_sc_diff = max(max_sc_diff, dmax)
            if dmax > tol:
                mismatches += 1
            sc_rows += 1
            ops.inc("checker_scheme_rows_verified")
        elif tag == "CHK_NF":
            h_lbl, s_lbl, w_name, r_name, sc = parts[1], parts[2], parts[3], parts[4], parts[5]
            wk = f"{w_name}__{r_name}"
            pnf = p_cells[f"{h_lbl}__sig_{s_lbl}"]["mechanism_b_norm_full"][wk]
            pnfs = pnf["schemes"][sc]
            diffs = [
                abs(float(parts[6]) - float(pnf["abs_C_full"])),
                abs(float(parts[7]) - float(pnf["R_ball_norm_full"])),
                abs(float(parts[8]) - float(pnfs["OFF2_norm_full"])),
                abs(float(parts[9]) - float(pnfs["ON_q0_2"])),
                abs(float(parts[10]) - float(pnfs["ON_q0_900"])),
                abs(float(parts[11]) - float(pnfs["ON_jointEnds"])),
            ]
            dmax = max(diffs)
            max_nf_diff = max(max_nf_diff, dmax)
            if dmax > tol:
                mismatches += 1
            nf_rows += 1
            ops.inc("checker_norm_full_rows_verified")

    return {
        "autopsy_rows_verified": auto_rows,
        "scheme_rows_verified": sc_rows,
        "norm_full_rows_verified": nf_rows,
        "max_checker_complete_error": fmt_sci(max_ce_err, 4),
        "max_autopsy_diff_vs_probe": fmt_sci(max_auto_diff, 4),
        "max_scheme_diff_vs_probe": fmt_sci(max_sc_diff, 4),
        "max_norm_full_diff_vs_probe": fmt_sci(max_nf_diff, 4),
        "mismatches_over_tol": mismatches,
        "ok": (
            auto_rows == 128
            and sc_rows == 512
            and nf_rows == 256
            and mismatches == 0
            and max_ce_err < 1e-10
        ),
    }


def main() -> int:
    ops = CheckerOps()
    raw_probe = PROBE_RECEIPT_PATH.read_bytes()
    probe_sha256 = hashlib.sha256(raw_probe).hexdigest()
    probe_data = json.loads(raw_probe.decode("utf-8"))
    probe_float_count = count_json_floats(probe_data)
    ops.inc("checker_probe_json_float_scans")

    dec60 = check_decimal60_independent(probe_data, ops)
    grid32 = check_32cell_grid_independent(probe_data, ops)

    all_ok = bool(probe_float_count == 0 and dec60["ok"] and grid32["ok"])
    receipt: Dict[str, Any] = {
        "mission": "v3.32-DirectRH-JointAbelSaddle-Checker",
        "version": "v3.32-research",
        "script": "check_rh_joint_abel_saddle.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "probe_receipt_sha256": probe_sha256,
        "probe_json_float_count": probe_float_count,
        "native_operator_receipts": ops.sorted_positive(),
        "decimal60_independent_parity": dec60,
        "grid32_independent_parity": grid32,
    }
    if count_json_floats(receipt) != 0:
        raise TypeError("Checker receipt contains raw JSON float!")
    CHECKER_RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(
        f"Wrote {CHECKER_RECEIPT_PATH} | all_checks_ok={all_ok} | "
        f"dec60_err={dec60['max_complete_error']} | "
        f"grid_diffs=({grid32['max_autopsy_diff_vs_probe']}, {grid32['max_scheme_diff_vs_probe']}, {grid32['max_norm_full_diff_vs_probe']})"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
