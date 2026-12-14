#!/usr/bin/env python3
"""
Mission `v3.32` Direct Original RH (`RH-SEAM-Z2Z1`) Joint Abel-Saddle Cancellation Falsification Probe:
Tests exact complex phase anatomy of `DirectRHBlockGroupedCapstone.complete_error`,
Mechanism A (Boundary Re-Association `jointHead(q_0)` & `jointEnds` vs `OFF-1`/`OFF-2`),
and Mechanism B (`#148` `1/zeta(2s)` vs `mu`-ring, `normalized_saddle_receiver` (`lowError = 0`),
and `w_5` vs `w_fLogQ_conv`) across all 32 `(sigma, t)` cells (`4` sigmas x `8` heights up to `t = 25,000`).

Strict Isolation & `NFF-LAW-2c` Hygiene Contract:
  - Writes ONLY `receipt_rh_joint_abel_saddle.json` inside `v3_32_DirectRH_JointAbelSaddle_Lab/`.
  - C++17 Space-#1 + `#171` prime-bank kernel compiled strictly in `/tmp/v332_rh_joint_abel_saddle/`.
  - `sys.dont_write_bytecode = True`, `sort_keys=True`, ZERO wall-clock timestamps, ZERO JSON floats,
    ZERO external zero-tables (native Hardy-Z sign change + bisection), ZERO `.lean` or `Tracking/` edits.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

from bisect import bisect_right
import cmath
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.engines.v328_receiver_primitives import (  # noqa: E402
    quintic_outward_w5_rat,
    x_strict_horizon,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (  # noqa: E402
    backward_abel2_weights,
)
from eft_kernel_lib.ref.space_access import EFTSpace  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import isqrt_exact  # noqa: E402

LAB_DIR = REPO_ROOT / "research" / "v3_32_DirectRH_JointAbelSaddle_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_rh_joint_abel_saddle.json"
SPACE1_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid")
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

TWO_PI = 2.0 * math.pi
LOG_PI = math.log(math.pi)
HALF_LOG_2PI = 0.5 * math.log(TWO_PI)
PI_QUARTER = 0.25 * math.pi

STIRLING_COEFFS: Tuple[float, ...] = (
    1.0 / 12.0,
    -1.0 / 360.0,
    1.0 / 1260.0,
    -1.0 / 1680.0,
    1.0 / 1188.0,
    -691.0 / 360360.0,
    1.0 / 156.0,
)


# ---------------------------------------------------------------------------
# 0. Zero-Float Formatting & Operator Counters
# ---------------------------------------------------------------------------


def fmt_rat(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def fmt_dec(x: float, places: int = 6) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite analytic value: {x}")
    if x == 0.0:
        x = 0.0
    s = f"{x:.{places}f}"
    if s.startswith("-0.") and set(s[3:]) == {"0"}:
        s = s[1:]
    return s


def fmt_sci(x: float, sig: int = 4) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite analytic value: {x}")
    if x == 0.0:
        x = 0.0
    return f"{x:.{sig}e}"


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise TypeError(f"Forbidden raw JSON float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{idx}]")


class OpCounter:
    def __init__(self) -> None:
        self.counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self.counts[key] = self.counts.get(key, 0) + int(delta)

    def as_sorted_positive(self) -> Dict[str, int]:
        return {k: v for k, v in sorted(self.counts.items()) if v > 0}


# ---------------------------------------------------------------------------
# 1. Pure-Q Native Rulers & 60-Digit Decimal `complete_error` Verification
# ---------------------------------------------------------------------------


def inv_pulse(x: int, d: int) -> int:
    return x // d - (x - 1) // d


def build_native_rulers(size: int, ops: OpCounter) -> Dict[str, List[int]]:
    """Build exact `factorialRuler` and `primorialRuler` marks via inverse pulses."""
    facts = [1]
    wheels = [1]
    bank: List[int] = []
    for k in range(1, size + 1):
        facts.append(facts[-1] * k)
        w = wheels[-1]
        cand = 2
        while True:
            t_w, r_s = divmod(cand, w)
            x_addr = w * t_w + r_s
            if all(1 - inv_pulse(x_addr, p) == 1 for p in bank):
                ops.inc("inv_pulse_ruler_checks", len(bank) if bank else 1)
                break
            ops.inc("inv_pulse_ruler_checks", len(bank))
            cand += 1
        bank.append(cand)
        wheels.append(w * cand)
        ops.inc("stage_primorial_marks")
    return {"fLogQ": facts, "pLogQ": wheels}


def curve_q(marks: Sequence[int], x: Fraction, ops: OpCounter) -> Fraction:
    """Verbatim `RationalPatch.patch` over `Q`."""
    x_floor = x.numerator // x.denominator
    k = bisect_right(marks, x_floor) - 1
    w = Fraction(marks[k + 1] - marks[k])
    v = Fraction(marks[k + 2] - marks[k + 1])
    a = Fraction(2, 2 * int(w) - 1) - Fraction(1, int(w))
    b = Fraction(1, int(w)) - Fraction(2, 2 * int(v) - 1)
    s = x - Fraction(marks[k])
    mix = a * s + b * (w - s)
    ops.inc("curve_q_evals")
    return Fraction(k) + s / w + (a * b * s * (w - s)) / mix


def _bernoulli_even_q(max_k: int) -> List[Fraction]:
    n_max = 2 * max_k
    a_tbl: List[Fraction] = []
    out: List[Fraction] = []
    for m in range(n_max + 1):
        a_tbl.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a_tbl[j - 1] = j * (a_tbl[j - 1] - a_tbl[j])
        if m >= 2 and (m % 2 == 0):
            out.append(a_tbl[0])
    return out


def _dec_pi(prec: int = 72) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12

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

        val = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        return +val


def _dec_cos_sin(x: Decimal, pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    two_pi = Decimal(2) * pi_d
    q = (x / two_pi).to_integral_value()
    r = x - q * two_pi
    if r > pi_d:
        r -= two_pi
    elif r < -pi_d:
        r += two_pi
    r2 = r * r
    c_acc = Decimal(1)
    c_term = Decimal(1)
    s_acc = r
    s_term = r
    n = 1
    eps = Decimal("1e-68")
    while abs(c_term) > eps or abs(s_term) > eps:
        c_term = -c_term * r2 / Decimal((2 * n - 1) * (2 * n))
        c_acc += c_term
        s_term = -s_term * r2 / Decimal((2 * n) * (2 * n + 1))
        s_acc += s_term
        n += 1
    return c_acc, s_acc


def _c_mul(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _c_add(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] + b[0], a[1] + b[1])


def _c_sub(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] - b[0], a[1] - b[1])


def _c_div(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    den = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def _c_abs(a: Tuple[Decimal, Decimal]) -> Decimal:
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def _c_pow_nat_neg_s(n: int, s: Tuple[Decimal, Decimal], pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    if n == 1:
        return (Decimal(1), Decimal(0))
    ln_n = Decimal(n).ln()
    mag = (-s[0] * ln_n).exp()
    c_ang, s_ang = _dec_cos_sin(-s[1] * ln_n, pi_d)
    return (mag * c_ang, mag * s_ang)


def zeta_decimal_60(sig_str: str, t_str: str, b_even: Sequence[Fraction], prec: int = 68) -> Tuple[Decimal, Decimal]:
    """60+ digit pure-Decimal Euler-Maclaurin Riemann zeta(s) for t <= 100."""
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi(prec)
        s = (Decimal(sig_str), Decimal(t_str))
        N = max(72, int(abs(float(t_str)) * 0.9) + 60)
        acc = (Decimal(0), Decimal(0))
        for n in range(1, N):
            acc = _c_add(acc, _c_pow_nat_neg_s(n, s, pi_d))
        ns = _c_pow_nat_neg_s(N, s, pi_d)
        acc = _c_add(acc, (Decimal("0.5") * ns[0], Decimal("0.5") * ns[1]))
        s_m1 = (s[0] - Decimal(1), s[1])
        acc = _c_add(acc, _c_div((Decimal(N) * ns[0], Decimal(N) * ns[1]), s_m1))
        inv_n = Decimal(1) / Decimal(N)
        inv_n2 = inv_n * inv_n
        term = _c_mul(s, (ns[0] * inv_n, ns[1] * inv_n))
        fact = Decimal(2)
        for k, bq in enumerate(b_even, start=1):
            coef = Decimal(bq.numerator) / (Decimal(bq.denominator) * fact)
            acc = _c_add(acc, (coef * term[0], coef * term[1]))
            f1 = (s[0] + Decimal(2 * k - 1), s[1])
            f2 = (s[0] + Decimal(2 * k), s[1])
            term = _c_mul(_c_mul(term, f1), f2)
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return acc


def build_tail_cuts(scheme: str, q_lo: int, Q: int, rulers: Dict[str, List[int]]) -> List[int]:
    """Build exact monotone KnotPartition cuts of `[q_lo, Q]` for scheme."""
    if q_lo >= Q:
        return [Q]
    cuts = [q_lo]
    if scheme == "wave_W900":
        step = 900
        k = (q_lo // step + 1) * step
        while k < Q:
            cuts.append(k)
            k += step
    elif scheme == "wave_W36":
        step = 36
        k = (q_lo // step + 1) * step
        while k < Q:
            cuts.append(k)
            k += step
    elif scheme == "fLogQ_rung":
        for m in rulers["fLogQ"]:
            if q_lo < m < Q:
                cuts.append(m)
    elif scheme == "pLogQ_rung":
        for m in rulers["pLogQ"]:
            if q_lo < m < Q:
                cuts.append(m)
    else:
        raise ValueError(f"Unknown scheme: {scheme}")
    cuts.append(Q)
    return cuts


def run_decimal_60_verification(rulers: Dict[str, List[int]], ops: OpCounter) -> Dict[str, Any]:
    """60-digit Decimal verification of `complete_error`, `jointHead(q_0)`, and `normalized_saddle_receiver`."""
    sp = EFTSpace()
    b_even = _bernoulli_even_q(22)
    prec = 66
    cases = (
        ("t_14p134725", "14.134725", 3),
        ("t_100", "100.0", 16),
    )
    max_complete_err = Decimal(0)
    max_low_parity_err = Decimal(0)
    max_joint_err = Decimal(0)
    max_norm_err = Decimal(0)
    out_cases: Dict[str, Any] = {}

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi(prec)
        for h_lbl, t_str, k_hor in cases:
            x0 = x_strict_horizon(k_hor)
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
            ops.inc("space1_decimal60_reads", xe)

            f0 = curve_q(rulers["fLogQ"], Fraction(x0), ops)
            fe = curve_q(rulers["fLogQ"], Fraction(xe), ops)
            w_tables: Dict[str, List[Decimal]] = {}
            for w_name in WEIGHT_NAMES:
                tbl = [Decimal(0)] * (xe + 1)
                for n in range(1, xe + 1):
                    if n <= x0:
                        wq = Fraction(1)
                    elif n >= xe:
                        wq = Fraction(0)
                    elif w_name == "w5":
                        wq = quintic_outward_w5_rat(Fraction(n - x0, xe - x0))
                    else:
                        fn = curve_q(rulers["fLogQ"], Fraction(n), ops)
                        wq = Fraction(1) - (fn - f0) / (fe - f0)
                    tbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)
                w_tables[w_name] = tbl

            per_sig: Dict[str, Any] = {}
            for sig_lbl, _ in SIGMAS:
                s = (Decimal(sig_lbl), Decimal(t_str))
                zs = zeta_decimal_60(sig_lbl, t_str, b_even, prec + 2)
                z2s = zeta_decimal_60(
                    str(Decimal(2) * Decimal(sig_lbl)),
                    str(Decimal(2) * Decimal(t_str)),
                    b_even,
                    prec + 2,
                )
                rpx = _c_div(zs, z2s)
                npows = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
                sig_entries: Dict[str, Any] = {}
                for w_name in WEIGHT_NAMES:
                    wtbl = w_tables[w_name]
                    for r_name in RING_NAMES:
                        if r_name == "ring_148":
                            c_sign = lam_d
                            q_mask = [1 if mu_d[q] != 0 else 0 for q in range(xe + 1)]
                            target = rpx
                        else:
                            c_sign = mu_d
                            q_mask = [1] * (xe + 1)
                            target = zs

                        # Z = sum_{d=1}^{xe} c(d) w(d)
                        Z_val = (Decimal(0), Decimal(0))
                        for d in range(1, xe + 1):
                            if c_sign[d] != 0 and wtbl[d] != 0:
                                fac = Decimal(c_sign[d]) * wtbl[d]
                                Z_val = _c_add(Z_val, (fac * npows[d][0], fac * npows[d][1]))

                        # Harmonic partials H_q and headP(Q) = H_Q - 1
                        H_q = [(Decimal(0), Decimal(0))] * (qm + 1)
                        for q in range(1, qm + 1):
                            H_q[q] = _c_add(H_q[q - 1], npows[q]) if q_mask[q] != 0 else H_q[q - 1]
                        headP_Q = _c_sub(H_q[qm], (Decimal(1), Decimal(0)))

                        # Tail D_q (I = [se+1, xe]) and Full D_q (I_full = [1, xe])
                        D_tail = [(Decimal(0), Decimal(0))] * (qm + 1)
                        D_full = [(Decimal(0), Decimal(0))] * (qm + 1)
                        for q in range(1, qm + 1):
                            acc_t = (Decimal(0), Decimal(0))
                            acc_l = (Decimal(0), Decimal(0))
                            for d in range(1, xe // q + 1):
                                if c_sign[d] != 0 and wtbl[q * d] != 0:
                                    fac = Decimal(c_sign[d]) * wtbl[q * d]
                                    term = (fac * npows[d][0], fac * npows[d][1])
                                    if d > se:
                                        acc_t = _c_add(acc_t, term)
                                    else:
                                        acc_l = _c_add(acc_l, term)
                            D_tail[q] = acc_t
                            D_full[q] = _c_add(acc_l, acc_t)

                        # Direct lowError from Lean formula: (Z - D_1)*target + sum_{q=1}^Q p(q)*D_q - 1
                        C_tail = (Decimal(0), Decimal(0))
                        C_full = (Decimal(0), Decimal(0))
                        for q in range(1, qm + 1):
                            if q_mask[q] != 0:
                                C_tail = _c_add(C_tail, _c_mul(npows[q], D_tail[q]))
                                C_full = _c_add(C_full, _c_mul(npows[q], D_full[q]))
                        low_lean = _c_sub(_c_add(_c_mul(_c_sub(Z_val, D_tail[1]), target), C_tail), (Decimal(1), Decimal(0)))

                        # Direct E_low formula from d <= se
                        E_low_direct = (Decimal(0), Decimal(0))
                        for d in range(1, se + 1):
                            if c_sign[d] == 0:
                                continue
                            inner = (Decimal(0), Decimal(0))
                            for q in range(1, xe // d + 1):
                                if q_mask[q] != 0 and wtbl[q * d] != 0:
                                    wqd = wtbl[q * d]
                                    inner = _c_add(inner, (wqd * npows[q][0], wqd * npows[q][1]))
                            cd = (Decimal(c_sign[d]) * npows[d][0], Decimal(c_sign[d]) * npows[d][1])
                            E_low_direct = _c_add(E_low_direct, _c_mul(cd, _c_sub(target, inner)))

                        err_low = _c_abs(_c_sub(low_lean, E_low_direct))
                        max_low_parity_err = max(max_low_parity_err, err_low)

                        saddle_term = _c_mul(_c_sub(target, H_q[qm]), D_tail[1])
                        total_saddle = _c_add(saddle_term, low_lean)
                        a_head = _c_mul(headP_Q, _c_sub(D_tail[1], D_tail[2]))
                        a_q = [(Decimal(0), Decimal(0))] * qm
                        for q in range(2, qm):
                            a_q[q] = _c_mul(_c_sub(H_q[qm], H_q[q]), _c_sub(D_tail[q], D_tail[q + 1]))

                        # Verify complete_error with packet sums across schemes
                        lhs = _c_sub(_c_mul(Z_val, target), (Decimal(1), Decimal(0)))
                        case_ce_err = Decimal(0)
                        case_jh_err = Decimal(0)
                        for sc in SCHEMES:
                            cuts = build_tail_cuts(sc, 2, qm, rulers)
                            pkt_sum = (Decimal(0), Decimal(0))
                            for bi in range(len(cuts) - 1):
                                p_val = (Decimal(0), Decimal(0))
                                for q in range(cuts[bi], cuts[bi + 1]):
                                    p_val = _c_add(p_val, a_q[q])
                                pkt_sum = _c_add(pkt_sum, p_val)
                            rhs = _c_add(_c_add(a_head, pkt_sum), total_saddle)
                            case_ce_err = max(case_ce_err, _c_abs(_c_sub(lhs, rhs)))

                            for q0 in Q0_GRID:
                                q0_eff = min(q0, qm)
                                jh = _c_add(a_head, total_saddle)
                                for q in range(2, q0_eff):
                                    jh = _c_add(jh, a_q[q])
                                tcuts = build_tail_cuts(sc, q0_eff, qm, rulers)
                                tsum = (Decimal(0), Decimal(0))
                                for bi in range(len(tcuts) - 1):
                                    p_val = (Decimal(0), Decimal(0))
                                    for q in range(tcuts[bi], tcuts[bi + 1]):
                                        p_val = _c_add(p_val, a_q[q])
                                    tsum = _c_add(tsum, p_val)
                                case_jh_err = max(case_jh_err, _c_abs(_c_sub(lhs, _c_add(jh, tsum))))

                        # Verify normalized_saddle_receiver (lowError = 0) on both I_tail and I_full
                        # Form B2 (I_full): w_norm = w / C_full, Z_norm = Z / C_full
                        Z_norm_full = _c_div(Z_val, C_full)
                        lhs_nf = _c_sub(_c_mul(Z_norm_full, target), (Decimal(1), Decimal(0)))
                        sad_nf = _c_div(_c_mul(_c_sub(target, H_q[qm]), D_full[1]), C_full)
                        ab_nf = _c_div(_c_mul(headP_Q, _c_sub(D_full[1], D_full[2])), C_full)
                        for q in range(2, qm):
                            ab_nf = _c_add(
                                ab_nf,
                                _c_div(_c_mul(_c_sub(H_q[qm], H_q[q]), _c_sub(D_full[q], D_full[q + 1])), C_full),
                            )
                        err_nf = _c_abs(_c_sub(lhs_nf, _c_add(ab_nf, sad_nf)))

                        # Form B1 (I_tail): w_norm = w / C_tail, Z_norm = D_tail[1] / C_tail
                        Z_norm_tail = _c_div(D_tail[1], C_tail)
                        lhs_nt = _c_sub(_c_mul(Z_norm_tail, target), (Decimal(1), Decimal(0)))
                        sad_nt = _c_div(saddle_term, C_tail)
                        ab_nt = _c_div(a_head, C_tail)
                        for q in range(2, qm):
                            ab_nt = _c_add(ab_nt, _c_div(a_q[q], C_tail))
                        err_nt = _c_abs(_c_sub(lhs_nt, _c_add(ab_nt, sad_nt)))

                        max_complete_err = max(max_complete_err, case_ce_err)
                        max_joint_err = max(max_joint_err, case_jh_err)
                        max_norm_err = max(max_norm_err, err_nf, err_nt)
                        ops.inc("decimal60_complete_error_checks")

                        sig_entries[f"{w_name}__{r_name}"] = {
                            "err_complete_error": fmt_sci(float(case_ce_err), 4),
                            "err_lowError_parity": fmt_sci(float(err_low), 4),
                            "err_jointHead_reassoc": fmt_sci(float(case_jh_err), 4),
                            "err_norm_full_low0": fmt_sci(float(err_nf), 4),
                            "err_norm_tail_low0": fmt_sci(float(err_nt), 4),
                            "R_ball": fmt_dec(float(_c_abs(lhs)), 10),
                            "abs_headP_G2": fmt_dec(float(_c_abs(a_head)), 10),
                            "abs_totalSaddle": fmt_dec(float(_c_abs(total_saddle)), 10),
                            "abs_jointHead_q0_2": fmt_dec(float(_c_abs(_c_add(a_head, total_saddle))), 10),
                            "abs_C_full": fmt_dec(float(_c_abs(C_full)), 10),
                            "R_ball_norm_full": fmt_dec(float(_c_abs(lhs_nf)), 10),
                        }
                per_sig[f"sig_{sig_lbl}"] = sig_entries
            out_cases[h_lbl] = {
                "k_hor": k_hor,
                "X_strict": x0,
                "X_end": xe,
                "S_end": se,
                "q_max": qm,
                "sigmas": per_sig,
            }

    all_under_1e50 = (
        max_complete_err < Decimal("1e-50")
        and max_low_parity_err < Decimal("1e-50")
        and max_joint_err < Decimal("1e-50")
        and max_norm_err < Decimal("1e-50")
    )
    return {
        "precision_digits": prec,
        "max_complete_error": fmt_sci(float(max_complete_err), 4),
        "max_lowError_parity_error": fmt_sci(float(max_low_parity_err), 4),
        "max_jointHead_reassoc_error": fmt_sci(float(max_joint_err), 4),
        "max_normalized_low0_error": fmt_sci(float(max_norm_err), 4),
        "all_under_1e_50": all_under_1e50,
        "cases": out_cases,
    }


# ---------------------------------------------------------------------------
# 2. High-Height Native Zeta Engine (Saddle-Bisected Tilted Mellin AFE)
# ---------------------------------------------------------------------------

_LOG_CACHE: List[float] = [0.0] + [math.log(n) for n in range(1, 4097)]


def _get_log_int(n: int) -> float:
    cur = len(_LOG_CACHE)
    if n >= cur:
        for k in range(cur, n + 1):
            _LOG_CACHE.append(math.log(float(k)))
    return _LOG_CACHE[n]


def log_gamma_complex(z: complex) -> complex:
    log_acc = 0.0j
    cur = z
    while cur.real < 12.0:
        log_acc += cmath.log(cur)
        cur += 1.0
    inv_z = 1.0 / cur
    inv_z2 = inv_z * inv_z
    poly = 0.0j
    p = inv_z
    for coeff in STIRLING_COEFFS:
        poly += coeff * p
        p *= inv_z2
    return (cur - 0.5) * cmath.log(cur) - cur + HALF_LOG_2PI + poly - log_acc


def riemann_siegel_theta(t: float) -> float:
    return log_gamma_complex(complex(0.25, 0.5 * t)).imag - 0.5 * t * LOG_PI


def chi_factor(s: complex) -> complex:
    lg = (s - 0.5) * LOG_PI + log_gamma_complex(0.5 * (1.0 - s)) - log_gamma_complex(0.5 * s)
    return cmath.exp(lg)


class NativeTiltedMellinZeta:
    """Zero-table native Riemann zeta(s) engine accurate to <= 1e-12 through t = 50,000."""

    PROFILES: Dict[str, Tuple[float, float, float, float]] = {
        "fast_scan": (0.025, 1.60, 0.28, 36.0),
        "primary": (0.015, 1.50, 0.22, 42.0),
        "cross_check": (0.024, 1.25, 0.19, 42.0),
    }

    def __init__(self, ops: OpCounter) -> None:
        self.ops = ops
        self._b_even = [float(b) for b in _bernoulli_even_q(12)]

    def _zeta_em_low(self, s: complex, n_cut: int = 48) -> complex:
        N = max(n_cut, int(abs(s.imag) * 0.65) + 36)
        acc = 0.0j
        for n in range(1, N):
            acc += n ** (-s)
        ns = N ** (-s)
        acc += 0.5 * ns + (N * ns) / (s - 1.0)
        term = s * ns / float(N)
        inv_n2 = 1.0 / float(N * N)
        fact = 2.0
        for k, b2k in enumerate(self._b_even, start=1):
            acc += (b2k / fact) * term
            term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
            fact *= float((2 * k + 1) * (2 * k + 2))
        return acc

    def _split_components(
        self, s: complex, profile: str, critical_half_only: bool = False
    ) -> Tuple[complex, complex, complex]:
        alpha, c_shift, h, decay_cut = self.PROFILES[profile]
        t = s.imag
        y_max = math.sqrt(decay_cut / alpha)
        M = int(math.ceil(y_max / h))

        lg_s2 = log_gamma_complex(0.5 * s)
        lg_1ms2 = lg_s2.conjugate() if critical_half_only else log_gamma_complex(0.5 * (1.0 - s))

        n0 = math.sqrt(max(t, 1.0) / TWO_PI)
        n_split = int(math.floor(n0))
        ratio = math.exp(math.sqrt(decay_cut * 4.0 * alpha))
        N_hi = max(16, int(math.ceil(n0 * ratio)) + 10)
        N_lo = min(n_split, max(0, int(math.floor(n0 / ratio)) - 2))

        fac = h / TWO_PI
        wLp: List[complex] = []
        wRp: List[complex] = []
        wLm: List[complex] = []
        wRm: List[complex] = []
        for j in range(-M, M + 1):
            y = j * h
            wR = complex(c_shift, y)
            wL = complex(-c_shift, y)
            gwRp = cmath.exp(complex(0.0, -PI_QUARTER) * wR + alpha * (wR * wR))
            gamRp = cmath.exp(log_gamma_complex(0.5 * (s + wR)) - lg_s2 - 0.5 * wR * LOG_PI)
            wRp.append(fac * gamRp * gwRp / wR)
            gwLp = cmath.exp(complex(0.0, -PI_QUARTER) * wL + alpha * (wL * wL))
            gamLp = cmath.exp(log_gamma_complex(0.5 * (s + wL)) - lg_s2 - 0.5 * wL * LOG_PI)
            wLp.append(fac * gamLp * gwLp / wL)
            if not critical_half_only:
                gwRm = cmath.exp(complex(0.0, +PI_QUARTER) * wR + alpha * (wR * wR))
                gamRm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wR)) - lg_1ms2 - 0.5 * wR * LOG_PI)
                wRm.append(fac * gamRm * gwRm / wR)
                gwLm = cmath.exp(complex(0.0, +PI_QUARTER) * wL + alpha * (wL * wL))
                gamLm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wL)) - lg_1ms2 - 0.5 * wL * LOG_PI)
                wLm.append(fac * gamLm * gwLm / wL)

        sum_p = 0.0j
        sum_m = 0.0j
        one_m_s = 1.0 - s

        for n in range(1, N_lo + 1):
            ln_n = _get_log_int(n)
            sum_p += cmath.exp(-s * ln_n)
            if not critical_half_only:
                sum_m += cmath.exp(-one_m_s * ln_n)

        for n in range(N_lo + 1, n_split + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wLp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wLp[M + k] * cur + wLp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (1.0 + math.exp(c_shift * ln_n) * vp)
            else:
                vm = wLm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wLp[M + k] * cur + wLp[M - k] * cc
                    vm += wLm[M + k] * cur + wLm[M - k] * cc
                npc = math.exp(c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (1.0 + npc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (1.0 + npc * vm)

        for n in range(n_split + 1, N_hi + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wRp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wRp[M + k] * cur + wRp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (math.exp(-c_shift * ln_n) * vp)
            else:
                vm = wRm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wRp[M + k] * cur + wRp[M - k] * cc
                    vm += wRm[M + k] * cur + wRm[M - k] * cc
                nmc = math.exp(-c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (nmc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (nmc * vm)

        if critical_half_only:
            sum_m = sum_p.conjugate()

        log_pref = 0.5 * s * LOG_PI - lg_s2
        arg1 = log_pref + complex(0.0, PI_QUARTER) * s + alpha * (s * s)
        arg2 = log_pref - complex(0.0, PI_QUARTER) * one_m_s + alpha * (one_m_s * one_m_s)
        p1 = cmath.exp(arg1) / s if arg1.real > -700.0 else 0.0j
        p2 = cmath.exp(arg2) / one_m_s if arg2.real > -700.0 else 0.0j
        return sum_p, sum_m, (p1 + p2)

    def zeta(self, s: complex, profile: str = "primary") -> complex:
        self.ops.inc("tilted_mellin_zeta_evals")
        if s.imag < 0.0:
            return self.zeta(s.conjugate(), profile=profile).conjugate()
        if s.imag < 150.0:
            n_cut = 48 if profile == "primary" else (64 if profile == "cross_check" else 36)
            return self._zeta_em_low(s, n_cut=n_cut)
        if abs(s.real - 0.5) < 1e-15:
            sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=True)
            return sp_val + chi_factor(s) * sm_val - pole_corr
        sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=False)
        return sp_val + chi_factor(s) * sm_val - pole_corr

    def hardy_Z(self, t: float, profile: str = "fast_scan") -> float:
        self.ops.inc("hardy_Z_native_evals")
        s = complex(0.5, t)
        rot = cmath.exp(complex(0.0, riemann_siegel_theta(t)))
        if t < 150.0:
            n_cut = 48 if profile == "primary" else 36
            return (rot * self._zeta_em_low(s, n_cut=n_cut)).real
        sp_val, _, pole_corr = self._split_components(s, profile, critical_half_only=True)
        return 2.0 * (rot * sp_val).real - (rot * pole_corr).real

    def locate_native_zero(self, t_start: float, step: float = 0.08, max_steps: int = 80) -> Dict[str, str]:
        t0 = t_start
        z0 = self.hardy_Z(t0, "fast_scan")
        bracket = None
        for _ in range(max_steps):
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                bracket = (t0, t1, z0)
                break
            t0, z0 = t1, z1
        if bracket is None:
            raise RuntimeError(f"No Hardy-Z sign change from {t_start}")
        a, b, za = bracket
        for _ in range(48):
            mid = 0.5 * (a + b)
            zm = self.hardy_Z(mid, "primary")
            if za * zm <= 0.0:
                b = mid
            else:
                a, za = mid, zm
        t_star = 0.5 * (a + b)
        zp = self.zeta(complex(0.5, t_star), "primary")
        za_chk = self.zeta(complex(0.5, t_star), "cross_check")
        self.ops.inc("native_critical_zeros_located")
        return {
            "scan_start": fmt_dec(t_start, 6),
            "t_zero_native": fmt_dec(t_star, 12),
            "abs_zeta_primary": fmt_sci(abs(zp), 4),
            "contour_cross_check_diff": fmt_sci(abs(zp - za_chk), 4),
        }


# ---------------------------------------------------------------------------
# 3. C++17 Space-#1 + #171 Exact Joint Abel-Saddle Kernel (in `/tmp/v332_rh_joint_abel_saddle/`)
# ---------------------------------------------------------------------------

CPP_KERNEL_SOURCE = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using cpx = std::complex<long double>;
static constexpr long double TWO_PI_L = 6.283185307179586476925286766559005768L;

#pragma pack(push, 1)
struct CardinalSpineRecord {
    uint32_t x, y_owner, z_owner_cof, gpf, z_gpf_cof, y_square, z_square;
    uint32_t sqrt_peeled_div, sqrt_quot_shear, rsc_R, rsc_S, rsc_C, abs_D, abs_T, tau_count, whole_base_H;
    uint8_t small_omega, big_omega, active_sqrt_owners, species14_id, native8_id, pseudo9_id, newton_ch3, chi4_code;
    uint8_t mod30, mod210, flags, coprime_mask_19up, flog_val, plog_val, dyadic_bitlen, padic_23;
};
#pragma pack(pop)
static_assert(sizeof(CardinalSpineRecord) == 80, "80 bytes");

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2) return (uint32_t)n;
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return (uint32_t)x;
}

static constexpr uint64_t FACT_MARKS[14] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL, 6227020800ULL
};
static constexpr uint64_t PRIM_MARKS[12] = {
    1ULL, 2ULL, 6ULL, 30ULL, 210ULL, 2310ULL, 30030ULL,
    510510ULL, 9699690ULL, 223092870ULL, 6469693230ULL, 200560490130ULL
};

struct RungData {
    uint64_t mk, mk1;
    long double kf, w, inv_w, a, b, ab;
};

static inline RungData make_rung(const uint64_t* marks, int k) {
    RungData rd;
    rd.mk = marks[k];
    rd.mk1 = marks[k + 1];
    rd.kf = (long double)k;
    rd.w = (long double)(marks[k + 1] - marks[k]);
    long double v = (long double)(marks[k + 2] - marks[k + 1]);
    rd.inv_w = 1.0L / rd.w;
    rd.a = 1.0L / (rd.w * (2.0L * rd.w - 1.0L));
    rd.b = (2.0L * v - 2.0L * rd.w - 1.0L) / (rd.w * (2.0L * v - 1.0L));
    rd.ab = rd.a * rd.b;
    return rd;
}

static inline int find_rung_idx(const uint64_t* marks, int n_marks, uint64_t x) {
    int lo = 0, hi = n_marks;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (marks[mid] <= x) lo = mid + 1;
        else hi = mid;
    }
    return lo - 1;
}

static inline long double eval_fast_rung(const RungData& r0, const RungData& r1, uint64_t x) {
    const RungData& rd = (x < r0.mk1) ? r0 : r1;
    long double s = (long double)(x - rd.mk);
    long double wm = rd.w - s;
    return rd.kf + s * rd.inv_w + (rd.ab * s * wm) / (rd.a * s + rd.b * wm);
}

struct RampEval {
    uint64_t X0, Xe, W;
    double inv_W;
    RungData f_r0, f_r1;
    long double f0, inv_df;

    void init(uint64_t x0, uint64_t xe) {
        X0 = x0; Xe = xe; W = xe - x0;
        inv_W = 1.0 / (double)W;
        int fk0 = find_rung_idx(FACT_MARKS, 14, X0);
        int fk1 = find_rung_idx(FACT_MARKS, 14, Xe);
        f_r0 = make_rung(FACT_MARKS, fk0);
        f_r1 = make_rung(FACT_MARKS, fk1);
        f0 = eval_fast_rung(f_r0, f_r1, X0);
        long double fe = eval_fast_rung(f_r0, f_r1, Xe);
        inv_df = 1.0L / (fe - f0);
    }

    inline void eval_ramp(uint64_t n, double out[2]) const {
        double u_lin = (double)(n - X0) * inv_W;
        double u_f = (double)((eval_fast_rung(f_r0, f_r1, n) - f0) * inv_df);
        double ul3 = u_lin * u_lin * u_lin;
        out[0] = 1.0 - ul3 * (10.0 - 15.0 * u_lin + 6.0 * u_lin * u_lin);
        out[1] = 1.0 - u_f;
    }
};

static inline long double cos_angle(const cpx& a, const cpx& b) {
    long double na = std::abs(a), nb = std::abs(b);
    if (na <= 1e-30L || nb <= 1e-30L) return 0.0L;
    long double v = (a * std::conj(b)).real() / (na * nb);
    if (v > 1.0L) v = 1.0L;
    if (v < -1.0L) v = -1.0L;
    return v;
}

static constexpr int N_SIG = 4;
static constexpr int N_W = 2;
static const char* SIG_NAMES[N_SIG] = {"0.505", "0.52", "0.55", "0.60"};
static const double SIG_VALS[N_SIG] = {0.505, 0.52, 0.55, 0.60};
static const char* W_NAMES[N_W] = {"w5", "w_fLogQ_conv"};
static const uint32_t Q0_LIST[5] = {2U, 6U, 30U, 210U, 900U};

static std::vector<uint32_t> build_cuts(int scheme_id, uint32_t q_lo, uint32_t Q_max) {
    std::vector<uint32_t> cuts;
    if (q_lo >= Q_max) {
        cuts.push_back(Q_max);
        return cuts;
    }
    cuts.push_back(q_lo);
    if (scheme_id == 0) { // wave_W900
        for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q_max; k += 900U) cuts.push_back(k);
    } else if (scheme_id == 1) { // wave_W36
        for (uint32_t k = (q_lo / 36U + 1U) * 36U; k < Q_max; k += 36U) cuts.push_back(k);
    } else if (scheme_id == 2) { // fLogQ_rung
        for (int i = 0; i < 14; ++i) {
            if (FACT_MARKS[i] > q_lo && FACT_MARKS[i] < Q_max) cuts.push_back((uint32_t)FACT_MARKS[i]);
        }
    } else if (scheme_id == 3) { // pLogQ_rung
        for (int i = 0; i < 12; ++i) {
            if (PRIM_MARKS[i] > q_lo && PRIM_MARKS[i] < Q_max) cuts.push_back((uint32_t)PRIM_MARKS[i]);
        }
    } else if (scheme_id == 4) { // dyadic
        for (uint32_t k = 4U; k < Q_max; k <<= 1) {
            if (k > q_lo) cuts.push_back(k);
        }
    }
    cuts.push_back(Q_max);
    return cuts;
}

static const char* SCHEME_NAMES[4] = {"wave_W900", "wave_W36", "fLogQ_rung", "pLogQ_rung"};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::string s1_dir = argv[1];
    uint32_t max_N = (uint32_t)std::stoul(argv[2]);
    const uint32_t SPACE1_LIM = 10000000U;
    uint32_t load_s1 = std::min(max_N, SPACE1_LIM);

    std::vector<uint32_t> y_own(max_N + 1, 0), z_cof(max_N + 1, 0);
    std::vector<int8_t> mu(max_N + 1, 0), lam(max_N + 1, 0);

    uint64_t dt2_err = 0, s1_rows = 0;
    {
        std::ifstream fin(s1_dir + "/cardinal_spine.bin", std::ios::binary);
        if (!fin) return 3;
        const size_t CHUNK = 1 << 16;
        std::vector<CardinalSpineRecord> buf(CHUNK);
        uint32_t pos = 0;
        while (pos <= load_s1) {
            size_t want = std::min<size_t>(CHUNK, (size_t)(load_s1 - pos + 1));
            fin.read(reinterpret_cast<char*>(buf.data()), want * sizeof(CardinalSpineRecord));
            for (size_t i = 0; i < want; ++i) {
                const auto& r = buf[i];
                uint32_t x = r.x;
                if (x == 0) continue;
                ++s1_rows;
                y_own[x] = r.y_owner;
                z_cof[x] = r.z_owner_cof;
                if ((uint64_t)r.abs_D * (uint64_t)r.abs_T * (uint64_t)r.abs_T != (uint64_t)x) ++dt2_err;
                int8_t lv = (r.big_omega & 1) ? -1 : 1;
                lam[x] = lv;
                mu[x] = (r.abs_T == 1) ? lv : 0;
            }
            pos += (uint32_t)want;
        }
    }

    uint32_t bank_used = 0, ext_check_err = 0;
    uint64_t ext_rows = 0;
    if (max_N > SPACE1_LIM) {
        uint32_t sq_lim = isqrt_u64(max_N);
        std::ifstream fpb(s1_dir + "/prime_bank.bin", std::ios::binary);
        if (!fpb) return 4;
        std::vector<uint32_t> bank;
        uint32_t p = 0;
        while (fpb.read(reinterpret_cast<char*>(&p), 4)) {
            if (p > sq_lim) break;
            bank.push_back(p);
        }
        bank_used = (uint32_t)bank.size();
        uint64_t lo = (uint64_t)SPACE1_LIM + 1ULL;
        for (uint32_t q : bank) {
            uint64_t start = std::max<uint64_t>((uint64_t)q * q, ((lo + q - 1ULL) / q) * q);
            for (uint64_t m = start; m <= max_N; m += q) {
                if (y_own[m] == 0) y_own[m] = q;
            }
        }
        for (uint32_t x = SPACE1_LIM + 1U; x <= max_N; ++x) {
            ++ext_rows;
            uint32_t q = y_own[x];
            if (q == 0) { y_own[x] = x; z_cof[x] = 1; lam[x] = -1; mu[x] = -1; }
            else {
                uint32_t c = x / q;
                z_cof[x] = c;
                lam[x] = -lam[c];
                mu[x] = (c % q == 0) ? 0 : (int8_t)(-mu[c]);
            }
        }
        uint32_t cks[8] = {10000019U, 10000020U, 12345679U, 15211559U, 15836420U, 20000003U, 23754629U, max_N};
        for (uint32_t x : cks) {
            if (x <= SPACE1_LIM || x > max_N) continue;
            uint32_t cur = x; int bo = 0; bool sqf = true;
            for (uint32_t q : bank) {
                if ((uint64_t)q * q > cur) break;
                int e = 0;
                while (cur % q == 0) { cur /= q; ++e; }
                if (e >= 2) sqf = false;
                bo += e;
            }
            if (cur > 1) ++bo;
            int8_t el = (bo & 1) ? -1 : 1;
            int8_t em = sqf ? el : 0;
            if (lam[x] != el || mu[x] != em) ++ext_check_err;
        }
    }

    std::printf("META %u %llu %llu %llu %u %u\n",
        max_N, (unsigned long long)s1_rows, (unsigned long long)ext_rows,
        (unsigned long long)dt2_err, bank_used, ext_check_err);

    // Multiplicative amplitude tables for sigma in {0.505, 0.520, 0.550, 0.600}
    std::vector<double> ph_re(max_N + 1, 0.0), ph_im(max_N + 1, 0.0);
    std::vector<double> amp505(max_N + 1, 0.0), amp005(max_N + 1, 0.0);
    amp505[1] = 1.0; amp005[1] = 1.0;
    for (uint32_t x = 2; x <= max_N; ++x) {
        uint32_t p = y_own[x];
        if (p == x) {
            amp505[x] = std::pow((double)x, -0.505);
            amp005[x] = std::pow((double)x, -0.005);
        } else {
            uint32_t c = z_cof[x];
            amp505[x] = amp505[p] * amp505[c];
            amp005[x] = amp005[p] * amp005[c];
        }
    }
    auto get_amps = [&](uint32_t x, double a[N_SIG]) {
        double a0 = amp505[x];
        double d1 = amp005[x];
        double d2 = d1 * d1;
        double d3 = d2 * d1;       // 0.015
        double d6 = d3 * d3;       // 0.030
        double d5 = d3 * d2;       // 0.025
        double d10 = d5 * d5;      // 0.050
        double a1 = a0 * d3;       // 0.520
        double a2 = a1 * d6;       // 0.550
        double a3 = a2 * d10;      // 0.600
        a[0] = a0; a[1] = a1; a[2] = a2; a[3] = a3;
    };

    std::string h_label;
    double t_val;
    while (std::cin >> h_label >> t_val) {
        cpx zs_arr[N_SIG], z2s_arr[N_SIG], r_px_arr[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            double zr, zi, z2r, z2i;
            std::cin >> zr >> zi >> z2r >> z2i;
            zs_arr[si] = cpx((long double)zr, (long double)zi);
            z2s_arr[si] = cpx((long double)z2r, (long double)z2i);
            r_px_arr[si] = zs_arr[si] / z2s_arr[si];
        }

        uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
        uint64_t X0 = k_hor * (k_hor + 1ULL);
        uint64_t W = X0 / 2ULL;
        uint64_t Xe = X0 + W;
        uint32_t Se = isqrt_u64(Xe);
        uint32_t Q_max = (uint32_t)(Xe / (uint64_t)(Se + 1U));

        ph_re[1] = 1.0; ph_im[1] = 0.0;
        for (uint32_t x = 2; x <= Xe; ++x) {
            uint32_t p = y_own[x];
            if (p == x) {
                long double ang = -(long double)t_val * std::log((long double)x);
                ph_re[x] = (double)std::cos(ang);
                ph_im[x] = (double)std::sin(ang);
            } else {
                uint32_t c = z_cof[x];
                double pr = ph_re[p], pi = ph_im[p], cr = ph_re[c], ci = ph_im[c];
                ph_re[x] = pr * cr - pi * ci;
                ph_im[x] = pr * ci + pi * cr;
            }
        }

        RampEval ramp;
        ramp.init(X0, Xe);

        std::vector<double> pq_r[N_SIG], pq_i[N_SIG], pq148_r[N_SIG], pq148_i[N_SIG];
        std::vector<double> pmu_r[N_SIG], pmu_i[N_SIG], plam_r[N_SIG], plam_i[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            pq_r[si].assign(Xe + 1, 0.0); pq_i[si].assign(Xe + 1, 0.0);
            pq148_r[si].assign(Xe + 1, 0.0); pq148_i[si].assign(Xe + 1, 0.0);
            pmu_r[si].assign(Xe + 1, 0.0); pmu_i[si].assign(Xe + 1, 0.0);
            plam_r[si].assign(Xe + 1, 0.0); plam_i[si].assign(Xe + 1, 0.0);
        }

        cpx Z_mu[N_SIG][N_W] = {}, Z_148[N_SIG][N_W] = {};
        cpx D1_mu[N_SIG][N_W] = {}, D1_148[N_SIG][N_W] = {};
        uint32_t q_sqf_active = 0;

        for (uint32_t x = 1; x <= Xe; ++x) {
            double av[N_SIG];
            get_amps(x, av);
            double pr = ph_re[x], pi = ph_im[x];
            bool sf = (mu[x] != 0);
            int8_t mv = mu[x], lv = lam[x];
            if (x >= 2 && x <= Q_max && sf) ++q_sqf_active;
            double wv[N_W];
            bool in_ramp = (x > X0 && x < Xe);
            if (in_ramp) ramp.eval_ramp(x, wv);

            for (int si = 0; si < N_SIG; ++si) {
                double xr = av[si] * pr, xi = av[si] * pi;
                pq_r[si][x] = pq_r[si][x - 1] + xr;
                pq_i[si][x] = pq_i[si][x - 1] + xi;
                pq148_r[si][x] = pq148_r[si][x - 1] + (sf ? xr : 0.0);
                pq148_i[si][x] = pq148_i[si][x - 1] + (sf ? xi : 0.0);
                double mr = (mv == 0) ? 0.0 : ((mv > 0) ? xr : -xr);
                double mi = (mv == 0) ? 0.0 : ((mv > 0) ? xi : -xi);
                double lr = (lv > 0) ? xr : -xr;
                double li = (lv > 0) ? xi : -xi;
                pmu_r[si][x] = pmu_r[si][x - 1] + mr;
                pmu_i[si][x] = pmu_i[si][x - 1] + mi;
                plam_r[si][x] = plam_r[si][x - 1] + lr;
                plam_i[si][x] = plam_i[si][x - 1] + li;

                cpx mt((long double)mr, (long double)mi), lt((long double)lr, (long double)li);
                if (x <= X0) {
                    for (int wi = 0; wi < N_W; ++wi) {
                        Z_mu[si][wi] += mt;
                        Z_148[si][wi] += lt;
                        if (x > Se) { D1_mu[si][wi] += mt; D1_148[si][wi] += lt; }
                    }
                } else if (in_ramp) {
                    for (int wi = 0; wi < N_W; ++wi) {
                        long double ww = (long double)wv[wi];
                        Z_mu[si][wi] += ww * mt;
                        Z_148[si][wi] += ww * lt;
                        if (x > Se) { D1_mu[si][wi] += ww * mt; D1_148[si][wi] += ww * lt; }
                    }
                }
            }
        }

        // Exact direct E_low for cross-checking Lean's `lowError` formula
        cpx E_low_mu[N_SIG][N_W] = {}, E_low_148[N_SIG][N_W] = {};
        for (uint32_t d = 1; d <= Se; ++d) {
            uint32_t q_x = (uint32_t)(X0 / d);
            uint32_t q_e = (uint32_t)((Xe - 1ULL) / d);
            double in_mu_r[N_SIG][N_W], in_mu_i[N_SIG][N_W];
            double in_148_r[N_SIG][N_W], in_148_i[N_SIG][N_W];
            for (int si = 0; si < N_SIG; ++si) {
                double br = pq_r[si][q_x], bi = pq_i[si][q_x];
                double b148r = pq148_r[si][q_x], b148i = pq148_i[si][q_x];
                for (int wi = 0; wi < N_W; ++wi) {
                    in_mu_r[si][wi] = br; in_mu_i[si][wi] = bi;
                    in_148_r[si][wi] = b148r; in_148_i[si][wi] = b148i;
                }
            }
            for (uint32_t q = q_x + 1; q <= q_e; ++q) {
                double wv[N_W];
                ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                double qa[N_SIG];
                get_amps(q, qa);
                double pr = ph_re[q], pi = ph_im[q];
                bool sf_q = (mu[q] != 0);
                for (int si = 0; si < N_SIG; ++si) {
                    double qr = qa[si] * pr, qi = qa[si] * pi;
                    for (int wi = 0; wi < N_W; ++wi) {
                        double ww = wv[wi];
                        in_mu_r[si][wi] += ww * qr;
                        in_mu_i[si][wi] += ww * qi;
                        if (sf_q) {
                            in_148_r[si][wi] += ww * qr;
                            in_148_i[si][wi] += ww * qi;
                        }
                    }
                }
            }
            double da[N_SIG];
            get_amps(d, da);
            double dpr = ph_re[d], dpi = ph_im[d];
            int8_t mv = mu[d], lv = lam[d];
            for (int si = 0; si < N_SIG; ++si) {
                cpx dms((long double)(da[si] * dpr), (long double)(da[si] * dpi));
                cpx mt = (mv == 0) ? cpx(0.0L) : ((mv > 0) ? dms : -dms);
                cpx lt = (lv > 0) ? dms : -dms;
                for (int wi = 0; wi < N_W; ++wi) {
                    if (mv != 0) E_low_mu[si][wi] += mt * (zs_arr[si] - cpx((long double)in_mu_r[si][wi], (long double)in_mu_i[si][wi]));
                    E_low_148[si][wi] += lt * (r_px_arr[si] - cpx((long double)in_148_r[si][wi], (long double)in_148_i[si][wi]));
                }
            }
        }

        // Exact D_tail[q] (I = [Se+1, Xe]) AND D_full[q] (I_full = [1, Xe]) for q = 1..Q_max
        std::vector<cpx> Dt_mu[N_SIG][N_W], Dt_148[N_SIG][N_W];
        std::vector<cpx> Df_mu[N_SIG][N_W], Df_148[N_SIG][N_W];
        for (int si = 0; si < N_SIG; ++si) {
            for (int wi = 0; wi < N_W; ++wi) {
                Dt_mu[si][wi].assign(Q_max + 1, 0.0L);
                Dt_148[si][wi].assign(Q_max + 1, 0.0L);
                Df_mu[si][wi].assign(Q_max + 1, 0.0L);
                Df_148[si][wi].assign(Q_max + 1, 0.0L);
                Dt_mu[si][wi][1] = D1_mu[si][wi];
                Dt_148[si][wi][1] = D1_148[si][wi];
                Df_mu[si][wi][1] = Z_mu[si][wi];
                Df_148[si][wi][1] = Z_148[si][wi];
            }
        }
        for (uint32_t q = 2; q <= Q_max; ++q) {
            // Tail part: d in (Se, Xe/q]
            uint32_t d_x = std::max(Se, (uint32_t)(X0 / q));
            uint32_t d_e = std::max(Se, (uint32_t)((Xe - 1ULL) / q));
            double acc_mu_r[N_SIG][N_W], acc_mu_i[N_SIG][N_W];
            double acc_148_r[N_SIG][N_W], acc_148_i[N_SIG][N_W];
            for (int si = 0; si < N_SIG; ++si) {
                double bmr = pmu_r[si][d_x] - pmu_r[si][Se], bmi = pmu_i[si][d_x] - pmu_i[si][Se];
                double blr = plam_r[si][d_x] - plam_r[si][Se], bli = plam_i[si][d_x] - plam_i[si][Se];
                for (int wi = 0; wi < N_W; ++wi) {
                    acc_mu_r[si][wi] = bmr; acc_mu_i[si][wi] = bmi;
                    acc_148_r[si][wi] = blr; acc_148_i[si][wi] = bli;
                }
            }
            for (uint32_t d = d_x + 1; d <= d_e; ++d) {
                double wv[N_W];
                ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                double da[N_SIG];
                get_amps(d, da);
                double pr = ph_re[d], pi = ph_im[d];
                double lsgn = (lam[d] > 0) ? 1.0 : -1.0;
                bool sf_d = (mu[d] != 0);
                for (int si = 0; si < N_SIG; ++si) {
                    double lr = lsgn * da[si] * pr, li = lsgn * da[si] * pi;
                    for (int wi = 0; wi < N_W; ++wi) {
                        double ww = wv[wi];
                        acc_148_r[si][wi] += ww * lr;
                        acc_148_i[si][wi] += ww * li;
                        if (sf_d) {
                            acc_mu_r[si][wi] += ww * lr;
                            acc_mu_i[si][wi] += ww * li;
                        }
                    }
                }
            }
            // Low part: d in [1, Se]
            uint32_t dl_x = std::min(Se, (uint32_t)(X0 / q));
            uint32_t dl_e = std::min(Se, (uint32_t)((Xe - 1ULL) / q));
            double lo_mu_r[N_SIG][N_W], lo_mu_i[N_SIG][N_W];
            double lo_148_r[N_SIG][N_W], lo_148_i[N_SIG][N_W];
            for (int si = 0; si < N_SIG; ++si) {
                double bmr = pmu_r[si][dl_x], bmi = pmu_i[si][dl_x];
                double blr = plam_r[si][dl_x], bli = plam_i[si][dl_x];
                for (int wi = 0; wi < N_W; ++wi) {
                    lo_mu_r[si][wi] = bmr; lo_mu_i[si][wi] = bmi;
                    lo_148_r[si][wi] = blr; lo_148_i[si][wi] = bli;
                }
            }
            for (uint32_t d = dl_x + 1; d <= dl_e; ++d) {
                double wv[N_W];
                ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                double da[N_SIG];
                get_amps(d, da);
                double pr = ph_re[d], pi = ph_im[d];
                double lsgn = (lam[d] > 0) ? 1.0 : -1.0;
                bool sf_d = (mu[d] != 0);
                for (int si = 0; si < N_SIG; ++si) {
                    double lr = lsgn * da[si] * pr, li = lsgn * da[si] * pi;
                    for (int wi = 0; wi < N_W; ++wi) {
                        double ww = wv[wi];
                        lo_148_r[si][wi] += ww * lr;
                        lo_148_i[si][wi] += ww * li;
                        if (sf_d) {
                            lo_mu_r[si][wi] += ww * lr;
                            lo_mu_i[si][wi] += ww * li;
                        }
                    }
                }
            }
            for (int si = 0; si < N_SIG; ++si) {
                for (int wi = 0; wi < N_W; ++wi) {
                    cpx dt_m((long double)acc_mu_r[si][wi], (long double)acc_mu_i[si][wi]);
                    cpx dt_l((long double)acc_148_r[si][wi], (long double)acc_148_i[si][wi]);
                    cpx dl_m((long double)lo_mu_r[si][wi], (long double)lo_mu_i[si][wi]);
                    cpx dl_l((long double)lo_148_r[si][wi], (long double)lo_148_i[si][wi]);
                    Dt_mu[si][wi][q] = dt_m;
                    Dt_148[si][wi][q] = dt_l;
                    Df_mu[si][wi][q] = dt_m + dl_m;
                    Df_148[si][wi][q] = dt_l + dl_l;
                }
            }
        }

        bool emit_profiles_h = (h_label == "t_1000" || h_label == "t_15000" || h_label == "t_25000");

        for (int si = 0; si < N_SIG; ++si) {
            cpx zs = zs_arr[si], z2s = z2s_arr[si], r_px = r_px_arr[si];
            std::vector<cpx> pref_q(Q_max + 1, 0.0L), pref_q148(Q_max + 1, 0.0L);
            for (uint32_t q = 1; q <= Q_max; ++q) {
                pref_q[q] = cpx((long double)pq_r[si][q], (long double)pq_i[si][q]);
                pref_q148[q] = cpx((long double)pq148_r[si][q], (long double)pq148_i[si][q]);
            }
            cpx H_Q_mu = pref_q[Q_max], H_Q_148 = pref_q148[Q_max];
            long double arg_z2s = std::arg(z2s);

            std::printf("CELL %s %s %.6f %.3f %llu %llu %llu %u %u %u %.12Lf %.12Lf %.12Lf %.12Lf\n",
                h_label.c_str(), SIG_NAMES[si], t_val, SIG_VALS[si],
                (unsigned long long)k_hor, (unsigned long long)X0, (unsigned long long)Xe,
                Se, Q_max, q_sqf_active,
                std::abs(zs), std::abs(z2s), 1.0L / std::abs(z2s), arg_z2s);

            for (int wi = 0; wi < N_W; ++wi) {
                for (int ring = 0; ring < 2; ++ring) {
                    const bool is148 = (ring == 0); // 0: ring_148, 1: mu_ring
                    const char* rname = is148 ? "ring_148" : "mu_ring";
                    const auto& Dt = is148 ? Dt_148[si][wi] : Dt_mu[si][wi];
                    const auto& Df = is148 ? Df_148[si][wi] : Df_mu[si][wi];
                    const auto& Hv = is148 ? pref_q148 : pref_q;
                    const cpx HQ = is148 ? H_Q_148 : H_Q_mu;
                    const cpx headP_Q = HQ - 1.0L;
                    const cpx target = is148 ? r_px : zs;
                    const cpx Zv = is148 ? Z_148[si][wi] : Z_mu[si][wi];
                    const cpx El_dir = is148 ? E_low_148[si][wi] : E_low_mu[si][wi];

                    // Compute C_tail = sum_{q=1}^Q p(q) Dt[q] and C_full = sum_{q=1}^Q p(q) Df[q]
                    cpx C_tail(0.0L), C_full(0.0L);
                    for (uint32_t q = 1; q <= Q_max; ++q) {
                        if (is148 && mu[q] == 0) continue;
                        cpx pq = Hv[q] - Hv[q - 1];
                        C_tail += pq * Dt[q];
                        C_full += pq * Df[q];
                    }
                    cpx low_lean = (Zv - Dt[1]) * target + C_tail - 1.0L;
                    long double err_low_parity = std::abs(low_lean - El_dir);
                    cpx sad_term = (target - HQ) * Dt[1];
                    cpx tot_sad = sad_term + low_lean;

                    cpx a_head = headP_Q * (Dt[1] - Dt[2]);
                    std::vector<cpx> aq(Q_max, 0.0L);
                    cpx T_ab_int(0.0L);
                    long double L1_int_raw = 0.0L;
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        aq[q] = (HQ - Hv[q]) * (Dt[q] - Dt[q + 1]);
                        T_ab_int += aq[q];
                        L1_int_raw += std::abs(aq[q]);
                    }
                    cpx T_ab = a_head + T_ab_int;
                    cpx lhs = Zv * target - 1.0L;
                    long double err_ce = std::abs(lhs - (T_ab + tot_sad));
                    long double OFF1 = std::abs(a_head) + L1_int_raw + std::abs(tot_sad);
                    long double L1_ungrouped = std::abs(a_head) + L1_int_raw;

                    cpx jh2_sad = a_head + sad_term;
                    cpx jh2_tot = a_head + tot_sad;
                    cpx Z_lo = Zv - Dt[1];

                    std::printf("AUTOPSY %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le\n",
                        W_NAMES[wi], rname,
                        std::abs(target), std::abs(HQ), std::abs(headP_Q), std::abs(target - HQ),
                        std::abs(Zv), std::abs(Z_lo), std::abs(Dt[1]), std::abs(Dt[2]), std::abs(Dt[1] - Dt[2]),
                        std::abs(a_head), std::abs(T_ab_int), std::abs(T_ab),
                        std::abs(sad_term), std::abs(low_lean), std::abs(tot_sad),
                        std::abs(lhs), (Zv * target).real(),
                        std::abs(jh2_sad), std::abs(jh2_tot),
                        cos_angle(T_ab, tot_sad),
                        cos_angle(a_head, tot_sad),
                        cos_angle(a_head, sad_term),
                        cos_angle(T_ab_int, tot_sad),
                        cos_angle(a_head, T_ab_int),
                        cos_angle(sad_term, low_lean),
                        OFF1, err_ce, err_low_parity);

                    // Emit OFF1_DETAIL for L1_ungrouped
                    std::printf("OFF1 %s %s %.12Lf %.12Lf\n", W_NAMES[wi], rname, L1_ungrouped, OFF1);

                    // Mechanism A: Schemes x (OFF2, q_0 in {2,6,30,210,900}, dual-end)
                    for (int sc = 0; sc < 4; ++sc) {
                        auto base_cuts = build_cuts(sc, 2U, Q_max);
                        int B = (int)base_cuts.size() - 1;
                        std::vector<cpx> pkts(B, 0.0L);
                        long double sum_pkt_abs = 0.0L;
                        long double sum_outer_abs = 0.0L;
                        long double sum_inner_abs = 0.0L;
                        for (int bi = 0; bi < B; ++bi) {
                            uint32_t l = base_cuts[bi], r = base_cuts[bi + 1];
                            cpx ps(0.0L);
                            for (uint32_t q = l; q < r; ++q) ps += aq[q];
                            pkts[bi] = ps;
                            sum_pkt_abs += std::abs(ps);
                            // Exact outerStep = (H_Q - H_{l-1}) * (Dt[l] - Dt[r])
                            cpx outer_s = (HQ - Hv[l - 1]) * (Dt[l] - Dt[r]);
                            cpx inner_s = ps - outer_s;
                            sum_outer_abs += std::abs(outer_s);
                            sum_inner_abs += std::abs(inner_s);
                        }
                        long double grp_norm = std::abs(a_head) + sum_pkt_abs;
                        long double off2_ball = grp_norm + std::abs(tot_sad);
                        long double off2_split = std::abs(a_head) + sum_outer_abs + sum_inner_abs + std::abs(tot_sad);

                        // Dual-end variants on base_cuts
                        long double b_first = off2_ball, b_last = off2_ball, b_ends = off2_ball;
                        long double abs_ends_core = 0.0L, mid_L1 = 0.0L;
                        long double b_ends_no_sad = grp_norm;
                        if (B == 0) {
                            b_first = b_last = b_ends = std::abs(lhs);
                            abs_ends_core = std::abs(lhs);
                            mid_L1 = 0.0L;
                            b_ends_no_sad = std::abs(a_head) + std::abs(tot_sad);
                        } else if (B == 1) {
                            b_first = b_last = b_ends = std::abs(a_head + pkts[0] + tot_sad);
                            abs_ends_core = b_ends;
                            mid_L1 = 0.0L;
                            b_ends_no_sad = std::abs(a_head + pkts[0]) + std::abs(tot_sad);
                        } else {
                            long double tail_after0 = sum_pkt_abs - std::abs(pkts[0]);
                            long double head_before_last = sum_pkt_abs - std::abs(pkts[B - 1]);
                            mid_L1 = sum_pkt_abs - std::abs(pkts[0]) - std::abs(pkts[B - 1]);
                            b_first = std::abs(a_head + pkts[0] + tot_sad) + tail_after0;
                            b_last = std::abs(a_head + pkts[B - 1] + tot_sad) + head_before_last;
                            cpx ends_core = a_head + pkts[0] + pkts[B - 1] + tot_sad;
                            abs_ends_core = std::abs(ends_core);
                            b_ends = abs_ends_core + mid_L1;
                            b_ends_no_sad = std::abs(a_head + pkts[0] + pkts[B - 1]) + mid_L1 + std::abs(tot_sad);
                        }

                        std::printf("SCHEME %s %s %s %d %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                            W_NAMES[wi], rname, SCHEME_NAMES[sc], B,
                            grp_norm, off2_ball, off2_split,
                            b_first, b_last, b_ends, abs_ends_core, mid_L1, b_ends_no_sad);

                        for (int qi = 0; qi < 5; ++qi) {
                            uint32_t q0 = Q0_LIST[qi];
                            uint32_t q0_eff = std::min(q0, Q_max);
                            cpx jh = a_head + tot_sad;
                            for (uint32_t q = 2; q < q0_eff; ++q) jh += aq[q];
                            auto tcuts = build_cuts(sc, q0_eff, Q_max);
                            int M = (int)tcuts.size() - 1;
                            cpx tsum(0.0L);
                            long double tL1 = 0.0L;
                            for (int bi = 0; bi < M; ++bi) {
                                cpx ps(0.0L);
                                for (uint32_t q = tcuts[bi]; q < tcuts[bi + 1]; ++q) ps += aq[q];
                                tsum += ps;
                                tL1 += std::abs(ps);
                            }
                            long double err_j = std::abs((jh + tsum) - lhs);
                            long double bound_j = std::abs(jh) + tL1;
                            std::printf("JHEAD %s %s %s %u %u %d %.12Lf %.12Lf %.12Lf %.4Le\n",
                                W_NAMES[wi], rname, SCHEME_NAMES[sc],
                                q0, q0_eff, M, std::abs(jh), tL1, bound_j, err_j);
                        }
                    }

                    // Mechanism B: normalized_saddle_receiver (lowError = 0 identically)
                    // Form B1: I_tail rescaled by C_tail
                    {
                        cpx inv_ct = 1.0L / C_tail;
                        cpx Z_nt = Dt[1] * inv_ct;
                        cpx lhs_nt = Z_nt * target - 1.0L;
                        cpx sad_nt = sad_term * inv_ct;
                        cpx ah_nt = a_head * inv_ct;
                        cpx Tab_nt = T_ab * inv_ct;
                        long double err_nt = std::abs(lhs_nt - (Tab_nt + sad_nt));
                        // Evaluate wave_W900 and fLogQ_rung
                        long double off2_w900 = 0.0L, jh2_w900 = 0.0L, jh900_w900 = 0.0L, ends_w900 = 0.0L;
                        long double off2_flog = 0.0L, jh2_flog = 0.0L, ends_flog = 0.0L;
                        for (int sc : {0, 2}) {
                            auto cuts = build_cuts(sc, 2U, Q_max);
                            int B = (int)cuts.size() - 1;
                            std::vector<cpx> pkts(B, 0.0L);
                            long double sum_p = 0.0L;
                            for (int bi = 0; bi < B; ++bi) {
                                cpx ps(0.0L);
                                for (uint32_t q = cuts[bi]; q < cuts[bi + 1]; ++q) ps += aq[q] * inv_ct;
                                pkts[bi] = ps;
                                sum_p += std::abs(ps);
                            }
                            long double off2_v = std::abs(ah_nt) + sum_p + std::abs(sad_nt);
                            long double jh2_v = std::abs(ah_nt + sad_nt) + sum_p;
                            long double ends_v = (B <= 1) ? std::abs(lhs_nt)
                                : (std::abs(ah_nt + pkts[0] + pkts[B - 1] + sad_nt) + (sum_p - std::abs(pkts[0]) - std::abs(pkts[B - 1])));
                            if (sc == 0) {
                                off2_w900 = off2_v; jh2_w900 = jh2_v; ends_w900 = ends_v;
                                uint32_t q0_eff = std::min(900U, Q_max);
                                cpx jh = ah_nt + sad_nt;
                                for (uint32_t q = 2; q < q0_eff; ++q) jh += aq[q] * inv_ct;
                                auto tc = build_cuts(0, q0_eff, Q_max);
                                long double tL1 = 0.0L;
                                for (size_t bi = 0; bi + 1 < tc.size(); ++bi) {
                                    cpx ps(0.0L);
                                    for (uint32_t q = tc[bi]; q < tc[bi + 1]; ++q) ps += aq[q] * inv_ct;
                                    tL1 += std::abs(ps);
                                }
                                jh900_w900 = std::abs(jh) + tL1;
                            } else {
                                off2_flog = off2_v; jh2_flog = jh2_v; ends_flog = ends_v;
                            }
                        }
                        std::printf("NORM_TAIL %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                            W_NAMES[wi], rname,
                            std::abs(C_tail), std::abs(lhs_nt), std::abs(Tab_nt), std::abs(sad_nt),
                            off2_w900, jh2_w900, jh900_w900, ends_w900,
                            off2_flog, jh2_flog, ends_flog, err_nt);
                    }

                    // Form B2: I_full = [1, Xe], Q = Q_max, rescaled by C_full (lowError = 0 identically!)
                    {
                        cpx inv_cf = 1.0L / C_full;
                        cpx Z_nf = Df[1] * inv_cf;
                        cpx lhs_nf = Z_nf * target - 1.0L;
                        cpx sad_nf = ((target - HQ) * Df[1]) * inv_cf;
                        cpx ah_nf = (headP_Q * (Df[1] - Df[2])) * inv_cf;
                        std::vector<cpx> aqf(Q_max, 0.0L);
                        cpx Tab_int_nf(0.0L);
                        long double L1_int_nf = 0.0L;
                        for (uint32_t q = 2; q < Q_max; ++q) {
                            aqf[q] = ((HQ - Hv[q]) * (Df[q] - Df[q + 1])) * inv_cf;
                            Tab_int_nf += aqf[q];
                            L1_int_nf += std::abs(aqf[q]);
                        }
                        cpx Tab_nf = ah_nf + Tab_int_nf;
                        long double err_nf = std::abs(lhs_nf - (Tab_nf + sad_nf));
                        long double off1_nf = std::abs(ah_nf) + L1_int_nf + std::abs(sad_nf);

                        std::printf("NORM_FULL_CORE %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                            W_NAMES[wi], rname,
                            std::abs(C_full), std::abs(C_full - 1.0L),
                            std::abs(lhs_nf), (Z_nf * target).real(),
                            std::abs(ah_nf), std::abs(Tab_int_nf), std::abs(Tab_nf), std::abs(sad_nf),
                            std::abs(ah_nf + sad_nf),
                            cos_angle(Tab_nf, sad_nf), cos_angle(ah_nf, sad_nf),
                            err_nf);

                        for (int sc = 0; sc < 4; ++sc) {
                            auto cuts = build_cuts(sc, 2U, Q_max);
                            int B = (int)cuts.size() - 1;
                            std::vector<cpx> pkts(B, 0.0L);
                            long double sum_p = 0.0L, sum_out = 0.0L, sum_in = 0.0L;
                            for (int bi = 0; bi < B; ++bi) {
                                uint32_t l = cuts[bi], r = cuts[bi + 1];
                                cpx ps(0.0L);
                                for (uint32_t q = l; q < r; ++q) ps += aqf[q];
                                pkts[bi] = ps;
                                sum_p += std::abs(ps);
                                cpx outer_s = ((HQ - Hv[l - 1]) * (Df[l] - Df[r])) * inv_cf;
                                sum_out += std::abs(outer_s);
                                sum_in += std::abs(ps - outer_s);
                            }
                            long double grp_nf = std::abs(ah_nf) + sum_p;
                            long double off2_nf = grp_nf + std::abs(sad_nf);
                            long double off2_split_nf = std::abs(ah_nf) + sum_out + sum_in + std::abs(sad_nf);
                            long double b_ends = (B <= 1) ? std::abs(lhs_nf)
                                : (std::abs(ah_nf + pkts[0] + pkts[B - 1] + sad_nf) + (sum_p - std::abs(pkts[0]) - std::abs(pkts[B - 1])));

                            long double jh_bounds[5];
                            for (int qi = 0; qi < 5; ++qi) {
                                uint32_t q0_eff = std::min(Q0_LIST[qi], Q_max);
                                cpx jh = ah_nf + sad_nf;
                                for (uint32_t q = 2; q < q0_eff; ++q) jh += aqf[q];
                                auto tc = build_cuts(sc, q0_eff, Q_max);
                                long double tL1 = 0.0L;
                                for (size_t bi = 0; bi + 1 < tc.size(); ++bi) {
                                    cpx ps(0.0L);
                                    for (uint32_t q = tc[bi]; q < tc[bi + 1]; ++q) ps += aqf[q];
                                    tL1 += std::abs(ps);
                                }
                                jh_bounds[qi] = std::abs(jh) + tL1;
                            }
                            std::printf("NORM_FULL_SC %s %s %s %d %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                W_NAMES[wi], rname, SCHEME_NAMES[sc], B,
                                off1_nf, off2_nf, off2_split_nf,
                                jh_bounds[0], jh_bounds[1], jh_bounds[2], jh_bounds[3], jh_bounds[4], b_ends, grp_nf);
                        }
                    }

                    // Detailed per-tile |packet_b| profiles & 10-decile q-profile at t in {1000, 15000, 25000}, sig = 0.52
                    if (emit_profiles_h && si == 1) {
                        const int prof_schemes[4] = {0, 2, 3, 4}; // wave_W900, fLogQ_rung, pLogQ_rung, dyadic
                        const char* prof_names[4] = {"wave_W900", "fLogQ_rung", "pLogQ_rung", "dyadic"};
                        for (int pi = 0; pi < 4; ++pi) {
                            auto cuts = build_cuts(prof_schemes[pi], 2U, Q_max);
                            int B = (int)cuts.size() - 1;
                            cpx cum_p = a_head;
                            for (int bi = 0; bi < B; ++bi) {
                                uint32_t l = cuts[bi], r = cuts[bi + 1];
                                cpx ps(0.0L);
                                long double raw_l1 = 0.0L;
                                for (uint32_t q = l; q < r; ++q) {
                                    ps += aq[q];
                                    raw_l1 += std::abs(aq[q]);
                                }
                                cpx outer_s = (HQ - Hv[l - 1]) * (Dt[l] - Dt[r]);
                                cpx inner_s = ps - outer_s;
                                cum_p += ps;
                                long double rho_w = (raw_l1 > 1e-30L) ? (std::abs(ps) / raw_l1) : 1.0L;
                                std::printf("TILE %s %s %s %d %u %u %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                    W_NAMES[wi], rname, prof_names[pi], bi, l, r,
                                    std::abs(ps), std::abs(outer_s), std::abs(inner_s),
                                    cos_angle(outer_s, inner_s),
                                    cos_angle(ps, tot_sad),
                                    cos_angle(ps, a_head),
                                    std::abs(cum_p), std::abs(cum_p + tot_sad),
                                    raw_l1, rho_w);
                            }
                        }
                        // 10-decile q-profile of [2, Q_max)
                        uint32_t span = (Q_max > 2U) ? (Q_max - 2U) : 1U;
                        for (int di = 0; di < 10; ++di) {
                            uint32_t l = 2U + (uint32_t)(((uint64_t)di * span) / 10ULL);
                            uint32_t r = 2U + (uint32_t)(((uint64_t)(di + 1) * span) / 10ULL);
                            if (l >= r) continue;
                            cpx ds(0.0L);
                            long double dl1 = 0.0L;
                            for (uint32_t q = l; q < r; ++q) {
                                ds += aq[q];
                                dl1 += std::abs(aq[q]);
                            }
                            std::printf("DECILE %s %s %d %u %u %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                W_NAMES[wi], rname, di, l, r,
                                std::abs(ds), dl1, cos_angle(ds, tot_sad), cos_angle(ds, a_head));
                        }
                    }
                }
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
"""


def compile_and_run_cpp_probe(
    zeta_engine: NativeTiltedMellinZeta, ops: OpCounter
) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "probe_rh_joint_abel_saddle_kernel.cpp"
    bin_path = SCRATCH_DIR / "probe_rh_joint_abel_saddle_kernel"
    src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    max_k = max(int(math.ceil(t / TWO_PI)) for _, t in HEIGHTS)
    max_X0 = x_strict_horizon(max_k)
    max_Xe = (3 * max_X0) // 2

    stdin_lines: List[str] = []
    zeta_fe_max_err = 0.0
    for h_label, t_val in HEIGHTS:
        row_toks = [h_label, f"{t_val:.12f}"]
        for s_label, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_engine.zeta(s, "primary")
            z2s = zeta_engine.zeta(2.0 * s, "primary")
            if s_label == "0.52":
                z1ms = zeta_engine.zeta(1.0 - s, "primary")
                fe_err = abs(zs - chi_factor(s) * z1ms)
                if fe_err > zeta_fe_max_err:
                    zeta_fe_max_err = fe_err
            row_toks.extend(
                [f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"]
            )
        stdin_lines.append(" ".join(row_toks) + "\n")

    proc = subprocess.run(
        [str(bin_path), str(SPACE1_DIR), str(max_Xe)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, Any] = {}
    cells: Dict[str, Any] = {}
    cur_key = ""
    max_ce_err = 0.0
    max_low_err = 0.0
    max_jh_err = 0.0
    max_nt_err = 0.0
    max_nf_err = 0.0

    for line in proc.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == "META":
            meta = {
                "max_N": int(parts[1]),
                "space1_rows_verified": int(parts[2]),
                "bank171_ext_rows": int(parts[3]),
                "dt2_mismatches": int(parts[4]),
                "prime_bank_171_size": int(parts[5]),
                "ext_trial_div_mismatches": int(parts[6]),
            }
            ops.inc("space1_cardinal_rows_read", meta["space1_rows_verified"])
            ops.inc("bank171_ext_rows_generated", meta["bank171_ext_rows"])
        elif tag == "CELL":
            h_lbl, s_lbl = parts[1], parts[2]
            cur_key = f"{h_lbl}__sig_{s_lbl}"
            cells[cur_key] = {
                "height_label": h_lbl,
                "sigma_label": s_lbl,
                "t": parts[3],
                "sigma": parts[4],
                "k_hor": int(parts[5]),
                "X_strict": int(parts[6]),
                "X_end": int(parts[7]),
                "S_end": int(parts[8]),
                "q_max": int(parts[9]),
                "q_sqfree_active": int(parts[10]),
                "abs_zeta_s": fmt_dec(float(parts[11]), 6),
                "abs_zeta_2s": fmt_dec(float(parts[12]), 6),
                "abs_inv_zeta_2s": fmt_dec(float(parts[13]), 6),
                "arg_zeta_2s": fmt_dec(float(parts[14]), 6),
                "autopsy": {},
                "mechanism_a": {},
                "mechanism_b_norm_tail": {},
                "mechanism_b_norm_full": {},
                "tile_profiles": {},
                "decile_profiles": {},
            }
            ops.inc("direct_rh_cells_evaluated")
        elif tag == "AUTOPSY":
            wk = f"{parts[1]}__{parts[2]}"
            err_ce = float(parts[29])
            err_lp = float(parts[30])
            max_ce_err = max(max_ce_err, err_ce)
            max_low_err = max(max_low_err, err_lp)
            cells[cur_key]["autopsy"][wk] = {
                "abs_target": fmt_dec(float(parts[3]), 6),
                "abs_H_Q": fmt_dec(float(parts[4]), 6),
                "abs_headP_Q": fmt_dec(float(parts[5]), 6),
                "abs_target_minus_HQ": fmt_dec(float(parts[6]), 6),
                "abs_Z": fmt_dec(float(parts[7]), 6),
                "abs_Z_lo": fmt_dec(float(parts[8]), 6),
                "abs_D_1": fmt_dec(float(parts[9]), 6),
                "abs_D_2": fmt_dec(float(parts[10]), 6),
                "abs_G_2": fmt_dec(float(parts[11]), 6),
                "abs_headP_G2": fmt_dec(float(parts[12]), 6),
                "abs_T_Abel_interior": fmt_dec(float(parts[13]), 6),
                "abs_T_Abel": fmt_dec(float(parts[14]), 6),
                "abs_saddleTerm": fmt_dec(float(parts[15]), 6),
                "abs_lowError": fmt_dec(float(parts[16]), 6),
                "abs_totalSaddle": fmt_dec(float(parts[17]), 6),
                "R_ball": fmt_dec(float(parts[18]), 6),
                "R_ball_lt_1": float(parts[18]) < 1.0,
                "Re_Z_target": fmt_dec(float(parts[19]), 6),
                "abs_headP_G2_plus_saddleTerm": fmt_dec(float(parts[20]), 6),
                "abs_headP_G2_plus_totalSaddle": fmt_dec(float(parts[21]), 6),
                "cos_T_Abel_vs_totalSaddle": fmt_dec(float(parts[22]), 6),
                "cos_headP_G2_vs_totalSaddle": fmt_dec(float(parts[23]), 6),
                "cos_headP_G2_vs_saddleTerm": fmt_dec(float(parts[24]), 6),
                "cos_T_Abel_int_vs_totalSaddle": fmt_dec(float(parts[25]), 6),
                "cos_headP_G2_vs_T_Abel_int": fmt_dec(float(parts[26]), 6),
                "cos_saddleTerm_vs_lowError": fmt_dec(float(parts[27]), 6),
                "OFF1_ungrouped_plus_totalSaddle": fmt_dec(float(parts[28]), 6),
                "OFF1_lt_1": float(parts[28]) < 1.0,
                "err_complete_error": fmt_sci(err_ce, 4),
                "err_lowError_parity": fmt_sci(err_lp, 4),
            }
            ops.inc("phase_autopsy_profiles")
        elif tag == "OFF1":
            wk = f"{parts[1]}__{parts[2]}"
            cells[cur_key]["mechanism_a"].setdefault(
                wk,
                {
                    "L1_ungrouped": fmt_dec(float(parts[3]), 6),
                    "OFF1_ungrouped_plus_totalSaddle": fmt_dec(float(parts[4]), 6),
                    "OFF1_lt_1": float(parts[4]) < 1.0,
                    "schemes": {},
                },
            )
        elif tag == "SCHEME":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            off2_ball = float(parts[6])
            b_ends = float(parts[10])
            cells[cur_key]["mechanism_a"][wk]["schemes"][sc] = {
                "n_packets": int(parts[4]),
                "groupedNorm": fmt_dec(float(parts[5]), 6),
                "OFF2_packet_ball": fmt_dec(off2_ball, 6),
                "OFF2_lt_1": off2_ball < 1.0,
                "OFF2_capstone_split": fmt_dec(float(parts[7]), 6),
                "ON_jointFirst": fmt_dec(float(parts[8]), 6),
                "ON_jointFirst_lt_1": float(parts[8]) < 1.0,
                "ON_jointLast": fmt_dec(float(parts[9]), 6),
                "ON_jointLast_lt_1": float(parts[9]) < 1.0,
                "ON_jointEnds": fmt_dec(b_ends, 6),
                "ON_jointEnds_lt_1": b_ends < 1.0,
                "abs_jointEnds_core": fmt_dec(float(parts[11]), 6),
                "mid_packets_L1": fmt_dec(float(parts[12]), 6),
                "ctrl_ends_without_totalSaddle": fmt_dec(float(parts[13]), 6),
                "jointHead_by_q0": {},
            }
            ops.inc("mechanism_a_scheme_evals")
        elif tag == "JHEAD":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            q0 = int(parts[4])
            q0_eff = int(parts[5])
            m_tail = int(parts[6])
            abs_jh = float(parts[7])
            t_l1 = float(parts[8])
            bnd = float(parts[9])
            err_j = float(parts[10])
            max_jh_err = max(max_jh_err, err_j)
            off2_v = float(cells[cur_key]["mechanism_a"][wk]["schemes"][sc]["OFF2_packet_ball"])
            cells[cur_key]["mechanism_a"][wk]["schemes"][sc]["jointHead_by_q0"][f"q0_{q0}"] = {
                "q0_requested": q0,
                "q0_eff": q0_eff,
                "n_tail_packets": m_tail,
                "abs_jointHead": fmt_dec(abs_jh, 6),
                "tail_packets_L1": fmt_dec(t_l1, 6),
                "bound_jointHead": fmt_dec(bnd, 6),
                "lt_1": bnd < 1.0,
                "delta_vs_OFF2": fmt_dec(bnd - off2_v, 6),
                "ratio_vs_OFF2": fmt_dec(bnd / off2_v if off2_v > 1e-30 else 1.0, 6),
                "err_reassoc": fmt_sci(err_j, 4),
            }
            ops.inc("mechanism_a_jointhead_evals")
        elif tag == "NORM_TAIL":
            wk = f"{parts[1]}__{parts[2]}"
            err_nt = float(parts[14])
            max_nt_err = max(max_nt_err, err_nt)
            cells[cur_key]["mechanism_b_norm_tail"][wk] = {
                "abs_C_tail": fmt_dec(float(parts[3]), 6),
                "R_ball_norm_tail": fmt_dec(float(parts[4]), 6),
                "R_ball_lt_1": float(parts[4]) < 1.0,
                "abs_T_Abel_norm": fmt_dec(float(parts[5]), 6),
                "abs_saddleTerm_norm": fmt_dec(float(parts[6]), 6),
                "OFF2_wave_W900": fmt_dec(float(parts[7]), 6),
                "ON_q0_2_wave_W900": fmt_dec(float(parts[8]), 6),
                "ON_q0_900_wave_W900": fmt_dec(float(parts[9]), 6),
                "ON_jointEnds_wave_W900": fmt_dec(float(parts[10]), 6),
                "OFF2_fLogQ_rung": fmt_dec(float(parts[11]), 6),
                "ON_q0_2_fLogQ_rung": fmt_dec(float(parts[12]), 6),
                "ON_jointEnds_fLogQ_rung": fmt_dec(float(parts[13]), 6),
                "err_norm_tail": fmt_sci(err_nt, 4),
            }
            ops.inc("mechanism_b_norm_tail_evals")
        elif tag == "NORM_FULL_CORE":
            wk = f"{parts[1]}__{parts[2]}"
            err_nf = float(parts[14])
            max_nf_err = max(max_nf_err, err_nf)
            cells[cur_key]["mechanism_b_norm_full"][wk] = {
                "abs_C_full": fmt_dec(float(parts[3]), 6),
                "abs_C_full_minus_1": fmt_dec(float(parts[4]), 6),
                "R_ball_norm_full": fmt_dec(float(parts[5]), 6),
                "R_ball_lt_1": float(parts[5]) < 1.0,
                "Re_Z_norm_target": fmt_dec(float(parts[6]), 6),
                "abs_headP_G2_norm": fmt_dec(float(parts[7]), 6),
                "abs_T_Abel_int_norm": fmt_dec(float(parts[8]), 6),
                "abs_T_Abel_norm": fmt_dec(float(parts[9]), 6),
                "abs_saddleTerm_norm": fmt_dec(float(parts[10]), 6),
                "abs_headP_G2_plus_saddleTerm_norm": fmt_dec(float(parts[11]), 6),
                "cos_T_Abel_vs_saddleTerm_norm": fmt_dec(float(parts[12]), 6),
                "cos_headP_G2_vs_saddleTerm_norm": fmt_dec(float(parts[13]), 6),
                "err_norm_full": fmt_sci(err_nf, 4),
                "schemes": {},
            }
            ops.inc("mechanism_b_norm_full_evals")
        elif tag == "NORM_FULL_SC":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            off2_nf = float(parts[6])
            jh2 = float(parts[8])
            jh6 = float(parts[9])
            jh30 = float(parts[10])
            jh210 = float(parts[11])
            jh900 = float(parts[12])
            b_ends = float(parts[13])
            cells[cur_key]["mechanism_b_norm_full"][wk]["schemes"][sc] = {
                "n_packets": int(parts[4]),
                "OFF1_norm_full": fmt_dec(float(parts[5]), 6),
                "OFF2_norm_full": fmt_dec(off2_nf, 6),
                "OFF2_lt_1": off2_nf < 1.0,
                "OFF2_capstone_split_norm_full": fmt_dec(float(parts[7]), 6),
                "groupedNorm_norm_full": fmt_dec(float(parts[14]), 6),
                "ON_q0_2": fmt_dec(jh2, 6),
                "ON_q0_2_lt_1": jh2 < 1.0,
                "ON_q0_6": fmt_dec(jh6, 6),
                "ON_q0_30": fmt_dec(jh30, 6),
                "ON_q0_210": fmt_dec(jh210, 6),
                "ON_q0_900": fmt_dec(jh900, 6),
                "ON_q0_900_lt_1": jh900 < 1.0,
                "ON_jointEnds": fmt_dec(b_ends, 6),
                "ON_jointEnds_lt_1": b_ends < 1.0,
            }
        elif tag == "TILE":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            cells[cur_key]["tile_profiles"].setdefault(wk, {}).setdefault(sc, []).append(
                {
                    "idx": int(parts[4]),
                    "l": int(parts[5]),
                    "r": int(parts[6]),
                    "len": int(parts[6]) - int(parts[5]),
                    "abs_packet": fmt_dec(float(parts[7]), 6),
                    "abs_outerStep": fmt_dec(float(parts[8]), 6),
                    "abs_innerTile": fmt_dec(float(parts[9]), 6),
                    "cos_outer_vs_inner": fmt_dec(float(parts[10]), 6),
                    "cos_packet_vs_totalSaddle": fmt_dec(float(parts[11]), 6),
                    "cos_packet_vs_headP_G2": fmt_dec(float(parts[12]), 6),
                    "cum_abs_head_plus_packets": fmt_dec(float(parts[13]), 6),
                    "cum_abs_with_totalSaddle": fmt_dec(float(parts[14]), 6),
                    "raw_L1_in_tile": fmt_dec(float(parts[15]), 6),
                    "tile_rho_within": fmt_dec(float(parts[16]), 6),
                }
            )
            ops.inc("tile_profile_records")
        elif tag == "DECILE":
            wk = f"{parts[1]}__{parts[2]}"
            cells[cur_key]["decile_profiles"].setdefault(wk, []).append(
                {
                    "decile": int(parts[3]),
                    "l": int(parts[4]),
                    "r": int(parts[5]),
                    "abs_decile_sum": fmt_dec(float(parts[6]), 6),
                    "raw_L1_in_decile": fmt_dec(float(parts[7]), 6),
                    "cos_vs_totalSaddle": fmt_dec(float(parts[8]), 6),
                    "cos_vs_headP_G2": fmt_dec(float(parts[9]), 6),
                }
            )

    return {
        "meta": meta,
        "max_zeta_functional_eq_err": fmt_sci(zeta_fe_max_err, 4),
        "max_complete_error_err": fmt_sci(max_ce_err, 4),
        "max_lowError_parity_err": fmt_sci(max_low_err, 4),
        "max_jointHead_reassoc_err": fmt_sci(max_jh_err, 4),
        "max_norm_tail_err": fmt_sci(max_nt_err, 4),
        "max_norm_full_err": fmt_sci(max_nf_err, 4),
        "all_identities_ok": (
            meta.get("dt2_mismatches", 1) == 0
            and meta.get("ext_trial_div_mismatches", 1) == 0
            and zeta_fe_max_err < 1e-10
            and max_ce_err < 1e-10
            and max_low_err < 1e-10
            and max_jh_err < 1e-10
            and max_nt_err < 1e-8
            and max_nf_err < 1e-10
        ),
        "cells": cells,
    }


def build_pass_count_summary(cpp_res: Dict[str, Any]) -> Dict[str, Any]:
    """Compute exact `< 1.0` pass-count tables across all 32 cells (and per sigma)."""
    cells = cpp_res["cells"]
    summary: Dict[str, Any] = {}
    for w_name in WEIGHT_NAMES:
        for r_name in RING_NAMES:
            wk = f"{w_name}__{r_name}"
            per_sig: Dict[str, Any] = {}
            totals: Dict[str, int] = {
                "R_ball": 0,
                "OFF1": 0,
                "OFF2_wave_W900": 0,
                "ON_q0_2_wave_W900": 0,
                "ON_q0_6_wave_W900": 0,
                "ON_q0_30_wave_W900": 0,
                "ON_q0_210_wave_W900": 0,
                "ON_q0_900_wave_W900": 0,
                "ON_jointEnds_wave_W900": 0,
                "OFF2_fLogQ_rung": 0,
                "ON_q0_2_fLogQ_rung": 0,
                "ON_jointEnds_fLogQ_rung": 0,
                "OFF2_pLogQ_rung": 0,
                "ON_q0_2_pLogQ_rung": 0,
                "ON_jointEnds_pLogQ_rung": 0,
                "NORM_FULL_R_ball": 0,
                "NORM_FULL_OFF2_wave_W900": 0,
                "NORM_FULL_ON_q0_2_wave_W900": 0,
                "NORM_FULL_ON_q0_900_wave_W900": 0,
                "NORM_FULL_ON_jointEnds_wave_W900": 0,
                "NORM_FULL_OFF2_fLogQ_rung": 0,
                "NORM_FULL_ON_q0_2_fLogQ_rung": 0,
                "NORM_FULL_ON_jointEnds_fLogQ_rung": 0,
            }
            for s_lbl, _ in SIGMAS:
                scnt = {k: 0 for k in totals}
                for h_lbl, _ in HEIGHTS:
                    c = cells[f"{h_lbl}__sig_{s_lbl}"]
                    au = c["autopsy"][wk]
                    ma = c["mechanism_a"][wk]
                    nf = c["mechanism_b_norm_full"][wk]
                    w9 = ma["schemes"]["wave_W900"]
                    fl = ma["schemes"]["fLogQ_rung"]
                    pl = ma["schemes"]["pLogQ_rung"]
                    nfw9 = nf["schemes"]["wave_W900"]
                    nffl = nf["schemes"]["fLogQ_rung"]
                    flags = {
                        "R_ball": au["R_ball_lt_1"],
                        "OFF1": au["OFF1_lt_1"],
                        "OFF2_wave_W900": w9["OFF2_lt_1"],
                        "ON_q0_2_wave_W900": w9["jointHead_by_q0"]["q0_2"]["lt_1"],
                        "ON_q0_6_wave_W900": w9["jointHead_by_q0"]["q0_6"]["lt_1"],
                        "ON_q0_30_wave_W900": w9["jointHead_by_q0"]["q0_30"]["lt_1"],
                        "ON_q0_210_wave_W900": w9["jointHead_by_q0"]["q0_210"]["lt_1"],
                        "ON_q0_900_wave_W900": w9["jointHead_by_q0"]["q0_900"]["lt_1"],
                        "ON_jointEnds_wave_W900": w9["ON_jointEnds_lt_1"],
                        "OFF2_fLogQ_rung": fl["OFF2_lt_1"],
                        "ON_q0_2_fLogQ_rung": fl["jointHead_by_q0"]["q0_2"]["lt_1"],
                        "ON_jointEnds_fLogQ_rung": fl["ON_jointEnds_lt_1"],
                        "OFF2_pLogQ_rung": pl["OFF2_lt_1"],
                        "ON_q0_2_pLogQ_rung": pl["jointHead_by_q0"]["q0_2"]["lt_1"],
                        "ON_jointEnds_pLogQ_rung": pl["ON_jointEnds_lt_1"],
                        "NORM_FULL_R_ball": nf["R_ball_lt_1"],
                        "NORM_FULL_OFF2_wave_W900": nfw9["OFF2_lt_1"],
                        "NORM_FULL_ON_q0_2_wave_W900": nfw9["ON_q0_2_lt_1"],
                        "NORM_FULL_ON_q0_900_wave_W900": nfw9["ON_q0_900_lt_1"],
                        "NORM_FULL_ON_jointEnds_wave_W900": nfw9["ON_jointEnds_lt_1"],
                        "NORM_FULL_OFF2_fLogQ_rung": nffl["OFF2_lt_1"],
                        "NORM_FULL_ON_q0_2_fLogQ_rung": nffl["ON_q0_2_lt_1"],
                        "NORM_FULL_ON_jointEnds_fLogQ_rung": nffl["ON_jointEnds_lt_1"],
                    }
                    for k, v in flags.items():
                        if v:
                            scnt[k] += 1
                            totals[k] += 1
                per_sig[f"sig_{s_lbl}"] = scnt
            summary[wk] = {"total_of_32": totals, "by_sigma_of_8": per_sig}
    return summary


def build_paired_ablation_summary(cpp_res: Dict[str, Any], pass_summary: Dict[str, Any]) -> Dict[str, Any]:
    """Explicit paired EFT-ON vs EFT-OFF ablation kill-switch summary."""
    cells = cpp_res["cells"]
    c15 = cells["t_15000__sig_0.52"]
    c1000 = cells["t_1000__sig_0.52"]
    c25 = cells["t_25000__sig_0.52"]

    # Check how often ON_q0_2 beats OFF2_packet_ball across all 32 cells for w5__ring_148 on wave_W900
    beats_q0_2 = 0
    beats_q0_900 = 0
    beats_ends = 0
    for h_lbl, _ in HEIGHTS:
        for s_lbl, _ in SIGMAS:
            w9 = cells[f"{h_lbl}__sig_{s_lbl}"]["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]
            off2 = float(w9["OFF2_packet_ball"])
            if float(w9["jointHead_by_q0"]["q0_2"]["bound_jointHead"]) < off2:
                beats_q0_2 += 1
            if float(w9["jointHead_by_q0"]["q0_900"]["bound_jointHead"]) < off2:
                beats_q0_900 += 1
            if float(w9["ON_jointEnds"]) < off2:
                beats_ends += 1

    return {
        "w5_ring148_waveW900_ON_strictly_beats_OFF2_counts_of_32": {
            "q0_2": beats_q0_2,
            "q0_900": beats_q0_900,
            "jointEnds": beats_ends,
        },
        "t15000_sig052_mystery_snapshot": {
            "ring_148_w5": {
                "abs_T_Abel": c15["autopsy"]["w5__ring_148"]["abs_T_Abel"],
                "abs_headP_G2": c15["autopsy"]["w5__ring_148"]["abs_headP_G2"],
                "abs_T_Abel_interior": c15["autopsy"]["w5__ring_148"]["abs_T_Abel_interior"],
                "abs_saddleTerm": c15["autopsy"]["w5__ring_148"]["abs_saddleTerm"],
                "abs_lowError": c15["autopsy"]["w5__ring_148"]["abs_lowError"],
                "abs_totalSaddle": c15["autopsy"]["w5__ring_148"]["abs_totalSaddle"],
                "R_ball": c15["autopsy"]["w5__ring_148"]["R_ball"],
                "cos_T_Abel_vs_totalSaddle": c15["autopsy"]["w5__ring_148"]["cos_T_Abel_vs_totalSaddle"],
                "cos_headP_G2_vs_totalSaddle": c15["autopsy"]["w5__ring_148"]["cos_headP_G2_vs_totalSaddle"],
                "OFF2_wave_W900": c15["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["OFF2_packet_ball"],
                "ON_q0_2_wave_W900": c15["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_2"]["bound_jointHead"],
                "ON_q0_900_wave_W900": c15["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_900"]["bound_jointHead"],
                "ON_jointEnds_wave_W900": c15["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["ON_jointEnds"],
            },
            "mu_ring_w5": {
                "abs_T_Abel": c15["autopsy"]["w5__mu_ring"]["abs_T_Abel"],
                "R_ball": c15["autopsy"]["w5__mu_ring"]["R_ball"],
                "OFF2_wave_W900": c15["mechanism_a"]["w5__mu_ring"]["schemes"]["wave_W900"]["OFF2_packet_ball"],
                "ON_q0_2_wave_W900": c15["mechanism_a"]["w5__mu_ring"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_2"]["bound_jointHead"],
                "ON_q0_900_wave_W900": c15["mechanism_a"]["w5__mu_ring"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_900"]["bound_jointHead"],
                "ON_jointEnds_wave_W900": c15["mechanism_a"]["w5__mu_ring"]["schemes"]["wave_W900"]["ON_jointEnds"],
            },
        },
        "t1000_sig052_zeta2s_snapshot": {
            "abs_zeta_2s": c1000["abs_zeta_2s"],
            "abs_inv_zeta_2s": c1000["abs_inv_zeta_2s"],
            "R_ball_148": c1000["autopsy"]["w5__ring_148"]["R_ball"],
            "R_ball_mu": c1000["autopsy"]["w5__mu_ring"]["R_ball"],
        },
        "t25000_sig052_snapshot": {
            "abs_zeta_2s": c25["abs_zeta_2s"],
            "abs_inv_zeta_2s": c25["abs_inv_zeta_2s"],
            "R_ball_148": c25["autopsy"]["w5__ring_148"]["R_ball"],
            "R_ball_mu": c25["autopsy"]["w5__mu_ring"]["R_ball"],
            "OFF2_148_wave_W900": c25["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["OFF2_packet_ball"],
            "ON_q0_2_148_wave_W900": c25["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_2"]["bound_jointHead"],
            "ON_q0_900_148_wave_W900": c25["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["jointHead_by_q0"]["q0_900"]["bound_jointHead"],
            "ON_jointEnds_148_wave_W900": c25["mechanism_a"]["w5__ring_148"]["schemes"]["wave_W900"]["ON_jointEnds"],
        },
        "pass_count_totals_32": {
            wk: pass_summary[wk]["total_of_32"] for wk in sorted(pass_summary.keys())
        },
    }


def main() -> int:
    ops = OpCounter()

    # Stage 0: Verify v3.29 backward_abel2_weights exact Q primitive
    ws_s0 = [Fraction(1, k + 2) for k in range(6)]
    bw_s0 = backward_abel2_weights(ws_s0)
    stage0_ok = (
        len(bw_s0) == 6
        and bw_s0[0] == ws_s0[0] - 2 * ws_s0[1] + ws_s0[2]
        and bw_s0[-1] == ws_s0[-1]
    )
    ops.inc("stage0_backward_abel2_checks")

    # Build native rulers via inverse pulses
    rulers = build_native_rulers(14, ops)

    # Part 1A: 60-digit Decimal exact verification at t in {14.134725, 100} across all 4 sigmas
    dec60 = run_decimal_60_verification(rulers, ops)

    # Native zero-table critical zero localization via Hardy-Z sign change + bisection
    zeta_engine = NativeTiltedMellinZeta(ops)
    native_zeros = {
        "gamma_1_native": zeta_engine.locate_native_zero(14.0, step=0.05, max_steps=20),
        "gamma_7500_native": zeta_engine.locate_native_zero(7500.0, step=0.08, max_steps=30),
    }

    # Parts 1, 2, 3 across full 32-cell (4 sigmas x 8 heights) grid up to t = 25,000
    cpp_res = compile_and_run_cpp_probe(zeta_engine, ops)

    pass_summary = build_pass_count_summary(cpp_res)
    ablation = build_paired_ablation_summary(cpp_res, pass_summary)

    all_ok = bool(
        stage0_ok
        and dec60["all_under_1e_50"]
        and cpp_res["all_identities_ok"]
        and len(cpp_res["cells"]) == 32
    )

    receipt: Dict[str, Any] = {
        "mission": "v3.32-DirectRH-JointAbelSaddle",
        "version": "v3.32-research",
        "script": "probe_rh_joint_abel_saddle.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "native_operator_receipts": ops.as_sorted_positive(),
        "stage0_backward_abel2_ok": stage0_ok,
        "native_critical_zeros": native_zeros,
        "part1_decimal60_complete_error": dec60,
        "grid_32_cells": cpp_res,
        "pass_count_summary": pass_summary,
        "paired_ablation_summary": ablation,
    }

    assert_no_json_floats(receipt)
    LAB_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"Wrote {RECEIPT_PATH} | all_checks_ok={all_ok} | cells={len(cpp_res['cells'])} | "
        f"ops={len(receipt['native_operator_receipts'])}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
