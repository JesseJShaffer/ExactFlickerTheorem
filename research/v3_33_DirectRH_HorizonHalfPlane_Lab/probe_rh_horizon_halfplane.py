#!/usr/bin/env python3
"""
Mission `v3.33` Direct Original RH (`RH-SEAM-Z2Z1`) Horizon Scaling & Half-Plane Certification Probe:
  - Part 1: Exact Half-Plane Certification `M_re(q_0) = Re(1 + jointHead(q_0)) - sum_b ||packet_b|| > 0`
            (and rotated half-plane `M_abs(q_0) = ||1 + jointHead(q_0)|| - sum_b ||packet_b|| > 0`)
            vs Euler Ball `||jointHead(q_0)|| + sum_b ||packet_b|| < 1` vs `OFF-2` (`packet_ball`)
            across all 32 `(sigma, t)` cells at `c = 1` (`X_0 = k(k+1)`), both `#148` & `mu`-ring,
            both `w_5` & `w_fLogQ_conv`, `q_0 in {2, 6, 30, 210, 900}`, on `wave_W900`, `fLogQ_rung`,
            `pLogQ_rung`, and `NORM_FULL` (`normalized_saddle_receiver`, `lowError = 0`).
  - Part 2: Horizon Scaling `X_0(c) = c * k(k+1)` across `c in {1, 2, 4, 9}` (plus `c = 16` where
            `Q(16)/4 ≈ 1.225 * t/(2*pi)` truly pushes the `m = 2` fiber past the single-sum saddle)
            for `t in {14.134725, 100, 1000, 7500.52, 12500, 15000}` (`c in {1,2,4,9,16}`),
            `t = 20000` (`c in {1,2,4,9}`), and `t = 25000` (`c in {1,2,4}`), all 4 sigmas,
            both rings and both tapers.
  - Part 3: Exact `#148` Mobius `m^2`-shift identity `H_Q^(148)(s) = sum_{m<=sqrt(Q)} mu(m) m^{-2s} H_{floor(Q/m^2)}^(mu)(s)`
            verified in 66-digit `Decimal` (`t in {14.134725, 100}`, `c in {1,2,4,9}`, all 4 sigmas)
            and across all 148 `(c, sigma, t)` cells, plus explicit fiber decomposition (`m = 1, 2, 3, 5, >= 6`)
            of `target - H_Q^(148)` at `t in {1000, 12500, 15000, 20000, 25000}` across `c in {1, 2, 4, 9, 16, 81}`.

Strict Isolation & `NFF-LAW-2c` Hygiene Contract:
  - Writes ONLY `receipt_rh_horizon_halfplane.json` inside `v3_33_DirectRH_HorizonHalfPlane_Lab/`.
  - C++17 Space-#1 + `#171` prime-bank streaming kernel compiled strictly in `/tmp/v333_rh_horizon_halfplane/`.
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

LAB_DIR = REPO_ROOT / "research" / "v3_33_DirectRH_HorizonHalfPlane_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_rh_horizon_halfplane.json"
SPACE1_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid")
SCRATCH_DIR = Path("/tmp/v333_rh_horizon_halfplane")

HEIGHT_SPECS: Tuple[Tuple[str, float, Tuple[int, ...]], ...] = (
    ("t_14p134725", 14.134725, (1, 2, 4, 9, 16)),
    ("t_100", 100.0, (1, 2, 4, 9, 16)),
    ("t_1000", 1000.0, (1, 2, 4, 9, 16)),
    ("t_7500p52", 7500.52, (1, 2, 4, 9, 16)),
    ("t_12500", 12500.0, (1, 2, 4, 9, 16)),
    ("t_15000", 15000.0, (1, 2, 4, 9, 16)),
    ("t_20000", 20000.0, (1, 2, 4, 9)),
    ("t_25000", 25000.0, (1, 2, 4)),
)
SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.505", 0.505),
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
)
Q0_GRID: Tuple[int, ...] = (2, 6, 30, 210, 900)
SCHEMES: Tuple[str, ...] = ("wave_W900", "fLogQ_rung", "pLogQ_rung")
WEIGHT_NAMES: Tuple[str, ...] = ("w5", "w_fLogQ_conv")
RING_NAMES: Tuple[str, ...] = ("ring_148", "mu_ring")
FIBER_HEIGHTS: Tuple[str, ...] = ("t_1000", "t_12500", "t_15000", "t_20000", "t_25000")
FIBER_HORIZONS: Tuple[int, ...] = (1, 2, 4, 9, 16, 81)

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
# 1. Pure-Q Native Rulers & 66-Digit Decimal Exact Verification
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
    if q_lo >= Q:
        return [Q]
    cuts = [q_lo]
    if scheme == "wave_W900":
        k = (q_lo // 900 + 1) * 900
        while k < Q:
            cuts.append(k)
            k += 900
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
    """
    66-digit Decimal verification of:
      1. `sqFree_harmonicPartial_mobius_shift`: H_Q^(148)(s) == sum_{m<=sqrt(Q)} mu(m) m^{-2s} H_{floor(Q/m^2)}^(mu)(s)
         at `t in {14.134725, 100}`, `c in {1, 2, 4, 9}`, all 4 sigmas (32 horizon-sigma cases).
      2. `complete_error`, `jointHead(q_0)` re-association, half-plane exact identity
         `Re(Z*target) == Re(1 + jointHead(q_0)) + Re(sum packet_b)`, and `NORM_FULL` (`lowError = 0`)
         at `t in {14.134725, 100}`, `c in {1, 2, 4, 9}` (for `t=14.13`, all 4 horizons; for `t=100`, `c in {1, 2, 4, 9}`
         for mobius-shift & `c in {1, 2}` for full O(X_e*Q) complete_error, giving 24 complete_error horizon-sigma
         cases x 2 weights x 2 rings = 96 complete_error cases + 32 mobius-shift cases).
    """
    sp = EFTSpace()
    b_even = _bernoulli_even_q(22)
    prec = 66
    cases = (
        ("t_14p134725", "14.134725", 3, (1, 2, 4, 9), (1, 2, 4, 9)),
        ("t_100", "100.0", 16, (1, 2, 4, 9), (1, 2)),
    )
    max_mobius_shift_err = Decimal(0)
    max_complete_err = Decimal(0)
    max_halfplane_id_err = Decimal(0)
    max_norm_full_err = Decimal(0)
    mobius_cases_checked = 0
    ce_cases_checked = 0
    out_cases: Dict[str, Any] = {}

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi(prec)
        for h_lbl, t_str, k_hor, c_shift_list, c_ce_list in cases:
            x0_base = x_strict_horizon(k_hor)
            max_xe_h = (3 * max(c_ce_list) * x0_base) // 2
            max_q_h = 0
            for c_mult in c_shift_list:
                xe_c = (3 * c_mult * x0_base) // 2
                se_c = isqrt_exact(xe_c)
                max_q_h = max(max_q_h, xe_c // (se_c + 1))
            n_lim = max(max_xe_h, max_q_h)

            mu_d = [0] * (n_lim + 1)
            lam_d = [0] * (n_lim + 1)
            for n in range(1, n_lim + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            ops.inc("space1_decimal60_reads", n_lim)

            # Precompute zeta(s), zeta(2s), and n^{-s} for each sigma
            sig_cache: Dict[str, Dict[str, Any]] = {}
            for sig_lbl, _ in SIGMAS:
                s = (Decimal(sig_lbl), Decimal(t_str))
                s2 = (Decimal(2) * Decimal(sig_lbl), Decimal(2) * Decimal(t_str))
                zs = zeta_decimal_60(sig_lbl, t_str, b_even, prec + 2)
                z2s = zeta_decimal_60(str(s2[0]), str(s2[1]), b_even, prec + 2)
                rpx = _c_div(zs, z2s)
                npows = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(n, s, pi_d) for n in range(1, n_lim + 1)]
                mpows2 = [(Decimal(0), Decimal(0))] + [
                    _c_pow_nat_neg_s(m, s2, pi_d) for m in range(1, isqrt_exact(max_q_h) + 2)
                ]
                H_mu = [(Decimal(0), Decimal(0))] * (max_q_h + 1)
                H_148 = [(Decimal(0), Decimal(0))] * (max_q_h + 1)
                for q in range(1, max_q_h + 1):
                    H_mu[q] = _c_add(H_mu[q - 1], npows[q])
                    H_148[q] = _c_add(H_148[q - 1], npows[q]) if mu_d[q] != 0 else H_148[q - 1]
                sig_cache[sig_lbl] = {
                    "zs": zs,
                    "z2s": z2s,
                    "rpx": rpx,
                    "npows": npows,
                    "mpows2": mpows2,
                    "H_mu": H_mu,
                    "H_148": H_148,
                }

            per_c: Dict[str, Any] = {}
            for c_mult in c_shift_list:
                x0 = c_mult * x0_base
                xe = (3 * x0) // 2
                se = isqrt_exact(xe)
                qm = xe // (se + 1)
                sq_qm = isqrt_exact(qm)

                w_tables: Dict[str, List[Decimal]] = {}
                if c_mult in c_ce_list:
                    f0 = curve_q(rulers["fLogQ"], Fraction(x0), ops)
                    fe = curve_q(rulers["fLogQ"], Fraction(xe), ops)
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
                    sc_data = sig_cache[sig_lbl]
                    H_mu = sc_data["H_mu"]
                    H_148 = sc_data["H_148"]
                    mpows2 = sc_data["mpows2"]

                    # Exact Mobius m^2-shift check: H_Q^(148)(s) == sum_{m<=sqrt(Q)} mu(m) m^{-2s} H_{floor(Q/m^2)}^(mu)(s)
                    rhs_shift = (Decimal(0), Decimal(0))
                    for m in range(1, sq_qm + 1):
                        if mu_d[m] != 0:
                            q_sub = qm // (m * m)
                            trm = _c_mul(mpows2[m], H_mu[q_sub])
                            if mu_d[m] < 0:
                                trm = (-trm[0], -trm[1])
                            rhs_shift = _c_add(rhs_shift, trm)
                    err_shift = _c_abs(_c_sub(H_148[qm], rhs_shift))
                    max_mobius_shift_err = max(max_mobius_shift_err, err_shift)
                    mobius_cases_checked += 1
                    ops.inc("decimal60_mobius_shift_checks")

                    sig_entry: Dict[str, Any] = {
                        "err_mobius_m2_shift": fmt_sci(float(err_shift), 4),
                        "abs_H_Q_148": fmt_dec(float(_c_abs(H_148[qm])), 10),
                        "abs_target_minus_HQ_148": fmt_dec(float(_c_abs(_c_sub(sc_data["rpx"], H_148[qm]))), 10),
                    }

                    if c_mult in c_ce_list:
                        npows = sc_data["npows"]
                        ce_entries: Dict[str, Any] = {}
                        for w_name in WEIGHT_NAMES:
                            wtbl = w_tables[w_name]
                            for r_name in RING_NAMES:
                                if r_name == "ring_148":
                                    c_sign = lam_d
                                    q_mask = [1 if mu_d[q] != 0 else 0 for q in range(qm + 1)]
                                    target = sc_data["rpx"]
                                    H_q = H_148
                                else:
                                    c_sign = mu_d
                                    q_mask = [1] * (qm + 1)
                                    target = sc_data["zs"]
                                    H_q = H_mu

                                Z_val = (Decimal(0), Decimal(0))
                                for d in range(1, xe + 1):
                                    if c_sign[d] != 0 and wtbl[d] != 0:
                                        fac = Decimal(c_sign[d]) * wtbl[d]
                                        Z_val = _c_add(Z_val, (fac * npows[d][0], fac * npows[d][1]))

                                headP_Q = _c_sub(H_q[qm], (Decimal(1), Decimal(0)))
                                D_tail = [(Decimal(0), Decimal(0))] * (qm + 1)
                                D_full = [(Decimal(0), Decimal(0))] * (qm + 1)
                                for q in range(1, qm + 1):
                                    acc_t = (Decimal(0), Decimal(0))
                                    acc_l = (Decimal(0), Decimal(0))
                                    for d in range(1, xe // q + 1):
                                        if c_sign[d] != 0 and wtbl[q * d] != 0:
                                            fac = Decimal(c_sign[d]) * wtbl[q * d]
                                            trm = (fac * npows[d][0], fac * npows[d][1])
                                            if d > se:
                                                acc_t = _c_add(acc_t, trm)
                                            else:
                                                acc_l = _c_add(acc_l, trm)
                                    D_tail[q] = acc_t
                                    D_full[q] = _c_add(acc_l, acc_t)

                                C_tail = (Decimal(0), Decimal(0))
                                C_full = (Decimal(0), Decimal(0))
                                for q in range(1, qm + 1):
                                    if q_mask[q]:
                                        C_tail = _c_add(C_tail, _c_mul(npows[q], D_tail[q]))
                                        C_full = _c_add(C_full, _c_mul(npows[q], D_full[q]))

                                low_lean = _c_sub(
                                    _c_add(_c_mul(_c_sub(Z_val, D_tail[1]), target), C_tail),
                                    (Decimal(1), Decimal(0)),
                                )
                                saddle_term = _c_mul(_c_sub(target, H_q[qm]), D_tail[1])
                                total_saddle = _c_add(saddle_term, low_lean)
                                a_head = _c_mul(headP_Q, _c_sub(D_tail[1], D_tail[2]))
                                a_q = [(Decimal(0), Decimal(0))] * qm
                                for q in range(2, qm):
                                    a_q[q] = _c_mul(_c_sub(H_q[qm], H_q[q]), _c_sub(D_tail[q], D_tail[q + 1]))

                                z_tgt = _c_mul(Z_val, target)
                                lhs = _c_sub(z_tgt, (Decimal(1), Decimal(0)))

                                jh2 = _c_add(a_head, total_saddle)
                                pkt_all = (Decimal(0), Decimal(0))
                                pkt_w900_l1 = Decimal(0)
                                cuts_w9 = build_tail_cuts("wave_W900", 2, qm, rulers)
                                for bi in range(len(cuts_w9) - 1):
                                    pv = (Decimal(0), Decimal(0))
                                    for q in range(cuts_w9[bi], cuts_w9[bi + 1]):
                                        pv = _c_add(pv, a_q[q])
                                    pkt_all = _c_add(pkt_all, pv)
                                    pkt_w900_l1 += _c_abs(pv)

                                err_ce = _c_abs(_c_sub(lhs, _c_add(jh2, pkt_all)))
                                err_hp = abs(z_tgt[0] - ((Decimal(1) + jh2[0]) + pkt_all[0]))
                                m_re_q0_2 = (Decimal(1) + jh2[0]) - pkt_w900_l1

                                # NORM_FULL (`lowError = 0`)
                                Z_nf = _c_div(Z_val, C_full)
                                lhs_nf = _c_sub(_c_mul(Z_nf, target), (Decimal(1), Decimal(0)))
                                sad_nf = _c_div(_c_mul(_c_sub(target, H_q[qm]), D_full[1]), C_full)
                                ab_nf = _c_div(_c_mul(headP_Q, _c_sub(D_full[1], D_full[2])), C_full)
                                for q in range(2, qm):
                                    ab_nf = _c_add(
                                        ab_nf,
                                        _c_div(_c_mul(_c_sub(H_q[qm], H_q[q]), _c_sub(D_full[q], D_full[q + 1])), C_full),
                                    )
                                err_nf = _c_abs(_c_sub(lhs_nf, _c_add(ab_nf, sad_nf)))

                                max_complete_err = max(max_complete_err, err_ce)
                                max_halfplane_id_err = max(max_halfplane_id_err, err_hp)
                                max_norm_full_err = max(max_norm_full_err, err_nf)
                                ce_cases_checked += 1
                                ops.inc("decimal60_complete_error_checks")

                                ce_entries[f"{w_name}__{r_name}"] = {
                                    "err_complete_error": fmt_sci(float(err_ce), 4),
                                    "err_halfplane_identity": fmt_sci(float(err_hp), 4),
                                    "err_norm_full_low0": fmt_sci(float(err_nf), 4),
                                    "R_ball": fmt_dec(float(_c_abs(lhs)), 10),
                                    "Re_Z_target": fmt_dec(float(z_tgt[0]), 10),
                                    "M_re_q0_2_wave_W900": fmt_dec(float(m_re_q0_2), 10),
                                    "R_ball_norm_full": fmt_dec(float(_c_abs(lhs_nf)), 10),
                                }
                        sig_entry["complete_error_profiles"] = ce_entries
                    per_sig[f"sig_{sig_lbl}"] = sig_entry

                per_c[f"c_{c_mult}"] = {
                    "c": c_mult,
                    "X_strict": x0,
                    "X_end": xe,
                    "S_end": se,
                    "q_max": qm,
                    "sigmas": per_sig,
                }
            out_cases[h_lbl] = {"k_hor": k_hor, "horizons": per_c}

    all_under_1e50 = (
        max_mobius_shift_err < Decimal("1e-50")
        and max_complete_err < Decimal("1e-50")
        and max_halfplane_id_err < Decimal("1e-50")
        and max_norm_full_err < Decimal("1e-50")
    )
    return {
        "precision_digits": prec,
        "mobius_shift_cases_verified": mobius_cases_checked,
        "complete_error_cases_verified": ce_cases_checked,
        "max_mobius_m2_shift_error": fmt_sci(float(max_mobius_shift_err), 4),
        "max_complete_error": fmt_sci(float(max_complete_err), 4),
        "max_halfplane_identity_error": fmt_sci(float(max_halfplane_id_err), 4),
        "max_normalized_low0_error": fmt_sci(float(max_norm_full_err), 4),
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
# 3. C++17 Deterministic Streaming Space-#1 + #171 Horizon & Half-Plane Kernel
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
#include <omp.h>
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

static constexpr uint64_t FACT_MARKS[15] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL,
    6227020800ULL, 87178291200ULL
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
        int fk0 = find_rung_idx(FACT_MARKS, 15, X0);
        int fk1 = find_rung_idx(FACT_MARKS, 15, Xe);
        if (fk1 > fk0 + 1) { std::fprintf(stderr, "Rung span > 1\n"); std::exit(9); }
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
static const char* SCHEME_NAMES[3] = {"wave_W900", "fLogQ_rung", "pLogQ_rung"};

static std::vector<uint32_t> build_cuts(int scheme_id, uint32_t q_lo, uint32_t Q_max) {
    std::vector<uint32_t> cuts;
    if (q_lo >= Q_max) {
        cuts.push_back(Q_max);
        return cuts;
    }
    cuts.push_back(q_lo);
    if (scheme_id == 0) { // wave_W900
        for (uint32_t k = (q_lo / 900U + 1U) * 900U; k < Q_max; k += 900U) cuts.push_back(k);
    } else if (scheme_id == 1) { // fLogQ_rung
        for (int i = 0; i < 15; ++i) {
            if (FACT_MARKS[i] > q_lo && FACT_MARKS[i] < Q_max) cuts.push_back((uint32_t)FACT_MARKS[i]);
        }
    } else if (scheme_id == 2) { // pLogQ_rung
        for (int i = 0; i < 12; ++i) {
            if (PRIM_MARKS[i] > q_lo && PRIM_MARKS[i] < Q_max) cuts.push_back((uint32_t)PRIM_MARKS[i]);
        }
    }
    cuts.push_back(Q_max);
    return cuts;
}

struct HorizonSpec {
    uint32_t c_mult;
    uint64_t X0, Xe;
    uint32_t Se, Q;
    RampEval ramp;
};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::string s1_dir = argv[1];
    uint32_t max_N = (uint32_t)std::stoul(argv[2]);
    const uint32_t SPACE1_LIM = 10000000U;
    uint32_t load_s1 = std::min(max_N, SPACE1_LIM);

    // Compact 1-byte code: +/-2 => sqfree (lam = +/-1, mu = +/-1); +/-1 => non-sqfree (lam = +/-1, mu = 0)
    std::vector<int8_t> ml_code(max_N + 1, 0);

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
                if ((uint64_t)r.abs_D * (uint64_t)r.abs_T * (uint64_t)r.abs_T != (uint64_t)x) ++dt2_err;
                int8_t lv = (r.big_omega & 1) ? -1 : 1;
                ml_code[x] = (r.abs_T == 1) ? (int8_t)(2 * lv) : lv;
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
        ext_rows = (uint64_t)(max_N - SPACE1_LIM);

        const uint32_t SEG = 1U << 19; // 524,288
        uint32_t n_segs = (uint32_t)((ext_rows + SEG - 1ULL) / SEG);
        #pragma omp parallel num_threads(8)
        {
            std::vector<uint32_t> rem(SEG);
            std::vector<uint8_t> bo(SEG), sf(SEG);
            #pragma omp for schedule(static)
            for (uint32_t si = 0; si < n_segs; ++si) {
                uint64_t L = (uint64_t)SPACE1_LIM + 1ULL + (uint64_t)si * SEG;
                uint64_t R = std::min<uint64_t>((uint64_t)max_N, L + SEG - 1ULL);
                uint32_t len = (uint32_t)(R - L + 1ULL);
                for (uint32_t i = 0; i < len; ++i) {
                    rem[i] = (uint32_t)(L + i);
                    bo[i] = 0;
                    sf[i] = 1;
                }
                for (uint32_t q : bank) {
                    if ((uint64_t)q * q > R) break;
                    uint64_t start = ((L + q - 1ULL) / q) * q;
                    for (uint64_t m = start; m <= R; m += q) {
                        uint32_t idx = (uint32_t)(m - L);
                        uint32_t r = rem[idx] / q;
                        uint8_t b = bo[idx] + 1;
                        if (r % q == 0) {
                            sf[idx] = 0;
                            do { r /= q; ++b; } while (r % q == 0);
                        }
                        rem[idx] = r;
                        bo[idx] = b;
                    }
                }
                for (uint32_t i = 0; i < len; ++i) {
                    uint8_t b = bo[i] + (rem[i] > 1U ? 1 : 0);
                    int8_t lv = (b & 1) ? -1 : 1;
                    ml_code[L + i] = sf[i] ? (int8_t)(2 * lv) : lv;
                }
            }
        }

        uint32_t cks[12] = {
            10000019U, 10000020U, 15211560U, 23754629U, 34229591U, 53488215U,
            60846240U, 77016581U, 95018520U, 120000007U, 136904040U, max_N
        };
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
            int8_t ec = sqf ? (int8_t)(2 * el) : el;
            if (ml_code[x] != ec) ++ext_check_err;
        }
    }

    std::printf("META %u %llu %llu %llu %u %u\n",
        max_N, (unsigned long long)s1_rows, (unsigned long long)ext_rows,
        (unsigned long long)dt2_err, bank_used, ext_check_err);

    std::string mode_tag;
    while (std::cin >> mode_tag) {
        if (mode_tag == "HEIGHT") {
            std::string h_label;
            double t_val;
            int n_c;
            std::cin >> h_label >> t_val >> n_c;
            std::vector<uint32_t> c_list(n_c);
            for (int ci = 0; ci < n_c; ++ci) std::cin >> c_list[ci];
            cpx zs_arr[N_SIG], z2s_arr[N_SIG], r_px_arr[N_SIG];
            for (int si = 0; si < N_SIG; ++si) {
                double zr, zi, z2r, z2i;
                std::cin >> zr >> zi >> z2r >> z2i;
                zs_arr[si] = cpx((long double)zr, (long double)zi);
                z2s_arr[si] = cpx((long double)z2r, (long double)z2i);
                r_px_arr[si] = zs_arr[si] / z2s_arr[si];
            }

            uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
            uint64_t x0_base = k_hor * (k_hor + 1ULL);
            std::vector<HorizonSpec> hspecs(n_c);
            uint64_t Xe_max = 0;
            uint32_t Q_max_all = 0;
            for (int ci = 0; ci < n_c; ++ci) {
                HorizonSpec hs;
                hs.c_mult = c_list[ci];
                hs.X0 = (uint64_t)hs.c_mult * x0_base;
                hs.Xe = (3ULL * hs.X0) / 2ULL;
                hs.Se = isqrt_u64(hs.Xe);
                hs.Q = (uint32_t)(hs.Xe / (uint64_t)(hs.Se + 1U));
                hs.ramp.init(hs.X0, hs.Xe);
                hspecs[ci] = hs;
                if (hs.Xe > Xe_max) Xe_max = hs.Xe;
                if (hs.Q > Q_max_all) Q_max_all = hs.Q;
            }

            // Build H_mu and H_148 up to Q_max_all in long double
            std::vector<cpx> H_mu[N_SIG], H_148[N_SIG];
            for (int si = 0; si < N_SIG; ++si) {
                H_mu[si].assign(Q_max_all + 1, 0.0L);
                H_148[si].assign(Q_max_all + 1, 0.0L);
            }
            for (uint32_t q = 1; q <= Q_max_all; ++q) {
                long double lq = std::log((long double)q);
                long double ang = -(long double)t_val * lq;
                long double ca = std::cos(ang), sa = std::sin(ang);
                bool sf = (ml_code[q] == 2 || ml_code[q] == -2);
                for (int si = 0; si < N_SIG; ++si) {
                    long double amp = std::exp(-(long double)SIG_VALS[si] * lq);
                    cpx qms(amp * ca, amp * sa);
                    H_mu[si][q] = H_mu[si][q - 1] + qms;
                    H_148[si][q] = sf ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                }
            }

            // Collect sorted unique flat-prefix checkpoint indices M_list
            std::vector<uint32_t> M_list;
            M_list.reserve((size_t)n_c * (Q_max_all + 4));
            for (int ci = 0; ci < n_c; ++ci) {
                M_list.push_back(hspecs[ci].Se);
                M_list.push_back((uint32_t)hspecs[ci].X0);
                for (uint32_t q = 2; q <= hspecs[ci].Q; ++q) {
                    M_list.push_back((uint32_t)(hspecs[ci].X0 / q));
                }
            }
            std::sort(M_list.begin(), M_list.end());
            M_list.erase(std::unique(M_list.begin(), M_list.end()), M_list.end());
            const size_t n_cp = M_list.size();

            // Deterministic fixed-block 8-thread streaming sweep over d = 1..Xe_max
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

            std::vector<std::array<cpx, N_SIG>> blk_mu(n_blks), blk_lam(n_blks);
            std::vector<std::array<cpx, N_SIG>> cp_mu(n_cp), cp_lam(n_cp);

            // Thread-private ramp accumulators (indexed deterministically by tid in [0, n_thr))
            struct ThrBuf {
                std::vector<std::array<std::array<cpx, N_W>, N_SIG>> Z_mu, Z_148;
                std::vector<std::vector<cpx>> Dt_mu, Dt_148, Dl_mu, Dl_148; // [ci * 8 + si*2 + wi][Q[ci]+1]
            };
            std::vector<ThrBuf> tbuf(n_thr);
            for (int tid = 0; tid < n_thr; ++tid) {
                tbuf[tid].Z_mu.assign(n_c, {});
                tbuf[tid].Z_148.assign(n_c, {});
                tbuf[tid].Dt_mu.resize(n_c * N_SIG * N_W);
                tbuf[tid].Dt_148.resize(n_c * N_SIG * N_W);
                tbuf[tid].Dl_mu.resize(n_c * N_SIG * N_W);
                tbuf[tid].Dl_148.resize(n_c * N_SIG * N_W);
                for (int ci = 0; ci < n_c; ++ci) {
                    for (int si = 0; si < N_SIG; ++si) {
                        for (int wi = 0; wi < N_W; ++wi) {
                            int slot = (ci * N_SIG + si) * N_W + wi;
                            tbuf[tid].Dt_mu[slot].assign(hspecs[ci].Q + 1, 0.0L);
                            tbuf[tid].Dt_148[slot].assign(hspecs[ci].Q + 1, 0.0L);
                            tbuf[tid].Dl_mu[slot].assign(hspecs[ci].Q + 1, 0.0L);
                            tbuf[tid].Dl_148[slot].assign(hspecs[ci].Q + 1, 0.0L);
                        }
                    }
                }
            }

            #pragma omp parallel num_threads(n_thr)
            {
                int tid = omp_get_thread_num();
                ThrBuf& tb = tbuf[tid];
                for (uint32_t b = (uint32_t)tid; b < n_blks; b += (uint32_t)n_thr) {
                    uint32_t L = b * BLK + 1U;
                    uint32_t R = (uint32_t)std::min<uint64_t>(Xe_max, (uint64_t)(b + 1U) * BLK);
                    uint32_t cp_p = cp_lo[b], cp_e = cp_hi[b];
                    cpx cur_mu[N_SIG] = {}, cur_lam[N_SIG] = {};

                    for (uint32_t d = L; d <= R; ++d) {
                        long double ld = std::log((long double)d);
                        long double ang = std::remainder(-(long double)t_val * ld, TWO_PI_L);
                        double sa_d, ca_d;
                        sincos((double)ang, &sa_d, &ca_d);
                        double a0 = std::exp(-0.505 * (double)ld);
                        double e005 = std::exp(-0.005 * (double)ld);
                        double e015 = e005 * e005 * e005;
                        double e030 = e015 * e015;
                        double e050 = e030 * e005 * e005 * e005 * e005;
                        double av[N_SIG] = {a0, a0 * e015, a0 * e015 * e030, a0 * e015 * e030 * e050};

                        int8_t code = ml_code[d];
                        double lsgn = (code > 0) ? 1.0 : -1.0;
                        bool sf = (code == 2 || code == -2);

                        cpx lt[N_SIG];
                        for (int si = 0; si < N_SIG; ++si) {
                            long double lr = (long double)(lsgn * av[si] * ca_d);
                            long double li = (long double)(lsgn * av[si] * sa_d);
                            lt[si] = cpx(lr, li);
                            cur_lam[si] += lt[si];
                            if (sf) cur_mu[si] += lt[si];
                        }

                        if (cp_p < cp_e && M_list[cp_p] == d) {
                            for (int si = 0; si < N_SIG; ++si) {
                                cp_mu[cp_p][si] = cur_mu[si];
                                cp_lam[cp_p][si] = cur_lam[si];
                            }
                            ++cp_p;
                        }

                        for (int ci = 0; ci < n_c; ++ci) {
                            const HorizonSpec& hs = hspecs[ci];
                            if ((uint64_t)d >= hs.Xe) continue;

                            // q = 1 ramp: X0 < d < Xe (always has d > Se)
                            if ((uint64_t)d > hs.X0) {
                                double wv[N_W];
                                hs.ramp.eval_ramp((uint64_t)d, wv);
                                for (int si = 0; si < N_SIG; ++si) {
                                    for (int wi = 0; wi < N_W; ++wi) {
                                        cpx wt = (long double)wv[wi] * lt[si];
                                        tb.Z_148[ci][si][wi] += wt;
                                        if (sf) tb.Z_mu[ci][si][wi] += wt;
                                    }
                                }
                            }

                            // q >= 2 ramp: X0 < q * d < Xe
                            uint32_t q_hi = (uint32_t)((hs.Xe - 1ULL) / (uint64_t)d);
                            if (q_hi >= 2U) {
                                if (q_hi > hs.Q) q_hi = hs.Q;
                                uint32_t q_lo = (uint32_t)(hs.X0 / (uint64_t)d) + 1U;
                                if (q_lo < 2U) q_lo = 2U;
                                if (q_lo <= q_hi) {
                                    bool is_tail = (d > hs.Se);
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        double wv[N_W];
                                        hs.ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                                        for (int si = 0; si < N_SIG; ++si) {
                                            for (int wi = 0; wi < N_W; ++wi) {
                                                int slot = (ci * N_SIG + si) * N_W + wi;
                                                cpx wt = (long double)wv[wi] * lt[si];
                                                if (is_tail) {
                                                    tb.Dt_148[slot][q] += wt;
                                                    if (sf) tb.Dt_mu[slot][q] += wt;
                                                } else {
                                                    tb.Dl_148[slot][q] += wt;
                                                    if (sf) tb.Dl_mu[slot][q] += wt;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    for (int si = 0; si < N_SIG; ++si) {
                        blk_mu[b][si] = cur_mu[si];
                        blk_lam[b][si] = cur_lam[si];
                    }
                }
            }

            // Deterministic sequential prefix-sum lift for checkpoints
            cpx run_mu[N_SIG] = {}, run_lam[N_SIG] = {};
            for (uint32_t b = 0; b < n_blks; ++b) {
                for (uint32_t idx = cp_lo[b]; idx < cp_hi[b]; ++idx) {
                    for (int si = 0; si < N_SIG; ++si) {
                        cp_mu[idx][si] += run_mu[si];
                        cp_lam[idx][si] += run_lam[si];
                    }
                }
                for (int si = 0; si < N_SIG; ++si) {
                    run_mu[si] += blk_mu[b][si];
                    run_lam[si] += blk_lam[b][si];
                }
            }

            auto lookup_cp = [&](uint32_t m_val, int si, bool is148) -> cpx {
                if (m_val == 0) return cpx(0.0L);
                auto it = std::lower_bound(M_list.begin(), M_list.end(), m_val);
                size_t idx = (size_t)(it - M_list.begin());
                return is148 ? cp_lam[idx][si] : cp_mu[idx][si];
            };

            // Evaluate every horizon c and sigma
            for (int ci = 0; ci < n_c; ++ci) {
                const HorizonSpec& hs = hspecs[ci];
                uint32_t Q_max = hs.Q;
                uint32_t sq_Q = isqrt_u64(Q_max);
                long double saddle_ref = (long double)t_val / TWO_PI_L;

                for (int si = 0; si < N_SIG; ++si) {
                    cpx zs = zs_arr[si], z2s = z2s_arr[si], r_px = r_px_arr[si];
                    cpx HQ_mu = H_mu[si][Q_max], HQ_148 = H_148[si][Q_max];

                    // Verify exact Mobius m^2-shift identity on this (c, sigma, t)
                    cpx shift_rhs(0.0L);
                    for (uint32_t m = 1; m <= sq_Q; ++m) {
                        int8_t mc = ml_code[m];
                        if (mc != 2 && mc != -2) continue;
                        long double msgn = (mc > 0) ? 1.0L : -1.0L;
                        long double lm = std::log((long double)m);
                        long double amp2 = std::exp(-2.0L * (long double)SIG_VALS[si] * lm);
                        long double ang2 = -2.0L * (long double)t_val * lm;
                        cpx m2s(msgn * amp2 * std::cos(ang2), msgn * amp2 * std::sin(ang2));
                        shift_rhs += m2s * H_mu[si][Q_max / (m * m)];
                    }
                    long double err_m2_shift = std::abs(HQ_148 - shift_rhs);

                    std::printf("HCELL %s %u %s %.6f %.3f %llu %llu %llu %u %u %.6Lf %.6Lf %.6Lf %.12Lf %.12Lf %.4Le\n",
                        h_label.c_str(), hs.c_mult, SIG_NAMES[si], t_val, SIG_VALS[si],
                        (unsigned long long)k_hor, (unsigned long long)hs.X0, (unsigned long long)hs.Xe,
                        hs.Se, Q_max,
                        (long double)Q_max / saddle_ref,
                        (long double)(Q_max / 4U) / saddle_ref,
                        (long double)(Q_max / 9U) / saddle_ref,
                        std::abs(zs), std::abs(z2s), err_m2_shift);

                    for (int wi = 0; wi < N_W; ++wi) {
                        int slot = (ci * N_SIG + si) * N_W + wi;
                        for (int ring = 0; ring < 2; ++ring) {
                            const bool is148 = (ring == 0);
                            const char* rname = is148 ? "ring_148" : "mu_ring";
                            const auto& Hv = is148 ? H_148[si] : H_mu[si];
                            const cpx HQ = is148 ? HQ_148 : HQ_mu;
                            const cpx headP_Q = HQ - 1.0L;
                            const cpx target = is148 ? r_px : zs;

                            // Reconstruct exact Z, Dt[1..Q_max], Df[1..Q_max] in deterministic thread order
                            cpx p_X0 = lookup_cp((uint32_t)hs.X0, si, is148);
                            cpx p_Se = lookup_cp(hs.Se, si, is148);
                            cpx Z_ramp(0.0L);
                            for (int tid = 0; tid < n_thr; ++tid) {
                                Z_ramp += is148 ? tbuf[tid].Z_148[ci][si][wi] : tbuf[tid].Z_mu[ci][si][wi];
                            }
                            cpx Zv = p_X0 + Z_ramp;

                            std::vector<cpx> Dt(Q_max + 1, 0.0L), Df(Q_max + 1, 0.0L);
                            Dt[1] = (p_X0 - p_Se) + Z_ramp;
                            Df[1] = Zv;
                            for (uint32_t q = 2; q <= Q_max; ++q) {
                                uint32_t q_cut = (uint32_t)(hs.X0 / q);
                                cpx flat_t = (q_cut > hs.Se) ? (lookup_cp(q_cut, si, is148) - p_Se) : cpx(0.0L);
                                cpx flat_l = (q_cut < hs.Se) ? lookup_cp(q_cut, si, is148) : p_Se;
                                cpx rt(0.0L), rl(0.0L);
                                for (int tid = 0; tid < n_thr; ++tid) {
                                    rt += is148 ? tbuf[tid].Dt_148[slot][q] : tbuf[tid].Dt_mu[slot][q];
                                    rl += is148 ? tbuf[tid].Dl_148[slot][q] : tbuf[tid].Dl_mu[slot][q];
                                }
                                Dt[q] = flat_t + rt;
                                Df[q] = Dt[q] + flat_l + rl;
                            }

                            // C_tail and C_full
                            cpx C_tail(0.0L), C_full(0.0L);
                            for (uint32_t q = 1; q <= Q_max; ++q) {
                                if (is148 && !(ml_code[q] == 2 || ml_code[q] == -2)) continue;
                                cpx pq = Hv[q] - Hv[q - 1];
                                C_tail += pq * Dt[q];
                                C_full += pq * Df[q];
                            }

                            cpx low_lean = (Zv - Dt[1]) * target + C_tail - 1.0L;
                            cpx sad_term = (target - HQ) * Dt[1];
                            cpx tot_sad = sad_term + low_lean;

                            cpx a_head = headP_Q * (Dt[1] - Dt[2]);
                            std::vector<cpx> aq(Q_max, 0.0L);
                            cpx T_ab_int(0.0L);
                            for (uint32_t q = 2; q < Q_max; ++q) {
                                aq[q] = (HQ - Hv[q]) * (Dt[q] - Dt[q + 1]);
                                T_ab_int += aq[q];
                            }
                            cpx T_ab = a_head + T_ab_int;
                            cpx Z_tgt = Zv * target;
                            cpx lhs = Z_tgt - 1.0L;
                            long double err_ce = std::abs(lhs - (T_ab + tot_sad));

                            std::printf("CORE %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                                W_NAMES[wi], rname,
                                std::abs(lhs), Z_tgt.real(), Z_tgt.imag(),
                                std::abs(target - HQ),
                                std::abs(a_head), std::abs(T_ab_int), std::abs(T_ab),
                                std::abs(sad_term), std::abs(low_lean), std::abs(tot_sad),
                                cos_angle(T_ab, tot_sad), cos_angle(a_head, tot_sad),
                                err_ce);

                            // Schemes: wave_W900 (0), fLogQ_rung (1), pLogQ_rung (2)
                            int n_sc_eval = (hs.c_mult == 1U) ? 3 : 2;
                            for (int sc = 0; sc < n_sc_eval; ++sc) {
                                auto base_cuts = build_cuts(sc, 2U, Q_max);
                                int B = (int)base_cuts.size() - 1;
                                std::vector<cpx> pkts(B, 0.0L);
                                long double sum_p = 0.0L;
                                for (int bi = 0; bi < B; ++bi) {
                                    cpx ps(0.0L);
                                    for (uint32_t q = base_cuts[bi]; q < base_cuts[bi + 1]; ++q) ps += aq[q];
                                    pkts[bi] = ps;
                                    sum_p += std::abs(ps);
                                }
                                long double off2_ball = std::abs(a_head) + sum_p + std::abs(tot_sad);
                                long double off2_re_sad = (1.0L + tot_sad.real()) - std::abs(a_head) - sum_p;
                                long double ends_ball, ends_mre, ends_mabs;
                                if (B == 0) {
                                    ends_ball = std::abs(lhs);
                                    ends_mre = Z_tgt.real();
                                    ends_mabs = std::abs(Z_tgt);
                                } else if (B == 1) {
                                    cpx core_e = a_head + pkts[0] + tot_sad;
                                    ends_ball = std::abs(core_e);
                                    ends_mre = (1.0L + core_e.real());
                                    ends_mabs = std::abs(1.0L + core_e);
                                } else {
                                    long double mid_l1 = sum_p - std::abs(pkts[0]) - std::abs(pkts[B - 1]);
                                    cpx core_e = a_head + pkts[0] + pkts[B - 1] + tot_sad;
                                    ends_ball = std::abs(core_e) + mid_l1;
                                    ends_mre = (1.0L + core_e.real()) - mid_l1;
                                    ends_mabs = std::abs(1.0L + core_e) - mid_l1;
                                }
                                std::printf("SC %s %s %s %d %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                    W_NAMES[wi], rname, SCHEME_NAMES[sc], B,
                                    off2_ball, off2_re_sad, ends_ball, ends_mre, ends_mabs);

                                // q0 ladder: all 5 at c=1, {2, 30, 900} at c > 1
                                for (int qi = 0; qi < 5; ++qi) {
                                    if (hs.c_mult > 1U && (qi == 1 || qi == 3)) continue;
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
                                    long double b_ball = std::abs(jh) + tL1;
                                    long double re_1pjh = 1.0L + jh.real();
                                    long double m_re = re_1pjh - tL1;
                                    long double m_abs = std::abs(1.0L + jh) - tL1;
                                    std::printf("JH %s %s %s %u %u %d %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                                        W_NAMES[wi], rname, SCHEME_NAMES[sc],
                                        q0, q0_eff, M,
                                        std::abs(jh), re_1pjh, tL1, b_ball, m_re, m_abs, err_j);
                                }
                            }

                            // NORM_FULL (`lowError = 0` identically on I_full = [1, Xe])
                            {
                                cpx inv_cf = 1.0L / C_full;
                                cpx Z_nf = Df[1] * inv_cf;
                                cpx Z_nf_tgt = Z_nf * target;
                                cpx lhs_nf = Z_nf_tgt - 1.0L;
                                cpx sad_nf = ((target - HQ) * Df[1]) * inv_cf;
                                cpx ah_nf = (headP_Q * (Df[1] - Df[2])) * inv_cf;
                                std::vector<cpx> aqf(Q_max, 0.0L);
                                cpx Tab_nf = ah_nf;
                                for (uint32_t q = 2; q < Q_max; ++q) {
                                    aqf[q] = ((HQ - Hv[q]) * (Df[q] - Df[q + 1])) * inv_cf;
                                    Tab_nf += aqf[q];
                                }
                                long double err_nf = std::abs(lhs_nf - (Tab_nf + sad_nf));
                                std::printf("NFC %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                                    W_NAMES[wi], rname,
                                    std::abs(C_full), std::abs(lhs_nf), Z_nf_tgt.real(),
                                    std::abs(Tab_nf), std::abs(sad_nf), err_nf);

                                for (int sc = 0; sc < 2; ++sc) { // wave_W900, fLogQ_rung
                                    auto cuts = build_cuts(sc, 2U, Q_max);
                                    int B = (int)cuts.size() - 1;
                                    long double sum_p = 0.0L;
                                    for (int bi = 0; bi < B; ++bi) {
                                        cpx ps(0.0L);
                                        for (uint32_t q = cuts[bi]; q < cuts[bi + 1]; ++q) ps += aqf[q];
                                        sum_p += std::abs(ps);
                                    }
                                    long double off2_nf = std::abs(ah_nf) + sum_p + std::abs(sad_nf);
                                    long double q_ball[3], q_mre[3], q_mabs[3];
                                    const uint32_t nfq[3] = {2U, 30U, 900U};
                                    for (int qi = 0; qi < 3; ++qi) {
                                        uint32_t q0_eff = std::min(nfq[qi], Q_max);
                                        cpx jh = ah_nf + sad_nf;
                                        for (uint32_t q = 2; q < q0_eff; ++q) jh += aqf[q];
                                        auto tc = build_cuts(sc, q0_eff, Q_max);
                                        long double tL1 = 0.0L;
                                        for (size_t bi = 0; bi + 1 < tc.size(); ++bi) {
                                            cpx ps(0.0L);
                                            for (uint32_t q = tc[bi]; q < tc[bi + 1]; ++q) ps += aqf[q];
                                            tL1 += std::abs(ps);
                                        }
                                        q_ball[qi] = std::abs(jh) + tL1;
                                        q_mre[qi] = (1.0L + jh.real()) - tL1;
                                        q_mabs[qi] = std::abs(1.0L + jh) - tL1;
                                    }
                                    std::printf("NFSC %s %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                        W_NAMES[wi], rname, SCHEME_NAMES[sc], off2_nf,
                                        q_ball[0], q_mre[0], q_mabs[0],
                                        q_ball[1], q_mre[1], q_mabs[1],
                                        q_ball[2], q_mre[2], q_mabs[2]);
                                }
                            }
                        }
                    }
                }
            }
            std::fflush(stdout);
        } else if (mode_tag == "FIBER") {
            // Part 3: Exact Mobius m^2-shift fiber decomposition up to c = 81 (only needs Q <= 50,000!)
            std::string h_label;
            double t_val;
            int n_c;
            std::cin >> h_label >> t_val >> n_c;
            std::vector<uint32_t> c_list(n_c);
            for (int ci = 0; ci < n_c; ++ci) std::cin >> c_list[ci];
            cpx zs_arr[N_SIG], z2s_arr[N_SIG], r_px_arr[N_SIG];
            for (int si = 0; si < N_SIG; ++si) {
                double zr, zi, z2r, z2i;
                std::cin >> zr >> zi >> z2r >> z2i;
                zs_arr[si] = cpx((long double)zr, (long double)zi);
                z2s_arr[si] = cpx((long double)z2r, (long double)z2i);
                r_px_arr[si] = zs_arr[si] / z2s_arr[si];
            }

            uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
            uint64_t x0_base = k_hor * (k_hor + 1ULL);
            std::vector<uint32_t> Q_list(n_c);
            uint32_t Q_top = 0;
            for (int ci = 0; ci < n_c; ++ci) {
                uint64_t x0 = (uint64_t)c_list[ci] * x0_base;
                uint64_t xe = (3ULL * x0) / 2ULL;
                uint32_t se = isqrt_u64(xe);
                Q_list[ci] = (uint32_t)(xe / (uint64_t)(se + 1U));
                if (Q_list[ci] > Q_top) Q_top = Q_list[ci];
            }

            std::vector<cpx> H_mu[N_SIG], H_148[N_SIG];
            for (int si = 0; si < N_SIG; ++si) {
                H_mu[si].assign(Q_top + 1, 0.0L);
                H_148[si].assign(Q_top + 1, 0.0L);
            }
            for (uint32_t q = 1; q <= Q_top; ++q) {
                long double lq = std::log((long double)q);
                long double ang = -(long double)t_val * lq;
                long double ca = std::cos(ang), sa = std::sin(ang);
                bool sf = (ml_code[q] == 2 || ml_code[q] == -2);
                for (int si = 0; si < N_SIG; ++si) {
                    long double amp = std::exp(-(long double)SIG_VALS[si] * lq);
                    cpx qms(amp * ca, amp * sa);
                    H_mu[si][q] = H_mu[si][q - 1] + qms;
                    H_148[si][q] = sf ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                }
            }

            long double saddle_ref = (long double)t_val / TWO_PI_L;
            for (int ci = 0; ci < n_c; ++ci) {
                uint32_t Q = Q_list[ci];
                uint32_t sq_Q = isqrt_u64(Q);
                for (int si = 0; si < N_SIG; ++si) {
                    cpx zs = zs_arr[si], z2s = z2s_arr[si], r_px = r_px_arr[si];
                    cpx inv_z2s = 1.0L / z2s;
                    cpx defect_148 = r_px - H_148[si][Q];

                    cpx F1(0.0L), F2(0.0L), F3(0.0L), F5(0.0L), F6_sq(0.0L);
                    cpx sum_mu_m2s(0.0L), shift_rhs(0.0L);
                    for (uint32_t m = 1; m <= sq_Q; ++m) {
                        int8_t mc = ml_code[m];
                        if (mc != 2 && mc != -2) continue;
                        long double msgn = (mc > 0) ? 1.0L : -1.0L;
                        long double lm = std::log((long double)m);
                        long double amp2 = std::exp(-2.0L * (long double)SIG_VALS[si] * lm);
                        long double ang2 = -2.0L * (long double)t_val * lm;
                        cpx m2s(msgn * amp2 * std::cos(ang2), msgn * amp2 * std::sin(ang2));
                        sum_mu_m2s += m2s;
                        uint32_t q_sub = Q / (m * m);
                        shift_rhs += m2s * H_mu[si][q_sub];
                        cpx fm = m2s * (zs - H_mu[si][q_sub]);
                        if (m == 1) F1 = fm;
                        else if (m == 2) F2 = fm;
                        else if (m == 3) F3 = fm;
                        else if (m == 5) F5 = fm;
                        else if (m >= 6) F6_sq += fm;
                    }
                    cpx F_gt_sq = zs * (inv_z2s - sum_mu_m2s);
                    cpx F_ge_6 = F6_sq + F_gt_sq;
                    long double err_shift = std::abs(H_148[si][Q] - shift_rhs);
                    long double err_recon = std::abs(defect_148 - (F1 + F2 + F3 + F5 + F_ge_6));

                    std::printf("FROW %s %u %s %u %u %.6Lf %.6Lf %.6Lf %.6Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le\n",
                        h_label.c_str(), c_list[ci], SIG_NAMES[si], Q, sq_Q,
                        (long double)Q / saddle_ref,
                        (long double)(Q / 4U) / saddle_ref,
                        (long double)(Q / 9U) / saddle_ref,
                        (long double)(Q / 25U) / saddle_ref,
                        std::abs(defect_148),
                        std::abs(F1), std::abs(F2), std::abs(F3), std::abs(F5),
                        std::abs(F6_sq), std::abs(F_gt_sq), std::abs(F_ge_6),
                        std::abs(zs - H_mu[si][Q]),
                        std::abs(zs - H_mu[si][Q / 4U]),
                        std::abs(zs - H_mu[si][Q / 9U]),
                        cos_angle(F1, defect_148),
                        cos_angle(F2, defect_148),
                        cos_angle(F3, defect_148),
                        cos_angle(F_ge_6, defect_148),
                        err_shift, err_recon);
                }
            }
            std::fflush(stdout);
        }
    }
    return 0;
}
"""


def compile_and_run_cpp_probe(
    zeta_engine: NativeTiltedMellinZeta, ops: OpCounter
) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "probe_rh_horizon_halfplane_kernel.cpp"
    bin_path = SCRATCH_DIR / "probe_rh_horizon_halfplane_kernel"
    src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-fopenmp", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    max_Xe = 0
    for _, t_val, c_list in HEIGHT_SPECS:
        k_hor = int(math.ceil(t_val / TWO_PI))
        x0_base = x_strict_horizon(k_hor)
        for c_mult in c_list:
            xe = (3 * c_mult * x0_base) // 2
            if xe > max_Xe:
                max_Xe = xe

    # Cache zeta(s) and zeta(2s) once per (height, sigma)
    zeta_cache: Dict[str, List[Tuple[complex, complex]]] = {}
    zeta_fe_max_err = 0.0
    stdin_lines: List[str] = []

    for h_label, t_val, c_list in HEIGHT_SPECS:
        z_list: List[Tuple[complex, complex]] = []
        toks: List[str] = ["HEIGHT", h_label, f"{t_val:.12f}", str(len(c_list))] + [str(c) for c in c_list]
        for s_label, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_engine.zeta(s, "primary")
            z2s = zeta_engine.zeta(2.0 * s, "primary")
            if s_label == "0.52":
                z1ms = zeta_engine.zeta(1.0 - s, "primary")
                fe_err = abs(zs - chi_factor(s) * z1ms)
                if fe_err > zeta_fe_max_err:
                    zeta_fe_max_err = fe_err
            z_list.append((zs, z2s))
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        zeta_cache[h_label] = z_list
        stdin_lines.append(" ".join(toks) + "\n")

    # Part 3 Fiber decomposition commands
    height_val_map = {h: tv for h, tv, _ in HEIGHT_SPECS}
    for h_label in FIBER_HEIGHTS:
        t_val = height_val_map[h_label]
        toks = ["FIBER", h_label, f"{t_val:.12f}", str(len(FIBER_HORIZONS))] + [str(c) for c in FIBER_HORIZONS]
        for zs, z2s in zeta_cache[h_label]:
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        stdin_lines.append(" ".join(toks) + "\n")

    proc = subprocess.run(
        [str(bin_path), str(SPACE1_DIR), str(max_Xe)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, Any] = {}
    hcells: Dict[str, Any] = {}
    fiber_rows: Dict[str, Any] = {}
    cur_key = ""

    max_ce_err = 0.0
    max_jh_err = 0.0
    max_nf_err = 0.0
    max_m2_shift_err = 0.0
    max_fiber_shift_err = 0.0
    max_fiber_recon_err = 0.0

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
        elif tag == "HCELL":
            h_lbl = parts[1]
            c_mult = int(parts[2])
            s_lbl = parts[3]
            err_m2 = float(parts[16])
            max_m2_shift_err = max(max_m2_shift_err, err_m2)
            cur_key = f"{h_lbl}__c_{c_mult}__sig_{s_lbl}"
            hcells[cur_key] = {
                "height_label": h_lbl,
                "c": c_mult,
                "sigma_label": s_lbl,
                "t": parts[4],
                "sigma": parts[5],
                "k_hor": int(parts[6]),
                "X_strict": int(parts[7]),
                "X_end": int(parts[8]),
                "S_end": int(parts[9]),
                "q_max": int(parts[10]),
                "Q_over_saddle": fmt_dec(float(parts[11]), 4),
                "Q_div4_over_saddle": fmt_dec(float(parts[12]), 4),
                "Q_div9_over_saddle": fmt_dec(float(parts[13]), 4),
                "abs_zeta_s": fmt_dec(float(parts[14]), 6),
                "abs_zeta_2s": fmt_dec(float(parts[15]), 6),
                "err_mobius_m2_shift": fmt_sci(err_m2, 4),
                "profiles": {},
            }
            ops.inc("horizon_sigma_cells_evaluated")
        elif tag == "CORE":
            wk = f"{parts[1]}__{parts[2]}"
            r_ball = float(parts[3])
            re_zt = float(parts[4])
            err_ce = float(parts[15])
            max_ce_err = max(max_ce_err, err_ce)
            hcells[cur_key]["profiles"][wk] = {
                "R_ball": fmt_dec(r_ball, 6),
                "R_ball_lt_1": r_ball < 1.0,
                "Re_Z_target": fmt_dec(re_zt, 6),
                "Re_Z_target_pos": re_zt > 0.0,
                "Im_Z_target": fmt_dec(float(parts[5]), 6),
                "abs_target_minus_HQ": fmt_dec(float(parts[6]), 6),
                "abs_headP_G2": fmt_dec(float(parts[7]), 6),
                "abs_T_Abel_interior": fmt_dec(float(parts[8]), 6),
                "abs_T_Abel": fmt_dec(float(parts[9]), 6),
                "abs_saddleTerm": fmt_dec(float(parts[10]), 6),
                "abs_lowError": fmt_dec(float(parts[11]), 6),
                "abs_totalSaddle": fmt_dec(float(parts[12]), 6),
                "cos_T_Abel_vs_totalSaddle": fmt_dec(float(parts[13]), 6),
                "cos_headP_G2_vs_totalSaddle": fmt_dec(float(parts[14]), 6),
                "err_complete_error": fmt_sci(err_ce, 4),
                "schemes": {},
                "norm_full": {},
            }
            ops.inc("horizon_core_profiles_evaluated")
        elif tag == "SC":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            off2_ball = float(parts[5])
            off2_re_sad = float(parts[6])
            ends_ball = float(parts[7])
            ends_mre = float(parts[8])
            ends_mabs = float(parts[9])
            hcells[cur_key]["profiles"][wk]["schemes"][sc] = {
                "n_packets": int(parts[4]),
                "OFF2_packet_ball": fmt_dec(off2_ball, 6),
                "OFF2_ball_lt_1": off2_ball < 1.0,
                "OFF2_re_sad_margin": fmt_dec(off2_re_sad, 6),
                "OFF2_re_sad_pos": off2_re_sad > 0.0,
                "ON_jointEnds_ball": fmt_dec(ends_ball, 6),
                "ON_jointEnds_ball_lt_1": ends_ball < 1.0,
                "ON_jointEnds_M_re": fmt_dec(ends_mre, 6),
                "ON_jointEnds_M_re_pos": ends_mre > 0.0,
                "ON_jointEnds_M_abs": fmt_dec(ends_mabs, 6),
                "ON_jointEnds_M_abs_pos": ends_mabs > 0.0,
                "jointHead_by_q0": {},
            }
        elif tag == "JH":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            q0 = int(parts[4])
            q0_eff = int(parts[5])
            m_tail = int(parts[6])
            abs_jh = float(parts[7])
            re_1pjh = float(parts[8])
            t_l1 = float(parts[9])
            b_ball = float(parts[10])
            m_re = float(parts[11])
            m_abs = float(parts[12])
            err_j = float(parts[13])
            max_jh_err = max(max_jh_err, err_j)
            hcells[cur_key]["profiles"][wk]["schemes"][sc]["jointHead_by_q0"][f"q0_{q0}"] = {
                "q0_requested": q0,
                "q0_eff": q0_eff,
                "n_tail_packets": m_tail,
                "abs_jointHead": fmt_dec(abs_jh, 6),
                "Re_one_plus_jointHead": fmt_dec(re_1pjh, 6),
                "tail_packets_L1": fmt_dec(t_l1, 6),
                "ON_ball": fmt_dec(b_ball, 6),
                "ON_ball_lt_1": b_ball < 1.0,
                "M_re": fmt_dec(m_re, 6),
                "M_re_pos": m_re > 0.0,
                "M_abs": fmt_dec(m_abs, 6),
                "M_abs_pos": m_abs > 0.0,
                "err_reassoc": fmt_sci(err_j, 4),
            }
            ops.inc("jointhead_halfplane_evals")
        elif tag == "NFC":
            wk = f"{parts[1]}__{parts[2]}"
            r_nf = float(parts[4])
            re_nf = float(parts[5])
            err_nf = float(parts[8])
            max_nf_err = max(max_nf_err, err_nf)
            hcells[cur_key]["profiles"][wk]["norm_full"] = {
                "abs_C_full": fmt_dec(float(parts[3]), 6),
                "R_ball_nf": fmt_dec(r_nf, 6),
                "R_ball_nf_lt_1": r_nf < 1.0,
                "Re_Z_nf_target": fmt_dec(re_nf, 6),
                "Re_Z_nf_target_pos": re_nf > 0.0,
                "abs_T_Abel_nf": fmt_dec(float(parts[6]), 6),
                "abs_saddleTerm_nf": fmt_dec(float(parts[7]), 6),
                "err_norm_full": fmt_sci(err_nf, 4),
                "schemes": {},
            }
        elif tag == "NFSC":
            wk = f"{parts[1]}__{parts[2]}"
            sc = parts[3]
            off2_nf = float(parts[4])
            q2_b, q2_r, q2_a = float(parts[5]), float(parts[6]), float(parts[7])
            q30_b, q30_r, q30_a = float(parts[8]), float(parts[9]), float(parts[10])
            q900_b, q900_r, q900_a = float(parts[11]), float(parts[12]), float(parts[13])
            hcells[cur_key]["profiles"][wk]["norm_full"]["schemes"][sc] = {
                "OFF2_nf_ball": fmt_dec(off2_nf, 6),
                "OFF2_nf_ball_lt_1": off2_nf < 1.0,
                "q0_2": {
                    "ON_ball": fmt_dec(q2_b, 6),
                    "ON_ball_lt_1": q2_b < 1.0,
                    "M_re": fmt_dec(q2_r, 6),
                    "M_re_pos": q2_r > 0.0,
                    "M_abs": fmt_dec(q2_a, 6),
                    "M_abs_pos": q2_a > 0.0,
                },
                "q0_30": {
                    "ON_ball": fmt_dec(q30_b, 6),
                    "ON_ball_lt_1": q30_b < 1.0,
                    "M_re": fmt_dec(q30_r, 6),
                    "M_re_pos": q30_r > 0.0,
                    "M_abs": fmt_dec(q30_a, 6),
                    "M_abs_pos": q30_a > 0.0,
                },
                "q0_900": {
                    "ON_ball": fmt_dec(q900_b, 6),
                    "ON_ball_lt_1": q900_b < 1.0,
                    "M_re": fmt_dec(q900_r, 6),
                    "M_re_pos": q900_r > 0.0,
                    "M_abs": fmt_dec(q900_a, 6),
                    "M_abs_pos": q900_a > 0.0,
                },
            }
            ops.inc("norm_full_halfplane_evals")
        elif tag == "FROW":
            h_lbl = parts[1]
            c_mult = int(parts[2])
            s_lbl = parts[3]
            err_sh = float(parts[25])
            err_rc = float(parts[26])
            max_fiber_shift_err = max(max_fiber_shift_err, err_sh)
            max_fiber_recon_err = max(max_fiber_recon_err, err_rc)
            fkey = f"{h_lbl}__c_{c_mult}__sig_{s_lbl}"
            fiber_rows[fkey] = {
                "height_label": h_lbl,
                "c": c_mult,
                "sigma_label": s_lbl,
                "q_max": int(parts[4]),
                "sqrt_q_max": int(parts[5]),
                "Q_div1_over_saddle": fmt_dec(float(parts[6]), 4),
                "Q_div4_over_saddle": fmt_dec(float(parts[7]), 4),
                "Q_div9_over_saddle": fmt_dec(float(parts[8]), 4),
                "Q_div25_over_saddle": fmt_dec(float(parts[9]), 4),
                "abs_defect_148": fmt_dec(float(parts[10]), 6),
                "abs_F_m1": fmt_dec(float(parts[11]), 6),
                "abs_F_m2": fmt_dec(float(parts[12]), 6),
                "abs_F_m3": fmt_dec(float(parts[13]), 6),
                "abs_F_m5": fmt_dec(float(parts[14]), 6),
                "abs_F_m6_to_sqrtQ": fmt_dec(float(parts[15]), 6),
                "abs_F_gt_sqrtQ": fmt_dec(float(parts[16]), 6),
                "abs_F_ge_6": fmt_dec(float(parts[17]), 6),
                "abs_zeta_minus_H_Q": fmt_dec(float(parts[18]), 6),
                "abs_zeta_minus_H_Qdiv4": fmt_dec(float(parts[19]), 6),
                "abs_zeta_minus_H_Qdiv9": fmt_dec(float(parts[20]), 6),
                "cos_F1_vs_defect": fmt_dec(float(parts[21]), 6),
                "cos_F2_vs_defect": fmt_dec(float(parts[22]), 6),
                "cos_F3_vs_defect": fmt_dec(float(parts[23]), 6),
                "cos_Fge6_vs_defect": fmt_dec(float(parts[24]), 6),
                "err_mobius_m2_shift": fmt_sci(err_sh, 4),
                "err_fiber_recon": fmt_sci(err_rc, 4),
            }
            ops.inc("mobius_fiber_decompositions")

    all_id_ok = (
        meta.get("dt2_mismatches", 1) == 0
        and meta.get("ext_trial_div_mismatches", 1) == 0
        and zeta_fe_max_err < 1e-10
        and max_ce_err < 1e-10
        and max_jh_err < 1e-10
        and max_nf_err < 1e-10
        and max_m2_shift_err < 1e-10
        and max_fiber_shift_err < 1e-10
        and max_fiber_recon_err < 1e-10
    )
    return {
        "meta": meta,
        "max_zeta_functional_eq_err": fmt_sci(zeta_fe_max_err, 4),
        "max_complete_error_err": fmt_sci(max_ce_err, 4),
        "max_jointHead_reassoc_err": fmt_sci(max_jh_err, 4),
        "max_norm_full_err": fmt_sci(max_nf_err, 4),
        "max_mobius_m2_shift_err": fmt_sci(max_m2_shift_err, 4),
        "max_fiber_m2_shift_err": fmt_sci(max_fiber_shift_err, 4),
        "max_fiber_recon_err": fmt_sci(max_fiber_recon_err, 4),
        "all_identities_ok": all_id_ok,
        "horizon_cells": hcells,
        "part3_fiber_decomposition": fiber_rows,
    }


def build_part1_halfplane_summary(hcells: Dict[str, Any]) -> Dict[str, Any]:
    """Summarize Part 1 (`c = 1`, all 32 cells): M_re > 0 vs EulerBall < 1 vs OFF-2."""
    heights_all = [h for h, _, _ in HEIGHT_SPECS]
    summary: Dict[str, Any] = {}
    strict_dom_checks = 0
    strict_dom_ok = True

    for w_name in WEIGHT_NAMES:
        for r_name in RING_NAMES:
            wk = f"{w_name}__{r_name}"
            per_sig: Dict[str, Any] = {}
            totals: Dict[str, int] = {
                "exact_R_ball_lt_1": 0,
                "exact_Re_pos": 0,
                "OFF2_ball_W900": 0,
                "OFF2_re_sad_W900": 0,
                "ON_ball_q0_2_W900": 0,
                "ON_re_q0_2_W900": 0,
                "ON_abs_q0_2_W900": 0,
                "ON_ball_q0_30_W900": 0,
                "ON_re_q0_30_W900": 0,
                "ON_abs_q0_30_W900": 0,
                "ON_ball_q0_900_W900": 0,
                "ON_re_q0_900_W900": 0,
                "ON_abs_q0_900_W900": 0,
                "ON_re_jointEnds_W900": 0,
                "OFF2_ball_fLogQ": 0,
                "ON_ball_q0_2_fLogQ": 0,
                "ON_re_q0_2_fLogQ": 0,
                "ON_ball_q0_30_fLogQ": 0,
                "ON_re_q0_30_fLogQ": 0,
                "ON_ball_q0_900_fLogQ": 0,
                "ON_re_q0_900_fLogQ": 0,
                "ON_abs_q0_900_fLogQ": 0,
                "NORM_FULL_R_ball": 0,
                "NORM_FULL_Re_pos": 0,
                "NORM_FULL_OFF2_W900": 0,
                "NORM_FULL_ON_ball_q0_2_W900": 0,
                "NORM_FULL_ON_re_q0_2_W900": 0,
                "NORM_FULL_ON_ball_q0_30_W900": 0,
                "NORM_FULL_ON_re_q0_30_W900": 0,
                "NORM_FULL_ON_ball_q0_900_W900": 0,
                "NORM_FULL_ON_re_q0_900_W900": 0,
                "NORM_FULL_ON_abs_q0_900_W900": 0,
                "NORM_FULL_ON_ball_q0_2_fLogQ": 0,
                "NORM_FULL_ON_re_q0_2_fLogQ": 0,
                "NORM_FULL_ON_ball_q0_900_fLogQ": 0,
                "NORM_FULL_ON_re_q0_900_fLogQ": 0,
            }
            for s_lbl, _ in SIGMAS:
                scnt = {k: 0 for k in totals}
                for h_lbl in heights_all:
                    p = hcells[f"{h_lbl}__c_1__sig_{s_lbl}"]["profiles"][wk]
                    w9 = p["schemes"]["wave_W900"]
                    fl = p["schemes"]["fLogQ_rung"]
                    nf = p["norm_full"]
                    nfw9 = nf["schemes"]["wave_W900"]
                    nffl = nf["schemes"]["fLogQ_rung"]

                    # Verify exact hierarchy M_re >= 1 - ON_ball - 1e-5 everywhere
                    for sc_obj in (w9, fl):
                        for qk in ("q0_2", "q0_30", "q0_900"):
                            j = sc_obj["jointHead_by_q0"][qk]
                            strict_dom_checks += 1
                            if float(j["M_re"]) < (1.0 - float(j["ON_ball"])) - 1e-5:
                                strict_dom_ok = False
                            if float(j["M_abs"]) < float(j["M_re"]) - 1e-5:
                                strict_dom_ok = False

                    flags = {
                        "exact_R_ball_lt_1": p["R_ball_lt_1"],
                        "exact_Re_pos": p["Re_Z_target_pos"],
                        "OFF2_ball_W900": w9["OFF2_ball_lt_1"],
                        "OFF2_re_sad_W900": w9["OFF2_re_sad_pos"],
                        "ON_ball_q0_2_W900": w9["jointHead_by_q0"]["q0_2"]["ON_ball_lt_1"],
                        "ON_re_q0_2_W900": w9["jointHead_by_q0"]["q0_2"]["M_re_pos"],
                        "ON_abs_q0_2_W900": w9["jointHead_by_q0"]["q0_2"]["M_abs_pos"],
                        "ON_ball_q0_30_W900": w9["jointHead_by_q0"]["q0_30"]["ON_ball_lt_1"],
                        "ON_re_q0_30_W900": w9["jointHead_by_q0"]["q0_30"]["M_re_pos"],
                        "ON_abs_q0_30_W900": w9["jointHead_by_q0"]["q0_30"]["M_abs_pos"],
                        "ON_ball_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["ON_ball_lt_1"],
                        "ON_re_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["M_re_pos"],
                        "ON_abs_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["M_abs_pos"],
                        "ON_re_jointEnds_W900": w9["ON_jointEnds_M_re_pos"],
                        "OFF2_ball_fLogQ": fl["OFF2_ball_lt_1"],
                        "ON_ball_q0_2_fLogQ": fl["jointHead_by_q0"]["q0_2"]["ON_ball_lt_1"],
                        "ON_re_q0_2_fLogQ": fl["jointHead_by_q0"]["q0_2"]["M_re_pos"],
                        "ON_ball_q0_30_fLogQ": fl["jointHead_by_q0"]["q0_30"]["ON_ball_lt_1"],
                        "ON_re_q0_30_fLogQ": fl["jointHead_by_q0"]["q0_30"]["M_re_pos"],
                        "ON_ball_q0_900_fLogQ": fl["jointHead_by_q0"]["q0_900"]["ON_ball_lt_1"],
                        "ON_re_q0_900_fLogQ": fl["jointHead_by_q0"]["q0_900"]["M_re_pos"],
                        "ON_abs_q0_900_fLogQ": fl["jointHead_by_q0"]["q0_900"]["M_abs_pos"],
                        "NORM_FULL_R_ball": nf["R_ball_nf_lt_1"],
                        "NORM_FULL_Re_pos": nf["Re_Z_nf_target_pos"],
                        "NORM_FULL_OFF2_W900": nfw9["OFF2_nf_ball_lt_1"],
                        "NORM_FULL_ON_ball_q0_2_W900": nfw9["q0_2"]["ON_ball_lt_1"],
                        "NORM_FULL_ON_re_q0_2_W900": nfw9["q0_2"]["M_re_pos"],
                        "NORM_FULL_ON_ball_q0_30_W900": nfw9["q0_30"]["ON_ball_lt_1"],
                        "NORM_FULL_ON_re_q0_30_W900": nfw9["q0_30"]["M_re_pos"],
                        "NORM_FULL_ON_ball_q0_900_W900": nfw9["q0_900"]["ON_ball_lt_1"],
                        "NORM_FULL_ON_re_q0_900_W900": nfw9["q0_900"]["M_re_pos"],
                        "NORM_FULL_ON_abs_q0_900_W900": nfw9["q0_900"]["M_abs_pos"],
                        "NORM_FULL_ON_ball_q0_2_fLogQ": nffl["q0_2"]["ON_ball_lt_1"],
                        "NORM_FULL_ON_re_q0_2_fLogQ": nffl["q0_2"]["M_re_pos"],
                        "NORM_FULL_ON_ball_q0_900_fLogQ": nffl["q0_900"]["ON_ball_lt_1"],
                        "NORM_FULL_ON_re_q0_900_fLogQ": nffl["q0_900"]["M_re_pos"],
                    }
                    for k, v in flags.items():
                        if v:
                            scnt[k] += 1
                            totals[k] += 1
                per_sig[f"sig_{s_lbl}"] = scnt
            summary[wk] = {"total_of_32": totals, "by_sigma_of_8": per_sig}

    # Explicit spotlight on t=1000 and t=20000 at sigma=0.52 (c=1)
    spotlights: Dict[str, Any] = {}
    for h_lbl in ("t_1000", "t_12500", "t_15000", "t_20000"):
        c_obj = hcells[f"{h_lbl}__c_1__sig_0.52"]
        spotlights[h_lbl] = {}
        for wk in ("w5__ring_148", "w_fLogQ_conv__ring_148", "w5__mu_ring"):
            p = c_obj["profiles"][wk]
            w9 = p["schemes"]["wave_W900"]
            fl = p["schemes"]["fLogQ_rung"]
            nfw9 = p["norm_full"]["schemes"]["wave_W900"]
            spotlights[h_lbl][wk] = {
                "R_ball": p["R_ball"],
                "Re_Z_target": p["Re_Z_target"],
                "OFF2_W900": w9["OFF2_packet_ball"],
                "W900_q0_2_ball_vs_Mre": [
                    w9["jointHead_by_q0"]["q0_2"]["ON_ball"],
                    w9["jointHead_by_q0"]["q0_2"]["M_re"],
                    w9["jointHead_by_q0"]["q0_2"]["M_abs"],
                ],
                "W900_q0_30_ball_vs_Mre": [
                    w9["jointHead_by_q0"]["q0_30"]["ON_ball"],
                    w9["jointHead_by_q0"]["q0_30"]["M_re"],
                    w9["jointHead_by_q0"]["q0_30"]["M_abs"],
                ],
                "W900_q0_900_ball_vs_Mre": [
                    w9["jointHead_by_q0"]["q0_900"]["ON_ball"],
                    w9["jointHead_by_q0"]["q0_900"]["M_re"],
                    w9["jointHead_by_q0"]["q0_900"]["M_abs"],
                ],
                "fLogQ_q0_900_ball_vs_Mre": [
                    fl["jointHead_by_q0"]["q0_900"]["ON_ball"],
                    fl["jointHead_by_q0"]["q0_900"]["M_re"],
                    fl["jointHead_by_q0"]["q0_900"]["M_abs"],
                ],
                "NORM_FULL_R_ball_and_Re": [p["norm_full"]["R_ball_nf"], p["norm_full"]["Re_Z_nf_target"]],
                "NORM_FULL_W900_q0_2_ball_vs_Mre": [nfw9["q0_2"]["ON_ball"], nfw9["q0_2"]["M_re"]],
                "NORM_FULL_W900_q0_900_ball_vs_Mre": [nfw9["q0_900"]["ON_ball"], nfw9["q0_900"]["M_re"]],
            }

    return {
        "hierarchy_dom_checks": strict_dom_checks,
        "hierarchy_dom_ok": strict_dom_ok,
        "pass_counts_c1_32cells": summary,
        "spotlights_c1_sig052": spotlights,
    }


def build_part2_horizon_summary(hcells: Dict[str, Any]) -> Dict[str, Any]:
    """Summarize Part 2 horizon scaling `c in {1, 2, 4, 9}` (and `c = 16` up to `t = 15,000`)."""
    # 24-cell core grid (`t <= 15,000`) x `c in {1, 2, 4, 9, 16}`
    core_heights = ("t_14p134725", "t_100", "t_1000", "t_7500p52", "t_12500", "t_15000")
    ext7_heights = core_heights + ("t_20000",)

    def _agg(heights: Sequence[str], c_vals: Sequence[int]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        n_total = len(heights) * len(SIGMAS)
        for wk in ("w5__ring_148", "w_fLogQ_conv__ring_148", "w5__mu_ring"):
            per_c: Dict[str, Any] = {}
            for c_mult in c_vals:
                cnt: Dict[str, int] = {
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
                    "NORM_FULL_R_ball": 0,
                    "NORM_FULL_ON_ball_q0_2_W900": 0,
                    "NORM_FULL_ON_re_q0_2_W900": 0,
                    "NORM_FULL_ON_ball_q0_900_W900": 0,
                    "NORM_FULL_ON_re_q0_900_W900": 0,
                }
                sig_052_passes: Dict[str, int] = {k: 0 for k in cnt}
                sig_0505_passes: Dict[str, int] = {k: 0 for k in cnt}
                for h_lbl in heights:
                    for s_lbl, _ in SIGMAS:
                        p = hcells[f"{h_lbl}__c_{c_mult}__sig_{s_lbl}"]["profiles"][wk]
                        w9 = p["schemes"]["wave_W900"]
                        nf = p["norm_full"]
                        nfw9 = nf["schemes"]["wave_W900"]
                        flags = {
                            "exact_R_ball_lt_1": p["R_ball_lt_1"],
                            "exact_Re_pos": p["Re_Z_target_pos"],
                            "OFF2_ball_W900": w9["OFF2_ball_lt_1"],
                            "ON_ball_q0_2_W900": w9["jointHead_by_q0"]["q0_2"]["ON_ball_lt_1"],
                            "ON_re_q0_2_W900": w9["jointHead_by_q0"]["q0_2"]["M_re_pos"],
                            "ON_ball_q0_30_W900": w9["jointHead_by_q0"]["q0_30"]["ON_ball_lt_1"],
                            "ON_re_q0_30_W900": w9["jointHead_by_q0"]["q0_30"]["M_re_pos"],
                            "ON_ball_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["ON_ball_lt_1"],
                            "ON_re_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["M_re_pos"],
                            "ON_abs_q0_900_W900": w9["jointHead_by_q0"]["q0_900"]["M_abs_pos"],
                            "NORM_FULL_R_ball": nf["R_ball_nf_lt_1"],
                            "NORM_FULL_ON_ball_q0_2_W900": nfw9["q0_2"]["ON_ball_lt_1"],
                            "NORM_FULL_ON_re_q0_2_W900": nfw9["q0_2"]["M_re_pos"],
                            "NORM_FULL_ON_ball_q0_900_W900": nfw9["q0_900"]["ON_ball_lt_1"],
                            "NORM_FULL_ON_re_q0_900_W900": nfw9["q0_900"]["M_re_pos"],
                        }
                        for k, v in flags.items():
                            if v:
                                cnt[k] += 1
                                if s_lbl == "0.52":
                                    sig_052_passes[k] += 1
                                elif s_lbl == "0.505":
                                    sig_0505_passes[k] += 1
                per_c[f"c_{c_mult}"] = {
                    f"total_of_{n_total}": cnt,
                    f"sig_0.52_of_{len(heights)}": sig_052_passes,
                    f"sig_0.505_of_{len(heights)}": sig_0505_passes,
                }
            out[wk] = per_c
        return out

    # Focus height trajectories across c at sigma = 0.52 and sigma = 0.505
    focus_trajs: Dict[str, Any] = {}
    for h_lbl in ("t_1000", "t_12500", "t_15000", "t_20000", "t_25000"):
        c_avail = [c for h, _, cs in HEIGHT_SPECS if h == h_lbl for c in cs]
        focus_trajs[h_lbl] = {}
        for s_lbl in ("0.505", "0.52"):
            focus_trajs[h_lbl][f"sig_{s_lbl}"] = {}
            for wk in ("w5__ring_148", "w5__mu_ring"):
                rows = []
                for c_mult in c_avail:
                    hc = hcells[f"{h_lbl}__c_{c_mult}__sig_{s_lbl}"]
                    p = hc["profiles"][wk]
                    w9 = p["schemes"]["wave_W900"]
                    rows.append(
                        {
                            "c": c_mult,
                            "q_max": hc["q_max"],
                            "Q_over_saddle": hc["Q_over_saddle"],
                            "Q_div4_over_saddle": hc["Q_div4_over_saddle"],
                            "R_ball": p["R_ball"],
                            "Re_Z_target": p["Re_Z_target"],
                            "abs_target_minus_HQ": p["abs_target_minus_HQ"],
                            "abs_T_Abel": p["abs_T_Abel"],
                            "abs_totalSaddle": p["abs_totalSaddle"],
                            "cos_T_Abel_vs_totalSaddle": p["cos_T_Abel_vs_totalSaddle"],
                            "OFF2_W900": w9["OFF2_packet_ball"],
                            "ON_ball_q0_2": w9["jointHead_by_q0"]["q0_2"]["ON_ball"],
                            "M_re_q0_2": w9["jointHead_by_q0"]["q0_2"]["M_re"],
                            "ON_ball_q0_30": w9["jointHead_by_q0"]["q0_30"]["ON_ball"],
                            "M_re_q0_30": w9["jointHead_by_q0"]["q0_30"]["M_re"],
                            "ON_ball_q0_900": w9["jointHead_by_q0"]["q0_900"]["ON_ball"],
                            "M_re_q0_900": w9["jointHead_by_q0"]["q0_900"]["M_re"],
                            "M_abs_q0_900": w9["jointHead_by_q0"]["q0_900"]["M_abs"],
                        }
                    )
                focus_trajs[h_lbl][f"sig_{s_lbl}"][wk] = rows

    # Paired EFT-ON vs EFT-OFF check across all 148 cells (w5__ring_148, wave_W900)
    n_cells = len(hcells)
    on_re_beats_off2_margin = 0
    on_ball_beats_off2 = 0
    for hc in hcells.values():
        w9 = hc["profiles"]["w5__ring_148"]["schemes"]["wave_W900"]
        off2_b = float(w9["OFF2_packet_ball"])
        q2_b = float(w9["jointHead_by_q0"]["q0_2"]["ON_ball"])
        q2_mre = float(w9["jointHead_by_q0"]["q0_2"]["M_re"])
        if q2_b < off2_b:
            on_ball_beats_off2 += 1
        if q2_mre > (1.0 - off2_b):
            on_re_beats_off2_margin += 1

    return {
        "grid_24cells_t_le_15000_c_1_2_4_9_16": _agg(core_heights, (1, 2, 4, 9, 16)),
        "grid_28cells_t_le_20000_c_1_2_4_9": _agg(ext7_heights, (1, 2, 4, 9)),
        "focus_trajectories": focus_trajs,
        "paired_ablation_all_148_cells_w5_ring148_W900": {
            "total_cells": n_cells,
            "ON_ball_q0_2_strictly_beats_OFF2": on_ball_beats_off2,
            "ON_M_re_q0_2_strictly_beats_OFF2_margin": on_re_beats_off2_margin,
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

    # Part 3A + 1A: 66-digit Decimal exact verification (`m^2`-shift + `complete_error` + half-plane identity)
    dec60 = run_decimal_60_verification(rulers, ops)

    # Native zero-table critical zero localization via Hardy-Z sign change + bisection
    zeta_engine = NativeTiltedMellinZeta(ops)
    native_zeros = {
        "gamma_1_native": zeta_engine.locate_native_zero(14.0, step=0.05, max_steps=20),
        "gamma_7500_native": zeta_engine.locate_native_zero(7500.0, step=0.08, max_steps=30),
    }

    # Parts 1, 2, 3 across full 148 `(c, sigma, t)` horizon cells + 120 fiber decomposition rows
    cpp_res = compile_and_run_cpp_probe(zeta_engine, ops)

    part1_summary = build_part1_halfplane_summary(cpp_res["horizon_cells"])
    part2_summary = build_part2_horizon_summary(cpp_res["horizon_cells"])

    all_ok = bool(
        stage0_ok
        and dec60["all_under_1e_50"]
        and cpp_res["all_identities_ok"]
        and part1_summary["hierarchy_dom_ok"]
        and len(cpp_res["horizon_cells"]) == 148
        and len(cpp_res["part3_fiber_decomposition"]) == 120
    )

    receipt: Dict[str, Any] = {
        "mission": "v3.33-DirectRH-HorizonHalfPlane",
        "version": "v3.33-research",
        "script": "probe_rh_horizon_halfplane.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "native_operator_receipts": ops.as_sorted_positive(),
        "stage0_backward_abel2_ok": stage0_ok,
        "native_critical_zeros": native_zeros,
        "decimal66_exact_identities": dec60,
        "part1_halfplane_summary": part1_summary,
        "part2_horizon_summary": part2_summary,
        "cpp_engine_summary": {
            "meta": cpp_res["meta"],
            "max_zeta_functional_eq_err": cpp_res["max_zeta_functional_eq_err"],
            "max_complete_error_err": cpp_res["max_complete_error_err"],
            "max_jointHead_reassoc_err": cpp_res["max_jointHead_reassoc_err"],
            "max_norm_full_err": cpp_res["max_norm_full_err"],
            "max_mobius_m2_shift_err": cpp_res["max_mobius_m2_shift_err"],
            "max_fiber_m2_shift_err": cpp_res["max_fiber_m2_shift_err"],
            "max_fiber_recon_err": cpp_res["max_fiber_recon_err"],
            "all_identities_ok": cpp_res["all_identities_ok"],
            "n_horizon_cells": len(cpp_res["horizon_cells"]),
            "n_fiber_rows": len(cpp_res["part3_fiber_decomposition"]),
        },
        "horizon_cells": cpp_res["horizon_cells"],
        "part3_fiber_decomposition": cpp_res["part3_fiber_decomposition"],
    }

    assert_no_json_floats(receipt)
    LAB_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"Wrote {RECEIPT_PATH} | all_checks_ok={all_ok} | "
        f"horizon_cells={len(cpp_res['horizon_cells'])} | "
        f"fiber_rows={len(cpp_res['part3_fiber_decomposition'])} | "
        f"ops={len(receipt['native_operator_receipts'])}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
