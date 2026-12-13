#!/usr/bin/env python3
"""
Mission `P5-RH-V342A-MABS-SAWTOOTH-SURVEY-1` (`v3.42A` Direct RH Non-Tautological
`q_0 << Q` `M_abs` & `GEM-04` Sawtooth / `m = 2, 3` Fiber-Peel Survey).

Directly tests the open analytic boundary of `v3.37.0` compiled Lean module
`DirectRHMabsFiberSawtooth` across three probes at minimal horizon `c = 1`:
  - Stage 0: 66-digit `Decimal` & exact-`Q` verification of `sqFree_fiber_peel_two_three`,
    `phase148_fiber_two_three_split`, `flicker_sawtooth_window_telescope`,
    `flicker_sawtooth_oscillation_bound`, `sqFree_sawtooth_block_sum`,
    `phase148_sawtooth_window`, packet fiber linearity, and the exact non-circular split
    `1 + jointHead(q_0) == H_free(q_0) + Z * (target - H_Q)`.
  - Stage 1: Zero-table native critical zero localization via Hardy-Z sign change +
    bisection (`gamma_1`, `gamma_10`, `gamma_100`, `gamma_7500`).
  - Probe 1: Exact `v3.33` parity (`t in {7500.52, 15000, 25000}`, `sigma in {0.60, 0.55,
    0.52, 0.505}`) + Non-Tautological interior-cut (`q_0 < Q`, `tail_packets > 0`) scaling
    law across critical-zero lines (`gamma_1, gamma_10, gamma_100, gamma_7500`) and high
    heights (`15000, 25000, 50000, 100000`), `sigma in {0.60, 0.55, 0.52, 0.51, 0.505,
    0.502, 0.501}`, cuts `{2, 6, 30, 210, 900, floor(Q^{1/3}), floor(sqrt(Q)), floor(Q/4)}`.
  - Probe 2: Algebraic `m = 2, 3` fiber peel inside every `#148` tail packet
    (`m = 1, 2, 3, >= 5` shares, `peel23` re-association, dedicated fiber-saddle split,
    `peel_all_sub`) AND `GEM-04` sawtooth window bounds (`phase148_sawtooth_window`,
    `(d-1)/d < 1` oscillation cap on `W = X_0` and `W = 900`, Abel-2 `outerStep + innerTile`,
    phase-blind vs coherent-pulse vs bare `L^1` vs `OFF-2`).
  - Probe 3: Critical-zero approach law (`delta = sigma - 1/2 -> 0+` along `gamma_1,
    gamma_10, gamma_100, gamma_7500`), exact `O(Q)` sweep for minimum cut `q_0^*(sigma, t)`
    and `q_0^* / Q`, plus explicit non-circular margin diagnosis (`M_abs_noncirc` using ONLY
    `H_free(q_0)` and `||Z|| * |target - H_Q|`).

Strict Isolation & `NFF-LAW-2c` / `0xFF-01` Hygiene Contract:
  - Writes ONLY `receipt_rh_mabs_sawtooth_v342a.json` inside
    `v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab/`.
  - C++17 deterministic Space-#1 + `#171` prime-bank kernel compiled strictly in
    `/tmp/v342a_rh_mabs_sawtooth/`.
  - ZERO probabilistic primality tests, ZERO external zero tables, ZERO JSON floats,
    ZERO wall-clock timestamps, `sys.dont_write_bytecode = True`, `sort_keys=True`.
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
    icbrt_exact,
    quintic_outward_w5_rat,
    x_strict_horizon,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (  # noqa: E402
    backward_abel2_weights,
)
from eft_kernel_lib.ref.space_access import EFTSpace  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import isqrt_exact  # noqa: E402

LAB_DIR = REPO_ROOT / "research" / "v3_42A_DirectRH_Mabs_Sawtooth_Survey1_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_rh_mabs_sawtooth_v342a.json"
V333_RECEIPT_PATH = (
    REPO_ROOT / "research" / "v3_33_DirectRH_HorizonHalfPlane_Lab" / "receipt_rh_horizon_halfplane.json"
)
SPACE1_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid")
SCRATCH_DIR = Path("/tmp/v342a_rh_mabs_sawtooth")

SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.501", 0.501),
    ("0.502", 0.502),
    ("0.505", 0.505),
    ("0.51", 0.51),
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
)
V333_PARITY_SIGMAS: Tuple[str, ...] = ("0.505", "0.52", "0.55", "0.60")
V333_PARITY_HEIGHTS: Tuple[str, ...] = ("t_7500p52", "t_15000", "t_25000")
CUT_NAMES: Tuple[str, ...] = (
    "q0_2",
    "q0_6",
    "q0_30",
    "q0_210",
    "q0_900",
    "q0_cbrtQ",
    "q0_sqrtQ",
    "q0_Qdiv4",
)
SCHEMES: Tuple[str, ...] = ("wave_W900", "fLogQ_rung")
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
# 0. Zero-Float Serialization, Round-Trip Guard & Operator Counters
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


def assert_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise TypeError(f"Forbidden raw JSON float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


def reject_float(s: str) -> Any:
    raise ValueError(f"Forbidden JSON float literal encountered on reload: {s!r}")


class OpCounter:
    def __init__(self) -> None:
        self.counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self.counts[key] = self.counts.get(key, 0) + int(delta)

    def as_sorted_positive(self) -> Dict[str, int]:
        return {k: v for k, v in sorted(self.counts.items()) if v > 0}


# ---------------------------------------------------------------------------
# 1. Pure-Q Native Rulers, Sawtooth Identity & 66-Digit Decimal Exact Checks
# ---------------------------------------------------------------------------


def inv_pulse(x: int, d: int) -> int:
    return x // d - (x - 1) // d


def div_pulse_q(d: int, x: int) -> Fraction:
    return Fraction(inv_pulse(x, d))


def saw_q(d: int, x: int) -> Fraction:
    return Fraction(x % d, d)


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


def run_stage0_exact_identities(rulers: Dict[str, List[int]], ops: OpCounter) -> Dict[str, Any]:
    """
    Exact Q + 66-digit Decimal verification of every compiled v3.37.0 identity:
      1. `flicker_sawtooth_window_telescope`, `flicker_sawtooth_oscillation_bound`,
         `sqFree_sawtooth_block_sum` over exact `Q`.
      2. `phase148_fiber_two_three_split` & `phase148_sawtooth_window` in 66-digit `Decimal`
         at `t = 49.773832` (`Q = 9`) and `t = 100.0` (`Q = 19`), `sigma in {0.505, 0.52, 0.60}`.
      3. Exact `#148` packet fiber peel linearity + exact non-circular decomposition
         `1 + jointHead(q_0) == H_free(q_0) + Z * (target - H_Q)`.
    """
    sp = EFTSpace()
    b_even = _bernoulli_even_q(22)

    # Pure-Q GEM-04 sawtooth identity verification on multiple (D, L, U) windows
    q_saw_windows = ((19, 0, 272), (19, 17, 272), (30, 0, 900), (46, 47, 1482))
    q_saw_ok = True
    q_saw_checks = 0
    for D_lim, L_w, U_w in q_saw_windows:
        mu_sq = [0] * (D_lim + 1)
        for d in range(1, D_lim + 1):
            rec = sp.cardinal(d)
            mu_sq[d] = 1 if (rec.small_omega == rec.big_omega) else 0
        ops.inc("stage0_space1_reads", D_lim)
        # Verify per-divisor telescope and oscillation bound
        for d in range(1, D_lim + 1):
            lhs = sum(div_pulse_q(d, x) for x in range(L_w + 1, U_w + 1))
            saw_diff = saw_q(d, L_w) - saw_q(d, U_w)
            rhs = Fraction(U_w - L_w, d) + saw_diff
            if lhs != rhs or abs(saw_diff) > Fraction(d - 1, d):
                q_saw_ok = False
            q_saw_checks += 1
        # Verify sqFree_sawtooth_block_sum with w(d) = 1 / (d + 1)
        lhs_blk = Fraction(0)
        for x in range(L_w + 1, U_w + 1):
            for d in range(1, D_lim + 1):
                if mu_sq[d]:
                    lhs_blk += Fraction(1, d + 1) * div_pulse_q(d, x)
        rhs_main = sum(
            Fraction(1, d + 1) * Fraction(U_w - L_w, d) for d in range(1, D_lim + 1) if mu_sq[d]
        )
        rhs_err = sum(
            Fraction(1, d + 1) * (saw_q(d, L_w) - saw_q(d, U_w)) for d in range(1, D_lim + 1) if mu_sq[d]
        )
        if lhs_blk != rhs_main + rhs_err:
            q_saw_ok = False
        ops.inc("stage0_exact_q_sawtooth_checks", D_lim + 1)

    # 66-digit Decimal check of phase148_fiber_two_three_split, phase148_sawtooth_window,
    # packet fiber linearity, and non-circular jointHead split
    prec = 66
    max_peel23_err = Decimal(0)
    max_saw148_err = Decimal(0)
    max_pkt_fiber_err = Decimal(0)
    max_noncirc_id_err = Decimal(0)
    dec_cases = 0

    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi(prec)
        for t_str, k_hor in (("49.773832", 8), ("100.0", 16)):
            x0 = x_strict_horizon(k_hor)
            xe = (3 * x0) // 2
            se = isqrt_exact(xe)
            qm = xe // (se + 1)
            sq_qm = isqrt_exact(qm)

            mu_d = [0] * (xe + 1)
            lam_d = [0] * (xe + 1)
            for n in range(1, xe + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            ops.inc("stage0_space1_reads", xe)

            wtbl = [Decimal(0)] * (xe + 1)
            for n in range(1, xe + 1):
                if n <= x0:
                    wq = Fraction(1)
                elif n >= xe:
                    wq = Fraction(0)
                else:
                    wq = quintic_outward_w5_rat(Fraction(n - x0, xe - x0))
                wtbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)

            for sig_str in ("0.505", "0.52", "0.60"):
                s = (Decimal(sig_str), Decimal(t_str))
                s2 = (Decimal(2) * s[0], Decimal(2) * s[1])
                sm1 = (s[0] - Decimal(1), s[1])
                zs = zeta_decimal_60(sig_str, t_str, b_even, prec + 2)
                z2s = zeta_decimal_60(str(s2[0]), str(s2[1]), b_even, prec + 2)
                target = _c_div(zs, z2s)

                npows = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
                mpows2 = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(m, s2, pi_d) for m in range(1, sq_qm + 2)]
                sm1pows = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(d, sm1, pi_d) for d in range(1, qm + 1)]

                H_mu = [(Decimal(0), Decimal(0))] * (qm + 1)
                H_148 = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    H_mu[q] = _c_add(H_mu[q - 1], npows[q])
                    H_148[q] = _c_add(H_148[q - 1], npows[q]) if mu_d[q] != 0 else H_148[q - 1]

                # 1. Exact phase148_fiber_two_three_split (Q >= 9)
                rhs_p23 = _c_sub(
                    _c_sub(H_mu[qm], _c_mul(mpows2[2], H_mu[qm // 4])),
                    _c_mul(mpows2[3], H_mu[qm // 9]),
                )
                for m in range(5, sq_qm + 1):
                    if mu_d[m] != 0:
                        trm = _c_mul(mpows2[m], H_mu[qm // (m * m)])
                        if mu_d[m] < 0:
                            trm = (-trm[0], -trm[1])
                        rhs_p23 = _c_add(rhs_p23, trm)
                max_peel23_err = max(max_peel23_err, _c_abs(_c_sub(H_148[qm], rhs_p23)))

                # 2. Exact phase148_sawtooth_window on (0, x0]
                lhs_sw = (Decimal(0), Decimal(0))
                saw_sw = (Decimal(0), Decimal(0))
                for d in range(1, qm + 1):
                    if mu_d[d] == 0:
                        continue
                    cnt_d = Decimal(x0 // d)
                    lhs_sw = _c_add(lhs_sw, (cnt_d * sm1pows[d][0], cnt_d * sm1pows[d][1]))
                    sdiff = -Decimal(x0 % d) / Decimal(d)
                    saw_sw = _c_add(saw_sw, (sdiff * sm1pows[d][0], sdiff * sm1pows[d][1]))
                rhs_sw = _c_add((Decimal(x0) * H_148[qm][0], Decimal(x0) * H_148[qm][1]), saw_sw)
                max_saw148_err = max(max_saw148_err, _c_abs(_c_sub(lhs_sw, rhs_sw)) / Decimal(x0))

                # 3. Exact packet fiber linearity & non-circular jointHead split at q0 = 2 and q0 = 6
                Z_val = (Decimal(0), Decimal(0))
                for d in range(1, xe + 1):
                    if wtbl[d] != 0:
                        fac = Decimal(lam_d[d]) * wtbl[d]
                        Z_val = _c_add(Z_val, (fac * npows[d][0], fac * npows[d][1]))
                D_t = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    acc = (Decimal(0), Decimal(0))
                    for d in range(se + 1, xe // q + 1):
                        if wtbl[q * d] != 0:
                            fac = Decimal(lam_d[d]) * wtbl[q * d]
                            acc = _c_add(acc, (fac * npows[d][0], fac * npows[d][1]))
                    D_t[q] = acc
                C_t = (Decimal(0), Decimal(0))
                for q in range(1, qm + 1):
                    if mu_d[q] != 0:
                        C_t = _c_add(C_t, _c_mul(npows[q], D_t[q]))

                low_l = _c_sub(_c_add(_c_mul(_c_sub(Z_val, D_t[1]), target), C_t), (Decimal(1), Decimal(0)))
                sad_all = _c_add(_c_mul(_c_sub(target, H_148[qm]), D_t[1]), low_l)
                a_head = _c_mul(_c_sub(H_148[qm], (Decimal(1), Decimal(0))), _c_sub(D_t[1], D_t[2]))

                # Fiber partial sums H^(1), H^(2), H^(3), H^(>=5)
                H1 = H_mu
                H2 = [(Decimal(0), Decimal(0))] * (qm + 1)
                H3 = [(Decimal(0), Decimal(0))] * (qm + 1)
                H5 = [(Decimal(0), Decimal(0))] * (qm + 1)
                for q in range(1, qm + 1):
                    t2 = _c_mul(mpows2[2], H_mu[q // 4])
                    H2[q] = (-t2[0], -t2[1])
                    t3 = _c_mul(mpows2[3], H_mu[q // 9])
                    H3[q] = (-t3[0], -t3[1])
                    acc5 = (Decimal(0), Decimal(0))
                    for m in range(5, isqrt_exact(q) + 1):
                        if mu_d[m] != 0:
                            tm = _c_mul(mpows2[m], H_mu[q // (m * m)])
                            if mu_d[m] < 0:
                                tm = (-tm[0], -tm[1])
                            acc5 = _c_add(acc5, tm)
                    H5[q] = acc5

                aq = [(Decimal(0), Decimal(0))] * qm
                pkt_sum_148 = (Decimal(0), Decimal(0))
                pkt_sum_fib = (Decimal(0), Decimal(0))
                for q in range(2, qm):
                    dD = _c_sub(D_t[q], D_t[q + 1])
                    aq[q] = _c_mul(_c_sub(H_148[qm], H_148[q]), dD)
                    p1 = _c_mul(_c_sub(H1[qm], H1[q]), dD)
                    p2 = _c_mul(_c_sub(H2[qm], H2[q]), dD)
                    p3 = _c_mul(_c_sub(H3[qm], H3[q]), dD)
                    p5 = _c_mul(_c_sub(H5[qm], H5[q]), dD)
                    pkt_sum_148 = _c_add(pkt_sum_148, aq[q])
                    pkt_sum_fib = _c_add(pkt_sum_fib, _c_add(_c_add(p1, p2), _c_add(p3, p5)))
                max_pkt_fiber_err = max(max_pkt_fiber_err, _c_abs(_c_sub(pkt_sum_148, pkt_sum_fib)))

                for q0 in (2, 6):
                    jh = _c_add(a_head, sad_all)
                    for q in range(2, q0):
                        jh = _c_add(jh, aq[q])
                    one_p_jh = _c_add((Decimal(1), Decimal(0)), jh)
                    h_free = _c_mul(Z_val, H_148[qm])
                    for q in range(q0, qm + 1):
                        if mu_d[q] != 0:
                            h_free = _c_add(h_free, _c_mul(npows[q], _c_sub(D_t[q], D_t[q0])))
                    z_def = _c_mul(Z_val, _c_sub(target, H_148[qm]))
                    max_noncirc_id_err = max(max_noncirc_id_err, _c_abs(_c_sub(one_p_jh, _c_add(h_free, z_def))))

                dec_cases += 1
                ops.inc("stage0_decimal66_identity_checks")

    # Quick backward_abel2_weights primitive check (v3.29)
    ws_s0 = [Fraction(1, k + 2) for k in range(6)]
    bw_s0 = backward_abel2_weights(ws_s0)
    b_abel2_ok = len(bw_s0) == 6 and bw_s0[0] == ws_s0[0] - 2 * ws_s0[1] + ws_s0[2] and bw_s0[-1] == ws_s0[-1]
    ops.inc("stage0_backward_abel2_checks")

    all_ok = (
        q_saw_ok
        and b_abel2_ok
        and max_peel23_err < Decimal("1e-50")
        and max_saw148_err < Decimal("1e-50")
        and max_pkt_fiber_err < Decimal("1e-50")
        and max_noncirc_id_err < Decimal("1e-50")
    )
    return {
        "precision_digits": prec,
        "exact_q_sawtooth_checks": q_saw_checks,
        "exact_q_sawtooth_ok": q_saw_ok,
        "backward_abel2_ok": b_abel2_ok,
        "decimal66_cases_verified": dec_cases,
        "max_peel23_err": fmt_sci(float(max_peel23_err), 4),
        "max_sawtooth148_err": fmt_sci(float(max_saw148_err), 4),
        "max_packet_fiber_linearity_err": fmt_sci(float(max_pkt_fiber_err), 4),
        "max_noncirc_split_err": fmt_sci(float(max_noncirc_id_err), 4),
        "all_ok": all_ok,
    }


# ---------------------------------------------------------------------------
# 2. High-Height Native Zeta Engine & Zero-Table Critical Zero Locator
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
    """Zero-table native Riemann zeta(s) engine accurate through t = 100,000."""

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

    def _bisect_bracket(self, a: float, b: float, za: float) -> Tuple[float, complex, complex]:
        for _ in range(50):
            mid = 0.5 * (a + b)
            zm = self.hardy_Z(mid, "primary")
            if za * zm <= 0.0:
                b = mid
            else:
                a, za = mid, zm
        t_star = 0.5 * (a + b)
        zp = self.zeta(complex(0.5, t_star), "primary")
        zc = self.zeta(complex(0.5, t_star), "cross_check")
        self.ops.inc("native_critical_zeros_located")
        return t_star, zp, zc

    def locate_indexed_zeros(self, targets: Sequence[int]) -> Dict[int, Dict[str, Any]]:
        """Sequentially count Hardy-Z sign changes from t = 10.0 to locate exact ordinal zeros."""
        max_idx = max(targets)
        want = set(targets)
        found: Dict[int, Dict[str, Any]] = {}
        t0 = 10.0
        z0 = self.hardy_Z(t0, "fast_scan")
        step = 0.12
        idx = 0
        while idx < max_idx:
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                idx += 1
                if idx in want:
                    t_star, zp, zc = self._bisect_bracket(t0, t1, z0)
                    found[idx] = {
                        "zero_ordinal": idx,
                        "bracket_lo": fmt_dec(t0, 6),
                        "bracket_hi": fmt_dec(t1, 6),
                        "t_zero_native": fmt_dec(t_star, 12),
                        "t_val_exact_f": t_star,
                        "abs_zeta_primary": fmt_sci(abs(zp), 4),
                        "contour_cross_check_diff": fmt_sci(abs(zp - zc), 4),
                    }
            t0, z0 = t1, z1
        return found

    def locate_next_zero_above(self, t_start: float, step: float = 0.08, max_steps: int = 80) -> Dict[str, Any]:
        t0 = t_start
        z0 = self.hardy_Z(t0, "fast_scan")
        for _ in range(max_steps):
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                t_star, zp, zc = self._bisect_bracket(t0, t1, z0)
                return {
                    "scan_start": fmt_dec(t_start, 6),
                    "t_zero_native": fmt_dec(t_star, 12),
                    "t_val_exact_f": t_star,
                    "abs_zeta_primary": fmt_sci(abs(zp), 4),
                    "contour_cross_check_diff": fmt_sci(abs(zp - zc), 4),
                }
            t0, z0 = t1, z1
        raise RuntimeError(f"No Hardy-Z sign change from {t_start}")


# ---------------------------------------------------------------------------
# 3. C++17 Deterministic Space-#1 + #171 Survey Kernel (Probes 1, 2, 3)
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

struct RungData {
    uint64_t mk, mk1;
    double kf, w, inv_w, a, b, ab;
};

static inline RungData make_rung(const uint64_t* marks, int k) {
    RungData rd;
    rd.mk = marks[k];
    rd.mk1 = marks[k + 1];
    rd.kf = (double)k;
    rd.w = (double)(marks[k + 1] - marks[k]);
    double v = (double)(marks[k + 2] - marks[k + 1]);
    rd.inv_w = 1.0 / rd.w;
    rd.a = 1.0 / (rd.w * (2.0 * rd.w - 1.0));
    rd.b = (2.0 * v - 2.0 * rd.w - 1.0) / (rd.w * (2.0 * v - 1.0));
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

static inline double eval_fast_rung(const RungData& r0, const RungData& r1, uint64_t x) {
    const RungData& rd = (x < r0.mk1) ? r0 : r1;
    double s = (double)(x - rd.mk);
    double wm = rd.w - s;
    return rd.kf + s * rd.inv_w + (rd.ab * s * wm) / (rd.a * s + rd.b * wm);
}

struct RampEval {
    uint64_t X0, Xe, W;
    double inv_W;
    RungData f_r0, f_r1;
    double f0, inv_df;

    void init(uint64_t x0, uint64_t xe) {
        X0 = x0; Xe = xe; W = xe - x0;
        inv_W = 1.0 / (double)W;
        int fk0 = find_rung_idx(FACT_MARKS, 15, X0);
        int fk1 = find_rung_idx(FACT_MARKS, 15, Xe);
        if (fk1 > fk0 + 1) { std::fprintf(stderr, "Rung span > 1\n"); std::exit(9); }
        f_r0 = make_rung(FACT_MARKS, fk0);
        f_r1 = make_rung(FACT_MARKS, fk1);
        f0 = eval_fast_rung(f_r0, f_r1, X0);
        double fe = eval_fast_rung(f_r0, f_r1, Xe);
        inv_df = 1.0 / (fe - f0);
    }

    inline void eval_ramp(uint64_t n, double out[2]) const {
        double u_lin = (double)(n - X0) * inv_W;
        double u_f = (eval_fast_rung(f_r0, f_r1, n) - f0) * inv_df;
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

static constexpr int N_SIG = 7;
static constexpr int N_W = 2;
static const char* SIG_NAMES[N_SIG] = {"0.501", "0.502", "0.505", "0.51", "0.52", "0.55", "0.60"};
static const double SIG_VALS[N_SIG] = {0.501, 0.502, 0.505, 0.51, 0.52, 0.55, 0.60};
static const char* W_NAMES[N_W] = {"w5", "w_fLogQ_conv"};
static const char* SCHEME_NAMES[2] = {"wave_W900", "fLogQ_rung"};
static const char* CUT_LABELS[8] = {"q0_2", "q0_6", "q0_30", "q0_210", "q0_900", "q0_cbrtQ", "q0_sqrtQ", "q0_Qdiv4"};

static std::vector<uint32_t> build_cuts(int scheme_id, uint32_t q_lo, uint32_t Q_max) {
    std::vector<uint32_t> cuts;
    if (q_lo >= Q_max) {
        cuts.push_back(Q_max);
        return cuts;
    }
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

static bool is_knot(int scheme_id, uint32_t q) {
    if (scheme_id == 0) return (q > 0U && (q % 900U) == 0U);
    for (int i = 0; i < 15; ++i) {
        if (FACT_MARKS[i] == (uint64_t)q) return true;
    }
    return false;
}

// Exact O(Q) backward sweep to find smallest q0* in [2, Q-1] where M_abs(q0*) > 0.
// Returns {q0_star, tail_packets_at_star, m_abs_at_star, found_nondeg}
struct MinCutResult {
    uint32_t q0_star;
    int tail_pkts;
    long double m_abs_val;
    int found;
};

static MinCutResult find_min_cut_mabs(
    int scheme_id,
    uint32_t Q_max,
    const cpx& Z_tgt,
    const std::vector<cpx>& term_q
) {
    // At any q0 in [2, Q_max - 1]:
    //   tail_sum(q0) = sum_{q=q0}^{Q_max-1} term_q[q]
    //   head(q0) = Z_tgt - tail_sum(q0)
    //   M_abs(q0) = |head(q0)| - tail_l1(q0)
    // Walk q0 from Q_max - 1 down to 2, maintaining exact suffix packet norms in O(1)/step.
    MinCutResult res{Q_max, 0, std::abs(Z_tgt), 0};
    if (Q_max <= 2U) return res;

    cpx tail_sum(0.0L);
    cpx cur_pkt(0.0L);
    long double full_suffix_l1 = 0.0L;
    int full_suffix_cnt = 0;

    for (uint32_t q = Q_max - 1U; q >= 2U; --q) {
        tail_sum += term_q[q];
        cur_pkt += term_q[q];
        long double t_l1 = full_suffix_l1 + std::abs(cur_pkt);
        int n_pkts = full_suffix_cnt + 1;
        long double m_abs = std::abs(Z_tgt - tail_sum) - t_l1;
        if (m_abs > 0.0L) {
            res.q0_star = q;
            res.tail_pkts = n_pkts;
            res.m_abs_val = m_abs;
            res.found = 1;
        }
        // If q itself is a scheme knot > 2, then when stepping to q-1 the current packet
        // [q, next_knot) closes and becomes a full suffix packet!
        if (q > 2U && is_knot(scheme_id, q)) {
            full_suffix_l1 += std::abs(cur_pkt);
            full_suffix_cnt += 1;
            cur_pkt = cpx(0.0L);
        }
    }
    return res;
}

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

        const uint32_t SEG = 1U << 19;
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

        uint32_t cks[14] = {
            10000019U, 10000020U, 23754629U, 53488215U, 63337722U, 95006583U,
            120000007U, 150000000U, 200000003U, 253334972U, 300000007U, 350000000U,
            379999999U, max_N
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
        if (mode_tag != "HEIGHT") break;
        std::string h_label;
        double t_val;
        std::cin >> h_label >> t_val;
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
        uint64_t Xe = (3ULL * X0) / 2ULL;
        uint32_t Se = isqrt_u64(Xe);
        uint32_t Q_max = (uint32_t)(Xe / (uint64_t)(Se + 1U));
        uint32_t sq_Q = isqrt_u64(Q_max);
        uint32_t cbrt_Q = icbrt_u64(Q_max);
        RampEval ramp;
        ramp.init(X0, Xe);

        // Precompute H_mu, H_148, and GEM-04 sawtooth prefix sums up to Q_max
        std::vector<cpx> H_mu[N_SIG], H_148[N_SIG];
        std::vector<cpx> pulse_X0[N_SIG], saw_ex_X0[N_SIG], pulse_900[N_SIG], saw_ex_900[N_SIG];
        std::vector<long double> pulse_L1_X0[N_SIG], saw_cap_X0[N_SIG], pulse_L1_900[N_SIG], saw_cap_900[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            H_mu[si].assign(Q_max + 1, 0.0L);
            H_148[si].assign(Q_max + 1, 0.0L);
            pulse_X0[si].assign(Q_max + 1, 0.0L);
            saw_ex_X0[si].assign(Q_max + 1, 0.0L);
            pulse_900[si].assign(Q_max + 1, 0.0L);
            saw_ex_900[si].assign(Q_max + 1, 0.0L);
            pulse_L1_X0[si].assign(Q_max + 1, 0.0L);
            saw_cap_X0[si].assign(Q_max + 1, 0.0L);
            pulse_L1_900[si].assign(Q_max + 1, 0.0L);
            saw_cap_900[si].assign(Q_max + 1, 0.0L);
        }
        for (uint32_t q = 1; q <= Q_max; ++q) {
            long double lq = std::log((long double)q);
            long double ang = -(long double)t_val * lq;
            long double ca = std::cos(ang), sa = std::sin(ang);
            bool sf = (ml_code[q] == 2 || ml_code[q] == -2);
            uint64_t cnt_x0 = X0 / (uint64_t)q;
            uint64_t rem_x0 = X0 % (uint64_t)q;
            uint64_t cnt_900 = 900ULL / (uint64_t)q;
            uint64_t rem_900 = 900ULL % (uint64_t)q;
            long double osc_cap = (long double)(q - 1U) / (long double)q;
            long double sd_x0 = -((long double)rem_x0) / (long double)q;
            long double sd_900 = -((long double)rem_900) / (long double)q;
            for (int si = 0; si < N_SIG; ++si) {
                long double amp = std::exp(-(long double)SIG_VALS[si] * lq);
                cpx qms(amp * ca, amp * sa);
                H_mu[si][q] = H_mu[si][q - 1] + qms;
                H_148[si][q] = sf ? (H_148[si][q - 1] + qms) : H_148[si][q - 1];
                if (sf) {
                    cpx q_1ms = qms * (long double)q;
                    long double amp_1ms = amp * (long double)q;
                    pulse_X0[si][q] = pulse_X0[si][q - 1] + q_1ms * (long double)cnt_x0;
                    saw_ex_X0[si][q] = saw_ex_X0[si][q - 1] + q_1ms * sd_x0;
                    pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1] + amp_1ms * (long double)cnt_x0;
                    saw_cap_X0[si][q] = saw_cap_X0[si][q - 1] + (rem_x0 == 0ULL ? 0.0L : amp_1ms * osc_cap);

                    pulse_900[si][q] = pulse_900[si][q - 1] + q_1ms * (long double)cnt_900;
                    saw_ex_900[si][q] = saw_ex_900[si][q - 1] + q_1ms * sd_900;
                    pulse_L1_900[si][q] = pulse_L1_900[si][q - 1] + amp_1ms * (long double)cnt_900;
                    saw_cap_900[si][q] = saw_cap_900[si][q - 1] + (rem_900 == 0ULL ? 0.0L : amp_1ms * osc_cap);
                } else {
                    pulse_X0[si][q] = pulse_X0[si][q - 1];
                    saw_ex_X0[si][q] = saw_ex_X0[si][q - 1];
                    pulse_L1_X0[si][q] = pulse_L1_X0[si][q - 1];
                    saw_cap_X0[si][q] = saw_cap_X0[si][q - 1];
                    pulse_900[si][q] = pulse_900[si][q - 1];
                    saw_ex_900[si][q] = saw_ex_900[si][q - 1];
                    pulse_L1_900[si][q] = pulse_L1_900[si][q - 1];
                    saw_cap_900[si][q] = saw_cap_900[si][q - 1];
                }
            }
        }

        // Collect sorted unique flat-prefix checkpoint indices
        std::vector<uint32_t> M_list;
        M_list.reserve(Q_max + 4);
        M_list.push_back(Se);
        M_list.push_back((uint32_t)X0);
        for (uint32_t q = 2; q <= Q_max; ++q) M_list.push_back((uint32_t)(X0 / q));
        std::sort(M_list.begin(), M_list.end());
        M_list.erase(std::unique(M_list.begin(), M_list.end()), M_list.end());
        const size_t n_cp = M_list.size();

        const uint32_t BLK = 65536U;
        uint32_t n_blks = (uint32_t)((Xe + BLK - 1ULL) / BLK);
        int n_thr = (n_blks >= 10U) ? 10 : 1;

        std::vector<uint32_t> cp_lo(n_blks), cp_hi(n_blks);
        for (uint32_t b = 0; b < n_blks; ++b) {
            uint32_t L = b * BLK + 1U;
            uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
            cp_lo[b] = (uint32_t)(std::lower_bound(M_list.begin(), M_list.end(), L) - M_list.begin());
            cp_hi[b] = (uint32_t)(std::upper_bound(M_list.begin(), M_list.end(), R) - M_list.begin());
        }

        std::vector<std::array<cpx, N_SIG>> blk_mu(n_blks), blk_lam(n_blks);
        std::vector<std::array<cpx, N_SIG>> cp_mu(n_cp), cp_lam(n_cp);

        constexpr size_t STRIDE = (size_t)(N_SIG * N_W);
        struct ThrBuf {
            std::array<std::array<cpx, N_W>, N_SIG> Z_mu{}, Z_148{};
            std::vector<double> Dt_148_re, Dt_148_im, Dt_mu_re, Dt_mu_im;
            std::vector<cpx> Dl_mu, Dl_148;
        };
        std::vector<ThrBuf> tbuf(n_thr);
        const size_t flat_sz = (size_t)(Q_max + 1U) * STRIDE;
        for (int tid = 0; tid < n_thr; ++tid) {
            tbuf[tid].Dt_148_re.assign(flat_sz, 0.0);
            tbuf[tid].Dt_148_im.assign(flat_sz, 0.0);
            tbuf[tid].Dt_mu_re.assign(flat_sz, 0.0);
            tbuf[tid].Dt_mu_im.assign(flat_sz, 0.0);
            tbuf[tid].Dl_148.assign(flat_sz, 0.0L);
            tbuf[tid].Dl_mu.assign(flat_sz, 0.0L);
        }

        #pragma omp parallel num_threads(n_thr)
        {
            int tid = omp_get_thread_num();
            ThrBuf& tb = tbuf[tid];
            double* dt148_r = tb.Dt_148_re.data();
            double* dt148_i = tb.Dt_148_im.data();
            double* dtmu_r = tb.Dt_mu_re.data();
            double* dtmu_i = tb.Dt_mu_im.data();
            for (uint32_t b = (uint32_t)tid; b < n_blks; b += (uint32_t)n_thr) {
                uint32_t L = b * BLK + 1U;
                uint32_t R = (uint32_t)std::min<uint64_t>(Xe, (uint64_t)(b + 1U) * BLK);
                uint32_t cp_p = cp_lo[b], cp_e = cp_hi[b];
                cpx cur_mu[N_SIG] = {}, cur_lam[N_SIG] = {};

                for (uint32_t d = L; d <= R; ++d) {
                    long double ld = std::log((long double)d);
                    long double ang = std::remainder(-(long double)t_val * ld, TWO_PI_L);
                    double sa_d, ca_d;
                    sincos((double)ang, &sa_d, &ca_d);
                    double a0505 = std::exp(-0.505 * (double)ld);
                    double e001 = std::exp(-0.001 * (double)ld);
                    double e005 = std::exp(-0.005 * (double)ld);
                    double e015 = e005 * e005 * e005;
                    double e030 = e015 * e015;
                    double e050 = e030 * e005 * e005 * e005 * e005;
                    double inv_e1 = 1.0 / e001;
                    double inv_e3 = inv_e1 * inv_e1 * inv_e1;
                    double av[N_SIG] = {
                        a0505 * inv_e3 * inv_e1,
                        a0505 * inv_e3,
                        a0505,
                        a0505 * e005,
                        a0505 * e015,
                        a0505 * e015 * e030,
                        a0505 * e015 * e030 * e050
                    };

                    int8_t code = ml_code[d];
                    double lsgn = (code > 0) ? 1.0 : -1.0;
                    bool sf = (code == 2 || code == -2);

                    double ltr[N_SIG], lti[N_SIG];
                    for (int si = 0; si < N_SIG; ++si) {
                        ltr[si] = lsgn * av[si] * ca_d;
                        lti[si] = lsgn * av[si] * sa_d;
                        cpx lt_v((long double)ltr[si], (long double)lti[si]);
                        cur_lam[si] += lt_v;
                        if (sf) cur_mu[si] += lt_v;
                    }

                    if (cp_p < cp_e && M_list[cp_p] == d) {
                        for (int si = 0; si < N_SIG; ++si) {
                            cp_mu[cp_p][si] = cur_mu[si];
                            cp_lam[cp_p][si] = cur_lam[si];
                        }
                        ++cp_p;
                    }

                    if ((uint64_t)d >= Xe) continue;

                    if ((uint64_t)d > X0) {
                        double wv[N_W];
                        ramp.eval_ramp((uint64_t)d, wv);
                        for (int si = 0; si < N_SIG; ++si) {
                            cpx lt_v((long double)ltr[si], (long double)lti[si]);
                            tb.Z_148[si][0] += (long double)wv[0] * lt_v;
                            tb.Z_148[si][1] += (long double)wv[1] * lt_v;
                            if (sf) {
                                tb.Z_mu[si][0] += (long double)wv[0] * lt_v;
                                tb.Z_mu[si][1] += (long double)wv[1] * lt_v;
                            }
                        }
                    }

                    uint32_t q_hi = (uint32_t)((Xe - 1ULL) / (uint64_t)d);
                    if (q_hi >= 2U) {
                        if (q_hi > Q_max) q_hi = Q_max;
                        uint32_t q_lo = (uint32_t)(X0 / (uint64_t)d) + 1U;
                        if (q_lo < 2U) q_lo = 2U;
                        if (q_lo <= q_hi) {
                            if (d > Se) {
                                if (sf) {
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        double wv[N_W];
                                        ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                                        const double w0 = wv[0], w1 = wv[1];
                                        size_t base = (size_t)q * STRIDE;
                                        for (int si = 0; si < N_SIG; ++si) {
                                            double r0 = w0 * ltr[si], i0 = w0 * lti[si];
                                            double r1 = w1 * ltr[si], i1 = w1 * lti[si];
                                            size_t idx0 = base + (size_t)(si * 2);
                                            dt148_r[idx0] += r0; dt148_i[idx0] += i0;
                                            dtmu_r[idx0] += r0; dtmu_i[idx0] += i0;
                                            dt148_r[idx0 + 1] += r1; dt148_i[idx0 + 1] += i1;
                                            dtmu_r[idx0 + 1] += r1; dtmu_i[idx0 + 1] += i1;
                                        }
                                    }
                                } else {
                                    for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                        double wv[N_W];
                                        ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                                        const double w0 = wv[0], w1 = wv[1];
                                        size_t base = (size_t)q * STRIDE;
                                        for (int si = 0; si < N_SIG; ++si) {
                                            size_t idx0 = base + (size_t)(si * 2);
                                            dt148_r[idx0] += w0 * ltr[si];
                                            dt148_i[idx0] += w0 * lti[si];
                                            dt148_r[idx0 + 1] += w1 * ltr[si];
                                            dt148_i[idx0 + 1] += w1 * lti[si];
                                        }
                                    }
                                }
                            } else {
                                for (uint32_t q = q_lo; q <= q_hi; ++q) {
                                    double wv[N_W];
                                    ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                                    size_t base = (size_t)q * STRIDE;
                                    for (int si = 0; si < N_SIG; ++si) {
                                        cpx lt_v((long double)ltr[si], (long double)lti[si]);
                                        cpx wt0 = (long double)wv[0] * lt_v;
                                        cpx wt1 = (long double)wv[1] * lt_v;
                                        size_t idx0 = base + (size_t)(si * 2);
                                        tb.Dl_148[idx0] += wt0;
                                        tb.Dl_148[idx0 + 1] += wt1;
                                        if (sf) {
                                            tb.Dl_mu[idx0] += wt0;
                                            tb.Dl_mu[idx0 + 1] += wt1;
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
            if (m_val == 0U) return cpx(0.0L);
            auto it = std::lower_bound(M_list.begin(), M_list.end(), m_val);
            size_t idx = (size_t)(it - M_list.begin());
            return is148 ? cp_lam[idx][si] : cp_mu[idx][si];
        };

        uint32_t cut_vals[8] = {2U, 6U, 30U, 210U, 900U, cbrt_Q, sq_Q, Q_max / 4U};
        long double saddle_ref = (long double)t_val / TWO_PI_L;

        for (int si = 0; si < N_SIG; ++si) {
            cpx zs = zs_arr[si], z2s = z2s_arr[si], r_px = r_px_arr[si];
            cpx HQ_mu = H_mu[si][Q_max], HQ_148 = H_148[si][Q_max];

            // Precompute m^{-2s} for m = 1..sq_Q
            std::vector<cpx> m2s_tbl(sq_Q + 1, 0.0L);
            for (uint32_t m = 1; m <= sq_Q; ++m) {
                int8_t mc = ml_code[m];
                if (mc != 2 && mc != -2) continue;
                long double msgn = (mc > 0) ? 1.0L : -1.0L;
                long double lm = std::log((long double)m);
                long double amp2 = std::exp(-2.0L * (long double)SIG_VALS[si] * lm);
                long double ang2 = -2.0L * (long double)t_val * lm;
                m2s_tbl[m] = cpx(msgn * amp2 * std::cos(ang2), msgn * amp2 * std::sin(ang2));
            }

            // Build exact fiber partial sums H1, H2, H3, H5 for q = 0..Q_max
            std::vector<cpx> H2(Q_max + 1, 0.0L), H3(Q_max + 1, 0.0L), H5(Q_max + 1, 0.0L);
            cpx m2_fac = (sq_Q >= 2U) ? m2s_tbl[2] : cpx(0.0L);
            cpx m3_fac = (sq_Q >= 3U) ? m2s_tbl[3] : cpx(0.0L);
            for (uint32_t q = 1; q <= Q_max; ++q) {
                H2[q] = m2_fac * H_mu[si][q / 4U];
                H3[q] = m3_fac * H_mu[si][q / 9U];
                H5[q] = H_148[si][q] - H_mu[si][q] - H2[q] - H3[q];
            }

            // Independently verify phase148_fiber_two_three_split at Q_max
            cpx check_h5_Q(0.0L);
            for (uint32_t m = 5; m <= sq_Q; ++m) {
                int8_t mc = ml_code[m];
                if (mc == 2 || mc == -2) check_h5_Q += m2s_tbl[m] * H_mu[si][Q_max / (m * m)];
            }
            long double err_peel23 = std::abs(HQ_148 - (HQ_mu + H2[Q_max] + H3[Q_max] + check_h5_Q));

            // Verify phase148_sawtooth_window on (0, X0] and (0, 900]
            long double err_saw_X0 = std::abs(pulse_X0[si][Q_max] - ((long double)X0 * HQ_148 + saw_ex_X0[si][Q_max])) / (long double)X0;
            long double err_saw_900 = std::abs(pulse_900[si][Q_max] - (900.0L * HQ_148 + saw_ex_900[si][Q_max])) / 900.0L;

            std::printf("HCELL %s %s %.12f %.3f %llu %llu %llu %u %u %u %u %.6Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le %.4Le\n",
                h_label.c_str(), SIG_NAMES[si], t_val, SIG_VALS[si],
                (unsigned long long)k_hor, (unsigned long long)X0, (unsigned long long)Xe,
                Se, Q_max, cbrt_Q, sq_Q,
                (long double)Q_max / saddle_ref,
                std::abs(zs), std::abs(z2s), std::abs(r_px),
                err_peel23, err_saw_X0, err_saw_900);

            for (int wi = 0; wi < N_W; ++wi) {
                int slot = si * N_W + wi;
                for (int ring = 0; ring < 2; ++ring) {
                    const bool is148 = (ring == 0);
                    const char* rname = is148 ? "ring_148" : "mu_ring";
                    const auto& Hv = is148 ? H_148[si] : H_mu[si];
                    const cpx HQ = is148 ? HQ_148 : HQ_mu;
                    const cpx headP_Q = HQ - 1.0L;
                    const cpx target = is148 ? r_px : zs;

                    cpx p_X0 = lookup_cp((uint32_t)X0, si, is148);
                    cpx p_Se = lookup_cp(Se, si, is148);
                    cpx Z_ramp(0.0L);
                    for (int tid = 0; tid < n_thr; ++tid) {
                        Z_ramp += is148 ? tbuf[tid].Z_148[si][wi] : tbuf[tid].Z_mu[si][wi];
                    }
                    cpx Zv = p_X0 + Z_ramp;

                    std::vector<cpx> Dt(Q_max + 1, 0.0L), Df(Q_max + 1, 0.0L);
                    Dt[1] = (p_X0 - p_Se) + Z_ramp;
                    Df[1] = Zv;
                    for (uint32_t q = 2; q <= Q_max; ++q) {
                        uint32_t q_cut = (uint32_t)(X0 / q);
                        cpx flat_t = (q_cut > Se) ? (lookup_cp(q_cut, si, is148) - p_Se) : cpx(0.0L);
                        cpx flat_l = (q_cut < Se) ? lookup_cp(q_cut, si, is148) : p_Se;
                        cpx rt(0.0L), rl(0.0L);
                        size_t idx = (size_t)q * STRIDE + (size_t)slot;
                        for (int tid = 0; tid < n_thr; ++tid) {
                            if (is148) {
                                rt += cpx((long double)tbuf[tid].Dt_148_re[idx], (long double)tbuf[tid].Dt_148_im[idx]);
                                rl += tbuf[tid].Dl_148[idx];
                            } else {
                                rt += cpx((long double)tbuf[tid].Dt_mu_re[idx], (long double)tbuf[tid].Dt_mu_im[idx]);
                                rl += tbuf[tid].Dl_mu[idx];
                            }
                        }
                        Dt[q] = flat_t + rt;
                        Df[q] = Dt[q] + flat_l + rl;
                    }

                    cpx C_tail(0.0L), C_full(0.0L);
                    std::vector<cpx> pq_arr(Q_max + 1, 0.0L);
                    for (uint32_t q = 1; q <= Q_max; ++q) {
                        if (is148 && !(ml_code[q] == 2 || ml_code[q] == -2)) continue;
                        cpx pq = Hv[q] - Hv[q - 1];
                        pq_arr[q] = pq;
                        C_tail += pq * Dt[q];
                        C_full += pq * Df[q];
                    }

                    cpx low_lean = (Zv - Dt[1]) * target + C_tail - 1.0L;
                    cpx sad_term = (target - HQ) * Dt[1];
                    cpx tot_sad = sad_term + low_lean;
                    cpx a_head = headP_Q * (Dt[1] - Dt[2]);

                    std::vector<cpx> aq(Q_max, 0.0L);
                    std::vector<cpx> aq1, aq2, aq3, aq5, aq_1p5;
                    if (is148) {
                        aq1.assign(Q_max, 0.0L);
                        aq2.assign(Q_max, 0.0L);
                        aq3.assign(Q_max, 0.0L);
                        aq5.assign(Q_max, 0.0L);
                        aq_1p5.assign(Q_max, 0.0L);
                    }
                    cpx T_ab_int(0.0L);
                    long double max_aq_fiber_err = 0.0L;
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        cpx dD = Dt[q] - Dt[q + 1];
                        aq[q] = (HQ - Hv[q]) * dD;
                        T_ab_int += aq[q];
                        if (is148) {
                            aq1[q] = (HQ_mu - H_mu[si][q]) * dD;
                            aq2[q] = (H2[Q_max] - H2[q]) * dD;
                            aq3[q] = (H3[Q_max] - H3[q]) * dD;
                            aq5[q] = (H5[Q_max] - H5[q]) * dD;
                            aq_1p5[q] = aq1[q] + aq5[q];
                            long double fe = std::abs(aq[q] - (aq1[q] + aq2[q] + aq3[q] + aq5[q]));
                            if (fe > max_aq_fiber_err) max_aq_fiber_err = fe;
                        }
                    }

                    cpx Z_tgt = Zv * target;
                    cpx lhs = Z_tgt - 1.0L;
                    long double err_ce = std::abs(lhs - (a_head + T_ab_int + tot_sad));
                    long double abs_Z = std::abs(Zv);
                    long double abs_HQ = std::abs(HQ);
                    long double abs_tgt_m_HQ = std::abs(target - HQ);
                    long double m_abs_noncirc_0tail = abs_Z * (abs_HQ - abs_tgt_m_HQ);

                    // NORM_FULL scalars
                    cpx inv_cf = 1.0L / C_full;
                    cpx Z_nf = Df[1] * inv_cf;
                    cpx Z_nf_tgt = Z_nf * target;
                    cpx sad_nf = ((target - HQ) * Df[1]) * inv_cf;
                    cpx ah_nf = (headP_Q * (Df[1] - Df[2])) * inv_cf;
                    std::vector<cpx> aqf(Q_max, 0.0L);
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        aqf[q] = ((HQ - Hv[q]) * (Df[q] - Df[q + 1])) * inv_cf;
                    }

                    // Prefix sums of aq and pq*Dt for O(1) cut lookup
                    std::vector<cpx> pref_aq(Q_max + 1, 0.0L);
                    std::vector<cpx> pref_pqD(Q_max + 1, 0.0L);
                    std::vector<cpx> pref_aqf(Q_max + 1, 0.0L);
                    std::vector<cpx> pref_pqDf(Q_max + 1, 0.0L);
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        pref_aq[q + 1] = pref_aq[q] + aq[q];
                        pref_aqf[q + 1] = pref_aqf[q] + aqf[q];
                    }
                    for (uint32_t q = 1; q <= Q_max; ++q) {
                        pref_pqD[q] = pref_pqD[q - 1] + pq_arr[q] * Dt[q];
                        pref_pqDf[q] = pref_pqDf[q - 1] + pq_arr[q] * Df[q];
                    }

                    // Exact O(Q) minimum cut sweep for Probe 3 (both schemes)
                    MinCutResult mc_w9 = find_min_cut_mabs(0, Q_max, Z_tgt, aq);
                    MinCutResult mc_fl = find_min_cut_mabs(1, Q_max, Z_tgt, aq);
                    MinCutResult mc_p23_w9{Q_max, 0, 0.0L, 0}, mc_p23_fl{Q_max, 0, 0.0L, 0}, mc_pall_fl{Q_max, 0, 0.0L, 0};
                    if (is148) {
                        mc_p23_w9 = find_min_cut_mabs(0, Q_max, Z_tgt, aq_1p5);
                        mc_p23_fl = find_min_cut_mabs(1, Q_max, Z_tgt, aq_1p5);
                        mc_pall_fl = find_min_cut_mabs(1, Q_max, Z_tgt, aq1);
                    }

                    std::printf("CORE %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le %u %d %d %.12Lf %u %d %d %.12Lf %u %d %d %.12Lf %u %d %d %.12Lf %u %d %d %.12Lf\n",
                        W_NAMES[wi], rname,
                        std::abs(lhs), Z_tgt.real(), Z_tgt.imag(), std::abs(Z_tgt),
                        abs_Z, abs_HQ, abs_tgt_m_HQ, m_abs_noncirc_0tail,
                        std::abs(Z_nf_tgt),
                        err_ce, max_aq_fiber_err,
                        mc_w9.q0_star, mc_w9.tail_pkts, mc_w9.found, mc_w9.m_abs_val,
                        mc_fl.q0_star, mc_fl.tail_pkts, mc_fl.found, mc_fl.m_abs_val,
                        mc_p23_w9.q0_star, mc_p23_w9.tail_pkts, mc_p23_w9.found, mc_p23_w9.m_abs_val,
                        mc_p23_fl.q0_star, mc_p23_fl.tail_pkts, mc_p23_fl.found, mc_p23_fl.m_abs_val,
                        mc_pall_fl.q0_star, mc_pall_fl.tail_pkts, mc_pall_fl.found, mc_pall_fl.m_abs_val);

                    // Precompute OFF-2 packet balls on both schemes
                    for (int sc = 0; sc < 2; ++sc) {
                        auto base_cuts = build_cuts(sc, 2U, Q_max);
                        int B0 = (int)base_cuts.size() - 1;
                        long double sum_p0 = 0.0L;
                        for (int bi = 0; bi < B0; ++bi) {
                            cpx ps = pref_aq[base_cuts[bi + 1]] - pref_aq[base_cuts[bi]];
                            sum_p0 += std::abs(ps);
                        }
                        long double off2_ball = std::abs(a_head) + sum_p0 + std::abs(tot_sad);
                        long double off2_re_sad = (1.0L + tot_sad.real()) - std::abs(a_head) - sum_p0;
                        std::printf("SC %s %s %s %d %.12Lf %.12Lf\n",
                            W_NAMES[wi], rname, SCHEME_NAMES[sc], B0, off2_ball, off2_re_sad);

                        // Evaluate all 8 cuts
                        for (int ci = 0; ci < 8; ++ci) {
                            uint32_t q0_raw = cut_vals[ci];
                            bool valid_int = (q0_raw >= 2U && q0_raw < Q_max);
                            uint32_t q0_eff = (q0_raw < 2U) ? 2U : std::min(q0_raw, Q_max);
                            if (Q_max < 2U) q0_eff = Q_max;

                            cpx jh = a_head + tot_sad + (pref_aq[q0_eff] - pref_aq[2]);
                            cpx one_p_jh = 1.0L + jh;
                            auto tcuts = build_cuts(sc, q0_eff, Q_max);
                            int n_pkts = (int)tcuts.size() - 1;

                            cpx tsum(0.0L);
                            long double tL1 = 0.0L;
                            for (int bi = 0; bi < n_pkts; ++bi) {
                                cpx ps = pref_aq[tcuts[bi + 1]] - pref_aq[tcuts[bi]];
                                tsum += ps;
                                tL1 += std::abs(ps);
                            }
                            long double err_j = std::abs((jh + tsum) - lhs);
                            long double abs_tsum = std::abs(tsum);
                            long double delta_tri = tL1 - abs_tsum;
                            long double cos_tail_zt = cos_angle(tsum, Z_tgt);
                            long double b_ball = std::abs(jh) + tL1;
                            long double re_1pjh = one_p_jh.real();
                            long double abs_1pjh = std::abs(one_p_jh);
                            long double m_re = re_1pjh - tL1;
                            long double m_abs = abs_1pjh - tL1;

                            // Non-circular decomposition: 1 + jh = H_free(q0_eff) + Z*(target - HQ)
                            // where H_free(q0_eff) = Z*HQ + sum_{q=q0_eff}^Q p(q)*(Dt[q] - Dt[q0_eff])
                            cpx sum_tail_pD = pref_pqD[Q_max] - pref_pqD[q0_eff - 1U];
                            cpx tail_H = HQ - Hv[q0_eff - 1U];
                            cpx H_free = Zv * HQ + sum_tail_pD - tail_H * Dt[q0_eff];
                            long double err_nc = std::abs(one_p_jh - (H_free + Zv * (target - HQ)));
                            long double m_abs_nc = std::abs(H_free) - abs_Z * abs_tgt_m_HQ - tL1;

                            // NORM_FULL non-circular check on same cut
                            cpx jh_nf = ah_nf + sad_nf + (pref_aqf[q0_eff] - pref_aqf[2]);
                            long double tL1_nf = 0.0L;
                            for (int bi = 0; bi < n_pkts; ++bi) {
                                cpx ps = pref_aqf[tcuts[bi + 1]] - pref_aqf[tcuts[bi]];
                                tL1_nf += std::abs(ps);
                            }
                            cpx sum_tail_pDf = pref_pqDf[Q_max] - pref_pqDf[q0_eff - 1U];
                            cpx H_free_nf = Z_nf * HQ + (sum_tail_pDf - tail_H * Df[q0_eff]) * inv_cf;
                            long double m_abs_nf = std::abs(1.0L + jh_nf) - tL1_nf;
                            long double m_abs_nf_nc = std::abs(H_free_nf) - std::abs(Z_nf) * abs_tgt_m_HQ - tL1_nf;

                            // Probe 2A (fiber peel) & Probe 2B (GEM-04 sawtooth) on ring_148
                            long double f_l1_1 = 0.0L, f_l1_2 = 0.0L, f_l1_3 = 0.0L, f_l1_5 = 0.0L;
                            long double f_l1_1p5 = 0.0L, f_tail2_abs = 0.0L, f_tail3_abs = 0.0L;
                            long double m_abs_p23 = 0.0L, m_abs_p23_nc = 0.0L, m_abs_fsplit = 0.0L, m_abs_pall = 0.0L;
                            long double err_t23_closed = 0.0L;
                            long double t_bare_l1 = 0.0L, t_ab2_coh = 0.0L, t_ab2_l1in = 0.0L;
                            long double t_g04_x0_coh = 0.0L, t_g04_900_coh = 0.0L;
                            long double t_g04_x0_l1in = 0.0L, t_g04_x0_pb = 0.0L, t_g04_900_pb = 0.0L;
                            long double sawcap_x0_tot = 0.0L, sawcap_900_tot = 0.0L;

                            if (is148) {
                                cpx sum_t2(0.0L), sum_t3(0.0L), sum_tsub(0.0L);
                                for (int bi = 0; bi < n_pkts; ++bi) {
                                    uint32_t bl = tcuts[bi], br = tcuts[bi + 1];
                                    cpx p1(0.0L), p2(0.0L), p3(0.0L), p5(0.0L), p1p5(0.0L);
                                    cpx inner_coh(0.0L);
                                    long double inner_l1 = 0.0L, inner_g04_x0_l1 = 0.0L, inner_pb_l1 = 0.0L;
                                    for (uint32_t q = bl; q < br; ++q) {
                                        p1 += aq1[q];
                                        p2 += aq2[q];
                                        p3 += aq3[q];
                                        p5 += aq5[q];
                                        p1p5 += aq_1p5[q];

                                        cpx dD = Dt[q] - Dt[q + 1];
                                        long double abs_dD = std::abs(dD);
                                        t_bare_l1 += std::abs(HQ - Hv[q]) * abs_dD;

                                        // innerTile = sum_{q=bl}^{br-1} (Hv[bl-1] - Hv[q]) * (Dt[q] - Dt[q+1])
                                        cpx h_in = Hv[q] - Hv[bl - 1U];
                                        inner_coh -= h_in * dD;
                                        inner_l1 += std::abs(h_in) * abs_dD;

                                        // GEM-04 sawtooth bound on |Hv[q] - Hv[bl-1]| via W = X0
                                        long double h_in_g04 =
                                            (std::abs(pulse_X0[si][q] - pulse_X0[si][bl - 1U]) +
                                             (saw_cap_X0[si][q] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                        inner_g04_x0_l1 += h_in_g04 * abs_dD;

                                        if (ml_code[q] == 2 || ml_code[q] == -2) {
                                            inner_pb_l1 += std::abs(pq_arr[q]) * std::abs(Dt[br] - Dt[q]);
                                        }
                                    }
                                    f_l1_1 += std::abs(p1);
                                    f_l1_2 += std::abs(p2);
                                    f_l1_3 += std::abs(p3);
                                    f_l1_5 += std::abs(p5);
                                    f_l1_1p5 += std::abs(p1p5);
                                    sum_t2 += p2;
                                    sum_t3 += p3;
                                    sum_tsub += (p2 + p3 + p5);

                                    long double abs_dD_macro = std::abs(Dt[bl] - Dt[br]);
                                    long double abs_H_out = std::abs(HQ - Hv[bl - 1U]);
                                    long double abs_in_coh = std::abs(inner_coh);

                                    long double h_out_x0_coh =
                                        (std::abs(pulse_X0[si][Q_max] - pulse_X0[si][bl - 1U]) +
                                         (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                    long double h_out_900_coh =
                                        (std::abs(pulse_900[si][Q_max] - pulse_900[si][bl - 1U]) +
                                         (saw_cap_900[si][Q_max] - saw_cap_900[si][bl - 1U])) / 900.0L;
                                    long double h_out_x0_pb =
                                        ((pulse_L1_X0[si][Q_max] - pulse_L1_X0[si][bl - 1U]) +
                                         (saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U])) / (long double)X0;
                                    long double h_out_900_pb =
                                        ((pulse_L1_900[si][Q_max] - pulse_L1_900[si][bl - 1U]) +
                                         (saw_cap_900[si][Q_max] - saw_cap_900[si][bl - 1U])) / 900.0L;

                                    sawcap_x0_tot += ((saw_cap_X0[si][Q_max] - saw_cap_X0[si][bl - 1U]) / (long double)X0) * abs_dD_macro;
                                    sawcap_900_tot += ((saw_cap_900[si][Q_max] - saw_cap_900[si][bl - 1U]) / 900.0L) * abs_dD_macro;

                                    t_ab2_coh += abs_H_out * abs_dD_macro + abs_in_coh;
                                    t_ab2_l1in += abs_H_out * abs_dD_macro + inner_l1;
                                    t_g04_x0_coh += h_out_x0_coh * abs_dD_macro + abs_in_coh;
                                    t_g04_900_coh += h_out_900_coh * abs_dD_macro + abs_in_coh;
                                    t_g04_x0_l1in += h_out_x0_coh * abs_dD_macro + inner_g04_x0_l1;
                                    t_g04_x0_pb += h_out_x0_pb * abs_dD_macro + inner_pb_l1;
                                    t_g04_900_pb += h_out_900_pb * abs_dD_macro + inner_pb_l1;
                                }

                                // Cross-check closed-form Q/4 and Q/9 fiber formulas against sum_t2, sum_t3
                                cpx cf_t2(0.0L), cf_t3(0.0L);
                                if (q0_eff < Q_max) {
                                    uint32_t k0_2 = (q0_eff - 1U) / 4U;
                                    for (uint32_t k = k0_2 + 1U; k <= Q_max / 4U; ++k) {
                                        cpx kms = H_mu[si][k] - H_mu[si][k - 1U];
                                        cf_t2 += m2_fac * kms * (Dt[q0_eff] - Dt[4U * k]);
                                    }
                                    uint32_t k0_3 = (q0_eff - 1U) / 9U;
                                    for (uint32_t k = k0_3 + 1U; k <= Q_max / 9U; ++k) {
                                        cpx kms = H_mu[si][k] - H_mu[si][k - 1U];
                                        cf_t3 += m3_fac * kms * (Dt[q0_eff] - Dt[9U * k]);
                                    }
                                }
                                err_t23_closed = std::max(std::abs(sum_t2 - cf_t2), std::abs(sum_t3 - cf_t3));

                                f_tail2_abs = std::abs(sum_t2);
                                f_tail3_abs = std::abs(sum_t3);
                                cpx head_p23 = one_p_jh + sum_t2 + sum_t3;
                                cpx h_free_p23 = H_free + sum_t2 + sum_t3;
                                m_abs_p23 = std::abs(head_p23) - f_l1_1p5;
                                m_abs_p23_nc = std::abs(h_free_p23) - abs_Z * abs_tgt_m_HQ - f_l1_1p5;
                                m_abs_fsplit = abs_1pjh - (f_l1_1p5 + f_tail2_abs + f_tail3_abs);
                                m_abs_pall = std::abs(one_p_jh + sum_tsub) - f_l1_1;
                            }

                            std::printf("CUT %s %s %s %s %u %u %d %d %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf\n",
                                W_NAMES[wi], rname, SCHEME_NAMES[sc], CUT_LABELS[ci],
                                q0_raw, q0_eff, (valid_int ? 1 : 0), n_pkts,
                                std::abs(jh), re_1pjh, abs_1pjh, tL1, b_ball, m_re, m_abs,
                                std::abs(H_free), m_abs_nc, m_abs_nf, m_abs_nf_nc,
                                err_j, err_nc,
                                f_l1_1, f_l1_2, f_l1_3, f_l1_5, f_l1_1p5,
                                f_tail2_abs, f_tail3_abs,
                                m_abs_p23, m_abs_p23_nc, m_abs_fsplit, m_abs_pall,
                                err_t23_closed,
                                t_bare_l1, t_ab2_coh, t_ab2_l1in,
                                t_g04_x0_coh, t_g04_900_coh, t_g04_x0_l1in,
                                t_g04_x0_pb, t_g04_900_pb,
                                sawcap_x0_tot, sawcap_900_tot,
                                abs_tsum, delta_tri, cos_tail_zt);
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


def compile_and_run_cpp_survey(
    height_specs: Sequence[Tuple[str, str, float]],
    zeta_engine: NativeTiltedMellinZeta,
    ops: OpCounter,
) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "probe_rh_mabs_sawtooth_kernel.cpp"
    bin_path = SCRATCH_DIR / "probe_rh_mabs_sawtooth_kernel"
    src_path.write_text(CPP_KERNEL_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-fopenmp", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    max_Xe = 0
    for _, _, t_val in height_specs:
        k_hor = int(math.ceil(t_val / TWO_PI))
        x0 = x_strict_horizon(k_hor)
        xe = (3 * x0) // 2
        if xe > max_Xe:
            max_Xe = xe

    max_contour_diff_s = 0.0
    max_contour_diff_2s = 0.0
    stdin_lines: List[str] = []
    height_groups: Dict[str, str] = {}

    for h_label, h_group, t_val in height_specs:
        height_groups[h_label] = h_group
        toks: List[str] = ["HEIGHT", h_label, f"{t_val:.12f}"]
        for s_label, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_engine.zeta(s, "primary")
            z2s = zeta_engine.zeta(2.0 * s, "primary")
            if s_label in ("0.501", "0.52", "0.60"):
                zc = zeta_engine.zeta(s, "cross_check")
                z2c = zeta_engine.zeta(2.0 * s, "cross_check")
                max_contour_diff_s = max(max_contour_diff_s, abs(zs - zc))
                max_contour_diff_2s = max(max_contour_diff_2s, abs(z2s - z2c))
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
    cells: Dict[str, Any] = {}
    cur_key = ""

    max_err_peel23 = 0.0
    max_err_saw_x0 = 0.0
    max_err_saw_900 = 0.0
    max_err_ce = 0.0
    max_err_aq_fiber = 0.0
    max_err_jh = 0.0
    max_err_nc = 0.0
    max_err_t23_closed = 0.0

    for line in proc.stdout.splitlines():
        p = line.split()
        if not p:
            continue
        tag = p[0]
        if tag == "META":
            meta = {
                "max_N": int(p[1]),
                "space1_rows_verified": int(p[2]),
                "bank171_ext_rows": int(p[3]),
                "dt2_mismatches": int(p[4]),
                "prime_bank_171_size": int(p[5]),
                "ext_trial_div_mismatches": int(p[6]),
            }
            ops.inc("space1_cardinal_rows_read", meta["space1_rows_verified"])
            ops.inc("bank171_ext_rows_generated", meta["bank171_ext_rows"])
        elif tag == "HCELL":
            h_lbl = p[1]
            s_lbl = p[2]
            e_p23 = float(p[16])
            e_sx0 = float(p[17])
            e_s9 = float(p[18])
            max_err_peel23 = max(max_err_peel23, e_p23)
            max_err_saw_x0 = max(max_err_saw_x0, e_sx0)
            max_err_saw_900 = max(max_err_saw_900, e_s9)
            cur_key = f"{h_lbl}__sig_{s_lbl}"
            q_max = int(p[9])
            cells[cur_key] = {
                "height_label": h_lbl,
                "height_group": height_groups[h_lbl],
                "sigma_label": s_lbl,
                "t": fmt_dec(float(p[3]), 12),
                "sigma": p[4],
                "delta": fmt_dec(float(p[4]) - 0.5, 4),
                "k_hor": int(p[5]),
                "X_strict": int(p[6]),
                "X_end": int(p[7]),
                "S_end": int(p[8]),
                "q_max": q_max,
                "cbrt_Q": int(p[10]),
                "sqrt_Q": int(p[11]),
                "Q_over_saddle": fmt_dec(float(p[12]), 4),
                "abs_zeta_s": fmt_dec(float(p[13]), 8),
                "abs_zeta_2s": fmt_dec(float(p[14]), 8),
                "abs_target_148": fmt_dec(float(p[15]), 8),
                "err_peel23_id": fmt_sci(e_p23, 4),
                "err_sawtooth_X0_id": fmt_sci(e_sx0, 4),
                "err_sawtooth_W900_id": fmt_sci(e_s9, 4),
                "profiles": {},
            }
            ops.inc("survey_cells_evaluated")
        elif tag == "CORE":
            wk = f"{p[1]}__{p[2]}"
            q_max = cells[cur_key]["q_max"]
            r_ball = float(p[3])
            re_zt = float(p[4])
            abs_zt = float(p[6])
            e_ce = float(p[12])
            e_af = float(p[13])
            max_err_ce = max(max_err_ce, e_ce)
            max_err_aq_fiber = max(max_err_aq_fiber, e_af)
            delta_v = float(cells[cur_key]["delta"])

            def _mk_mc(idx0: int) -> Dict[str, Any]:
                qst = int(p[idx0])
                tpk = int(p[idx0 + 1])
                fnd = int(p[idx0 + 2]) == 1
                mv = float(p[idx0 + 3])
                ratio = (qst / q_max) if q_max > 0 else 1.0
                return {
                    "q0_star": qst,
                    "q0_star_over_Q": fmt_dec(ratio, 6),
                    "one_minus_q0_star_over_Q": fmt_dec(1.0 - ratio, 6),
                    "tail_packets_at_star": tpk,
                    "non_degenerate_found": fnd,
                    "M_abs_at_star": fmt_dec(mv, 6),
                }

            cells[cur_key]["profiles"][wk] = {
                "R_ball": fmt_dec(r_ball, 6),
                "R_ball_lt_1": r_ball < 1.0,
                "Re_Z_target": fmt_dec(re_zt, 6),
                "Re_Z_target_pos": re_zt > 0.0,
                "Im_Z_target": fmt_dec(float(p[5]), 6),
                "abs_Z_target": fmt_dec(abs_zt, 8),
                "abs_Z_target_over_delta": fmt_dec(abs_zt / delta_v, 6),
                "abs_Z": fmt_dec(float(p[7]), 6),
                "abs_HQ": fmt_dec(float(p[8]), 6),
                "abs_target_minus_HQ": fmt_dec(float(p[9]), 6),
                "M_abs_noncirc_zero_tail": fmt_dec(float(p[10]), 6),
                "M_abs_noncirc_zero_tail_pos": float(p[10]) > 0.0,
                "abs_Z_nf_target": fmt_dec(float(p[11]), 8),
                "err_complete_error": fmt_sci(e_ce, 4),
                "err_aq_fiber_split": fmt_sci(e_af, 4),
                "min_cut_sweep": {
                    "wave_W900": _mk_mc(14),
                    "fLogQ_rung": _mk_mc(18),
                    "peel23_wave_W900": _mk_mc(22),
                    "peel23_fLogQ_rung": _mk_mc(26),
                    "peel_all_sub_fLogQ_rung": _mk_mc(30),
                },
                "schemes": {},
            }
            ops.inc("core_profiles_evaluated")
        elif tag == "SC":
            wk = f"{p[1]}__{p[2]}"
            sc = p[3]
            off2_b = float(p[5])
            off2_r = float(p[6])
            cells[cur_key]["profiles"][wk]["schemes"][sc] = {
                "n_packets_from_2": int(p[4]),
                "OFF2_packet_ball": fmt_dec(off2_b, 6),
                "OFF2_ball_lt_1": off2_b < 1.0,
                "OFF2_re_sad_margin": fmt_dec(off2_r, 6),
                "OFF2_re_sad_pos": off2_r > 0.0,
                "cuts": {},
            }
        elif tag == "CUT":
            wk = f"{p[1]}__{p[2]}"
            sc = p[3]
            cname = p[4]
            q0_raw = int(p[5])
            q0_eff = int(p[6])
            valid_int = int(p[7]) == 1
            n_pkts = int(p[8])
            q_max = cells[cur_key]["q_max"]
            is_non_taut = valid_int and (n_pkts > 0) and (q0_raw < q_max)
            is_multipkt = is_non_taut and (n_pkts >= 2)

            abs_jh = float(p[9])
            re_1p = float(p[10])
            abs_1p = float(p[11])
            t_l1 = float(p[12])
            b_ball = float(p[13])
            m_re = float(p[14])
            m_abs = float(p[15])
            abs_hf = float(p[16])
            m_nc = float(p[17])
            m_nf = float(p[18])
            m_nf_nc = float(p[19])
            e_j = float(p[20])
            e_nc = float(p[21])
            max_err_jh = max(max_err_jh, e_j)
            max_err_nc = max(max_err_nc, e_nc)

            entry: Dict[str, Any] = {
                "q0_raw": q0_raw,
                "q0_eff": q0_eff,
                "q0_over_Q": fmt_dec(q0_raw / q_max, 6) if q_max > 0 else "1.000000",
                "is_valid_interior": valid_int,
                "tail_packets_remaining": n_pkts,
                "is_non_tautological": is_non_taut,
                "is_multipacket": is_multipkt,
                "abs_jointHead": fmt_dec(abs_jh, 6),
                "Re_one_plus_jointHead": fmt_dec(re_1p, 6),
                "abs_one_plus_jointHead": fmt_dec(abs_1p, 6),
                "packetTailNorm": fmt_dec(t_l1, 6),
                "ON_ball": fmt_dec(b_ball, 6),
                "ON_ball_lt_1": b_ball < 1.0,
                "M_re": fmt_dec(m_re, 6),
                "M_re_pos": m_re > 0.0,
                "M_abs": fmt_dec(m_abs, 6),
                "M_abs_pos": m_abs > 0.0,
                "abs_H_free": fmt_dec(abs_hf, 6),
                "abs_tail_sum": fmt_dec(float(p[44]), 6),
                "delta_tri_slack": fmt_dec(float(p[45]), 6),
                "cos_tail_vs_Ztgt": fmt_dec(float(p[46]), 6),
                "M_abs_noncirc": fmt_dec(m_nc, 6),
                "M_abs_noncirc_pos": m_nc > 0.0,
                "M_abs_norm_full": fmt_dec(m_nf, 6),
                "M_abs_norm_full_pos": m_nf > 0.0,
                "M_abs_norm_full_noncirc": fmt_dec(m_nf_nc, 6),
                "M_abs_norm_full_noncirc_pos": m_nf_nc > 0.0,
                "err_reassoc": fmt_sci(e_j, 4),
                "err_noncirc_id": fmt_sci(e_nc, 4),
            }

            if p[2] == "ring_148":
                f1 = float(p[22])
                f2 = float(p[23])
                f3 = float(p[24])
                f5 = float(p[25])
                f1p5 = float(p[26])
                ft2 = float(p[27])
                ft3 = float(p[28])
                mp23 = float(p[29])
                mp23_nc = float(p[30])
                mfsp = float(p[31])
                mpall = float(p[32])
                et23 = float(p[33])
                max_err_t23_closed = max(max_err_t23_closed, et23)

                tb_l1 = float(p[34])
                tab2_c = float(p[35])
                tab2_l1 = float(p[36])
                tg_x0_c = float(p[37])
                tg_900_c = float(p[38])
                tg_x0_l1 = float(p[39])
                tg_x0_pb = float(p[40])
                tg_900_pb = float(p[41])
                sc_x0 = float(p[42])
                sc_900 = float(p[43])

                f_sum = f1 + f2 + f3 + f5
                t_fsplit = f1p5 + ft2 + ft3
                entry["fiber_peel"] = {
                    "tail_L1_m1": fmt_dec(f1, 6),
                    "tail_L1_m2": fmt_dec(f2, 6),
                    "tail_L1_m3": fmt_dec(f3, 6),
                    "tail_L1_mge5": fmt_dec(f5, 6),
                    "tail_L1_1_plus_ge5": fmt_dec(f1p5, 6),
                    "abs_Tail_m2_coherent": fmt_dec(ft2, 6),
                    "abs_Tail_m3_coherent": fmt_dec(ft3, 6),
                    "tail_fiber_split_total": fmt_dec(t_fsplit, 6),
                    "share_m1": fmt_dec(f1 / f_sum, 4) if f_sum > 1e-18 else "0.0000",
                    "share_m2": fmt_dec(f2 / f_sum, 4) if f_sum > 1e-18 else "0.0000",
                    "share_m3": fmt_dec(f3 / f_sum, 4) if f_sum > 1e-18 else "0.0000",
                    "share_mge5": fmt_dec(f5 / f_sum, 4) if f_sum > 1e-18 else "0.0000",
                    "coherence_full_over_sum_fibers": fmt_dec(t_l1 / f_sum, 4) if f_sum > 1e-18 else "1.0000",
                    "ratio_peel23_tail_over_full": fmt_dec(f1p5 / t_l1, 4) if t_l1 > 1e-18 else "1.0000",
                    "ratio_fsplit_tail_over_full": fmt_dec(t_fsplit / t_l1, 4) if t_l1 > 1e-18 else "1.0000",
                    "ratio_m1_only_over_full": fmt_dec(f1 / t_l1, 4) if t_l1 > 1e-18 else "1.0000",
                    "M_abs_peel23": fmt_dec(mp23, 6),
                    "M_abs_peel23_pos": mp23 > 0.0,
                    "M_abs_peel23_noncirc": fmt_dec(mp23_nc, 6),
                    "M_abs_peel23_noncirc_pos": mp23_nc > 0.0,
                    "M_abs_fiber_split": fmt_dec(mfsp, 6),
                    "M_abs_fiber_split_pos": mfsp > 0.0,
                    "M_abs_peel_all_sub": fmt_dec(mpall, 6),
                    "M_abs_peel_all_sub_pos": mpall > 0.0,
                    "err_tail23_closed_form": fmt_sci(et23, 4),
                }
                entry["gem04_sawtooth"] = {
                    "T_bare_L1": fmt_dec(tb_l1, 6),
                    "T_abel2_sep_coh": fmt_dec(tab2_c, 6),
                    "T_abel2_L1inner": fmt_dec(tab2_l1, 6),
                    "T_gem04_X0_coh": fmt_dec(tg_x0_c, 6),
                    "T_gem04_W900_coh": fmt_dec(tg_900_c, 6),
                    "T_gem04_X0_L1inner": fmt_dec(tg_x0_l1, 6),
                    "T_gem04_X0_phaseblind": fmt_dec(tg_x0_pb, 6),
                    "T_gem04_W900_phaseblind": fmt_dec(tg_900_pb, 6),
                    "sawcap_X0_outer_contrib": fmt_dec(sc_x0, 6),
                    "sawcap_W900_outer_contrib": fmt_dec(sc_900, 6),
                    "M_abs_bare_L1": fmt_dec(abs_1p - tb_l1, 6),
                    "M_abs_bare_L1_pos": (abs_1p - tb_l1) > 0.0,
                    "M_abs_abel2_sep_coh": fmt_dec(abs_1p - tab2_c, 6),
                    "M_abs_abel2_sep_coh_pos": (abs_1p - tab2_c) > 0.0,
                    "M_abs_abel2_L1inner": fmt_dec(abs_1p - tab2_l1, 6),
                    "M_abs_abel2_L1inner_pos": (abs_1p - tab2_l1) > 0.0,
                    "M_abs_gem04_X0_coh": fmt_dec(abs_1p - tg_x0_c, 6),
                    "M_abs_gem04_X0_coh_pos": (abs_1p - tg_x0_c) > 0.0,
                    "M_abs_gem04_W900_coh": fmt_dec(abs_1p - tg_900_c, 6),
                    "M_abs_gem04_W900_coh_pos": (abs_1p - tg_900_c) > 0.0,
                    "M_abs_gem04_X0_L1inner": fmt_dec(abs_1p - tg_x0_l1, 6),
                    "M_abs_gem04_X0_L1inner_pos": (abs_1p - tg_x0_l1) > 0.0,
                    "M_abs_gem04_X0_phaseblind": fmt_dec(abs_1p - tg_x0_pb, 6),
                    "M_abs_gem04_X0_phaseblind_pos": (abs_1p - tg_x0_pb) > 0.0,
                    "gem04_X0_L1inner_beats_bare_L1": tg_x0_l1 < tb_l1,
                    "gem04_X0_coh_beats_bare_L1": tg_x0_c < tb_l1,
                    "gem04_X0_pb_beats_bare_L1": tg_x0_pb < tb_l1,
                    "ratio_gem04_X0_L1inner_over_bare_L1": fmt_dec(tg_x0_l1 / tb_l1, 4) if tb_l1 > 1e-18 else "1.0000",
                    "ratio_exact_over_bare_L1": fmt_dec(t_l1 / tb_l1, 4) if tb_l1 > 1e-18 else "1.0000",
                }
                ops.inc("fiber_peel_and_gem04_evals")

            cells[cur_key]["profiles"][wk]["schemes"][sc]["cuts"][cname] = entry
            ops.inc("interior_cut_evals")

    all_id_ok = (
        meta.get("dt2_mismatches", 1) == 0
        and meta.get("ext_trial_div_mismatches", 1) == 0
        and max_contour_diff_s < 1e-9
        and max_contour_diff_2s < 1e-9
        and max_err_peel23 < 1e-10
        and max_err_saw_x0 < 1e-10
        and max_err_saw_900 < 1e-10
        and max_err_ce < 1e-10
        and max_err_aq_fiber < 1e-10
        and max_err_jh < 1e-10
        and max_err_nc < 1e-10
        and max_err_t23_closed < 1e-10
    )
    return {
        "meta": meta,
        "max_zeta_contour_diff_s": fmt_sci(max_contour_diff_s, 4),
        "max_zeta_contour_diff_2s": fmt_sci(max_contour_diff_2s, 4),
        "max_err_peel23_id": fmt_sci(max_err_peel23, 4),
        "max_err_sawtooth_X0_id": fmt_sci(max_err_saw_x0, 4),
        "max_err_sawtooth_W900_id": fmt_sci(max_err_saw_900, 4),
        "max_err_complete_error": fmt_sci(max_err_ce, 4),
        "max_err_aq_fiber_split": fmt_sci(max_err_aq_fiber, 4),
        "max_err_jointHead_reassoc": fmt_sci(max_err_jh, 4),
        "max_err_noncirc_split": fmt_sci(max_err_nc, 4),
        "max_err_tail23_closed_form": fmt_sci(max_err_t23_closed, 4),
        "all_identities_ok": all_id_ok,
        "cells": cells,
    }


# ---------------------------------------------------------------------------
# 4. Exact `v3.33` Parity Gate & Structured Scientific Summaries (Probes 1-3)
# ---------------------------------------------------------------------------


def verify_v333_parity(cells: Dict[str, Any], ops: OpCounter) -> Dict[str, Any]:
    raw = V333_RECEIPT_PATH.read_text(encoding="utf-8")
    v333 = json.loads(raw, parse_float=reject_float)
    hc33 = v333["horizon_cells"]

    fields_checked = 0
    max_diff = 0.0
    mismatches = 0
    for h_lbl in V333_PARITY_HEIGHTS:
        for s_lbl in V333_PARITY_SIGMAS:
            c33 = hc33[f"{h_lbl}__c_1__sig_{s_lbl}"]
            c42 = cells[f"{h_lbl}__sig_{s_lbl}"]
            if c33["q_max"] != c42["q_max"] or c33["X_end"] != c42["X_end"]:
                mismatches += 1
            for w_name in WEIGHT_NAMES:
                for r_name in RING_NAMES:
                    wk = f"{w_name}__{r_name}"
                    p33 = c33["profiles"][wk]
                    p42 = c42["profiles"][wk]
                    for fk in ("R_ball", "Re_Z_target", "abs_target_minus_HQ"):
                        d = abs(float(p33[fk]) - float(p42[fk]))
                        max_diff = max(max_diff, d)
                        fields_checked += 1
                        if d > 2e-6:
                            mismatches += 1
                    for sc in SCHEMES:
                        s33 = p33["schemes"][sc]
                        s42 = p42["schemes"][sc]
                        for fk in ("OFF2_packet_ball", "OFF2_re_sad_margin"):
                            d = abs(float(s33[fk]) - float(s42[fk]))
                            max_diff = max(max_diff, d)
                            fields_checked += 1
                            if d > 2e-6:
                                mismatches += 1
                        for qk in ("q0_2", "q0_6", "q0_30", "q0_210", "q0_900"):
                            j33 = s33["jointHead_by_q0"][qk]
                            j42 = s42["cuts"][qk]
                            for fk33, fk42 in (
                                ("abs_jointHead", "abs_jointHead"),
                                ("Re_one_plus_jointHead", "Re_one_plus_jointHead"),
                                ("tail_packets_L1", "packetTailNorm"),
                                ("ON_ball", "ON_ball"),
                                ("M_re", "M_re"),
                                ("M_abs", "M_abs"),
                            ):
                                d = abs(float(j33[fk33]) - float(j42[fk42]))
                                max_diff = max(max_diff, d)
                                fields_checked += 1
                                if d > 2e-6:
                                    mismatches += 1

    # Audit v3.33 endpoint degeneracy at c=1, q0=900 across all 32 v3.33 c=1 cells
    v333_q900_total = 0
    v333_q900_clipped_tautological = 0
    v333_q900_non_tautological = 0
    v333_q900_non_taut_mabs_pass_flogq = 0
    for k, hc in hc33.items():
        if hc["c"] != 1:
            continue
        v333_q900_total += 1
        j = hc["profiles"]["w5__ring_148"]["schemes"]["fLogQ_rung"]["jointHead_by_q0"]["q0_900"]
        if j["n_tail_packets"] == 0:
            v333_q900_clipped_tautological += 1
        else:
            v333_q900_non_tautological += 1
            if j["M_abs_pos"]:
                v333_q900_non_taut_mabs_pass_flogq += 1

    ops.inc("v333_parity_fields_verified", fields_checked)
    return {
        "heights_checked": list(V333_PARITY_HEIGHTS),
        "sigmas_checked": list(V333_PARITY_SIGMAS),
        "fields_checked": fields_checked,
        "max_abs_diff": fmt_sci(max_diff, 4),
        "mismatches": mismatches,
        "parity_ok": (mismatches == 0 and max_diff <= 2e-6),
        "v333_c1_q0_900_degeneracy_audit": {
            "total_v333_c1_cells": v333_q900_total,
            "clipped_tautological_zero_tail_cells": v333_q900_clipped_tautological,
            "genuine_non_tautological_cells": v333_q900_non_tautological,
            "genuine_non_taut_M_abs_fLogQ_passes": v333_q900_non_taut_mabs_pass_flogq,
        },
    }


def build_probe1_summary(cells: Dict[str, Any], primary_heights: Sequence[str]) -> Dict[str, Any]:
    """Non-tautological pass counts strictly restricted to `is_non_tautological` cells (`q_0 < Q`, `tail_packets > 0`)."""
    out: Dict[str, Any] = {}
    for wk in ("w5__ring_148", "w_fLogQ_conv__ring_148", "w5__mu_ring"):
        per_scheme: Dict[str, Any] = {}
        for sc in SCHEMES:
            by_cut: Dict[str, Any] = {}
            for cname in CUT_NAMES:
                n_total = 0
                n_non_taut = 0
                n_multipkt = 0
                mre_pass = 0
                mabs_pass = 0
                mabs_multipkt_pass = 0
                mabs_nc_pass = 0
                mabs_nf_pass = 0
                mabs_nf_nc_pass = 0
                on_ball_pass = 0
                off2_pass = 0
                # Split by height group: critical_zero vs high_height
                grp_stats: Dict[str, Dict[str, int]] = {
                    "critical_zero": {"non_taut": 0, "M_re_pos": 0, "M_abs_pos": 0, "M_abs_noncirc_pos": 0},
                    "high_height": {"non_taut": 0, "M_re_pos": 0, "M_abs_pos": 0, "M_abs_noncirc_pos": 0},
                }
                for h_lbl in primary_heights:
                    for s_lbl, _ in SIGMAS:
                        c = cells[f"{h_lbl}__sig_{s_lbl}"]
                        grp = c["height_group"]
                        sc_obj = c["profiles"][wk]["schemes"][sc]
                        cut = sc_obj["cuts"][cname]
                        n_total += 1
                        if not cut["is_non_tautological"]:
                            continue
                        n_non_taut += 1
                        grp_stats[grp]["non_taut"] += 1
                        if cut["is_multipacket"]:
                            n_multipkt += 1
                        if cut["M_re_pos"]:
                            mre_pass += 1
                            grp_stats[grp]["M_re_pos"] += 1
                        if cut["M_abs_pos"]:
                            mabs_pass += 1
                            grp_stats[grp]["M_abs_pos"] += 1
                            if cut["is_multipacket"]:
                                mabs_multipkt_pass += 1
                        if cut["M_abs_noncirc_pos"]:
                            mabs_nc_pass += 1
                            grp_stats[grp]["M_abs_noncirc_pos"] += 1
                        if cut["M_abs_norm_full_pos"]:
                            mabs_nf_pass += 1
                        if cut["M_abs_norm_full_noncirc_pos"]:
                            mabs_nf_nc_pass += 1
                        if cut["ON_ball_lt_1"]:
                            on_ball_pass += 1
                        if sc_obj["OFF2_ball_lt_1"]:
                            off2_pass += 1
                by_cut[cname] = {
                    "total_grid_cells": n_total,
                    "non_tautological_cells": n_non_taut,
                    "multipacket_cells": n_multipkt,
                    "OFF2_ball_passes": off2_pass,
                    "ON_ball_passes": on_ball_pass,
                    "M_re_passes": mre_pass,
                    "M_abs_passes": mabs_pass,
                    "M_abs_multipacket_passes": mabs_multipkt_pass,
                    "M_abs_noncirc_passes": mabs_nc_pass,
                    "M_abs_norm_full_passes": mabs_nf_pass,
                    "M_abs_norm_full_noncirc_passes": mabs_nf_nc_pass,
                    "by_group": grp_stats,
                }
            per_scheme[sc] = by_cut
        out[wk] = per_scheme
    return out


def build_probe2_summary(cells: Dict[str, Any], primary_heights: Sequence[str]) -> Dict[str, Any]:
    """Summarize Probe 2A (`m = 2, 3` fiber peel) & Probe 2B (`GEM-04` sawtooth + EFT-ON vs EFT-OFF)."""
    per_scheme: Dict[str, Any] = {}
    for sc in SCHEMES:
        by_cut: Dict[str, Any] = {}
        for cname in CUT_NAMES:
            n_nt = 0
            # Fiber peel stats
            mabs_base = 0
            mabs_p23 = 0
            mabs_p23_nc = 0
            mabs_fsp = 0
            mabs_pall = 0
            p23_slashes_tail = 0
            fsp_slashes_tail = 0
            pall_slashes_tail = 0
            sum_sh1 = 0.0
            sum_sh2 = 0.0
            sum_sh3 = 0.0
            sum_sh5 = 0.0
            sum_r_p23 = 0.0
            sum_r_fsp = 0.0
            sum_r_pall = 0.0
            # GEM-04 sawtooth & paired EFT-ON vs EFT-OFF stats
            off_bare_l1_pass = 0
            off2_pass = 0
            on_ab2_coh_pass = 0
            on_ab2_l1in_pass = 0
            on_g04_x0_coh_pass = 0
            on_g04_900_coh_pass = 0
            on_g04_x0_l1in_pass = 0
            on_g04_x0_pb_pass = 0
            g04_x0_l1in_beats_bare = 0
            g04_x0_coh_beats_bare = 0
            g04_x0_pb_beats_bare = 0
            on_mabs_beats_off2_margin = 0
            sum_r_g04_l1 = 0.0
            sum_r_ex_l1 = 0.0

            for h_lbl in primary_heights:
                for s_lbl, _ in SIGMAS:
                    c = cells[f"{h_lbl}__sig_{s_lbl}"]
                    sc_obj = c["profiles"]["w5__ring_148"]["schemes"][sc]
                    cut = sc_obj["cuts"][cname]
                    if not cut["is_non_tautological"]:
                        continue
                    n_nt += 1
                    fp = cut["fiber_peel"]
                    gm = cut["gem04_sawtooth"]

                    if cut["M_abs_pos"]:
                        mabs_base += 1
                    if fp["M_abs_peel23_pos"]:
                        mabs_p23 += 1
                    if fp["M_abs_peel23_noncirc_pos"]:
                        mabs_p23_nc += 1
                    if fp["M_abs_fiber_split_pos"]:
                        mabs_fsp += 1
                    if fp["M_abs_peel_all_sub_pos"]:
                        mabs_pall += 1

                    r_p23 = float(fp["ratio_peel23_tail_over_full"])
                    r_fsp = float(fp["ratio_fsplit_tail_over_full"])
                    r_pall = float(fp["ratio_m1_only_over_full"])
                    if r_p23 < 1.0:
                        p23_slashes_tail += 1
                    if r_fsp < 1.0:
                        fsp_slashes_tail += 1
                    if r_pall < 1.0:
                        pall_slashes_tail += 1
                    sum_sh1 += float(fp["share_m1"])
                    sum_sh2 += float(fp["share_m2"])
                    sum_sh3 += float(fp["share_m3"])
                    sum_sh5 += float(fp["share_mge5"])
                    sum_r_p23 += r_p23
                    sum_r_fsp += r_fsp
                    sum_r_pall += r_pall

                    if gm["M_abs_bare_L1_pos"]:
                        off_bare_l1_pass += 1
                    if sc_obj["OFF2_ball_lt_1"]:
                        off2_pass += 1
                    if gm["M_abs_abel2_sep_coh_pos"]:
                        on_ab2_coh_pass += 1
                    if gm["M_abs_abel2_L1inner_pos"]:
                        on_ab2_l1in_pass += 1
                    if gm["M_abs_gem04_X0_coh_pos"]:
                        on_g04_x0_coh_pass += 1
                    if gm["M_abs_gem04_W900_coh_pos"]:
                        on_g04_900_coh_pass += 1
                    if gm["M_abs_gem04_X0_L1inner_pos"]:
                        on_g04_x0_l1in_pass += 1
                    if gm["M_abs_gem04_X0_phaseblind_pos"]:
                        on_g04_x0_pb_pass += 1
                    if gm["gem04_X0_L1inner_beats_bare_L1"]:
                        g04_x0_l1in_beats_bare += 1
                    if gm["gem04_X0_coh_beats_bare_L1"]:
                        g04_x0_coh_beats_bare += 1
                    if gm["gem04_X0_pb_beats_bare_L1"]:
                        g04_x0_pb_beats_bare += 1
                    if float(cut["M_abs"]) > (1.0 - float(sc_obj["OFF2_packet_ball"])):
                        on_mabs_beats_off2_margin += 1
                    sum_r_g04_l1 += float(gm["ratio_gem04_X0_L1inner_over_bare_L1"])
                    sum_r_ex_l1 += float(gm["ratio_exact_over_bare_L1"])

            inv_n = (1.0 / n_nt) if n_nt > 0 else 0.0
            by_cut[cname] = {
                "non_tautological_cells": n_nt,
                "fiber_peel_summary": {
                    "mean_share_m1": fmt_dec(sum_sh1 * inv_n, 4),
                    "mean_share_m2": fmt_dec(sum_sh2 * inv_n, 4),
                    "mean_share_m3": fmt_dec(sum_sh3 * inv_n, 4),
                    "mean_share_mge5": fmt_dec(sum_sh5 * inv_n, 4),
                    "mean_ratio_peel23_over_full": fmt_dec(sum_r_p23 * inv_n, 4),
                    "mean_ratio_fsplit_over_full": fmt_dec(sum_r_fsp * inv_n, 4),
                    "mean_ratio_m1_only_over_full": fmt_dec(sum_r_pall * inv_n, 4),
                    "peel23_strictly_slashes_tail": p23_slashes_tail,
                    "fsplit_strictly_slashes_tail": fsp_slashes_tail,
                    "peel_all_sub_strictly_slashes_tail": pall_slashes_tail,
                    "M_abs_base_passes": mabs_base,
                    "M_abs_peel23_passes": mabs_p23,
                    "M_abs_peel23_noncirc_passes": mabs_p23_nc,
                    "M_abs_fiber_split_passes": mabs_fsp,
                    "M_abs_peel_all_sub_passes": mabs_pall,
                },
                "gem04_sawtooth_and_ablation": {
                    "EFT_OFF_bare_L1_passes": off_bare_l1_pass,
                    "EFT_OFF2_ball_passes": off2_pass,
                    "EFT_ON_exact_M_abs_passes": mabs_base,
                    "EFT_ON_abel2_sep_coh_passes": on_ab2_coh_pass,
                    "EFT_ON_abel2_L1inner_passes": on_ab2_l1in_pass,
                    "EFT_ON_gem04_X0_coh_passes": on_g04_x0_coh_pass,
                    "EFT_ON_gem04_W900_coh_passes": on_g04_900_coh_pass,
                    "EFT_ON_gem04_X0_L1inner_passes": on_g04_x0_l1in_pass,
                    "EFT_ON_gem04_X0_phaseblind_passes": on_g04_x0_pb_pass,
                    "gem04_X0_L1inner_beats_bare_L1": g04_x0_l1in_beats_bare,
                    "gem04_X0_coh_beats_bare_L1": g04_x0_coh_beats_bare,
                    "gem04_X0_phaseblind_beats_bare_L1": g04_x0_pb_beats_bare,
                    "EFT_ON_M_abs_strictly_beats_OFF2_margin": on_mabs_beats_off2_margin,
                    "mean_ratio_gem04_X0_L1inner_over_bare_L1": fmt_dec(sum_r_g04_l1 * inv_n, 4),
                    "mean_ratio_exact_packet_over_bare_L1": fmt_dec(sum_r_ex_l1 * inv_n, 4),
                },
            }
        per_scheme[sc] = by_cut
    return per_scheme


def _fit_loglog_slope(xs: Sequence[float], ys: Sequence[float]) -> float:
    pts = [(math.log(x), math.log(y)) for x, y in zip(xs, ys) if x > 0.0 and y > 0.0]
    if len(pts) < 2:
        return 0.0
    mx = sum(a for a, _ in pts) / len(pts)
    my = sum(b for _, b in pts) / len(pts)
    num = sum((a - mx) * (b - my) for a, b in pts)
    den = sum((a - mx) * (a - mx) for a, _ in pts)
    return (num / den) if den > 1e-30 else 0.0


def build_probe3_summary(cells: Dict[str, Any], primary_heights: Sequence[str]) -> Dict[str, Any]:
    """Critical-zero approach scaling (`delta -> 0+`), exact `q_0^*(sigma, t)` trajectories, & non-circularity."""
    trajectories: Dict[str, Any] = {}
    for h_lbl in primary_heights:
        rows = []
        deltas: List[float] = []
        z_tgts: List[float] = []
        omq_fl: List[float] = []
        omq_p23: List[float] = []
        for s_lbl, sig in SIGMAS:
            c = cells[f"{h_lbl}__sig_{s_lbl}"]
            p148 = c["profiles"]["w5__ring_148"]
            pmu = c["profiles"]["w5__mu_ring"]
            d_val = sig - 0.5
            zt_val = float(p148["abs_Z_target"])
            deltas.append(d_val)
            z_tgts.append(zt_val)
            mc_w9 = p148["min_cut_sweep"]["wave_W900"]
            mc_fl = p148["min_cut_sweep"]["fLogQ_rung"]
            mc_p23 = p148["min_cut_sweep"]["peel23_fLogQ_rung"]
            mc_pall = p148["min_cut_sweep"]["peel_all_sub_fLogQ_rung"]
            mc_mu = pmu["min_cut_sweep"]["fLogQ_rung"]
            omq_fl.append(float(mc_fl["one_minus_q0_star_over_Q"]))
            omq_p23.append(float(mc_p23["one_minus_q0_star_over_Q"]))
            rows.append(
                {
                    "sigma": s_lbl,
                    "delta": c["delta"],
                    "q_max": c["q_max"],
                    "abs_zeta_s": c["abs_zeta_s"],
                    "abs_target_148": c["abs_target_148"],
                    "abs_Z_target": p148["abs_Z_target"],
                    "abs_Z_target_over_delta": p148["abs_Z_target_over_delta"],
                    "abs_HQ_148": p148["abs_HQ"],
                    "abs_target_minus_HQ_148": p148["abs_target_minus_HQ"],
                    "M_abs_noncirc_zero_tail_148": p148["M_abs_noncirc_zero_tail"],
                    "M_abs_noncirc_zero_tail_mu": pmu["M_abs_noncirc_zero_tail"],
                    "q0_star_W900": mc_w9["q0_star"],
                    "q0_star_over_Q_W900": mc_w9["q0_star_over_Q"],
                    "q0_star_fLogQ": mc_fl["q0_star"],
                    "q0_star_over_Q_fLogQ": mc_fl["q0_star_over_Q"],
                    "nondeg_fLogQ": mc_fl["non_degenerate_found"],
                    "q0_star_peel23_fLogQ": mc_p23["q0_star"],
                    "q0_star_over_Q_peel23_fLogQ": mc_p23["q0_star_over_Q"],
                    "nondeg_peel23_fLogQ": mc_p23["non_degenerate_found"],
                    "q0_star_peel_all_fLogQ": mc_pall["q0_star"],
                    "q0_star_over_Q_peel_all_fLogQ": mc_pall["q0_star_over_Q"],
                    "q0_star_mu_fLogQ": mc_mu["q0_star"],
                    "q0_star_over_Q_mu_fLogQ": mc_mu["q0_star_over_Q"],
                    "cut_Qdiv4_fLogQ_M_abs": p148["schemes"]["fLogQ_rung"]["cuts"]["q0_Qdiv4"]["M_abs"],
                    "cut_Qdiv4_fLogQ_M_abs_noncirc": p148["schemes"]["fLogQ_rung"]["cuts"]["q0_Qdiv4"]["M_abs_noncirc"],
                    "cut_Qdiv4_mu_M_abs_noncirc": pmu["schemes"]["fLogQ_rung"]["cuts"]["q0_Qdiv4"]["M_abs_noncirc"],
                }
            )
        trajectories[h_lbl] = {
            "height_group": cells[f"{h_lbl}__sig_0.52"]["height_group"],
            "q_max": cells[f"{h_lbl}__sig_0.52"]["q_max"],
            "slope_log_absZtarget_vs_log_delta": fmt_dec(_fit_loglog_slope(deltas, z_tgts), 4),
            "slope_log_1mq0star_fLogQ_vs_log_delta": fmt_dec(_fit_loglog_slope(deltas, omq_fl), 4),
            "slope_log_1mq0star_peel23_vs_log_delta": fmt_dec(_fit_loglog_slope(deltas, omq_p23), 4),
            "rows": rows,
        }

    # Global non-circularity tally across all 56 primary cells (8 primary heights x 7 sigmas)
    nc_tally = {
        "total_primary_cells": len(primary_heights) * len(SIGMAS),
        "ring148_zero_tail_noncirc_pos": 0,
        "mu_ring_zero_tail_noncirc_pos": 0,
        "ring148_Qdiv4_fLogQ_oracle_M_abs_pos": 0,
        "ring148_Qdiv4_fLogQ_noncirc_M_abs_pos": 0,
        "ring148_Qdiv4_fLogQ_peel23_noncirc_pos": 0,
        "mu_ring_Qdiv4_fLogQ_oracle_M_abs_pos": 0,
        "mu_ring_Qdiv4_fLogQ_noncirc_M_abs_pos": 0,
        "mu_ring_Qdiv4_non_taut_cells": 0,
    }
    for h_lbl in primary_heights:
        for s_lbl, _ in SIGMAS:
            c = cells[f"{h_lbl}__sig_{s_lbl}"]
            p148 = c["profiles"]["w5__ring_148"]
            pmu = c["profiles"]["w5__mu_ring"]
            if p148["M_abs_noncirc_zero_tail_pos"]:
                nc_tally["ring148_zero_tail_noncirc_pos"] += 1
            if pmu["M_abs_noncirc_zero_tail_pos"]:
                nc_tally["mu_ring_zero_tail_noncirc_pos"] += 1
            c148 = p148["schemes"]["fLogQ_rung"]["cuts"]["q0_Qdiv4"]
            cmu = pmu["schemes"]["fLogQ_rung"]["cuts"]["q0_Qdiv4"]
            if c148["is_non_tautological"]:
                nc_tally["mu_ring_Qdiv4_non_taut_cells"] += 1
                if c148["M_abs_pos"]:
                    nc_tally["ring148_Qdiv4_fLogQ_oracle_M_abs_pos"] += 1
                if c148["M_abs_noncirc_pos"]:
                    nc_tally["ring148_Qdiv4_fLogQ_noncirc_M_abs_pos"] += 1
                if c148["fiber_peel"]["M_abs_peel23_noncirc_pos"]:
                    nc_tally["ring148_Qdiv4_fLogQ_peel23_noncirc_pos"] += 1
                if cmu["M_abs_pos"]:
                    nc_tally["mu_ring_Qdiv4_fLogQ_oracle_M_abs_pos"] += 1
                if cmu["M_abs_noncirc_pos"]:
                    nc_tally["mu_ring_Qdiv4_fLogQ_noncirc_M_abs_pos"] += 1

    return {
        "trajectories_by_height": trajectories,
        "non_circularity_tally": nc_tally,
    }


def main() -> int:
    ops = OpCounter()
    rulers = build_native_rulers(14, ops)

    # Stage 0: Exact Q & 66-digit Decimal algebraic gates
    stage0 = run_stage0_exact_identities(rulers, ops)

    # Stage 1: Native critical zeros (ZERO external tables!)
    zeta_engine = NativeTiltedMellinZeta(ops)
    low_zeros = zeta_engine.locate_indexed_zeros((1, 10, 100))
    z7500 = zeta_engine.locate_next_zero_above(7500.0, step=0.08, max_steps=30)

    g1 = low_zeros[1]["t_val_exact_f"]
    g10 = low_zeros[10]["t_val_exact_f"]
    g100 = low_zeros[100]["t_val_exact_f"]
    g7500 = z7500["t_val_exact_f"]

    native_zeros_receipt = {
        "gamma_1_native": {k: v for k, v in low_zeros[1].items() if k != "t_val_exact_f"},
        "gamma_10_native": {k: v for k, v in low_zeros[10].items() if k != "t_val_exact_f"},
        "gamma_100_native": {k: v for k, v in low_zeros[100].items() if k != "t_val_exact_f"},
        "gamma_7500_native": {k: v for k, v in z7500.items() if k != "t_val_exact_f"},
    }
    zeros_ok = all(
        float(z["abs_zeta_primary"]) < 1e-10 and float(z["contour_cross_check_diff"]) < 1e-10
        for z in native_zeros_receipt.values()
    )

    # Height table: 4 exact critical zero lines + 4 high non-zero/near-zero heights + 1 v3.33 parity height
    height_specs: Tuple[Tuple[str, str, float], ...] = (
        ("gamma_1", "critical_zero", g1),
        ("gamma_10", "critical_zero", g10),
        ("gamma_100", "critical_zero", g100),
        ("gamma_7500", "critical_zero", g7500),
        ("t_7500p52", "v333_parity", 7500.52),
        ("t_15000", "high_height", 15000.0),
        ("t_25000", "high_height", 25000.0),
        ("t_50000", "high_height", 50000.0),
        ("t_100000", "high_height", 100000.0),
    )
    primary_heights: Tuple[str, ...] = (
        "gamma_1",
        "gamma_10",
        "gamma_100",
        "gamma_7500",
        "t_15000",
        "t_25000",
        "t_50000",
        "t_100000",
    )

    # Run deterministic C++17 Space-#1 + #171 kernel
    cpp_res = compile_and_run_cpp_survey(height_specs, zeta_engine, ops)

    # Verify exact v3.33 parity
    v333_parity = verify_v333_parity(cpp_res["cells"], ops)

    # Build Probe 1, 2, 3 structured summaries (strictly over primary_heights to avoid double-counting 7500.52)
    probe1_summary = build_probe1_summary(cpp_res["cells"], primary_heights)
    probe2_summary = build_probe2_summary(cpp_res["cells"], primary_heights)
    probe3_summary = build_probe3_summary(cpp_res["cells"], primary_heights)

    all_ok = bool(
        stage0["all_ok"]
        and zeros_ok
        and cpp_res["all_identities_ok"]
        and v333_parity["parity_ok"]
        and len(cpp_res["cells"]) == len(height_specs) * len(SIGMAS)
    )

    receipt: Dict[str, Any] = {
        "mission": "P5-RH-V342A-MABS-SAWTOOTH-SURVEY-1",
        "version": "v3.42A-research",
        "script": "probe_rh_mabs_sawtooth_survey1.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "native_operator_receipts": ops.as_sorted_positive(),
        "stage0_exact_identities": stage0,
        "stage1_native_critical_zeros": native_zeros_receipt,
        "v333_parity_check": v333_parity,
        "cpp_engine_summary": {
            "meta": cpp_res["meta"],
            "max_zeta_contour_diff_s": cpp_res["max_zeta_contour_diff_s"],
            "max_zeta_contour_diff_2s": cpp_res["max_zeta_contour_diff_2s"],
            "max_err_peel23_id": cpp_res["max_err_peel23_id"],
            "max_err_sawtooth_X0_id": cpp_res["max_err_sawtooth_X0_id"],
            "max_err_sawtooth_W900_id": cpp_res["max_err_sawtooth_W900_id"],
            "max_err_complete_error": cpp_res["max_err_complete_error"],
            "max_err_aq_fiber_split": cpp_res["max_err_aq_fiber_split"],
            "max_err_jointHead_reassoc": cpp_res["max_err_jointHead_reassoc"],
            "max_err_noncirc_split": cpp_res["max_err_noncirc_split"],
            "max_err_tail23_closed_form": cpp_res["max_err_tail23_closed_form"],
            "all_identities_ok": cpp_res["all_identities_ok"],
            "n_cells_total": len(cpp_res["cells"]),
            "n_primary_cells": len(primary_heights) * len(SIGMAS),
        },
        "probe1_nontautological_pass_summary": probe1_summary,
        "probe2_fiber_peel_and_gem04_summary": probe2_summary,
        "probe3_critical_zero_and_noncirc_summary": probe3_summary,
        "cells": cpp_res["cells"],
    }

    assert_no_floats(receipt)
    LAB_DIR.mkdir(parents=True, exist_ok=True)
    serialized = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    # Strict zero-float round-trip verification via parse_float=reject_float
    json.loads(serialized, parse_float=reject_float)
    RECEIPT_PATH.write_text(serialized, encoding="utf-8")

    print(
        f"Wrote {RECEIPT_PATH} | all_checks_ok={all_ok} | "
        f"cells={len(cpp_res['cells'])} | v333_parity_diff={v333_parity['max_abs_diff']} | "
        f"ops={len(receipt['native_operator_receipts'])}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
