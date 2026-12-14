#!/usr/bin/env python3
"""
Independent Checker for Mission P5-RH-ABEL2-SAWTOOTH (`v3.31-research`):
Does NOT import `probe_rh_abel2_sawtooth.py`.

Independent Engines Used:
  1. Left-tangent-remainder form of `RationalPatch.lean:56` (`k + 2s/(2w-1) - (a*s)^2/mix(s)`)
     for `fLogQ`, `pLogQ`, `sqFlogQ`, `sqPlogQ` exact `Fraction` 2nd-difference & boundary verification.
  2. Independent 60-digit `Decimal` Euler-Maclaurin `zeta(s)` for `< 1e-30` `#084 + #159` Ring Identity parity.
  3. Independent Bernoulli Euler-Maclaurin `zeta(s)` across ALL 6 heights up to `t = 25,000`
     (replacing Tilted-Mellin AFE completely).
  4. Independent C++17 `mmap` zero-array cofactor classifier + direct `cos/sin/exp(log)` evaluator
     (replacing `#171` fill loop & multiplicative phase recursion completely) verifying ALL 24 `(t, sigma)`
     cells (`6` heights x `4` sigmas) against `receipt_rh_abel2_sawtooth.json`.

Strict Hygiene:
  - Writes ONLY `receipt_rh_abel2_sawtooth_checker.json` inside `v3_31_DirectRH_Abel2_Sawtooth_Lab/`.
  - Optional C++17 checker binary compiled strictly in `/tmp/v331_rh_abel2/`.
  - ZERO JSON floats anywhere in checker receipt; verifies ZERO JSON floats in probe receipt too.
  - Passes `audit_nff_research_lab.py --mode eft` with 0 violations.
"""
from __future__ import annotations

from bisect import bisect_right
import cmath
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.ref.space_access import EFTSpace  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import isqrt_exact  # noqa: E402

LAB_DIR = REPO_ROOT / "research" / "v3_31_DirectRH_Abel2_Sawtooth_Lab"
PROBE_RECEIPT_PATH = LAB_DIR / "receipt_rh_abel2_sawtooth.json"
CHECKER_RECEIPT_PATH = LAB_DIR / "receipt_rh_abel2_sawtooth_checker.json"
SPACE1_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid")
SCRATCH_DIR = Path("/tmp/v331_rh_abel2")

HEIGHTS: Tuple[Tuple[str, float], ...] = (
    ("t_14p134725", 14.134725),
    ("t_100", 100.0),
    ("t_1000", 1000.0),
    ("t_7500p520759", 7500.520759),
    ("t_15000", 15000.0),
    ("t_25000", 25000.0),
)
SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
    ("0.75", 0.75),
)


def fmt_rat(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def fmt_dec(x: float, places: int = 10) -> str:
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
# 1. Independent Pure-Q `fLogQ`/`pLogQ` via Left-Tangent Remainder Form
# ---------------------------------------------------------------------------


def build_rulers_from_space1(size: int, ops: CheckerOps) -> Dict[str, List[int]]:
    """Build factorial & primorial marks directly from Space #1 prime stream (independent of probe)."""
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
    ops.inc("checker_space1_prime_ruler_reads", n - 2)
    wheels = [1]
    for p in primes:
        wheels.append(wheels[-1] * p)
    return {
        "fLogQ": facts,
        "pLogQ": wheels,
        "sqFlogQ": [m * m for m in facts],
        "sqPlogQ": [m * m for m in wheels],
    }


def curve_tangent_remainder_q(marks: Sequence[int], x: Fraction, ops: CheckerOps) -> Tuple[int, Fraction]:
    """Independent evaluation via `RationalPatch.tangent_remainder`:
    `curve(x) = k + (2 / (2w - 1)) * s - (a * s)^2 / (a*s + b*(w - s))`."""
    k = bisect_right(marks, x.numerator // x.denominator) - 1
    w = Fraction(marks[k + 1] - marks[k])
    v = Fraction(marks[k + 2] - marks[k + 1])
    s = x - Fraction(marks[k])
    a = Fraction(1, int(w) * (2 * int(w) - 1))
    b = Fraction(2 * int(v) - 2 * int(w) - 1, int(w) * (2 * int(v) - 1))
    mix = a * s + b * (w - s)
    slope0 = Fraction(2, 2 * int(w) - 1)
    val = Fraction(k) + slope0 * s - (a * s * a * s) / mix
    ops.inc("checker_tangent_remainder_evals")
    return k, val


def check_part1_independent(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    rulers = build_rulers_from_space1(18, ops)
    p1_probe = probe_data["part1_curve_abel_sign_and_decimal_ring"]

    # 1A. Recompute integer stride [1..5042] for all 4 rulers and compare byte-for-byte
    int_mismatches = 0
    for name in ("fLogQ", "pLogQ", "sqFlogQ", "sqPlogQ"):
        marks = rulers[name]
        p_row = p1_probe["integer_stride_scan"][name]
        N = int(p_row["range_end"])
        neg_c = pos_step = 0
        max_d2: Fraction | None = None
        min_d2: Fraction | None = None
        hist: List[Tuple[int, Fraction]] = []
        for x in range(1, N + 1):
            hist.append(curve_tangent_remainder_q(marks, Fraction(x), ops))
            if len(hist) == 3:
                d2 = hist[0][1] - 2 * hist[1][1] + hist[2][1]
                if d2 < 0:
                    neg_c += 1
                if max_d2 is None or d2 > max_d2:
                    max_d2 = d2
                if min_d2 is None or d2 < min_d2:
                    min_d2 = d2
                if hist[0][0] - 2 * hist[1][0] + hist[2][0] > 0:
                    pos_step += 1
                hist.pop(0)
        if neg_c != p_row["smooth_curve_d2_counts"]["negative"]:
            int_mismatches += 1
        if pos_step != p_row["raw_step_0xFF10_d2_counts"]["positive"]:
            int_mismatches += 1
        if fmt_rat(max_d2 if max_d2 is not None else Fraction(0)) != p_row["max_smooth_d2_exact"]:
            int_mismatches += 1
        if fmt_rat(min_d2 if min_d2 is not None else Fraction(0)) != p_row["min_smooth_d2_exact"]:
            int_mismatches += 1
        ops.inc("checker_int_stride_ruler_checks")

    # 1B. Recompute all rational stride progressions byte-for-byte
    rat_mismatches = 0
    for label, row in p1_probe["rational_stride_scans"].items():
        s0 = Fraction(row["s"])
        step_d = Fraction(row["d"])
        for name in ("fLogQ", "pLogQ"):
            pr = row["rulers"][name]
            nt = int(pr["triples"])
            marks = rulers[name]
            vals = [curve_tangent_remainder_q(marks, s0 + j * step_d, ops) for j in range(nt + 2)]
            neg_c = 0
            worst: Fraction | None = None
            for j in range(nt):
                d2 = vals[j][1] - 2 * vals[j + 1][1] + vals[j + 2][1]
                if d2 < 0:
                    neg_c += 1
                if worst is None or d2 > worst:
                    worst = d2
            if neg_c != pr["negative_count"] or fmt_rat(worst if worst is not None else Fraction(0)) != pr["max_d2_exact"]:
                rat_mismatches += 1
            ops.inc("checker_rat_stride_checks")

    # 1C. Independent 60-digit Decimal `#084 + #159` Ring Identity at t=14.134725 & t=100.0
    dec_ring = check_decimal_ring_independent(rulers, p1_probe["unified_ring_high_prec_decimal"], ops)

    return {
        "integer_stride_exact_mismatches": int_mismatches,
        "rational_stride_exact_mismatches": rat_mismatches,
        "decimal_ring_check": dec_ring,
        "part1_parity_ok": (int_mismatches == 0 and rat_mismatches == 0 and dec_ring["parity_ok"]),
    }


def _bernoulli_even_indep(max_k: int) -> List[Fraction]:
    """Exact even Bernoulli numbers via recurrence `sum_{j=0}^m C(m+1, j) B_j = 0`."""
    B: List[Fraction] = [Fraction(1)]
    for m in range(1, 2 * max_k + 1):
        s = Fraction(0)
        for j in range(m):
            s += Fraction(math.comb(m + 1, j)) * B[j]
        B.append(-s / Fraction(m + 1))
    return [B[2 * k] for k in range(1, max_k + 1)]


BERNOULLI_20_Q = _bernoulli_even_indep(20)
BERNOULLI_14_F = [float(b) for b in BERNOULLI_20_Q[:14]]


def zeta_em_complex(s: complex) -> complex:
    """Independent Bernoulli Euler-Maclaurin Riemann zeta(s) valid through t = 25,000."""
    N = max(48, int(abs(s.imag) * 0.38) + 44)
    acc = 0.0j
    for n in range(1, N):
        acc += n ** (-s)
    ns = N ** (-s)
    acc += 0.5 * ns + (N * ns) / (s - 1.0)
    term = s * ns / float(N)
    inv_n2 = 1.0 / float(N * N)
    fact = 2.0
    for k, b2k in enumerate(BERNOULLI_14_F, start=1):
        acc += (b2k / fact) * term
        term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
        fact *= float((2 * k + 1) * (2 * k + 2))
    return acc


def _dec_pi_chudnovsky(prec: int = 68) -> Decimal:
    """Independent pi computation via Chudnovsky series in Decimal."""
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
    r2 = r * r
    c_a = c_t = Decimal(1)
    s_a = s_t = r
    k = 1
    while abs(c_t) > Decimal("1e-60") or abs(s_t) > Decimal("1e-60"):
        c_t = -c_t * r2 / Decimal((2 * k - 1) * (2 * k))
        c_a += c_t
        s_t = -s_t * r2 / Decimal((2 * k) * (2 * k + 1))
        s_a += s_t
        k += 1
    return (mag * c_a, mag * s_a)


def _dec_zeta_indep(sig_s: str, t_s: str, prec: int = 62) -> Tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi_chudnovsky(prec)
        s = (Decimal(sig_s), Decimal(t_s))
        N = max(78, int(abs(float(t_s)) * 0.8) + 56)
        acc = (Decimal(0), Decimal(0))
        for n in range(1, N):
            v = _dec_pow_neg_s(n, s, pi_d)
            acc = (acc[0] + v[0], acc[1] + v[1])
        ns = _dec_pow_neg_s(N, s, pi_d)
        acc = (acc[0] + Decimal("0.5") * ns[0], acc[1] + Decimal("0.5") * ns[1])
        pole = _dec_cdiv((Decimal(N) * ns[0], Decimal(N) * ns[1]), (s[0] - Decimal(1), s[1]))
        acc = (acc[0] + pole[0], acc[1] + pole[1])
        inv_n = Decimal(1) / Decimal(N)
        inv_n2 = inv_n * inv_n
        term = _dec_cmul(s, (ns[0] * inv_n, ns[1] * inv_n))
        fact = Decimal(2)
        for k, bq in enumerate(BERNOULLI_20_Q, start=1):
            cf = Decimal(bq.numerator) / (Decimal(bq.denominator) * fact)
            acc = (acc[0] + cf * term[0], acc[1] + cf * term[1])
            term = _dec_cmul(_dec_cmul(term, (s[0] + Decimal(2 * k - 1), s[1])), (s[0] + Decimal(2 * k), s[1]))
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return acc


def _w5_q(u: Fraction) -> Fraction:
    if u <= 0:
        return Fraction(1)
    if u >= 1:
        return Fraction(0)
    return Fraction(1) - 10 * (u ** 3) + 15 * (u ** 4) - 6 * (u ** 5)


def check_decimal_ring_independent(
    rulers: Dict[str, List[int]], probe_ring: Dict[str, Any], ops: CheckerOps
) -> Dict[str, Any]:
    sp = EFTSpace()
    max_ring_err = Decimal(0)
    max_probe_diff = 0.0
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 60
        pi_d = _dec_pi_chudnovsky(60)
        for label, sig_s, t_s, k_hor in (
            ("t_14p134725_sig_0.52", "0.52", "14.134725", 3),
            ("t_100_sig_0.52", "0.52", "100.0", 16),
        ):
            x0 = k_hor * (k_hor + 1)
            xe = (3 * x0) // 2
            se = isqrt_exact(xe)
            qm = xe // (se + 1)
            s = (Decimal(sig_s), Decimal(t_s))
            zs = _dec_zeta_indep(sig_s, t_s, 62)
            z2s = _dec_zeta_indep(str(Decimal(2) * Decimal(sig_s)), str(Decimal(2) * Decimal(t_s)), 62)
            rpx = _dec_cdiv(zs, z2s)

            mu_d = [0] * (xe + 1)
            lam_d = [0] * (xe + 1)
            for n in range(1, xe + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            npows = [(Decimal(0), Decimal(0))] + [_dec_pow_neg_s(n, s, pi_d) for n in range(1, xe + 1)]
            f0 = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(x0), ops)[1]
            fe = curve_tangent_remainder_q(rulers["fLogQ"], Fraction(xe), ops)[1]
            p0 = curve_tangent_remainder_q(rulers["pLogQ"], Fraction(x0), ops)[1]
            pe = curve_tangent_remainder_q(rulers["pLogQ"], Fraction(xe), ops)[1]

            for w_name in ("w5", "w_fLogQ_conv", "w_pLogQ_conv", "w5_o_fLogQ", "w5_o_pLogQ", "w_fLogQ_conc"):
                wtbl = [Decimal(0)] * (xe + 1)
                for n in range(1, xe + 1):
                    if n <= x0:
                        wq = Fraction(1)
                    elif n >= xe:
                        wq = Fraction(0)
                    elif w_name == "w5":
                        wq = _w5_q(Fraction(n - x0, xe - x0))
                    elif w_name == "w_fLogQ_conv":
                        wq = Fraction(1) - (curve_tangent_remainder_q(rulers["fLogQ"], Fraction(n), ops)[1] - f0) / (fe - f0)
                    elif w_name == "w_pLogQ_conv":
                        wq = Fraction(1) - (curve_tangent_remainder_q(rulers["pLogQ"], Fraction(n), ops)[1] - p0) / (pe - p0)
                    elif w_name == "w5_o_fLogQ":
                        wq = _w5_q((curve_tangent_remainder_q(rulers["fLogQ"], Fraction(n), ops)[1] - f0) / (fe - f0))
                    elif w_name == "w5_o_pLogQ":
                        wq = _w5_q((curve_tangent_remainder_q(rulers["pLogQ"], Fraction(n), ops)[1] - p0) / (pe - p0))
                    else:
                        wq = (curve_tangent_remainder_q(rulers["fLogQ"], Fraction(xe + x0 - n), ops)[1] - f0) / (fe - f0)
                    wtbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)

                for ring_name in ("mu_ring", "ring_148"):
                    c_sign = mu_d if ring_name == "mu_ring" else lam_d
                    q_mask = [1] * (xe + 1) if ring_name == "mu_ring" else [1 if mu_d[q] != 0 else 0 for q in range(xe + 1)]
                    z_tgt = zs if ring_name == "mu_ring" else rpx
                    Z_v = (Decimal(0), Decimal(0))
                    for d in range(1, xe + 1):
                        if c_sign[d] != 0 and wtbl[d] != 0:
                            f = Decimal(c_sign[d]) * wtbl[d]
                            Z_v = (Z_v[0] + f * npows[d][0], Z_v[1] + f * npows[d][1])
                    E_low = (Decimal(0), Decimal(0))
                    for d in range(1, se + 1):
                        if c_sign[d] == 0:
                            continue
                        inn = (Decimal(0), Decimal(0))
                        for q in range(1, xe // d + 1):
                            if q_mask[q] and wtbl[q * d] != 0:
                                wqd = wtbl[q * d]
                                inn = (inn[0] + wqd * npows[q][0], inn[1] + wqd * npows[q][1])
                        cd = (Decimal(c_sign[d]) * npows[d][0], Decimal(c_sign[d]) * npows[d][1])
                        pr = _dec_cmul(cd, (z_tgt[0] - inn[0], z_tgt[1] - inn[1]))
                        E_low = (E_low[0] + pr[0], E_low[1] + pr[1])
                    Hq = (Decimal(0), Decimal(0))
                    for q in range(1, qm + 1):
                        if q_mask[q]:
                            Hq = (Hq[0] + npows[q][0], Hq[1] + npows[q][1])
                    Dq = [(Decimal(0), Decimal(0))] * (qm + 1)
                    for q in range(1, qm + 1):
                        acc = (Decimal(0), Decimal(0))
                        for d in range(se + 1, xe + 1):
                            qd = q * d
                            if qd <= xe and c_sign[d] != 0 and wtbl[qd] != 0:
                                f = Decimal(c_sign[d]) * wtbl[qd]
                                acc = (acc[0] + f * npows[d][0], acc[1] + f * npows[d][1])
                        Dq[q] = acc
                    Tsad = _dec_cmul((z_tgt[0] - Hq[0], z_tgt[1] - Hq[1]), Dq[1])
                    Tab = (Decimal(0), Decimal(0))
                    for q in range(2, qm + 1):
                        if q_mask[q]:
                            pr = _dec_cmul(npows[q], (Dq[1][0] - Dq[q][0], Dq[1][1] - Dq[q][1]))
                            Tab = (Tab[0] + pr[0], Tab[1] + pr[1])
                    Zpm1 = _dec_cmul(Z_v, z_tgt)
                    Zpm1 = (Zpm1[0] - Decimal(1), Zpm1[1])
                    Ez2z1 = (Zpm1[0] - E_low[0], Zpm1[1] - E_low[1])
                    err = _dec_cabs((Ez2z1[0] - Tsad[0] - Tab[0], Ez2z1[1] - Tsad[1] - Tab[1]))
                    if err > max_ring_err:
                        max_ring_err = err
                    p_entry = probe_ring["cases"][label]["weights"][f"{w_name}__{ring_name}"]
                    max_probe_diff = max(
                        max_probe_diff,
                        abs(float(_dec_cabs(Tab)) - float(p_entry["abs_T_Abel"])),
                        abs(float(_dec_cabs(Tsad)) - float(p_entry["abs_T_saddle"])),
                        abs(float(_dec_cabs(Zpm1)) - float(p_entry["abs_R_ball"])),
                    )
                    checked += 1
                    ops.inc("checker_decimal_ring_checks")
    return {
        "cases_checked": checked,
        "max_ring_identity_err": fmt_sci(float(max_ring_err), 4),
        "max_diff_vs_probe": fmt_sci(max_probe_diff, 4),
        "parity_ok": (max_ring_err < Decimal("1e-30") and max_probe_diff < 1e-9),
    }


# ---------------------------------------------------------------------------
# 2. Independent C++17 Zero-Array `mmap` Cofactor Checker Kernel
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

using cpx = std::complex<double>;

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

// Independent zero-array mmap Space #1 cofactor classifier (NO #171 fill array)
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
// Independent tangent-remainder evaluation: k + slope0*s - (a*s)^2 / (a*s + b*(w-s))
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

    const double sigs[4] = {0.52, 0.55, 0.60, 0.75};
    const char* snames[4] = {"0.52", "0.55", "0.60", "0.75"};

    std::string h_label; double t_val;
    while (std::cin >> h_label >> t_val) {
        cpx zs[4], z2s[4], rpx[4];
        for (int si = 0; si < 4; ++si) {
            double a, b, c, d; std::cin >> a >> b >> c >> d;
            zs[si] = cpx(a, b); z2s[si] = cpx(c, d); rpx[si] = zs[si] / z2s[si];
        }
        uint64_t k = (uint64_t)std::ceil(t_val / (2.0 * M_PI));
        uint64_t X0 = k * (k + 1ULL), Xe = (3ULL * X0) / 2ULL;
        uint32_t Se = isqrt_u(Xe), Qm = (uint32_t)(Xe / (Se + 1ULL));

        TRung fr0 = mk_trung(FM, ridx(FM, 14, X0)), fr1 = mk_trung(FM, ridx(FM, 14, Xe));
        TRung pr0 = mk_trung(PM, ridx(PM, 12, X0)), pr1 = mk_trung(PM, ridx(PM, 12, Xe));
        long double f0 = eval_tr(fr0, fr1, X0), inv_df = 1.0L / (eval_tr(fr0, fr1, Xe) - f0);
        long double p0 = eval_tr(pr0, pr1, X0), inv_dp = 1.0L / (eval_tr(pr0, pr1, Xe) - p0);
        double inv_W = 1.0 / (double)(Xe - X0);

        // Compute direct log/cos/sin/exp for x = 1..Xe (zero multiplicative carrier recursion)
        std::vector<int8_t> sf_v(Xe + 1, 0), lam_v(Xe + 1, 0);
        std::vector<double> pr_v(Xe + 1, 0.0), pi_v(Xe + 1, 0.0), a52(Xe + 1, 0.0), a01(Xe + 1, 0.0);
        std::vector<double> pq_r[4], pq_i[4], pq148_r[4], pq148_i[4];
        std::vector<double> pmu_r[4], pmu_i[4], plam_r[4], plam_i[4];
        for (int si = 0; si < 4; ++si) {
            pq_r[si].assign(Xe + 1, 0.0); pq_i[si].assign(Xe + 1, 0.0);
            pq148_r[si].assign(Xe + 1, 0.0); pq148_i[si].assign(Xe + 1, 0.0);
            pmu_r[si].assign(Xe + 1, 0.0); pmu_i[si].assign(Xe + 1, 0.0);
            plam_r[si].assign(Xe + 1, 0.0); plam_i[si].assign(Xe + 1, 0.0);
        }
        // Check 5 core weights independently: 0=w5, 1=w_fLogQ_conv, 2=w_pLogQ_conv, 3=w_flat, 4=w_step_stutter
        cpx Z_mu[4][5] = {}, Z_148[4][5] = {}, D1_mu[4][5] = {}, D1_148[4][5] = {};
        for (uint32_t x = 1; x <= Xe; ++x) {
            auto cl = classify_mmap(x, mm, lim, odd_p);
            sf_v[x] = cl.first ? 1 : 0;
            lam_v[x] = cl.second;
            double lx = std::log((double)x);
            double ang = -t_val * lx;
            double cp = std::cos(ang), sp_s = std::sin(ang);
            pr_v[x] = cp; pi_v[x] = sp_s;
            double v52 = std::exp(-0.52 * lx), v01 = std::exp(-0.01 * lx);
            a52[x] = v52; a01[x] = v01;
            double d2 = v01 * v01, d3 = d2 * v01, d5 = d3 * d2;
            double av[4] = {v52, v52 * d3, v52 * d3 * d5, v52 * d3 * d5 * d5 * d5 * d5};

            double wv[5] = {1.0, 1.0, 1.0, 1.0, 1.0};
            bool in_r = (x > X0 && x < Xe);
            if (x >= Xe) { for (int i = 0; i < 5; ++i) wv[i] = 0.0; }
            else if (in_r) {
                double ul = (double)(x - X0) * inv_W;
                double ul3 = ul * ul * ul;
                double uf = (double)((eval_tr(fr0, fr1, x) - f0) * inv_df);
                double up = (double)((eval_tr(pr0, pr1, x) - p0) * inv_dp);
                wv[0] = 1.0 - ul3 * (10.0 - 15.0 * ul + 6.0 * ul * ul);
                wv[1] = 1.0 - uf;
                wv[2] = 1.0 - up;
                wv[3] = 0.0;
                int st = std::min(7, std::max(0, (int)std::floor(8.0 * uf)));
                wv[4] = 1.0 - (double)st * 0.125;
            }
            double ls = (double)cl.second;
            for (int si = 0; si < 4; ++si) {
                double xr = av[si] * cp, xi = av[si] * sp_s;
                pq_r[si][x] = pq_r[si][x - 1] + xr; pq_i[si][x] = pq_i[si][x - 1] + xi;
                pq148_r[si][x] = pq148_r[si][x - 1] + (cl.first ? xr : 0.0);
                pq148_i[si][x] = pq148_i[si][x - 1] + (cl.first ? xi : 0.0);
                double lr = ls * xr, li = ls * xi;
                double mr = cl.first ? lr : 0.0, mi = cl.first ? li : 0.0;
                pmu_r[si][x] = pmu_r[si][x - 1] + mr; pmu_i[si][x] = pmu_i[si][x - 1] + mi;
                plam_r[si][x] = plam_r[si][x - 1] + lr; plam_i[si][x] = plam_i[si][x - 1] + li;
                cpx mt(mr, mi), lt(lr, li);
                for (int wi = 0; wi < 5; ++wi) {
                    if (wv[wi] != 0.0) {
                        Z_mu[si][wi] += wv[wi] * mt; Z_148[si][wi] += wv[wi] * lt;
                        if (x > Se) { D1_mu[si][wi] += wv[wi] * mt; D1_148[si][wi] += wv[wi] * lt; }
                    }
                }
            }
        }

        std::vector<cpx> D_mu[4][5], D_148[4][5];
        for (int si = 0; si < 4; ++si) for (int wi = 0; wi < 5; ++wi) {
            D_mu[si][wi].assign(Qm + 1, 0.0); D_148[si][wi].assign(Qm + 1, 0.0);
            D_mu[si][wi][1] = D1_mu[si][wi]; D_148[si][wi][1] = D1_148[si][wi];
        }
        const int rw[4] = {0, 1, 2, 4};
        for (uint32_t q = 2; q <= Qm; ++q) {
            uint32_t dx = std::max(Se, (uint32_t)(X0 / q));
            uint32_t de = std::max(Se, (uint32_t)((Xe - 1ULL) / q));
            double amr[4][5], ami[4][5], alr[4][5], ali[4][5];
            for (int si = 0; si < 4; ++si) {
                double bmr = pmu_r[si][dx] - pmu_r[si][Se], bmi = pmu_i[si][dx] - pmu_i[si][Se];
                double blr = plam_r[si][dx] - plam_r[si][Se], bli = plam_i[si][dx] - plam_i[si][Se];
                for (int wi = 0; wi < 5; ++wi) { amr[si][wi] = bmr; ami[si][wi] = bmi; alr[si][wi] = blr; ali[si][wi] = bli; }
            }
            for (uint32_t d = dx + 1; d <= de; ++d) {
                uint64_t n = (uint64_t)q * (uint64_t)d;
                double ul = (double)(n - X0) * inv_W;
                double ul3 = ul * ul * ul;
                double uf = (double)((eval_tr(fr0, fr1, n) - f0) * inv_df);
                double up = (double)((eval_tr(pr0, pr1, n) - p0) * inv_dp);
                double wv[5];
                wv[0] = 1.0 - ul3 * (10.0 - 15.0 * ul + 6.0 * ul * ul);
                wv[1] = 1.0 - uf;
                wv[2] = 1.0 - up;
                wv[3] = 0.0;
                int st = std::min(7, std::max(0, (int)std::floor(8.0 * uf)));
                wv[4] = 1.0 - (double)st * 0.125;

                double v52 = a52[d], v01 = a01[d], d2 = v01 * v01, d3 = d2 * v01, d5 = d3 * d2;
                double av[4] = {v52, v52 * d3, v52 * d3 * d5, v52 * d3 * d5 * d5 * d5 * d5};
                double ls = (double)lam_v[d], cp = pr_v[d], sp_s = pi_v[d];
                bool sfd = (sf_v[d] != 0);
                for (int si = 0; si < 4; ++si) {
                    double lr = ls * av[si] * cp, li = ls * av[si] * sp_s;
                    for (int wi : rw) {
                        alr[si][wi] += wv[wi] * lr; ali[si][wi] += wv[wi] * li;
                        if (sfd) { amr[si][wi] += wv[wi] * lr; ami[si][wi] += wv[wi] * li; }
                    }
                }
            }
            for (int si = 0; si < 4; ++si) for (int wi = 0; wi < 5; ++wi) {
                D_mu[si][wi][q] = cpx(amr[si][wi], ami[si][wi]);
                D_148[si][wi][q] = cpx(alr[si][wi], ali[si][wi]);
            }
        }

        const char* wnames[5] = {"w5", "w_fLogQ_conv", "w_pLogQ_conv", "w_flat", "w_step_stutter"};
        for (int si = 0; si < 4; ++si) {
            cpx H_Q(pq_r[si][Qm], pq_i[si][Qm]), H148_Q(pq148_r[si][Qm], pq148_i[si][Qm]);
            for (int wi = 0; wi < 5; ++wi) {
                for (int ring = 0; ring < 2; ++ring) {
                    bool is148 = (ring == 1);
                    if (!is148 && wi != 0) continue;
                    const auto& Dv = is148 ? D_148[si][wi] : D_mu[si][wi];
                    const auto& h_r = is148 ? pq148_r[si] : pq_r[si];
                    const auto& h_i = is148 ? pq148_i[si] : pq_i[si];
                    cpx HQ = is148 ? H148_Q : H_Q;
                    cpx Zv = is148 ? Z_148[si][wi] : Z_mu[si][wi];
                    cpx zt = is148 ? rpx[si] : zs[si];
                    double R_ball = std::abs(Zv * zt - 1.0);
                    cpx a_head = (HQ - 1.0) * (Dv[1] - Dv[2]);
                    cpx ab2 = a_head;
                    double ab2_L1 = std::abs(a_head), ab2_L2 = std::norm(a_head);
                    for (uint32_t q = 2; q < Qm; ++q) {
                        cpx tq = (HQ - cpx(h_r[q], h_i[q])) * (Dv[q] - Dv[q + 1]);
                        ab2 += tq; ab2_L1 += std::abs(tq); ab2_L2 += std::norm(tq);
                    }
                    // Also check dyadic & wave_W900 band L1 for w5 on ring_148
                    double dy_L1 = -1.0, w900_L1 = -1.0;
                    if (is148 && wi == 0 && Qm >= 3) {
                        dy_L1 = std::abs(a_head); w900_L1 = std::abs(a_head);
                        uint32_t qh = Qm - 1;
                        for (uint32_t lo = 2; lo <= qh; lo *= 2) {
                            uint32_t hi = std::min(qh, 2 * lo - 1);
                            cpx bs(0.0, 0.0);
                            for (uint32_t q = lo; q <= hi; ++q) bs += (HQ - cpx(h_r[q], h_i[q])) * (Dv[q] - Dv[q + 1]);
                            dy_L1 += std::abs(bs);
                        }
                        for (uint32_t lo = 2; lo <= qh; ) {
                            uint32_t hi = std::min(qh, ((lo / 900U) + 1U) * 900U - 1U);
                            cpx bs(0.0, 0.0);
                            for (uint32_t q = lo; q <= hi; ++q) bs += (HQ - cpx(h_r[q], h_i[q])) * (Dv[q] - Dv[q + 1]);
                            w900_L1 += std::abs(bs);
                            lo = hi + 1U;
                        }
                    }
                    std::printf("CHK %s %s %s %s %.10f %.10f %.10f %.10f %.10f %.10f\n",
                        h_label.c_str(), snames[si], wnames[wi], is148 ? "ring_148" : "mu_ring",
                        R_ball, std::abs(ab2), ab2_L1, std::sqrt(ab2_L2), dy_L1, w900_L1);
                }
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
"""


def run_independent_grid_parity(probe_data: Dict[str, Any], ops: CheckerOps) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src = SCRATCH_DIR / "checker_rh_abel2_kernel.cpp"
    exe = SCRATCH_DIR / "checker_rh_abel2_kernel"
    src.write_text(CPP_CHECKER_KERNEL, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)

    stdin_lines: List[str] = []
    for h_label, t_val in HEIGHTS:
        toks = [h_label, f"{t_val:.12f}"]
        for _, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_em_complex(s)
            z2s = zeta_em_complex(2.0 * s)
            ops.inc("checker_em_zeta_evals", 2)
            toks.extend([f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"])
        stdin_lines.append(" ".join(toks) + "\n")

    proc = subprocess.run([str(exe)], input="".join(stdin_lines), text=True, capture_output=True, check=True)

    probe_cells = probe_data["part2_and_3_grid"]["cells"]
    max_diff_R = 0.0
    max_diff_Tab = 0.0
    max_diff_L1 = 0.0
    max_diff_RMS = 0.0
    max_diff_band = 0.0
    rows_compared = 0
    bands_compared = 0
    worst_detail = ""

    for line in proc.stdout.splitlines():
        parts = line.split()
        if not parts or parts[0] != "CHK":
            continue
        h_l, s_l, w_n, r_n = parts[1], parts[2], parts[3], parts[4]
        r_b, tab_v, l1_v, rms_v, dy_v, w9_v = (float(parts[i]) for i in range(5, 11))
        p_cell = probe_cells[f"{h_l}__sig_{s_l}"]
        pw = p_cell["weights"][f"{w_n}__{r_n}"]
        dR = abs(r_b - float(pw["R_ball"]))
        dT = abs(tab_v - float(pw["abs_T_Abel"]))
        dL = abs(l1_v - float(pw["L1_abel2_bwd"]))
        dM = abs(rms_v - float(pw["L2_RMS_abel2"]))
        if max(dR, dT, dL, dM) > max(max_diff_R, max_diff_Tab, max_diff_L1, max_diff_RMS):
            worst_detail = f"{h_l}__{s_l}__{w_n}__{r_n}"
        max_diff_R = max(max_diff_R, dR)
        max_diff_Tab = max(max_diff_Tab, dT)
        max_diff_L1 = max(max_diff_L1, dL)
        max_diff_RMS = max(max_diff_RMS, dM)
        rows_compared += 1
        ops.inc("checker_weight_rows_verified")
        if dy_v >= 0.0:
            p_dy = float(p_cell["bands"]["w5__dyadic"]["L1_grouped"])
            p_w9 = float(p_cell["bands"]["w5__wave_W900"]["L1_grouped"])
            max_diff_band = max(max_diff_band, abs(dy_v - p_dy), abs(w9_v - p_w9))
            bands_compared += 2
            ops.inc("checker_band_rows_verified", 2)

    all_ok = (
        rows_compared == 144  # 24 cells * (5 ring_148 + 1 mu_ring)
        and bands_compared == 48
        and max_diff_R < 2e-6
        and max_diff_Tab < 2e-6
        and max_diff_L1 < 2e-6
        and max_diff_RMS < 2e-6
        and max_diff_band < 2e-6
    )
    return {
        "rows_compared": rows_compared,
        "bands_compared": bands_compared,
        "max_diff_R_ball": fmt_sci(max_diff_R, 4),
        "max_diff_abs_T_Abel": fmt_sci(max_diff_Tab, 4),
        "max_diff_L1_abel2": fmt_sci(max_diff_L1, 4),
        "max_diff_L2_RMS": fmt_sci(max_diff_RMS, 4),
        "max_diff_grouped_bands": fmt_sci(max_diff_band, 4),
        "worst_row": worst_detail,
        "grid_parity_ok": all_ok,
    }


def main() -> int:
    ops = CheckerOps()
    raw_probe = PROBE_RECEIPT_PATH.read_bytes()
    probe_sha256 = hashlib.sha256(raw_probe).hexdigest()
    probe_data = json.loads(raw_probe.decode("utf-8"))
    probe_float_count = count_json_floats(probe_data)
    ops.inc("checker_probe_receipt_audited")

    p1_check = check_part1_independent(probe_data, ops)
    grid_check = run_independent_grid_parity(probe_data, ops)

    # Independent GEM-04 & GEM-07b sanity recomputation at x <= 200, W=36
    sp = EFTSpace()
    gem04_err = 0
    for q in (2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 30):
        for x in range(1, 201):
            lhs = Fraction(x // q - (x - 1) // q)
            rhs = Fraction(1, q) + Fraction((x - 1) % q, q) - Fraction(x % q, q)
            if lhs != rhs:
                gem04_err += 1
        ops.inc("checker_gem04_identity_checks")

    gem07b_err = 0
    c36 = Fraction(0)
    for q in range(1, 37):
        s_ok = 1 if (q % 4 != 0 and q % 9 != 0) else 0
        c36 += Fraction(s_ok) - Fraction(2, 3)
        rec = sp.cardinal(q)
        sf = 1 if (rec.small_omega == rec.big_omega) else 0
        rq = q
        while rq % 2 == 0:
            rq //= 2
        while rq % 3 == 0:
            rq //= 3
        t_ok = 1 if (sp.cardinal(rq).small_omega == sp.cardinal(rq).big_omega) else 0
        if Fraction(sf) != Fraction(2, 3) * t_ok + (Fraction(s_ok) - Fraction(2, 3)) * t_ok:
            gem07b_err += 1
    if c36 != 0:
        gem07b_err += 1
    ops.inc("checker_gem07b_covariance_checks", 36)

    all_ok = bool(
        probe_data.get("all_checks_ok") is True
        and probe_float_count == 0
        and p1_check["part1_parity_ok"]
        and grid_check["grid_parity_ok"]
        and gem04_err == 0
        and gem07b_err == 0
    )

    receipt: Dict[str, Any] = {
        "mission": "P5-RH-ABEL2-SAWTOOTH",
        "version": "v3.31-research",
        "script": "check_rh_abel2_sawtooth.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "probe_receipt_sha256": probe_sha256,
        "probe_receipt_json_float_count": probe_float_count,
        "native_operator_receipts": ops.sorted_positive(),
        "part1_independent_parity": p1_check,
        "part2_and_3_independent_grid_parity": grid_check,
        "gem04_independent_mismatches": gem04_err,
        "gem07b_independent_mismatches": gem07b_err,
    }
    if count_json_floats(receipt) != 0:
        raise TypeError("Checker receipt contains raw JSON float")

    CHECKER_RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {CHECKER_RECEIPT_PATH} | all_checks_ok={all_ok} | probe_sha256={probe_sha256}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
