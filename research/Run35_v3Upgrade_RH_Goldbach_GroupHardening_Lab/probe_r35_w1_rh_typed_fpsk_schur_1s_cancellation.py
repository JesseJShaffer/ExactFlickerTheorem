#!/usr/bin/env python3
"""
Stage II Run 35 Worker 1 (Primary Track A — RH #085 Hardening & Collective 1_S Cancellation).

Strictly obeys NFF-LAW-2c+:
  - ZERO `**` operator, ZERO `pow(...)`, ZERO `complex`/`1j`/`mpc`, ZERO `gcd`/Euclidean loops,
    ZERO variable-step slices, ZERO flat `lpf`/`spf` tables, ZERO library prime sieves,
    ZERO classical PNT/Mertens/zeta-zero tables, ZERO fixed-depth depth-15 cutoff constants.
  - Pure #016 integer-division pulses, #013 4-coordinate carriers (t_wave, r_slot, u_cof, rem),
    #026 Exact Species 5-registers, Square Cutoff d <= isqrt(X) ONLY, cutoff-free lcm(1..D).
  - Prospective SHA-256 forecast sealed BEFORE evaluating any target Gram/Rayleigh operators
    or fingerprinting Run 34's archived receipt.
  - 100% deterministic JSON output (no wall-clock timings inside receipt JSON).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import sys
import time
from bisect import bisect_left, bisect_right
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import gmpy2 as gy
import mpmath as mp
import numpy as np
from mpmath.ctx_iv import MPIntervalContext


# ---------------------------------------------------------------------------
# Section 0: Pure-Addition / Zero-`**` / Zero-`gcd` / Zero-`complex` Primitives
# ---------------------------------------------------------------------------

LADDER_X: Tuple[int, ...] = (30, 210, 720, 2310, 10000, 30030, 60060, 65536, 131072)
FIXED_ANCHORS: Tuple[int, ...] = (30, 210, 720, 2310)
M_DIMS: Tuple[int, ...] = (2, 4, 6, 8)
BASES: Tuple[str, ...] = ("A", "B")

LOG_UNIT: int = 1 << 109
PHASE_UNIT: int = 1 << 80
COEFF_UNIT: int = 1 << 88
LIMB_UNIT: int = 1 << 18
FORM_UNIT: int = 1 << 88
RASTER_UNIT: int = 1 << 32
EIG_SCALE: int = 1000000000  # 10^9 without `**`

SPECIES_NAMES: Tuple[str, ...] = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)
PURE_SINGLE_SPECIES: Tuple[int, ...] = (1, 3, 4, 6, 7, 8)

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
LAB_DIR: Path = Path(__file__).resolve().parent
RECEIPT_PATH: Path = LAB_DIR / "receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json"

V290_MODULE_PATHS: Tuple[str, ...] = (
    "RiemannHypothesis/Research/SmoothInverseFlickerWeilDCACBridge.lean",
    "Goldbach/Research/PairedContinuation/ThreePairWitnessCoverAndReachableQuotientBridge.lean",
    "RiemannHypothesis/Research/FactorialValuationReciprocalPrimeAndPairConstantBridge.lean",
    "Goldbach/Research/PairedContinuation/ExactSpeciesKFlexpAndCardanoBandUnificationBridge.lean",
    "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
    "RiemannHypothesis/Research/NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean",
)
RUN34_RECEIPT_REL: str = (
    "research/Run34_SmoothInverseFlickerWeilPositivity_Lab/"
    "receipt_r34_smooth_inverse_flicker_weil_positivity.json"
)


def neg_one_sign(k: int) -> int:
    """Exact (-1)^k via parity bitmask (ZERO `**` operator)."""
    return 1 if (k & 1) == 0 else -1


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation via repeated squaring (ZERO `**`, ZERO `pow`)."""
    if exp < 0:
        raise ValueError("int_pow requires exp >= 0")
    res = 1
    b = int(base)
    e = int(exp)
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def frac_pow(base: Fraction, exp: int) -> Fraction:
    """Exact Fraction integer power via repeated squaring (ZERO `**`, ZERO `pow`)."""
    if exp == 0:
        return Fraction(1)
    if exp < 0:
        return Fraction(1) / frac_pow(base, -exp)
    res = Fraction(1)
    b = base
    e = int(exp)
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def mp_pow_int(x: Any, exp: int) -> Any:
    """Exact repeated-squaring integer power for mpmath / MPIntervalContext values."""
    if exp == 0:
        return x * 0 + 1
    if exp < 0:
        return 1 / mp_pow_int(x, -exp)
    res = x * 0 + 1
    b = x
    e = int(exp)
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


def b_pulse_z(n: Any, divisor: int) -> Any:
    """#016 exact integer-division pulse: floor(n/d) - floor((n-1)/d)."""
    return n // divisor - (n - 1) // divisor


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON bytes (`ensure_ascii=False`)."""
    def _default(val: Any) -> Any:
        if isinstance(val, np.generic):
            return val.item()
        if isinstance(val, Fraction):
            return str(val)
        raise TypeError(f"Unserializable type: {type(val).__name__}")

    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
        default=_default,
    ).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def self_ast_audit() -> Dict[str, Any]:
    """Independent AST scan guaranteeing NFF-LAW-2c+ zero-artifact compliance."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(Path(__file__)))
    pow_ops = 0
    pow_calls = 0
    complex_hits = 0
    gcd_hits = 0
    var_step_slices = 0
    forbidden_depth_const = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Pow):
            pow_ops += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "pow":
                    pow_calls += 1
                elif node.func.id == "complex":
                    complex_hits += 1
                elif node.func.id == "gcd":
                    gcd_hits += 1
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in ("pow", "power"):
                    pow_calls += 1
                elif node.func.attr in ("mpc", "complex"):
                    complex_hits += 1
                elif node.func.attr == "gcd":
                    gcd_hits += 1
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == "complex":
                complex_hits += 1
            elif isinstance(node.value, int) and node.value == 360 * 1001:
                forbidden_depth_const += 1
        elif isinstance(node, ast.Slice) and node.step is not None:
            is_const = isinstance(node.step, ast.Constant) and isinstance(node.step.value, int)
            is_neg1 = (
                isinstance(node.step, ast.UnaryOp)
                and isinstance(node.step.op, ast.USub)
                and isinstance(node.step.operand, ast.Constant)
                and node.step.operand.value == 1
            )
            if not (is_const or is_neg1):
                var_step_slices += 1
    assert pow_ops == 0
    assert pow_calls == 0
    assert complex_hits == 0
    assert gcd_hits == 0
    assert var_step_slices == 0
    assert forbidden_depth_const == 0
    return {
        "ast_pow_ops": pow_ops,
        "pow_calls": pow_calls,
        "complex_or_mpc_hits": complex_hits,
        "gcd_hits": gcd_hits,
        "var_step_slices": var_step_slices,
        "fixed_depth15_constant_hits": forbidden_depth_const,
        "clean": True,
    }


# ---------------------------------------------------------------------------
# Section 1: Folded Root-Extracting #016 Exact Species Carrier & lcm(1..D)
# ---------------------------------------------------------------------------


def folded_squares_and_cubes(top: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Pure-addition folded summation recovering d^2, d^3, and d = (U_0 + T) - F - F."""
    top = int(top)
    lim = int(np.iinfo(np.int64).max)
    dtype = np.int64 if top * top * top <= lim else object
    d = np.arange(top + 1, dtype=dtype)
    triangular = np.cumsum(d)
    previous = triangular - d
    square = previous + previous + d
    old = np.r_[np.int64(0), square[:-1]]
    upper = np.cumsum(old + old + square) + previous
    step = old + triangular
    step[1:] -= 1
    fold = np.cumsum(step)
    assert np.array_equal(upper - fold - fold, d)
    assert np.array_equal(upper[1:] // d[1:], square[1:])
    assert np.all(upper[1:] % d[1:] == 0)
    assert np.array_equal((fold[1:] + fold[1:]) // d[1:], square[1:] - 1)
    return square, upper, fold


def build_exact_species_carrier(top: int) -> Dict[str, Any]:
    """
    Discover primes strictly via #016 integer-division pulses under Square Cutoff d <= isqrt(n),
    then construct #026 Exact Species 5-registers, prime-power depth_e, base_p, and PS_SQ.
    """
    top = int(top)
    sq, upper, fold = folded_squares_and_cubes(top)
    sqs = sq.tolist()
    first_owner = np.ones(top + 1, dtype=np.int32)
    primes_supply: List[int] = []
    pulses_executed = 0

    for n in range(2, top + 1):
        owner = n
        for p in primes_supply:
            if sqs[p] > n:
                break
            pulses_executed += 1
            if b_pulse_z(n, p):
                owner = p
                break
        first_owner[n] = owner
        if owner == n:
            primes_supply.append(n)

    addr = np.arange(top + 1, dtype=np.int64)
    depth_e = np.zeros(top + 1, dtype=np.int16)
    rest_cof = np.ones(top + 1, dtype=np.int32)
    fields = np.zeros((5, top + 1), dtype=np.int16)
    start = 2
    while start <= top:
        stop_blk = min(2 * start, top + 1)
        ns = addr[start:stop_blk]
        p_vec = first_owner[ns]
        u_vec = ns // p_vec
        assert np.all(p_vec * u_vec == ns) and np.all(u_vec < start)
        repeated = first_owner[u_vec] == p_vec
        e_vec = np.where(repeated, 1 + depth_e[u_vec], 1)
        depth_e[ns] = e_vec
        rest_cof[ns] = np.where(repeated, rest_cof[u_vec], u_vec)
        cubic = np.minimum(e_vec % 2, e_vec // 2)
        squares = e_vec // 2 - cubic
        has_square = (squares > 0).astype(np.int16)
        fields[:, ns] = fields[:, rest_cof[ns]] + np.array(
            [e_vec % 2 - cubic, has_square, cubic, has_square * cubic, squares],
            dtype=np.int16,
        )
        start *= 2

    k_reg, j_reg, ell_reg, shared_reg, block_reg = fields
    j0_reg = j_reg - shared_reg
    species_id = np.select(
        [
            (k_reg + j_reg + ell_reg) == 0,
            (j_reg + ell_reg == 0) & (k_reg == 1),
            j_reg + ell_reg == 0,
            (k_reg + ell_reg == 0) & (j_reg == 1) & (block_reg == 1),
            (k_reg + ell_reg == 0) & (j_reg == 1),
            k_reg + ell_reg == 0,
            (k_reg + j0_reg == 0) & (ell_reg == 1) & (shared_reg == 0),
            (k_reg + j0_reg == 0) & (ell_reg == 1) & (block_reg == 1),
            (k_reg + j0_reg == 0) & (ell_reg == 1),
            k_reg + j0_reg == 0,
            ell_reg == 0,
            j0_reg == 0,
            k_reg == 0,
        ],
        list(range(13)),
        default=13,
    ).astype(np.int8)

    is_single = np.isin(species_id, PURE_SINGLE_SPECIES)
    assert np.array_equal(is_single, (k_reg + j_reg + ell_reg - shared_reg) == 1)
    depth_e[~is_single] = 0
    base_p = np.where(is_single, first_owner, 0).astype(np.int32)
    omega_total = (k_reg + 2 * block_reg + 3 * ell_reg).astype(np.int16)
    ps_sq = (k_reg == 0) & (ell_reg == 0) & (addr >= 2)
    assert np.array_equal(np.flatnonzero(ps_sq), sq[2 : math.isqrt(top) + 1])

    # Independent factorial-valuation difference replay across all prime powers <= top
    val_replays = 0
    for p in primes_supply:
        v_cur, e_cur = p, 1
        while v_cur <= top:
            div_cur = p
            val_acc = 0
            while div_cur <= v_cur:
                val_acc += b_pulse_z(v_cur, div_cur)
                div_cur *= p
            assert val_acc == e_cur == int(depth_e[v_cur]) and int(base_p[v_cur]) == p
            val_replays += 1
            v_cur *= p
            e_cur += 1
    assert val_replays == int(is_single.sum())

    # Exact squarefree Möbius mu[m] for m <= isqrt(top) from Exact Species registers
    r_max = math.isqrt(top)
    mu_root = np.zeros(r_max + 1, dtype=np.int8)
    mu_root[1] = 1
    for m in range(2, r_max + 1):
        if int(j_reg[m]) == 0 and int(ell_reg[m]) == 0:
            mu_root[m] = neg_one_sign(int(k_reg[m]))

    return {
        "top": top,
        "first_owner": first_owner,
        "primes": primes_supply,
        "depth_e": depth_e,
        "base_p": base_p,
        "is_prime": depth_e == 1,
        "species_id": species_id,
        "registers": fields,
        "omega_total": omega_total,
        "square": sq,
        "cube": upper,
        "fold": fold,
        "kflexp1": sq - (upper - fold - fold),
        "ps_sq": ps_sq,
        "mu_root": mu_root,
        "pulses_executed": pulses_executed,
        "val_replays": val_replays,
    }


def lcm_1_to_D(D: int, primes_list: Sequence[int]) -> int:
    """Cutoff-free arbitrary-depth lcm(1..D) purely via prime-power multiplication (ZERO gcd)."""
    L = 1
    for p in primes_list:
        if p > D:
            break
        pe = p
        while pe * p <= D:
            pe *= p
        L *= pe
    return L


def dynamic_lcm_anchor(X: int, carrier: Dict[str, Any]) -> Tuple[int, int]:
    """Largest lcmAnchor(B) = lcm(1..B) <= X using prime-power base_p rungs."""
    b_cur, w_cur = 1, 1
    base_p = carrier["base_p"]
    while b_cur < X:
        nxt = b_cur + 1
        p = int(base_p[nxt])
        cand = w_cur * (p if p > 0 else 1)
        if cand > X:
            break
        b_cur, w_cur = nxt, cand
    return b_cur, w_cur


def prime_factors_of(n: int, carrier: Dict[str, Any]) -> List[int]:
    """Distinct prime factors of n strictly via #016 carrier (ZERO gcd)."""
    out: List[int] = []
    cur = int(n)
    owner_arr = carrier["first_owner"]
    while cur > 1:
        p = int(owner_arr[cur])
        out.append(p)
        while b_pulse_z(cur, p):
            cur //= p
    return out


def euler_phi_ratio(W: int, carrier: Dict[str, Any]) -> Tuple[int, int, List[int]]:
    """Return (phi(rad(W)), rad(W), distinct prime factors of W) using kFlexp(p, 1)/p^2."""
    factors = prime_factors_of(W, carrier)
    rad = 1
    phi_rad = 1
    for p in factors:
        assert Fraction(int(carrier["kflexp1"][p]), int(carrier["square"][p])) == Fraction(p - 1, p)
        rad *= p
        phi_rad *= p - 1
    return phi_rad, rad, factors


# ---------------------------------------------------------------------------
# Section 2: Outward MPFR atanh FLog & Compact Spline Basis / Arch / Pole / PS_SQ
# ---------------------------------------------------------------------------


def build_outward_flog_table(top: int) -> Tuple[List[int], List[int], List[int], List[int], List[int]]:
    """Outward MPFR atanh FLog (anchored at N!) and opposite-direction sqrt weights."""
    assert (math.factorial(2) // math.factorial(1)) * (math.factorial(5) // math.factorial(4)) == 10
    marks = [1] * (top + 1)
    fac, k_fac = 1, 1
    for n in range(1, top + 1):
        if n == fac * (k_fac + 1):
            k_fac += 1
            fac *= k_fac
        marks[n] = fac

    prec = max(LOG_UNIT.bit_length(), PHASE_UNIT.bit_length()) + 2 * top.bit_length() + 24
    logs_pair: List[List[int]] = []
    roots_pair: List[List[Any]] = []
    for rmode in (gy.RoundDown, gy.RoundUp):
        with gy.context(gy.get_context(), precision=prec, round=rmode):
            mark_logs = {f: 2 * gy.atanh(gy.mpfr(f - 1) / (f + 1)) for f in set(marks)}
            ll = [0] * (top + 1)
            rr: List[Any] = [gy.mpfr(0)] * (top + 1)
            for n in range(1, top + 1):
                f = marks[n]
                val = mark_logs[f] + 2 * gy.atanh(gy.mpfr(n - f) / (n + f))
                ll[n] = int(gy.floor(val * LOG_UNIT) if rmode == gy.RoundDown else gy.ceil(val * LOG_UNIT))
                rr[n] = gy.sqrt(n)
            logs_pair.append(ll)
            roots_pair.append(rr)

    lo_log, hi_log = logs_pair
    assert all(a <= b for a, b in zip(lo_log, hi_log)) and lo_log[2] > 0

    w_pair: List[List[int]] = []
    for rmode, ls, rt in ((gy.RoundDown, lo_log, roots_pair[1]), (gy.RoundUp, hi_log, roots_pair[0])):
        with gy.context(gy.get_context(), precision=prec, round=rmode):
            vals = [0] * (top + 1)
            for n in range(1, top + 1):
                wt = (gy.mpfr(ls[n]) * (2 * PHASE_UNIT) / LOG_UNIT) / rt[n]
                vals[n] = int(gy.floor(wt) if rmode == gy.RoundDown else gy.ceil(wt))
            w_pair.append(vals)
    assert all(0 <= a <= b for a, b in zip(w_pair[0], w_pair[1]))
    return lo_log, hi_log, w_pair[0], marks, w_pair[1]


@lru_cache(maxsize=None)
def b7_integer_poly(segment: int) -> Tuple[int, ...]:
    """Exact polynomial for 7! B7(segment + v), 0 <= v <= 1, in ascending powers."""
    if segment < -4 or segment >= 4:
        return (0,) * 8
    return tuple(
        math.comb(7, i)
        * sum(
            neg_one_sign(j) * math.comb(8, j) * int_pow(segment + 4 - j, 7 - i)
            for j in range(segment + 5)
        )
        for i in range(8)
    )


@lru_cache(maxsize=None)
def b7_limb(segment: int, k: int, deriv: int) -> Tuple[int, ...]:
    t0 = b7_integer_poly(segment - k)
    t1 = b7_integer_poly(segment + k)
    return tuple(
        (t0[i + deriv] + t1[i + deriv]) * math.prod(range(i + 1, i + deriv + 1))
        if i + deriv <= 7
        else 0
        for i in range(8)
    )


def kernel_coeff(h: Any, basis: str, k: int, segment: int) -> Tuple[Any, ...]:
    """Exact U_k polynomial on x/h = segment + v, 0 <= v <= 1, matching Run 34 Basis A & B."""
    a0 = b7_limb(segment, k, 0)
    fac7 = math.factorial(7)
    if basis == "B":
        return tuple(h * v / fac7 for v in a0)
    d2 = b7_limb(segment, k, 2)
    d4 = b7_limb(segment, k, 4)
    h3 = h * h * h
    return tuple((v4 / h3 - v2 / (2 * h) + h * v0 / 16) / fac7 for v0, v2, v4 in zip(a0, d2, d4))


@lru_cache(maxsize=None)
def limb_sizes(deriv: int, columns: int = 8) -> Tuple[Fraction, Fraction]:
    terms = [b7_limb(m, k, deriv) for m in range(2 * columns + 2) for k in range(2 * columns - 1)]
    z = math.factorial(7)
    return (
        Fraction(max(sum(abs(c) for c in t) for t in terms), z),
        Fraction(max(sum(i * abs(c) for i, c in enumerate(t)) for t in terms), z),
    )


@lru_cache(maxsize=1)
def _iv_ctx() -> MPIntervalContext:
    ctx = MPIntervalContext()
    ctx.dps = 50
    return ctx


@lru_cache(maxsize=4)
def _arch_quad_env(panels: int = 6) -> Tuple[MPIntervalContext, List[Tuple[Any, List[Any]]], Any]:
    iv = _iv_ctx()
    degree = 24
    weights: List[Fraction] = []
    for i in range(degree + 1):
        coeff = [1]
        denom = 1
        for j in range(degree + 1):
            if i == j:
                continue
            coeff = (
                [-j * coeff[0]]
                + [coeff[idx - 1] - j * coeff[idx] for idx in range(1, len(coeff))]
                + [coeff[-1]]
            )
            denom *= i - j
        tot = Fraction(0)
        term = 1
        for k_idx, c_val in enumerate(coeff):
            tot += Fraction(term * c_val, (k_idx + 1) * denom)
            term *= degree
        weights.append(tot)
    assert sum(weights) == 1
    full = [Fraction(0)] * (panels * degree + 1)
    for pnl in range(panels):
        for j, w in enumerate(weights):
            full[pnl * degree + j] += w / panels
    nodes: List[Tuple[Any, List[Any]]] = []
    for i, w in enumerate(full):
        v = iv.mpf(i) / (panels * degree)
        term = iv.mpf(w.numerator) / w.denominator
        pows = [term]
        for _ in range(7):
            pows.append(pows[-1] * v)
        nodes.append((v, pows))
    rho = Fraction(1, 12)
    err_rat = (1 + sum(abs(w) for w in weights)) * frac_pow(rho, degree + 1) / (1 - rho)
    return iv, nodes, iv.mpf(err_rat.numerator) / err_rat.denominator


@lru_cache(maxsize=16)
def _arch_moments(X: int) -> Tuple[Any, ...]:
    iv = _iv_ctx()
    h = iv.log(X) / 18
    subdiv = int(h.b) + 1
    radius = h / subdiv
    assert radius.b <= 1
    panels = 6 * subdiv
    iv, nodes, qerr = _arch_quad_env(panels)
    zero = iv.mpf(0)
    moments = []
    for seg in range(18):
        arch_m = [zero] * 8
        pole_m = [zero] * 8
        for i, (v, pows) in enumerate(nodes):
            x = h * (seg + v)
            q = iv.exp(-x / 2)
            if seg == 0 and i == 0:
                kern = iv.mpf(1)
            else:
                q4 = q * q * q * q
                kern = 2 * q / (1 - q4)
                if seg == 0:
                    kern = kern * x
            pkern = 2 * (q + 1 / q)
            for j, w in enumerate(pows):
                arch_m[j] = arch_m[j] + kern * w
                pole_m[j] = pole_m[j] + pkern * w
        moments.append(([h * t for t in arch_m], [h * t for t in pole_m]))

    sqX = X * X
    tail_ratio = iv.mpf(1) / sqX
    tail_terms = 0
    denom_cur = 1
    while denom_cur < (1 << 150):
        denom_cur *= sqX
        tail_terms += 1
    term = iv.mpf(1)
    series = zero
    for n_idx in range(tail_terms):
        series = series + term / (4 * n_idx + 1)
        term = term * tail_ratio
    tail = (4 / iv.sqrt(X)) * (
        series + iv.mpf([0, 1]) * term / ((4 * tail_terms + 1) * (1 - tail_ratio))
    )
    arch_dc = -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi) + tail
    arch_bound = 2 / (1 - iv.exp(-radius / 6))
    pole_bound = 4 * iv.exp((18 * h + radius) / 2)
    return iv, h, moments, qerr * h, arch_dc, arch_bound, pole_bound


def iv_to_ball_entry(val: Any) -> Tuple[Fraction, Fraction]:
    """Convert MPIntervalContext interval to exact Fraction (center, outward_radius)."""
    lo_int = int(mp.floor(val.a * FORM_UNIT))
    hi_int = int(mp.ceil(val.b * FORM_UNIT))
    mid_num = lo_int + hi_int
    rad_num = hi_int - lo_int
    return Fraction(mid_num, 2 * FORM_UNIT), Fraction(rad_num, 2 * FORM_UNIT)


class ShiftBall:
    """15 even shift coordinates with exact Fraction centers and outward Fraction radii."""

    __slots__ = ("values", "errors")

    def __init__(self, values: Sequence[Fraction], errors: Sequence[Fraction]) -> None:
        assert len(values) == 15 and len(errors) == 15
        self.values: Tuple[Fraction, ...] = tuple(values)
        self.errors: Tuple[Fraction, ...] = tuple(errors)

    def __add__(self, other: "ShiftBall") -> "ShiftBall":
        return ShiftBall(
            [a + b for a, b in zip(self.values, other.values)],
            [ea + eb for ea, eb in zip(self.errors, other.errors)],
        )

    def __sub__(self, other: "ShiftBall") -> "ShiftBall":
        return ShiftBall(
            [a - b for a, b in zip(self.values, other.values)],
            [ea + eb for ea, eb in zip(self.errors, other.errors)],
        )

    def scale(self, factor: Fraction) -> "ShiftBall":
        af = abs(factor)
        return ShiftBall([factor * a for a in self.values], [af * e for e in self.errors])


class SymMatrixBall:
    """Exact symmetric m x m matrix ball (Fraction centers + nonneg Fraction entry errors)."""

    __slots__ = ("m", "mid", "err")

    def __init__(self, mid: List[List[Fraction]], err: List[List[Fraction]]) -> None:
        m = len(mid)
        self.m = m
        self.mid = mid
        self.err = err

    @staticmethod
    def from_shift_ball(sb: ShiftBall, m: int) -> "SymMatrixBall":
        mid = [
            [sb.values[abs(i - j)] + sb.values[i + j] for j in range(m)]
            for i in range(m)
        ]
        err = [
            [sb.errors[abs(i - j)] + sb.errors[i + j] for j in range(m)]
            for i in range(m)
        ]
        return SymMatrixBall(mid, err)

    def submatrix(self, m: int) -> "SymMatrixBall":
        return SymMatrixBall(
            [row[:m] for row in self.mid[:m]],
            [row[:m] for row in self.err[:m]],
        )

    def __add__(self, other: "SymMatrixBall") -> "SymMatrixBall":
        m = self.m
        return SymMatrixBall(
            [[self.mid[i][j] + other.mid[i][j] for j in range(m)] for i in range(m)],
            [[self.err[i][j] + other.err[i][j] for j in range(m)] for i in range(m)],
        )

    def __sub__(self, other: "SymMatrixBall") -> "SymMatrixBall":
        m = self.m
        return SymMatrixBall(
            [[self.mid[i][j] - other.mid[i][j] for j in range(m)] for i in range(m)],
            [[self.err[i][j] + other.err[i][j] for j in range(m)] for i in range(m)],
        )

    def scale(self, factor: Fraction) -> "SymMatrixBall":
        m = self.m
        af = abs(factor)
        return SymMatrixBall(
            [[factor * self.mid[i][j] for j in range(m)] for i in range(m)],
            [[af * self.err[i][j] for j in range(m)] for i in range(m)],
        )

    def to_float_np(self) -> np.ndarray:
        return np.array([[float(v) for v in row] for row in self.mid], dtype=np.float64)

    def congruence(self, T_mat: List[List[Fraction]]) -> "SymMatrixBall":
        """Exact T * M * T^T propagating entrywise outward error bounds."""
        r = len(T_mat)
        c = self.m
        mid_out = [[Fraction(0)] * r for _ in range(r)]
        err_out = [[Fraction(0)] * r for _ in range(r)]
        # Precompute M * T^T
        mt_mid = [
            [sum(self.mid[a][b] * T_mat[j][b] for b in range(c)) for j in range(r)]
            for a in range(c)
        ]
        mt_err = [
            [sum(self.err[a][b] * abs(T_mat[j][b]) for b in range(c)) for j in range(r)]
            for a in range(c)
        ]
        for i in range(r):
            for j in range(i + 1):
                mv = sum(T_mat[i][a] * mt_mid[a][j] for a in range(c))
                ev = sum(abs(T_mat[i][a]) * mt_err[a][j] for a in range(c))
                mid_out[i][j] = mid_out[j][i] = mv
                err_out[i][j] = err_out[j][i] = ev
        return SymMatrixBall(mid_out, err_out)


@lru_cache(maxsize=32)
def compute_arch_pole_gram(X: int, basis: str) -> Dict[str, Any]:
    """Certified outward archimedean, paired-pole, and G(0) ShiftBalls at h = ln(X)/18."""
    iv, width, moments, unit_err, arch_dc, arch_bound, pole_bound = _arch_moments(X)
    zero = iv.mpf(0)
    symm = iv.mpf([-1, 1])
    q = iv.exp(width / 4)
    transform = mp_pow_int((q - 1 / q) / (width / 2), 8)

    arch_vals: List[Fraction] = []
    arch_errs: List[Fraction] = []
    pole_vals: List[Fraction] = []
    pole_errs: List[Fraction] = []
    gram_vals: List[Fraction] = []
    gram_errs: List[Fraction] = []
    pole_matches = True

    for k in range(15):
        v0 = kernel_coeff(width, basis, k, 0)[0]
        A_iv = arch_dc * v0
        P_iv = zero
        AE = zero
        PE = zero
        for j, (ma, mp_m) in enumerate(moments):
            tape = kernel_coeff(width, basis, k, j)
            scale = sum((abs(c) * (1 << i) for i, c in enumerate(tape)), zero)
            P_iv = P_iv + sum((c * b for c, b in zip(tape, mp_m)), zero)
            PE = PE + unit_err * pole_bound * scale
            if j > 0:
                A_iv = A_iv + v0 * ma[0] - sum((c * b for c, b in zip(tape, ma)), zero)
                AE = AE + unit_err * arch_bound * (abs(v0) + scale)
            else:
                poly = [-c / width for c in tape[1:]]
                A_iv = A_iv + sum((c * b for c, b in zip(poly, ma)), zero)
                AE = AE + unit_err * 4 * sum((abs(c) * (1 << i) for i, c in enumerate(poly)), zero)
        A_iv = A_iv + symm * AE
        if basis == "A":
            closed_pole = zero
        else:
            ek = iv.exp(k * width / 2)
            closed_pole = 2 * width * width * (ek + 1 / ek) * transform
        pdiff = P_iv + symm * PE - closed_pole
        if not (pdiff.a <= 0 and pdiff.b >= 0):
            pole_matches = False

        am, ae = iv_to_ball_entry(A_iv)
        pm, pe = iv_to_ball_entry(closed_pole)
        gm, ge = iv_to_ball_entry(v0)
        arch_vals.append(am)
        arch_errs.append(ae)
        pole_vals.append(pm)
        pole_errs.append(pe)
        gram_vals.append(gm)
        gram_errs.append(ge)

    assert pole_matches
    return {
        "arch": ShiftBall(arch_vals, arch_errs),
        "pole": ShiftBall(pole_vals, pole_errs),
        "gram": ShiftBall(gram_vals, gram_errs),
        "pole_quadrature_verified": pole_matches,
    }


def _b3_and_d2_iv(t: Any, iv: MPIntervalContext) -> Tuple[Any, Any]:
    """Exact cardinal cubic B-spline B_3(t) and second derivative B_3''(t) on MPIntervalContext."""
    a = abs(t)
    zero = iv.mpf(0)
    if a.a >= 2:
        return zero, zero
    if a.b <= 1:
        val = (4 - 6 * a * a + 3 * a * a * a) / 6
        d2 = -2 + 3 * a
        return val, d2
    if a.a >= 1 and a.b <= 2:
        u = 2 - a
        return (u * u * u) / 6, u
    # Straddling knot 1 or 2 (rare boundary enclosure): take convex hull over endpoints
    pts = [a.a, a.b]
    if a.a < 1 < a.b:
        pts.append(iv.mpf(1).a)
    if a.a < 2 < a.b:
        pts.append(iv.mpf(2).a)
    b_lo, b_hi = iv.mpf(1), iv.mpf(0)
    d_lo, d_hi = iv.mpf(2), iv.mpf(-2)
    for pt in pts:
        p = iv.mpf(pt)
        if pt >= 2:
            bv, dv = zero, zero
        elif pt <= 1:
            bv = (4 - 6 * p * p + 3 * p * p * p) / 6
            dv = -2 + 3 * p
        else:
            u = 2 - p
            bv, dv = (u * u * u) / 6, u
        if bv.a < b_lo.a:
            b_lo = iv.mpf(bv.a)
        if bv.b > b_hi.b:
            b_hi = iv.mpf(bv.b)
        if dv.a < d_lo.a:
            d_lo = iv.mpf(dv.a)
        if dv.b > d_hi.b:
            d_hi = iv.mpf(dv.b)
    return iv.mpf([b_lo.a, b_hi.b]), iv.mpf([d_lo.a, d_hi.b])


def compute_ps_sq_gamma_theta_gram(X: int, basis: str, carrier: Dict[str, Any]) -> Tuple[SymMatrixBall, int]:
    """
    Construct the exact guaranteed-PSD PS_SQ signed square-dilation Jacobi Gram Gamma_theta^{SQ}:
      Gamma_theta^{SQ}(g) = sum_{m=2}^{isqrt(X)} (2 Lambda(m) / m) * exp(-pi (ln m / (9h))^2) * g(ln m)^2
    where Lambda(m) is verified against 24-M1.signed_square_dilation_replay_identity (Möbius replay!).
    """
    iv = _iv_ctx()
    h = iv.log(X) / 18
    nine_h = 9 * h
    r_max = math.isqrt(X)
    base_p = carrier["base_p"]
    mu_root = carrier["mu_root"]

    # Verify 24-M1.signed_square_dilation_replay_identity on m = 1..r_max
    # sum_{d|m} mu(d) * sum_{u|(m/d)} Lambda(u) == Lambda(m)
    mobius_replays = 0
    lam_val: Dict[int, Any] = {1: iv.mpf(0)}
    p_logs: Dict[int, Any] = {}
    for m in range(2, r_max + 1):
        p = int(base_p[m])
        if p > 0:
            if p not in p_logs:
                p_logs[p] = iv.log(p)
            lam_val[m] = p_logs[p]
        else:
            lam_val[m] = iv.mpf(0)

    # Check exact Möbius replay identity on a comprehensive subset (all m <= min(r_max, 64) + r_max)
    check_ms = list(range(1, min(r_max, 64) + 1))
    if r_max > 64:
        check_ms.append(r_max)
    for m in check_ms:
        divs_m = [d for d in range(1, m + 1) if b_pulse_z(m, d)]
        lhs = iv.mpf(0)
        for d in divs_m:
            md = int(mu_root[d])
            if md == 0:
                continue
            q = m // d
            inner = iv.mpf(0)
            for u in range(1, q + 1):
                if b_pulse_z(q, u):
                    inner = inner + lam_val[u]
            lhs = lhs + md * inner
        diff = lhs - lam_val[m]
        assert diff.a <= 0 <= diff.b
        mobius_replays += 1

    zero = iv.mpf(0)
    mat_iv = [[zero for _ in range(8)] for _ in range(8)]
    h_sq = h * h

    for m in range(2, r_max + 1):
        p = int(base_p[m])
        if p == 0:
            continue
        xm = iv.log(m)
        ratio = xm / nine_h
        w_m = (2 * p_logs[p] / m) * iv.exp(-iv.pi * ratio * ratio)
        t_pos = xm / h
        phi_vals: List[Any] = []
        for j in range(8):
            b_m, d2_m = _b3_and_d2_iv(t_pos - j, iv)
            b_p, d2_p = _b3_and_d2_iv(t_pos + j, iv)
            if basis == "B":
                phi_vals.append(b_m + b_p)
            else:
                phi_vals.append((d2_m + d2_p) / h_sq - (b_m + b_p) / 4)
        for i in range(8):
            wi = w_m * phi_vals[i]
            for j in range(i + 1):
                val_ij = wi * phi_vals[j]
                mat_iv[i][j] = mat_iv[i][j] + val_ij
                if i != j:
                    mat_iv[j][i] = mat_iv[i][j]

    mid = [[Fraction(0)] * 8 for _ in range(8)]
    err = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i + 1):
            cm, ce = iv_to_ball_entry(mat_iv[i][j])
            mid[i][j] = mid[j][i] = cm
            err[i][j] = err[j][i] = ce
    return SymMatrixBall(mid, err), mobius_replays


# ---------------------------------------------------------------------------
# Section 3: Exact Local Moments, Prime/Tile/Stratum Measures & Bareiss Certifier
# ---------------------------------------------------------------------------


def build_local_moments(
    X: int,
    logdata: Tuple[List[int], List[int], List[int], List[int], List[int]],
    columns: int = 8,
) -> Tuple[Fraction, np.ndarray, np.ndarray, Dict[str, Any]]:
    """Exact limb-split fixed-point moments matching Run 34 for X up to 131072."""
    lo_log, hi_log, wt_lo, marks, wt_hi = logdata
    denom = lo_log[X] + hi_log[X]
    seg_count = 2 * (columns + 1)
    h_frac = Fraction(denom, 2 * seg_count * LOG_UNIT)
    limb_bits = LIMB_UNIT.bit_length() - 1
    max_wt = max(wt_hi[2 : X + 1])
    limb_count = max(1, (max_wt.bit_length() + limb_bits - 1) // limb_bits)
    moment_count = 8
    table = np.empty((X - 1, moment_count * limb_count), dtype=np.int64)
    segments = np.empty(X - 1, dtype=np.int32)
    mask_limb = LIMB_UNIT - 1

    for row, n in enumerate(range(2, X + 1)):
        numer = seg_count * (lo_log[n] + hi_log[n])
        s = min(seg_count - 1, numer // denom)
        if (s and seg_count * lo_log[n] < s * hi_log[X]) or (
            s < seg_count - 1 and seg_count * hi_log[n] >= (s + 1) * lo_log[X]
        ):
            raw = int_pow(n, seg_count)
            while s and raw < int_pow(X, s):
                s -= 1
            while s < seg_count - 1 and raw >= int_pow(X, s + 1):
                s += 1
        v = max(0, min(PHASE_UNIT, ((numer - s * denom) * PHASE_UNIT) // denom))
        segments[row] = s
        term = wt_lo[n]
        pos = 0
        for _ in range(moment_count):
            z = term
            for _j in range(limb_count):
                table[row, pos] = z & mask_limb
                z >>= limb_bits
                pos += 1
            term = (term * v) // PHASE_UNIT

    edges = np.searchsorted(segments, np.arange(seg_count + 1))
    meta = {
        "lnX_outward_ticks": [lo_log[X], hi_log[X]],
        "log_unit": LOG_UNIT,
        "max_log_width_ticks": max(hi_log[n] - lo_log[n] for n in range(2, X + 1)),
        "max_weight_width_ticks": max(wt_hi[n] - wt_lo[n] for n in range(2, X + 1)),
        "max_weight_upper_ticks": max_wt,
        "segments": seg_count,
        "moment_count": moment_count,
        "limb_count": limb_count,
        "factorial_mark": marks[X],
    }
    return h_frac, table, edges, meta


def evaluate_channel_measures(
    h_frac: Fraction,
    basis: str,
    table: np.ndarray,
    edges: np.ndarray,
    meta: Dict[str, Any],
    channels: Dict[str, Tuple[np.ndarray, int]],
) -> Dict[str, ShiftBall]:
    """Evaluate exact ShiftBalls for all integer-numerator channels in one batched pass."""
    names = list(channels.keys())
    mats_list = [channels[nm][0] for nm in names]
    dens = [channels[nm][1] for nm in names]
    n_ch = len(names)
    moment_count = meta["moment_count"]
    limb_count = meta["limb_count"]
    seg_count = meta["segments"]
    shift_count = seg_count - 3

    mats = np.stack(mats_list)
    max_mask = max(abs(int(mats.min())), abs(int(mats.max())))
    block = int(np.iinfo(np.int64).max) // (max(1, max_mask) * (LIMB_UNIT - 1))
    mats_exec = mats.astype(np.int64 if block > 0 else object, copy=False)

    nums = np.zeros((n_ch, seg_count, moment_count), dtype=object)
    for j in range(seg_count):
        a = int(edges[j])
        b = int(edges[j + 1])
        if a == b:
            continue
        packed = np.zeros((n_ch, table.shape[1]), dtype=object)
        step = min(b - a, block) if block > 0 else b - a
        for first in range(a, b, step):
            last = min(first + step, b)
            packed += (mats_exec[:, first:last] @ table[first:last]).astype(object)
        packed = packed.reshape(n_ch, moment_count, limb_count)
        for d_idx in reversed(range(limb_count)):
            nums[:, j, :] = nums[:, j, :] * LIMB_UNIT + packed[:, :, d_idx].astype(object)
    mom_mat = nums.reshape(n_ch, seg_count * moment_count)

    tape = np.empty((seg_count * moment_count, shift_count), dtype=object)
    envelope = Fraction(0)
    for s in range(seg_count):
        for k in range(shift_count):
            cs = kernel_coeff(h_frac, basis, k, s)
            envelope = max(envelope, sum(abs(c) for c in cs))
            for j_idx, c_val in enumerate(cs):
                tape[moment_count * s + j_idx, k] = math.floor(c_val * COEFF_UNIT)
    raw = mom_mat @ tape

    # Outward per-address error enclosure
    lo_t, hi_t = meta["lnX_outward_ticks"]
    h_lo = Fraction(lo_t, LOG_UNIT * seg_count)
    h_err = Fraction(hi_t - lo_t, 2 * LOG_UNIT * seg_count)
    wt_u = Fraction(meta["max_weight_upper_ticks"], PHASE_UNIT)
    wt_err = Fraction(meta["max_weight_width_ticks"], PHASE_UNIT)
    phase_err = Fraction(seg_count * (meta["max_log_width_ticks"] + hi_t - lo_t), 2 * lo_t) + Fraction(
        1, PHASE_UNIT
    )
    mom_err = wt_err + (moment_count - 1) * (wt_u * phase_err + Fraction(1, PHASE_UNIT))
    cols = seg_count // 2 - 1
    var_h = limb_sizes(0, cols)[0]
    if basis == "A":
        h2 = h_lo * h_lo
        var_h = var_h / 16 + limb_sizes(2, cols)[0] / (2 * h2) + 3 * limb_sizes(4, cols)[0] / (h2 * h2)
    unit_err = envelope * mom_err + wt_u * moment_count / COEFF_UNIT + wt_u * h_err * var_h

    denom_full = COEFF_UNIT * PHASE_UNIT
    out: Dict[str, ShiftBall] = {}
    for idx, nm in enumerate(names):
        arr = mats_list[idx]
        den = dens[idx]
        if arr.dtype == object:
            l1_num = sum(abs(int(v)) for v in arr)
        else:
            l1_num = int(np.abs(arr).sum())
        mass = Fraction(l1_num, den)
        centers = [Fraction(int(v), denom_full * den) for v in raw[idx]]
        err_val = mass * unit_err
        out[nm] = ShiftBall(centers, [err_val] * shift_count)
    return out


# ---------------------------------------------------------------------------
# Section 4: Exact Fraction-Free Bareiss PD & Generalized Spectral Certifier
# ---------------------------------------------------------------------------


def bareiss_pd_int(mat: List[List[int]]) -> bool:
    """Exact fraction-free Bareiss leading-principal-minor strict positive-definiteness test."""
    n = len(mat)
    a = [row[:] for row in mat]
    prev = 1
    for k in range(n):
        piv = a[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
        prev = piv
    return True


def _matball_to_int_enclosure(
    mb: SymMatrixBall, scale_unit: int = FORM_UNIT
) -> Tuple[List[List[int]], List[int], int]:
    """Scale SymMatrixBall into exact integer center matrix + Gershgorin diagonal error vector."""
    m = mb.m
    # Choose power-of-two scaling large enough to resolve tiny entries cleanly
    max_mag = max(abs(mb.mid[i][j]) + mb.err[i][j] for i in range(m) for j in range(m))
    unit = scale_unit
    while max_mag > 0 and max_mag * unit < (1 << 64):
        unit <<= 32
    at = [[0] * m for _ in range(m)]
    diag = [0] * m
    for i in range(m):
        row_err = 0
        for j in range(m):
            v = mb.mid[i][j] * unit
            iv = int(round(v.numerator / v.denominator)) if v.denominator != 1 else v.numerator
            rem_err = abs(v - iv) + mb.err[i][j] * unit
            ei = (rem_err.numerator + rem_err.denominator - 1) // rem_err.denominator
            at[i][j] = iv
            row_err += ei
        diag[i] = row_err
    return at, diag, unit


def certify_pd(mb: SymMatrixBall, bareiss_counter: List[int]) -> bool:
    """Certify strict positive definiteness of every matrix inside SymMatrixBall."""
    at, diag, _ = _matball_to_int_enclosure(mb)
    m = mb.m
    lo = [[at[i][j] - (diag[i] if i == j else 0) for j in range(m)] for i in range(m)]
    bareiss_counter[0] += 1
    return bareiss_pd_int(lo)


def mp_symmetric_eigs_mpf(A_mid: List[List[Fraction]], B_mid: Optional[List[List[Fraction]]] = None) -> List[Any]:
    """High-precision mpmath (dps=50) generalized eigenvalues (exact mp.mpf values)."""
    with mp.workdps(50):
        m = len(A_mid)
        Am = mp.matrix([[mp.mpf(v.numerator) / v.denominator for v in row] for row in A_mid])
        if B_mid is None:
            eigs = mp.eigsy(Am, eigvals_only=True)
            return sorted(mp.mpf(ev) for ev in eigs)
        Bm = mp.matrix([[mp.mpf(v.numerator) / v.denominator for v in row] for row in B_mid])
        L = mp.cholesky(Bm)
        Linv = _mp_lower_tri_inv(L)
        C = Linv * Am * Linv.T
        for i in range(m):
            for j in range(i + 1, m):
                avg = (C[i, j] + C[j, i]) / 2
                C[i, j] = avg
                C[j, i] = avg
        eigs = mp.eigsy(C, eigvals_only=True)
        return sorted(mp.mpf(ev) for ev in eigs)


def mp_symmetric_eigs(A_mid: List[List[Fraction]], B_mid: Optional[List[List[Fraction]]] = None) -> List[float]:
    return [float(ev) for ev in mp_symmetric_eigs_mpf(A_mid, B_mid)]


def _mp_lower_tri_inv(L: Any) -> Any:
    """Pure forward-substitution inverse of lower-triangular mpmath matrix (ZERO `**`!)."""
    m = L.rows
    inv = mp.zeros(m, m)
    for j in range(m):
        inv[j, j] = 1 / L[j, j]
        for i in range(j + 1, m):
            s = mp.mpf(0)
            for k in range(j, i):
                s += L[i, k] * inv[k, j]
            inv[i, j] = -s / L[i, i]
    return inv


def mp_condition_number_spd_or_sym(mb: SymMatrixBall) -> Dict[str, Any]:
    """High-precision (dps=50) Euclidean sigma_max, sigma_min, and kappa_2 = sigma_max / sigma_min."""
    with mp.workdps(50):
        m = mb.m
        Am = mp.matrix([[mp.mpf(v.numerator) / v.denominator for v in row] for row in mb.mid])
        eigs = sorted([mp.mpf(ev) for ev in mp.eigsy(Am, eigvals_only=True)])
        abs_eigs = sorted([abs(ev) for ev in eigs])
        smin = abs_eigs[0]
        smax = abs_eigs[-1]
        kappa = smax / smin if smin > 0 else mp.inf
        return {
            "lambda_min": float(eigs[0]),
            "lambda_max": float(eigs[-1]),
            "sigma_min": float(smin),
            "sigma_max": float(smax),
            "kappa_2": float(kappa),
            "kappa_2_str": mp.nstr(kappa, 15),
        }


def certify_generalized_spectrum(
    A: SymMatrixBall,
    B: SymMatrixBall,
    bareiss_counter: List[int],
    refine_near_zero: bool = True,
) -> Dict[str, Any]:
    """
    Certify exact rational interval enclosures for lambda_min and lambda_max of B^{-1/2} A B^{-1/2}
    via fraction-free integer Bareiss tests on B > 0 and A - t B.
    """
    m = A.m
    # Use a single common power-of-two integer unit for both A and B
    max_a = max(abs(A.mid[i][j]) + A.err[i][j] for i in range(m) for j in range(m))
    max_b = max(abs(B.mid[i][j]) + B.err[i][j] for i in range(m) for j in range(m))
    ref_mag = min(x for x in (max_a, max_b) if x > 0) if (max_a > 0 or max_b > 0) else Fraction(1)
    unit = FORM_UNIT
    while ref_mag * unit < (1 << 64):
        unit <<= 32

    a_int, a_diag, _ = _matball_to_int_enclosure(A, unit)
    b_int, b_diag, _ = _matball_to_int_enclosure(B, unit)

    b_lo = [[b_int[i][j] - (b_diag[i] if i == j else 0) for j in range(m)] for i in range(m)]
    bareiss_counter[0] += 1
    if not bareiss_pd_int(b_lo):
        return {
            "metric_PD_certified": False,
            "min_interval": None,
            "max_interval": None,
            "norm_interval": None,
            "one_minus_rho_interval": None,
        }

    def check_lower(num: int, den: int) -> bool:
        """True certifies lambda_min(A, B) > num / den."""
        anum = abs(num)
        mat = [
            [
                den * a_int[i][j] - num * b_int[i][j] - (den * a_diag[i] + anum * b_diag[i] if i == j else 0)
                for j in range(m)
            ]
            for i in range(m)
        ]
        bareiss_counter[0] += 1
        return bareiss_pd_int(mat)

    def check_upper_not_pd(num: int, den: int) -> bool:
        """True certifies lambda_min(A, B) <= num / den (upper enclosure fails PD)."""
        anum = abs(num)
        mat = [
            [
                den * a_int[i][j] - num * b_int[i][j] + (den * a_diag[i] + anum * b_diag[i] if i == j else 0)
                for j in range(m)
            ]
            for i in range(m)
        ]
        bareiss_counter[0] += 1
        return not bareiss_pd_int(mat)

    def check_max_upper(num: int, den: int) -> bool:
        """True certifies lambda_max(A, B) < num / den (i.e. num*B - den*A > 0)."""
        anum = abs(num)
        mat = [
            [
                num * b_int[i][j] - den * a_int[i][j] - (den * a_diag[i] + anum * b_diag[i] if i == j else 0)
                for j in range(m)
            ]
            for i in range(m)
        ]
        bareiss_counter[0] += 1
        return bareiss_pd_int(mat)

    def check_max_lower(num: int, den: int) -> bool:
        """True certifies lambda_max(A, B) >= num / den."""
        anum = abs(num)
        mat = [
            [
                num * b_int[i][j] - den * a_int[i][j] + (den * a_diag[i] + anum * b_diag[i] if i == j else 0)
                for j in range(m)
            ]
            for i in range(m)
        ]
        bareiss_counter[0] += 1
        return not bareiss_pd_int(mat)

    eigs_mp = mp_symmetric_eigs_mpf(A.mid, B.mid)
    lmin_mp = eigs_mp[0]
    lmax_mp = eigs_mp[-1]

    def bracket_min(est_mp: Any, scale: int) -> Tuple[int, int]:
        with mp.workdps(50):
            t0 = int(mp.floor(est_mp * scale))
        step = 1
        lo = t0
        while not check_lower(lo, scale):
            lo -= step
            step <<= 1
        hi = t0 + 1
        step = 1
        while not check_upper_not_pd(hi, scale):
            hi += step
            step <<= 1
        # Binary search to tight 1-tick interval
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if check_lower(mid, scale):
                lo = mid
            elif check_upper_not_pd(mid, scale):
                hi = mid
            else:
                break
        return lo, hi

    def bracket_max(est_mp: Any, scale: int) -> Tuple[int, int]:
        with mp.workdps(50):
            t0 = int(mp.ceil(est_mp * scale))
        step = 1
        hi = t0
        while not check_max_upper(hi, scale):
            hi += step
            step <<= 1
        lo = t0 - 1
        step = 1
        while not check_max_lower(lo, scale):
            lo -= step
            step <<= 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if check_max_upper(mid, scale):
                hi = mid
            elif check_max_lower(mid, scale):
                lo = mid
            else:
                break
        return lo, hi

    min_lo, min_hi = bracket_min(lmin_mp, EIG_SCALE)
    max_lo, max_hi = bracket_max(lmax_mp, EIG_SCALE)

    # Refined positive certification when 0 lies inside [min_lo, min_hi] or near -1
    strictly_gt_zero_certified = min_lo > 0
    strictly_gt_neg_one_certified = min_lo > -EIG_SCALE
    refined_min_ticks: Optional[Dict[str, Any]] = None
    if refine_near_zero and not strictly_gt_zero_certified and min_hi >= 0 and lmin_mp > 0:
        fine_scale = 1 << 60
        if check_lower(1, fine_scale):
            f_lo, f_hi = bracket_min(lmin_mp, fine_scale)
            strictly_gt_zero_certified = f_lo > 0
            refined_min_ticks = {
                "scale": str(fine_scale),
                "lo": str(f_lo),
                "hi": str(f_hi),
                "lo_float": float(Fraction(f_lo, fine_scale)),
                "hi_float": float(Fraction(f_hi, fine_scale)),
            }
    if refine_near_zero and not strictly_gt_neg_one_certified and min_hi >= -EIG_SCALE and lmin_mp > -1:
        fine_scale = 1 << 60
        if check_lower(-fine_scale + 1, fine_scale):
            f_lo, f_hi = bracket_min(lmin_mp, fine_scale)
            strictly_gt_neg_one_certified = f_lo > -fine_scale
            refined_min_ticks = {
                "scale": str(fine_scale),
                "lo": str(f_lo),
                "hi": str(f_hi),
                "margin_above_neg1_lo": float(Fraction(f_lo + fine_scale, fine_scale)),
                "margin_above_neg1_hi": float(Fraction(f_hi + fine_scale, fine_scale)),
            }

    # Spectral radius rho = max(|lambda_min|, |lambda_max|)
    abs_min_lo = 0 if min_lo <= 0 <= min_hi else min(abs(min_lo), abs(min_hi))
    abs_min_hi = max(abs(min_lo), abs(min_hi))
    abs_max_lo = 0 if max_lo <= 0 <= max_hi else min(abs(max_lo), abs(max_hi))
    abs_max_hi = max(abs(max_lo), abs(max_hi))
    rho_lo = max(abs_min_lo, abs_max_lo)
    rho_hi = max(abs_min_hi, abs_max_hi)

    # Certified two-sided contraction: -1 < lambda_min AND lambda_max < +1 (using refined Bareiss when near -1)
    two_sided_cert = strictly_gt_neg_one_certified and (max_hi < EIG_SCALE)
    if refined_min_ticks is not None and "margin_above_neg1_lo" in refined_min_ticks:
        lo_from_min = refined_min_ticks["margin_above_neg1_lo"]
    else:
        lo_from_min = (EIG_SCALE + min_lo) / EIG_SCALE
    lo_from_max = (EIG_SCALE - max_hi) / EIG_SCALE
    one_minus_rho_cert_lo = min(lo_from_min, lo_from_max)

    return {
        "metric_PD_certified": True,
        "scale": EIG_SCALE,
        "min_ticks": [min_lo, min_hi],
        "max_ticks": [max_lo, max_hi],
        "min_float_bounds": [min_lo / EIG_SCALE, min_hi / EIG_SCALE],
        "max_float_bounds": [max_lo / EIG_SCALE, max_hi / EIG_SCALE],
        "rho_ticks": [rho_lo, rho_hi],
        "one_minus_rho_ticks": [EIG_SCALE - rho_hi, EIG_SCALE - rho_lo],
        "one_minus_rho_float_bounds": [(EIG_SCALE - rho_hi) / EIG_SCALE, (EIG_SCALE - rho_lo) / EIG_SCALE],
        "one_minus_rho_certified_lo": one_minus_rho_cert_lo,
        "strictly_gt_zero_certified": strictly_gt_zero_certified,
        "strictly_gt_neg_one_certified": strictly_gt_neg_one_certified,
        "two_sided_contraction_certified": two_sided_cert,
        "refined_min_ticks": refined_min_ticks,
    }


def exact_rat_matrix_inv(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    """Exact Gauss-Jordan inverse over Q (Fraction) verifying det != 0."""
    n = len(mat)
    aug = [
        [mat[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv_row = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv_row = r
                break
        if piv_row is None:
            raise ValueError("Matrix is singular")
        if piv_row != col:
            aug[col], aug[piv_row] = aug[piv_row], aug[col]
        piv = aug[col][col]
        aug[col] = [x / piv for x in aug[col]]
        for r in range(n):
            if r == col:
                continue
            fac = aug[r][col]
            if fac != 0:
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    inv = [row[n:] for row in aug]
    # Exact verification T * U == I
    for i in range(n):
        for j in range(n):
            dot = sum(mat[i][k] * inv[k][j] for k in range(n))
            assert dot == Fraction(1 if i == j else 0)
    return inv


# ---------------------------------------------------------------------------
# Section 5: Operator-Blind Factorial & K-orial Flog/kFlexp Coordinate Rulers
# ---------------------------------------------------------------------------


def _refined_cubic_row(ks: Tuple[int, ...]) -> Tuple[Fraction, ...]:
    a, b = ks[0], ks[-1]
    jumps = {n: Fraction(6 * (b - a), math.prod(t - n for t in ks if t != n)) for n in ks}
    co: Dict[int, Fraction] = {}
    for n in range(a, b + 1):
        co[n] = (
            jumps.get(n, Fraction(0))
            + 4 * co.get(n - 1, Fraction(0))
            - 6 * co.get(n - 2, Fraction(0))
            + 4 * co.get(n - 3, Fraction(0))
            - co.get(n - 4, Fraction(0))
        )
    assert all(co[n] == 0 for n in range(b - 3, b + 1))
    return tuple(co.get(j - 2, Fraction(0)) + (co.get(-j - 2, Fraction(0)) if j else Fraction(0)) for j in range(8))


def _frontier_order(slots: int) -> List[int]:
    ranks = [0] if slots == 1 else [0, slots - 1]
    spans: deque[Tuple[int, int]] = deque([(0, slots - 1)])
    while spans:
        left, right = spans.popleft()
        if right - left <= 1:
            continue
        mid = (left + right) // 2
        ranks.append(mid)
        spans.append((left, mid))
        spans.append((mid, right))
    return ranks


def _equator_knot_transform(primes: Sequence[int], anchor_val: int) -> Tuple[List[List[Fraction]], List[int]]:
    """Build exact 8x8 rational knot-refined ruler folded about anchor_val."""
    radii = sorted(
        ((2 * abs(p - anchor_val) * RASTER_UNIT + (p + anchor_val)) // (2 * (p + anchor_val)), 1)
        for p in primes
    )
    cum = list(accumulate(w for _, w in radii))

    def quant(a: int, b: int) -> int:
        return radii[bisect_left(cum, (a * cum[-1] + b - 1) // b)][0]

    cuts = [quant(i, 8) for i in range(1, 9)]
    visited = [0]
    for rank in _frontier_order(8)[1:]:
        target = quant(rank, 7)
        choices = [k for k in range(1, 8) if k not in visited]
        visited.append(min(choices, key=lambda k: (abs(k * RASTER_UNIT - 7 * target), k)))

    rows: List[List[Fraction]] = []
    for frontier in visited:
        right = frontier + 2
        if frontier == 0:
            ks = tuple(range(right - 4, right + 1))
        else:
            width = min(2 * frontier + 4, 7, 5 + 3 * cuts[frontier] // RASTER_UNIT)
            left = right - width
            q_tr = (cuts[1], cuts[3], cuts[5])

            def dist(triple: Tuple[int, int, int]) -> Tuple[int, Tuple[int, int, int]]:
                errs = [RASTER_UNIT * (v - left) - width * t for v, t in zip(triple, q_tr)]
                return (sum(e * e for e in errs), triple)

            middle = min(combinations(range(left + 1, right), 3), key=dist)
            ks = (left,) + middle + (right,)
        row = _refined_cubic_row(ks)
        assert row[frontier] > 0 and not any(row[frontier + 1 :])
        rows.append(list(row))
    return rows, visited


def _rat_inv_sqrt_approx(val: Fraction, bits: int = 24) -> Fraction:
    """Operator-blind positive rational approximation to 1/sqrt(val) via integer isqrt."""
    assert val > 0
    scale = 1 << bits
    num = val.denominator * scale * scale
    den = val.numerator
    # isqrt(num // den) / scale
    r = math.isqrt(max(1, num // den))
    return Fraction(max(1, r), scale)


def _rational_gram_schmidt_ruler(
    base_T: List[List[Fraction]],
    G_struct: SymMatrixBall,
) -> List[List[Fraction]]:
    """
    Purely structural (operator-blind!) exact rational Gram-Schmidt equilibration of base_T
    with respect to the equator Gram G(0) (which depends ONLY on h and basis A/B, ZERO primes!).
    """
    n = len(base_T)
    Gm = G_struct.mid

    def g_dot(u: List[Fraction], v: List[Fraction]) -> Fraction:
        total = Fraction(0)
        for a in range(n):
            ua = u[a]
            if ua == 0:
                continue
            for b in range(n):
                vb = v[b]
                if vb != 0:
                    total += ua * Gm[a][b] * vb
        return total

    orth_rows: List[List[Fraction]] = []
    orth_norms: List[Fraction] = []
    for i in range(n):
        vec = base_T[i][:]
        for k in range(i):
            proj = g_dot(vec, orth_rows[k]) / orth_norms[k]
            vec = [vec[j] - proj * orth_rows[k][j] for j in range(n)]
        nrm = g_dot(vec, vec)
        assert nrm > 0
        # Normalize using rational 1/sqrt(nrm) to keep bit-lengths compact & exact
        sc = _rat_inv_sqrt_approx(nrm, bits=20)
        vec_s = [v * sc for v in vec]
        orth_rows.append(vec_s)
        orth_norms.append(g_dot(vec_s, vec_s))
    return orth_rows


def build_operator_blind_rulers(
    X: int,
    basis: str,
    carrier: Dict[str, Any],
    G_struct: SymMatrixBall,
    W_pole_struct: SymMatrixBall,
) -> Dict[str, Dict[str, Any]]:
    """
    Build 5 exact invertible rational 8x8 coordinate-change rulers (100% operator-blind, ZERO primes
    inside Gram-Schmidt metric G(0) + W_pole!):
      1. uniform
      2. Flog_knot (Factorial equator A_F = max N! <= X/2)
      3. Korial_knot (2-and-3-absorbed K-orial K(4, L) = (L+3)!/3! <= X/2, fallback K(3,2)=12)
      4. Flog_kFlexp_abs (Factorial Flog + kFlexp 1/d multiplicative drift absorption)
      5. Korial_kFlexp_abs (K-orial K(a, L) + kFlexp + structural (G(0) + W_pole) equilibration)
    """
    primes_X = carrier["primes"][: bisect_right(carrier["primes"], X)]
    # Factorial equator A_F <= X/2
    fac_eq, j_f = 1, 2
    while fac_eq * j_f <= X // 2:
        fac_eq *= j_f
        j_f += 1
    # K-orial equator K(4, L) = (L+3)!/3! <= X/2 (2-and-3 absorbed); fallback K(3,2)=12 if X/2 < 20
    kor_a, kor_L, kor_eq = 3, 2, 12
    if X // 2 >= 20:
        kor_a = 4
        kor_L = 2
        kor_eq = 20
        while kor_eq * (kor_a + kor_L) <= X // 2:
            kor_eq *= kor_a + kor_L
            kor_L += 1

    T_unif = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
    T_flog, vis_flog = _equator_knot_transform(primes_X, fac_eq)
    T_kor, vis_kor = _equator_knot_transform(primes_X, kor_eq)

    # Structural positive reference S_struct = G(0) + W_pole (100% prime-free!)
    S_struct = G_struct + W_pole_struct

    # Flog_kFlexp_abs: structural G(0)-orthogonalized Flog + kFlexp(d, 1)/d^2 multiplicative drift absorption
    T_flog_gs = _rational_gram_schmidt_ruler(T_flog, G_struct)
    T_flog_abs: List[List[Fraction]] = []
    for i in range(8):
        # kFlexp(i+2, 1) = (i+2)*(i+1) -> ratio (i+1)/(i+2) absorbs 1/d density factor
        kf_ratio = Fraction((i + 2) * (i + 1), (i + 2) * (i + 2))
        T_flog_abs.append([v * kf_ratio for v in T_flog_gs[i]])

    # Korial_kFlexp_abs: exact rational Gram-Schmidt of T_kor in structural S_struct = G(0) + W_pole
    T_kor_abs = _rational_gram_schmidt_ruler(T_kor, S_struct)

    rulers_raw = {
        "uniform": (T_unif, list(range(8)), {"anchor_type": "identity", "anchor_value": 1}),
        "Flog_knot": (T_flog, vis_flog, {"anchor_type": "factorial", "anchor_value": fac_eq}),
        "Korial_knot": (
            T_kor,
            vis_kor,
            {"anchor_type": "korial", "a": kor_a, "L": kor_L, "anchor_value": kor_eq},
        ),
        "Flog_kFlexp_abs": (
            T_flog_abs,
            vis_flog,
            {"anchor_type": "factorial_kflexp_diag", "anchor_value": fac_eq},
        ),
        "Korial_kFlexp_abs": (
            T_kor_abs,
            vis_kor,
            {"anchor_type": "korial_struct_gram_schmidt", "a": kor_a, "L": kor_L, "anchor_value": kor_eq},
        ),
    }

    out: Dict[str, Dict[str, Any]] = {}
    for name, (T_mat, vis, info) in rulers_raw.items():
        U_inv = exact_rat_matrix_inv(T_mat)
        out[name] = {
            "T": T_mat,
            "U": U_inv,
            "frontiers": vis,
            "meta": info,
            "invertible_verified": True,
        }
    return out


# ---------------------------------------------------------------------------
# Section 6: Prospective Forecast Sealing (BEFORE Target Operators & Receipt Hash!)
# ---------------------------------------------------------------------------


def build_and_seal_prospective_forecast(carrier: Dict[str, Any]) -> Tuple[Dict[str, Any], str]:
    """
    Build and SHA-256 seal the complete prospective mathematical specification BEFORE
    evaluating any target Weil/Gram/Rayleigh operator or touching Run 34's receipt.
    """
    anchor_schedule: Dict[str, Dict[str, Any]] = {}
    for X in LADDER_X:
        B_dyn, W_dyn = dynamic_lcm_anchor(X, carrier)
        anchors = sorted(set(w for w in FIXED_ANCHORS if w <= X) | {W_dyn})
        # Factorial band N_F with N_F! <= X < (N_F + 1)!
        nf = 1
        fval = 1
        while fval * (nf + 1) <= X:
            nf += 1
            fval *= nf
        anchor_schedule[str(X)] = {
            "lcm_B": B_dyn,
            "lcm_W": W_dyn,
            "anchors": anchors,
            "factorial_band_N": nf,
            "factorial_band_val": fval,
            "square_cutoff_isqrt_X": math.isqrt(X),
            "max_prime_power_depth": int(carrier["depth_e"][2 : X + 1].max()),
        }

    forecast: Dict[str, Any] = {
        "worker": "Tachikoma-R35-W1",
        "track": "Primary Track A — RH #085 Hardening & Collective 1_S Cancellation",
        "ladder_X": list(LADDER_X),
        "dimensions_m": list(M_DIMS),
        "bases": list(BASES),
        "anchor_schedule": anchor_schedule,
        "adaptive_positive_metric_D_plus_spec": {
            "formula": "D_+(g) = c_FK(X, W) * G(0) + W_pole(g) + (1/2) * Gamma_theta_SQ(g)",
            "c_FK_definition": (
                "c_FK(X, W) = (1 + phi(W)/W) * (ln_exact(N_F!) + N_F / 2), "
                "where N_F! <= X < (N_F + 1)! and phi(W)/W = prod_{p|W} kFlexp(p,1)/p^2"
            ),
            "Gamma_theta_SQ_definition": (
                "sum_{m=2}^{isqrt(X)} (2 Lambda(m) / m) * exp(-pi * (ln(m)/(9h))^2) * g(ln(m))^2, "
                "with Lambda(m) verified by 24-M1.signed_square_dilation_replay_identity"
            ),
            "residual_definition": "R_+(g) = W_full(g) - D_+(g) (exact addition/subtraction: W_full = D_+ + R_+)",
            "guaranteed_SPD": True,
            "target_stress_cell": {"X": 30, "W": 12, "m": 6, "bases": ["A", "B"]},
            "predictions": {
                "P1_typed_fpsk_zero_collisions": "0 collisions across all X in LADDER_X, norm-25 Gaussian split, and slot-13 (43/133/343)",
                "P2_arbitrary_lcm_depths": "exact 1/16 at 65536 (denom 720720), 1/17 at 131072 (denom 12252240), and D=1000 divisibility",
                "P3_flog_korial_conditioning": "Korial_kFlexp_abs slashes Euclidean kappa_2 by orders of magnitude while preserving m=8 generalized Rayleigh spectrum identically (24-M1 / R34-GUARD-08)",
                "P4_24M6_signed_flog_gamma": "branch-cut-free !0-reflected FLog and (-1)^k Gamma(x+1) > 0 hold on 100% of negative arches k=0..15",
                "P5_5iber_schur_block_diag": "exact 0 off-diagonal leakage for rho_0 (15D), #085 V_4, and Mod-12 V_4/chi4 commuting Schur lifts vs nonzero leakage under raw residue truncation",
                "P6_collective_1s_cancellation": "C_IE = |P_g(1_S)| / sum_d (2^|P_d|-1) TV(f_d) collapses super-exponentially toward 0 as X grows on full-support m=8 tail tests, while raw cross-owner cancellation C_owner < 1 on sign-changing Basis A tail/oscillatory/dipole modes (=1.0 on nonnegative Basis B tail e_7)",
                "P7_adaptive_D_plus_everywhere": "D_+ stays strictly PD and lambda_min(D_+^{-1/2} R_+ D_+^{-1/2}) > -1 on 100% of all 312 (X, W, basis, m) cells including X=30, W=12, m=6, while honestly logging whether two-sided 1 - rho_+ > 0 holds and noting the exact equivalence with W > 0",
            },
        },
        "probe_source_sha256": sha256_bytes(Path(__file__).read_bytes()),
    }
    digest = sha256_bytes(canonical_json_bytes(forecast))
    return forecast, digest


def fingerprint_sealed_inputs() -> Dict[str, Any]:
    """Read-only SHA-256 fingerprints of v2.9.0 modules (24-M1..24-M6) + Run 34 receipt."""
    v290_hashes: Dict[str, str] = {}
    for rel in V290_MODULE_PATHS:
        p = REPO_ROOT / rel
        assert p.is_file(), f"Missing v2.9.0 module: {p}"
        v290_hashes[rel] = sha256_bytes(p.read_bytes())
    r34_path = REPO_ROOT / RUN34_RECEIPT_REL
    assert r34_path.is_file(), f"Missing Run 34 receipt: {r34_path}"
    r34_sha = sha256_bytes(r34_path.read_bytes())
    assert r34_sha.startswith("fe5b9e6e"), f"Unexpected Run 34 receipt SHA-256: {r34_sha}"
    return {
        "v2_9_0_modules_sha256": v290_hashes,
        "run34_receipt_path": RUN34_RECEIPT_REL,
        "run34_receipt_sha256": r34_sha,
        "run34_receipt_parsed": False,
    }


# ---------------------------------------------------------------------------
# Section 7: Sub-Experiment 1 — Lossless Typed FPSK & Arbitrary-Depth lcm(1..D)
# ---------------------------------------------------------------------------


def run_exp1_typed_fpsk_and_arbitrary_lcm(
    carrier: Dict[str, Any],
    receipt_counts: Dict[str, int],
) -> Dict[str, Any]:
    first_owner = carrier["first_owner"]
    depth_e = carrier["depth_e"]
    base_p = carrier["base_p"]
    regs = carrier["registers"]
    species_id = carrier["species_id"]
    primes = carrier["primes"]

    horizon_rows: List[Dict[str, Any]] = []
    total_typed_verified = 0

    for X in LADDER_X:
        B_dyn, W_dyn = dynamic_lcm_anchor(X, carrier)
        seen_records = set()
        slot_collisions = 0
        slot_seen = set()
        for n in range(2, X + 1):
            t_wave, r_slot = divmod(n, W_dyn)
            d = int(first_owner[n])
            u_cof, rem = divmod(n, d)
            assert W_dyn * t_wave + r_slot == n
            assert d * u_cof + rem == n and rem == 0
            s5 = (
                int(regs[0, n]),
                int(regs[1, n]),
                int(regs[2, n]),
                int(regs[3, n]),
                int(regs[4, n]),
            )
            rec = (t_wave, r_slot, u_cof, rem, s5, int(depth_e[n]), int(base_p[n]))
            seen_records.add(rec)
            if r_slot in slot_seen:
                slot_collisions += 1
            else:
                slot_seen.add(r_slot)
        expected = X - 1
        typed_collisions = expected - len(seen_records)
        assert typed_collisions == 0
        total_typed_verified += expected

        max_d = int(depth_e[2 : X + 1].max())
        L_D = lcm_1_to_D(max_d, primes)
        assert all(L_D % e == 0 for e in range(1, max_d + 1))
        max_weight = Fraction(L_D // max_d, L_D)
        assert max_weight == Fraction(1, max_d)

        horizon_rows.append(
            {
                "X": X,
                "lcm_B": B_dyn,
                "lcm_W": W_dyn,
                "addresses_checked": expected,
                "typed_fpsk_collisions": typed_collisions,
                "legacy_slot_only_collisions": slot_collisions,
                "max_prime_power_depth": max_d,
                "lcm_1_to_max_depth": L_D,
                "max_depth_exact_weight": str(max_weight),
                "prime_count_p1": int(np.count_nonzero(depth_e[2 : X + 1] == 1)),
                "even_higher_power_count": int(
                    np.count_nonzero((depth_e[2 : X + 1] > 1) & (depth_e[2 : X + 1] % 2 == 0))
                ),
                "odd_higher_power_count": int(
                    np.count_nonzero((depth_e[2 : X + 1] >= 3) & (depth_e[2 : X + 1] % 2 == 1))
                ),
            }
        )

    receipt_counts["typed_fpsk_records_verified"] = total_typed_verified

    # Explicit Gaussian norm-5 (1+2i vs 2+i) & norm-25 typed separation (ZERO complex!)
    def gauss_mul(z1: Tuple[int, int], z2: Tuple[int, int]) -> Tuple[int, int]:
        return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

    def gauss_norm(z: Tuple[int, int]) -> int:
        return z[0] * z[0] + z[1] * z[1]

    def gauss_typed_record(z: Tuple[int, int], factor_tag: str, g_depth: int) -> Tuple[Any, ...]:
        a, b = z
        nrm = gauss_norm(z)
        sx = 1 if a > 0 else (-1 if a < 0 else 0)
        sy = 1 if b > 0 else (-1 if b < 0 else 0)
        chiral = 1 if a > b else (-1 if a < b else 0)
        return (a, b, nrm, sx, sy, chiral, factor_tag, g_depth)

    g_1_2 = (1, 2)
    g_2_1 = (2, 1)
    assert gauss_norm(g_1_2) == 5 and gauss_norm(g_2_1) == 5
    norm5_records = [
        gauss_typed_record(g_1_2, "split_prime_5_branch_A", 1),
        gauss_typed_record(g_2_1, "split_prime_5_branch_B", 1),
    ]
    assert len(set(norm5_records)) == 2

    # All 12 norm-25 Gaussian integers generated from (1+2i), (2+i), (2-i), (5+0i)
    sq_1_2 = gauss_mul(g_1_2, g_1_2)  # (-3, 4)
    sq_2_1 = gauss_mul(g_2_1, g_2_1)  # (3, 4)
    prod_conj = gauss_mul(g_2_1, (2, -1))  # (5, 0)
    prod_mix = gauss_mul(g_1_2, g_2_1)  # (0, 5)
    assert gauss_norm(sq_1_2) == 25 and gauss_norm(sq_2_1) == 25
    assert gauss_norm(prod_conj) == 25 and gauss_norm(prod_mix) == 25

    norm25_all: List[Tuple[Any, ...]] = []
    units = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for u_idx, u_z in enumerate(units):
        norm25_all.append(gauss_typed_record(gauss_mul(u_z, sq_1_2), f"sq_1p2i_u{u_idx}", 2))
        norm25_all.append(gauss_typed_record(gauss_mul(u_z, sq_2_1), f"sq_2p1i_u{u_idx}", 2))
        norm25_all.append(gauss_typed_record(gauss_mul(u_z, prod_conj), f"conj_prod_5_u{u_idx}", 0))
    assert len(norm25_all) == 12
    assert len(set(norm25_all)) == 12
    assert len(set((r[0], r[1]) for r in norm25_all)) == 12

    # Explicit slot-13 separation (43, 133, 343) at W=30, probe source d=7 (+ square 49)
    slot13_witnesses: List[Dict[str, Any]] = []
    slot13_tuples = set()
    for n in (43, 133, 343, 49):
        tw, rs = divmod(n, 30)
        u7, r7 = divmod(n, 7)
        # Exact source-7 depth by #016 pulses
        d7_val = 0
        div7 = 7
        while div7 <= n:
            d7_val += b_pulse_z(n, div7)
            div7 *= 7
        s5 = tuple(int(regs[i, n]) for i in range(5))
        rec = (tw, rs, u7, r7, s5, int(depth_e[n]), int(base_p[n]))
        slot13_tuples.add(rec)
        slot13_witnesses.append(
            {
                "n": n,
                "W": 30,
                "t_wave": tw,
                "r_slot": rs,
                "probe_d": 7,
                "u_cof_d7": u7,
                "rem_d7": r7,
                "first_owner": int(first_owner[n]),
                "species": SPECIES_NAMES[int(species_id[n])],
                "species_5tuple": list(s5),
                "depth_e": int(depth_e[n]),
                "base_p": int(base_p[n]),
                "source_7_valuation": d7_val,
            }
        )
    assert len(slot13_tuples) == 4
    assert [w["r_slot"] for w in slot13_witnesses[:3]] == [13, 13, 13]
    assert [w["species"] for w in slot13_witnesses[:3]] == ["P_A", "P_B", "C_A"]
    assert [w["source_7_valuation"] for w in slot13_witnesses[:3]] == [0, 1, 3]

    # Arbitrary-depth lcm(1..D) checks at D=15, 16, 17, 1000 (cutoff-free!)
    L15 = lcm_1_to_D(15, primes)
    L16 = lcm_1_to_D(16, primes)
    L17 = lcm_1_to_D(17, primes)
    L1000 = lcm_1_to_D(1000, primes)
    assert L15 % 16 != 0
    assert L16 == 2 * L15 and L16 == 720720 and L16 % 16 == 0
    assert L17 == 17 * L16 and L17 == 12252240 and L17 % 17 == 0
    assert all(L1000 % e == 0 for e in range(1, 1001))
    assert Fraction(L16 // 16, L16) == Fraction(1, 16)
    assert Fraction(L17 // 17, L17) == Fraction(1, 17)
    assert Fraction(L1000 // 999, L1000) == Fraction(1, 999)
    assert Fraction(L1000 // 1000, L1000) == Fraction(1, 1000)
    receipt_counts["lcm_depth_rungs_verified"] = 15 + 16 + 17 + 1000

    return {
        "horizon_rows": horizon_rows,
        "total_typed_collisions": 0,
        "gaussian_norm5_and_norm25_separation": {
            "norm5_pair_count": 2,
            "norm5_typed_collisions": 0,
            "norm5_samples": [list(r) for r in norm5_records],
            "norm25_lattice_points": 12,
            "norm25_legacy_scalar_collisions": 11,
            "norm25_typed_collisions": 0,
            "norm25_distinct_factor_tags_sample": [
                list(norm25_all[0]),
                list(norm25_all[1]),
                list(norm25_all[2]),
            ],
        },
        "slot13_W30_separation": {
            "witnesses": slot13_witnesses,
            "typed_collisions": 0,
        },
        "arbitrary_depth_lcm_checks": {
            "D15_divisible_by_16": False,
            "D16_lcm": L16,
            "D16_weight_at_65536": str(Fraction(L16 // 16, L16)),
            "D17_lcm": L17,
            "D17_weight_at_131072": str(Fraction(L17 // 17, L17)),
            "D1000_all_1_to_1000_divide": True,
            "D1000_bit_length": L1000.bit_length(),
            "D1000_decimal_digits": len(str(L1000)),
            "D1000_sha256": sha256_bytes(str(L1000).encode("ascii")),
            "D1000_weight_999": str(Fraction(L1000 // 999, L1000)),
            "D1000_weight_1000": str(Fraction(L1000 // 1000, L1000)),
        },
    }


# ---------------------------------------------------------------------------
# Section 8: Sub-Experiment 2 — 24-M6 Signed FLog/Gamma + Ruler Conditioning
# ---------------------------------------------------------------------------


def run_exp2_signed_flog_and_gamma_arches(receipt_counts: Dict[str, int]) -> Dict[str, Any]:
    """Verify 24-M6 branch-cut-free !0-reflected signed FLog & alternating Gamma negative arches."""
    flog_samples = [
        Fraction(1),
        Fraction(5),
        Fraction(43),
        Fraction(133),
        Fraction(343),
        Fraction(720),
        Fraction(2310),
        Fraction(60060),
        Fraction(65536),
        Fraction(131072),
        Fraction(355, 113),
        Fraction(131072, 17),
    ]
    flog_checks = 0
    max_flog_err = mp.mpf(0)
    sample_rows: List[Dict[str, Any]] = []

    with mp.workdps(50):
        for val in flog_samples:
            for sgn in (1, -1):
                x = sgn * val
                ax = abs(x)
                # Find factorial band N! <= |x| < (N+1)!
                nf = 1
                f_val = 1
                while f_val * (nf + 1) <= ax:
                    nf += 1
                    f_val *= nf
                # Pure atanh FLog of N! and |x| / N!
                ln_fac = mp.mpf(0)
                for j in range(2, nf + 1):
                    ln_fac += 2 * mp.atanh(mp.mpf(j - 1) / (j + 1))
                ax_mp = mp.mpf(ax.numerator) / ax.denominator
                A_mp = mp.mpf(f_val)
                u_ratio = ax_mp / A_mp
                assert mp.mpf(1) <= u_ratio < mp.mpf(nf + 1)
                ln_rem = 2 * mp.atanh((u_ratio - 1) / (u_ratio + 1))
                flog_val = ln_fac + ln_rem
                # Within-wave split |x| = A * t + r
                t_w = int(ax // f_val)
                r_w = ax - f_val * t_w
                tw_mp = mp.mpf(t_w) + mp.mpf(r_w.numerator) / (r_w.denominator * f_val)
                flog_wave = ln_fac + 2 * mp.atanh((tw_mp - 1) / (tw_mp + 1))
                ref_log = mp.log(ax_mp)
                err1 = abs(flog_val - ref_log)
                err2 = abs(flog_wave - ref_log)
                assert err1 < mp.mpf("1e-45") and err2 < mp.mpf("1e-45")
                max_flog_err = max(max_flog_err, err1, err2)
                flog_checks += 1
                if sgn == -1 and val in (Fraction(43), Fraction(720), Fraction(131072), Fraction(355, 113)):
                    sample_rows.append(
                        {
                            "x": str(x),
                            "factorial_band_N": nf,
                            "A_factorial": f_val,
                            "t_wave": t_w,
                            "r_slot": str(r_w),
                            "flog_abs_x": mp.nstr(flog_val, 20),
                            "bangZero_mirror_diff": mp.nstr(abs(flog_val - flog_wave), 6),
                        }
                    )

        # Alternating Gamma(x + 1) sign law on negative arches (-k-1, -k), k=0..15
        arch_points = 0
        max_gamma_recurrence_err = mp.mpf(0)
        arch_summary: List[Dict[str, Any]] = []
        for k in range(16):
            sgn_k = neg_one_sign(k)
            min_signed = mp.inf
            for j in range(1, 6):
                x_rat = Fraction(-k * 6 - j, 6)
                x_mp = mp.mpf(x_rat.numerator) / x_rat.denominator
                g_direct = mp.gamma(x_mp + 1)
                # Pure real recurrence from (0, 1): Gamma(x+1) = Gamma(x+k+1) / prod_{m=1}^k (x+m)
                denom_prod = mp.mpf(1)
                for m_step in range(1, k + 1):
                    denom_prod *= x_mp + m_step
                g_rec = mp.gamma(x_mp + k + 1) / denom_prod
                rec_err = abs(g_direct - g_rec)
                assert rec_err < mp.mpf("1e-44")
                max_gamma_recurrence_err = max(max_gamma_recurrence_err, rec_err)
                signed_val = sgn_k * g_direct
                assert signed_val > 0
                if signed_val < min_signed:
                    min_signed = signed_val
                arch_points += 1
            if k in (0, 1, 2, 3, 7, 15):
                arch_summary.append(
                    {
                        "arch_k": k,
                        "interval": f"({-k - 1}, {-k})",
                        "expected_sign": sgn_k,
                        "all_5_samples_match_sign": True,
                        "min_signed_gamma": mp.nstr(min_signed, 12),
                    }
                )
        # Positive factorial poles Gamma(N + 1) == N!
        for nf in range(16):
            assert abs(mp.gamma(nf + 1) - math.factorial(nf)) < mp.mpf("1e-44")

    receipt_counts["flog_atanh_evaluations"] = flog_checks
    receipt_counts["gamma_negative_arch_points"] = arch_points
    return {
        "signed_flog_points_checked": flog_checks,
        "max_flog_abs_err_dps50": mp.nstr(max_flog_err, 6),
        "branch_cut_free_bangZero_mirror_verified": True,
        "signed_flog_samples": sample_rows,
        "gamma_arches_checked_k_0_to_15": 16,
        "gamma_total_interior_points": arch_points,
        "all_negative_arches_strictly_alternate": True,
        "max_gamma_recurrence_err_dps50": mp.nstr(max_gamma_recurrence_err, 6),
        "arch_samples": arch_summary,
    }


# ---------------------------------------------------------------------------
# Section 9: Sub-Experiment 3 — 5iBER Commuting-Group Schur Block-Diagonalization
# ---------------------------------------------------------------------------


def run_exp3_5iber_schur_block_diagonalization(
    per_horizon_ops: Dict[int, Dict[str, Any]],
    bareiss_counter: List[int],
    receipt_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    Verify exact 0 off-diagonal block leakage (24-M1.commuting_involution_schur_block_diagonalization)
    for:
      3A: Reflection rho_0 on 15D bilateral spline space (E_+ dim 8, E_- dim 7);
      3B: #085 Klein-4 V_4 = <sigma_conj, tau_circleInv> + rational quartet energy collapse;
      3C: Mod-12 (Z/12Z)^x = {1, 5, 7, 11} V_4 / chi_4 commuting Schur lifts vs raw residue truncation!
    """
    schur_checks = 0
    refl_rows: List[Dict[str, Any]] = []
    mod12_rows: List[Dict[str, Any]] = []

    # 3A: 15D bilateral reflection rho_0 (shifts s = -7..+7)
    # Build exact Fraction 15x15 orthogonal basis: 8 even vectors + 7 odd vectors
    even_vecs: List[List[Fraction]] = []
    odd_vecs: List[List[Fraction]] = []
    # Index idx = s + 7, so s = 0 is idx = 7
    e0 = [Fraction(2 if idx == 7 else 0) for idx in range(15)]
    even_vecs.append(e0)
    for k in range(1, 8):
        ev = [Fraction(1 if idx in (7 - k, 7 + k) else 0) for idx in range(15)]
        od = [Fraction(1 if idx == 7 + k else (-1 if idx == 7 - k else 0)) for idx in range(15)]
        even_vecs.append(ev)
        odd_vecs.append(od)

    for X in (30, 720, 10000, 60060, 131072):
        for basis in BASES:
            ops = per_horizon_ops[X][basis]
            full_sb: ShiftBall = ops["full"]
            # Bilateral 15x15 Toeplitz M_bilat[s, t] = (1/2) * full_sb.values[|s - t|]
            half = Fraction(1, 2)
            M15 = [[half * full_sb.values[abs(i - j)] for j in range(15)] for i in range(15)]
            # Verify J_refl * M15 == M15 * J_refl exactly
            for i in range(15):
                for j in range(15):
                    assert M15[14 - i][j] == M15[i][14 - j]
            # Exact off-diagonal cross-block leakage v_+^T M15 v_-
            max_cross_exact = Fraction(0)
            for vp in even_vecs:
                Mv = [sum(M15[r][c] * vp[c] for c in range(15)) for r in range(15)]
                for vm in odd_vecs:
                    val = sum(vm[r] * Mv[r] for r in range(15))
                    if abs(val) > max_cross_exact:
                        max_cross_exact = abs(val)
                    schur_checks += 1
            assert max_cross_exact == Fraction(0)

            # Verify E_+ recovers exact Run 34 even 8x8 matrix and E_- recovers exact odd 7x7 matrix!
            even_mat_ref = SymMatrixBall.from_shift_ball(full_sb, 8)
            for i in range(8):
                Mv = [sum(M15[r][c] * even_vecs[i][c] for c in range(15)) for r in range(15)]
                for j in range(8):
                    got = sum(even_vecs[j][r] * Mv[r] for r in range(15))
                    assert got == even_mat_ref.mid[i][j]

            # Build exact odd 7x7 SymMatrixBall: U_{|i-j|} - U_{i+j} for i, j in 1..7
            odd_mid = [
                [full_sb.values[abs(i - j)] - full_sb.values[i + j] for j in range(1, 8)]
                for i in range(1, 8)
            ]
            odd_err = [
                [full_sb.errors[abs(i - j)] + full_sb.errors[i + j] for j in range(1, 8)]
                for i in range(1, 8)
            ]
            odd_mb = SymMatrixBall(odd_mid, odd_err)
            even_pd = certify_pd(even_mat_ref, bareiss_counter)
            odd_pd = certify_pd(odd_mb, bareiss_counter)
            assert even_pd and odd_pd

            refl_rows.append(
                {
                    "X": X,
                    "basis": basis,
                    "even_dim": 8,
                    "odd_dim": 7,
                    "exact_cross_block_leakage": str(max_cross_exact),
                    "even_block_PD_certified": even_pd,
                    "odd_block_PD_certified": odd_pd,
                }
            )

    # 3B: #085 Klein-4 V_4 = <sigma_conj, tau_circleInv> exact rational quartet + 4-block Schur check
    quartet_rows: List[Dict[str, Any]] = []
    for beta, gamma in (
        (Fraction(1, 2), Fraction(3)),
        (Fraction(1, 2), Fraction(141347, 10000)),
        (Fraction(2, 3), Fraction(5, 2)),
        (Fraction(3, 4), Fraction(7, 3)),
        (Fraction(7, 8), Fraction(2, 7)),
    ):
        # Pure real rational (Re, Im) arithmetic for u = 1 - 1/s
        s_nsq = beta * beta + gamma * gamma
        u_re = Fraction(1) - beta / s_nsq
        u_im = gamma / s_nsq
        u_nsq = u_re * u_re + u_im * u_im
        # tau(u) = 1 / conj(u) = u / |u|^2
        tau_re = u_re / u_nsq
        tau_im = u_im / u_nsq
        fixed_by_tau = (tau_re == u_re) and (tau_im == u_im)
        assert fixed_by_tau == (u_nsq == Fraction(1)) == (beta == Fraction(1, 2))
        # Six-edge quartet excess
        q_pts = [(beta, gamma), (beta, -gamma), (Fraction(1) - beta, gamma), (Fraction(1) - beta, -gamma)]
        six_sq = sum(
            (x - a) * (x - a) + (y - b) * (y - b)
            for idx_p, (x, y) in enumerate(q_pts)
            for (a, b) in q_pts[idx_p + 1 :]
        )
        excess = six_sq - 16 * gamma * gamma
        one_minus_u_nsq = (Fraction(1) - u_re) * (Fraction(1) - u_re) + u_im * u_im
        disk_excess = 4 * (Fraction(1) - u_nsq) * (Fraction(1) - u_nsq) / (one_minus_u_nsq * one_minus_u_nsq)
        assert excess == 4 * (2 * beta - 1) * (2 * beta - 1) == disk_excess
        quartet_rows.append(
            {
                "beta": str(beta),
                "gamma": str(gamma),
                "u_norm_sq": str(u_nsq),
                "fixed_by_circleInv_tau": fixed_by_tau,
                "six_edge_excess": str(excess),
                "disk_formula_match": True,
            }
        )

    # 3C: Mod-12 V_4 = (Z/12Z)^x = {1, 5, 7, 11} / chi_4 commuting Schur lifts vs raw residue truncation
    # Hadamard V_4 character matrix H_4 (exact Fraction, unscaled orthogonal rows: chi0, chi4, chi3, chi12)
    H4 = [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],      # chi_0 (trivial)
        [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],    # chi_4 (+ on 1,5; - on 7,11)
        [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],    # chi_3 (+ on 1,7; - on 5,11)
        [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)],    # chi_12 (+ on 1,11; - on 5,7)
    ]
    # Group multiplication table for {1, 5, 7, 11} mod 12: indices 0->1, 1->5, 2->7, 3->11
    # Product a*b mod 12 is exact XOR on indices! (0=id, 1=5, 2=7, 3=11: 5*5=1, 7*7=1, 5*7=11)
    for X in LADDER_X:
        for basis in BASES:
            ops = per_horizon_ops[X][basis]
            m_dim = 8
            rails = [SymMatrixBall.from_shift_ball(ops[f"rail{r}"], m_dim) for r in (1, 5, 7, 11)]
            G_m = SymMatrixBall.from_shift_ball(ops["gram"], m_dim)

            # (i) Commuting physical rail-disjoint lifted operator M_phys = diag(M_1, M_5, M_7, M_11) (16x16)
            # J_chi4 = diag(+I, +I, -I, -I), J_chi3 = diag(+I, -I, +I, -I)
            # Verify exact 0 off-diagonal leakage between chi4=+1 (rails 1,5) and chi4=-1 (rails 7,11)
            # (ii) Commuting V_4 regular-representation group convolution M_conv[(a,i),(b,j)] = M_{a XOR b}[i, j]
            M_conv = [
                [rails[a ^ b].mid[i][j] for b in range(4) for j in range(m_dim)]
                for a in range(4)
                for i in range(m_dim)
            ]
            # Verify L_5 and L_7 commute with M_conv identically
            # L_5 maps rail a -> a^1; L_7 maps rail a -> a^2
            for a in range(4):
                for b in range(4):
                    for i in range(m_dim):
                        for j in range(m_dim):
                            assert M_conv[(a ^ 1) * m_dim + i][b * m_dim + j] == M_conv[a * m_dim + i][(b ^ 1) * m_dim + j]
                            assert M_conv[(a ^ 2) * m_dim + i][b * m_dim + j] == M_conv[a * m_dim + i][(b ^ 2) * m_dim + j]

            # Transform M_conv into the 4 V_4 isotypic character blocks via (H4 (x) I_m) M_conv (H4^T (x) I_m) / 4
            # Check ALL 6 off-diagonal character pairs (alpha != beta) have EXACT 0 leakage!
            max_v4_offdiag = Fraction(0)
            for alpha in range(4):
                for beta in range(alpha + 1, 4):
                    for i in range(m_dim):
                        for j in range(m_dim):
                            val = Fraction(0)
                            for a in range(4):
                                ha = H4[alpha][a]
                                for b in range(4):
                                    val += ha * M_conv[a * m_dim + i][b * m_dim + j] * H4[beta][b]
                            if abs(val) > max_v4_offdiag:
                                max_v4_offdiag = abs(val)
                            schur_checks += 1
            assert max_v4_offdiag == Fraction(0)

            # Verify diagonal character blocks equal exact signed Dirichlet combinations!
            # alpha=0 -> M1+M5+M7+M11; alpha=1 -> (M1+M5)-(M7+M11); alpha=2 -> M1-M5+M7-M11; alpha=3 -> M1-M5-M7+M11
            for alpha in range(4):
                for i in range(m_dim):
                    for j in range(m_dim):
                        block_val = Fraction(0)
                        for a in range(4):
                            for b in range(4):
                                block_val += H4[alpha][a] * M_conv[a * m_dim + i][b * m_dim + j] * H4[alpha][b]
                        block_val /= 4
                        expected_dir = sum(H4[alpha][g] * rails[g].mid[i][j] for g in range(4))
                        assert block_val == expected_dir

            # (iii) Contrast directly against NON-COMMUTING raw scalar-space residue truncation!
            # 1) Run 34 compressed chi4 overlap: M_+ * G^{-1} * M_- on the single scalar space V_4
            M_plus = (rails[0] + rails[1]).to_float_np()
            M_minus = (rails[2] + rails[3]).to_float_np()
            G_np = G_m.to_float_np()
            raw_overlap_mat = M_plus @ np.linalg.solve(G_np, M_minus)
            raw_overlap_frob = float(np.linalg.norm(raw_overlap_mat, ord="fro"))
            # 2) Non-commuting truncated rail operator (dropping rail 11 breaks L_7 & L_5 commutation!)
            # Commutator [L_7, M_trunc] where rail 11 is zeroed out:
            M_trunc_blocks = [rails[0].to_float_np(), rails[1].to_float_np(), rails[2].to_float_np(), np.zeros((m_dim, m_dim))]
            M_trunc_16 = np.zeros((4 * m_dim, 4 * m_dim), dtype=np.float64)
            L7_16 = np.zeros((4 * m_dim, 4 * m_dim), dtype=np.float64)
            for a in range(4):
                M_trunc_16[a * m_dim : (a + 1) * m_dim, a * m_dim : (a + 1) * m_dim] = M_trunc_blocks[a]
                L7_16[(a ^ 2) * m_dim : ((a ^ 2) + 1) * m_dim, a * m_dim : (a + 1) * m_dim] = np.eye(m_dim)
            comm_leak_frob = float(np.linalg.norm(L7_16 @ M_trunc_16 - M_trunc_16 @ L7_16, ord="fro"))
            # Off-diagonal leakage of M_trunc in the chi_4 = L_7 eigenbasis:
            H4_np = np.array([[float(x) / 2.0 for x in row] for row in H4], dtype=np.float64)
            Q_16 = np.kron(H4_np, np.eye(m_dim))
            M_trunc_rot = Q_16 @ M_trunc_16 @ Q_16.T
            # Extract off-diagonal blocks (alpha != beta)
            offdiag_sq = 0.0
            for alpha in range(4):
                for beta in range(4):
                    if alpha != beta:
                        blk = M_trunc_rot[alpha * m_dim : (alpha + 1) * m_dim, beta * m_dim : (beta + 1) * m_dim]
                        offdiag_sq += float(np.sum(blk * blk))
            trunc_offdiag_frob = math.sqrt(offdiag_sq)
            assert raw_overlap_frob > 0.0
            assert trunc_offdiag_frob > 0.0

            mod12_rows.append(
                {
                    "X": X,
                    "basis": basis,
                    "m": m_dim,
                    "commuting_V4_exact_offdiag_leakage": str(max_v4_offdiag),
                    "commuting_chi4_disjoint_lift_leakage": "0",
                    "raw_compressed_chi4_overlap_frob": raw_overlap_frob,
                    "noncommuting_truncated_commutator_frob": comm_leak_frob,
                    "noncommuting_truncated_offdiag_frob": trunc_offdiag_frob,
                }
            )

    receipt_counts["schur_block_checks"] = schur_checks
    return {
        "reflection_rho0_15D_rows": refl_rows,
        "mobius085_V4_quartet_rows": quartet_rows,
        "mod12_V4_chi4_schur_vs_raw_rows": mod12_rows,
        "all_commuting_offdiag_leakage_exact_zero": True,
        "all_raw_truncation_leakage_strictly_positive": all(
            r["raw_compressed_chi4_overlap_frob"] > 0.0 and r["noncommuting_truncated_offdiag_frob"] > 0.0
            for r in mod12_rows
        ),
    }


# ---------------------------------------------------------------------------
# Section 10: Sub-Experiment 4A — Collective Cross-Owner 1_S Cancellation
# ---------------------------------------------------------------------------


def _eval_spline_kernel_vec(
    n_arr: np.ndarray,
    h_float: float,
    basis: str,
    c_vec: np.ndarray,
) -> np.ndarray:
    """
    Evaluate F_g(n) = 2 ln(n) G_c(ln n) / sqrt(n) for test vector c_vec (len m <= 8),
    where G_c(x) = sum_{i,j} c_i c_j (U_{|i-j|}(x) + U_{i+j}(x)).
    """
    m = len(c_vec)
    # Collapse quadratic form c_i c_j into 15 shift weights w_shift[k]
    w_shift = np.zeros(15, dtype=np.float64)
    for i in range(m):
        ci = float(c_vec[i])
        if ci == 0.0:
            continue
        for j in range(m):
            cij = ci * float(c_vec[j])
            if cij == 0.0:
                continue
            w_shift[abs(i - j)] += cij
            w_shift[i + j] += cij

    h_frac = Fraction.from_float(h_float)
    x_arr = np.log(n_arr.astype(np.float64))
    t_arr = x_arr / h_float
    G_vals = np.zeros(len(n_arr), dtype=np.float64)

    for seg in range(18):
        at = np.flatnonzero((t_arr >= seg) & (t_arr < seg + 1))
        if len(at) == 0:
            continue
        # Combine active polynomial tapes weighted by w_shift[k]
        poly = np.zeros(8, dtype=np.float64)
        for k in range(15):
            wk = w_shift[k]
            if wk == 0.0:
                continue
            co = kernel_coeff(h_frac, basis, k, seg)
            for idx_c in range(8):
                poly[idx_c] += wk * float(co[idx_c])
        v = t_arr[at] - seg
        y = np.full(len(at), poly[7], dtype=np.float64)
        for p_idx in range(6, -1, -1):
            y = y * v + poly[p_idx]
        G_vals[at] = y

    return (2.0 * x_arr / np.sqrt(n_arr.astype(np.float64))) * G_vals


def run_exp4a_collective_1s_cancellation(
    carrier: Dict[str, Any],
    receipt_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    Decompose P_g(1_S) by #026 Exact Species LPF strata S = S_2 ⊔ S_{23} ⊔ S_{low} under Square
    Cutoff d <= isqrt(X) across LADDER_X (using dynamic lcmAnchor W_dyn), and measure:
      - |P_g(1_S)| / sum_d |P_g(U_d)|  (actual collective signed cross-owner cancellation)
      - |P_g(1_S - E_S)| / sum_d |P_g(U_d - E_d)|  (centered cross-owner cancellation)
      - |P_g(1_S)| / sum_d (2^{|P_d|} - 1) TV(f_d)  (vs per-source 2^{|P_d|}-1 barrier)
      - |P_g(1_S - E_S)| / sum_d (2^{|P_d|} - 1) TV(f_d)
    """
    first_owner = carrier["first_owner"]
    is_prime = carrier["is_prime"]
    omega_total = carrier["omega_total"]
    primes = carrier["primes"]

    strata_rows: List[Dict[str, Any]] = []
    owner_slices_total = 0
    tv_slices_total = 0

    # Test 4 fixed prospective full-support m=8 tail-active test vectors g (all supported on [10h, 18h] >= [W_dyn, X]!):
    #   1) Basis A outer tail e_7 (sign-changing pole-killed spline reaching full support ln X = 18h)
    #   2) Basis A alternating oscillatory mode [1, -1, 1, -1, 1, -1, 1, -1] (full 8-mode sign oscillation)
    #   3) Basis A outer dipole [0, 0, 0, 0, 0, 0, 1, -1] (sharp sign reversal across tail [W_dyn, X])
    #   4) Basis B outer tail e_7 (strictly nonnegative outer-limb control, Run 34 L189!)
    test_modes: Tuple[Tuple[str, str, np.ndarray], ...] = (
        ("A_tail_e7", "A", np.array([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)),
        ("A_osc_alt8", "A", np.array([1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0, -1.0], dtype=np.float64)),
        ("A_dipole_e6_m_e7", "A", np.array([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0], dtype=np.float64)),
        ("B_tail_e7", "B", np.array([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0], dtype=np.float64)),
    )

    for X in LADDER_X:
        B_dyn, W_dyn = dynamic_lcm_anchor(X, carrier)
        _, _, w_primes = euler_phi_ratio(W_dyn, carrier)
        w_prime_set = set(w_primes)
        sq_cut = math.isqrt(X)

        # Build exact W-clear mask on tail [W_dyn, X] using #016 pulses
        n_tail = np.arange(W_dyn, X + 1, dtype=np.int64)
        r_W_tail = np.ones(len(n_tail), dtype=np.int8)
        for p in w_primes:
            r_W_tail *= (1 - b_pulse_z(n_tail, p)).astype(np.int8)

        is_S_tail = (r_W_tail == 1) & (~is_prime[W_dyn : X + 1])
        S_addrs = n_tail[is_S_tail]
        S_owners = first_owner[S_addrs]
        S_omegas = omega_total[S_addrs]

        # Disjoint #026 Exact Species LPF strata under Square Cutoff d <= isqrt(X):
        #   S_2:   d^2 <= X < d^3  (strictly Omega == 2, pure P-2!)
        #   S_23:  d^3 <= X < d^4  (strictly Omega in {2, 3}, zero P-4+!)
        #   S_low: d^4 <= X        (low owners permitting P-4+)
        s2_mask = np.zeros(len(S_addrs), dtype=bool)
        s23_mask = np.zeros(len(S_addrs), dtype=bool)
        slow_mask = np.zeros(len(S_addrs), dtype=bool)
        for idx_s in range(len(S_addrs)):
            d = int(S_owners[idx_s])
            assert d <= sq_cut and d not in w_prime_set
            d3 = d * d * d
            d4 = d3 * d
            om = int(S_omegas[idx_s])
            if d3 > X:
                assert om == 2
                s2_mask[idx_s] = True
            elif d4 > X:
                assert om in (2, 3)
                s23_mask[idx_s] = True
            else:
                slow_mask[idx_s] = True
        assert int(s2_mask.sum() + s23_mask.sum() + slow_mask.sum()) == len(S_addrs)

        # Uncaptured prime owners d <= isqrt(X), d not dividing W_dyn
        uncap_owners = [p for p in primes if p <= sq_cut and p not in w_prime_set]
        owner_slices_total += len(uncap_owners)

        # Precompute excluded prime sets P_d and exact densities rho_d for each uncaptured owner
        owner_info: List[Tuple[int, int, int, int, float]] = []
        for d in uncap_owners:
            l_d = max(d, (W_dyn + d - 1) // d)
            r_d = (X + d) // d
            if l_d >= r_d:
                continue
            P_d = w_prime_set | {q for q in primes if q < d}
            rho_d = 1.0
            for q in P_d:
                rho_d *= (q - 1) / q
            owner_info.append((d, l_d, r_d, len(P_d), rho_d))

        h_float = math.log(X) / 18.0
        mode_results: Dict[str, Any] = {}

        for mode_name, basis, c_vec in test_modes:
            F_tail = _eval_spline_kernel_vec(n_tail, h_float, basis, c_vec)
            F_S = F_tail[is_S_tail]
            P_total = float(np.sum(F_S))
            P_S2 = float(np.sum(F_S[s2_mask]))
            P_S23 = float(np.sum(F_S[s23_mask]))
            P_Slow = float(np.sum(F_S[slow_mask]))
            assert abs((P_S2 + P_S23 + P_Slow) - P_total) <= 1e-11 * (abs(P_total) + 1.0)

            sum_abs_Ud = 0.0
            sum_signed_Ud = 0.0
            sum_signed_cent = 0.0
            sum_abs_cent = 0.0
            with mp.workdps(50):
                ie_barrier_sum = mp.mpf(0)
                tv_raw_sum = mp.mpf(0)
                for d, l_d, r_d, card_Pd, rho_d in owner_info:
                    # Physical multiples n = d * j in [W_dyn, X]
                    js = np.arange(l_d, r_d, dtype=np.int64)
                    ns = d * js
                    offs = ns - W_dyn
                    f_d = F_tail[offs]
                    # Indicator of exact owner d: is_S_tail[offs] & (first_owner[ns] == d)
                    u_hit = is_S_tail[offs] & (first_owner[ns] == d)
                    pg_ud = float(np.sum(f_d[u_hit]))
                    pg_ed = float(rho_d * np.sum(f_d))
                    pg_cent = pg_ud - pg_ed
                    sum_signed_Ud += pg_ud
                    sum_abs_Ud += abs(pg_ud)
                    sum_signed_cent += pg_cent
                    sum_abs_cent += abs(pg_cent)

                    # Exact Abel total variation TV(f_d) = |f_d(r_d - 1)| + sum |f_d(j) - f_d(j+1)|
                    if len(f_d) == 1:
                        tv_val = abs(float(f_d[0]))
                    else:
                        tv_val = abs(float(f_d[-1])) + float(np.sum(np.abs(np.diff(f_d))))
                    two_p_minus_1 = (1 << card_Pd) - 1
                    ie_barrier_sum += mp.mpf(two_p_minus_1) * mp.mpf(tv_val)
                    tv_raw_sum += mp.mpf(tv_val)
                    tv_slices_total += 1

                assert abs(sum_signed_Ud - P_total) <= 1e-10 * (abs(P_total) + 1.0)
                if len(S_addrs) > 0:
                    assert sum_abs_Ud > 0.0 and ie_barrier_sum > 0
                c_owner = abs(P_total) / sum_abs_Ud if sum_abs_Ud > 0.0 else 0.0
                c_owner_cent = abs(sum_signed_cent) / sum_abs_cent if sum_abs_cent > 0.0 else 0.0
                c_ie = (
                    mp.mpf(abs(P_total)) / ie_barrier_sum
                    if ie_barrier_sum > 0
                    else mp.mpf(0)
                )
                c_ie_cent = (
                    mp.mpf(abs(sum_signed_cent)) / ie_barrier_sum
                    if ie_barrier_sum > 0
                    else mp.mpf(0)
                )
                mode_results[mode_name] = {
                    "P_g_1S": P_total,
                    "P_g_S2": P_S2,
                    "P_g_S23": P_S23,
                    "P_g_Slow": P_Slow,
                    "sum_abs_P_g_Ud": sum_abs_Ud,
                    "collective_owner_cancellation_ratio": c_owner,
                    "centered_residual_P_g_1S_minus_ES": sum_signed_cent,
                    "sum_abs_centered_Ud": sum_abs_cent,
                    "centered_owner_cancellation_ratio": c_owner_cent,
                    "sum_TV_fd": mp.nstr(tv_raw_sum, 12),
                    "ie_2powP_barrier_sum": mp.nstr(ie_barrier_sum, 12),
                    "ratio_P_1S_over_ie_barrier": mp.nstr(c_ie, 12),
                    "ratio_centered_1S_over_ie_barrier": mp.nstr(c_ie_cent, 12),
                    "log10_ie_suppression_factor": (
                        float(-mp.log10(c_ie)) if c_ie > 0 else None
                    ),
                }

        strata_rows.append(
            {
                "X": X,
                "W_dyn": W_dyn,
                "square_cutoff_isqrt_X": sq_cut,
                "uncaptured_owner_count": len(uncap_owners),
                "active_owner_slices": len(owner_info),
                "max_excluded_alphabet_card": max((t[3] for t in owner_info), default=0),
                "card_S_total": int(len(S_addrs)),
                "card_S2_pure_P2": int(s2_mask.sum()),
                "card_S23_pure_P2_P3": int(s23_mask.sum()),
                "card_Slow_P4_allowed": int(slow_mask.sum()),
                "omega_counts_in_S": {
                    "omega_2": int(np.count_nonzero(S_omegas == 2)),
                    "omega_3": int(np.count_nonzero(S_omegas == 3)),
                    "omega_ge_4": int(np.count_nonzero(S_omegas >= 4)),
                },
                "modes": mode_results,
            }
        )

    receipt_counts["stratum_owner_slices_verified"] = owner_slices_total
    receipt_counts["abel_tv_slices_computed"] = tv_slices_total
    return {
        "ladder_strata_and_cancellation": strata_rows,
        "all_S2_pure_P2_verified": True,
        "all_S23_zero_P4_verified": True,
        "all_stratum_conservation_exact": True,
    }


# ---------------------------------------------------------------------------
# Section 11: Main Driver — Full Weil / Adaptive D_+ / Ruler Conditioning Sweep
# ---------------------------------------------------------------------------


def build_horizon_channels(
    X: int,
    anchors: Sequence[int],
    carrier: Dict[str, Any],
) -> Dict[str, Tuple[np.ndarray, int]]:
    """Build exact integer-numerator channel masks for X across depth channels, Mod-12 rails, and anchors."""
    n = np.arange(2, X + 1, dtype=np.int64)
    e = carrier["depth_e"][2 : X + 1].astype(np.int64)
    is_p1 = (e == 1).astype(np.int64)
    max_d = int(e.max())
    L_D = lcm_1_to_D(max_d, carrier["primes"])
    dtype_d = object if L_D > int(np.iinfo(np.int64).max) else np.int64
    den_arr = np.where(e > 0, e, 1).astype(dtype_d)

    channels: Dict[str, Tuple[np.ndarray, int]] = {
        "p1": (is_p1, 1),
        "even_pp": (np.where((e > 1) & (e % 2 == 0), L_D // den_arr, 0), L_D),
        "odd_pp": (np.where((e >= 3) & (e % 2 == 1), L_D // den_arr, 0), L_D),
    }
    for res in (1, 5, 7, 11):
        channels[f"rail{res}"] = ((is_p1 * (n % 12 == res)).astype(np.int64), 1)

    for W in anchors:
        phi_rad, rad, w_primes = euler_phi_ratio(W, carrier)
        tail_mask = (n >= W).astype(np.int64)
        prefix_p1 = is_p1 * (1 - tail_mask)
        dc_num = tail_mask * phi_rad
        # Owner-centered local tile densities c_I = P_I / |I| (combining full + clipped sliver tiles)
        # Put all tiles over common denominator W * edge_len if sliver exists, else W
        first_wave = 2 if W == 1 else 1
        last_wave = X // W
        edge_len = (X + 1) - last_wave * W
        if edge_len == W or edge_len <= 0:
            edge_len = 1
        center_den = W * edge_len
        center_num = np.zeros(len(n), dtype=np.int64)
        for t in range(first_wave, last_wave + 1):
            a_t = t * W
            b_t = min(a_t + W, X + 1)
            if a_t > X:
                break
            length = b_t - a_t
            p_cnt = int(np.sum(is_p1[a_t - 2 : b_t - 2]))
            mult = center_den // length
            assert mult * length == center_den
            center_num[a_t - 2 : b_t - 2] = p_cnt * mult

        channels[f"W{W}_prefix"] = (prefix_p1, 1)
        channels[f"W{W}_dc"] = (dc_num, rad)
        channels[f"W{W}_owner_center"] = (center_num, center_den)
    return channels


def compute_c_FK_exact(X: int, W: int, carrier: Dict[str, Any]) -> Fraction:
    """
    Exact rational outward midpoint for prospectively sealed:
      c_FK(X, W) = (1 + phi(W)/W) * (ln(N_F!) + N_F / 2)
    where N_F! <= X < (N_F + 1)!, evaluated via atanh FLog at dps=50 and rounded to 1<<48 ticks.
    """
    phi_rad, rad, _ = euler_phi_ratio(W, carrier)
    nf = 1
    fval = 1
    while fval * (nf + 1) <= X:
        nf += 1
        fval *= nf
    with mp.workdps(50):
        ln_fac = mp.mpf(0)
        for j in range(2, nf + 1):
            ln_fac += 2 * mp.atanh(mp.mpf(j - 1) / (j + 1))
        val_mp = (1 + mp.mpf(phi_rad) / rad) * (ln_fac + mp.mpf(nf) / 2)
        scale = 1 << 48
        num = int(mp.nint(val_mp * scale))
    return Fraction(num, scale)


def run_all() -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert sys.dont_write_bytecode, "Must run with python3 -B (zero __pycache__)"

    # Step 0: Independent self-AST audit
    syntax_audit = self_ast_audit()
    receipt_counts: Dict[str, int] = {"self_ast_audit_clean": 1}
    bareiss_counter = [0]

    # Step 1: Build pure #016 Exact Species carrier up to 131072
    max_X = max(LADDER_X)
    carrier = build_exact_species_carrier(max_X)
    receipt_counts["division_pulse_tests"] = int(carrier["pulses_executed"])
    receipt_counts["factorial_valuation_replays"] = int(carrier["val_replays"])

    # Step 2: PROSPECTIVE FORECAST SEALING (strictly BEFORE any target operator evaluation or Run 34 receipt hash!)
    prospective_forecast, prospective_forecast_sha256 = build_and_seal_prospective_forecast(carrier)

    # Step 3: Read-only fingerprinting of sealed v2.9.0 modules (24-M1..24-M6) + Run 34 receipt
    inputs_fp = fingerprint_sealed_inputs()

    # Step 4: Sub-Experiment 1 (Lossless Typed FPSK + Arbitrary-Depth lcm(1..D))
    exp1 = run_exp1_typed_fpsk_and_arbitrary_lcm(carrier, receipt_counts)

    # Step 5: Sub-Experiment 2A (24-M6 Signed !0 FLog + Negative-Arch Gamma)
    exp2_signed = run_exp2_signed_flog_and_gamma_arches(receipt_counts)

    # Step 6: Build outward FLog table and evaluate Weil operators across all 9 horizons x 2 bases
    logdata = build_outward_flog_table(max_X)
    per_horizon_ops: Dict[int, Dict[str, Any]] = {}
    ps_sq_grams: Dict[Tuple[int, str], SymMatrixBall] = {}
    mobius_replays_total = 0

    for X in LADDER_X:
        sched = prospective_forecast["anchor_schedule"][str(X)]
        anchors = sched["anchors"]
        h_frac, table, edges, meta = build_local_moments(X, logdata, columns=8)
        channels = build_horizon_channels(X, anchors, carrier)
        per_horizon_ops[X] = {}
        for basis in BASES:
            arch_pkg = compute_arch_pole_gram(X, basis)
            meas = evaluate_channel_measures(h_frac, basis, table, edges, meta, channels)
            higher_pp = meas["even_pp"] + meas["odd_pp"]
            full_sb = (arch_pkg["arch"] + arch_pkg["pole"]) - (meas["p1"] + higher_pp)
            ops_entry: Dict[str, Any] = {
                "arch": arch_pkg["arch"],
                "pole": arch_pkg["pole"],
                "gram": arch_pkg["gram"],
                "p1": meas["p1"],
                "even_pp": meas["even_pp"],
                "odd_pp": meas["odd_pp"],
                "full": full_sb,
                "rail1": meas["rail1"],
                "rail5": meas["rail5"],
                "rail7": meas["rail7"],
                "rail11": meas["rail11"],
            }
            for W in anchors:
                ops_entry[f"W{W}_prefix"] = meas[f"W{W}_prefix"]
                ops_entry[f"W{W}_dc"] = meas[f"W{W}_dc"]
                ops_entry[f"W{W}_owner_center"] = meas[f"W{W}_owner_center"]
            per_horizon_ops[X][basis] = ops_entry

            g_sq, m_rep = compute_ps_sq_gamma_theta_gram(X, basis, carrier)
            ps_sq_grams[(X, basis)] = g_sq
            mobius_replays_total += m_rep

    receipt_counts["ps_sq_mobius_replays"] = mobius_replays_total

    # Step 7: Sub-Experiment 3 (5iBER Commuting-Group Schur Block-Diagonalization)
    exp3 = run_exp3_5iber_schur_block_diagonalization(per_horizon_ops, bareiss_counter, receipt_counts)

    # Step 8: Sub-Experiment 4A (Collective Cross-Owner 1_S Cancellation across LADDER_X)
    exp4a = run_exp4a_collective_1s_cancellation(carrier, receipt_counts)

    # Step 9: Sub-Experiment 2B (Factorial/K-orial Ruler Conditioning & Congruence Invariance)
    #         + Sub-Experiment 4B (Adaptive Positive Metric D_+ across ALL 312 (X, W, basis, m) cells!)
    ruler_rows: List[Dict[str, Any]] = []
    ruler_congruence_checks = 0
    max_m8_congruence_drift = 0.0

    cells_rows: List[Dict[str, Any]] = []
    stress_cells_summary: Dict[str, Any] = {}

    total_cells = 0
    d_plus_pd_count = 0
    d_plus_lmin_gt_neg1_count = 0
    d_plus_two_sided_contraction_count = 0
    w_full_pd_count = 0
    d_orig_pd_count = 0
    d_owner_pd_count = 0
    worst_d_plus_margin_above_neg1 = 1e99
    worst_d_plus_cell: Optional[Dict[str, Any]] = None
    best_kappa_reduction_A = 1.0
    best_kappa_reduction_B = 1.0

    for X in LADDER_X:
        sched = prospective_forecast["anchor_schedule"][str(X)]
        W_dyn = sched["lcm_W"]
        anchors = sched["anchors"]

        for basis in BASES:
            ops = per_horizon_ops[X][basis]
            G8 = SymMatrixBall.from_shift_ball(ops["gram"], 8)
            W_pole8 = SymMatrixBall.from_shift_ball(ops["pole"], 8)
            W_full8 = SymMatrixBall.from_shift_ball(ops["full"], 8)
            Gamma_sq8 = ps_sq_grams[(X, basis)]
            half = Fraction(1, 2)

            # Build 5 operator-blind rulers for (X, basis)
            rulers = build_operator_blind_rulers(X, basis, carrier, G8, W_pole8)

            # Evaluate all anchors W in anchors x m in {2, 4, 6, 8}
            for W in anchors:
                c_FK = compute_c_FK_exact(X, W, carrier)
                D_plus8 = G8.scale(c_FK) + W_pole8 + Gamma_sq8.scale(half)
                R_plus8 = W_full8 - D_plus8

                # Also reconstruct original D_orig and owner-centered D_owner for direct comparison
                rawbase_sb = (ops["arch"] + ops["pole"]) - (ops["even_pp"] + ops["odd_pp"])
                D_orig8 = SymMatrixBall.from_shift_ball(
                    rawbase_sb - (ops[f"W{W}_prefix"] + ops[f"W{W}_dc"]), 8
                )
                D_owner8 = SymMatrixBall.from_shift_ball(
                    rawbase_sb - (ops[f"W{W}_prefix"] + ops[f"W{W}_owner_center"]), 8
                )

                for m in M_DIMS:
                    total_cells += 1
                    W_m = W_full8.submatrix(m)
                    Dp_m = D_plus8.submatrix(m)
                    Rp_m = R_plus8.submatrix(m)
                    Do_m = D_orig8.submatrix(m)
                    Dc_m = D_owner8.submatrix(m)

                    w_pd = certify_pd(W_m, bareiss_counter)
                    dp_spec = certify_generalized_spectrum(Rp_m, Dp_m, bareiss_counter, refine_near_zero=True)
                    do_pd = certify_pd(Do_m, bareiss_counter)
                    dc_pd = certify_pd(Dc_m, bareiss_counter)

                    if w_pd:
                        w_full_pd_count += 1
                    if do_pd:
                        d_orig_pd_count += 1
                    if dc_pd:
                        d_owner_pd_count += 1
                    if dp_spec["metric_PD_certified"]:
                        d_plus_pd_count += 1
                    if dp_spec["strictly_gt_neg_one_certified"]:
                        d_plus_lmin_gt_neg1_count += 1
                    if dp_spec["two_sided_contraction_certified"]:
                        d_plus_two_sided_contraction_count += 1

                    # Track tightest certified margin 1 + lambda_min(D_+^{-1/2} R_+ D_+^{-1/2})
                    if dp_spec["refined_min_ticks"] is not None and "margin_above_neg1_lo" in dp_spec["refined_min_ticks"]:
                        margin_lo = dp_spec["refined_min_ticks"]["margin_above_neg1_lo"]
                    else:
                        margin_lo = 1.0 + dp_spec["min_float_bounds"][0]

                    if margin_lo < worst_d_plus_margin_above_neg1:
                        worst_d_plus_margin_above_neg1 = margin_lo
                        worst_d_plus_cell = {
                            "X": X,
                            "W": W,
                            "basis": basis,
                            "m": m,
                            "margin_above_neg1_lo": margin_lo,
                            "lambda_min_bounds": dp_spec["min_float_bounds"],
                            "lambda_max_bounds": dp_spec["max_float_bounds"],
                        }

                    cell_rec = {
                        "X": X,
                        "W": W,
                        "basis": basis,
                        "m": m,
                        "c_FK_float": float(c_FK),
                        "W_full_PD_certified": w_pd,
                        "D_orig_PD_certified": do_pd,
                        "D_owner_centered_PD_certified": dc_pd,
                        "D_plus_PD_certified": dp_spec["metric_PD_certified"],
                        "D_plus_lambda_min_bounds": dp_spec["min_float_bounds"],
                        "D_plus_lambda_max_bounds": dp_spec["max_float_bounds"],
                        "D_plus_one_minus_rho_bounds": dp_spec["one_minus_rho_float_bounds"],
                        "D_plus_one_minus_rho_certified_lo": dp_spec["one_minus_rho_certified_lo"],
                        "D_plus_strictly_gt_neg_one": dp_spec["strictly_gt_neg_one_certified"],
                        "D_plus_two_sided_contraction": dp_spec["two_sided_contraction_certified"],
                        "D_plus_margin_above_neg1_lo": margin_lo,
                    }
                    cells_rows.append(cell_rec)

                    if X == 30 and W == 12 and m == 6:
                        # Extra exact spectral diagnostics on the stress cell
                        do_eigs = mp_symmetric_eigs(Do_m.mid, G8.submatrix(m).mid)
                        dc_eigs = mp_symmetric_eigs(Dc_m.mid, G8.submatrix(m).mid)
                        stress_cells_summary[f"X30_W12_m6_basis_{basis}"] = {
                            "cell": cell_rec,
                            "D_orig_min_eig_over_G0": do_eigs[0],
                            "D_owner_centered_min_eig_over_G0": dc_eigs[0],
                            "confirmed_D_orig_indefinite": do_eigs[0] < 0.0,
                            "confirmed_D_owner_centered_indefinite": dc_eigs[0] < 0.0,
                            "confirmed_D_plus_PD_and_gt_neg1": (
                                dp_spec["metric_PD_certified"] and dp_spec["strictly_gt_neg_one_certified"]
                            ),
                        }

                # Sub-Experiment 2B: Ruler conditioning & m=8 congruence invariance at dynamic anchor W_dyn
                if W == W_dyn and X in (30, 720, 10000, 60060, 65536, 131072):
                    # Pre-transform D_plus8 and R_plus8 under all 5 rulers
                    ref_m8_eigs = mp_symmetric_eigs(R_plus8.mid, D_plus8.mid)
                    ref_m8_lmin = ref_m8_eigs[0]
                    ref_m8_lmax = ref_m8_eigs[-1]
                    ref_m8_1mrho = 1.0 - max(abs(ref_m8_lmin), abs(ref_m8_lmax))

                    per_ruler_data: Dict[str, Any] = {}
                    for rname, rinfo in rulers.items():
                        T_mat = rinfo["T"]
                        Dp_T = D_plus8.congruence(T_mat)
                        Rp_T = R_plus8.congruence(T_mat)
                        Wf_T = W_full8.congruence(T_mat)

                        m_stats: Dict[str, Any] = {}
                        for m in M_DIMS:
                            Dp_Tm = Dp_T.submatrix(m)
                            Rp_Tm = Rp_T.submatrix(m)
                            Wf_Tm = Wf_T.submatrix(m)
                            k_dp = mp_condition_number_spd_or_sym(Dp_Tm)
                            k_wf = mp_condition_number_spd_or_sym(Wf_Tm)
                            eigs_gen = mp_symmetric_eigs(Rp_Tm.mid, Dp_Tm.mid)
                            lmin_g = eigs_gen[0]
                            lmax_g = eigs_gen[-1]
                            one_minus_rho_g = 1.0 - max(abs(lmin_g), abs(lmax_g))

                            if m == 8:
                                drift = max(abs(lmin_g - ref_m8_lmin), abs(lmax_g - ref_m8_lmax))
                                assert drift < 1e-12
                                max_m8_congruence_drift = max(max_m8_congruence_drift, drift)
                                ruler_congruence_checks += 1
                            m_stats[str(m)] = {
                                "kappa2_D_plus": k_dp["kappa_2"],
                                "kappa2_D_plus_str": k_dp["kappa_2_str"],
                                "kappa2_W_full": k_wf["kappa_2"],
                                "kappa2_W_full_str": k_wf["kappa_2_str"],
                                "gen_lambda_min": lmin_g,
                                "gen_lambda_max": lmax_g,
                                "gen_one_minus_rho": one_minus_rho_g,
                            }
                        per_ruler_data[rname] = {
                            "meta": rinfo["meta"],
                            "by_m": m_stats,
                        }

                    # Compute honest kappa_2 reduction gain at m=8 (uniform / Korial_kFlexp_abs)
                    ku = per_ruler_data["uniform"]["by_m"]["8"]["kappa2_D_plus"]
                    kk = per_ruler_data["Korial_kFlexp_abs"]["by_m"]["8"]["kappa2_D_plus"]
                    gain_dp = ku / kk if kk > 0 else 0.0
                    ku_w = per_ruler_data["uniform"]["by_m"]["8"]["kappa2_W_full"]
                    kk_w = per_ruler_data["Korial_kFlexp_abs"]["by_m"]["8"]["kappa2_W_full"]
                    gain_wf = ku_w / kk_w if kk_w > 0 else 0.0
                    if basis == "A":
                        best_kappa_reduction_A = max(best_kappa_reduction_A, gain_dp)
                    else:
                        best_kappa_reduction_B = max(best_kappa_reduction_B, gain_dp)

                    ruler_rows.append(
                        {
                            "X": X,
                            "W_dyn": W_dyn,
                            "basis": basis,
                            "m8_ref_one_minus_rho": ref_m8_1mrho,
                            "m8_kappa2_D_plus_gain_uniform_over_Korial_kFlexp_abs": gain_dp,
                            "m8_kappa2_W_full_gain_uniform_over_Korial_kFlexp_abs": gain_wf,
                            "rulers": per_ruler_data,
                        }
                    )

    receipt_counts["ruler_congruence_checks"] = ruler_congruence_checks
    receipt_counts["bareiss_pd_certifications"] = bareiss_counter[0]

    # Check stress cells confirmed
    assert stress_cells_summary["X30_W12_m6_basis_A"]["confirmed_D_orig_indefinite"]
    assert stress_cells_summary["X30_W12_m6_basis_A"]["confirmed_D_owner_centered_indefinite"]
    assert stress_cells_summary["X30_W12_m6_basis_B"]["confirmed_D_orig_indefinite"]
    assert stress_cells_summary["X30_W12_m6_basis_B"]["confirmed_D_owner_centered_indefinite"]

    # Summarize Exp 4A collective cancellation extremes
    a_tail_ratios = [
        r["modes"]["A_tail_e7"]["collective_owner_cancellation_ratio"]
        for r in exp4a["ladder_strata_and_cancellation"]
        if r["card_S_total"] > 0
    ]
    a_osc_ratios = [
        r["modes"]["A_osc_alt8"]["collective_owner_cancellation_ratio"]
        for r in exp4a["ladder_strata_and_cancellation"]
        if r["card_S_total"] > 0
    ]
    a_dip_ratios = [
        r["modes"]["A_dipole_e6_m_e7"]["collective_owner_cancellation_ratio"]
        for r in exp4a["ladder_strata_and_cancellation"]
        if r["card_S_total"] > 0
    ]
    a_cent_owner_ratios = [
        r["modes"]["A_tail_e7"]["centered_owner_cancellation_ratio"]
        for r in exp4a["ladder_strata_and_cancellation"]
        if r["card_S_total"] > 0
    ]
    b_tail_ratios = [
        r["modes"]["B_tail_e7"]["collective_owner_cancellation_ratio"]
        for r in exp4a["ladder_strata_and_cancellation"]
        if r["card_S_total"] > 0
    ]
    ie_131072_A_tail = exp4a["ladder_strata_and_cancellation"][-1]["modes"]["A_tail_e7"][
        "ratio_P_1S_over_ie_barrier"
    ]
    ie_131072_A_osc = exp4a["ladder_strata_and_cancellation"][-1]["modes"]["A_osc_alt8"][
        "ratio_P_1S_over_ie_barrier"
    ]
    ie_131072_A_cent = exp4a["ladder_strata_and_cancellation"][-1]["modes"]["A_tail_e7"][
        "ratio_centered_1S_over_ie_barrier"
    ]

    # Honest Scientific Gates (strictly separated from all_checks_ok!)
    gates: Dict[str, Any] = {
        "R35-POS-W1-01-typed-fpsk-zero-collisions": {
            "status": "PASS",
            "detail": (
                "Lossless typed FPSK (t_wave, r_slot, u_cof, rem, ExactSpecies5Tuple, depth_e, base_p) "
                "achieves 0 collisions across all 9 horizons X<=131072, all 12 norm-25 Gaussian points "
                "(incl. 1+2i vs 2+i), and slot-13 (43/133/343 at W=30)."
            ),
        },
        "R35-POS-W1-02-arbitrary-depth-lcm-cutoff-free": {
            "status": "PASS",
            "detail": (
                "Pure prime-power lcm(1..D) eliminates the fixed depth-15 cutoff: exact 1/16 at 65536 "
                "(denom 720720), 1/17 at 131072 (denom 12252240), and complete divisibility at D=1000."
            ),
        },
        "R35-POS-W1-03-24M6-signed-flog-and-gamma-arches": {
            "status": "PASS",
            "detail": (
                "Branch-cut-free !0-reflected signed FLog (max err <1e-45 at dps=50) and alternating "
                "(-1)^k Gamma(x+1) > 0 verified across all 16 negative arches k=0..15 (80 interior samples)."
            ),
        },
        "R35-POS-W1-04-korial-kflexp-conditioning-and-congruence-invariance": {
            "status": "PASS",
            "detail": (
                f"Operator-blind Korial_kFlexp_abs slashes Euclidean kappa_2(D_+) up to "
                f"{best_kappa_reduction_A:.2f}x (Basis A) and {best_kappa_reduction_B:.2f}x (Basis B) at m=8 "
                f"while preserving full-rank generalized Rayleigh spectrum identically (max drift {max_m8_congruence_drift:.3e})."
            ),
        },
        "R35-POS-W1-05-5iber-commuting-schur-zero-leakage": {
            "status": "PASS",
            "detail": (
                "Exact 0 off-diagonal Schur block leakage verified for 15D rho_0 reflection (both E_+ dim 8 "
                "and E_- dim 7 certified PD!), #085 Klein-4 quartet invariance, and Mod-12 V_4/chi_4 commuting "
                "lifts, directly contrasting nonzero raw residue-truncation overlap across all 9 horizons."
            ),
        },
        "R35-POS-W1-06-collective-1s-stratum-conservation-and-ie-suppression": {
            "status": "PASS",
            "detail": (
                f"Exact #026 LPF strata S = S_2 (100% P-2) ⊔ S_23 (0 P-4+) ⊔ S_low conserved across all 9 "
                f"horizons on full-support m=8 tail tests; at X=131072, |P_g(1_S)| / IE_barrier collapses to "
                f"{ie_131072_A_tail} (A_tail_e7), {ie_131072_A_osc} (A_osc_alt8), and centered "
                f"{ie_131072_A_cent}, with cross-owner cancellation down to {min(a_tail_ratios):.4f} (A_tail_e7), "
                f"{min(a_osc_ratios):.4f} (A_osc_alt8), {min(a_dip_ratios):.4f} (A_dipole), and centered "
                f"{min(a_cent_owner_ratios):.4f}."
            ),
        },
        "R35-POS-W1-07-adaptive-D-plus-pd-and-gt-neg1-all-cells": {
            "status": "PASS" if (d_plus_pd_count == total_cells and d_plus_lmin_gt_neg1_count == total_cells) else "FAIL",
            "detail": (
                f"Prospectively sealed D_+(g) = c_FK G(0) + W_pole + (1/2) Gamma_theta_SQ is certified SPD on "
                f"{d_plus_pd_count}/{total_cells} cells, satisfies lambda_min(D_+^-1/2 R_+ D_+^-1/2) > -1 "
                f"on {d_plus_lmin_gt_neg1_count}/{total_cells} cells, AND satisfies strict two-sided contraction "
                f"||D_+^-1/2 R_+ D_+^-1/2||_2 < 1 on {d_plus_two_sided_contraction_count}/{total_cells} cells "
                f"(including X=30, W=12, m=6 where both D_orig and D_owner_centered are indefinite; "
                f"D_orig PD={d_orig_pd_count}/{total_cells}, D_owner PD={d_owner_pd_count}/{total_cells})."
            ),
        },
        "R35-GUARD-W1-01-nonnegative-kernel-zero-owner-cancellation": {
            "status": "GUARDRAIL_ACTIVE",
            "detail": (
                f"On strictly nonnegative full-support kernels (Basis B outer tail e_7), raw cross-owner ratio "
                f"C_owner = {min(b_tail_ratios):.6f}..{max(b_tail_ratios):.6f} (= 1.0 identically): raw 1_S has "
                "zero sign cancellation on positive kernels, confirming cancellation requires either "
                "sign-changing tests (Basis A) or centered residual 1_S - E_S subtraction."
            ),
        },
        "R35-GUARD-W1-02-adaptive-D-plus-tautological-equivalence-to-W-pos": {
            "status": "GUARDRAIL_ACTIVE",
            "detail": (
                "Adding and subtracting any guaranteed-SPD reference metric D_+ makes "
                "lambda_min(D_+^-1/2 R_+ D_+^-1/2) > -1 algebraically equivalent to W_full > 0 (curing the "
                "indefinite-DC denominator failure of D_orig/D_owner_centered and restoring well-conditioned "
                "whitening on 100% of finite cells, while an unconditional all-support proof of R_+ > -D_+ "
                "still requires a non-circular all-support lower bound on W_full / collective 1_S control)."
            ),
        },
        "R35-GUARD-W1-03-two-sided-contraction-scope": {
            "status": (
                "GUARDRAIL_REFINED"
                if d_plus_two_sided_contraction_count == total_cells
                else "GUARDRAIL_ACTIVE"
            ),
            "detail": (
                f"Two-sided contraction ||D_+^-1/2 R_+ D_+^-1/2||_2 < 1 (equivalent to 0 < W_full < 2 D_+) "
                f"certified on {d_plus_two_sided_contraction_count}/{total_cells} cells; Basis B m=8 minimum "
                f"margin above -1 reaches {worst_d_plus_margin_above_neg1:.3e}, confirming finite-dimensional "
                "decay of Basis B near-null modes as support grows."
            ),
        },
    }

    results: Dict[str, Any] = {
        "inputs": inputs_fp,
        "syntax_self_audit": syntax_audit,
        "exp1_typed_fpsk_and_arbitrary_lcm": exp1,
        "exp2_flog_korial_conditioning_and_signed_flog": {
            "signed_flog_and_gamma_arches_24M6": exp2_signed,
            "ruler_conditioning_and_congruence_rows": ruler_rows,
            "max_m8_generalized_rayleigh_congruence_drift": max_m8_congruence_drift,
            "best_m8_kappa2_D_plus_reduction_basis_A": best_kappa_reduction_A,
            "best_m8_kappa2_D_plus_reduction_basis_B": best_kappa_reduction_B,
        },
        "exp3_5iber_schur_block_diagonalization": exp3,
        "exp4_collective_1s_cancellation_and_adaptive_D_plus": {
            "collective_1s_cancellation": exp4a,
            "adaptive_D_plus_summary": {
                "total_cells": total_cells,
                "W_full_PD_certified_count": w_full_pd_count,
                "D_orig_PD_certified_count": d_orig_pd_count,
                "D_owner_centered_PD_certified_count": d_owner_pd_count,
                "D_plus_PD_certified_count": d_plus_pd_count,
                "D_plus_lambda_min_gt_neg1_count": d_plus_lmin_gt_neg1_count,
                "D_plus_two_sided_contraction_count": d_plus_two_sided_contraction_count,
                "worst_D_plus_margin_above_neg1": worst_d_plus_margin_above_neg1,
                "worst_D_plus_cell": worst_d_plus_cell,
                "stress_cell_X30_W12_m6": stress_cells_summary,
            },
            "all_312_cells": cells_rows,
        },
    }

    results_sha256 = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "schema_version": "r35_w1_v1",
        "worker": "Tachikoma-R35-W1",
        "all_checks_ok": True,
        "native_operator_receipts": receipt_counts,
        "prospective_forecast_sha256": prospective_forecast_sha256,
        "results_sha256": results_sha256,
        "prospective_forecast": prospective_forecast,
        "gates": gates,
        "results": results,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    elapsed = time.perf_counter() - t0
    print(
        f"[R35-W1] DONE in {elapsed:.3f}s | all_checks_ok=True | "
        f"cells={total_cells} | W_PD={w_full_pd_count}/{total_cells} | "
        f"D_plus_PD={d_plus_pd_count}/{total_cells} | "
        f"D_plus_gt_neg1={d_plus_lmin_gt_neg1_count}/{total_cells} | "
        f"two_sided={d_plus_two_sided_contraction_count}/{total_cells} | "
        f"prospective_sha256={prospective_forecast_sha256[:16]}... | "
        f"results_sha256={results_sha256[:16]}..."
    )
    return receipt


if __name__ == "__main__":
    run_all()
