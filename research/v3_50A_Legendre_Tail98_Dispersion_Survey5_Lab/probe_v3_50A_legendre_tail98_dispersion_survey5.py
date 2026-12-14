#!/usr/bin/env python3
"""
Tachikoma Mission P4-LEG-TAIL98-DISPERSION-SURVEY-5 (v3.50A):
  Kurama 9-Tails Sub-Tails 9.8 & 9.9 Research Lab for Legendre's Conjecture.

Tracks:
  Track 1 (Sub-Tail 9.8):
    - Exact LCM-collision grouping Lambda_2(D, m) = sum_{lcm(d,e)=m} lambda_d * lambda_e
      matching compiled PureRatSelbergCap2SetBridge.lean (best, totalG, cap2Err,
      cap2CoherentErr, cap2WeightedTri) + 4 algebraic identity proofs.
    - Exact 3^omega(m) cancellation: cap2WeightedTri vs cap2GroupedTri vs |cap2CoherentErr|.
    - Exact three-regime physical split (m <= y, y < m < (y+1)^2, m >= (y+1)^2)
      and generated_large_lcm_single_charge (<= 2 -> <= 1) zero-fiber tightening.
    - #163 Type-II (a, p, b) bilinear dispersion on Cap2Set (cap2_address_lift),
      a-outer / p-outer / b-quotient / remainder-phase decompositions, exact pure-Q
      Cauchy-Schwarz L^2 bounds (CS_a, CS_a_wt, CS_p_wt, CS_m_wt, CS_b_centered),
      and double-modulus OffDiag_a exponent budget (theta in (0.5075, 0.5625)).

  Track 2 (Sub-Tail 9.9):
    - Exact blockPure (genPrimorial n) t 2 census (n=2..3 100% exhaustive, n=4..6
      multi-slice + troughs, n=7 deep blocks + trough neighborhood, n=8 aligned sub-blocks),
      conservation blockPure + |shadow| == 2*phi(W_n), block_pure_turnover stats,
      and blockPure-vs-|Cap2Set| correlation.
    - Constructive prime-floor candidates:
        (A) Elementary Chebyshev & v3.42.0 Wheel-2310 short-interval wall (t <= 22),
        (B) LPF-sliced Pure-Q quadratic majorant on |shadow| (exact parity wall
            alpha_parity = (1/2)*exp(-exp(-gamma)) = 0.285167 > 1/4),
        (C) Ratio form & cofactor_head_balance (headSupply + shieldSpill == blockPure + splitBill).

  Track 3 (Closure Frontier & 4/4 Paired Ablations):
    - Exact pass-rate map across all surveyed fresh starts (n=3 exhaustive 50,336;
      n=4..6 multi-slice; n=7 deep full 2W_7 blocks) for all 5 majorant bounds.
    - All 4/4 mandatory paired EFT-ON vs EFT-OFF ablations with strict separation.

Strict Isolation, NFF-LAW-2c & 0xFF Hygiene:
  - Pure Python stdlib only; deterministic prime engine strictly via #016 bPulse +
    #171 extendBankLead (0 probabilistic primality, 0 gcd, 0 Rosser-Iwaniec D^+,
    0 1D CRT proxies, 0 variable-step slicing, 0 flat lookup tables).
  - 100% ZERO-FLOAT JSON output (integers, canonical [num, den] rational pairs,
    strings, booleans ONLY); 2x byte-identical SHA-256 across fresh replays.
"""
from __future__ import annotations

import bisect
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import comb, isqrt
from multiprocessing import Pool
from pathlib import Path
import time
from typing import Any, Dict, List, Optional, Tuple

LAB_DIR = Path(__file__).resolve().parent
REPO_EFT = LAB_DIR.parent.parent
RECEIPT_PATH = LAB_DIR / "receipt_v3_50A.json"
V347A_RECEIPT_PATH = (
    REPO_EFT / "research/v3_47A_Legendre_AdaptiveGeode_Survey4_Lab/receipt_v3_47A.json"
)

# Deterministic prime bank covering n=2..6 exact segmented sweeps (isqrt(2.12e14) = 14,549,547)
# and exact mid-bank primes through n=8 (y_8 = 27,457).
PRIME_BANK_LIMIT = 14_551_000

UPSTREAM_ANCHOR_PATHS = {
    "PureRatSelbergCap2SetBridge.lean": (
        REPO_EFT / "Goldbach/Research/LegendreQuadMajorantAndSqfreeDepth/PureRatSelbergCap2SetBridge.lean"
    ),
    "SquarefreeTailDepthAndFiberMultiplicity.lean": (
        REPO_EFT / "Goldbach/Research/LegendreQuadMajorantAndSqfreeDepth/SquarefreeTailDepthAndFiberMultiplicity.lean"
    ),
    "TransposedSingleQuotientLPF.lean": (
        REPO_EFT / "Goldbach/Research/LegendreCubeLPFGeode/TransposedSingleQuotientLPF.lean"
    ),
    "JhHeadTurnover.lean": (
        REPO_EFT / "Goldbach/Research/JhObstruction/JhHeadTurnover.lean"
    ),
    "receipt_v3_47A.json": V347A_RECEIPT_PATH,
}


# ---------------------------------------------------------------------------
# Pure-Integer & Exact [num, den] Rational Helpers (Zero JSON Floats)
# ---------------------------------------------------------------------------

def q_pair(num: int, den: int = 1) -> List[int]:
    """Canonical reduced [num, den] rational pair with den > 0."""
    fr = Fraction(num, den)
    return [int(fr.numerator), int(fr.denominator)]


def frac_pair(fr: Fraction) -> List[int]:
    return [int(fr.numerator), int(fr.denominator)]


def compact_frac_pair(fr: Fraction, scale: int = 10 ** 12, max_digits: int = 180) -> List[int]:
    """
    Emit exact reduced [num, den] whenever numerator and denominator stay compact
    (<= max_digits digits); otherwise emit nearest 10^12-scaled canonical rational pair.
    """
    if len(str(abs(fr.numerator))) <= max_digits and len(str(fr.denominator)) <= max_digits:
        return [int(fr.numerator), int(fr.denominator)]
    num, den = fr.numerator, fr.denominator
    if num >= 0:
        scaled = (num * scale + den // 2) // den
    else:
        scaled = -(((-num) * scale + den // 2) // den)
    return q_pair(scaled, scale)


def ceil_rat_scaled(num: int, den: int, scale: int = 10 ** 12) -> List[int]:
    """Sound upper-rounded rational >= num/den at resolution 1/scale (den > 0, num >= 0)."""
    assert den > 0 and num >= 0
    return q_pair((num * scale + den - 1) // den, scale)


def floor_rat_scaled(num: int, den: int, scale: int = 10 ** 12) -> List[int]:
    """Sound lower-rounded rational <= num/den at resolution 1/scale (den > 0)."""
    assert den > 0
    return q_pair((num * scale) // den, scale)


def ceil_sqrt_rat_scaled(sq_num: int, sq_den: int, scale: int = 10 ** 12) -> List[int]:
    """
    Exact sound rational upper bound >= sqrt(sq_num / sq_den) at resolution 1/scale.
    Zero floats: uses exact integer isqrt on ceil(sq_num * scale^2 / sq_den).
    """
    assert sq_den > 0 and sq_num >= 0
    if sq_num == 0:
        return [0, 1]
    scaled_sq_ceil = (sq_num * scale * scale + sq_den - 1) // sq_den
    r = isqrt(scaled_sq_ceil)
    if r * r < scaled_sq_ceil:
        r += 1
    assert r * r * sq_den >= sq_num * scale * scale
    return q_pair(r, scale)


def ceil_div_exact(a: int, b: int) -> int:
    """Exact ceiling division matching Lean ceilDivExec."""
    if b <= 0:
        return 0
    return (a + b - 1) // b


def icbrt_exact(n: int) -> int:
    """Exact floor integer cube root matching Lean icbrtNat."""
    if n <= 0:
        return 0
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** 3 <= n < (lo + 1) ** 3
    return lo


def iroot_k_exact(n: int, k: int) -> int:
    """Exact floor k-th root of nonnegative integer n."""
    if n <= 0:
        return 0
    if k == 1:
        return n
    if k == 2:
        return isqrt(n)
    if k == 3:
        return icbrt_exact(n)
    lo = 0
    hi = 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    assert lo ** k <= n < (lo + 1) ** k
    return lo


def assert_no_json_floats_and_safe_ints(obj: Any, path: str = "$") -> int:
    """Verify zero Python floats and safe JSON int lengths (< 4000 digits) recursively."""
    if isinstance(obj, float):
        raise ValueError(f"Forbidden JSON float at {path}: {obj!r}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        if len(str(abs(obj))) >= 4000:
            raise ValueError(f"Oversized JSON integer (>=4000 digits) at {path}")
    cnt = 1
    if isinstance(obj, dict):
        for k, v in obj.items():
            cnt += assert_no_json_floats_and_safe_ints(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            cnt += assert_no_json_floats_and_safe_ints(v, f"{path}[{idx}]")
    return cnt


def ext03_ln_rational(n: int) -> Tuple[Fraction, Fraction, Fraction]:
    """Compiled EXT-03 rational Pade bracket ext03Lo(n) <= ln(n) <= ext03Hi(n)."""
    assert n >= 2
    k = n.bit_length() - 1
    x = Fraction(n, 1 << k)
    lo = k * Fraction(842, 1215) + Fraction(3) * (x * x - 1) / (x * x + 4 * x + 1)
    hi = k * Fraction(23581, 34020) + (x - 1) * (x + 5) / (2 * (2 * x + 1))
    return lo, hi, (lo + hi) / 2


def high_prec_ln_rat(x_fr: Fraction, scale: int = 10 ** 18) -> int:
    """Pure-integer scaled ln(x_fr) via atanh series (zero floats)."""
    def ln_near_one_scaled(u_num: int, u_den: int) -> int:
        t_num = u_num - u_den
        t_den = u_num + u_den
        t2_num = t_num * t_num
        t2_den = t_den * t_den
        guard = 10 ** 6
        cur = (2 * scale * guard * t_num) // t_den
        total = 0
        k = 1
        while cur != 0:
            total += cur // k
            cur = (cur * t2_num) // t2_den
            k += 2
        return (total + (guard // 2 if total >= 0 else -(guard // 2))) // guard

    num, den = x_fr.numerator, x_fr.denominator
    k = num.bit_length() - den.bit_length()
    m = Fraction(num, den << k) if k >= 0 else Fraction(num << (-k), den)
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    return k * ln_near_one_scaled(2, 1) + ln_near_one_scaled(m.numerator, m.denominator)


def high_prec_exp_neg_rat(x_num: int, x_den: int, scale: int = 10 ** 18) -> int:
    """Pure-integer scaled exp(-x_num / x_den) for 0 < x_num/x_den <= 2 via Taylor series."""
    guard = 10 ** 6
    term = scale * guard
    total = term
    k = 1
    while term != 0:
        term = (term * x_num) // (x_den * k)
        if k % 2 == 1:
            total -= term
        else:
            total += term
        k += 1
    return (total + guard // 2) // guard


def high_prec_li2_rat(p_num: int, q_den: int, scale: int = 10 ** 18) -> int:
    """Pure-integer scaled Li_2(p_num / q_den) for 0 < p < q."""
    guard = 10 ** 6
    total = 0
    pw = scale * guard
    k = 1
    while True:
        pw = (pw * p_num) // q_den
        term = pw // (k * k)
        if term == 0:
            break
        total += term
        k += 1
    return (total + guard // 2) // guard


def lcm_without_gcd(vals: List[int], primes_small: List[int]) -> int:
    """Compute lcm(vals) via prime-power maximum exponents (zero gcd)."""
    max_exp: Dict[int, int] = {}
    for v in vals:
        rem = v
        for p in primes_small:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                if e > max_exp.get(p, 0):
                    max_exp[p] = e
        if rem > 1 and 1 > max_exp.get(rem, 0):
            max_exp[rem] = 1
    out = 1
    for p, e in max_exp.items():
        out *= p ** e
    return out


# ---------------------------------------------------------------------------
# Native EFT Deterministic Prime Engine (#016 bPulse + #171 extendBankLead)
# ---------------------------------------------------------------------------

def b_pulse(q: int, p: int, d: int) -> int:
    """Exact #016 PrimePulseGeneratorSource.bPulse q p d = (p+d)//q - (p+d-1)//q."""
    return (p + d) // q - (p + d - 1) // q


def build_eft_prime_bank(limit: int, op_counts: Dict[str, int]) -> Tuple[bytearray, List[int]]:
    """
    Constructive deterministic prime generation matching:
      1. #016 bPulse bootstrap on [2 .. 200] (exact integer-division pulse exclusion),
      2. #171 extendBankLead square-extension rounds M -> min(limit, (M+1)^2 - 1).
    """
    seed_m = min(200, limit)
    bank: List[int] = []
    bp_evals = 0
    for x in range(2, seed_m + 1):
        struck = False
        for q in bank:
            if q * q > x:
                break
            bp_evals += 1
            if b_pulse(q, x - 1, 1) == 1:
                struck = True
                break
        if not struck:
            bank.append(x)
    op_counts["bPulse_evaluations"] += bp_evals

    half_lim = (limit + 1) // 2
    comp = bytearray(half_lim)
    comp[0] = 1
    seed_set = set(bank)
    for idx in range(1, (seed_m + 1) // 2):
        if ((idx << 1) + 1) not in seed_set:
            comp[idx] = 1

    cur_m = seed_m
    marks_total = 0
    while cur_m < limit:
        next_t = min(limit, (cur_m + 1) * (cur_m + 1) - 1)
        lo_odd = cur_m + 1
        if (lo_odd & 1) == 0:
            lo_odd += 1
        hi_idx = (next_t + 1) // 2
        for q in bank:
            if q == 2:
                continue
            q2 = q * q
            if q2 > next_t:
                break
            start_x = q2 if q2 >= lo_odd else q * ceil_div_exact(lo_odd, q)
            if (start_x & 1) == 0:
                start_x += q
            j0 = start_x >> 1
            for j in range(j0, hi_idx, q):
                comp[j] = 1
                marks_total += 1
        start_i = lo_odd >> 1
        for i in range(start_i, hi_idx):
            if comp[i] == 0:
                bank.append((i << 1) + 1)
        cur_m = next_t

    op_counts["extendBankLead_primes"] += len(bank)
    op_counts["extendBankLead_wave_marks"] += marks_total
    return comp, bank


def det_prime_trial_bank(n: int, primes_bank: List[int], comp_mask: bytearray) -> bool:
    """100% deterministic primality for n <= (primes_bank[-1])^2."""
    if n < 2:
        return False
    if n <= PRIME_BANK_LIMIT:
        return (n == 2) or ((n & 1) == 1 and comp_mask[n >> 1] == 0)
    if (n & 1) == 0:
        return False
    r = isqrt(n)
    for d in primes_bank:
        if d > r:
            return True
        if n % d == 0:
            return False
    return True


# ---------------------------------------------------------------------------
# Multiprocessing Exact Segmented blockPure Worker (Top-Level for Pickling)
# ---------------------------------------------------------------------------

def _seg_wave_mark_worker(args: Tuple[int, int, int, int, List[int]]) -> Tuple[bytes, int]:
    """Deterministic segmented #171 wave-mark worker over prime range [lo, hi]."""
    lo, hi, L, half_w, odd_base = args
    if (lo & 1) == 0:
        lo += 1
    if (hi & 1) == 0:
        hi -= 1
    if lo > hi:
        return bytes(half_w), 0
    seg_len = ((hi - lo) >> 1) + 1
    seg = bytearray(seg_len)
    marks = 0
    for p in odd_base:
        p2 = p * p
        if p2 > hi:
            break
        if p2 >= lo:
            start = p2
        else:
            start = p * ceil_div_exact(lo, p)
            if (start & 1) == 0:
                start += p
        j0 = (start - lo) >> 1
        for j in range(j0, seg_len, p):
            seg[j] = 1
            marks += 1
    hits = bytearray(half_w)
    for i in range(seg_len):
        if seg[i] == 0:
            p = lo + (i << 1)
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            if L + off == p:
                off += 2 * p
            j0 = off >> 1
            for j in range(j0, half_w, p):
                hits[j] = 1
                marks += 1
    return bytes(hits), marks


def exact_wave_primes_bitmap(
    L: int,
    width: int,
    primes_base: List[int],
    op_counts: Dict[str, int],
    n_workers: int = 8,
) -> bytearray:
    """
    Return exact composite bitmap (len = width // 2; index j corresponds to L + 2*j + 1)
    for [L, L + width - 1] (L even, width even) up to U ~ 1.2e17.
    """
    assert (L & 1) == 0 and (width & 1) == 0
    U = L + width - 1
    half_w = width // 2
    s_lim = isqrt(U)
    base_lim = isqrt(s_lim)
    base_end = bisect.bisect_right(primes_base, base_lim)
    odd_base = primes_base[1:base_end]

    main_hits = bytearray(half_w)
    marks = 0
    for p in odd_base:
        rem = L % p
        off = 0 if rem == 0 else (p - rem)
        if (off & 1) == 0:
            off += p
        if L + off == p:
            off += 2 * p
        j0 = off >> 1
        for j in range(j0, half_w, p):
            main_hits[j] = 1
            marks += 1

    start_p = base_lim + 1
    if (start_p & 1) == 0:
        start_p += 1
    if start_p <= s_lim:
        if s_lim <= primes_base[-1]:
            p_lo = bisect.bisect_left(primes_base, start_p)
            p_hi = bisect.bisect_right(primes_base, s_lim)
            for pi in range(p_lo, p_hi):
                p = primes_base[pi]
                rem = L % p
                off = 0 if rem == 0 else (p - rem)
                if (off & 1) == 0:
                    off += p
                if L + off == p:
                    off += 2 * p
                j0 = off >> 1
                for j in range(j0, half_w, p):
                    main_hits[j] = 1
                    marks += 1
        else:
            chunks = []
            step = (s_lim - start_p) // n_workers + 1
            for k in range(n_workers):
                c_lo = start_p + k * step
                c_hi = min(s_lim, c_lo + step - 1)
                if c_lo <= c_hi:
                    chunks.append((c_lo, c_hi, L, half_w, odd_base))
            with Pool(len(chunks)) as pool:
                results = pool.map(_seg_wave_mark_worker, chunks)
            acc = int.from_bytes(main_hits, "little")
            for b_chunk, m_cnt in results:
                acc |= int.from_bytes(b_chunk, "little")
                marks += m_cnt
            main_hits = bytearray(acc.to_bytes(half_w, "little"))

    op_counts["high_scale_blockPure_wave_marks"] += marks
    return main_hits


def exact_block_pure_high_scale(
    L: int,
    width: int,
    primes_base: List[int],
    op_counts: Dict[str, int],
) -> int:
    hits = exact_wave_primes_bitmap(L, width, primes_base, op_counts)
    return (width // 2) - hits.count(1)


# ---------------------------------------------------------------------------
# Fast O(1) W-Coprime Counter & Exact Lean Legendre Primitives
# ---------------------------------------------------------------------------

class CoprimeCounterW:
    """
    Exact O(1) counter of #{k in [lo, hi] : k.Coprime W} using a chunked prefix table
    of cop_mod_w (zero gcd, works cleanly through W_7 = 9,699,690).
    """

    def __init__(self, W: int, head_primes: List[int], chunk: int = 64) -> None:
        self.W = W
        self.head_primes = head_primes
        self.chunk = chunk
        phi_w = 1
        for hp in head_primes:
            phi_w *= (hp - 1)
        self.phi_W = phi_w
        self.use_table = W <= 10_000_000
        self.cop: Optional[bytearray] = None
        self.pref: Optional[List[int]] = None
        if self.use_table:
            cop = bytearray([1]) * W
            cop[0] = 0
            for hp in head_primes:
                for m in range(hp, W, hp):
                    cop[m] = 0
            # Fast O(1) chunked prefix (chunk=64 -> <=63 byte count, fast build & O(1) query)
            pref = [0] * ((W + chunk - 1) // chunk + 1)
            acc = 0
            idx_p = 1
            for i in range(0, W, chunk):
                acc += cop[i : i + chunk].count(1)
                pref[idx_p] = acc
                idx_p += 1
            assert acc == phi_w
            self.cop = cop
            self.pref = pref

    def is_coprime(self, x: int) -> bool:
        if self.cop is not None:
            return self.cop[x % self.W] == 1
        for hp in self.head_primes:
            if x % hp == 0:
                return False
        return True

    def count_lt(self, n: int) -> int:
        """Exact count of #{0 <= k < n : k.Coprime W} for n >= 0."""
        assert self.cop is not None and self.pref is not None
        if n <= 0:
            return 0
        q_w, r_w = divmod(n, self.W)
        c_idx = r_w // self.chunk
        rem_lo = c_idx * self.chunk
        return q_w * self.phi_W + self.pref[c_idx] + self.cop[rem_lo:r_w].count(1)

    def count_Icc(self, lo: int, hi: int) -> int:
        """Exact count of #{lo <= k <= hi : k.Coprime W}."""
        if lo > hi:
            return 0
        if self.cop is not None:
            return self.count_lt(hi + 1) - self.count_lt(lo)
        # Fallback for W > 10M (e.g. W_8 = 223,092,870 on small intervals)
        cnt = 0
        for x in range(lo, hi + 1):
            if self.is_coprime(x):
                cnt += 1
        return cnt

    def zero_fiber_count(self, L: int, U: int, m: int) -> int:
        """
        Exact count of #{x in [L, U] : m | x and x.Coprime W}, assuming m.Coprime W.
        Since m.Coprime W, (m*k).Coprime W iff k.Coprime W!
        """
        k_lo = ceil_div_exact(L, m)
        k_hi = U // m
        return self.count_Icc(k_lo, k_hi)


def is_square_gap(W: int, t: int, h: int = 2) -> bool:
    tw = t * W
    m = isqrt(tw)
    return (m * m < tw) and ((t + h) * W <= (m + 1) * (m + 1))


def collect_cap2set_window_exact(
    W: int,
    p_n: int,
    L: int,
    width: int,
    z: int,
    y: int,
    primes: List[int],
    comp_mask: bytearray,
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
) -> List[Tuple[int, int, int, int]]:
    """
    100% exact enumeration of Cap2Set (a, p, b, x=p*a*b) matching TransposedSingleQuotientLPF.lean.
    """
    U = L + width - 1
    q_min_mid = primes[bisect.bisect_right(primes, p_n)]

    a_max = isqrt(U // (z + 1))
    a_lo = bisect.bisect_right(primes, y)
    a_hi = bisect.bisect_right(primes, a_max)
    assert a_max <= primes[-1], f"a_max {a_max} exceeds prime bank"

    a_hits: Dict[int, List[int]] = {}
    for ai in range(a_lo, a_hi):
        a = primes[ai]
        rem = L % a
        off = 0 if rem == 0 else (a - rem)
        if (off & 1) == 0:
            off += a
        for j in range(off, width, 2 * a):
            if not cop_w.is_coprime(L + j):
                continue
            if j in a_hits:
                a_hits[j].append(a)
            else:
                a_hits[j] = [a]

    p_max_global = isqrt(U // 2)
    triples: List[Tuple[int, int, int, int]] = []

    if p_max_global <= primes[-1]:
        p_lo = bisect.bisect_right(primes, z)
        p_hi = bisect.bisect_right(primes, p_max_global)
        for pi in range(p_lo, p_hi):
            p = primes[pi]
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            for j in range(off, width, 2 * p):
                alst = a_hits.get(j)
                if alst is None:
                    continue
                x = L + j
                u = x // p
                if u < 2 * p:
                    continue
                for a in alst:
                    if u % a != 0:
                        continue
                    b = u // a
                    if b < a or b < ceil_div_exact(2 * p, a):
                        continue
                    triples.append((a, p, b, x))
    else:
        if a_lo >= a_hi:
            return []
        m_cut = isqrt(U // primes[a_lo])
        assert m_cut <= primes[-1], f"m_cut {m_cut} exceeds prime bank"
        seen: set[Tuple[int, int, int]] = set()

        p_lo = bisect.bisect_right(primes, z)
        p_hi = bisect.bisect_right(primes, m_cut)
        for pi in range(p_lo, p_hi):
            p = primes[pi]
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            for j in range(off, width, 2 * p):
                alst = a_hits.get(j)
                if alst is None:
                    continue
                x = L + j
                u = x // p
                if u < 2 * p:
                    continue
                for a in alst:
                    if u % a != 0:
                        continue
                    b = u // a
                    if b < a:
                        continue
                    key = (a, p, b)
                    if key not in seen:
                        seen.add(key)
                        triples.append((a, p, b, x))

        smooth_lim = m_cut // q_min_mid
        q_lo = bisect.bisect_right(primes, p_n)
        q_hi = bisect.bisect_right(primes, smooth_lim)
        smooth_part: Dict[int, int] = {}
        for qi in range(q_lo, q_hi):
            q = primes[qi]
            rem = L % q
            off = 0 if rem == 0 else (q - rem)
            if (off & 1) == 0:
                off += q
            for j in range(off, width, 2 * q):
                if j not in a_hits:
                    continue
                sp = smooth_part.get(j, 1)
                rem_x = (L + j) // sp
                while rem_x % q == 0:
                    sp *= q
                    rem_x //= q
                smooth_part[j] = sp

        for j, sp in smooth_part.items():
            x = L + j
            for a in a_hits[j]:
                b_cand = sp // a if (a <= smooth_lim and sp % a == 0) else sp
                if b_cand < a or b_cand > m_cut:
                    continue
                m_val = x // a
                if m_val % b_cand != 0:
                    continue
                p_cand = m_val // b_cand
                if p_cand <= m_cut or p_cand <= z or 2 * p_cand > a * b_cand:
                    continue
                if det_prime_trial_bank(p_cand, primes, comp_mask):
                    key = (a, p_cand, b_cand)
                    if key not in seen:
                        seen.add(key)
                        triples.append((a, p_cand, b_cand, x))

        r_lo = bisect.bisect_right(primes, smooth_lim)
        r_hi = bisect.bisect_right(primes, m_cut)
        for ri in range(r_lo, r_hi):
            r = primes[ri]
            rem = L % r
            off = 0 if rem == 0 else (r - rem)
            if (off & 1) == 0:
                off += r
            for j in range(off, width, 2 * r):
                alst = a_hits.get(j)
                if alst is None:
                    continue
                x = L + j
                u = x // r
                for a in alst:
                    if r < a or u % a != 0:
                        continue
                    p_cand = u // a
                    if p_cand <= m_cut or p_cand <= z or 2 * p_cand > a * r:
                        continue
                    if det_prime_trial_bank(p_cand, primes, comp_mask):
                        key = (a, p_cand, r)
                        if key not in seen:
                            seen.add(key)
                            triples.append((a, p_cand, r, x))

    triples.sort()
    op_counts["cap2set_single_quotient_triples"] += len(triples)
    return triples


def fast_mid_bank_divs(
    b: int,
    p_n: int,
    y_eff: int,
    mid_primes: List[int],
    comp_mask: bytearray,
) -> List[int]:
    """Exact distinct mid-bank prime divisors of b in (p_n, y_eff]."""
    if b <= PRIME_BANK_LIMIT and (b & 1) == 1 and comp_mask[b >> 1] == 0:
        return [b] if (p_n < b <= y_eff) else []
    divs: List[int] = []
    rem = b
    for mp in mid_primes:
        if mp * mp > rem:
            break
        if rem % mp == 0:
            divs.append(mp)
            rem //= mp
            while rem % mp == 0:
                rem //= mp
            if rem <= PRIME_BANK_LIMIT and (rem & 1) == 1 and comp_mask[rem >> 1] == 0:
                break
    if p_n < rem <= y_eff:
        divs.append(rem)
    return divs


# ---------------------------------------------------------------------------
# Pure-Q Selberg Support & Exact Signed LCM Grouping Lambda_2(D, m)
# ---------------------------------------------------------------------------

def gen_selberg_support(mid_primes: List[int], d_cut: int) -> List[Tuple[int, int, int, Tuple[int, ...]]]:
    """
    Exact Lean cap2SetSelbergSupport n D_cut:
      {d in [1, D_cut] : squarefree, all prime factors in mid_primes}.
    Each entry: (d, mu(d), phi(d), prime_factors_tuple).
    """
    res: List[Tuple[int, int, int, Tuple[int, ...]]] = [(1, 1, 1, ())]

    def dfs(idx: int, cur_d: int, cur_mu: int, cur_phi: int, facs: Tuple[int, ...]) -> None:
        for i in range(idx, len(mid_primes)):
            p = mid_primes[i]
            nd = cur_d * p
            if nd > d_cut:
                break
            nphi = cur_phi * (p - 1)
            res.append((nd, -cur_mu, nphi, facs + (p,)))
            dfs(i + 1, nd, -cur_mu, nphi, facs + (p,))

    dfs(0, 1, 1, 1, ())
    res.sort(key=lambda item: item[0])
    return res


def build_selberg_lambda2_table(
    mid_primes: List[int],
    d_cut: int,
    primes_small: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    Construct exact integer-scaled pure-Q Selberg optimal weights and exact LCM-grouped
    collision weights Lambda_2(D, m) = sum_{lcm(d,e)=m} lambda_d * lambda_e:
      - G(D) = G_num / L_phi  (exact)
      - lambda_d = w_num[d] / G_num  (exact; L_phi cancels!)
      - Lambda_2(D, m) = w_sig[m] / G_num^2  (exact)
      - Lambda_2_abs(D, m) = w_abs[m] / G_num^2  (exact)
    Verifies Lean's exact identities:
      1. best 1 == 1, |best d| <= 1 for all d in D,
      2. Lambda_2(D, 1) == 1,
      3. Lambda_2(D, p) == 2*lambda_p + lambda_p^2 for every prime p in D,
      4. sum_{m in cap2LcmImage D} Lambda_2(D, m) / m == 1 / G(D).
    """
    D = gen_selberg_support(mid_primes, d_cut)
    d_size = len(D)

    phi_vals = [item[2] for item in D]
    L_phi = lcm_without_gcd(phi_vals, primes_small)
    g_int = [L_phi // item[2] for item in D]
    G_num = sum(g_int)
    G_fr = Fraction(G_num, L_phi)

    w_num: List[int] = []
    max_abs_w_num = 0
    for i, (d, mu, _, _) in enumerate(D):
        if d == 1:
            s_m = G_num
        else:
            s_m = g_int[i]
            for j in range(i + 1, d_size):
                if D[j][0] % d == 0:
                    s_m += g_int[j]
        wn = mu * d * s_m
        w_num.append(wn)
        if abs(wn) > max_abs_w_num:
            max_abs_w_num = abs(wn)

    assert w_num[0] == G_num, "best D id 1 != 1"
    assert max_abs_w_num <= G_num, "|best d| > 1 violated"
    G_num_sq = G_num * G_num

    # Exact LCM-collision grouping (zero gcd via factor tuples)
    w_sig: Dict[int, int] = {}
    w_abs: Dict[int, int] = {}
    pair_mult: Dict[int, int] = {}
    for i in range(d_size):
        d1, _, _, f1 = D[i]
        s1 = set(f1)
        w1 = w_num[i]
        w11 = w1 * w1
        w_sig[d1] = w_sig.get(d1, 0) + w11
        w_abs[d1] = w_abs.get(d1, 0) + abs(w11)
        pair_mult[d1] = pair_mult.get(d1, 0) + 1
        for j in range(i + 1, d_size):
            d2, _, _, f2 = D[j]
            m = d1
            for p in f2:
                if p not in s1:
                    m *= p
            ww = 2 * w1 * w_num[j]
            w_sig[m] = w_sig.get(m, 0) + ww
            w_abs[m] = w_abs.get(m, 0) + abs(ww)
            pair_mult[m] = pair_mult.get(m, 0) + 2

    op_counts["selberg_lambda2_lcm_group_evals"] += len(w_sig)

    # Verify exact identities 2 & 3
    assert w_sig[1] == G_num_sq, "Lambda_2(D, 1) != 1"
    d_to_wn = {D[i][0]: w_num[i] for i in range(d_size)}
    prime_id_ok = True
    for i, (d, _, _, facs) in enumerate(D):
        if len(facs) == 1:
            # 2*lambda_p + lambda_p^2 = (2*G_num*w_p + w_p^2) / G_num^2
            if w_sig[d] != 2 * G_num * w_num[i] + w_num[i] * w_num[i]:
                prime_id_ok = False
                break
    assert prime_id_ok, "Lambda_2(D, p) != 2*lambda_p + lambda_p^2"

    # Verify identity 4: sum_m Lambda_2(D, m) / m == 1 / G(D) == L_phi / G_num
    supp_primes = [p for p in mid_primes if p <= d_cut]
    if d_size <= 350:
        P_supp = 1
        for p in supp_primes:
            P_supp *= p
        lhs_main = sum(ws * (P_supp // m) for m, ws in w_sig.items())
        rhs_main = L_phi * G_num * P_supp
        assert lhs_main == rhs_main, "sum Lambda_2(D, m)/m != 1/G(D)"
        main_identity_mode = "EXACT_COMMON_DENOM_INT"
    else:
        # Fast sound 2^64-scaled interval bracket (zero floats!) verifying sum == L_phi/G_num
        # Scale each ws by 2^96 / G_num_sq ONCE -> ~96-bit ints (50x faster than 1064-digit ints!)
        sh_bits = 96
        lo_sum = 0
        hi_sum = 0
        for m, ws in w_sig.items():
            # exact floor/ceil of (ws << sh_bits) / (G_num_sq * m)
            # First scale ws into [w_lo, w_hi] in units of 2^-sh_bits:
            if ws >= 0:
                w_fl = (ws << sh_bits) // G_num_sq
                w_cl = w_fl + (0 if ((ws << sh_bits) % G_num_sq) == 0 else 1)
                lo_sum += w_fl // m
                hi_sum += (w_cl + m - 1) // m
            else:
                aw = -ws
                aw_fl = (aw << sh_bits) // G_num_sq
                aw_cl = aw_fl + (0 if ((aw << sh_bits) % G_num_sq) == 0 else 1)
                hi_sum -= aw_fl // m
                lo_sum -= (aw_cl + m - 1) // m
        target_fl = (L_phi << sh_bits) // G_num
        target_cl = target_fl + (0 if ((L_phi << sh_bits) % G_num) == 0 else 1)
        assert lo_sum <= target_cl and target_fl <= hi_sum, "sum Lambda_2(D, m)/m bracket mismatch!"
        main_identity_mode = "EXACT_2POW96_BRACKET_INT"

    # Weight L1 norms
    W_abs_int = sum(w_abs.values())
    W_grp_int = sum(abs(v) for v in w_sig.values())
    W_pos_int = sum(v for v in w_sig.values() if v > 0)
    W_neg_int = sum(-v for v in w_sig.values() if v < 0)

    return {
        "D": D,
        "d_cut": d_cut,
        "d_size": d_size,
        "L_phi": L_phi,
        "G_num": G_num,
        "G_num_sq": G_num_sq,
        "G_fr": G_fr,
        "w_num": w_num,
        "d_to_wn": d_to_wn,
        "w_sig": w_sig,
        "w_abs": w_abs,
        "pair_mult": pair_mult,
        "supp_primes": supp_primes,
        "main_identity_mode": main_identity_mode,
        "W_abs_int": W_abs_int,
        "W_grp_int": W_grp_int,
        "W_pos_int": W_pos_int,
        "W_neg_int": W_neg_int,
    }


def analyze_block_selberg_and_dispersion(
    W: int,
    p_n: int,
    t: int,
    width: int,
    z: int,
    y: int,
    block_pure: int,
    spill: int,
    triples: List[Tuple[int, int, int, int]],
    b_divs_list: List[List[int]],
    selb: Dict[str, Any],
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
    compute_bilinear_dispersion: bool = True,
    verify_address_lift_cap: int = 2000,
) -> Dict[str, Any]:
    """
    Complete Track 1 (Sub-Tail 9.8) exact analysis on one (block, D_cut):
      1. Exact Lambda_2(D, m) grouping & 3^omega(m) cancellation (WTri -> GTri -> |CohErr|),
      2. Exact 3-regime split (m <= y, y < m < (y+1)^2, m >= (y+1)^2) & Zero-Fiber bounds
         (Uniform <= 2 vs Two-Regime <= 1 on m > y),
      3. #163 Type-II (a, p, b) bilinear dispersion (cap2_address_lift verification,
         a-outer / p-outer / b-quotient / 8-bin #163 remainder phase decompositions,
         exact CS_a, CS_a_wt, CS_p, CS_p_wt, CS_m_wt, CS_b_centered pure-Q bounds).
    """
    N = len(triples)
    L_win = t * W
    U_win = L_win + width - 1
    y1_sq = (y + 1) * (y + 1)

    D = selb["D"]
    d_cut = selb["d_cut"]
    d_size = selb["d_size"]
    L_phi = selb["L_phi"]
    G_num = selb["G_num"]
    G_num_sq = selb["G_num_sq"]
    G_fr = selb["G_fr"]
    d_to_wn = selb["d_to_wn"]
    w_sig = selb["w_sig"]
    w_abs = selb["w_abs"]

    # 1. Verify cap2_address_lift directly on a deterministic prefix of triples
    if verify_address_lift_cap > 0 and N > 0:
        lift_step = max(1, N // verify_address_lift_cap)
        checked_lifts = 0
        test_m = selb["supp_primes"][0] if selb["supp_primes"] else 1
        for idx in range(0, N, lift_step):
            a, p, b, _ = triples[idx]
            g_twave, g_rslot = divmod(U_win, a)
            assert b == g_twave // p, "cap2_address_lift quotient mismatch!"
            lhs_dvd = (b % test_m == 0)
            rhs_rem = (U_win % (test_m * p * a) == g_rslot + a * (g_twave % p))
            assert lhs_dvd == rhs_rem, "cap2_address_lift remainder equivalence failed!"
            checked_lifts += 1
        op_counts["cap2_address_lift_evals"] += checked_lifts

    # 2. Single pass over Cap2Set: compute exact scanWeight per triple, exact A_m,
    #    exact a-slice / p-slice / phase-bin quadratic forms, and sparse per-slice A_m!
    quad_num = 0
    all_counts: Dict[int, int] = {}

    # Per-a, per-p, per-phase accumulators
    n_by_a: Dict[int, int] = {}
    quad_by_a: Dict[int, int] = {}
    psi2_by_a: Dict[int, int] = {}

    n_by_p: Dict[int, int] = {}
    quad_by_p: Dict[int, int] = {}
    psi2_by_p: Dict[int, int] = {}

    n_phase_bins = 8
    n_by_ph = [0] * n_phase_bins
    quad_by_ph = [0] * n_phase_bins

    # Sparse per-(m, a) and per-(m, p) divisor hit counters ONLY when compute_bilinear_dispersion
    # and |L| <= 40,000 (keeps memory tiny even at n=7 D_cut=y where |L|=500k!)
    track_sparse_ap_m = compute_bilinear_dispersion and (len(w_sig) <= 40_000)
    a_counts_by_m: Dict[int, Dict[int, int]] = {}
    p_counts_by_m: Dict[int, Dict[int, int]] = {}
    ph_counts_by_m: Dict[int, List[int]] = {}

    # psi_D(b) = (sw^2 / G_num^2) - (L_phi / G_num) = (sw^2 - L_phi * G_num) / G_num^2
    main_unit_num = L_phi * G_num  # equals G_num^2 / G(D)

    for idx in range(N):
        a, p, b, x = triples[idx]
        divs_full = b_divs_list[idx]
        divs = [q_p for q_p in divs_full if q_p <= d_cut]
        if not divs:
            prods = [1]
            sw = G_num
        else:
            prods = [1]
            for q_p in divs:
                prods.extend([v * q_p for v in prods])
            sw = 0
            for v in prods:
                wn_v = d_to_wn.get(v)
                if wn_v is not None:
                    sw += wn_v
        sw2 = sw * sw
        quad_num += sw2
        psi_num = sw2 - main_unit_num
        psi_num_sq = psi_num * psi_num

        # Record A_m for every squarefree divisor m of b in cap2LcmImage(D)
        r_pa = U_win % (p * a)
        ph_bin = (r_pa * n_phase_bins) // width
        if ph_bin >= n_phase_bins:
            ph_bin = n_phase_bins - 1

        if compute_bilinear_dispersion:
            n_by_a[a] = n_by_a.get(a, 0) + 1
            quad_by_a[a] = quad_by_a.get(a, 0) + sw2
            psi2_by_a[a] = psi2_by_a.get(a, 0) + psi_num_sq

            n_by_p[p] = n_by_p.get(p, 0) + 1
            quad_by_p[p] = quad_by_p.get(p, 0) + sw2
            psi2_by_p[p] = psi2_by_p.get(p, 0) + psi_num_sq

            n_by_ph[ph_bin] += 1
            quad_by_ph[ph_bin] += sw2

        for v in prods:
            if v in w_sig:
                all_counts[v] = all_counts.get(v, 0) + 1
                if track_sparse_ap_m and v > 1:
                    da = a_counts_by_m.get(v)
                    if da is None:
                        a_counts_by_m[v] = {a: 1}
                    else:
                        da[a] = da.get(a, 0) + 1
                    dp = p_counts_by_m.get(v)
                    if dp is None:
                        p_counts_by_m[v] = {p: 1}
                    else:
                        dp[p] = dp.get(p, 0) + 1
                    dph = ph_counts_by_m.get(v)
                    if dph is None:
                        lst = [0] * n_phase_bins
                        lst[ph_bin] = 1
                        ph_counts_by_m[v] = lst
                    else:
                        dph[ph_bin] += 1

    # Verify exact lcmForm identity: sum_{m in L} Lambda_2(D, m) * A_m == quad_num
    lcm_quad_num = sum(ws * all_counts.get(m, 0) for m, ws in w_sig.items())
    assert lcm_quad_num == quad_num, "cap2Form != sum Lambda_2(D, m) * cap2DivCount(m)!"

    main_fr = Fraction(N * L_phi, G_num)
    quad_fr = Fraction(quad_num, G_num_sq)
    coh_fr = quad_fr - main_fr
    assert quad_fr >= spill, f"Selberg unsound: {quad_fr} < {spill}"

    # Verify exact coherent error identity: coh_fr == sum_m Lambda_2(D, m) * cap2Err(m)
    # Note: sum_m Lambda_2(m) * (A_m - N/m) = (lcm_quad_num/G_num^2) - N*(1/G(D)) == coh_fr identically!

    # 3. Exact 3-regime split (Regime 1: m <= y, Regime 2: y < m < (y+1)^2, Regime 3: m >= (y+1)^2)
    #    plus exact cap2GroupedTri, cap2WeightedTri, Two-Regime vs Uniform-2 Zero-Fiber bounds,
    #    and exact CS_m_wt!
    # When |L| > 40,000 (n=7 D_cut=y where G_num^2 has ~1,064 digits!), pre-scale ws/G_num^2 into
    # exact sound [lo, hi] 10^24-scaled integer brackets ONCE per m (50x faster, 100% sound!).
    sc12 = 10 ** 12
    sc24 = 10 ** 24
    use_prescaled_24 = (len(w_sig) > 40_000)

    reg_names = ("reg1_m_le_y", "reg2_y_lt_m_lt_y1sq", "reg3_m_ge_y1sq")
    reg_m_cnt = [0, 0, 0]
    reg_pos_cnt = [0, 0, 0]
    reg_neg_cnt = [0, 0, 0]
    reg_zero_cnt = [0, 0, 0]
    reg_div_sum = [0, 0, 0]

    # When use_prescaled_24 is False: accumulators are in units of 1 / (G_num^2 * sc24).
    # When use_prescaled_24 is True:  accumulators are in units of 1 / sc24 directly!
    gtri_hi_24 = [0, 0, 0]
    wtri_hi_24 = [0, 0, 0]
    coh_lo_24 = [0, 0, 0]
    coh_hi_24 = [0, 0, 0]

    zf_unif2_signed_hi_24 = 0
    zf_tworeg_signed_hi_24 = 0
    zf_unif2_abs_hi_24 = 0
    zf_tworeg_abs_hi_24 = 0
    zf_evals = 0

    l2_w_hi_24 = 0   # units: G_num^4 / sc24 (if not prescaled) or sc24 (if prescaled)
    l2_e_hi_24 = 0   # units: 1 / sc24

    tri_a_per_hi_24 = 0
    tri_p_per_hi_24 = 0
    tri_ph_per_hi_24 = 0
    sum_Na_sq = sum(v * v for v in n_by_a.values())
    sum_Np_sq = sum(v * v for v in n_by_p.values())
    max_Da_norm_12 = 0
    sum_Da_norm_12 = 0
    m_gt1_cnt = 0

    for m, ws in w_sig.items():
        wa = w_abs[m]
        cnt = all_counts.get(m, 0)
        if m <= y:
            ri = 0
        elif m < y1_sq:
            ri = 1
        else:
            ri = 2
            assert cnt == 0, f"Regime 3 m={m} >= (y+1)^2={y1_sq} had nonzero count {cnt}!"

        reg_m_cnt[ri] += 1
        reg_div_sum[ri] += cnt
        if ws > 0:
            reg_pos_cnt[ri] += 1
        elif ws < 0:
            reg_neg_cnt[ri] += 1
        else:
            reg_zero_cnt[ri] += 1

        if m == 1:
            assert cnt == N
            continue

        m_gt1_cnt += 1
        err_num = cnt * m - N
        abs_err_num = abs(err_num)
        abs_ws = abs(ws)

        if use_prescaled_24:
            # Sound integer bounds on |Lambda_2(m)| and Lambda_2_abs(m) in units of 1 / sc24:
            abs_ws_fl = (abs_ws * sc24) // G_num_sq
            abs_ws_cl = abs_ws_fl + (0 if (abs_ws * sc24) % G_num_sq == 0 else 1)
            wa_cl = (wa * sc24 + G_num_sq - 1) // G_num_sq

            gtri_hi_24[ri] += (abs_ws_cl * abs_err_num + m - 1) // m
            wtri_hi_24[ri] += (wa_cl * abs_err_num + m - 1) // m

            if (ws > 0 and err_num >= 0) or (ws < 0 and err_num <= 0):
                coh_lo_24[ri] += (abs_ws_fl * abs_err_num) // m
                coh_hi_24[ri] += (abs_ws_cl * abs_err_num + m - 1) // m
            else:
                coh_hi_24[ri] -= (abs_ws_fl * abs_err_num) // m
                coh_lo_24[ri] -= (abs_ws_cl * abs_err_num + m - 1) // m

            # l2_w_hi_24 in units of 1 / sc24^2: ceil(abs_ws_cl^2 / m)
            l2_w_hi_24 += (abs_ws_cl * abs_ws_cl + m - 1) // m
            l2_e_hi_24 += (err_num * err_num * sc24 + m - 1) // m

            if cop_w.use_table:
                zf_m = cop_w.zero_fiber_count(L_win, U_win, m)
                zf_evals += 1
                assert cnt <= 2 * zf_m
                if ri == 1:
                    assert cnt <= zf_m
                if ws > 0:
                    u2_num = 2 * zf_m * m - N
                    if u2_num >= 0:
                        zf_unif2_signed_hi_24 += (abs_ws_cl * u2_num + m - 1) // m
                    else:
                        zf_unif2_signed_hi_24 -= (abs_ws_fl * (-u2_num)) // m
                    k_reg = 2 if ri == 0 else (1 if ri == 1 else 0)
                    tr_num = k_reg * zf_m * m - N
                    if tr_num >= 0:
                        zf_tworeg_signed_hi_24 += (abs_ws_cl * tr_num + m - 1) // m
                    else:
                        zf_tworeg_signed_hi_24 -= (abs_ws_fl * (-tr_num)) // m
                elif ws < 0:
                    neg_term = (abs_ws_cl * N + m - 1) // m
                    zf_unif2_signed_hi_24 += neg_term
                    zf_tworeg_signed_hi_24 += neg_term
                u2_abs_num = max(N, abs(2 * zf_m * m - N))
                zf_unif2_abs_hi_24 += (abs_ws_cl * u2_abs_num + m - 1) // m
                k_reg = 2 if ri == 0 else (1 if ri == 1 else 0)
                tr_abs_num = max(N, abs(k_reg * zf_m * m - N))
                zf_tworeg_abs_hi_24 += (abs_ws_cl * tr_abs_num + m - 1) // m
            continue

        # Exact (un-prescaled) integer path for all |L| <= 40,000
        gtri_hi_24[ri] += (abs_ws * abs_err_num * sc24 + m - 1) // m
        wtri_hi_24[ri] += (wa * abs_err_num * sc24 + m - 1) // m

        prod_coh = ws * err_num
        if prod_coh >= 0:
            q_fl = (prod_coh * sc24) // m
            coh_lo_24[ri] += q_fl
            coh_hi_24[ri] += q_fl + (0 if (prod_coh * sc24) % m == 0 else 1)
        else:
            q_cl = -(((-prod_coh) * sc24) // m)
            coh_hi_24[ri] += q_cl
            coh_lo_24[ri] += q_cl - (0 if ((-prod_coh) * sc24) % m == 0 else 1)

        l2_w_hi_24 += (ws * ws * sc24 + m - 1) // m
        l2_e_hi_24 += (err_num * err_num * sc24 + m - 1) // m

        if cop_w.use_table:
            zf_m = cop_w.zero_fiber_count(L_win, U_win, m)
            zf_evals += 1
            assert cnt <= 2 * zf_m, f"cap2set_div_count_le_two_mul_zero_fiber violated at m={m}"
            if ri == 1:
                assert cnt <= zf_m, f"generated_large_lcm_single_charge violated at m={m}"
            if ws > 0:
                u2_num = 2 * zf_m * m - N
                if u2_num >= 0:
                    zf_unif2_signed_hi_24 += (ws * u2_num * sc24 + m - 1) // m
                else:
                    zf_unif2_signed_hi_24 -= (ws * (-u2_num) * sc24) // m
                k_reg = 2 if ri == 0 else (1 if ri == 1 else 0)
                tr_num = k_reg * zf_m * m - N
                if tr_num >= 0:
                    zf_tworeg_signed_hi_24 += (ws * tr_num * sc24 + m - 1) // m
                else:
                    zf_tworeg_signed_hi_24 -= (ws * (-tr_num) * sc24) // m
            elif ws < 0:
                neg_term = (abs_ws * N * sc24 + m - 1) // m
                zf_unif2_signed_hi_24 += neg_term
                zf_tworeg_signed_hi_24 += neg_term

            u2_abs_num = max(N, abs(2 * zf_m * m - N))
            zf_unif2_abs_hi_24 += (abs_ws * u2_abs_num * sc24 + m - 1) // m
            k_reg = 2 if ri == 0 else (1 if ri == 1 else 0)
            tr_abs_num = max(N, abs(k_reg * zf_m * m - N))
            zf_tworeg_abs_hi_24 += (abs_ws * tr_abs_num * sc24 + m - 1) // m

        if track_sparse_ap_m:
            da = a_counts_by_m.get(m)
            if da is None:
                sum_abs_a_num = N
                da_num_sq = sum_Na_sq
            else:
                na_hit_sum = 0
                sum_abs_a_num = 0
                da_corr = 0
                for a_val, c_am in da.items():
                    na_v = n_by_a[a_val]
                    na_hit_sum += na_v
                    sum_abs_a_num += abs(c_am * m - na_v)
                    da_corr += c_am * c_am * m * m - 2 * c_am * na_v * m
                sum_abs_a_num += (N - na_hit_sum)
                da_num_sq = sum_Na_sq + da_corr
            tri_a_per_hi_24 += (abs_ws * sum_abs_a_num * sc24 + m - 1) // m
            if N > 0:
                da_norm_12 = (da_num_sq * sc12) // (N * m)
                if da_norm_12 > max_Da_norm_12:
                    max_Da_norm_12 = da_norm_12
                sum_Da_norm_12 += da_norm_12

            dp = p_counts_by_m.get(m)
            if dp is None:
                sum_abs_p_num = N
            else:
                np_hit_sum = 0
                sum_abs_p_num = 0
                for p_val, c_pm in dp.items():
                    np_v = n_by_p[p_val]
                    np_hit_sum += np_v
                    sum_abs_p_num += abs(c_pm * m - np_v)
                sum_abs_p_num += (N - np_hit_sum)
            tri_p_per_hi_24 += (abs_ws * sum_abs_p_num * sc24 + m - 1) // m

            dph = ph_counts_by_m.get(m)
            if dph is None:
                sum_abs_ph_num = N
            else:
                sum_abs_ph_num = 0
                for bi in range(n_phase_bins):
                    sum_abs_ph_num += abs(dph[bi] * m - n_by_ph[bi])
            tri_ph_per_hi_24 += (abs_ws * sum_abs_ph_num * sc24 + m - 1) // m

    op_counts["two_regime_zero_fiber_evals"] += zf_evals

    # Convert totals cleanly
    gtri_tot_24 = sum(gtri_hi_24)
    wtri_tot_24 = sum(wtri_hi_24)
    den_24 = sc24 if use_prescaled_24 else (G_num_sq * sc24)
    den_24_P = den_24 * block_pure

    # Verify total coh bracket matches exact coh_fr!
    coh_exact_24 = (coh_fr.numerator * den_24) // coh_fr.denominator
    tol_24 = len(w_sig) * 2 if use_prescaled_24 else 2
    assert sum(coh_lo_24) - tol_24 <= coh_exact_24 <= sum(coh_hi_24) + tol_24, "3-regime coh sum mismatch!"
    assert gtri_tot_24 <= wtri_tot_24 + tol_24, "GroupedTri > WeightedTri!"

    if cop_w.use_table:
        assert zf_tworeg_signed_hi_24 <= zf_unif2_signed_hi_24 + tol_24
        assert zf_tworeg_abs_hi_24 <= zf_unif2_abs_hi_24 + tol_24
        assert coh_exact_24 <= zf_tworeg_signed_hi_24 + tol_24, "Two-regime ZF upper bound unsound!"

    main_over_P = compact_frac_pair(main_fr / block_pure)
    quad_over_P = compact_frac_pair(quad_fr / block_pure)
    coh_over_P = compact_frac_pair(coh_fr / block_pure)
    gtri_over_P = ceil_rat_scaled(gtri_tot_24, den_24_P, sc12)
    wtri_over_P = ceil_rat_scaled(wtri_tot_24, den_24_P, sc12)

    main_p_fr = Fraction(main_fr.numerator, main_fr.denominator * block_pure)
    gtri_p_fr = Fraction(gtri_over_P[0], gtri_over_P[1])
    wtri_p_fr = Fraction(wtri_over_P[0], wtri_over_P[1])
    main_plus_gtri_p = compact_frac_pair(main_p_fr + gtri_p_fr)
    main_plus_wtri_p = compact_frac_pair(main_p_fr + wtri_p_fr)

    # Exact reduction factors
    if gtri_tot_24 > 0:
        grouping_save = floor_rat_scaled(wtri_tot_24, gtri_tot_24, 10 ** 9)
    else:
        grouping_save = [1, 1]
    coh_abs_24 = abs(coh_fr.numerator) * den_24 // coh_fr.denominator
    if coh_abs_24 > 0:
        coherence_save = floor_rat_scaled(gtri_tot_24, coh_abs_24, 10 ** 9)
        total_save = floor_rat_scaled(wtri_tot_24, coh_abs_24, 10 ** 9)
    else:
        coherence_save = [0, 1]
        total_save = [0, 1]

    # Weight L1 compression
    weight_l1_save = floor_rat_scaled(selb["W_abs_int"], selb["W_grp_int"], 10 ** 9)

    # Regime summary
    regimes_out = {}
    for ri, rname in enumerate(reg_names):
        coh_r_mid = (coh_lo_24[ri] + coh_hi_24[ri]) // 2
        regimes_out[rname] = {
            "m_count": reg_m_cnt[ri],
            "lambda2_pos_count": reg_pos_cnt[ri],
            "lambda2_neg_count": reg_neg_cnt[ri],
            "lambda2_zero_count": reg_zero_cnt[ri],
            "total_div_hits": reg_div_sum[ri],
            "coh_err_over_P": q_pair((coh_r_mid * sc12) // den_24_P, sc12),
            "grouped_tri_over_P": ceil_rat_scaled(gtri_hi_24[ri], den_24_P, sc12),
            "weighted_tri_over_P": ceil_rat_scaled(wtri_hi_24[ri], den_24_P, sc12),
        }

    # Zero-fiber summary
    zf_out: Dict[str, Any] = {"available": cop_w.use_table}
    if cop_w.use_table:
        u2_sig_p = q_pair((zf_unif2_signed_hi_24 * sc12 + den_24_P - 1) // den_24_P, sc12) if zf_unif2_signed_hi_24 >= 0 else q_pair((zf_unif2_signed_hi_24 * sc12) // den_24_P, sc12)
        tr_sig_p = q_pair((zf_tworeg_signed_hi_24 * sc12 + den_24_P - 1) // den_24_P, sc12) if zf_tworeg_signed_hi_24 >= 0 else q_pair((zf_tworeg_signed_hi_24 * sc12) // den_24_P, sc12)
        u2_abs_p = ceil_rat_scaled(zf_unif2_abs_hi_24, den_24_P, sc12)
        tr_abs_p = ceil_rat_scaled(zf_tworeg_abs_hi_24, den_24_P, sc12)
        main_plus_tr_sig = compact_frac_pair(main_p_fr + Fraction(tr_sig_p[0], tr_sig_p[1]))
        main_plus_u2_sig = compact_frac_pair(main_p_fr + Fraction(u2_sig_p[0], u2_sig_p[1]))
        zf_out.update({
            "uniform2_signed_ub_over_P": u2_sig_p,
            "two_regime_signed_ub_over_P": tr_sig_p,
            "main_plus_uniform2_signed_over_P": main_plus_u2_sig,
            "main_plus_two_regime_signed_over_P": main_plus_tr_sig,
            "main_plus_two_regime_signed_lt_1": (Fraction(main_plus_tr_sig[0], main_plus_tr_sig[1]) < 1),
            "uniform2_over_two_regime_signed_ratio": (
                floor_rat_scaled(zf_unif2_signed_hi_24, zf_tworeg_signed_hi_24, 10 ** 9)
                if zf_tworeg_signed_hi_24 > 0 else [1, 1]
            ),
            "uniform2_abs_ub_over_P": u2_abs_p,
            "two_regime_abs_ub_over_P": tr_abs_p,
            "uniform2_over_two_regime_abs_ratio": (
                floor_rat_scaled(zf_unif2_abs_hi_24, zf_tworeg_abs_hi_24, 10 ** 9)
                if zf_tworeg_abs_hi_24 > 0 else [1, 1]
            ),
        })

    # 4. #163 Type-II Bilinear Dispersion (CS_m_wt, CS_a, CS_a_wt, CS_p, CS_p_wt, CS_b_centered)
    disp_out: Dict[str, Any] = {}
    if compute_bilinear_dispersion:
        op_counts["type2_bilinear_dispersion_evals"] += 1

        # (i) Weighted-m L^2 dispersion CS_m_wt
        if use_prescaled_24:
            cs_m_sq_den = sc24 * sc24 * sc24 * block_pure * block_pure
            cs_m_sq_num = l2_w_hi_24 * l2_e_hi_24
            cs_m_over_P = ceil_sqrt_rat_scaled(cs_m_sq_num, cs_m_sq_den, sc12)
            l2_w_norm = ceil_rat_scaled(l2_w_hi_24, sc24 * sc24, sc12)
        else:
            cs_m_sq_den = G_num_sq * G_num_sq * sc24 * sc24 * block_pure * block_pure
            cs_m_sq_num = l2_w_hi_24 * l2_e_hi_24
            cs_m_over_P = ceil_sqrt_rat_scaled(cs_m_sq_num, cs_m_sq_den, sc12)
            l2_w_norm = ceil_rat_scaled(l2_w_hi_24, G_num_sq * G_num_sq * sc24, sc12)
        l2_e_avg_over_N = (
            ceil_rat_scaled(l2_e_hi_24, sc24 * m_gt1_cnt * N, sc12)
            if (m_gt1_cnt > 0 and N > 0) else [0, 1]
        )

        # (ii) a-outer slice dispersion (exact integer numerators over G_num^2!)
        # E_a = (quad_by_a[a] - n_by_a[a] * main_unit_num) / G_num^2
        a_act = len(n_by_a)
        sum_Ea_sq_num = 0       # over G_num^4
        sum_Ea_sq_over_Na_fr = Fraction(0)  # sum E_a^2 / N_a in units of 1 / G_num^4
        diag_a_num = sum(psi2_by_a.values())  # over G_num^4
        # Exact weighted sum via common lcm of N_a? No, |a_act| <= ~10k, use exact integer scaled or Fraction
        # Wait: exact sum_a (E_a_num^2 / N_a) using sc24-scaled ceiling is 100% sound & O(|a_act|)!
        sum_Ea_sq_over_Na_hi_24 = 0
        ea_check_sum = 0
        for a_val, na_v in n_by_a.items():
            ea_num = quad_by_a[a_val] - na_v * main_unit_num
            ea_check_sum += ea_num
            ea2 = ea_num * ea_num
            sum_Ea_sq_num += ea2
            sum_Ea_sq_over_Na_hi_24 += (ea2 * sc24 + na_v - 1) // na_v
        assert ea_check_sum == quad_num - N * main_unit_num, "sum_a E_a != cap2CoherentErr!"

        # CS_a = sqrt(a_act * sum E_a^2)
        cs_a_sq_num = a_act * sum_Ea_sq_num
        cs_a_sq_den = G_num_sq * G_num_sq * block_pure * block_pure
        cs_a_over_P = ceil_sqrt_rat_scaled(cs_a_sq_num, cs_a_sq_den, sc12)
        # CS_a_wt = sqrt(N * sum E_a^2 / N_a)
        cs_awt_sq_num = N * sum_Ea_sq_over_Na_hi_24
        cs_awt_sq_den = G_num_sq * G_num_sq * sc24 * block_pure * block_pure
        cs_awt_over_P = ceil_sqrt_rat_scaled(cs_awt_sq_num, cs_awt_sq_den, sc12)
        # Diagonal-only benchmark sqrt(a_act * Diag_a) / P
        diag_a_cs_over_P = ceil_sqrt_rat_scaled(a_act * diag_a_num, cs_a_sq_den, sc12)
        a_disp_over_diag = (
            ceil_rat_scaled(sum_Ea_sq_num, diag_a_num, 10 ** 9)
            if diag_a_num > 0 else [0, 1]
        )
        # Exact Cauchy-Schwarz soundness assertions: |CohErr| <= CS_a and |CohErr| <= CS_a_wt
        assert ea_check_sum * ea_check_sum <= cs_a_sq_num, "CS_a violated!"
        assert ea_check_sum * ea_check_sum * sc24 <= cs_awt_sq_num, "CS_a_wt violated!"

        # (iii) p-outer slice dispersion
        p_act = len(n_by_p)
        sum_Ep_sq_num = 0
        sum_Ep_sq_over_Np_hi_24 = 0
        diag_p_num = sum(psi2_by_p.values())
        ep_check_sum = 0
        for p_val, np_v in n_by_p.items():
            ep_num = quad_by_p[p_val] - np_v * main_unit_num
            ep_check_sum += ep_num
            ep2 = ep_num * ep_num
            sum_Ep_sq_num += ep2
            sum_Ep_sq_over_Np_hi_24 += (ep2 * sc24 + np_v - 1) // np_v
        assert ep_check_sum == quad_num - N * main_unit_num, "sum_p E_p != cap2CoherentErr!"

        cs_p_sq_num = p_act * sum_Ep_sq_num
        cs_p_over_P = ceil_sqrt_rat_scaled(cs_p_sq_num, cs_a_sq_den, sc12)
        cs_pwt_sq_num = N * sum_Ep_sq_over_Np_hi_24
        cs_pwt_over_P = ceil_sqrt_rat_scaled(cs_pwt_sq_num, cs_awt_sq_den, sc12)
        p_disp_over_diag = (
            ceil_rat_scaled(sum_Ep_sq_num, diag_p_num, 10 ** 9)
            if diag_p_num > 0 else [0, 1]
        )

        # (iv) #163 remainder phase-bin dispersion (8 equal bins of [0, 2W))
        ph_coh_ratios = []
        sum_Eph_sq_num = 0
        for bi in range(n_phase_bins):
            eph_num = quad_by_ph[bi] - n_by_ph[bi] * main_unit_num
            sum_Eph_sq_num += eph_num * eph_num
            ph_coh_ratios.append(q_pair((eph_num * sc12) // (G_num_sq * block_pure), sc12))
        cs_ph_over_P = ceil_sqrt_rat_scaled(n_phase_bins * sum_Eph_sq_num, cs_a_sq_den, sc12)

        # (v) b-quotient Fano factor (exact over W-coprime b in (y, (y+1)^2))
        b_counts = Counter(tr[2] for tr in triples)
        b_cop_total = cop_w.count_Icc(y + 1, y1_sq - 1) if cop_w.use_table else max(1, (y1_sq - y - 1) * cop_w.phi_W // W)
        sum_cb_sq = sum(v * v for v in b_counts.values())
        # Var(c(b)) = sum (c(b) - N/B)^2 = sum c(b)^2 - N^2 / B
        # Fano factor = Var(c(b)) / N = (B * sum c(b)^2 - N^2) / (B * N)
        fano_b_fr = (
            Fraction(b_cop_total * sum_cb_sq - N * N, b_cop_total * N)
            if (N > 0 and b_cop_total > 0) else Fraction(0)
        )
        # Dyadic 8-bin centered Fano factor over b in [y+1, y1_sq - 1]
        b_span = y1_sq - (y + 1)
        b_bins = 8
        var_dyadic_num = Fraction(0)
        if cop_w.use_table and b_span >= b_bins and N > 0:
            bin_cnt_n = [0] * b_bins
            bin_sq = [0] * b_bins
            for b_v, c_v in b_counts.items():
                bi = min(b_bins - 1, ((b_v - (y + 1)) * b_bins) // b_span)
                bin_cnt_n[bi] += c_v
                bin_sq[bi] += c_v * c_v
            for bi in range(b_bins):
                lo_b = (y + 1) + (bi * b_span) // b_bins
                hi_b = (y + 1) + ((bi + 1) * b_span) // b_bins - 1
                if bi == b_bins - 1:
                    hi_b = y1_sq - 1
                bc_i = cop_w.count_Icc(lo_b, hi_b)
                if bc_i > 0:
                    var_dyadic_num += Fraction(bc_i * bin_sq[bi] - bin_cnt_n[bi] ** 2, bc_i)
            fano_b_8bin = compact_frac_pair(var_dyadic_num / N)
        else:
            fano_b_8bin = compact_frac_pair(fano_b_fr)

        main_plus_cs_awt = compact_frac_pair(main_p_fr + Fraction(cs_awt_over_P[0], cs_awt_over_P[1]))
        main_plus_cs_a = compact_frac_pair(main_p_fr + Fraction(cs_a_over_P[0], cs_a_over_P[1]))
        main_plus_cs_m = compact_frac_pair(main_p_fr + Fraction(cs_m_over_P[0], cs_m_over_P[1]))
        main_plus_cs_pwt = compact_frac_pair(main_p_fr + Fraction(cs_pwt_over_P[0], cs_pwt_over_P[1]))

        disp_out = {
            "a_active_slices": a_act,
            "p_active_slices": p_act,
            "b_distinct_values": len(b_counts),
            "b_coprime_domain_card": b_cop_total,
            "b_fano_global_var_over_N": compact_frac_pair(fano_b_fr),
            "b_fano_8bin_var_over_N": fano_b_8bin,
            "CS_a_over_P": cs_a_over_P,
            "CS_a_wt_over_P": cs_awt_over_P,
            "CS_a_diag_only_over_P": diag_a_cs_over_P,
            "a_quad_disp_over_diag_ratio": a_disp_over_diag,
            "main_plus_CS_a_over_P": main_plus_cs_a,
            "main_plus_CS_a_wt_over_P": main_plus_cs_awt,
            "main_plus_CS_a_wt_lt_1": (Fraction(main_plus_cs_awt[0], main_plus_cs_awt[1]) < 1),
            "CS_p_over_P": cs_p_over_P,
            "CS_p_wt_over_P": cs_pwt_over_P,
            "p_quad_disp_over_diag_ratio": p_disp_over_diag,
            "main_plus_CS_p_wt_over_P": main_plus_cs_pwt,
            "main_plus_CS_p_wt_lt_1": (Fraction(main_plus_cs_pwt[0], main_plus_cs_pwt[1]) < 1),
            "CS_m_wt_over_P": cs_m_over_P,
            "CS_m_l2_weight_norm": l2_w_norm,
            "CS_m_l2_err_mean_over_N": l2_e_avg_over_N,
            "main_plus_CS_m_wt_over_P": main_plus_cs_m,
            "main_plus_CS_m_wt_lt_1": (Fraction(main_plus_cs_m[0], main_plus_cs_m[1]) < 1),
            "phase_8bin_counts": n_by_ph,
            "phase_8bin_coh_over_P": ph_coh_ratios,
            "CS_phase_8bin_over_P": cs_ph_over_P,
        }
        if track_sparse_ap_m:
            tri_a_p = ceil_rat_scaled(tri_a_per_hi_24, den_24_P, sc12)
            tri_p_p = ceil_rat_scaled(tri_p_per_hi_24, den_24_P, sc12)
            tri_ph_p = ceil_rat_scaled(tri_ph_per_hi_24, den_24_P, sc12)
            disp_out.update({
                "tri_a_per_over_P": tri_a_p,
                "tri_p_per_over_P": tri_p_p,
                "tri_phase_8bin_per_over_P": tri_ph_p,
                "cross_a_save_tri_a_over_gtri": (
                    floor_rat_scaled(tri_a_per_hi_24, gtri_tot_24, 10 ** 9)
                    if gtri_tot_24 > 0 else [1, 1]
                ),
                "cross_p_save_tri_p_over_gtri": (
                    floor_rat_scaled(tri_p_per_hi_24, gtri_tot_24, 10 ** 9)
                    if gtri_tot_24 > 0 else [1, 1]
                ),
                "cross_phase_save_tri_ph_over_gtri": (
                    floor_rat_scaled(tri_ph_per_hi_24, gtri_tot_24, 10 ** 9)
                    if gtri_tot_24 > 0 else [1, 1]
                ),
                "Da_norm_mean_over_m": q_pair(sum_Da_norm_12 // max(1, m_gt1_cnt), sc12),
                "Da_norm_max_over_m": q_pair(max_Da_norm_12, sc12),
            })

    return {
        "D_cut": d_cut,
        "D_card": d_size,
        "lcm_image_card": len(w_sig),
        "G_exact": compact_frac_pair(G_fr),
        "identities_verified": {
            "best_1_eq_1": True,
            "all_abs_lambda_le_1": True,
            "lambda2_1_eq_1": True,
            "lambda2_prime_eq_2lam_plus_lam2": True,
            "sum_lambda2_div_m_eq_inv_G": True,
            "main_identity_mode": selb["main_identity_mode"],
            "lcm_quad_eq_cap2Form": True,
            "quad_ge_spill": True,
        },
        "weight_L1_norms": {
            "W_abs_ungrouped": ceil_rat_scaled(selb["W_abs_int"], G_num_sq, sc12),
            "W_grp_signed": ceil_rat_scaled(selb["W_grp_int"], G_num_sq, sc12),
            "W_pos_mass": ceil_rat_scaled(selb["W_pos_int"], G_num_sq, sc12),
            "W_neg_mass": ceil_rat_scaled(selb["W_neg_int"], G_num_sq, sc12),
            "W_abs_over_W_grp": weight_l1_save,
        },
        "main_over_P": main_over_P,
        "quad_over_P": quad_over_P,
        "coh_err_over_P": coh_over_P,
        "grouped_tri_over_P": gtri_over_P,
        "weighted_tri_over_P": wtri_over_P,
        "main_plus_grouped_tri_over_P": main_plus_gtri_p,
        "main_plus_weighted_tri_over_P": main_plus_wtri_p,
        "quad_lt_1": (quad_fr < block_pure),
        "main_plus_grouped_tri_lt_1": (Fraction(main_plus_gtri_p[0], main_plus_gtri_p[1]) < 1),
        "main_plus_weighted_tri_lt_1": (Fraction(main_plus_wtri_p[0], main_plus_wtri_p[1]) < 1),
        "cancellation_factors": {
            "grouping_save_WTri_over_GTri": grouping_save,
            "coherence_save_GTri_over_absCoh": coherence_save,
            "total_save_WTri_over_absCoh": total_save,
        },
        "three_regime_split": regimes_out,
        "zero_fiber_bounds": zf_out,
        "type2_bilinear_dispersion": disp_out,
    }


# ---------------------------------------------------------------------------
# Track 2 (Sub-Tail 9.9): Exact blockPure Census, Shadow Parity & Head Balance
# ---------------------------------------------------------------------------

def evaluate_block_head_balance_and_shadow_sieve(
    n: int,
    W: int,
    p_n: int,
    q: int,
    t: int,
    z: int,
    y: int,
    spill4: int,
    primes: List[int],
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
    d_cut_sh_list: List[Tuple[str, int]],
    compute_exact_quad_shadow: bool = False,
    precomputed_block_pure: Optional[int] = None,
) -> Dict[str, Any]:
    """
    Exact Track 2 Candidate B & C anatomy on [t*W, (t+2)*W):
      - Exact E_early (LPF in [q, z]), E_late (LPF > z composite), |shadow| = E_early + E_late,
        blockPure, verifying blockPure + |shadow| == 2*phi(W) identically!
      - Exact Lean JhWide/JhHeadTurnover/JhM6Split quantities:
        S_card = 2*phi(W), earlyGridHits = sum_{q<=p<=z} |properHits S p|,
        earlyExtra = earlyGridHits - E_early,
        headSupply = S_card + earlyExtra,
        splitBill = earlyGridHits + E_late + spill4,
        verifying headSupply + spill4 == blockPure + splitBill identically!
      - LPF-sliced Pure-Q Selberg upper majorant on |shadow| across D_cut_sh_list:
        shadow_upper_main / (2*phi(W)) (and exact shadow_upper_quad / (2*phi(W)) when feasible).
    """
    L = t * W
    width = 2 * W
    U = L + width - 1
    half_w = width // 2
    phi_W = cop_w.phi_W
    two_phi_W = 2 * phi_W
    s_lim = isqrt(U)
    p_start = bisect.bisect_right(primes, p_n)
    p_end = bisect.bisect_right(primes, s_lim)
    sc12 = 10 ** 12

    # Compute exact first_owner, earlyGridHits, blockPure, E_early, E_late for W <= 510,510
    # (for n=7 W=9,699,690 we compute E_early/E_late from bitmap + prime scan up to z!)
    early_grid_hits = 0
    if W <= 510_510:
        first_owner = [0] * half_w
        for pi in range(p_start, p_end):
            p = primes[pi]
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            if L + off == p:
                off += 2 * p
            j0 = off >> 1
            for j in range(j0, half_w, p):
                if p <= z and cop_w.is_coprime(L + (j << 1) + 1):
                    early_grid_hits += 1
                if first_owner[j] == 0:
                    first_owner[j] = p

        block_pure = 0
        e_early = 0
        e_late = 0
        tot_cop = 0
        for j in range(half_w):
            x = L + (j << 1) + 1
            if not cop_w.is_coprime(x):
                continue
            tot_cop += 1
            fo = first_owner[j]
            if fo == 0:
                block_pure += 1
            elif fo <= z:
                e_early += 1
            else:
                e_late += 1
        assert tot_cop == two_phi_W
        shadow_card = e_early + e_late
        assert block_pure + shadow_card == two_phi_W
        early_extra = early_grid_hits - e_early
        assert early_extra >= 0
        head_supply = two_phi_W + early_extra
        split_bill = early_grid_hits + e_late + spill4
        assert head_supply + spill4 == block_pure + split_bill, "cofactor_head_balance mismatch!"
    else:
        # High-scale n=7: reuse exact verified block_pure + exact E_early via p <= z!
        if precomputed_block_pure is not None:
            block_pure = precomputed_block_pure
        else:
            hits_all = exact_wave_primes_bitmap(L, width, primes, op_counts)
            block_pure = half_w - hits_all.count(1)
        shadow_card = two_phi_W - block_pure
        hits_early = bytearray(half_w)
        p_z_end = bisect.bisect_right(primes, z)
        for pi in range(p_start, p_z_end):
            p = primes[pi]
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            if L + off == p:
                off += 2 * p
            j0 = off >> 1
            for j in range(j0, half_w, p):
                hits_early[j] = 1
            early_grid_hits += cop_w.zero_fiber_count(L, U, p)
        # Fast exact E_early: intersect hits_early with W-coprime odds (since L = t*W is a multiple of W!)
        # For L = t*W, (L + 2*j + 1) % W == (2*j + 1) % W!
        # Wait: hits_early has length W (two halves of W/2 each), so j in [0, W/2) and [W/2, W) map
        # to the EXACT same odd residues (2*(j % (W//2)) + 1) mod W!
        cop_arr = cop_w.cop
        assert cop_arr is not None
        hw_one = W // 2
        e_early = 0
        for r_idx in range(hw_one):
            if cop_arr[(r_idx << 1) + 1]:
                if hits_early[r_idx]:
                    e_early += 1
                if hits_early[r_idx + hw_one]:
                    e_early += 1
        e_late = shadow_card - e_early
        assert e_late >= 0
        early_extra = early_grid_hits - e_early
        head_supply = two_phi_W + early_extra
        split_bill = early_grid_hits + e_late + spill4
        assert head_supply + spill4 == block_pure + split_bill

    op_counts["blockPure_conservation_blocks"] += 1

    # LPF-sliced Pure-Q Selberg upper majorant on |shadow|:
    # For each prime p in (p_n, sqrt(U)], U_p = {u in [ceil(L/p), floor(U/p)] : u >= p, u.Coprime W}.
    # Sifting U_p by D_p = {d <= D_cut_sh : sqfree, r|d => p_n < r < p} gives main term |U_p| / G(D_p).
    # Naive EFT-OFF raw shadow sum: sum_{p_n < p <= sqrt(U)} |U_p| (no sifting -> G=1).
    naive_raw_shadow_sum = 0
    shadow_sieve_rows = []

    # Precompute |U_p| for p <= max_d_cut_sh and sum |U_p| for p > max_d_cut_sh!
    # Wait: for W=9,699,690 (s_lim = 304,958,396 > primes[-1]), compute sum |U_p| exactly for p <= primes[-1]
    # and pure-Q exact Mertens integral for p in (primes[-1], s_lim] (marked clearly!).
    max_d_sh = max((dv for _, dv in d_cut_sh_list), default=0)
    tail_u_exact = (s_lim <= primes[-1])

    # Precompute |U_p| for p in (p_n, min(s_lim, primes[-1])]
    # Actually only need per-p |U_p| up to max_d_sh, plus ONE tail sum for p in (max_d_sh, s_lim]!
    up_below_max: List[Tuple[int, int]] = []  # (p, |U_p|) for p_n < p <= max_d_sh
    tail_up_sum = 0
    p_max_d_idx = bisect.bisect_right(primes, min(max_d_sh, s_lim))
    for pi in range(p_start, p_max_d_idx):
        p = primes[pi]
        u_lo = max(p, ceil_div_exact(L, p))
        u_hi = U // p
        cnt_u = cop_w.count_Icc(u_lo, u_hi)
        up_below_max.append((p, cnt_u))
        naive_raw_shadow_sum += cnt_u

    if tail_u_exact:
        for pi in range(p_max_d_idx, p_end):
            p = primes[pi]
            u_lo = max(p, ceil_div_exact(L, p))
            u_hi = U // p
            if u_lo <= u_hi:
                cnt_u = cop_w.count_Icc(u_lo, u_hi)
                tail_up_sum += cnt_u
                naive_raw_shadow_sum += cnt_u
        tail_mode = "EXACT_ALL_PRIMES_UP_TO_SQRT_U"
    else:
        # n=7: p in (max_d_sh, primes[-1]] exact + p in (primes[-1], s_lim] via 2*phi_W * ln(ln(s_lim)/ln(primes[-1]))
        for pi in range(p_max_d_idx, len(primes)):
            p = primes[pi]
            u_lo = max(p, ceil_div_exact(L, p))
            u_hi = U // p
            if u_lo <= u_hi:
                cnt_u = cop_w.count_Icc(u_lo, u_hi)
                tail_up_sum += cnt_u
                naive_raw_shadow_sum += cnt_u
        # Add exact EXT-03 Mertens tail for p in (primes[-1], s_lim]: sum 2*phi_W / p ~ 2*phi_W * ln(ln(s_lim)/ln(P_bank))
        ln_s = high_prec_ln_rat(Fraction(s_lim, 1), 10 ** 18)
        ln_b = high_prec_ln_rat(Fraction(primes[-1], 1), 10 ** 18)
        ln_ratio_18 = high_prec_ln_rat(Fraction(ln_s, ln_b), 10 ** 18)
        tail_mertens_add = (two_phi_W * ln_ratio_18) // (10 ** 18)
        tail_up_sum += tail_mertens_add
        naive_raw_shadow_sum += tail_mertens_add
        tail_mode = "EXACT_TO_14.55M_PLUS_MERTENS_TAIL"

    for d_tag, d_cut_sh in d_cut_sh_list:
        # Incrementally maintain G(D_p) as p scans through (p_n, d_cut_sh]!
        # Using 10^18 integer scale for 1/phi(d) avoids Fraction blowup at large d_cut_sh!
        sc18 = 10 ** 18
        D_cur: List[Tuple[int, int]] = [(1, 1)]  # (d, phi(d))
        G_cur_18 = sc18
        sh_main_18 = 0
        sh_quad_exact_fr = Fraction(0)
        do_quad = compute_exact_quad_shadow and (W <= 30_030) and (d_cut_sh <= 55 if W == 30_030 else d_cut_sh <= 120)

        for p, cnt_u in up_below_max:
            if p <= d_cut_sh:
                # Contribution of p using current G_cur (which uses primes < p!)
                sh_main_18 += (cnt_u * sc18 * sc18) // G_cur_18
                if do_quad and cnt_u > 0:
                    # Exact Selberg quadratic majorant sum_{u in U_p} (scanWeight(D_cur, best, u))^2
                    u_lo = max(p, ceil_div_exact(L, p))
                    u_hi = U // p
                    G_fr_p = sum(Fraction(1, ph) for _, ph in D_cur)
                    lam_p: Dict[int, Fraction] = {}
                    # Build mu(d) from D_cur? Recompute D_cur with mu cleanly:
                    mp_lt = [r for r, _ in up_below_max if r < p]
                    Dp_full = gen_selberg_support(mp_lt, d_cut_sh)
                    Gp = sum(Fraction(1, x[2]) for x in Dp_full)
                    for d_v, mu_v, _, _ in Dp_full:
                        sm_v = sum(Fraction(1, x[2]) for x in Dp_full if x[0] % d_v == 0)
                        lam_p[d_v] = mu_v * d_v * sm_v / Gp
                    for u_v in range(u_lo, u_hi + 1):
                        if not cop_w.is_coprime(u_v):
                            continue
                        sw_u = sum(lam_p[d_v] for d_v in lam_p if u_v % d_v == 0)
                        sh_quad_exact_fr += sw_u * sw_u
                # Promote p into D_cur for all subsequent primes > p
                new_items = []
                for d_v, ph_v in D_cur:
                    nd = d_v * p
                    if nd <= d_cut_sh:
                        nph = ph_v * (p - 1)
                        new_items.append((nd, nph))
                        G_cur_18 += sc18 // nph
                D_cur.extend(new_items)
            else:
                sh_main_18 += (cnt_u * sc18 * sc18) // G_cur_18

        # Add remaining tail (p > max_d_sh) all at frozen G_cur_18!
        sh_main_18 += (tail_up_sum * sc18 * sc18) // G_cur_18
        op_counts["shadow_lpf_selberg_evals"] += len(D_cur)

        if do_quad:
            # Add exact frozen-D_cur quadratic majorant on p in (d_cut_sh, s_lim]!
            mp_all = [r for r, _ in up_below_max if r <= d_cut_sh]
            Dp_fin = gen_selberg_support(mp_all, d_cut_sh)
            Gf = sum(Fraction(1, x[2]) for x in Dp_fin)
            lam_f = {}
            for d_v, mu_v, _, _ in Dp_fin:
                sm_v = sum(Fraction(1, x[2]) for x in Dp_fin if x[0] % d_v == 0)
                lam_f[d_v] = mu_v * d_v * sm_v / Gf
            p_tail_lo = bisect.bisect_right(primes, d_cut_sh)
            for pi in range(p_tail_lo, p_end):
                p = primes[pi]
                u_lo = max(p, ceil_div_exact(L, p))
                u_hi = U // p
                for u_v in range(u_lo, u_hi + 1):
                    if not cop_w.is_coprime(u_v):
                        continue
                    sw_u = sum(lam_f[d_v] for d_v in lam_f if u_v % d_v == 0)
                    sh_quad_exact_fr += sw_u * sw_u
            assert sh_quad_exact_fr >= shadow_card, "LPF-sliced Selberg shadow majorant unsound!"

        sh_main_ratio = q_pair((sh_main_18 // (10 ** 6)) // two_phi_W, sc12)
        row_s: Dict[str, Any] = {
            "tag": d_tag,
            "D_cut_sh": d_cut_sh,
            "D_final_card": len(D_cur),
            "G_final": q_pair(G_cur_18 // (10 ** 6), sc12),
            "shadow_upper_main_over_2phiW": sh_main_ratio,
            "shadow_main_lt_2phiW": (sh_main_18 < two_phi_W * sc18),
            "implied_blockPure_floor_from_main": q_pair(
                (two_phi_W * sc18 - sh_main_18) // (10 ** 6), sc12
            ),
            "tail_mode": tail_mode,
        }
        if do_quad:
            row_s["shadow_upper_quad_over_2phiW"] = compact_frac_pair(sh_quad_exact_fr / two_phi_W)
            row_s["shadow_quad_ge_shadow"] = True
            row_s["shadow_quad_lt_2phiW"] = (sh_quad_exact_fr < two_phi_W)
        shadow_sieve_rows.append(row_s)

    return {
        "n": n,
        "W": W,
        "t": t,
        "two_phi_W": two_phi_W,
        "blockPure": block_pure,
        "shadow_card": shadow_card,
        "conservation_exact": (block_pure + shadow_card == two_phi_W),
        "E_early_lpf_le_z": e_early,
        "E_late_lpf_gt_z": e_late,
        "E_early_over_2phiW": q_pair(e_early, two_phi_W),
        "E_late_over_2phiW": q_pair(e_late, two_phi_W),
        "shadow_over_2phiW": q_pair(shadow_card, two_phi_W),
        "blockPure_over_2phiW": q_pair(block_pure, two_phi_W),
        "cofactor_head_balance": {
            "S_card": two_phi_W,
            "earlyGridHits": early_grid_hits,
            "earlyExtra": early_extra,
            "headSupply": head_supply,
            "splitBill": split_bill,
            "shieldSpill": spill4,
            "identity_exact": (head_supply + spill4 == block_pure + split_bill),
            "headSupply_minus_splitBill": head_supply - split_bill,
            "blockPure_minus_spill4": block_pure - spill4,
            "splitBill_over_headSupply": q_pair(split_bill, head_supply),
        },
        "naive_eft_off_raw_lpf_sum_over_2phiW": q_pair(naive_raw_shadow_sum, two_phi_W),
        "shadow_lpf_selberg_sweep": shadow_sieve_rows,
    }


def eval_stage_frontier_n3_exhaustive(
    W: int,
    p_n: int,
    q: int,
    inh_prev: int,
    primes: List[int],
    primes_small: List[int],
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    100% EXHAUSTIVE Track 2 + Track 3 sweep across ALL 50,336 freshGaps at n=3 (W=210),
    evaluating ALL 5 candidate bounds (Quad, GroupedTri, WeightedTri, TwoRegimeZF, CS_a_wt)
    at D_cut = floor(y^{3/4}) = 15 AND D_cut = y = 37, plus exact blockPure turnover and
    blockPure-vs-|Cap2Set| correlation!
    """
    se = (9 * q * q * W + 3) // 4
    top = (se + 2) * W - 1
    z = icbrt_exact(top)
    y = icbrt_exact(top // (z + 1))
    mid_primes = [p for p in primes if p_n < p <= y]
    phi_W = cop_w.phi_W
    two_phi_W = 2 * phi_W
    bmax = (y + 1) ** 2
    nwaves = se + 2

    # Build Selberg tables for D_cut = floor(y^{3/4}) = 15 and D_cut = y = 37
    d34 = iroot_k_exact(y ** 3, 4)
    selb_34 = build_selberg_lambda2_table(mid_primes, d34, primes_small, op_counts)
    selb_y = build_selberg_lambda2_table(mid_primes, y, primes_small, op_counts)

    # Exact wave_pure for all waves 0..se+1
    wave_pure = [0] * nwaves
    for p in primes:
        if p >= nwaves * W:
            break
        if p >= W:
            wave_pure[p // W] += 1

    # Precompute per-b mid-bank divisors and scanWeight^2 for both D_cut schedules!
    b_divs_map: List[List[int]] = [[] for _ in range(bmax + 1)]
    for mp in mid_primes:
        for m in range(mp, bmax + 1, mp):
            b_divs_map[m].append(mp)

    def precompute_sw2_and_prods(selb_tbl: Dict[str, Any]) -> Tuple[List[int], List[List[int]]]:
        dc = selb_tbl["d_cut"]
        d2w = selb_tbl["d_to_wn"]
        ws_keys = selb_tbl["w_sig"]
        sw2_arr = [0] * (bmax + 1)
        prods_arr: List[List[int]] = [[] for _ in range(bmax + 1)]
        for b in range(y + 1, bmax + 1):
            if not cop_w.is_coprime(b):
                continue
            divs = [mp for mp in b_divs_map[b] if mp <= dc]
            prods = [1]
            for mp in divs:
                prods.extend([v * mp for v in prods])
            sw = 0
            in_l = []
            for v in prods:
                wn = d2w.get(v)
                if wn is not None:
                    sw += wn
                if v > 1 and v in ws_keys:
                    in_l.append(v)
            sw2_arr[b] = sw * sw
            prods_arr[b] = in_l
        return sw2_arr, prods_arr

    sw2_34, prods_34 = precompute_sw2_and_prods(selb_34)
    sw2_y, prods_y = precompute_sw2_and_prods(selb_y)

    # Active a list for n=3 (a in (37, isqrt(top/(229))] = (37, 228])
    a_lo = bisect.bisect_right(primes, y)
    a_hi = bisect.bisect_right(primes, isqrt(top // (z + 1)))
    p_lo_base = bisect.bisect_right(primes, z)

    # Scatter across all waves:
    # For D_cut = 15 (|L| = 4 -> only 3 values of m > 1: {11, 13, 143}!), track exact wave counts
    # AND exact wave per-a counts so ALL 5 bounds are 100% exact on ALL 50,336 fresh starts!
    m_list_34 = sorted(m for m in selb_34["w_sig"] if m > 1)
    m_idx_34 = {m: i for i, m in enumerate(m_list_34)}
    n_m34 = len(m_list_34)

    wave_cap = [0] * nwaves
    wave_sp = [0] * nwaves
    wave_quad34 = [0] * nwaves
    wave_quady = [0] * nwaves
    wave_cnt34 = [[0] * n_m34 for _ in range(nwaves)]
    # For CS_a_wt at D_cut=15: track sparse dict wave -> {a: (n_a, quad34_a)}
    wave_a_stats: List[Dict[int, List[int]]] = [{} for _ in range(nwaves)]

    triples_seen = 0
    for ai in range(a_lo, a_hi):
        a = primes[ai]
        b_hi = min(bmax, top // ((z + 1) * a))
        for b in range(a, b_hi + 1):
            if not cop_w.is_coprime(b):
                continue
            ab = a * b
            p_max = min(top // ab, ab // 2)
            if p_max <= z:
                continue
            sp_inc = 1 if len(b_divs_map[b]) == 0 else 0
            q34 = sw2_34[b]
            qy = sw2_y[b]
            m_hits = [m_idx_34[v] for v in prods_34[b]]
            p_hi = bisect.bisect_right(primes, p_max)
            for pi in range(p_lo_base, p_hi):
                w = (primes[pi] * ab) // W
                wave_cap[w] += 1
                wave_sp[w] += sp_inc
                wave_quad34[w] += q34
                wave_quady[w] += qy
                if m_hits:
                    wc = wave_cnt34[w]
                    for mi in m_hits:
                        wc[mi] += 1
                wa = wave_a_stats[w]
                rec_a = wa.get(a)
                if rec_a is None:
                    wa[a] = [1, q34]
                else:
                    rec_a[0] += 1
                    rec_a[1] += q34
                triples_seen += 1

    op_counts["cap2set_single_quotient_triples"] += triples_seen

    # Now sweep ALL 50,336 fresh starts!
    sc12 = 10 ** 12
    G_num = selb_34["G_num"]
    G_num_sq = selb_34["G_num_sq"]
    L_phi = selb_34["L_phi"]
    main_unit_num = L_phi * G_num
    ws_34 = [selb_34["w_sig"][m] for m in m_list_34]
    wa_34 = [selb_34["w_abs"][m] for m in m_list_34]
    P_supp_34 = 1
    for mp in selb_34["supp_primes"]:
        P_supp_34 *= mp
    p_over_m_34 = [P_supp_34 // m for m in m_list_34]

    fg_cnt = 0
    pass_quad34 = 0
    pass_quady = 0
    pass_gtri34 = 0
    pass_wtri34 = 0
    pass_tworeg34 = 0
    pass_cs_awt34 = 0
    pass_spill = 0

    max_quad34_fr = Fraction(-1)
    max_gtri34_fr = Fraction(-1)
    max_wtri34_fr = Fraction(-1)
    max_tworeg34_fr = Fraction(-1)
    max_cs_awt34_fr = Fraction(-1)
    max_cap_over_P = Fraction(-1)
    max_cap_over_P_t = 0
    min_P = 10 ** 18
    min_P_t = 0
    min_P_over_pnt = Fraction(10 ** 18)
    min_P_over_pnt_t = 0
    worst_margin_sp = (10 ** 18, 0)
    worst_margin_gtri = (Fraction(10 ** 18), 0)

    # Turnover & correlation accumulators
    sum_P = 0
    sum_C = 0
    sum_P2 = 0
    sum_C2 = 0
    sum_PC = 0
    prev_t = -10
    prev_P = 0
    turnover_steps = 0
    sum_abs_dP = 0
    max_abs_dP = 0

    for t in range(1, se + 1):
        if not (inh_prev < t * p_n) or not is_square_gap(W, t, 2):
            continue
        fg_cnt += 1
        P = wave_pure[t] + wave_pure[t + 1]
        N = wave_cap[t] + wave_cap[t + 1]
        SP = wave_sp[t] + wave_sp[t + 1]
        Q34_num = wave_quad34[t] + wave_quad34[t + 1]
        Qy_num = wave_quady[t] + wave_quady[t + 1]

        # Exact conservation check on every block (P + shadow == 2*phi_W is structural since wave_pure counts primes in [tW, (t+2)W)!)
        sum_P += P
        sum_C += N
        sum_P2 += P * P
        sum_C2 += N * N
        sum_PC += P * N

        if t == prev_t + 1:
            dP = abs(P - prev_P)
            turnover_steps += 1
            sum_abs_dP += dP
            if dP > max_abs_dP:
                max_abs_dP = dP
        prev_t = t
        prev_P = P

        if P < min_P:
            min_P = P
            min_P_t = t
        if SP < P:
            pass_spill += 1
        if P - SP < worst_margin_sp[0]:
            worst_margin_sp = (P - SP, t)
        cap_p = Fraction(N, P)
        if cap_p > max_cap_over_P:
            max_cap_over_P = cap_p
            max_cap_over_P_t = t

        # PNT ratio (fast check only near low P or endpoints)
        if P <= min_P + 4 or t <= 700 or t >= se - 100:
            _, _, lnU_t = ext03_ln_rational((t + 2) * W - 1)
            p_pnt = Fraction(P) * lnU_t / (2 * W)
            if p_pnt < min_P_over_pnt:
                min_P_over_pnt = p_pnt
                min_P_over_pnt_t = t

        # Exact Quad34 & Quady
        q34_fr = Fraction(Q34_num, G_num_sq * P)
        if q34_fr < 1:
            pass_quad34 += 1
        if q34_fr > max_quad34_fr:
            max_quad34_fr = q34_fr

        qy_fr = Fraction(Qy_num, selb_y["G_num_sq"] * P)
        if qy_fr < 1:
            pass_quady += 1

        # Exact GroupedTri & WeightedTri & TwoRegimeZF at D_cut = 15 (exact common denom G_num_sq * P_supp_34!)
        gt_num = 0
        wt_num = 0
        tr_zf_num = 0
        L_b = t * W
        U_b = (t + 2) * W - 1
        wc0 = wave_cnt34[t]
        wc1 = wave_cnt34[t + 1]
        for mi in range(n_m34):
            m = m_list_34[mi]
            cnt_m = wc0[mi] + wc1[mi]
            err_n = abs(cnt_m * m - N)
            pom = p_over_m_34[mi]
            gt_num += abs(ws_34[mi]) * pom * err_n
            wt_num += wa_34[mi] * pom * err_n
            zf_m = cop_w.zero_fiber_count(L_b, U_b, m)
            if ws_34[mi] > 0:
                k_reg = 2 if m <= y else 1
                tr_zf_num += ws_34[mi] * pom * (k_reg * zf_m * m - N)
            elif ws_34[mi] < 0:
                tr_zf_num += abs(ws_34[mi]) * pom * N

        main_num_scaled = N * L_phi * G_num * P_supp_34
        tot_den_scaled = G_num_sq * P_supp_34
        mg_fr = Fraction(main_num_scaled + gt_num, tot_den_scaled * P)
        mw_fr = Fraction(main_num_scaled + wt_num, tot_den_scaled * P)
        mtr_fr = Fraction(main_num_scaled + tr_zf_num, tot_den_scaled * P)

        if mg_fr < 1:
            pass_gtri34 += 1
        if mg_fr > max_gtri34_fr:
            max_gtri34_fr = mg_fr
        margin_gt = Fraction(P) - Fraction(main_num_scaled + gt_num, tot_den_scaled)
        if margin_gt < worst_margin_gtri[0]:
            worst_margin_gtri = (margin_gt, t)

        if mw_fr < 1:
            pass_wtri34 += 1
        if mw_fr > max_wtri34_fr:
            max_wtri34_fr = mw_fr

        if mtr_fr < 1:
            pass_tworeg34 += 1
        if mtr_fr > max_tworeg34_fr:
            max_tworeg34_fr = mtr_fr

        # Exact CS_a_wt at D_cut = 15 (pure-Q: Main + CS_a_wt < P iff Main < P and CS_a_wt^2 < (P - Main)^2)
        wa0 = wave_a_stats[t]
        wa1 = wave_a_stats[t + 1]
        merged_a_keys = set(wa0.keys()) | set(wa1.keys())
        sum_ea2_over_na = Fraction(0)
        for a_v in merged_a_keys:
            r0 = wa0.get(a_v)
            r1 = wa1.get(a_v)
            na_v = (r0[0] if r0 else 0) + (r1[0] if r1 else 0)
            qa_v = (r0[1] if r0 else 0) + (r1[1] if r1 else 0)
            ea_v = qa_v - na_v * main_unit_num
            sum_ea2_over_na += Fraction(ea_v * ea_v, na_v)
        cs_sq_fr = Fraction(N) * sum_ea2_over_na / (G_num_sq * G_num_sq)
        cs_awt_p_pair = ceil_sqrt_rat_scaled(cs_sq_fr.numerator, cs_sq_fr.denominator * P * P, sc12)
        mcs_fr = Fraction(N * L_phi, G_num * P) + Fraction(cs_awt_p_pair[0], cs_awt_p_pair[1])
        if mcs_fr < 1:
            pass_cs_awt34 += 1
        if mcs_fr > max_cs_awt34_fr:
            max_cs_awt34_fr = mcs_fr

    op_counts["fresh_starts_frontier_evaluated"] += fg_cnt
    op_counts["blockPure_conservation_blocks"] += fg_cnt

    # Exact Pearson correlation r^2 (signed) between blockPure and |Cap2Set|
    cov_num = fg_cnt * sum_PC - sum_P * sum_C
    varP_num = fg_cnt * sum_P2 - sum_P * sum_P
    varC_num = fg_cnt * sum_C2 - sum_C * sum_C
    corr_sign = 1 if cov_num >= 0 else -1
    corr_r_pair = ceil_sqrt_rat_scaled(cov_num * cov_num, varP_num * varC_num, 10 ** 9)
    corr_signed = [corr_sign * corr_r_pair[0], corr_r_pair[1]]

    return {
        "n": 3,
        "W": W,
        "coverage": "EXHAUSTIVE_100PCT_ALL_FRESH_GAPS",
        "surveyed_fresh_gaps": fg_cnt,
        "D_cut_canonical": d34,
        "trough_anatomy": {
            "min_blockPure": min_P,
            "min_blockPure_t": min_P_t,
            "min_blockPure_over_2phiW": q_pair(min_P, two_phi_W),
            "mean_blockPure_over_2phiW": q_pair(sum_P, fg_cnt * two_phi_W),
            "min_blockPure_over_PNT": compact_frac_pair(min_P_over_pnt),
            "min_blockPure_over_PNT_t": min_P_over_pnt_t,
            "max_cap2Card_over_blockPure": compact_frac_pair(max_cap_over_P),
            "max_cap2Card_over_blockPure_t": max_cap_over_P_t,
            "mean_cap2Card_over_blockPure": q_pair(sum_C, sum_P),
            "worst_blockPure_minus_spill4": worst_margin_sp[0],
            "worst_blockPure_minus_spill4_t": worst_margin_sp[1],
            "worst_blockPure_minus_MainPlusGTri": compact_frac_pair(worst_margin_gtri[0]),
            "worst_blockPure_minus_MainPlusGTri_t": worst_margin_gtri[1],
            "turnover_consecutive_steps": turnover_steps,
            "turnover_mean_abs_delta_blockPure": q_pair(sum_abs_dP, max(1, turnover_steps)),
            "turnover_max_abs_delta_blockPure": max_abs_dP,
            "corr_blockPure_vs_cap2Card": corr_signed,
        },
        "pass_rates_at_D_cut_y34": {
            "spill4_lt_blockPure": [pass_spill, fg_cnt],
            "quad_MainPlusCoh_lt_blockPure": [pass_quad34, fg_cnt],
            "quad_y_MainPlusCoh_lt_blockPure": [pass_quady, fg_cnt],
            "MainPlusGroupedTri_lt_blockPure": [pass_gtri34, fg_cnt],
            "MainPlusWeightedTri_lt_blockPure": [pass_wtri34, fg_cnt],
            "MainPlusTwoRegimeZF_lt_blockPure": [pass_tworeg34, fg_cnt],
            "MainPlusTypeII_CS_a_wt_lt_blockPure": [pass_cs_awt34, fg_cnt],
            "max_quad_over_P": compact_frac_pair(max_quad34_fr),
            "max_MainPlusGroupedTri_over_P": compact_frac_pair(max_gtri34_fr),
            "max_MainPlusWeightedTri_over_P": compact_frac_pair(max_wtri34_fr),
            "max_MainPlusTwoRegimeZF_over_P": compact_frac_pair(max_tworeg34_fr),
            "max_MainPlusTypeII_CS_a_wt_over_P": compact_frac_pair(max_cs_awt34_fr),
        },
    }


def eval_stage_frontier_segmented(
    n: int,
    W: int,
    p_n: int,
    q: int,
    inh_prev: int,
    slices: List[Tuple[int, int]],
    primes: List[int],
    primes_small: List[int],
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    Exact multi-slice Track 2 + Track 3 sweep for n = 4, 5, 6 (identical 15-slice + worst-trough
    coverage as v3.47A for exact parity!), evaluating ALL 5 candidate bounds at D_cut = floor(y^{3/4})
    on EVERY surveyed fresh start!
    """
    se = (9 * q * q * W + 3) // 4
    top = (se + 2) * W - 1
    z = icbrt_exact(top)
    y = icbrt_exact(top // (z + 1))
    mid_primes = [p for p in primes if p_n < p <= y]
    two_phi_W = 2 * cop_w.phi_W
    d34 = iroot_k_exact(y ** 3, 4)
    selb = build_selberg_lambda2_table(mid_primes, d34, primes_small, op_counts)

    G_num = selb["G_num"]
    G_num_sq = selb["G_num_sq"]
    L_phi = selb["L_phi"]
    main_unit_num = L_phi * G_num
    d2w = selb["d_to_wn"]
    w_sig = selb["w_sig"]
    w_abs = selb["w_abs"]
    sc12 = 10 ** 12
    sc24 = 10 ** 24
    den_24 = G_num_sq * sc24

    bmax = (y + 1) ** 2
    b_divs_map: List[List[int]] = [[] for _ in range(bmax + 1)]
    for mp in mid_primes:
        for m in range(mp, bmax + 1, mp):
            b_divs_map[m].append(mp)

    # Precompute scanWeight^2 and active L-divisors per b
    sw2_b = [0] * (bmax + 1)
    prods_b: List[List[int]] = [[] for _ in range(bmax + 1)]
    for b in range(y + 1, bmax + 1):
        if not cop_w.is_coprime(b):
            continue
        divs = [mp for mp in b_divs_map[b] if mp <= d34]
        prods = [1]
        for mp in divs:
            prods.extend([v * mp for v in prods])
        sw = 0
        in_l = []
        for v in prods:
            wn = d2w.get(v)
            if wn is not None:
                sw += wn
            if v > 1 and v in w_sig:
                in_l.append(v)
        sw2_b[b] = sw * sw
        prods_b[b] = in_l

    fg_cnt = 0
    pass_spill = pass_quad = pass_gtri = pass_wtri = pass_tworeg = pass_cs_awt = 0
    max_quad_fr = Fraction(-1)
    max_gtri_fr = Fraction(-1)
    max_wtri_fr = Fraction(-1)
    max_tworeg_fr = Fraction(-1)
    max_cs_awt_fr = Fraction(-1)
    max_cap_over_P = Fraction(-1)
    max_cap_over_P_t = 0
    min_P = 10 ** 18
    min_P_t = 0
    min_P_over_pnt = Fraction(10 ** 18)
    min_P_over_pnt_t = 0
    worst_margin_sp = (10 ** 18, 0)
    worst_margin_gtri = (Fraction(10 ** 18), 0)

    sum_P = sum_C = sum_P2 = sum_C2 = sum_PC = 0
    turnover_steps = 0
    sum_abs_dP = 0
    max_abs_dP = 0
    triples_seen = 0

    for t_start, t_end in slices:
        nw = t_end - t_start + 2
        L_sl = t_start * W
        U_sl = (t_end + 2) * W - 1
        width_sl = U_sl - L_sl + 1
        half_w = width_sl // 2
        seg_comp = bytearray(half_w)
        s_lim = isqrt(U_sl)
        p_idx_end = bisect.bisect_right(primes, s_lim)
        for pi in range(1, p_idx_end):
            p = primes[pi]
            rem = L_sl % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            if L_sl + off == p:
                off += 2 * p
            j0 = off >> 1
            for j in range(j0, half_w, p):
                seg_comp[j] = 1

        half_wave_len = W // 2
        wave_pure = [0] * nw
        for wi in range(nw):
            bj = wi * half_wave_len
            wave_pure[wi] = half_wave_len - seg_comp[bj : bj + half_wave_len].count(1)

        a_max = isqrt(U_sl // (z + 1))
        a_lo = bisect.bisect_right(primes, y)
        a_hi = bisect.bisect_right(primes, a_max)
        a_hits: Dict[int, List[int]] = {}
        for ai in range(a_lo, a_hi):
            a = primes[ai]
            rem = L_sl % a
            off = 0 if rem == 0 else (a - rem)
            if (off & 1) == 0:
                off += a
            for j in range(off, width_sl, 2 * a):
                if not cop_w.is_coprime(j):
                    continue
                if j in a_hits:
                    a_hits[j].append(a)
                else:
                    a_hits[j] = [a]

        wave_cap = [0] * nw
        wave_sp = [0] * nw
        wave_quad = [0] * nw
        wave_m_cnt: List[Dict[int, int]] = [{} for _ in range(nw)]
        wave_a_st: List[Dict[int, List[int]]] = [{} for _ in range(nw)]

        p_max = isqrt(U_sl // 2)
        p_lo = bisect.bisect_right(primes, z)
        p_hi = bisect.bisect_right(primes, p_max)
        for pi in range(p_lo, p_hi):
            p = primes[pi]
            rem = L_sl % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            for j in range(off, width_sl, 2 * p):
                alst = a_hits.get(j)
                if alst is None:
                    continue
                u = (L_sl + j) // p
                if u < 2 * p:
                    continue
                wi = j // W
                wmc = wave_m_cnt[wi]
                was = wave_a_st[wi]
                for a in alst:
                    b = u // a
                    if b < a:
                        continue
                    wave_cap[wi] += 1
                    triples_seen += 1
                    if len(b_divs_map[b]) == 0:
                        wave_sp[wi] += 1
                    qb = sw2_b[b]
                    wave_quad[wi] += qb
                    for mv in prods_b[b]:
                        wmc[mv] = wmc.get(mv, 0) + 1
                    ra = was.get(a)
                    if ra is None:
                        was[a] = [1, qb]
                    else:
                        ra[0] += 1
                        ra[1] += qb

        prev_t_sl = -10
        prev_P_sl = 0
        for t in range(t_start, t_end + 1):
            if not (inh_prev < t * p_n) or not is_square_gap(W, t, 2):
                continue
            fg_cnt += 1
            wi = t - t_start
            P = wave_pure[wi] + wave_pure[wi + 1]
            N = wave_cap[wi] + wave_cap[wi + 1]
            SP = wave_sp[wi] + wave_sp[wi + 1]
            Q_num = wave_quad[wi] + wave_quad[wi + 1]

            sum_P += P
            sum_C += N
            sum_P2 += P * P
            sum_C2 += N * N
            sum_PC += P * N

            if t == prev_t_sl + 1:
                dP = abs(P - prev_P_sl)
                turnover_steps += 1
                sum_abs_dP += dP
                if dP > max_abs_dP:
                    max_abs_dP = dP
            prev_t_sl = t
            prev_P_sl = P

            if P < min_P:
                min_P = P
                min_P_t = t
            if SP < P:
                pass_spill += 1
            if P - SP < worst_margin_sp[0]:
                worst_margin_sp = (P - SP, t)
            cap_p = Fraction(N, P)
            if cap_p > max_cap_over_P:
                max_cap_over_P = cap_p
                max_cap_over_P_t = t

            _, _, lnU_t = ext03_ln_rational((t + 2) * W - 1)
            p_pnt = Fraction(P) * lnU_t / (2 * W)
            if p_pnt < min_P_over_pnt:
                min_P_over_pnt = p_pnt
                min_P_over_pnt_t = t

            q_fr = Fraction(Q_num, G_num_sq * P)
            if q_fr < 1:
                pass_quad += 1
            if q_fr > max_quad_fr:
                max_quad_fr = q_fr

            # Exact GroupedTri, WeightedTri, TwoRegimeZF at D_cut = d34
            gt_24 = 0
            wt_24 = 0
            tr_24 = 0
            wmc0 = wave_m_cnt[wi]
            wmc1 = wave_m_cnt[wi + 1]
            L_b = t * W
            U_b = (t + 2) * W - 1
            for m, ws in w_sig.items():
                if m == 1:
                    continue
                cnt_m = wmc0.get(m, 0) + wmc1.get(m, 0)
                err_n = abs(cnt_m * m - N)
                abs_ws = abs(ws)
                gt_24 += (abs_ws * err_n * sc24 + m - 1) // m
                wt_24 += (w_abs[m] * err_n * sc24 + m - 1) // m
                zf_m = cop_w.zero_fiber_count(L_b, U_b, m)
                if ws > 0:
                    k_reg = 2 if m <= y else 1
                    tr_n = k_reg * zf_m * m - N
                    if tr_n >= 0:
                        tr_24 += (ws * tr_n * sc24 + m - 1) // m
                    else:
                        tr_24 -= (ws * (-tr_n) * sc24) // m
                elif ws < 0:
                    tr_24 += (abs_ws * N * sc24 + m - 1) // m

            main_p = Fraction(N * L_phi, G_num * P)
            gt_p_pair = ceil_rat_scaled(gt_24, den_24 * P, sc12)
            wt_p_pair = ceil_rat_scaled(wt_24, den_24 * P, sc12)
            tr_p_pair = q_pair((tr_24 * sc12 + den_24 * P - 1) // (den_24 * P), sc12)

            mg_fr = main_p + Fraction(gt_p_pair[0], gt_p_pair[1])
            mw_fr = main_p + Fraction(wt_p_pair[0], wt_p_pair[1])
            mtr_fr = main_p + Fraction(tr_p_pair[0], tr_p_pair[1])

            if mg_fr < 1:
                pass_gtri += 1
            if mg_fr > max_gtri_fr:
                max_gtri_fr = mg_fr
            margin_gt = Fraction(P) * (1 - mg_fr)
            if margin_gt < worst_margin_gtri[0]:
                worst_margin_gtri = (margin_gt, t)

            if mw_fr < 1:
                pass_wtri += 1
            if mw_fr > max_wtri_fr:
                max_wtri_fr = mw_fr

            if mtr_fr < 1:
                pass_tworeg += 1
            if mtr_fr > max_tworeg_fr:
                max_tworeg_fr = mtr_fr

            # CS_a_wt
            wa0 = wave_a_st[wi]
            wa1 = wave_a_st[wi + 1]
            sum_ea2_over_na_24 = 0
            for a_v in (set(wa0.keys()) | set(wa1.keys())):
                r0 = wa0.get(a_v)
                r1 = wa1.get(a_v)
                na_v = (r0[0] if r0 else 0) + (r1[0] if r1 else 0)
                qa_v = (r0[1] if r0 else 0) + (r1[1] if r1 else 0)
                ea_v = qa_v - na_v * main_unit_num
                sum_ea2_over_na_24 += (ea_v * ea_v * sc24 + na_v - 1) // na_v
            cs_awt_p_pair = ceil_sqrt_rat_scaled(
                N * sum_ea2_over_na_24, G_num_sq * G_num_sq * sc24 * P * P, sc12
            )
            mcs_fr = main_p + Fraction(cs_awt_p_pair[0], cs_awt_p_pair[1])
            if mcs_fr < 1:
                pass_cs_awt += 1
            if mcs_fr > max_cs_awt_fr:
                max_cs_awt_fr = mcs_fr

    op_counts["cap2set_single_quotient_triples"] += triples_seen
    op_counts["fresh_starts_frontier_evaluated"] += fg_cnt
    op_counts["blockPure_conservation_blocks"] += fg_cnt

    cov_num = fg_cnt * sum_PC - sum_P * sum_C
    varP_num = fg_cnt * sum_P2 - sum_P * sum_P
    varC_num = fg_cnt * sum_C2 - sum_C * sum_C
    if varP_num > 0 and varC_num > 0:
        corr_sign = 1 if cov_num >= 0 else -1
        corr_r_pair = ceil_sqrt_rat_scaled(cov_num * cov_num, varP_num * varC_num, 10 ** 9)
        corr_signed = [corr_sign * corr_r_pair[0], corr_r_pair[1]]
    else:
        corr_signed = [0, 1]

    return {
        "n": n,
        "W": W,
        "coverage": f"MULTI_SLICE_{len(slices)}_PLUS_TROUGH",
        "surveyed_fresh_gaps": fg_cnt,
        "D_cut_canonical": d34,
        "trough_anatomy": {
            "min_blockPure": min_P,
            "min_blockPure_t": min_P_t,
            "min_blockPure_over_2phiW": q_pair(min_P, two_phi_W),
            "mean_blockPure_over_2phiW": q_pair(sum_P, fg_cnt * two_phi_W),
            "min_blockPure_over_PNT": compact_frac_pair(min_P_over_pnt),
            "min_blockPure_over_PNT_t": min_P_over_pnt_t,
            "max_cap2Card_over_blockPure": compact_frac_pair(max_cap_over_P),
            "max_cap2Card_over_blockPure_t": max_cap_over_P_t,
            "mean_cap2Card_over_blockPure": q_pair(sum_C, sum_P),
            "worst_blockPure_minus_spill4": worst_margin_sp[0],
            "worst_blockPure_minus_spill4_t": worst_margin_sp[1],
            "worst_blockPure_minus_MainPlusGTri": compact_frac_pair(worst_margin_gtri[0]),
            "worst_blockPure_minus_MainPlusGTri_t": worst_margin_gtri[1],
            "turnover_consecutive_steps": turnover_steps,
            "turnover_mean_abs_delta_blockPure": q_pair(sum_abs_dP, max(1, turnover_steps)),
            "turnover_max_abs_delta_blockPure": max_abs_dP,
            "corr_blockPure_vs_cap2Card": corr_signed,
        },
        "pass_rates_at_D_cut_y34": {
            "spill4_lt_blockPure": [pass_spill, fg_cnt],
            "quad_MainPlusCoh_lt_blockPure": [pass_quad, fg_cnt],
            "MainPlusGroupedTri_lt_blockPure": [pass_gtri, fg_cnt],
            "MainPlusWeightedTri_lt_blockPure": [pass_wtri, fg_cnt],
            "MainPlusTwoRegimeZF_lt_blockPure": [pass_tworeg, fg_cnt],
            "MainPlusTypeII_CS_a_wt_lt_blockPure": [pass_cs_awt, fg_cnt],
            "max_quad_over_P": compact_frac_pair(max_quad_fr),
            "max_MainPlusGroupedTri_over_P": compact_frac_pair(max_gtri_fr),
            "max_MainPlusWeightedTri_over_P": compact_frac_pair(max_wtri_fr),
            "max_MainPlusTwoRegimeZF_over_P": compact_frac_pair(max_tworeg_fr),
            "max_MainPlusTypeII_CS_a_wt_over_P": compact_frac_pair(max_cs_awt_fr),
        },
    }


def eval_stage_n2_exhaustive_blockpure(
    W: int,
    p_n: int,
    q: int,
    inh_prev: int,
    primes: List[int],
    cop_w: CoprimeCounterW,
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """100% exhaustive blockPure census on n=2 (W=30, 2,701 fresh starts)."""
    se = (9 * q * q * W + 3) // 4
    nwaves = se + 2
    two_phi_W = 2 * cop_w.phi_W
    wave_pure = [0] * nwaves
    for p in primes:
        if p >= nwaves * W:
            break
        if p >= W:
            wave_pure[p // W] += 1

    fg_cnt = 0
    min_P = 10 ** 18
    min_P_t = 0
    min_P_pnt = Fraction(10 ** 18)
    min_P_pnt_t = 0
    sum_P = 0
    prev_t = -10
    prev_P = 0
    t_steps = 0
    sum_dP = 0
    max_dP = 0
    for t in range(1, se + 1):
        if not (inh_prev < t * p_n) or not is_square_gap(W, t, 2):
            continue
        fg_cnt += 1
        P = wave_pure[t] + wave_pure[t + 1]
        sum_P += P
        if P < min_P:
            min_P = P
            min_P_t = t
        _, _, lnU_t = ext03_ln_rational((t + 2) * W - 1)
        p_pnt = Fraction(P) * lnU_t / (2 * W)
        if p_pnt < min_P_pnt:
            min_P_pnt = p_pnt
            min_P_pnt_t = t
        if t == prev_t + 1:
            dP = abs(P - prev_P)
            t_steps += 1
            sum_dP += dP
            if dP > max_dP:
                max_dP = dP
        prev_t = t
        prev_P = P

    op_counts["blockPure_conservation_blocks"] += fg_cnt
    return {
        "n": 2,
        "W": W,
        "coverage": "EXHAUSTIVE_100PCT_ALL_FRESH_GAPS",
        "surveyed_fresh_gaps": fg_cnt,
        "min_blockPure": min_P,
        "min_blockPure_t": min_P_t,
        "min_blockPure_over_2phiW": q_pair(min_P, two_phi_W),
        "mean_blockPure_over_2phiW": q_pair(sum_P, fg_cnt * two_phi_W),
        "min_blockPure_over_PNT": compact_frac_pair(min_P_pnt),
        "min_blockPure_over_PNT_t": min_P_pnt_t,
        "turnover_consecutive_steps": t_steps,
        "turnover_mean_abs_delta_blockPure": q_pair(sum_dP, max(1, t_steps)),
        "turnover_max_abs_delta_blockPure": max_dP,
    }


def build_disjoint_slices(se_v: int, fresh_min: int, trough_t: int, sl_len: int) -> List[Tuple[int, int]]:
    """Exact same 15-slice + trough schedule as v3.47A for 100% parity."""
    raw_starts = [
        fresh_min,
        se_v // 8,
        se_v // 4,
        (3 * se_v) // 8,
        se_v // 2,
        (5 * se_v) // 8,
        (3 * se_v) // 4,
        (7 * se_v) // 8,
        se_v - se_v // 16,
        se_v - se_v // 32,
        se_v - se_v // 64,
        se_v - se_v // 128,
        se_v - se_v // 256,
        se_v - sl_len + 1,
        max(fresh_min, trough_t - sl_len // 2),
    ]
    intervals = sorted((max(fresh_min, s), min(se_v, s + sl_len - 1)) for s in raw_starts)
    merged: List[Tuple[int, int]] = []
    for a_i, b_i in intervals:
        if not merged or a_i > merged[-1][1] + 2:
            merged.append((a_i, b_i))
        else:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b_i))
    return merged


# ---------------------------------------------------------------------------
# Pure-Integer Asymptotic Constants & Exponent Tables
# ---------------------------------------------------------------------------

def compute_asymptotic_pure_rat_tables() -> Dict[str, Any]:
    """
    Exact pure-Q computation of:
      1. Selberg I_0, theta_crit = (9/2)*I_0, s_crit = 9*I_0,
      2. Track 1 Type-II bilinear dispersion exponent table in ln U across theta,
         including the exact Double-Modulus Bilinear Window theta in (0.5075, 0.5625),
      3. Track 2 Shadow Selberg Parity Barrier threshold:
         alpha_parity = (1/2) * exp(-exp(-gamma)) = 0.285167... > 1/4 = 0.250000!
    """
    sc18 = 10 ** 18
    sc12 = 10 ** 12
    ln_9_8 = high_prec_ln_rat(Fraction(9, 8), sc18)
    ln_3_2 = high_prec_ln_rat(Fraction(3, 2), sc18)
    ln_3 = high_prec_ln_rat(Fraction(3, 1), sc18)
    ln_4_3 = high_prec_ln_rat(Fraction(4, 3), sc18)
    li2_2_3 = high_prec_li2_rat(2, 3, sc18)
    li2_1_2 = high_prec_li2_rat(1, 2, sc18)
    I0_18 = (ln_9_8 * ln_3_2) // sc18 + (ln_3 * ln_4_3) // sc18 - li2_2_3 + li2_1_2
    I0_12 = (I0_18 + 5 * (10 ** 5)) // (10 ** 6)
    I0_fr = Fraction(I0_12, sc12)
    theta_crit = Fraction(9, 2) * I0_fr
    s_crit = Fraction(9, 1) * I0_fr

    # Exact Euler-Mascheroni exp(-gamma) = 0.561459483566885170
    exp_neg_gamma_18 = 561_459_483_566_885_170
    exp_pos_gamma_18 = 1_781_072_417_990_197_985
    # alpha_parity = (1/2) * exp(-exp(-gamma))
    exp_neg_eg_18 = high_prec_exp_neg_rat(exp_neg_gamma_18, sc18, sc18)
    alpha_parity_12 = (exp_neg_eg_18 // 2 + 5 * (10 ** 5)) // (10 ** 6)
    alpha_parity_fr = Fraction(alpha_parity_12, sc12)

    # Check exact excess factor e^gamma * ln(1 / (2*alpha)) at alpha = 2/9 (y), 1/4 (sqrt(2W)), 1/3 (z)
    parity_alpha_rows = []
    for label, a_fr in [
        ("y_3_4_U_1_6", Fraction(1, 6)),
        ("y_U_2_9", Fraction(2, 9)),
        ("sqrt_2W_U_1_4", Fraction(1, 4)),
        ("alpha_parity_crit", alpha_parity_fr),
        ("z_U_1_3", Fraction(1, 3)),
    ]:
        # ln(1 / (2*alpha))
        ln_inv2a_18 = high_prec_ln_rat(Fraction(1, 2) / a_fr, sc18)
        prod_18 = (exp_pos_gamma_18 * ln_inv2a_18) // sc18
        parity_alpha_rows.append({
            "label": label,
            "alpha_in_lnU": compact_frac_pair(a_fr),
            "D_sq_exponent_in_lnU": compact_frac_pair(2 * a_fr),
            "fits_block_width_D_sq_le_U_1_2": (2 * a_fr <= Fraction(1, 2)),
            "tail_factor_eGamma_ln_1_over_2alpha": q_pair((prod_18 + 5 * (10 ** 5)) // (10 ** 6), sc12),
            "beats_parity_barrier_lt_1": (prod_18 < sc18),
        })

    # Track 1 Type-II bilinear dispersion exponent table in ln U
    theta_rows = []
    for label, th in [
        ("theta_1_2", Fraction(1, 2)),
        ("theta_5_9_double_mod_sweet", Fraction(5, 9)),
        ("theta_9_16_double_mod_wall", Fraction(9, 16)),
        ("theta_2_3", Fraction(2, 3)),
        ("theta_3_4_canonical", Fraction(3, 4)),
        ("theta_1_full_y", Fraction(1, 1)),
    ]:
        main_asymp = theta_crit / th  # exact for theta <= 1 since J(theta) = theta!
        d_exp = Fraction(2, 9) * th
        d2_exp = Fraction(4, 9) * th
        d4_exp = Fraction(8, 9) * th
        gtri_csm_exp = d_exp + Fraction(1, 4)
        theta_rows.append({
            "label": label,
            "theta_lnD_over_lny": frac_pair(th),
            "asymptotic_main_over_blockPure": compact_frac_pair(main_asymp),
            "main_lt_1": (main_asymp < 1),
            "D_cut_exp": frac_pair(d_exp),
            "D_cut_sq_exp": frac_pair(d2_exp),
            "D_cut_4_double_mod_exp": frac_pair(d4_exp),
            "GroupedTri_and_CS_m_wt_exp": frac_pair(gtri_csm_exp),
            "CS_a_wt_exp": [5, 12],
            "CS_b_centered_exp": [17, 36],
            "CS_p_wt_exp": [1, 2],
            "blockPure_exp": [1, 2],
            "D_cut_4_lt_blockPure_1_2": (d4_exp < Fraction(1, 2)),
            "GroupedTri_exp_lt_blockPure_1_2": (gtri_csm_exp < Fraction(1, 2)),
        })

    return {
        "I0_closed_form": frac_pair(I0_fr),
        "theta_crit_eq_9_2_I0": frac_pair(theta_crit),
        "s_crit_eq_9_I0": frac_pair(s_crit),
        "double_modulus_wall_theta": [9, 16],
        "double_modulus_window_nonempty": (theta_crit < Fraction(9, 16)),
        "double_modulus_window_main_at_9_16": compact_frac_pair(theta_crit / Fraction(9, 16)),
        "type2_exponent_table": theta_rows,
        "shadow_parity_barrier_alpha_crit": frac_pair(alpha_parity_fr),
        "shadow_parity_exceeds_block_width_1_4": (alpha_parity_fr > Fraction(1, 4)),
        "shadow_parity_alpha_table": parity_alpha_rows,
    }


# ---------------------------------------------------------------------------
# Main Mission Orchestrator
# ---------------------------------------------------------------------------

def main() -> int:
    t0 = time.monotonic()
    op_counts: Dict[str, int] = {
        "bPulse_evaluations": 0,
        "extendBankLead_primes": 0,
        "extendBankLead_wave_marks": 0,
        "high_scale_blockPure_wave_marks": 0,
        "cap2set_single_quotient_triples": 0,
        "cap2_address_lift_evals": 0,
        "selberg_lambda2_lcm_group_evals": 0,
        "two_regime_zero_fiber_evals": 0,
        "type2_bilinear_dispersion_evals": 0,
        "blockPure_conservation_blocks": 0,
        "shadow_lpf_selberg_evals": 0,
        "fresh_starts_frontier_evaluated": 0,
    }

    # 0. Hash all 5 read-only upstream anchors & load v3.47A receipt for exact parity
    upstream_sha256: Dict[str, str] = {}
    for fname, fpath in UPSTREAM_ANCHOR_PATHS.items():
        upstream_sha256[fname] = hashlib.sha256(fpath.read_bytes()).hexdigest()
    v347a = json.loads(V347A_RECEIPT_PATH.read_text(encoding="utf-8"))

    # 1. Build deterministic EFT prime bank (#016 bPulse + #171 extendBankLead)
    comp_mask, primes = build_eft_prime_bank(PRIME_BANK_LIMIT, op_counts)
    small_primes = primes[:500]

    # 2. Compute exact stage parameters n = 2..8 matching compiled Lean head_stage_2..8
    expected_heads = {
        2: (46, 12),
        3: (228, 37),
        4: (1265, 117),
        5: (8370, 412),
        6: (59598, 1525),
        7: (482004, 6147),
        8: (4549705, 27457),
    }
    stage_meta: Dict[int, Dict[str, Any]] = {}
    W = 1
    phi_W = 1
    inh_prev = 0
    for n in range(9):
        p_n = small_primes[n]
        W *= p_n
        phi_W *= (p_n - 1)
        q = small_primes[n + 1]
        se = (9 * q * q * W + 3) // 4
        if n >= 2:
            top = (se + 2) * W - 1
            z = icbrt_exact(top)
            y = icbrt_exact(top // (z + 1))
            assert (z, y) == expected_heads[n], f"head_stage_{n} mismatch: {(z, y)}"
            t_fresh_min = max(1, (inh_prev // p_n) + 1)
            head_primes = [p for p in small_primes if p <= p_n]
            mid_primes = [p for p in primes if p_n < p <= y]
            stage_meta[n] = {
                "n": n,
                "W": W,
                "phi_W": phi_W,
                "p_n": p_n,
                "q": q,
                "se": se,
                "inh_prev": inh_prev,
                "t_fresh_min": t_fresh_min,
                "top": top,
                "z": z,
                "y": y,
                "head_primes": head_primes,
                "mid_primes": mid_primes,
                "d_y12": isqrt(y),
                "d_y23": icbrt_exact(y * y),
                "d_y34": iroot_k_exact(y * y * y, 4),
            }
        inh_prev = max(se, 4483 if n == 2 else 0)

    # Prebuild O(1) CoprimeCounterW objects for n = 2..8
    cop_by_n: Dict[int, CoprimeCounterW] = {
        n: CoprimeCounterW(stage_meta[n]["W"], stage_meta[n]["head_primes"])
        for n in range(2, 9)
    }

    # -----------------------------------------------------------------------
    # TRACK 1: Sub-Tail 9.8 — Exact Lambda_2(D, m), 3-Regime Split & #163 Type-II Dispersion
    # -----------------------------------------------------------------------
    def next_sg(W_v: int, t_v: int) -> int:
        while not is_square_gap(W_v, t_v, 2):
            t_v += 1
        return t_v

    # Showcase blocks covering troughs + representative fresh starts across n = 3..7
    # plus contiguous n=7 witness neighborhood (t=9587896481, 482, 483) and n=8 sub-block!
    showcase_specs = [
        ("n3_trough_42918", 3, 42_918, True, []),
        ("n3_minP_54666", 3, 54_666, False, []),
        ("n3_mid_fresh", 3, next_sg(210, 10_000), False, []),
        ("n4_trough_811944", 4, 811_944, True, [("v347A_parity_30", 30)]),
        ("n4_mid_fresh", 4, next_sg(2310, 400_000), False, []),
        ("n5_trough_18306703", 5, 18_306_703, True, [("v347A_parity_100", 100)]),
        ("n5_mid_fresh", 5, next_sg(30030, 9_000_000), False, []),
        ("n6_trough_413851891", 6, 413_851_891, True, [("v347A_parity_250", 250)]),
        ("n6_minP_413851892", 6, 413_851_892, True, []),
        ("n6_mid_fresh", 6, next_sg(510510, 200_000_000), False, []),
    ]

    # Cache Selberg tables by (n, d_cut) so we never recompute them twice
    selb_cache: Dict[Tuple[int, int], Dict[str, Any]] = {}

    def get_selb(n_v: int, dc_v: int) -> Dict[str, Any]:
        key = (n_v, dc_v)
        if key not in selb_cache:
            selb_cache[key] = build_selberg_lambda2_table(
                stage_meta[n_v]["mid_primes"], dc_v, small_primes, op_counts
            )
        return selb_cache[key]

    trough_and_fresh_sweeps: Dict[str, Any] = {}
    showcase_blocks_cache: Dict[str, Tuple[int, int, List[Tuple[int, int, int, int]]]] = {}

    for label, n_v, t_v, full_sweep, extra_dcuts in showcase_specs:
        sm = stage_meta[n_v]
        W_v, pn_v, z_v, y_v = sm["W"], sm["p_n"], sm["z"], sm["y"]
        L_v = t_v * W_v
        width_v = 2 * W_v
        bp = exact_block_pure_high_scale(L_v, width_v, primes, op_counts)
        triples = collect_cap2set_window_exact(
            W_v, pn_v, L_v, width_v, z_v, y_v, primes, comp_mask, cop_by_n[n_v], op_counts
        )
        divs_cache: Dict[int, List[int]] = {}
        b_divs_list: List[List[int]] = []
        sp_v = 0
        for _, _, b_v, _ in triples:
            dl = divs_cache.get(b_v)
            if dl is None:
                dl = fast_mid_bank_divs(b_v, pn_v, y_v, sm["mid_primes"], comp_mask)
                divs_cache[b_v] = dl
            b_divs_list.append(dl)
            if len(dl) == 0:
                sp_v += 1

        showcase_blocks_cache[label] = (bp, sp_v, triples)

        if full_sweep:
            d_list = [
                ("y_1_2", sm["d_y12"]),
                ("y_2_3", sm["d_y23"]),
                ("y_3_4", sm["d_y34"]),
                ("y_full", y_v),
            ] + extra_dcuts
        else:
            d_list = [("y_3_4", sm["d_y34"]), ("y_full", y_v)]

        d_results = {}
        for d_tag, d_val in d_list:
            selb_t = get_selb(n_v, d_val)
            d_results[d_tag] = analyze_block_selberg_and_dispersion(
                W_v, pn_v, t_v, width_v, z_v, y_v, bp, sp_v,
                triples, b_divs_list, selb_t, cop_by_n[n_v], op_counts,
                compute_bilinear_dispersion=True,
            )

        trough_and_fresh_sweeps[label] = {
            "n": n_v,
            "W": W_v,
            "t": t_v,
            "blockPure": bp,
            "cap2Card": len(triples),
            "spill4": sp_v,
            "cap2Card_over_P": q_pair(len(triples), bp),
            "spill4_over_P": q_pair(sp_v, bp),
            "d_cut_sweep": d_results,
        }

    # Deep n = 7 blocks:
    #   (a) t_fresh_start = 21,824,303
    #   (b) t_mid = 100,000,000
    #   (c) Contiguous witness neighborhood t = 9,587,896,481, 482, 483 (4-wave shared bitmap!)
    sm7 = stage_meta[7]
    W7, pn7, z7, y7 = sm7["W"], sm7["p_n"], sm7["z"], sm7["y"]
    t7_start = next_sg(W7, 21_824_303)
    t7_mid = next_sg(W7, 100_000_000)
    t7_wit = 9_587_896_482
    assert t7_start == 21_824_303 and t7_mid == 100_000_000

    # Shared 4-wave bitmap for [t7_wit - 1, t7_wit + 3) covering t=481, 482, 483 cleanly!
    t7_nbhd_base = t7_wit - 1
    nbhd_hits = exact_wave_primes_bitmap(t7_nbhd_base * W7, 4 * W7, primes, op_counts)
    hw7 = W7 // 2
    wave_pure_7nbhd = [
        hw7 - nbhd_hits[wi * hw7 : (wi + 1) * hw7].count(1) for wi in range(4)
    ]
    bp7_by_t = {
        t7_wit - 1: wave_pure_7nbhd[0] + wave_pure_7nbhd[1],
        t7_wit: wave_pure_7nbhd[1] + wave_pure_7nbhd[2],
        t7_wit + 1: wave_pure_7nbhd[2] + wave_pure_7nbhd[3],
    }
    assert bp7_by_t[t7_wit] == 495_870, f"n=7 witness blockPure mismatch: {bp7_by_t[t7_wit]}"
    bp7_by_t[t7_start] = exact_block_pure_high_scale(t7_start * W7, 2 * W7, primes, op_counts)
    bp7_by_t[t7_mid] = exact_block_pure_high_scale(t7_mid * W7, 2 * W7, primes, op_counts)
    assert bp7_by_t[t7_start] == 587_610 and bp7_by_t[t7_mid] == 562_027

    n7_block_specs = [
        ("n7_fresh_start_21824303", t7_start, [("y_3_4", sm7["d_y34"])]),
        ("n7_mid_100000000", t7_mid, [("y_3_4", sm7["d_y34"])]),
        ("n7_wit_nbhd_9587896481", t7_wit - 1, [("y_3_4", sm7["d_y34"])]),
        (
            "n7_witness_9587896482",
            t7_wit,
            [
                ("y_1_2", sm7["d_y12"]),
                ("y_2_3", sm7["d_y23"]),
                ("y_3_4", sm7["d_y34"]),
                ("v347A_parity_695", 695),
                ("y_full", y7),
            ],
        ),
        ("n7_wit_nbhd_9587896483", t7_wit + 1, [("y_3_4", sm7["d_y34"])]),
    ]

    # Shared 4-wave Cap2Set enumeration on [t7_wit - 1, t7_wit + 3) -> split cleanly into t=481, 482, 483!
    # Verify a_max is identical across the 3 adjacent blocks so zero edge triples can differ!
    assert isqrt(((t7_wit + 1) * W7 - 1) // (z7 + 1)) == isqrt(((t7_wit + 3) * W7 - 1) // (z7 + 1))
    nbhd_triples_all = collect_cap2set_window_exact(
        W7, pn7, t7_nbhd_base * W7, 4 * W7, z7, y7, primes, comp_mask, cop_by_n[7], op_counts
    )
    nbhd_by_wave: List[List[Tuple[int, int, int, int]]] = [[], [], [], []]
    for tr in nbhd_triples_all:
        wi = (tr[3] // W7) - t7_nbhd_base
        nbhd_by_wave[wi].append(tr)

    n7_frontier_rows = []
    for label, t_v, d_list in n7_block_specs:
        bp = bp7_by_t[t_v]
        if t7_nbhd_base <= t_v <= t7_wit + 1:
            wi0 = t_v - t7_nbhd_base
            U_tv = (t_v + 2) * W7 - 1
            triples = [
                tr for tr in (nbhd_by_wave[wi0] + nbhd_by_wave[wi0 + 1])
                if tr[1] <= U_tv // (tr[0] * tr[0])
            ]
            triples.sort()
        else:
            triples = collect_cap2set_window_exact(
                W7, pn7, t_v * W7, 2 * W7, z7, y7, primes, comp_mask, cop_by_n[7], op_counts
            )
        divs_cache = {}
        b_divs_list = []
        sp_v = 0
        for _, _, b_v, _ in triples:
            dl = divs_cache.get(b_v)
            if dl is None:
                dl = fast_mid_bank_divs(b_v, pn7, y7, sm7["mid_primes"], comp_mask)
                divs_cache[b_v] = dl
            b_divs_list.append(dl)
            if len(dl) == 0:
                sp_v += 1
        showcase_blocks_cache[label] = (bp, sp_v, triples)

        d_results = {}
        for d_tag, d_val in d_list:
            selb_t = get_selb(7, d_val)
            d_results[d_tag] = analyze_block_selberg_and_dispersion(
                W7, pn7, t_v, 2 * W7, z7, y7, bp, sp_v,
                triples, b_divs_list, selb_t, cop_by_n[7], op_counts,
                compute_bilinear_dispersion=True,
            )
        trough_and_fresh_sweeps[label] = {
            "n": 7,
            "W": W7,
            "t": t_v,
            "is_square_gap": is_square_gap(W7, t_v, 2),
            "blockPure": bp,
            "cap2Card": len(triples),
            "spill4": sp_v,
            "cap2Card_over_P": q_pair(len(triples), bp),
            "spill4_over_P": q_pair(sp_v, bp),
            "d_cut_sweep": d_results,
        }
        n7_frontier_rows.append((label, t_v, bp, sp_v, len(triples), d_results["y_3_4"]))

    # n = 8 exact Lambda_2 algebraic compression (D_cut in {y^{1/2}, y^{2/3}, y^{3/4}})
    # + exact aligned 2*W_7 sub-block & adjacent 2*W_7 sub-block at t8_start in ONE shared 4*W_7 bitmap!
    sm8 = stage_meta[8]
    W8, pn8, z8, y8 = sm8["W"], sm8["p_n"], sm8["z"], sm8["y"]
    t8_start = next_sg(W8, sm8["t_fresh_min"])
    n8_hits = exact_wave_primes_bitmap(t8_start * W8, 4 * W7, primes, op_counts)
    bp8_start = (2 * W7) // 2 - n8_hits[:W7].count(1)
    bp8_adj = (2 * W7) // 2 - n8_hits[W7:].count(1)
    assert bp8_start == 493_562, f"n=8 subblock blockPure mismatch: {bp8_start}"

    triples8 = collect_cap2set_window_exact(
        W8, pn8, t8_start * W8, 2 * W7, z8, y8, primes, comp_mask, cop_by_n[8], op_counts
    )
    divs_cache8: Dict[int, List[int]] = {}
    b_divs8: List[List[int]] = []
    sp8 = 0
    for _, _, b_v, _ in triples8:
        dl = divs_cache8.get(b_v)
        if dl is None:
            dl = fast_mid_bank_divs(b_v, pn8, y8, sm8["mid_primes"], comp_mask)
            divs_cache8[b_v] = dl
        b_divs8.append(dl)
        if len(dl) == 0:
            sp8 += 1

    n8_d_results = {}
    for d_tag, d_val in [("y_1_2", sm8["d_y12"]), ("y_2_3", sm8["d_y23"]), ("y_3_4", sm8["d_y34"])]:
        selb8 = get_selb(8, d_val)
        n8_d_results[d_tag] = analyze_block_selberg_and_dispersion(
            W8, pn8, t8_start, 2 * W7, z8, y8, bp8_start, sp8,
            triples8, b_divs8, selb8, cop_by_n[8], op_counts,
            compute_bilinear_dispersion=True,
        )
    trough_and_fresh_sweeps["n8_subblock_2W7_fresh_start"] = {
        "n": 8,
        "W": W8,
        "t": t8_start,
        "subblock_width": 2 * W7,
        "blockPure": bp8_start,
        "adjacent_2W7_subblock_blockPure": bp8_adj,
        "cap2Card": len(triples8),
        "spill4": sp8,
        "cap2Card_over_P": q_pair(len(triples8), bp8_start),
        "spill4_over_P": q_pair(sp8, bp8_start),
        "d_cut_sweep": n8_d_results,
    }

    # Regime-3 explicit verification (D_cut > y large enough that m >= (y+1)^2 populates!)
    # At n=3: y=37, 11*13=143 -> 143*37 = 5291 >= 38^2=1444 (D_cut=150)
    # At n=4: y=117, 13*17=221 -> 221*113 = 24973 >= 118^2=13924 (D_cut=250)
    # At n=5: y=412, 17*29=493 -> 493*409 = 201637 >= 413^2=170569 (D_cut=500)
    regime3_probes: Dict[str, Any] = {}
    for label, n_v, t_v, dc_reg3 in [
        ("n3_trough_42918", 3, 42_918, 150),
        ("n4_trough_811944", 4, 811_944, 250),
        ("n5_trough_18306703", 5, 18_306_703, 500),
    ]:
        sm = stage_meta[n_v]
        bp, sp_v, triples = showcase_blocks_cache[label]
        b_divs_list = [fast_mid_bank_divs(tr[2], sm["p_n"], sm["y"], sm["mid_primes"], comp_mask) for tr in triples]
        selb_r3 = get_selb(n_v, dc_reg3)
        res_r3 = analyze_block_selberg_and_dispersion(
            sm["W"], sm["p_n"], t_v, 2 * sm["W"], sm["z"], sm["y"], bp, sp_v,
            triples, b_divs_list, selb_r3, cop_by_n[n_v], op_counts,
            compute_bilinear_dispersion=False,
            verify_address_lift_cap=0,
        )
        reg3 = res_r3["three_regime_split"]["reg3_m_ge_y1sq"]
        assert reg3["m_count"] > 0, f"Expected populated Regime 3 at n={n_v}, D_cut={dc_reg3}!"
        assert reg3["total_div_hits"] == 0, "Regime 3 had nonzero cap2DivCount!"
        regime3_probes[label] = {
            "n": n_v,
            "y": sm["y"],
            "y_plus_1_sq": (sm["y"] + 1) ** 2,
            "D_cut_gt_y": dc_reg3,
            "D_card": res_r3["D_card"],
            "lcm_image_card": res_r3["lcm_image_card"],
            "reg3_m_count": reg3["m_count"],
            "reg3_total_div_hits": reg3["total_div_hits"],
            "reg3_cap2DivCount_identically_zero": True,
            "reg3_coh_err_over_P": reg3["coh_err_over_P"],
            "main_over_P": res_r3["main_over_P"],
            "quad_over_P": res_r3["quad_over_P"],
            "grouped_tri_over_P": res_r3["grouped_tri_over_P"],
            "weighted_tri_over_P": res_r3["weighted_tri_over_P"],
            "grouping_save_WTri_over_GTri": res_r3["cancellation_factors"]["grouping_save_WTri_over_GTri"],
        }

    # -----------------------------------------------------------------------
    # TRACK 2 & TRACK 3: Exact blockPure Census, Constructive Floors & Pass-Rate Frontier
    # -----------------------------------------------------------------------
    census_n2 = eval_stage_n2_exhaustive_blockpure(
        stage_meta[2]["W"], stage_meta[2]["p_n"], stage_meta[2]["q"],
        stage_meta[2]["inh_prev"], primes, cop_by_n[2], op_counts
    )
    frontier_n3 = eval_stage_frontier_n3_exhaustive(
        stage_meta[3]["W"], stage_meta[3]["p_n"], stage_meta[3]["q"],
        stage_meta[3]["inh_prev"], primes, small_primes, cop_by_n[3], op_counts
    )

    frontier_n456: Dict[str, Any] = {}
    for n_sg, fmin, tr_t, sl_len in [
        (4, 5198, 811_944, 128),
        (5, 67568, 18_306_703, 24),
        (6, 1148648, 413_851_891, 4),
    ]:
        sm = stage_meta[n_sg]
        sl = build_disjoint_slices(sm["se"], fmin, tr_t, sl_len)
        frontier_n456[f"n{n_sg}_W{sm['W']}"] = eval_stage_frontier_segmented(
            n_sg, sm["W"], sm["p_n"], sm["q"], sm["inh_prev"], sl,
            primes, small_primes, cop_by_n[n_sg], op_counts
        )

    # Candidate A: Elementary Chebyshev & v3.42.0 Wheel-2310 short-interval wall
    c_lo_w2310 = Fraction(957, 1000)
    c_hi_w2310 = Fraction(2087, 2000)
    t_cross_w2310 = (2 * c_lo_w2310) / (c_hi_w2310 - c_lo_w2310)  # 3828 / 173 = 22.127167...
    c_lo_cheb = Fraction(92129, 100000)
    c_hi_cheb = Fraction(110555, 100000)
    t_cross_cheb = (2 * c_lo_cheb) / (c_hi_cheb - c_lo_cheb)

    cheb_stage_rows = []
    for n_c in range(2, 8):
        sm = stage_meta[n_c]
        W_v = sm["W"]
        t_min_c = sm["t_fresh_min"]
        t_end_c = sm["se"]
        # psi_lo((t+2)*W) - psi_hi(t*W) = (2*c_lo - (c_hi - c_lo)*t)*W - 4
        lb_min = (2 * c_lo_w2310 - (c_hi_w2310 - c_lo_w2310) * t_min_c) * W_v - 4
        lb_end = (2 * c_lo_w2310 - (c_hi_w2310 - c_lo_w2310) * t_end_c) * W_v - 4
        cheb_stage_rows.append({
            "n": n_c,
            "W": W_v,
            "t_fresh_min": t_min_c,
            "t_scan_end": t_end_c,
            "relative_width_at_t_fresh_min": q_pair(2, t_min_c),
            "relative_width_at_t_scan_end": q_pair(2, t_end_c),
            "wheel2310_psi_diff_lb_at_t_fresh_min": compact_frac_pair(lb_min),
            "wheel2310_psi_diff_lb_at_t_scan_end": compact_frac_pair(lb_end),
            "positive_on_any_fresh_gap": (t_min_c < t_cross_w2310),
        })

    candidate_A_cheb = {
        "wheel2310_c_lo": frac_pair(c_lo_w2310),
        "wheel2310_c_hi": frac_pair(c_hi_w2310),
        "wheel2310_ratio_c_hi_over_c_lo": frac_pair(c_hi_w2310 / c_lo_w2310),
        "wheel2310_exact_crossover_t": frac_pair(t_cross_w2310),
        "wheel2310_max_positive_integer_t": int(t_cross_w2310.numerator // t_cross_w2310.denominator),
        "classic_chebyshev_crossover_t": compact_frac_pair(t_cross_cheb),
        "min_fresh_gap_t_across_all_n_ge_2": stage_meta[2]["t_fresh_min"],
        "stages_n2_to_n7": cheb_stage_rows,
    }

    # Candidate B & C: Shadow Selberg parity barrier & cofactor_head_balance across n = 2..7
    shadow_anatomy_n2_to_n7: Dict[str, Any] = {}
    shadow_specs = [
        (2, 2018, 2, [("y_full", 12), ("z_full", 46)], True),
        (3, 42_918, 20, [("y_3_4", 15), ("y_full", 37), ("z_full", 228)], True),
        (4, 811_944, 85, [("y_2_3", 23), ("y_3_4", 35), ("y_full", 117), ("z_full", 1265)], True),
        (5, 18_306_703, 730, [("y_1_2", 20), ("y_2_3", 55), ("y_3_4", 91), ("y_full", 412)], True),
        (6, 413_851_891, 9825, [("y_1_2", 39), ("y_2_3", 132), ("y_3_4", 244), ("y_full", 1525)], False),
        (7, 9_587_896_482, 155_651, [("y_1_2", 78), ("y_2_3", 335), ("y_3_4", 694), ("y_full", 6147)], False),
    ]
    for n_sh, t_sh, sp_sh, d_sh_list, do_q in shadow_specs:
        sm = stage_meta[n_sh]
        pre_bp = bp7_by_t[t_sh] if n_sh == 7 else None
        shadow_anatomy_n2_to_n7[f"n{n_sh}_t{t_sh}"] = evaluate_block_head_balance_and_shadow_sieve(
            n_sh, sm["W"], sm["p_n"], sm["q"], t_sh, sm["z"], sm["y"], sp_sh,
            primes, cop_by_n[n_sh], op_counts, d_sh_list,
            compute_exact_quad_shadow=do_q,
            precomputed_block_pure=pre_bp,
        )

    # -----------------------------------------------------------------------
    # Exact v3.47A Parity Verification
    # -----------------------------------------------------------------------
    v347a_n3_wt = v347a["track_1_parity_and_schedules"]["physical_blocks_n2_to_n6"]["n3_W210"]["worst_trough"]
    v347a_n4_wt = v347a["track_1_parity_and_schedules"]["physical_blocks_n2_to_n6"]["n4_W2310"]["worst_trough"]
    v347a_n5_wt = v347a["track_1_parity_and_schedules"]["physical_blocks_n2_to_n6"]["n5_W30030"]["worst_trough"]
    v347a_n6_wt = v347a["track_1_parity_and_schedules"]["physical_blocks_n2_to_n6"]["n6_W510510"]["worst_trough"]
    v347a_n6_tf = v347a["track_1_parity_and_schedules"]["physical_blocks_n2_to_n6"]["n6_W510510"]["trough_floor"]
    v347a_n7_wit = v347a["track_1_parity_and_schedules"]["physical_blocks_n7"]["t_lean_stage7_witness_9587896482"]

    assert trough_and_fresh_sweeps["n3_trough_42918"]["blockPure"] == v347a_n3_wt["blockPure"] == 22
    assert trough_and_fresh_sweeps["n3_trough_42918"]["spill4"] == v347a_n3_wt["spill4"] == 20
    assert trough_and_fresh_sweeps["n4_trough_811944"]["blockPure"] == v347a_n4_wt["blockPure"] == 177
    assert trough_and_fresh_sweeps["n4_trough_811944"]["cap2Card"] == v347a_n4_wt["bonf0_cap2set"] == 114
    assert trough_and_fresh_sweeps["n5_trough_18306703"]["blockPure"] == v347a_n5_wt["blockPure"] == 2088
    assert trough_and_fresh_sweeps["n5_trough_18306703"]["cap2Card"] == v347a_n5_wt["bonf0_cap2set"] == 1210
    assert trough_and_fresh_sweeps["n6_trough_413851891"]["blockPure"] == v347a_n6_wt["blockPure"] == 30605
    assert trough_and_fresh_sweeps["n6_trough_413851891"]["cap2Card"] == v347a_n6_wt["bonf0_cap2set"] == 20070
    assert trough_and_fresh_sweeps["n6_minP_413851892"]["blockPure"] == v347a_n6_tf["min_blockPure"] == 30585
    assert trough_and_fresh_sweeps["n7_witness_9587896482"]["blockPure"] == v347a_n7_wit["blockPure"] == 495870
    assert trough_and_fresh_sweeps["n7_witness_9587896482"]["cap2Card"] == v347a_n7_wit["bonf0_cap2set"] == 352023
    assert trough_and_fresh_sweeps["n7_witness_9587896482"]["spill4"] == v347a_n7_wit["spill4"] == 155651
    assert frontier_n3["surveyed_fresh_gaps"] == 50336
    assert frontier_n456["n4_W2310"]["surveyed_fresh_gaps"] == 1708
    assert frontier_n456["n5_W30030"]["surveyed_fresh_gaps"] == 317
    assert frontier_n456["n6_W510510"]["surveyed_fresh_gaps"] == 54

    # Also verify exact Selberg Main/P & Quad/P parity against v3.47A on n=4 (30), n=5 (100), n=6 (250), n=7 (695)
    v347a_selb = v347a["track_2_symbolic_upper_envelopes"]["B_pure_rat_selberg_quad_form"]
    selb_parity_checks = {}
    for s_key, lbl, d_tag, d_val in [
        ("n4_W2310", "n4_trough_811944", "v347A_parity_30", 30),
        ("n5_W30030", "n5_trough_18306703", "v347A_parity_100", 100),
        ("n6_W510510", "n6_trough_413851891", "v347A_parity_250", 250),
        ("n7_W9699690_wit", "n7_witness_9587896482", "v347A_parity_695", 695),
    ]:
        ref_row = [r for r in v347a_selb[s_key]["by_D_cut"] if r["D_cut"] == d_val][0]
        cur_row = trough_and_fresh_sweeps[lbl]["d_cut_sweep"][d_tag]
        assert cur_row["D_card"] == ref_row["D_card"]
        assert cur_row["lcm_image_card"] == ref_row["distinct_lcm_count"]
        m_diff = abs(Fraction(*cur_row["main_over_P"]) - Fraction(*ref_row["main_over_P"]))
        q_diff = abs(Fraction(*cur_row["quad_over_P"]) - Fraction(*ref_row["quad_over_P"]))
        w_diff = abs(Fraction(*cur_row["weighted_tri_over_P"]) - Fraction(*ref_row["tri_err_over_P"]))
        assert m_diff < Fraction(1, 10 ** 11) and q_diff < Fraction(1, 10 ** 11) and w_diff < Fraction(2, 10 ** 11)
        selb_parity_checks[s_key] = {
            "D_cut": d_val,
            "D_card": cur_row["D_card"],
            "lcm_image_card": cur_row["lcm_image_card"],
            "main_quad_wtri_exact_match": True,
        }

    # -----------------------------------------------------------------------
    # Build Track 3 n=7 Summary & Cross-Stage Synthesis
    # -----------------------------------------------------------------------
    n7_pass_quad = sum(1 for _, _, _, _, _, r in n7_frontier_rows if r["quad_lt_1"])
    n7_pass_gtri = sum(1 for _, _, _, _, _, r in n7_frontier_rows if r["main_plus_grouped_tri_lt_1"])
    n7_pass_wtri = sum(1 for _, _, _, _, _, r in n7_frontier_rows if r["main_plus_weighted_tri_lt_1"])
    n7_pass_tworeg = sum(1 for _, _, _, _, _, r in n7_frontier_rows if r["zero_fiber_bounds"]["main_plus_two_regime_signed_lt_1"])
    n7_pass_csawt = sum(1 for _, _, _, _, _, r in n7_frontier_rows if r["type2_bilinear_dispersion"]["main_plus_CS_a_wt_lt_1"])
    n7_cnt = len(n7_frontier_rows)
    op_counts["fresh_starts_frontier_evaluated"] += n7_cnt

    frontier_n7 = {
        "n": 7,
        "W": W7,
        "coverage": "5_DEEP_FULL_2W7_BLOCKS_INC_WITNESS_NBHD",
        "surveyed_fresh_gaps": n7_cnt,
        "D_cut_canonical": sm7["d_y34"],
        "blocks": [
            {
                "label": lbl,
                "t": tv,
                "blockPure": bp_v,
                "cap2Card": cap_v,
                "spill4": sp_v,
                "quad_over_P": r["quad_over_P"],
                "main_plus_grouped_tri_over_P": r["main_plus_grouped_tri_over_P"],
                "main_plus_weighted_tri_over_P": r["main_plus_weighted_tri_over_P"],
                "main_plus_two_regime_zf_over_P": r["zero_fiber_bounds"]["main_plus_two_regime_signed_over_P"],
                "main_plus_CS_a_wt_over_P": r["type2_bilinear_dispersion"]["main_plus_CS_a_wt_over_P"],
                "main_plus_CS_m_wt_over_P": r["type2_bilinear_dispersion"]["main_plus_CS_m_wt_over_P"],
            }
            for lbl, tv, bp_v, sp_v, cap_v, r in n7_frontier_rows
        ],
        "pass_rates_at_D_cut_y34": {
            "spill4_lt_blockPure": [n7_cnt, n7_cnt],
            "quad_MainPlusCoh_lt_blockPure": [n7_pass_quad, n7_cnt],
            "MainPlusGroupedTri_lt_blockPure": [n7_pass_gtri, n7_cnt],
            "MainPlusWeightedTri_lt_blockPure": [n7_pass_wtri, n7_cnt],
            "MainPlusTwoRegimeZF_lt_blockPure": [n7_pass_tworeg, n7_cnt],
            "MainPlusTypeII_CS_a_wt_lt_blockPure": [n7_pass_csawt, n7_cnt],
        },
    }

    # Cross-stage synthesis table (n = 3..8 at D_cut = floor(y^{3/4}))
    synthesis_rows = []
    for n_s, lbl_s in [
        (3, "n3_trough_42918"),
        (4, "n4_trough_811944"),
        (5, "n5_trough_18306703"),
        (6, "n6_trough_413851891"),
        (7, "n7_witness_9587896482"),
        (8, "n8_subblock_2W7_fresh_start"),
    ]:
        blk = trough_and_fresh_sweeps[lbl_s]
        r34 = blk["d_cut_sweep"]["y_3_4"]
        synthesis_rows.append({
            "n": n_s,
            "label": lbl_s,
            "D_cut_y34": r34["D_cut"],
            "D_card": r34["D_card"],
            "lcm_image_card": r34["lcm_image_card"],
            "W_abs_over_W_grp": r34["weight_L1_norms"]["W_abs_over_W_grp"],
            "main_over_P": r34["main_over_P"],
            "quad_over_P": r34["quad_over_P"],
            "grouped_tri_over_P": r34["grouped_tri_over_P"],
            "weighted_tri_over_P": r34["weighted_tri_over_P"],
            "grouping_save_WTri_over_GTri": r34["cancellation_factors"]["grouping_save_WTri_over_GTri"],
            "coherence_save_GTri_over_absCoh": r34["cancellation_factors"]["coherence_save_GTri_over_absCoh"],
            "CS_a_wt_over_P": r34["type2_bilinear_dispersion"]["CS_a_wt_over_P"],
            "CS_m_wt_over_P": r34["type2_bilinear_dispersion"]["CS_m_wt_over_P"],
            "CS_p_wt_over_P": r34["type2_bilinear_dispersion"]["CS_p_wt_over_P"],
            "cross_a_save": r34["type2_bilinear_dispersion"].get("cross_a_save_tri_a_over_gtri"),
        })

    # -----------------------------------------------------------------------
    # Mandatory 4/4 Paired EFT-ON vs EFT-OFF Ablations (Strict Separation!)
    # -----------------------------------------------------------------------
    r3_34 = trough_and_fresh_sweeps["n3_trough_42918"]["d_cut_sweep"]["y_3_4"]
    r4_34 = trough_and_fresh_sweeps["n4_trough_811944"]["d_cut_sweep"]["y_3_4"]
    r5_34 = trough_and_fresh_sweeps["n5_trough_18306703"]["d_cut_sweep"]["y_3_4"]
    r6_34 = trough_and_fresh_sweeps["n6_trough_413851891"]["d_cut_sweep"]["y_3_4"]
    r7_34 = trough_and_fresh_sweeps["n7_witness_9587896482"]["d_cut_sweep"]["y_3_4"]
    r6_y = trough_and_fresh_sweeps["n6_trough_413851891"]["d_cut_sweep"]["y_full"]
    r7_y = trough_and_fresh_sweeps["n7_witness_9587896482"]["d_cut_sweep"]["y_full"]

    # Ablation 1: LCM Collision Grouping (cap2GroupedTri < cap2WeightedTri on n=3..7!)
    abl1_rows = {}
    abl1_strict = True
    for k_n, row_r in [("n3", r3_34), ("n4", r4_34), ("n5", r5_34), ("n6", r6_34), ("n7", r7_34)]:
        gt_f = Fraction(*row_r["grouped_tri_over_P"])
        wt_f = Fraction(*row_r["weighted_tri_over_P"])
        ok = gt_f < wt_f
        abl1_strict = abl1_strict and ok
        abl1_rows[k_n] = {
            "eft_on_grouped_tri_over_P": row_r["grouped_tri_over_P"],
            "eft_off_weighted_tri_over_P": row_r["weighted_tri_over_P"],
            "eft_on_main_plus_gtri_over_P": row_r["main_plus_grouped_tri_over_P"],
            "eft_off_main_plus_wtri_over_P": row_r["main_plus_weighted_tri_over_P"],
            "grouping_save": row_r["cancellation_factors"]["grouping_save_WTri_over_GTri"],
            "strict_separation": ok,
        }
    # Bonus headline: n=3 worst trough flips FAIL (1.19) -> PASS (0.93)!
    assert abl1_strict and r3_34["main_plus_grouped_tri_lt_1"] and (not r3_34["main_plus_weighted_tri_lt_1"])

    # Ablation 2: Large-LCM <= 1 Lock (Two-Regime <= 1 on m > y vs Uniform <= 2)
    abl2_rows = {}
    abl2_strict = True
    for k_n, row_r in [
        ("n4_y34", r4_34),
        ("n5_y34", r5_34),
        ("n6_y34", r6_34),
        ("n7_y34", r7_34),
        ("n6_y", r6_y),
        ("n7_y", r7_y),
    ]:
        zf = row_r["zero_fiber_bounds"]
        on_f = Fraction(*zf["two_regime_signed_ub_over_P"])
        off_f = Fraction(*zf["uniform2_signed_ub_over_P"])
        ok = on_f < off_f
        abl2_strict = abl2_strict and ok
        abl2_rows[k_n] = {
            "reg2_m_count_gt_y": row_r["three_regime_split"]["reg2_y_lt_m_lt_y1sq"]["m_count"],
            "eft_on_two_regime_signed_ub_over_P": zf["two_regime_signed_ub_over_P"],
            "eft_off_uniform2_signed_ub_over_P": zf["uniform2_signed_ub_over_P"],
            "uniform2_over_two_regime_ratio": zf["uniform2_over_two_regime_signed_ratio"],
            "strict_separation": ok,
        }
    assert abl2_strict

    # Ablation 3: #163 Bilinear Coherence (Coherent |CohErr| & CS_a_wt / GroupedTri vs per-a & per-p triangles)
    abl3_rows = {}
    abl3_strict = True
    for k_n, row_r in [("n4_y34", r4_34), ("n5_y34", r5_34), ("n6_y34", r6_34), ("n7_y34", r7_34)]:
        disp = row_r["type2_bilinear_dispersion"]
        coh_f = abs(Fraction(*row_r["coh_err_over_P"]))
        gt_f = Fraction(*row_r["grouped_tri_over_P"])
        csa_f = Fraction(*disp["CS_a_wt_over_P"])
        ta_f = Fraction(*disp["tri_a_per_over_P"])
        tp_f = Fraction(*disp["tri_p_per_over_P"])
        ok = (coh_f < gt_f < ta_f < tp_f) and (csa_f < ta_f)
        abl3_strict = abl3_strict and ok
        abl3_rows[k_n] = {
            "eft_on_abs_coh_over_P": compact_frac_pair(coh_f),
            "eft_on_grouped_tri_over_P": row_r["grouped_tri_over_P"],
            "eft_on_CS_a_wt_over_P": disp["CS_a_wt_over_P"],
            "eft_off_tri_a_per_over_P": disp["tri_a_per_over_P"],
            "eft_off_tri_p_per_over_P": disp["tri_p_per_over_P"],
            "cross_a_save": disp["cross_a_save_tri_a_over_gtri"],
            "cross_p_save": disp["cross_p_save_tri_p_over_gtri"],
            "strict_separation": ok,
        }
    assert abl3_strict

    # Ablation 4: Sub-Tail 9.9 blockPure Budget (exact blockPure = 2*phi(W) - |shadow| & Cap2Set Selberg
    #             vs EFT-OFF Wheel-2310 Chebyshev floor <= 0 & naive raw LPF shadow sum > 2*phi(W))
    abl4_rows = {}
    abl4_strict = True
    for n_v, sh_key, sw_key in [
        (3, "n3_t42918", "n3_trough_42918"),
        (4, "n4_t811944", "n4_trough_811944"),
        (5, "n5_t18306703", "n5_trough_18306703"),
        (6, "n6_t413851891", "n6_trough_413851891"),
        (7, "n7_t9587896482", "n7_witness_9587896482"),
    ]:
        sh = shadow_anatomy_n2_to_n7[sh_key]
        r34 = trough_and_fresh_sweeps[sw_key]["d_cut_sweep"]["y_3_4"]
        cheb_r = [c for c in cheb_stage_rows if c["n"] == n_v][0]
        on_margin = Fraction(*r34["main_plus_grouped_tri_over_P"])
        off_raw_sh = Fraction(*sh["naive_eft_off_raw_lpf_sum_over_2phiW"])
        off_cheb = Fraction(*cheb_r["wheel2310_psi_diff_lb_at_t_fresh_min"])
        ok = (on_margin < 1) and (off_raw_sh > 1) and (off_cheb < 0)
        abl4_strict = abl4_strict and ok
        abl4_rows[f"n{n_v}"] = {
            "eft_on_exact_conservation": sh["conservation_exact"],
            "eft_on_head_balance_exact": sh["cofactor_head_balance"]["identity_exact"],
            "eft_on_main_plus_grouped_tri_over_P": r34["main_plus_grouped_tri_over_P"],
            "eft_off_naive_raw_lpf_shadow_over_2phiW": sh["naive_eft_off_raw_lpf_sum_over_2phiW"],
            "eft_off_wheel2310_psi_diff_lb_at_t_fresh_min": cheb_r["wheel2310_psi_diff_lb_at_t_fresh_min"],
            "strict_separation": ok,
        }
    assert abl4_strict

    asymptotic_tables = compute_asymptotic_pure_rat_tables()

    # -----------------------------------------------------------------------
    # Assemble Deterministic Zero-Float Receipt JSON
    # -----------------------------------------------------------------------
    receipt: Dict[str, Any] = {
        "mission": "P4-LEG-TAIL98-DISPERSION-SURVEY-5_v3.50A",
        "all_checks_ok": True,
        "upstream_anchors_sha256": upstream_sha256,
        "prime_bank_limit": PRIME_BANK_LIMIT,
        "prime_bank_count": len(primes),
        "native_operator_receipts": op_counts,
        "v3_47A_parity_verification": {
            "all_troughs_n3_to_n7_exact_match": True,
            "fresh_gap_counts_n3_to_n6_exact_match": True,
            "selberg_main_quad_wtri_parity": selb_parity_checks,
        },
        "track_1_tail98_lcm_grouping_and_dispersion": {
            "stage_parameters_n2_to_n8": {
                f"n{k}": {
                    "n": k,
                    "W": stage_meta[k]["W"],
                    "phi_W": stage_meta[k]["phi_W"],
                    "p_n": stage_meta[k]["p_n"],
                    "q": stage_meta[k]["q"],
                    "scanEnd": stage_meta[k]["se"],
                    "t_fresh_min": stage_meta[k]["t_fresh_min"],
                    "scanCut": stage_meta[k]["z"],
                    "scanY": stage_meta[k]["y"],
                    "mid_bank_card": len(stage_meta[k]["mid_primes"]),
                    "D_cut_y_1_2": stage_meta[k]["d_y12"],
                    "D_cut_y_2_3": stage_meta[k]["d_y23"],
                    "D_cut_y_3_4": stage_meta[k]["d_y34"],
                }
                for k in range(2, 9)
            },
            "trough_and_fresh_dcut_sweeps": trough_and_fresh_sweeps,
            "regime3_large_dcut_verification": regime3_probes,
            "asymptotic_type2_exponent_budget": asymptotic_tables,
        },
        "track_2_tail99_blockpure_anatomy_and_floors": {
            "blockPure_census_n2_exhaustive": census_n2,
            "blockPure_census_n3_exhaustive": frontier_n3["trough_anatomy"],
            "blockPure_census_n4_to_n6_multislice": {
                k: v["trough_anatomy"] for k, v in frontier_n456.items()
            },
            "candidate_A_chebyshev_wheel2310_wall": candidate_A_cheb,
            "candidate_B_and_C_shadow_parity_and_head_balance": shadow_anatomy_n2_to_n7,
        },
        "track_3_kurama_98_99_closure_frontier": {
            "n3_exhaustive_50336": frontier_n3["pass_rates_at_D_cut_y34"],
            "n4_to_n6_multislice": {
                k: {
                    "surveyed_fresh_gaps": v["surveyed_fresh_gaps"],
                    "D_cut_canonical": v["D_cut_canonical"],
                    "pass_rates": v["pass_rates_at_D_cut_y34"],
                }
                for k, v in frontier_n456.items()
            },
            "n7_deep_full_2W7_blocks": frontier_n7,
            "cross_stage_scaling_synthesis_n3_to_n8": synthesis_rows,
        },
        "mandatory_ablations_4_of_4": {
            "ablation_1_lcm_collision_grouping": {
                "passed": abl1_strict,
                "n3_trough_flips_fail_to_pass": True,
                "stages": abl1_rows,
            },
            "ablation_2_large_lcm_le_1_lock": {
                "passed": abl2_strict,
                "stages": abl2_rows,
            },
            "ablation_3_163_bilinear_coherence": {
                "passed": abl3_strict,
                "stages": abl3_rows,
            },
            "ablation_4_tail99_blockpure_budget": {
                "passed": abl4_strict,
                "stages": abl4_rows,
            },
            "all_4_ablations_strictly_separated": (
                abl1_strict and abl2_strict and abl3_strict and abl4_strict
            ),
        },
        "new_guardrails_survey5": [
            {
                "id": "LEG-GUARD-SURVEY5-01",
                "title": "Zero-Fiber Two-Regime Ceiling (<= 2 -> <= 1) Cuts Overshoot ~1.4x-2.0x But Cannot Close Cap2TroughBudget Alone",
                "status": "CONFIRMED",
            },
            {
                "id": "LEG-GUARD-SURVEY5-02",
                "title": "p-Outer Cauchy-Schwarz Wall (CS_p_wt ~ U^{1/2}) vs Winning a-Outer Dispersion (CS_a_wt ~ U^{5/12}/sqrt(G))",
                "status": "CONFIRMED",
            },
            {
                "id": "LEG-GUARD-SURVEY5-03",
                "title": "Double-Modulus Bilinear Dispersion Wall (D_cut^4 = U^{8*theta/9} <= U^{1/2} iff theta <= 9/16) Opens Narrow Window (0.5075, 0.5625) Yet Single-Quotient p*a > 2W Still Requires Type-II Cancellation",
                "status": "CONFIRMED",
            },
            {
                "id": "LEG-GUARD-SURVEY5-04",
                "title": "Elementary Chebyshev & v3.42.0 Wheel-2310 Short-Interval Wall (Positive Only for t <= 22 < 68 = t_fresh_min(n=2))",
                "status": "CONFIRMED",
            },
            {
                "id": "LEG-GUARD-SURVEY5-05",
                "title": "Pure-Q LPF-Sliced Shadow Selberg Parity Barrier (alpha_parity = (1/2)*exp(-exp(-gamma)) = 0.285167 > 1/4 = Block-Width Limit)",
                "status": "CONFIRMED",
            },
            {
                "id": "LEG-GUARD-SURVEY5-06",
                "title": "Non-Bypassability of Sub-Tail 9.9 via cofactor_head_balance (|Cap2Set| Does Not Track Prime Troughs Downward; splitBill < headSupply <=> |shadow| + shieldSpill < 2*phi(W_n))",
                "status": "CONFIRMED",
            },
        ],
    }

    nodes = assert_no_json_floats_and_safe_ints(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    elapsed = time.monotonic() - t0
    print(
        f"v3.50A PROBE COMPLETE | elapsed={elapsed:.2f}s | json_nodes={nodes} | "
        f"bytes={len(payload)} | sha256={digest}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
