#!/usr/bin/env python3
"""
Tachikoma Mission P3-GB-BILINEAR-DISPERSION-SURVEY-5 (v3.52A):
  Goldbach Front-Burner Survey 5 -- Global Single-2D Signed Lambda2(D, m)
  LCM-Collision Grouping & Zero-Sqrt Type-II Bilinear Dispersion
  Cross-Pollination Survey (extending v3.48A with v3.50.0 & v3.51.0).

Four coordinated tracks (100% pure int / Fraction exact arithmetic, ZERO floats):
  Track 1: Exact v3.50.0 signed LCM-collision grouping Lambda2(D, m) on
           PairCand_{P, W_5}(E) (kappa=2, f_{2P}(p) = (p-1)^2/(2p-3)) and
           P_{q, W_5}(E) (O1, kappa=1, f_1(p) = p-1) across all 72 targets
           (60 past 223,093,290) at D_cut in {p0^0.5, p0^0.65, p0^0.75} plus
           D_cut = floor(p0^0.85) on the 13 highlight stress targets.
           Verifies 72/72 bit-for-bit parity with receipt_v3_48A.json, exact
           Lambda2(D, 1) == 1, exact prime collision credit 2*w_p^2, exact
           main-term & CohErr_glob conservation, and GroupedTri_glob vs TriErr_glob.
  Track 2: Exact v3.51.0 zero-sqrt Type-II bilinear dispersion across ALL THREE
           natural EFT outer decompositions:
           (2.1) m-outer (m in M(D) \\ {1}): pure-Q weights alpha(m) in
                 {1, 1/f_{2P}(m), f_{2P}(m)} plus v3.51.0 Lambda2^2/f_{2P},
                 exact err_glob(m)^2 = Diag_m + OffDiag_m cross-q cancellation.
           (2.2) q-outer (q in Q_active): unweighted, q-weighted, and
                 (q*tot_q)-mass-weighted CS, exact sliceErr_q^2 = Diag_q + OffDiag_q
                 cross-modulus cancellation, & cross-q sqrt(|Q|) audit.
           (2.3) x-outer (x1 in P_{W_5}^{act}, exact Goldbach analogue of
                 Legendre Cap2ASlice): unweighted & N_{x1}-weighted CS,
                 Diag_x_wt + OffDiag_x_wt, PLUS exact orthogonal conditional-x1
                 decomposition E_raw = E_raw^{cond} + E_raw^{bias} on all 13
                 highlight targets across p0^0.5, p0^0.65, p0^0.75, p0^0.85.
           (2.4) Exact zero-sqrt pure-Q signed_cross_room test
                 (M < P_room and A * OffDiag_wt < (P_room - M)^2 - A * Diag_wt).
  Track 3: Quantitative anatomy of GB-GUARD-SURVEY4-06's three exact remaining
           analytic obligations:
           (3.1) |err_glob(M)| * sqrt(f_{2P}(M)) / E^{11/12} & cross-q variance
                 factor rho_var(M) = err_glob(M)^2 / Diag_m(M) across modulus
                 regimes up to M <= D_cut^2 (p0^0.75, p0^0.85) + pure-integer
                 10^15-precision asymptotic sweet-spot analysis.
           (3.2) BDH second moment 2*M_{P,W5}(1)/(|P_{W5}|^2 H(Q)): exact
                 gap-stride (6|k vs 6 nmid k, D/T/S bands) & exact BDH variance
                 vs diagonal-deletion Fano identity explaining < 0.96 everywhere.
           (3.3) Extremis supply floor s/sqrt(E), s/(E^{2/3}/(ln E)^2), compiled
                 zero-sieve (O1) + Grouped Single-2D (O2), & exact pure-integer
                 crossover scale E_* clearing < 1 even on adversarial coprime-97#.
  Track 4: 4/4 mandatory paired EFT-ON vs EFT-OFF ablations.

Strict Isolation, NFF-LAW-2c & 0xFF Hygiene:
  - Pure Python stdlib ONLY; native #016 bPulse + #171 extendBankLead.
  - Zero math.gcd / Euclidean loops / 3-arg pow / var-step slices / CSV.
  - Zero JSON floats; all rationals as exact [num, den] pairs (< 4300 digits).
  - 100% deterministic output (byte-identical SHA-256 across 2x replays).
"""
from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction
import hashlib
import json
from math import comb, isqrt
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Tuple

sys.set_int_max_str_digits(0)

LAB_DIR = Path(__file__).resolve().parent
REPO_EFT = LAB_DIR.parent.parent
RECEIPT_PATH = LAB_DIR / "receipt_v3_52A.json"
V348A_RECEIPT_PATH = (
    REPO_EFT / "research/v3_48A_Goldbach_BilinearO2_Survey4_Lab/receipt_v3_48A.json"
)

LEAN_ANCHOR_PATHS = {
    "PureRatSelbergQuadFormMajorant.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/PureRatSelbergQuadFormMajorant.lean"
    ),
    "ZeroSieveAsymptoticO1Closure.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/ZeroSieveAsymptoticO1Closure.lean"
    ),
    "GreedyConservationDualLP.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/GreedyConservationDualLP.lean"
    ),
    "LcmCollisionGroupingAndLambda2Weights.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98LargeLcmAndBlockPure/LcmCollisionGroupingAndLambda2Weights.lean"
    ),
    "Cap2ASlicePartitionAndPureRatCS.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98ASliceDispersion/Cap2ASlicePartitionAndPureRatCS.lean"
    ),
    "TypeIIDiagOffDiagAndKuramaASliceCapstone.lean": (
        REPO_EFT / "Goldbach/Research/LegendreTail98ASliceDispersion/TypeIIDiagOffDiagAndKuramaASliceCapstone.lean"
    ),
}

MUR_CLASS = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}

HIGHLIGHT_TARGETS = (
    1_000_022,
    250_002_060,
    250_297_508,
    250_000_094,
    268_435_456,
    493_896_118,
    500_000_024,
    536_870_912,
    1_000_000_002,
    1_000_000_094,
    1_000_089_090,
    1_015_530_248,
    1_073_741_824,
)

OPS: Dict[str, int] = {}


def tick(name: str, count: int = 1) -> None:
    OPS[name] = OPS.get(name, 0) + count


# ---------------------------------------------------------------------------
# Pure-Integer / Pure-Q Exact Helpers (ZERO Floats Anywhere)
# ---------------------------------------------------------------------------

def q_pair(fr: Fraction, rounding: str = "ceil", max_bits: int = 512) -> List[int]:
    """
    Canonical reduced [num, den] exact rational pair (den > 0).
    Emits exact Fraction whenever num and den fit within max_bits (<= 155 digits,
    well below Python's 4300-digit stdlib json.loads limit); otherwise emits a
    sound directional 10^12 rational bracket.
    """
    f = Fraction(fr)
    if f.numerator.bit_length() <= max_bits and f.denominator.bit_length() <= max_bits:
        return [int(f.numerator), int(f.denominator)]
    scale = 10 ** 12
    num_s = f.numerator * scale
    if rounding == "floor":
        q_val = num_s // f.denominator
    else:
        q_val = -((-num_s) // f.denominator)
    red = Fraction(q_val, scale)
    return [int(red.numerator), int(red.denominator)]


def q_pair_lo(fr: Fraction) -> List[int]:
    return q_pair(fr, rounding="floor")


def q_int_pair(num: int, den: int = 1) -> List[int]:
    return q_pair(Fraction(num, den), rounding="ceil")


def to_frac(pair: List[int]) -> Fraction:
    return Fraction(pair[0], pair[1])


def frac_sha(fr: Fraction) -> str:
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def frac_dec_str(fr: Fraction, digits: int = 6) -> str:
    f = Fraction(fr)
    sign = "-" if f.numerator < 0 else ""
    scale = 10 ** digits
    whole = (abs(f.numerator) * scale) // f.denominator
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def rat_sqrt_ub(fr: Fraction, scale: int = 10 ** 12) -> Fraction:
    """Sound pure-Q upper bound B >= sqrt(fr) with B^2 >= fr and B - sqrt(fr) < 1/scale."""
    f = Fraction(fr)
    assert f >= 0, f"Negative input to rat_sqrt_ub: {f}"
    if f == 0:
        return Fraction(0, 1)
    num_s = f.numerator * scale * scale
    r = isqrt(num_s // f.denominator)
    while r * r * f.denominator < num_s:
        r += 1
    out = Fraction(r, scale)
    assert out * out >= f
    return out


def rat_sqrt_lb(fr: Fraction, scale: int = 10 ** 12) -> Fraction:
    """Sound pure-Q lower bound L <= sqrt(fr) with L^2 <= fr."""
    f = Fraction(fr)
    assert f >= 0, f"Negative input to rat_sqrt_lb: {f}"
    if f == 0:
        return Fraction(0, 1)
    num_s = f.numerator * scale * scale
    r = isqrt(num_s // f.denominator)
    while (r + 1) * (r + 1) * f.denominator <= num_s:
        r += 1
    while r * r * f.denominator > num_s:
        r -= 1
    out = Fraction(r, scale)
    assert out * out <= f
    return out


def assert_no_json_floats(obj: Any, path: str = "$") -> int:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden JSON float at {path}: {obj!r}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        if abs(obj).bit_length() > 12_000:
            raise AssertionError(f"Oversized JSON integer (>3600 digits) at {path}")
    nodes = 1
    if isinstance(obj, dict):
        for k, v in obj.items():
            nodes += assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            nodes += assert_no_json_floats(v, f"{path}[{idx}]")
    return nodes


def ceil_div_exact(a: int, b: int) -> int:
    if b <= 0:
        return 0
    return (a + b - 1) // b


def icbrt_exact(n: int) -> int:
    if n <= 0:
        return 0
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def floor_pow_rat(n: int, num_e: int, den_e: int) -> int:
    if n <= 0:
        return 0
    if num_e == den_e:
        return n
    if num_e == 1 and den_e == 2:
        return isqrt(n)
    rhs = n ** num_e
    lo = 0
    hi = 1 << ((rhs.bit_length() + den_e - 1) // den_e + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** den_e) <= rhs:
            lo = mid
        else:
            hi = mid
    return lo


def sum_fracs_balanced(fs: List[Fraction]) -> Fraction:
    if not fs:
        return Fraction(0, 1)

    def rec(lo: int, hi: int) -> Fraction:
        if hi - lo == 1:
            return fs[lo]
        mid = (lo + hi) >> 1
        return rec(lo, mid) + rec(mid, hi)

    return rec(0, len(fs))


def sum_pairs_balanced(pairs: List[Tuple[int, int]]) -> Fraction:
    if not pairs:
        return Fraction(0, 1)

    def rec(lo: int, hi: int) -> Tuple[int, int]:
        if hi - lo == 1:
            return pairs[lo]
        mid = (lo + hi) >> 1
        n1, d1 = rec(lo, mid)
        n2, d2 = rec(mid, hi)
        return (n1 * d2 + n2 * d1, d1 * d2)

    num, den = rec(0, len(pairs))
    return Fraction(num, den)


def frac_group_stats(vals: List[Any]) -> Dict[str, Any]:
    clean = [v for v in vals if v is not None]
    if not clean:
        return {"count": 0, "min": None, "max": None, "mean": None}
    vmin = min(clean)
    vmax = max(clean)
    scale = 10 ** 9
    sc_sum = 0
    for v in clean:
        av = (abs(v.numerator) * scale) // v.denominator
        sc_sum += av if v.numerator >= 0 else -av
    mean_fr = Fraction(sc_sum, len(clean) * scale)
    return {
        "count": len(clean),
        "min": q_pair_lo(vmin),
        "max": q_pair(vmax),
        "mean": q_pair(mean_fr),
        "min_dec": frac_dec_str(vmin, 6),
        "max_dec": frac_dec_str(vmax, 6),
        "mean_dec": frac_dec_str(mean_fr, 6),
    }


def bank_lcm_list(nums: List[int], bank: List[int]) -> int:
    """Exact LCM of positive integers using deterministic prime bank (zero gcd calls)."""
    max_exp: Dict[int, int] = {}
    for x in nums:
        if x <= 1:
            continue
        rem = x
        for p in bank:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                if e > max_exp.get(p, 0):
                    max_exp[p] = e
        if rem > 1:
            if 1 > max_exp.get(rem, 0):
                max_exp[rem] = 1
    res = 1
    for p, e in max_exp.items():
        res *= p ** e
    return res


def high_prec_ln_rat_scaled(num: int, den: int, scale: int = 10 ** 15) -> int:
    """Pure-integer scaled ln(num/den) via atanh series (zero floats)."""
    assert num > 0 and den > 0

    def ln_near_one(u_n: int, u_d: int) -> int:
        tn = u_n - u_d
        td = u_n + u_d
        t2n = tn * tn
        t2d = td * td
        guard = 10 ** 6
        cur = (2 * scale * guard * tn) // td
        total = 0
        k = 1
        while cur != 0:
            total += cur // k
            cur = (cur * t2n) // t2d
            k += 2
        return (total + (guard // 2 if total >= 0 else -(guard // 2))) // guard

    fr = Fraction(num, den)
    k = fr.numerator.bit_length() - fr.denominator.bit_length()
    m = Fraction(fr.numerator, fr.denominator << k) if k >= 0 else Fraction(fr.numerator << (-k), fr.denominator)
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    return k * ln_near_one(2, 1) + ln_near_one(m.numerator, m.denominator)


def high_prec_exp_scaled(x_scaled: int, scale: int = 10 ** 15) -> int:
    """Pure-integer scaled exp(x_scaled / scale) via Taylor series (zero floats)."""
    guard = 10 ** 6
    term = scale * guard
    total = term
    k = 1
    while term != 0:
        term = (term * x_scaled) // (k * scale)
        total += term
        k += 1
    return (total + guard // 2) // guard


def high_prec_euler_const_scaled(scale: int = 10 ** 15) -> int:
    """Pure-integer Euler-Mascheroni constant via Euler-Maclaurin at N = 2000."""
    N = 2000
    guard = 10 ** 6
    S = scale * guard
    h_n = 0
    for j in range(1, N + 1):
        h_n += S // j
    ln_n = high_prec_ln_rat_scaled(N, 1, S)
    corr = (
        -(S // (2 * N))
        + (S // (12 * N * N))
        - (S // (120 * (N ** 4)))
        + (S // (252 * (N ** 6)))
    )
    val = h_n - ln_n + corr
    return (val + guard // 2) // guard


# ---------------------------------------------------------------------------
# Native EFT Deterministic Prime Bank (#016 bPulse + #171 extendBankLead)
# ---------------------------------------------------------------------------

def b_pulse(q: int, p: int, d: int) -> int:
    """Exact #016 PrimePulseGeneratorSource.bPulse q p d = (p+d)//q - (p+d-1)//q."""
    return (p + d) // q - (p + d - 1) // q


def build_eft_prime_bank(limit: int) -> List[int]:
    """
    Deterministic prime bank strictly via:
      1. #016 bPulse bootstrap on [2 .. 200],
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
    tick("bPulse_evaluations_016", bp_evals)

    if limit <= seed_m:
        tick("extendBankLead_primes_171", len(bank))
        return bank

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

    tick("extendBankLead_primes_171", len(bank))
    tick("extendBankLead_wave_marks_171", marks_total)
    return bank


def next_prime_gt(c: int, bank: List[int]) -> int:
    idx = bisect_right(bank, c)
    if idx >= len(bank):
        raise ValueError(f"Prime bank exhausted for c={c}")
    return bank[idx]


# ---------------------------------------------------------------------------
# Compiled Lean Rung / Pronic & Target Suite (Exact 72-Target v3.48A Parity)
# ---------------------------------------------------------------------------

def build_factorial_primorial_marks(limit: int, bank: List[int]) -> Tuple[List[int], List[int]]:
    facs = [1]
    f, k = 1, 1
    while f * (k + 1) <= limit:
        k += 1
        f *= k
        facs.append(f)

    prims = [1]
    pr = 1
    for p in bank:
        if pr * p <= limit:
            pr *= p
            prims.append(pr)
        else:
            break
    return facs, prims


def pronic_anchor_denom(q: int, facs: List[int], prims: List[int]) -> int:
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    pronic_val = pf * (pf + 1)
    fi = bisect_right(facs, q) - 1
    pi = bisect_right(prims, q) - 1
    return max(facs[fi], prims[pi], pronic_val)


def exact_harmonic_and_pronic(Q: List[int], facs: List[int], prims: List[int]) -> Tuple[Fraction, Fraction]:
    tick("pronic_harmonic_evals")
    h_exact = sum_pairs_balanced([(1, q) for q in Q])
    h_pronic = sum_pairs_balanced([(1, pronic_anchor_denom(q, facs, prims)) for q in Q])
    assert h_exact <= h_pronic
    return h_exact, h_pronic


def build_target_suite(bank: List[int]) -> Tuple[List[int], Dict[str, List[int]]]:
    small = [p for p in bank if 5 <= p <= 47]

    def hard_evens_at(base: int) -> List[int]:
        out = []
        for r in (0, 2, 4, 6, 8, 10):
            ev = base + ((r - base % 12) % 12)
            while any(ev % p == 0 for p in small):
                ev += 12
            out.append(ev)
        return out

    hard_1e6_all = hard_evens_at(10 ** 6)
    hard_1e7_all = hard_evens_at(10 ** 7)
    hard_1e8_all = hard_evens_at(10 ** 8)
    overlap12_mid = (
        [hard_1e6_all[0], hard_1e6_all[3], hard_1e6_all[1], hard_1e6_all[2]]
        + [hard_1e7_all[0], hard_1e7_all[3], hard_1e7_all[1], hard_1e7_all[2]]
        + [hard_1e8_all[0], hard_1e8_all[3], hard_1e8_all[1], hard_1e8_all[2]]
    )

    hard_250m = hard_evens_at(250_000_000)
    hard_500m = hard_evens_at(500_000_000)
    hard_1b = hard_evens_at(1_000_000_000)
    consec12_250m = [250_000_000 + 2 * i for i in range(12)]
    consec12_1b = [1_000_000_000 + 2 * i for i in range(12)]

    high_v335a = []
    seen_hi = set()
    for ev in hard_250m + consec12_250m + hard_500m + hard_1b + consec12_1b:
        if ev not in seen_hi:
            seen_hi.add(ev)
            high_v335a.append(ev)
    overlap48 = overlap12_mid + high_v335a

    adv_primorials = [250_002_060, 500_029_530, 1_000_089_090]
    adv_d_stress = [250_013_558, 500_001_138, 250_297_508, 493_896_118, 1_015_530_248]
    adv_dense_d = adv_primorials + adv_d_stress
    adv_pow2 = [2 ** 28, 2 ** 29, 2 ** 30]
    adv_coprime97 = [250_000_094, 250_000_084, 500_000_024, 1_000_000_094, 1_000_000_042]
    adv_min_s = adv_pow2 + adv_coprime97
    adv_contrast_6_12 = [
        500_000_022, 500_000_028, 500_000_048, 500_000_054,
        1_000_000_030, 1_000_000_036, 1_000_000_044, 1_000_000_050,
    ]
    adv24 = adv_dense_d + adv_min_s + adv_contrast_6_12

    unique_e = overlap48 + adv24
    assert len(unique_e) == 72 and len(set(unique_e)) == 72

    past60 = [ev for ev in unique_e if ev > 223_093_290]
    assert len(past60) == 60
    groups = {
        "past_223M_all60": past60,
        "past_223M_A1": [ev for ev in past60 if MUR_CLASS[ev % 12] == "A1"],
        "past_223M_A2A3": [ev for ev in past60 if MUR_CLASS[ev % 12] != "A1"],
        "adv_min_s": adv_min_s,
        "adv_dense_D": adv_dense_d,
        "hard_1e9": hard_1b,
        "highlight_13": list(HIGHLIGHT_TARGETS),
        "all_72": unique_e,
    }
    return unique_e, groups


P_BLOCK_CACHE: Dict[Tuple[int, int], Tuple[List[int], bytearray]] = {}


def get_x_prime_block(c3: int, p0: int, head: List[int]) -> Tuple[List[int], bytearray]:
    p2 = p0 * p0
    key = (c3, p2)
    cached = P_BLOCK_CACHE.get(key)
    if cached is not None:
        return cached
    is_p = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_p[a] = 0
    for p in head:
        st = 7 + ((p - 7 % p) % p)
        for a in range(st, p2, p):
            is_p[a] = 0
    p_list = [x for x in range(7, p2) if is_p[x]]
    P_BLOCK_CACHE[key] = (p_list, is_p)
    tick("prime_carrier_P_builds")
    return p_list, is_p


# ---------------------------------------------------------------------------
# Pure-Q QuadSupport + Exact v3.50.0 Signed Lambda2(D, m) Collision Grouping
# ---------------------------------------------------------------------------

def f1_p(p: int) -> Fraction:
    return Fraction(p - 1, 1)


def g1_p(p: int) -> Fraction:
    return Fraction(p - 2, 1)


def f2p_p(p: int) -> Fraction:
    return Fraction((p - 1) * (p - 1), 2 * p - 3)


def g2p_p(p: int) -> Fraction:
    return Fraction((p - 2) * (p - 2), 2 * p - 3)


def build_quad_support_and_lambda2(
    primes_B: List[int],
    d_cut: int,
    f_prime_fn,
    g_prime_fn,
    bank: List[int],
) -> Dict[str, Any]:
    """
    Exact pure-Q implementation of:
      - PureRatSelbergQuadFormMajorant.lean (QuadSupport, best, totalG, |best| <= 1)
      - LcmCollisionGroupingAndLambda2Weights.lean (M(D), Lambda2(D, m),
        Lambda2_abs(D, m), prime_collision_credit 2 * w_p^2, and
        lambda2_main_conservation sum_{m in M(D)} Lambda2(D, m)/f(m) == 1/totalG).
    Uses prime-indexed bitmasks so lcm(d, e) = mk1 | mk2 requires ZERO gcd calls.
    """
    act_ps = [p for p in primes_B if p <= d_cut]
    f_vals = [f_prime_fn(p) for p in act_ps]
    g_vals = [g_prime_fn(p) for p in act_ps]

    # Each entry: (d, mask, omega, f_d, g_d)
    entries: List[Tuple[int, int, int, Fraction, Fraction]] = [
        (1, 0, 0, Fraction(1, 1), Fraction(1, 1))
    ]
    for i, p in enumerate(act_ps):
        fp = f_vals[i]
        gp = g_vals[i]
        assert fp > 1 and gp > 0
        bit = 1 << i
        new_e = []
        for d, mk, om, fd, gd in entries:
            nd = d * p
            if nd <= d_cut:
                new_e.append((nd, mk | bit, om + 1, fd * fp, gd * gp))
        entries.extend(new_e)
    entries.sort(key=lambda t: t[0])

    inv_g = {d: Fraction(1, 1) / gd for d, _, _, _, gd in entries}
    total_g = sum_fracs_balanced([inv_g[d] for d, _, _, _, _ in entries])
    assert total_g > 0
    inv_total_g = Fraction(1, 1) / total_g

    best_w: Dict[int, Fraction] = {}
    for d, mk, om, fd, _ in entries:
        mu = -1 if (om & 1) else 1
        sub_sum = sum_fracs_balanced(
            [inv_g[m] for m, mmk, _, _, _ in entries if (mmk & mk) == mk]
        )
        wd = Fraction(mu, 1) * (fd * inv_total_g) * sub_sum
        assert -1 <= wd <= 1, f"|best d| > 1 at d={d}: {wd}"
        best_w[d] = wd
    assert best_w[1] == Fraction(1, 1)

    # Exact integer scaling for fast scanWeight evaluation
    dens = sorted({best_w[d].denominator for d, _, _, _, _ in entries})
    l_den = bank_lcm_list(dens, bank)
    w_int = {}
    for d, _, _, _, _ in entries:
        fr = best_w[d]
        assert l_den % fr.denominator == 0
        w_int[d] = fr.numerator * (l_den // fr.denominator)

    # Exact v3.50.0 signed Lambda2(D, m) and ungrouped Lambda2_abs(D, m)
    lam2_int: Dict[int, int] = {}
    lam2_abs_int: Dict[int, int] = {}
    m_val_by_mk: Dict[int, int] = {0: 1}
    m_om_by_mk: Dict[int, int] = {0: 0}
    f_by_mk: Dict[int, Fraction] = {0: Fraction(1, 1)}

    n_ent = len(entries)
    d_list = [(d, mk, w_int[d]) for d, mk, _, _, _ in entries]
    for i in range(n_ent):
        d1, mk1, wi1 = d_list[i]
        # Diagonal (d1, d1)
        p_sq = wi1 * wi1
        lam2_int[mk1] = lam2_int.get(mk1, 0) + p_sq
        lam2_abs_int[mk1] = lam2_abs_int.get(mk1, 0) + p_sq
        for j in range(i + 1, n_ent):
            d2, mk2, wi2 = d_list[j]
            mk = mk1 | mk2
            p2 = 2 * wi1 * wi2
            lam2_int[mk] = lam2_int.get(mk, 0) + p2
            lam2_abs_int[mk] = lam2_abs_int.get(mk, 0) + abs(p2)

    l_sq = l_den * l_den
    lam2: Dict[int, Fraction] = {}
    lam2_abs: Dict[int, Fraction] = {}
    for mk, l_i in lam2_int.items():
        lam2[mk] = Fraction(l_i, l_sq)
        lam2_abs[mk] = Fraction(lam2_abs_int[mk], l_sq)
        if mk not in f_by_mk:
            fm = Fraction(1, 1)
            mv = 1
            om = 0
            tmp = mk
            while tmp:
                lb = tmp & -tmp
                idx_p = lb.bit_length() - 1
                fm *= f_vals[idx_p]
                mv *= act_ps[idx_p]
                om += 1
                tmp ^= lb
            f_by_mk[mk] = fm
            m_val_by_mk[mk] = mv
            m_om_by_mk[mk] = om

    # Verify ALL v3.50.0 algebraic identities!
    assert lam2[0] == Fraction(1, 1), f"Lambda2(D, 1) != 1: {lam2[0]}"
    assert lam2_abs[0] == Fraction(1, 1)

    prime_credit_sum = Fraction(0, 1)
    for i, p in enumerate(act_ps):
        mk_p = 1 << i
        wp = best_w[p]
        assert wp < 0, f"best(p) not negative at p={p}: {wp}"
        expected_lp = 2 * wp + wp * wp
        assert lam2[mk_p] == expected_lp, f"Prime Lambda2 mismatch at p={p}"
        assert lam2[mk_p] <= 0
        credit_p = lam2_abs[mk_p] - abs(lam2[mk_p])
        assert credit_p == 2 * wp * wp, f"Prime credit mismatch at p={p}"
        prime_credit_sum += credit_p

    # Verify exact main-term conservation: sum_{m in M(D)} Lambda2(D, m) / f(m) == 1 / totalG
    # Wait: use exact integer numerator via Fraction balanced sum!
    mk_all = sorted(lam2.keys())
    main_chk = sum_fracs_balanced([lam2[mk] / f_by_mk[mk] for mk in mk_all])
    assert main_chk == inv_total_g, f"Lambda2 main conservation mismatch: {main_chk} != {inv_total_g}"

    sum_abs_lam2 = Fraction(sum(abs(v) for v in lam2_int.values()), l_sq)
    sum_abs_prod = Fraction(sum(lam2_abs_int.values()), l_sq)
    assert sum_abs_lam2 <= sum_abs_prod

    # Precompute non-empty D masks for fast general submask lookup
    d_nonempty_masks = [mk for _, mk, _, _, _ in entries if mk != 0]
    max_omega_d = max(om for _, _, om, _, _ in entries)

    tick("lambda2_support_builds")
    tick("lambda2_prime_credit_verifications", len(act_ps))
    return {
        "d_cut": d_cut,
        "act_ps": act_ps,
        "f_vals": f_vals,
        "entries": entries,
        "D_card": len(entries),
        "M_card": len(mk_all),
        "max_omega_d": max_omega_d,
        "total_g": total_g,
        "inv_total_g": inv_total_g,
        "best_w": best_w,
        "l_den": l_den,
        "l_sq": l_sq,
        "w_int": w_int,
        "d_masks": [(mk, w_int[d]) for d, mk, _, _, _ in entries],
        "d_nonempty_masks": d_nonempty_masks,
        "mk_all": mk_all,
        "mk_gt1": [mk for mk in mk_all if mk != 0],
        "lam2": lam2,
        "lam2_abs": lam2_abs,
        "lam2_int": lam2_int,
        "lam2_abs_int": lam2_abs_int,
        "f_by_mk": f_by_mk,
        "m_val_by_mk": m_val_by_mk,
        "m_om_by_mk": m_om_by_mk,
        "sum_abs_lam2": sum_abs_lam2,
        "sum_abs_prod": sum_abs_prod,
        "prime_credit_sum": prime_credit_sum,
    }


def make_submask_enumerator(qs: Dict[str, Any]):
    """
    Fast exact cached enumerator of all non-empty m in M(D) dividing bitmask u:
      {m in M(D) \\ {1} : m | u} = {d in D_u \\ {1}} U {d | e : d, e in D_u}.
    """
    max_om_d = qs["max_omega_d"]
    d_ne = qs["d_nonempty_masks"]
    cache: Dict[int, Tuple[int, ...]] = {0: ()}

    def get_subs(u: int) -> Tuple[int, ...]:
        res = cache.get(u)
        if res is not None:
            return res
        if max_om_d == 1:
            bits = []
            tmp = u
            while tmp:
                lb = tmp & -tmp
                bits.append(lb)
                tmp ^= lb
            out = list(bits)
            nb = len(bits)
            for i in range(nb):
                bi = bits[i]
                for j in range(i + 1, nb):
                    out.append(bi | bits[j])
            tup = tuple(out)
        else:
            du = [mk for mk in d_ne if (u & mk) == mk]
            seen = set(du)
            nd = len(du)
            for i in range(nd):
                m1 = du[i]
                for j in range(i + 1, nd):
                    seen.add(m1 | du[j])
            tup = tuple(seen)
        cache[u] = tup
        return tup

    return get_subs


# ---------------------------------------------------------------------------
# Track 1 + Track 2 + Track 3.1 Exact Cutoff Evaluator on PairCand_{P, W_5}(E)
# ---------------------------------------------------------------------------

def eval_cutoff_full(
    E: int,
    p0: int,
    s: int,
    lin0: Fraction,
    pair0: Fraction,
    h_pronic: Fraction,
    rhs_a0: Fraction,
    o1_zerosieve: Fraction,
    b_act: List[int],
    d_cut: int,
    q_pa5_xs: List[Tuple[int, List[int]]],
    x_bits_max: Dict[int, int],
    bank: List[int],
    do_x_outer: bool = False,
    do_regime_anatomy: bool = False,
) -> Dict[str, Any]:
    """
    Exact pure-Q evaluator for a single cutoff D_cut on PairCand_{P, W_5}(E) & P_{q, W_5}(E):
      - Track 1: O1 1D & O2 Single-2D Quad, Main, CohErr, exact Lambda2 GroupedTri_glob,
                 ungrouped TriErr_glob, per-q TriErr_perq, exact compression & pass flags.
      - Track 2.1: m-outer weighted CS for alpha in {1, 1/f_{2P}, f_{2P}} + v3.51.0 lam2sq,
                   exact Diag_m + OffDiag_m cross-q cancellation.
      - Track 2.2: q-outer CS (unweighted, q-weighted, mass-weighted) + Diag_q + OffDiag_q.
      - Track 2.3 (optional): x-outer CS (unweighted, N_{x1}-weighted) + Diag_x + OffDiag_x
                   + orthogonal conditional-x1 split (E_raw = E_raw^{cond} + E_raw^{bias}).
      - Track 2.4: Exact zero-sqrt pure-Q signed_cross_room test across channels.
      - Track 3.1 (optional): Modulus-regime |err_glob(M)|*sqrt(f)/E^{11/12} & rho_var(M).
    """
    qs1 = build_quad_support_and_lambda2(b_act, d_cut, f1_p, g1_p, bank)
    qs2 = build_quad_support_and_lambda2(b_act, d_cut, f2p_p, g2p_p, bank)
    assert qs1["act_ps"] == qs2["act_ps"]
    k_act = len(qs2["act_ps"])
    bit_mask_k = (1 << k_act) - 1

    d1_masks = qs1["d_masks"]
    d2_masks = qs2["d_masks"]
    sw1_cache: Dict[int, int] = {}
    sw2_cache: Dict[int, int] = {}

    def get_sw1(u: int) -> int:
        v = sw1_cache.get(u)
        if v is None:
            acc = 0
            for mk, wi in d1_masks:
                if (u & mk) == mk:
                    acc += wi
            sw1_cache[u] = acc
            return acc
        return v

    def get_sw2(u: int) -> int:
        v = sw2_cache.get(u)
        if v is None:
            acc = 0
            for mk, wi in d2_masks:
                if (u & mk) == mk:
                    acc += wi
            sw2_cache[u] = acc
            return acc
        return v

    subs1 = make_submask_enumerator(qs1)
    subs2 = make_submask_enumerator(qs2)

    mk1_gt1 = qs1["mk_gt1"]
    mk2_gt1 = qs2["mk_gt1"]
    f1_by_mk = qs1["f_by_mk"]
    f2_by_mk = qs2["f_by_mk"]
    f1_nd = {mk: (f1_by_mk[mk].numerator, f1_by_mk[mk].denominator) for mk in mk1_gt1}
    f2_nd = {mk: (f2_by_mk[mk].numerator, f2_by_mk[mk].denominator) for mk in mk2_gt1}

    # --- Accumulators over q in Q (pure int inside loop!) ---
    N_1 = 0
    N_2 = 0
    quad1_num = 0
    quad2_num = 0

    # O1 1D sparse accumulators per m in M(D)\{1}
    A1_glob: Dict[int, int] = {mk: 0 for mk in mk1_gt1}
    sum1_q_tot_nz: Dict[int, int] = {mk: 0 for mk in mk1_gt1}
    sum1_q_abs_nz_num: Dict[int, int] = {mk: 0 for mk in mk1_gt1}

    # O2 Single-2D sparse accumulators per m in M(D)\{1}
    A2_glob: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q_tot_nz: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q_abs_nz_num: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q2_A2: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q2_tot_A: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q_A2: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q_tot_A: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    # For mass-weighted Diag_q: group q * A_q(m)^2 by tot_q (integer buckets!)
    sum2_qA2_by_tot: Dict[int, Dict[int, int]] = {mk: {} for mk in mk2_gt1}

    sum_q2_tot2 = 0
    sum_q_tot2 = 0
    sum_q_act = 0
    q_act_card = 0

    # Per-q sliceErr_q records (pure int quad_q_num, q, tot_q)
    q_slice_records: List[Tuple[int, int, int]] = []

    # Optional x-outer storage: for each x1, list of (q, cnt_q, u1, h1_dict)
    x_to_qinfo: Dict[int, List[Tuple[int, int, int, Dict[int, int]]]] = {}

    for q, pa5_xs in q_pa5_xs:
        cnt = len(pa5_xs)
        if cnt == 0:
            continue
        N_1 += q * cnt
        h1: Dict[int, int] = {}
        for x in pa5_xs:
            u = x_bits_max[x] & bit_mask_k
            h1[u] = h1.get(u, 0) + 1

        # O1 1D exact quad + sparse divisor counts
        q1_acc = 0
        aq1_nz: Dict[int, int] = {}
        for u, c in h1.items():
            sw1 = get_sw1(u)
            q1_acc += c * sw1 * sw1
            if u != 0:
                for mk in subs1(u):
                    aq1_nz[mk] = aq1_nz.get(mk, 0) + c
        quad1_num += q * q1_acc
        for mk, cq in aq1_nz.items():
            A1_glob[mk] += q * cq
            sum1_q_tot_nz[mk] += q * cnt
            fn, fd = f1_nd[mk]
            sum1_q_abs_nz_num[mk] += q * abs(cq * fn - cnt * fd)

        if cnt < 2:
            continue

        tot_q = cnt * (cnt - 1)
        N_2 += q * tot_q
        q_act_card += 1
        sum_q_act += q
        sum_q_tot2 += q * tot_q * tot_q
        sum_q2_tot2 += q * q * tot_q * tot_q

        if do_x_outer:
            for x in pa5_xs:
                u1 = x_bits_max[x] & bit_mask_k
                lst = x_to_qinfo.get(x)
                if lst is None:
                    x_to_qinfo[x] = [(q, cnt, u1, h1)]
                else:
                    lst.append((q, cnt, u1, h1))

        # O2 Single-2D pair-union histogram h2
        items = list(h1.items())
        h2: Dict[int, int] = {}
        n_it = len(items)
        for i in range(n_it):
            u1, c1 = items[i]
            if c1 >= 2:
                h2[u1] = h2.get(u1, 0) + c1 * (c1 - 1)
            for j in range(i + 1, n_it):
                u2, c2 = items[j]
                u12 = u1 | u2
                h2[u12] = h2.get(u12, 0) + 2 * c1 * c2

        q2_acc = 0
        aq2_nz: Dict[int, int] = {}
        for u, c in h2.items():
            sw2 = get_sw2(u)
            q2_acc += c * sw2 * sw2
            if u != 0:
                for mk in subs2(u):
                    aq2_nz[mk] = aq2_nz.get(mk, 0) + c
        quad2_num += q * q2_acc
        q_slice_records.append((q, tot_q, q2_acc))

        q2_val = q * q
        for mk, cq in aq2_nz.items():
            A2_glob[mk] += q * cq
            sum2_q_tot_nz[mk] += q * tot_q
            fn, fd = f2_nd[mk]
            sum2_q_abs_nz_num[mk] += q * abs(cq * fn - tot_q * fd)
            qcq2 = q * cq * cq
            sum2_q_A2[mk] += qcq2
            sum2_q2_A2[mk] += q2_val * cq * cq
            sum2_q_tot_A[mk] += q * tot_q * cq
            sum2_q2_tot_A[mk] += q2_val * tot_q * cq
            bkt = sum2_qA2_by_tot[mk]
            bkt[tot_q] = bkt.get(tot_q, 0) + qcq2

    s2 = s * s
    s4 = s2 * s2
    l1_sq = qs1["l_sq"]
    l2_sq = qs2["l_sq"]

    # --- Track 1: Exact O1 & O2 Main, Quad, CohErr, GroupedTri, TriErr, TriPerQ ---
    main1 = Fraction(N_1, s2) * qs1["inv_total_g"]
    quad1 = Fraction(quad1_num, l1_sq * s2)
    assert quad1 >= lin0
    coh1 = quad1 - main1

    coh1_chk_terms: List[Fraction] = []
    gtri1_terms: List[Fraction] = []
    utri1_terms: List[Fraction] = []
    tper1_terms: List[Fraction] = []
    lam1 = qs1["lam2"]
    lam1_abs = qs1["lam2_abs"]
    for mk in mk1_gt1:
        fm = f1_by_mk[mk]
        fn, fd = f1_nd[mk]
        eg = Fraction(A1_glob[mk], 1) - Fraction(N_1, 1) / fm
        l_m = lam1[mk]
        la_m = lam1_abs[mk]
        coh1_chk_terms.append(l_m * eg)
        gtri1_terms.append(abs(l_m) * abs(eg))
        utri1_terms.append(la_m * abs(eg))
        epq = Fraction(sum1_q_abs_nz_num[mk] + (N_1 - sum1_q_tot_nz[mk]) * fd, fn)
        tper1_terms.append(la_m * epq)
    assert sum_fracs_balanced(coh1_chk_terms) / s2 == coh1, "O1 Lambda2 CohErr conservation failed"
    gtri1 = sum_fracs_balanced(gtri1_terms) / s2
    utri1 = sum_fracs_balanced(utri1_terms) / s2
    tper1 = sum_fracs_balanced(tper1_terms) / s2
    assert abs(coh1) <= gtri1 <= utri1 <= tper1

    main2 = Fraction(N_2, s2) * qs2["inv_total_g"]
    quad2 = Fraction(quad2_num, l2_sq * s2)
    assert quad2 >= pair0
    coh2 = quad2 - main2
    E_raw = coh2 * s2

    lam2 = qs2["lam2"]
    lam2_abs = qs2["lam2_abs"]
    coh2_chk_terms: List[Fraction] = []
    gtri2_terms: List[Fraction] = []
    utri2_terms: List[Fraction] = []
    tper2_terms: List[Fraction] = []
    tper2_grp_terms: List[Fraction] = []

    # Track 2.1 (m-outer) exact terms over m in M(D)\{1}
    err2_glob: Dict[int, Fraction] = {}
    diag_m_by_mk: Dict[int, Fraction] = {}
    off_m_by_mk: Dict[int, Fraction] = {}

    m_a1_A: List[Fraction] = []
    m_a1_D: List[Fraction] = []
    m_a1_O: List[Fraction] = []

    m_invf_A: List[Fraction] = []
    m_invf_D: List[Fraction] = []
    m_invf_O: List[Fraction] = []

    m_f_A: List[Fraction] = []
    m_f_D: List[Fraction] = []
    m_f_O: List[Fraction] = []

    m_v351_A: List[Fraction] = []
    m_v351_D: List[Fraction] = []
    m_v351_O: List[Fraction] = []

    # Pre-accumulators for Track 2.2 (q-outer Diag_q sums!)
    c_lam2_div_f2_terms: List[Fraction] = []
    q_diag_unwt_corr: List[Fraction] = []
    q_diag_qwt_corr: List[Fraction] = []
    q_diag_mass_corr: List[Fraction] = []

    for mk in mk2_gt1:
        fm = f2_by_mk[mk]
        fn, fd = f2_nd[mk]
        eg = Fraction(A2_glob[mk], 1) - Fraction(N_2, 1) / fm
        err2_glob[mk] = eg
        eg_sq = eg * eg

        l_m = lam2[mk]
        al_m = abs(l_m)
        l_sq_m = l_m * l_m
        la_m = lam2_abs[mk]

        coh2_chk_terms.append(l_m * eg)
        gtri2_terms.append(al_m * abs(eg))
        utri2_terms.append(la_m * abs(eg))
        epq = Fraction(sum2_q_abs_nz_num[mk] + (N_2 - sum2_q_tot_nz[mk]) * fd, fn)
        tper2_terms.append(la_m * epq)
        tper2_grp_terms.append(al_m * epq)

        # Exact Diag_m(m) = sum_{q in Q} q^2 * err_q(m)^2
        dm = (
            Fraction(sum2_q2_A2[mk], 1)
            - Fraction(2 * sum2_q2_tot_A[mk], 1) / fm
            + Fraction(sum_q2_tot2, 1) / (fm * fm)
        )
        assert dm >= 0
        om = eg_sq - dm
        diag_m_by_mk[mk] = dm
        off_m_by_mk[mk] = om

        # m-outer alpha = 1
        m_a1_A.append(al_m)
        m_a1_D.append(al_m * dm)
        m_a1_O.append(al_m * om)

        # m-outer alpha = 1 / f_{2P}(m)
        m_invf_A.append(al_m / fm)
        m_invf_D.append(al_m * fm * dm)
        m_invf_O.append(al_m * fm * om)

        # m-outer alpha = f_{2P}(m)
        m_f_A.append(al_m * fm)
        m_f_D.append(al_m * dm / fm)
        m_f_O.append(al_m * om / fm)

        # m-outer v3.51.0 exact cap2CoherentErr_sq_le_weighted_m_cs: w_m = f_{2P}(m)
        m_v351_A.append(l_sq_m / fm)
        m_v351_D.append(fm * dm)
        m_v351_O.append(fm * om)

        # q-outer Diag_q exact sum-swap contributions
        c_lam2_div_f2_terms.append(l_sq_m / (fm * fm))
        q_diag_unwt_corr.append(l_sq_m * dm)
        q_diag_qwt_corr.append(
            l_sq_m * (Fraction(sum2_q_A2[mk], 1) - Fraction(2 * sum2_q_tot_A[mk], 1) / fm)
        )
        # mass-weighted: sum_{q, A_q>0} q * A_q^2 / tot_q
        bkt = sum2_qA2_by_tot[mk]
        if bkt:
            qA2_div_tot = sum_pairs_balanced([(num_v, tq) for tq, num_v in bkt.items()])
        else:
            qA2_div_tot = Fraction(0, 1)
        q_diag_mass_corr.append(l_sq_m * (qA2_div_tot - Fraction(2 * A2_glob[mk], 1) / fm))

    assert sum_fracs_balanced(coh2_chk_terms) == E_raw, "O2 Lambda2 CohErr conservation failed!"
    tick("lambda2_coh_conservation_exact")

    gtri2 = sum_fracs_balanced(gtri2_terms) / s2
    utri2 = sum_fracs_balanced(utri2_terms) / s2
    tper2 = sum_fracs_balanced(tper2_terms) / s2
    tper2_grp = sum_fracs_balanced(tper2_grp_terms) / s2
    assert abs(coh2) <= gtri2 <= utri2 <= tper2

    # Joint AlphaZero bounds for Track 1
    a0_quad = h_pronic * (quad1 + quad2) / rhs_a0
    a0_m_plus_gtri = h_pronic * ((main1 + gtri1) + (main2 + gtri2)) / rhs_a0
    a0_m_plus_utri = h_pronic * ((main1 + utri1) + (main2 + utri2)) / rhs_a0
    a0_m_plus_tper = h_pronic * ((main1 + tper1) + (main2 + tper2)) / rhs_a0
    a0_zsO1_plus_quad = h_pronic * (o1_zerosieve + quad2) / rhs_a0
    a0_zsO1_plus_gtri = h_pronic * (o1_zerosieve + main2 + gtri2) / rhs_a0

    # P_room for Track 2.4 zero-sqrt signed_cross_room test (in unnormalized pairZero units = / s^2)
    L_cap_gtri = main1 + gtri1
    P_room_gtri = (rhs_a0 / h_pronic) - L_cap_gtri
    P_room_zs = (rhs_a0 / h_pronic) - o1_zerosieve
    P_room_lin0 = (rhs_a0 / h_pronic) - lin0

    def build_cs_channel(A_raw: Fraction, Diag_raw: Fraction, Off_raw: Fraction) -> Dict[str, Any]:
        """Exact pure-Q zero-sqrt dispersion & signed_cross_room summary (normalized by s^2)."""
        Tot_raw = Diag_raw + Off_raw
        assert Diag_raw >= 0 and Tot_raw >= 0
        cs_sq_raw = A_raw * Tot_raw
        assert E_raw * E_raw <= cs_sq_raw, f"CS unsound: {E_raw*E_raw} > {cs_sq_raw}"
        # Normalized to pairZero units (divided by s^2, squared divided by s^4):
        A_n = A_raw
        Diag_n = Diag_raw / s4
        Off_n = Off_raw / s4
        cs_sq_n = cs_sq_raw / s4
        cs_ub = rat_sqrt_ub(cs_sq_n)
        off_over_diag = Off_raw / Diag_raw if Diag_raw > 0 else Fraction(0, 1)
        tot_over_diag = Tot_raw / Diag_raw if Diag_raw > 0 else Fraction(1, 1)
        a0_cs = h_pronic * (L_cap_gtri + main2 + cs_ub) / rhs_a0
        a0_cs_lin0 = h_pronic * (lin0 + main2 + cs_ub) / rhs_a0
        # Exact zero-sqrt signedCrossRoom: Main < P_room AND A * OffDiag < (P_room - Main)^2 - A * Diag
        gap_gtri = P_room_gtri - main2
        scr_gtri_lhs = A_n * Off_n
        scr_gtri_rhs = gap_gtri * gap_gtri - A_n * Diag_n
        scr_gtri_ok = (main2 < P_room_gtri) and (scr_gtri_lhs < scr_gtri_rhs)
        # Also test signedCrossRoom with zero-sieve O1
        gap_zs = P_room_zs - main2
        scr_zs_ok = (main2 < P_room_zs) and (A_n * Off_n < gap_zs * gap_zs - A_n * Diag_n)
        # Verify exact equivalence with rational_budget_iff!
        assert scr_gtri_ok == ((main2 < P_room_gtri) and (cs_sq_n < gap_gtri * gap_gtri))
        tick("zero_sqrt_signed_cross_room_evals")
        return {
            "A_factor": q_pair(A_n),
            "diag_wt_norm": q_pair(Diag_n),
            "offdiag_wt_norm": q_pair(Off_n),
            "offdiag_over_diag": q_pair_lo(off_over_diag),
            "offdiag_over_diag_dec": frac_dec_str(off_over_diag, 6),
            "tot_over_diag": q_pair(tot_over_diag),
            "cs_sq": q_pair(cs_sq_n),
            "cs_ub": q_pair(cs_ub),
            "cs_over_pair0": q_pair(cs_ub / pair0),
            "cs_over_gtri": q_pair(cs_ub / gtri2) if gtri2 > 0 else None,
            "main_plus_cs_over_pair0": q_pair((main2 + cs_ub) / pair0),
            "joint_a0_cs": q_pair(a0_cs),
            "joint_a0_cs_dec": frac_dec_str(a0_cs, 6),
            "joint_a0_cs_lin0": q_pair(a0_cs_lin0),
            "signed_cross_room_pass": scr_gtri_ok,
            "signed_cross_room_zs_pass": scr_zs_ok,
            "signed_cross_room_lhs": q_pair(scr_gtri_lhs),
            "signed_cross_room_rhs": q_pair_lo(scr_gtri_rhs),
            "_cs_ub_fr": cs_ub,
            "_a0_cs_fr": a0_cs,
            "_off_over_diag_fr": off_over_diag,
            "_tot_over_diag_fr": tot_over_diag,
            "_scr_pass": scr_gtri_ok,
        }

    # --- Track 2.1: m-Outer Channels ---
    m_outer = {
        "alpha_1": build_cs_channel(
            sum_fracs_balanced(m_a1_A), sum_fracs_balanced(m_a1_D), sum_fracs_balanced(m_a1_O)
        ),
        "alpha_inv_f": build_cs_channel(
            sum_fracs_balanced(m_invf_A), sum_fracs_balanced(m_invf_D), sum_fracs_balanced(m_invf_O)
        ),
        "alpha_f": build_cs_channel(
            sum_fracs_balanced(m_f_A), sum_fracs_balanced(m_f_D), sum_fracs_balanced(m_f_O)
        ),
        "v351_lam2sq": build_cs_channel(
            sum_fracs_balanced(m_v351_A), sum_fracs_balanced(m_v351_D), sum_fracs_balanced(m_v351_O)
        ),
    }

    # --- Track 2.2: q-Outer Channels (exact sliceErr_q conservation & Diag_q + OffDiag_q) ---
    inv_g2 = qs2["inv_total_g"]
    g2_num, g2_den = qs2["total_g"].numerator, qs2["total_g"].denominator
    # sliceErr_q = (q2_acc * g2_num - tot_q * l2_sq * g2_den) / (l2_sq * g2_num)
    den_sq_q = l2_sq * g2_num
    den_sq_q2 = den_sq_q * den_sq_q
    sum_q_se_int = 0
    sum_q2_se2_int = 0
    sum_q_se2_int = 0
    mass_se2_by_tot: Dict[int, int] = {}

    for q, tot_q, q2_acc in q_slice_records:
        se_int = q2_acc * g2_num - tot_q * l2_sq * g2_den
        sum_q_se_int += q * se_int
        se2_i = se_int * se_int
        sum_q2_se2_int += q * q * se2_i
        sum_q_se2_int += q * se2_i
        mass_se2_by_tot[tot_q] = mass_se2_by_tot.get(tot_q, 0) + q * se2_i

    assert Fraction(sum_q_se_int, den_sq_q) == E_raw, "q-outer sliceErr_q conservation failed!"
    tick("q_outer_slice_conservation_exact")

    S_q_unwt = Fraction(sum_q2_se2_int, den_sq_q2)
    S_q_qwt = Fraction(sum_q_se2_int, den_sq_q2)
    S_q_mass = sum_pairs_balanced([(num_v, tq) for tq, num_v in mass_se2_by_tot.items()]) / den_sq_q2

    c_lam2_f2 = sum_fracs_balanced(c_lam2_div_f2_terms)
    Diag_q_unwt = sum_fracs_balanced(q_diag_unwt_corr)
    Diag_q_qwt = Fraction(sum_q_tot2, 1) * c_lam2_f2 + sum_fracs_balanced(q_diag_qwt_corr)
    Diag_q_mass = Fraction(N_2, 1) * c_lam2_f2 + sum_fracs_balanced(q_diag_mass_corr)
    assert Diag_q_unwt >= 0 and Diag_q_qwt >= 0 and Diag_q_mass >= 0

    q_outer = {
        "q_active_card": q_act_card,
        "unweighted": build_cs_channel(Fraction(q_act_card, 1), Diag_q_unwt, S_q_unwt - Diag_q_unwt),
        "q_weighted": build_cs_channel(Fraction(sum_q_act, 1), Diag_q_qwt, S_q_qwt - Diag_q_qwt),
        "mass_weighted": build_cs_channel(Fraction(N_2, 1), Diag_q_mass, S_q_mass - Diag_q_mass),
    }

    # --- Track 2.3 (Optional): Exact x-Outer (x1 in P_{W_5}^{act}) + Conditional-x1 Split ---
    x_outer = None
    if do_x_outer:
        # Exact O(|D|) kernel_diagonal computation of mu_cond(u1) = sum_{m in M(D)} Lambda2(m) / f1(m / gcd(m, u1))
        # Using PureRatSelbergQuadFormMajorant.kernel_diagonal on divisor-closed D' = {d & ~u1 : d in D}!
        act_ps2 = qs2["act_ps"]
        max_om_d = qs2["max_omega_d"]
        f1_lcm = bank_lcm_list([p - 1 for p in act_ps2], bank) if act_ps2 else 1
        f1_scale = f1_lcm ** max_om_d
        D_mu = l2_sq * f1_scale * f1_scale  # Exact common denominator of every mu_cond(u1)!
        dmu_over_l2sq = f1_scale * f1_scale

        # Precompute integer-scaled 1D terms for O(popcount(u1)) fast path when max_om_d == 1
        if max_om_d == 1:
            w_f1_int = [qs2["w_int"][p] * (f1_scale // (p - 1)) for p in act_ps2]
            S_all_f1_int = sum(w_f1_int)
            C_diag_all_int = sum((p - 2) * wf * wf for p, wf in zip(act_ps2, w_f1_int))
        else:
            f1_div_cache: Dict[int, int] = {0: 1}
            g1_div_cache: Dict[int, int] = {0: 1}
            for _, mk_d, _, _, _ in qs2["entries"]:
                if mk_d not in f1_div_cache:
                    fv = 1
                    gv = 1
                    tmp = mk_d
                    while tmp:
                        lb = tmp & -tmp
                        p = act_ps2[lb.bit_length() - 1]
                        fv *= (p - 1)
                        gv *= (p - 2)
                        tmp ^= lb
                    f1_div_cache[mk_d] = fv
                    g1_div_cache[mk_d] = gv

        mu_int_cache: Dict[int, int] = {}

        def get_mu_cond_int(u1: int) -> int:
            """Exact integer D_mu * mu_cond(u1) via PureRatSelbergQuadFormMajorant.kernel_diagonal."""
            v = mu_int_cache.get(u1)
            if v is not None:
                return v
            if max_om_d == 1:
                sub_s = 0
                sub_d = 0
                tmp = u1
                while tmp:
                    lb = tmp & -tmp
                    idx_p = lb.bit_length() - 1
                    wf = w_f1_int[idx_p]
                    sub_s += wf
                    sub_d += (act_ps2[idx_p] - 2) * wf * wf
                    tmp ^= lb
                col0 = get_sw2(u1) * f1_scale + (S_all_f1_int - sub_s)
                val_int = col0 * col0 + (C_diag_all_int - sub_d)
            else:
                not_u1 = ~u1
                w_eff: Dict[int, int] = {}
                for mk_d, wi in d2_masks:
                    dp = mk_d & not_u1
                    w_eff[dp] = w_eff.get(dp, 0) + wi
                # Divisor-closed D' = list(w_eff.keys())
                dp_items = [(dp, wi * (f1_scale // f1_div_cache[dp])) for dp, wi in w_eff.items()]
                val_int = 0
                for r_mk in w_eff.keys():
                    col_r = 0
                    for dp, scaled_w in dp_items:
                        if (dp & r_mk) == r_mk:
                            col_r += scaled_w
                    val_int += g1_div_cache[r_mk] * col_r * col_r
            mu_int_cache[u1] = val_int
            return val_int

        # Accumulators for exact x-outer conservation, CS_x_unwt, CS_x_wt, Diag_x_wt, Cond/Bias split (100% pure int!)
        x_act_card = len(x_to_qinfo)
        N_x_sum = 0
        E_x_sum_int = 0
        S_x_unwt_int = 0
        # Single-q denominator cancellation: (q * a)^2 / (q * (cnt-1)) = q * a^2 / (cnt-1)
        S_x_wt_single_by_cm1: Dict[int, int] = {}
        S_x_wt_multi_pairs: List[Tuple[int, int]] = []

        # Diag_x_wt exact sum-swap: sum_{x1} A_{x1}(m)^2 / N_{x1}
        diag_x_single_by_cm1: Dict[int, Dict[int, int]] = {mk: {} for mk in mk2_gt1}
        diag_x_multi_pairs: Dict[int, List[Tuple[int, int]]] = {mk: [] for mk in mk2_gt1}

        # Conditional-x1 split: E_raw = E_cond + E_bias (100% pure integer scaled by D_mu!)
        E_cond_int_sum = 0
        E_bias_by_u1: Dict[int, int] = {}
        S_x_cond_single_by_cm1: Dict[int, int] = {}
        S_x_cond_multi_pairs: List[Tuple[int, int]] = []

        # Cache per-(q, u1) single-q slice stats since same (q, u1) yields identical Slice(x1)!
        single_q_cache: Dict[Tuple[int, int], Tuple[int, Dict[int, int]]] = {}
        double_hit_x_count = 0

        for x1, q_lst in x_to_qinfo.items():
            assert 1 <= len(q_lst) <= 2, f"More than 2 late primes dividing E-x1 at x1={x1}"
            if len(q_lst) == 1:
                q, cnt, u1, h1 = q_lst[0]
                cm1 = cnt - 1
                Nx = q * cm1
                N_x_sum += Nx

                ck = (q, u1)
                cached = single_q_cache.get(ck)
                if cached is None:
                    q_slice_acc = 0
                    ax_raw: Dict[int, int] = {}
                    for u2, c2 in h1.items():
                        c_eff = c2 - 1 if u2 == u1 else c2
                        if c_eff <= 0:
                            continue
                        u12 = u1 | u2
                        sw2 = get_sw2(u12)
                        q_slice_acc += c_eff * sw2 * sw2
                        if u12 != 0:
                            for mk in subs2(u12):
                                ax_raw[mk] = ax_raw.get(mk, 0) + c_eff
                    cached = (q_slice_acc, ax_raw)
                    single_q_cache[ck] = cached
                else:
                    q_slice_acc, ax_raw = cached

                # sliceErr_x1 = q * (q_slice_acc/l2_sq - cm1/G2) = q * se1_int / den_sq_q
                se1_int = q_slice_acc * g2_num - cm1 * l2_sq * g2_den
                E_x_sum_int += q * se1_int
                S_x_unwt_int += q * q * se1_int * se1_int
                S_x_wt_single_by_cm1[cm1] = S_x_wt_single_by_cm1.get(cm1, 0) + q * se1_int * se1_int

                for mk, a1_cnt in ax_raw.items():
                    bkt = diag_x_single_by_cm1[mk]
                    bkt[cm1] = bkt.get(cm1, 0) + q * a1_cnt * a1_cnt

                # Conditional split (exact integer scaled by D_mu)
                mu_i = get_mu_cond_int(u1)
                se_cond_1_i = q_slice_acc * dmu_over_l2sq - cm1 * mu_i
                E_cond_int_sum += q * se_cond_1_i
                S_x_cond_single_by_cm1[cm1] = (
                    S_x_cond_single_by_cm1.get(cm1, 0) + q * se_cond_1_i * se_cond_1_i
                )
                E_bias_by_u1[u1] = E_bias_by_u1.get(u1, 0) + Nx
            else:
                double_hit_x_count += 1
                u1 = q_lst[0][2]
                Nx = 0
                quad_x_acc = 0
                ax_wt: Dict[int, int] = {}
                for q, cnt, _, h1 in q_lst:
                    Nx += q * (cnt - 1)
                    for u2, c2 in h1.items():
                        c_eff = c2 - 1 if u2 == u1 else c2
                        if c_eff <= 0:
                            continue
                        u12 = u1 | u2
                        sw2 = get_sw2(u12)
                        quad_x_acc += q * c_eff * sw2 * sw2
                        if u12 != 0:
                            for mk in subs2(u12):
                                ax_wt[mk] = ax_wt.get(mk, 0) + q * c_eff
                N_x_sum += Nx
                se_x_int = quad_x_acc * g2_num - Nx * l2_sq * g2_den
                E_x_sum_int += se_x_int
                S_x_unwt_int += se_x_int * se_x_int
                S_x_wt_multi_pairs.append((se_x_int * se_x_int, Nx))
                for mk, ax_v in ax_wt.items():
                    diag_x_multi_pairs[mk].append((ax_v * ax_v, Nx))

                mu_i = get_mu_cond_int(u1)
                se_cond_x_i = quad_x_acc * dmu_over_l2sq - Nx * mu_i
                E_cond_int_sum += se_cond_x_i
                S_x_cond_multi_pairs.append((se_cond_x_i * se_cond_x_i, Nx))
                E_bias_by_u1[u1] = E_bias_by_u1.get(u1, 0) + Nx

        assert N_x_sum == N_2, f"x-outer mass mismatch: {N_x_sum} != {N_2}"
        assert Fraction(E_x_sum_int, den_sq_q) == E_raw, "x-outer CohErr conservation failed!"

        # Check orthogonal conditional + bias conservation!
        E_cond_raw = Fraction(E_cond_int_sum, D_mu)
        E_bias_num = sum(wt * get_mu_cond_int(u1) for u1, wt in E_bias_by_u1.items())
        E_bias_raw = Fraction(E_bias_num, D_mu) - Fraction(N_2, 1) * inv_g2
        assert E_cond_raw + E_bias_raw == E_raw, "x-outer cond + bias conservation failed!"
        tick("x_outer_slice_conservation_exact")

        S_x_unwt = Fraction(S_x_unwt_int, den_sq_q2)
        S_x_wt_s = sum_pairs_balanced([(nv, cm1) for cm1, nv in S_x_wt_single_by_cm1.items()])
        S_x_wt_m = sum_pairs_balanced(S_x_wt_multi_pairs) if S_x_wt_multi_pairs else Fraction(0, 1)
        S_x_wt = (S_x_wt_s + S_x_wt_m) / den_sq_q2

        # Exact Diag_x_wt = N_2 * sum_{m>1} Lambda2^2/f^2 + sum_{m>1} Lambda2^2 * (sum_{x1} A_{x1}(m)^2/N_{x1} - 2*A_glob(m)/f)
        diag_x_corr_terms: List[Fraction] = []
        for mk in mk2_gt1:
            fm = f2_by_mk[mk]
            l_sq_m = lam2[mk] * lam2[mk]
            bkt = diag_x_single_by_cm1[mk]
            part_s = sum_pairs_balanced([(nv, cm1) for cm1, nv in bkt.items()]) if bkt else Fraction(0, 1)
            mp = diag_x_multi_pairs[mk]
            part_m = sum_pairs_balanced(mp) if mp else Fraction(0, 1)
            diag_x_corr_terms.append(l_sq_m * (part_s + part_m - Fraction(2 * A2_glob[mk], 1) / fm))
        Diag_x_wt = Fraction(N_2, 1) * c_lam2_f2 + sum_fracs_balanced(diag_x_corr_terms)
        assert Diag_x_wt >= 0

        # Conditional-x1 weighted CS
        D_mu_sq = D_mu * D_mu
        S_x_cond_s = sum_pairs_balanced([(nv, cm1) for cm1, nv in S_x_cond_single_by_cm1.items()])
        S_x_cond_m = sum_pairs_balanced(S_x_cond_multi_pairs) if S_x_cond_multi_pairs else Fraction(0, 1)
        S_x_cond_wt = (S_x_cond_s + S_x_cond_m) / D_mu_sq
        cs_x_cond_sq_n = (Fraction(N_2, 1) * S_x_cond_wt) / s4
        assert (E_cond_raw * E_cond_raw) / s4 <= cs_x_cond_sq_n
        cs_x_cond_ub = rat_sqrt_ub(cs_x_cond_sq_n)
        e_bias_norm = E_bias_raw / s2
        e_cond_norm = E_cond_raw / s2
        a0_x_cond_plus_bias = h_pronic * (L_cap_gtri + main2 + cs_x_cond_ub + abs(e_bias_norm)) / rhs_a0

        # Also exact x-outer unweighted Diag_x_unwt? We already have weighted Diag_x_wt + OffDiag_x_wt!
        # Let's build weighted x-outer channel + unweighted CS summary
        cs_x_unwt_sq_n = (Fraction(x_act_card, 1) * S_x_unwt) / s4
        assert (E_raw * E_raw) / s4 <= cs_x_unwt_sq_n
        cs_x_unwt_ub = rat_sqrt_ub(cs_x_unwt_sq_n)

        x_outer = {
            "x_active_card": x_act_card,
            "double_hit_x_count": double_hit_x_count,
            "unweighted_cs_ub": q_pair(cs_x_unwt_ub),
            "unweighted_cs_over_pair0": q_pair(cs_x_unwt_ub / pair0),
            "unweighted_joint_a0_cs": q_pair(h_pronic * (L_cap_gtri + main2 + cs_x_unwt_ub) / rhs_a0),
            "weighted": build_cs_channel(Fraction(N_2, 1), Diag_x_wt, S_x_wt - Diag_x_wt),
            "conditional_x1_split": {
                "E_cond_norm": q_pair(e_cond_norm),
                "E_bias_norm": q_pair(e_bias_norm),
                "abs_E_bias_over_pair0": q_pair(abs(e_bias_norm) / pair0),
                "cs_x_cond_ub": q_pair(cs_x_cond_ub),
                "cs_x_cond_over_pair0": q_pair(cs_x_cond_ub / pair0),
                "cs_x_cond_plus_bias_a0": q_pair(a0_x_cond_plus_bias),
                "cs_x_cond_plus_bias_a0_dec": frac_dec_str(a0_x_cond_plus_bias, 6),
                "bias_reduction_ratio_vs_raw_cs_x_wt": q_pair_lo(
                    rat_sqrt_ub((Fraction(N_2, 1) * S_x_wt) / s4) / cs_x_cond_ub
                ) if cs_x_cond_ub > 0 else None,
            },
        }

    # --- Track 3.1 (Optional): Modulus-Regime Dispersion & Cross-q Variance Anatomy ---
    regime_anatomy = None
    if do_regime_anatomy:
        # Exact E^{11/6} via integer 6th root: compute E^{11/6} to 10^9 precision via exp((11/6)*ln E)
        S_ln = 10 ** 15
        ln_E = high_prec_ln_rat_scaled(E, 1, S_ln)
        e_11_12_sc = high_prec_exp_scaled((11 * ln_E) // 12, S_ln)
        e_11_12_fr = Fraction(e_11_12_sc, S_ln)
        e_11_6_fr = e_11_12_fr * e_11_12_fr

        p0_05 = isqrt(p0)
        p0_15 = floor_pow_rat(p0, 3, 2)

        by_omega: Dict[str, List[Tuple[Fraction, Fraction]]] = {"omega_1": [], "omega_2": [], "omega_ge3": []}
        by_band: Dict[str, List[Tuple[Fraction, Fraction]]] = {
            "M_le_p0_05": [],
            "M_p0_05_to_p0": [],
            "M_p0_to_p0_15": [],
            "M_gt_p0_15": [],
        }

        all_scaled_norm: List[Fraction] = []
        all_rho_var: List[Fraction] = []
        nz_rho_var: List[Fraction] = []
        zero_hit_count = 0

        for mk in mk2_gt1:
            mv = qs2["m_val_by_mk"][mk]
            om = qs2["m_om_by_mk"][mk]
            fm = f2_by_mk[mk]
            eg = err2_glob[mk]
            dm = diag_m_by_mk[mk]

            # |err_glob(M)| * sqrt(f_{2P}(M)) / E^{11/12} via sound sqrt of squared ratio
            sq_ratio = (eg * eg * fm) / e_11_6_fr
            scaled_err = rat_sqrt_ub(sq_ratio, scale=10 ** 9)
            rho_var = (eg * eg) / dm if dm > 0 else Fraction(0, 1)

            all_scaled_norm.append(scaled_err)
            all_rho_var.append(rho_var)
            if A2_glob[mk] == 0:
                zero_hit_count += 1
            else:
                nz_rho_var.append(rho_var)

            ok = "omega_1" if om == 1 else ("omega_2" if om == 2 else "omega_ge3")
            by_omega[ok].append((scaled_err, rho_var))

            if mv <= p0_05:
                bk = "M_le_p0_05"
            elif mv <= p0:
                bk = "M_p0_05_to_p0"
            elif mv <= p0_15:
                bk = "M_p0_to_p0_15"
            else:
                bk = "M_gt_p0_15"
            by_band[bk].append((scaled_err, rho_var))

        def pack_bucket(pairs: List[Tuple[Fraction, Fraction]]) -> Dict[str, Any]:
            if not pairs:
                return {"count": 0}
            return {
                "count": len(pairs),
                "scaled_err_E11_12": frac_group_stats([a for a, _ in pairs]),
                "rho_var_cross_q": frac_group_stats([b for _, b in pairs]),
            }

        nz_sorted = sorted(nz_rho_var)
        nz_median = nz_sorted[len(nz_sorted) // 2] if nz_sorted else Fraction(0, 1)
        zero_hit_exact_rho = Fraction(N_2 * N_2, sum_q2_tot2) if sum_q2_tot2 > 0 else Fraction(0, 1)

        regime_anatomy = {
            "M_max": max(qs2["m_val_by_mk"].values()),
            "zero_hit_count": zero_hit_count,
            "nonzero_hit_count": len(nz_rho_var),
            "zero_hit_exact_rho_var": q_pair(zero_hit_exact_rho),
            "zero_hit_exact_rho_var_dec": frac_dec_str(zero_hit_exact_rho, 4),
            "nonzero_hit_rho_var": frac_group_stats(nz_rho_var),
            "nonzero_hit_rho_var_median": q_pair(nz_median),
            "nonzero_hit_rho_var_median_dec": frac_dec_str(nz_median, 6),
            "all_moduli": {
                "count": len(all_scaled_norm),
                "scaled_err_E11_12": frac_group_stats(all_scaled_norm),
                "rho_var_cross_q": frac_group_stats(all_rho_var),
            },
            "by_omega": {k: pack_bucket(v) for k, v in by_omega.items()},
            "by_size_band": {k: pack_bucket(v) for k, v in by_band.items()},
        }
        tick("track3_modulus_regime_evals")

    # Compression ratios
    tri_compress = utri2 / gtri2 if gtri2 > 0 else Fraction(1, 1)
    wt_compress = qs2["sum_abs_prod"] / qs2["sum_abs_lam2"] if qs2["sum_abs_lam2"] > 0 else Fraction(1, 1)
    lam2_wt_ratio = qs2["sum_abs_lam2"] / qs2["sum_abs_prod"] if qs2["sum_abs_prod"] > 0 else Fraction(1, 1)
    tri_save_perq_vs_gtri = tper2 / gtri2 if gtri2 > 0 else Fraction(0, 1)
    tri_save_perq_vs_utri = tper2 / utri2 if utri2 > 0 else Fraction(0, 1)

    tick("cutoff_full_evaluations")
    return {
        "d_cut": d_cut,
        "D_card": qs2["D_card"],
        "D_sq_card": qs2["D_card"] * qs2["D_card"],
        "M_card": qs2["M_card"],
        "modulus_compression_D2_over_M": q_int_pair(qs2["D_card"] * qs2["D_card"], qs2["M_card"]),
        "N_1": N_1,
        "N_2": N_2,
        "o1_1d": {
            "totalG": q_pair(qs1["total_g"]),
            "main": q_pair(main1),
            "quad": q_pair(quad1),
            "coh_err": q_pair(coh1),
            "grouped_tri_glob": q_pair(gtri1),
            "ungrouped_tri_glob": q_pair(utri1),
            "tri_perq": q_pair(tper1),
            "tri_compress_utri_over_gtri": q_pair_lo(utri1 / gtri1) if gtri1 > 0 else None,
            "sum_abs_lam2_over_sum_abs_prod": q_pair(qs1["sum_abs_lam2"] / qs1["sum_abs_prod"]),
            "_main_fr": main1,
            "_quad_fr": quad1,
            "_gtri_fr": gtri1,
            "_utri_fr": utri1,
        },
        "o2_single2d": {
            "totalG": q_pair(qs2["total_g"]),
            "main": q_pair(main2),
            "quad": q_pair(quad2),
            "coh_err": q_pair(coh2),
            "grouped_tri_glob": q_pair(gtri2),
            "ungrouped_tri_glob": q_pair(utri2),
            "tri_perq": q_pair(tper2),
            "tri_perq_grouped": q_pair(tper2_grp),
            "main_over_pair0": q_pair(main2 / pair0),
            "quad_over_pair0": q_pair(quad2 / pair0),
            "gtri_over_pair0": q_pair(gtri2 / pair0),
            "utri_over_pair0": q_pair(utri2 / pair0),
            "tper_over_pair0": q_pair(tper2 / pair0),
            "main_plus_gtri_over_pair0": q_pair((main2 + gtri2) / pair0),
            "main_plus_utri_over_pair0": q_pair((main2 + utri2) / pair0),
            "tri_compress_utri_over_gtri": q_pair_lo(tri_compress),
            "tri_compress_dec": frac_dec_str(tri_compress, 6),
            "sum_abs_lam2": q_pair(qs2["sum_abs_lam2"]),
            "sum_abs_prod": q_pair(qs2["sum_abs_prod"]),
            "sum_abs_lam2_over_sum_abs_prod": q_pair(lam2_wt_ratio),
            "wt_compress_prod_over_lam2": q_pair_lo(wt_compress),
            "prime_credit_sum": q_pair(qs2["prime_credit_sum"]),
            "tri_save_perq_vs_gtri": q_pair_lo(tri_save_perq_vs_gtri),
            "tri_save_perq_vs_utri": q_pair_lo(tri_save_perq_vs_utri),
            "_main_fr": main2,
            "_quad_fr": quad2,
            "_gtri_fr": gtri2,
            "_utri_fr": utri2,
            "_tper_fr": tper2,
            "_tri_compress_fr": tri_compress,
            "_lam2_wt_ratio_fr": lam2_wt_ratio,
        },
        "joint_a0_quad": q_pair(a0_quad),
        "joint_a0_quad_dec": frac_dec_str(a0_quad, 6),
        "joint_a0_main_plus_gtri": q_pair(a0_m_plus_gtri),
        "joint_a0_main_plus_gtri_dec": frac_dec_str(a0_m_plus_gtri, 6),
        "joint_a0_main_plus_utri": q_pair(a0_m_plus_utri),
        "joint_a0_main_plus_utri_dec": frac_dec_str(a0_m_plus_utri, 6),
        "joint_a0_main_plus_tper": q_pair(a0_m_plus_tper),
        "joint_a0_zsO1_plus_quad": q_pair(a0_zsO1_plus_quad),
        "joint_a0_zsO1_plus_gtri": q_pair(a0_zsO1_plus_gtri),
        "joint_a0_zsO1_plus_gtri_dec": frac_dec_str(a0_zsO1_plus_gtri, 6),
        "m_outer": m_outer,
        "q_outer": q_outer,
        "x_outer": x_outer,
        "regime_anatomy": regime_anatomy,
        "_a0_quad_fr": a0_quad,
        "_a0_m_plus_gtri_fr": a0_m_plus_gtri,
        "_a0_m_plus_utri_fr": a0_m_plus_utri,
        "_a0_m_plus_tper_fr": a0_m_plus_tper,
        "_a0_zsO1_plus_quad_fr": a0_zsO1_plus_quad,
        "_a0_zsO1_plus_gtri_fr": a0_zsO1_plus_gtri,
    }


# ---------------------------------------------------------------------------
# Track 3.1b & 3.3b: Pure-Integer Asymptotic Sweet-Spot & E_* Crossover
# ---------------------------------------------------------------------------

def compute_asymptotic_and_crossover(
    supply_floors: Dict[str, Fraction],
    o2_caps_asymp: Dict[str, Fraction],
) -> Dict[str, Any]:
    """
    Pure-integer (10^15 precision, ZERO floats):
      1. Exact Selberg sigma_2(2*theta) curve, theta_crit = 1.0225, and
         dispersion exponent analysis for GroupedTri, m-outer CS, q-outer CS,
         and x-outer CS (raw vs conditional).
      2. Exact crossover scale E_* where compiled ZeroSieveAsymptoticO1Closure
         (O1 <= sqrt(E)/s * (1 + C(|T|,2)/s) ~ sqrt(E)/s) + O2_cap clears < 1
         using empirical supply constants c_supply = s * (ln E)^2 / E^{2/3}
         across A1, A2/A3, and worst adversarial coprime-97#!
    """
    S = 10 ** 15
    gamma_s = high_prec_euler_const_scaled(S)
    ln32_s = high_prec_ln_rat_scaled(3, 2, S)
    ln32_sq_s = (ln32_s * ln32_s) // S
    ln10_s = high_prec_ln_rat_scaled(10, 1, S)

    # Integrate sigma_2(s) at h = 1/400 up to s = 6 (theta = 3)
    steps_per_unit = 400
    n_steps = 6 * steps_per_unit
    shift_2 = 2 * steps_per_unit
    c0_s = high_prec_exp_scaled(-2 * gamma_s, S) // 2

    sig_s = [0] * (n_steps + 1)
    f_s = [0] * (n_steps + 1)
    for i in range(n_steps + 1):
        if i <= shift_2:
            sig_s[i] = (c0_s * i * i) // ((2 * steps_per_unit) ** 2)
            if i > 0:
                f_s[i] = c0_s // 4
        else:
            M = steps_per_unit
            g_prev = -(2 * sig_s[i - 1 - shift_2] * (M ** 3)) // ((i - 1) ** 3)
            g_curr = -(2 * sig_s[i - shift_2] * (M ** 3)) // (i ** 3)
            f_s[i] = f_s[i - 1] + (g_prev + g_curr) // (2 * M)
            sig_s[i] = (f_s[i] * i * i) // (M * M)

    th_crit_s2d = None
    for i in range(1, n_steps + 1):
        if sig_s[i] > 0 and (S * ln32_sq_s) // sig_s[i] < S:
            th_crit_s2d = Fraction(i, 2 * steps_per_unit)
            break

    sample_thetas = [(1, 2), (13, 20), (3, 4), (17, 20), (1, 1), (9, 8), (5, 4), (3, 2)]
    scale_out = 10 ** 9
    div_drop = S // scale_out
    curve_rows = []
    for tn, td in sample_thetas:
        idx = (2 * tn * steps_per_unit) // td
        sv = sig_s[idx]
        inv_sig_s = (S * S) // sv
        a0_main_s = (inv_sig_s * ln32_sq_s) // S
        th = Fraction(tn, td)
        curve_rows.append({
            "theta": [tn, td],
            "D_cut_exp_in_E": q_pair(th / 3),
            "D_cut_sq_exp_in_E": q_pair(2 * th / 3),
            "a0_main": q_int_pair(a0_main_s // div_drop, scale_out),
            "a0_main_dec": frac_dec_str(Fraction(a0_main_s, S), 6),
            "exp_tri_and_grouped_tri": q_pair(th / 3 - Fraction(5, 12)),
            "exp_m_outer_alpha_1_and_invf": q_pair(th / 3 - Fraction(5, 12)),
            "exp_m_outer_alpha_f": q_pair(2 * th / 3 - Fraction(5, 12)),
            "exp_q_outer_masswt": [-1, 12],
            "exp_x_outer_raw": [0, 1],
            "exp_x_outer_cond": [-1, 12],
        })

    # Exact crossover scale E_* solving:
    #   H * (sqrt(E) / s(E)) + H * O2_cap < 1
    #   where s(E) = c_supply * E^{2/3} / (ln E)^2, H = ln(3/2)
    #   => sqrt(E)/s(E) = (ln E)^2 / (c_supply * E^{1/6}) < (1 - a0_O2) / ln(3/2)
    #   Let L = ln E (scaled by S). Solve via binary search on L in [20*S, 120*S]:
    #   E^{1/6} = exp(L / 6). Condition: c_supply * exp(L/6) * room > L^2 * ln(3/2).
    crossovers: Dict[str, Any] = {}
    for cls_name, c_sup in supply_floors.items():
        cls_out: Dict[str, Any] = {
            "c_supply_floor": q_pair_lo(c_sup),
            "c_supply_floor_dec": frac_dec_str(c_sup, 6),
            "scenarios": {},
        }
        for scen_name, a0_o2 in o2_caps_asymp.items():
            if a0_o2 >= 1:
                cls_out["scenarios"][scen_name] = {"feasible": False}
                continue
            room = Fraction(1, 1) - a0_o2
            # Need (L/S)^2 / exp(L/(6S)) < c_sup * room / ln(3/2)
            # Equivalently: target_ratio = (ln(3/2)) / (c_sup * room)
            # Need exp(L/(6S)) / (L/S)^2 > target_ratio
            target_fr = Fraction(ln32_s, S) / (c_sup * room)
            lo_L = 15 * S
            hi_L = 160 * S
            for _ in range(70):
                mid_L = (lo_L + hi_L) >> 1
                e_1_6 = high_prec_exp_scaled(mid_L // 6, S)
                L_sq = (mid_L * mid_L) // S
                lhs_fr = Fraction(e_1_6, L_sq)
                if lhs_fr > target_fr:
                    hi_L = mid_L
                else:
                    lo_L = mid_L
            L_star = hi_L
            log10_E_star = Fraction(L_star, ln10_s)
            cls_out["scenarios"][scen_name] = {
                "feasible": True,
                "a0_o2_cap": q_pair(a0_o2),
                "a0_o2_cap_dec": frac_dec_str(a0_o2, 6),
                "o1_room": q_pair_lo(room),
                "ln_E_star": q_int_pair(L_star // div_drop, scale_out),
                "ln_E_star_dec": frac_dec_str(Fraction(L_star, S), 4),
                "log10_E_star": q_pair(log10_E_star),
                "log10_E_star_dec": frac_dec_str(log10_E_star, 4),
            }
        crossovers[cls_name] = cls_out

    tick("asymptotic_and_crossover_pure_int_solves")
    return {
        "constants": {
            "ln_3_2": q_int_pair(ln32_s // div_drop, scale_out),
            "ln_3_2_dec": frac_dec_str(Fraction(ln32_s, S), 9),
            "ln_3_2_sq": q_int_pair(ln32_sq_s // div_drop, scale_out),
            "ln_3_2_sq_dec": frac_dec_str(Fraction(ln32_sq_s, S), 9),
            "euler_const": q_int_pair(gamma_s // div_drop, scale_out),
            "theta_crit_single2d": q_pair(th_crit_s2d),
            "theta_crit_single2d_dec": frac_dec_str(th_crit_s2d, 6),
        },
        "sweet_spot_analysis": {
            "theta_min_main_lt_1": q_pair(th_crit_s2d),
            "theta_max_tri_and_m_outer_cs": [5, 4],
            "m_outer_alpha_f_theta_max": [5, 8],
            "q_outer_masswt_exp_in_E": [-1, 12],
            "q_outer_double_modulus_D4_le_PairCand_theta_max": [3, 4],
            "q_outer_double_modulus_D4_le_N2_theta_max": [1, 1],
            "x_outer_raw_systematic_bias_wall_exp_in_E": [0, 1],
            "x_outer_cond_exp_in_E": [-1, 12],
            "curve_rows": curve_rows,
        },
        "zero_sieve_o1_crossover_E_star": crossovers,
    }


# ---------------------------------------------------------------------------
# Per-Target Complete 4-Track Analysis
# ---------------------------------------------------------------------------

def analyze_target(
    E: int,
    bank: List[int],
    facs: List[int],
    prims: List[int],
    is_highlight: bool,
    v348_row: Dict[str, Any],
) -> Dict[str, Any]:
    c3 = icbrt_exact(E)
    p0 = next_prime_gt(c3, bank)
    p2 = p0 * p0
    sq = isqrt(E)

    idx_c3 = bisect_right(bank, c3)
    idx_sq = bisect_right(bank, sq)
    head = bank[:idx_c3]
    late = bank[idx_c3:idx_sq]
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]
    assert len(Qdiv) <= 2

    P, is_P = get_x_prime_block(c3, p0, head)

    is_yr = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_yr[a] = 0
    for p in head:
        r = E % p
        st = 7 + ((r - 7 % p) % p)
        for x in range(st, p2, p):
            is_yr[x] = 0
    S = [x for x in P if E - x >= 2 and is_yr[x]]
    is_S = bytearray(p2)
    for x in S:
        is_S[x] = 1
    tick("extremisCarrierV_builds")

    s = len(S)
    s2 = s * s
    p_card = len(P)

    # Exact divisor hits D
    div_hits = set()
    for q in Qdiv:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        for x in range(st, p2, q):
            if is_S[x]:
                div_hits.add(x)
    D_cnt = len(div_hits)
    assert D_cnt <= 2

    H, h_pronic = exact_harmonic_and_pronic(Q, facs, prims)
    rhs_a0_2 = (1 - Fraction(2, s)) ** 2

    # Build P_{W_5}(E)
    w5 = (2, 3, 5, 7, 11)
    is_PA5 = bytearray(is_P)
    for p in w5:
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_PA5[a] = 0
    pa5_card = sum(1 for x in P if is_PA5[x] and E - x >= 2)

    # Cutoffs & maximal prime bitmask (computed ONCE per target!)
    d_p05 = isqrt(p0)
    d_p065 = floor_pow_rat(p0, 13, 20)
    d_p075 = floor_pow_rat(p0, 3, 4)
    d_p085 = floor_pow_rat(p0, 17, 20)
    d_cut_max = d_p085 if is_highlight else d_p075

    b_act = [p for p in head if p not in w5 and E % p != 0]
    act_ps_max = [p for p in b_act if p <= d_cut_max]
    x_bits_max: Dict[int, int] = {x: 0 for x in P if is_PA5[x] and E - x >= 2}
    for idx_p, p in enumerate(act_ps_max):
        bit = 1 << idx_p
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            if is_PA5[x] and E - x >= 2:
                x_bits_max[x] |= bit

    # Single unified scan over q in Q for:
    #   - Exact v3.48A parity (sum_nr, sum_qnr, T)
    #   - Track 3.2 BDH 2nd moment anatomy (D/T/S bands, 6|k vs 6 nmid k, V_BDH, Fano_BDH)
    #   - q_pa5_xs lists fed into all D_cut evaluations!
    sum_nr = 0
    sum_qnr = 0
    T_total = 0
    top_band_card = 0

    w_pair_P = 0
    w_pair_PA5 = 0
    sum_q_PA5 = 0
    sum_q_PA5_sq = 0

    bdh_band_mass = {"D": 0, "T": 0, "S": 0}
    bdh_band_H_pairs: Dict[str, List[Tuple[int, int]]] = {"D": [], "T": [], "S": []}
    bdh_k_mod6_0 = 0
    bdh_k_le12 = 0
    bdh_k_14_60 = 0
    bdh_k_gt60 = 0
    bdh_k_tot = 0

    # For exact BDH variance identity:
    #   sum_q q*(n_q - M/q)^2 = sum_q q*n_q^2 - 2*M*sum_q n_q + M^2 * H(Q)
    sum_PA5_nq = 0

    q_pa5_xs: List[Tuple[int, List[int]]] = []

    for q in Q:
        if E - p2 < q * sq:
            top_band_card += 1
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        nq_S = 0
        p_cnt_q = 0
        pa5_list: List[int] = []
        for x in range(st, p2, q):
            if is_P[x] and E - x >= 2:
                p_cnt_q += 1
                if is_PA5[x]:
                    pa5_list.append(x)
                    if is_S[x]:
                        nq_S += 1
        sum_nr += nq_S
        sum_qnr += q * nq_S
        T_total += q * nq_S * (nq_S - 1)
        w_pair_P += q * p_cnt_q * (p_cnt_q - 1)

        c_pa5 = len(pa5_list)
        q_pa5_xs.append((q, pa5_list))
        sum_PA5_nq += c_pa5
        sum_q_PA5 += q * c_pa5
        sum_q_PA5_sq += q * c_pa5 * c_pa5
        tq_pa5 = q * c_pa5 * (c_pa5 - 1)
        w_pair_PA5 += tq_pa5

        b = "D" if q <= s else ("T" if q <= 2 * s else "S")
        bdh_band_mass[b] += tq_pa5
        bdh_band_H_pairs[b].append((1, q))

        # Exact gap-stride decomposition of 2*M_{P, W_5}(1)
        if c_pa5 >= 2:
            wt2 = 2 * q
            for i in range(c_pa5):
                x1 = pa5_list[i]
                for j in range(i + 1, c_pa5):
                    diff = pa5_list[j] - x1
                    kv = diff // q
                    bdh_k_tot += wt2
                    if kv % 6 == 0:
                        bdh_k_mod6_0 += wt2
                    if kv <= 12:
                        bdh_k_le12 += wt2
                    elif kv <= 60:
                        bdh_k_14_60 += wt2
                    else:
                        bdh_k_gt60 += wt2

    assert bdh_k_tot == w_pair_PA5
    gpf_dbl_ub = comb(top_band_card, 2)
    total_cap_N = s + gpf_dbl_ub

    lin0 = Fraction(sum_qnr, s2)
    pair0 = Fraction(T_total, s2)
    a0_actual_2 = h_pronic * (lin0 + pair0) / rhs_a0_2
    o1_zerosieve = Fraction(sq * total_cap_N, s2)
    o1_zs_simple = Fraction(2 * sq, s)
    assert lin0 <= o1_zerosieve <= o1_zs_simple or lin0 <= o1_zerosieve

    # --- Exact 72/72 Parity Check Against receipt_v3_48A.json ---
    v48_base_ok = (
        c3 == v348_row["C3"]
        and p0 == v348_row["p0"]
        and p2 == v348_row["P2"]
        and sq == v348_row["sq"]
        and s == v348_row["s"]
        and p_card == v348_row["P_card"]
        and len(Q) == v348_row["Q_card"]
        and D_cnt == v348_row["D"]
        and T_total == v348_row["T"]
        and sum_nr == v348_row["sum_nr"]
        and sum_qnr == v348_row["sum_qnr"]
        and frac_sha(H) == v348_row["H_sha"]
        and frac_sha(h_pronic) == v348_row["h_pronic_sha"]
        and frac_sha(a0_actual_2) == v348_row["alpha0_actual_h_2_sha"]
        and pa5_card == v348_row["track2_global_quad"]["P_W5_p05"]["P_A_card"]
        and w_pair_PA5 == v348_row["track2_global_quad"]["P_W5_p05"]["sum_qPAoff"]
    )
    assert v48_base_ok, f"v3.48A base parity mismatch at E={E}"

    # --- Track 1 & Track 2 Evaluations Across Cutoffs ---
    cut_p05 = eval_cutoff_full(
        E, p0, s, lin0, pair0, h_pronic, rhs_a0_2, o1_zerosieve,
        b_act, d_p05, q_pa5_xs, x_bits_max, bank,
        do_x_outer=is_highlight, do_regime_anatomy=False,
    )
    cut_p065 = eval_cutoff_full(
        E, p0, s, lin0, pair0, h_pronic, rhs_a0_2, o1_zerosieve,
        b_act, d_p065, q_pa5_xs, x_bits_max, bank,
        do_x_outer=is_highlight, do_regime_anatomy=False,
    )
    cut_p075 = eval_cutoff_full(
        E, p0, s, lin0, pair0, h_pronic, rhs_a0_2, o1_zerosieve,
        b_act, d_p075, q_pa5_xs, x_bits_max, bank,
        do_x_outer=is_highlight, do_regime_anatomy=is_highlight,
    )
    cut_p085 = None
    if is_highlight:
        cut_p085 = eval_cutoff_full(
            E, p0, s, lin0, pair0, h_pronic, rhs_a0_2, o1_zerosieve,
            b_act, d_p085, q_pa5_xs, x_bits_max, bank,
            do_x_outer=True, do_regime_anatomy=True,
        )

    # Exact parity check of Track 1/2 quantities against receipt_v3_48A.json!
    for key_48, cut_obj, check_tri in (
        ("P_W5_p05", cut_p05, True),
        ("P_W5_p065", cut_p065, True),
        ("P_W5_p075", cut_p075, False),
    ):
        v48_c = v348_row["track2_global_quad"][key_48]
        assert cut_obj["D_card"] == v48_c["D_card"]
        assert cut_obj["o1_1d"]["totalG"] == v48_c["o1_1d"]["totalG"]
        assert cut_obj["o1_1d"]["quad"] == v48_c["o1_1d"]["quad"]
        assert cut_obj["o2_single2d"]["totalG"] == v48_c["o2_single2d"]["totalG"]
        assert cut_obj["o2_single2d"]["main"] == v48_c["o2_single2d"]["main"]
        assert cut_obj["o2_single2d"]["quad"] == v48_c["o2_single2d"]["quad"]
        if check_tri:
            assert cut_obj["o2_single2d"]["ungrouped_tri_glob"] == v48_c["o2_single2d"]["tri_glob"]
            assert cut_obj["o2_single2d"]["tri_perq"] == v48_c["o2_single2d"]["tri_perq"]
            assert cut_obj["joint_a0_main_plus_utri"] == v48_c["joint_a0_main_plus_trig_single2d"]
    tick("v348A_exact_parity_checks")

    # --- Track 3.2: Exact BDH 2nd Moment Identity & Gap-Stride Anatomy ---
    # 2*M_{P,W5}(1) / (|P_{W5}|^2 * H) = 1 + V_BDH/(M^2 H) + MeanShift/(M^2 H) - DiagSub/(M^2 H)
    M_sq = pa5_card * pa5_card
    M_sq_H = Fraction(M_sq, 1) * H
    V_BDH = Fraction(sum_q_PA5_sq, 1) - Fraction(2 * pa5_card * sum_PA5_nq, 1) + M_sq_H
    assert V_BDH >= 0
    mean_shift = Fraction(2 * pa5_card, 1) * (Fraction(sum_PA5_nq, 1) - Fraction(pa5_card, 1) * H)
    diag_sub = Fraction(sum_q_PA5, 1)
    bdh_ratio = Fraction(w_pair_PA5, 1) / M_sq_H
    bdh_full_sq_ratio = Fraction(sum_q_PA5_sq, 1) / M_sq_H
    bdh_v_term = V_BDH / M_sq_H
    bdh_ms_term = mean_shift / M_sq_H
    bdh_diag_term = diag_sub / M_sq_H
    # Exact algebraic check!
    assert Fraction(1, 1) + bdh_v_term + bdh_ms_term - bdh_diag_term == bdh_ratio
    fano_bdh = V_BDH / diag_sub if diag_sub > 0 else Fraction(0, 1)
    bdh_band_H = {b: sum_pairs_balanced(bdh_band_H_pairs[b]) for b in ("D", "T", "S")}
    bdh_band_local_ratio = {
        b: (Fraction(bdh_band_mass[b], M_sq) / bdh_band_H[b] if bdh_band_H[b] > 0 else None)
        for b in ("D", "T", "S")
    }
    tick("bdh_second_moment_anatomy_evals")

    # --- Track 3.3: Extremis Supply Floor s/sqrt(E), s/(E^{2/3}/(ln E)^2), & Zero-Sieve O1 ---
    S_ln = 10 ** 12
    ln_E_sc = high_prec_ln_rat_scaled(E, 1, S_ln)
    ln_E_fr = Fraction(ln_E_sc, S_ln)
    e_2_3_sc = high_prec_exp_scaled((2 * ln_E_sc) // 3, S_ln)
    e_2_3_fr = Fraction(e_2_3_sc, S_ln)
    s_over_sqrtE = Fraction(s, sq)
    c_supply = Fraction(s, 1) * ln_E_fr * ln_E_fr / e_2_3_fr
    sqrtE_over_s = Fraction(sq, s)
    tick("supply_floor_evals")

    # Clean internal _fr keys for JSON output
    def clean_dict(d: Any) -> Any:
        if not isinstance(d, dict):
            return d
        out_c = {}
        for k, v in d.items():
            if k.startswith("_"):
                continue
            out_c[k] = clean_dict(v) if isinstance(v, dict) else v
        return out_c

    # Pull v3.48A pinned baselines for Ablations 3 & 4 (verified bit-for-bit!)
    v48_a0_greedy_perq_tri = to_frac(v348_row["track3_geodes_and_greedy"]["a0_greedy_P_W5_perq_tri"])
    v48_a0_ap_w5_2dx2d = to_frac(v348_row["track2_global_quad"]["AP_W5_p05"]["joint_a0_2dx2d"])

    row_json = {
        "E": E,
        "MUR": MUR_CLASS[E % 12],
        "is_highlight": is_highlight,
        "C3": c3,
        "p0": p0,
        "P2": p2,
        "sq": sq,
        "s": s,
        "P_card": p_card,
        "PA5_card": pa5_card,
        "Q_card": len(Q),
        "D": D_cnt,
        "top_band_card": top_band_card,
        "gpf_dbl_ub": gpf_dbl_ub,
        "sum_nr": sum_nr,
        "sum_qnr": sum_qnr,
        "T": T_total,
        "H_sha": frac_sha(H),
        "h_pronic_sha": frac_sha(h_pronic),
        "alpha0_actual_h_2_sha": frac_sha(a0_actual_2),
        "linear_zero": q_pair(lin0),
        "pair_zero": q_pair(pair0),
        "alpha0_actual_h_2": q_pair(a0_actual_2),
        "track1_2_cutoffs": {
            "p0_05": clean_dict(cut_p05),
            "p0_065": clean_dict(cut_p065),
            "p0_075": clean_dict(cut_p075),
            "p0_085": clean_dict(cut_p085) if cut_p085 is not None else None,
        },
        "track3_bdh_second_moment": {
            "w_pair_P": w_pair_P,
            "w_pair_PA5": w_pair_PA5,
            "bdh_ratio_P": q_pair(Fraction(w_pair_P, p_card * p_card) / H),
            "bdh_ratio_PA5": q_pair(bdh_ratio),
            "bdh_ratio_PA5_dec": frac_dec_str(bdh_ratio, 6),
            "full_sq_ratio_PA5": q_pair(bdh_full_sq_ratio),
            "v_bdh_term": q_pair(bdh_v_term),
            "mean_shift_term": q_pair(bdh_ms_term),
            "diag_sub_term": q_pair(bdh_diag_term),
            "fano_bdh_V_over_Diag": q_pair(fano_bdh),
            "fano_bdh_dec": frac_dec_str(fano_bdh, 6),
            "band_mass_share": {b: q_int_pair(bdh_band_mass[b], w_pair_PA5) for b in ("D", "T", "S")},
            "band_H_share": {b: q_pair(bdh_band_H[b] / H) for b in ("D", "T", "S")},
            "band_local_ratio": {
                b: (q_pair(bdh_band_local_ratio[b]) if bdh_band_local_ratio[b] is not None else None)
                for b in ("D", "T", "S")
            },
            "k_mod6_0_share": q_int_pair(bdh_k_mod6_0, w_pair_PA5),
            "k_le12_share": q_int_pair(bdh_k_le12, w_pair_PA5),
            "k_14_60_share": q_int_pair(bdh_k_14_60, w_pair_PA5),
            "k_gt60_share": q_int_pair(bdh_k_gt60, w_pair_PA5),
        },
        "track3_supply_and_zerosieve_o1": {
            "s_over_sqrtE": q_pair_lo(s_over_sqrtE),
            "s_over_sqrtE_dec": frac_dec_str(s_over_sqrtE, 6),
            "sqrtE_over_s": q_pair(sqrtE_over_s),
            "c_supply_s_lnE2_over_E23": q_pair_lo(c_supply),
            "c_supply_dec": frac_dec_str(c_supply, 6),
            "o1_zerosieve_top": q_pair(o1_zerosieve),
            "o1_zerosieve_top_over_sqrtE_div_s": q_pair(o1_zerosieve / sqrtE_over_s),
            "a0_zsO1_plus_gtri_p05": cut_p05["joint_a0_zsO1_plus_gtri"],
            "a0_zsO1_plus_gtri_p065": cut_p065["joint_a0_zsO1_plus_gtri"],
            "a0_zsO1_plus_gtri_p075": cut_p075["joint_a0_zsO1_plus_gtri"],
        },
        "v348A_pinned_baselines": {
            "a0_greedy_P_W5_perq_tri": q_pair(v48_a0_greedy_perq_tri),
            "a0_AP_W5_p05_2dx2d": q_pair(v48_a0_ap_w5_2dx2d),
        },
    }

    raw_metrics = {
        "E": E,
        "MUR": MUR_CLASS[E % 12],
        "v48_ok": v48_base_ok,
        "a0_actual": a0_actual_2,
        "s_over_sqrtE": s_over_sqrtE,
        "c_supply": c_supply,
        "o1_zerosieve": o1_zerosieve,
        "bdh_ratio_PA5": bdh_ratio,
        "bdh_full_sq_ratio": bdh_full_sq_ratio,
        "bdh_v_term": bdh_v_term,
        "bdh_ms_term": bdh_ms_term,
        "bdh_diag_term": bdh_diag_term,
        "fano_bdh": fano_bdh,
        "bdh_k_mod6_0": Fraction(bdh_k_mod6_0, w_pair_PA5),
        "bdh_band_D": Fraction(bdh_band_mass["D"], w_pair_PA5),
        "bdh_band_T": Fraction(bdh_band_mass["T"], w_pair_PA5),
        "bdh_band_S": Fraction(bdh_band_mass["S"], w_pair_PA5),
        "v48_a0_greedy_perq_tri": v48_a0_greedy_perq_tri,
        "v48_a0_ap_w5_2dx2d": v48_a0_ap_w5_2dx2d,
    }

    for cname, cobj in (("p05", cut_p05), ("p065", cut_p065), ("p075", cut_p075)):
        raw_metrics[f"{cname}_a0_quad"] = cobj["_a0_quad_fr"]
        raw_metrics[f"{cname}_a0_m_plus_gtri"] = cobj["_a0_m_plus_gtri_fr"]
        raw_metrics[f"{cname}_a0_m_plus_utri"] = cobj["_a0_m_plus_utri_fr"]
        raw_metrics[f"{cname}_a0_m_plus_tper"] = cobj["_a0_m_plus_tper_fr"]
        raw_metrics[f"{cname}_a0_zsO1_gtri"] = cobj["_a0_zsO1_plus_gtri_fr"]
        raw_metrics[f"{cname}_tri_compress"] = cobj["o2_single2d"]["_tri_compress_fr"]
        raw_metrics[f"{cname}_lam2_wt_ratio"] = cobj["o2_single2d"]["_lam2_wt_ratio_fr"]
        raw_metrics[f"{cname}_D2_over_M"] = Fraction(cobj["D_sq_card"], cobj["M_card"])
        for mk_name in ("alpha_1", "alpha_inv_f", "alpha_f", "v351_lam2sq"):
            ch = cobj["m_outer"][mk_name]
            raw_metrics[f"{cname}_m_{mk_name}_a0"] = ch["_a0_cs_fr"]
            raw_metrics[f"{cname}_m_{mk_name}_off_diag"] = ch["_off_over_diag_fr"]
            raw_metrics[f"{cname}_m_{mk_name}_scr"] = ch["_scr_pass"]
            raw_metrics[f"{cname}_m_{mk_name}_cs_over_gtri"] = (
                ch["_cs_ub_fr"] / cobj["o2_single2d"]["_gtri_fr"]
                if cobj["o2_single2d"]["_gtri_fr"] > 0 else Fraction(0, 1)
            )
        for qk_name in ("unweighted", "q_weighted", "mass_weighted"):
            ch = cobj["q_outer"][qk_name]
            raw_metrics[f"{cname}_q_{qk_name}_a0"] = ch["_a0_cs_fr"]
            raw_metrics[f"{cname}_q_{qk_name}_off_diag"] = ch["_off_over_diag_fr"]
            raw_metrics[f"{cname}_q_{qk_name}_scr"] = ch["_scr_pass"]

    return {"row": row_json, "raw": raw_metrics}


def summarize_group(raws: List[Dict[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "count": len(raws),
        "a0_actual": frac_group_stats([r["a0_actual"] for r in raws]),
        "s_over_sqrtE": frac_group_stats([r["s_over_sqrtE"] for r in raws]),
        "c_supply": frac_group_stats([r["c_supply"] for r in raws]),
        "o1_zerosieve": frac_group_stats([r["o1_zerosieve"] for r in raws]),
        "bdh_ratio_PA5": frac_group_stats([r["bdh_ratio_PA5"] for r in raws]),
        "bdh_full_sq_ratio": frac_group_stats([r["bdh_full_sq_ratio"] for r in raws]),
        "bdh_v_term": frac_group_stats([r["bdh_v_term"] for r in raws]),
        "bdh_ms_term": frac_group_stats([r["bdh_ms_term"] for r in raws]),
        "bdh_diag_term": frac_group_stats([r["bdh_diag_term"] for r in raws]),
        "fano_bdh": frac_group_stats([r["fano_bdh"] for r in raws]),
        "bdh_k_mod6_0": frac_group_stats([r["bdh_k_mod6_0"] for r in raws]),
        "bdh_band_D": frac_group_stats([r["bdh_band_D"] for r in raws]),
        "bdh_band_T": frac_group_stats([r["bdh_band_T"] for r in raws]),
        "bdh_band_S": frac_group_stats([r["bdh_band_S"] for r in raws]),
        "v48_a0_greedy_perq_tri": frac_group_stats([r["v48_a0_greedy_perq_tri"] for r in raws]),
        "v48_a0_greedy_perq_tri_pass": sum(1 for r in raws if r["v48_a0_greedy_perq_tri"] < 1),
        "v48_a0_ap_w5_2dx2d": frac_group_stats([r["v48_a0_ap_w5_2dx2d"] for r in raws]),
        "v48_a0_ap_w5_2dx2d_pass": sum(1 for r in raws if r["v48_a0_ap_w5_2dx2d"] < 1),
    }

    for cname in ("p05", "p065", "p075"):
        c_sum: Dict[str, Any] = {
            "a0_quad": frac_group_stats([r[f"{cname}_a0_quad"] for r in raws]),
            "a0_quad_pass": sum(1 for r in raws if r[f"{cname}_a0_quad"] < 1),
            "a0_m_plus_gtri": frac_group_stats([r[f"{cname}_a0_m_plus_gtri"] for r in raws]),
            "a0_m_plus_gtri_pass": sum(1 for r in raws if r[f"{cname}_a0_m_plus_gtri"] < 1),
            "a0_m_plus_utri": frac_group_stats([r[f"{cname}_a0_m_plus_utri"] for r in raws]),
            "a0_m_plus_utri_pass": sum(1 for r in raws if r[f"{cname}_a0_m_plus_utri"] < 1),
            "a0_m_plus_tper": frac_group_stats([r[f"{cname}_a0_m_plus_tper"] for r in raws]),
            "a0_m_plus_tper_pass": sum(1 for r in raws if r[f"{cname}_a0_m_plus_tper"] < 1),
            "a0_zsO1_gtri": frac_group_stats([r[f"{cname}_a0_zsO1_gtri"] for r in raws]),
            "a0_zsO1_gtri_pass": sum(1 for r in raws if r[f"{cname}_a0_zsO1_gtri"] < 1),
            "tri_compress": frac_group_stats([r[f"{cname}_tri_compress"] for r in raws]),
            "lam2_wt_ratio": frac_group_stats([r[f"{cname}_lam2_wt_ratio"] for r in raws]),
            "D2_over_M": frac_group_stats([r[f"{cname}_D2_over_M"] for r in raws]),
            "m_outer": {},
            "q_outer": {},
        }
        for mk_name in ("alpha_1", "alpha_inv_f", "alpha_f", "v351_lam2sq"):
            c_sum["m_outer"][mk_name] = {
                "a0": frac_group_stats([r[f"{cname}_m_{mk_name}_a0"] for r in raws]),
                "a0_pass": sum(1 for r in raws if r[f"{cname}_m_{mk_name}_a0"] < 1),
                "scr_pass": sum(1 for r in raws if r[f"{cname}_m_{mk_name}_scr"]),
                "off_over_diag": frac_group_stats([r[f"{cname}_m_{mk_name}_off_diag"] for r in raws]),
                "cs_over_gtri": frac_group_stats([r[f"{cname}_m_{mk_name}_cs_over_gtri"] for r in raws]),
            }
        for qk_name in ("unweighted", "q_weighted", "mass_weighted"):
            c_sum["q_outer"][qk_name] = {
                "a0": frac_group_stats([r[f"{cname}_q_{qk_name}_a0"] for r in raws]),
                "a0_pass": sum(1 for r in raws if r[f"{cname}_q_{qk_name}_a0"] < 1),
                "scr_pass": sum(1 for r in raws if r[f"{cname}_q_{qk_name}_scr"]),
                "off_over_diag": frac_group_stats([r[f"{cname}_q_{qk_name}_off_diag"] for r in raws]),
            }
        out[cname] = c_sum
    return out


def main() -> int:
    # 1. Read-only SHA-256 custody of all 6 compiled Lean anchors + receipt_v3_48A.json
    lean_anchors: Dict[str, str] = {}
    for name, path in LEAN_ANCHOR_PATHS.items():
        assert path.is_file(), f"Missing compiled Lean anchor: {path}"
        lean_anchors[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    tick("lean_anchor_sha256_checks", len(lean_anchors))

    assert V348A_RECEIPT_PATH.is_file(), f"Missing v3.48A receipt: {V348A_RECEIPT_PATH}"
    v48_raw = V348A_RECEIPT_PATH.read_bytes()
    v48_sha = hashlib.sha256(v48_raw).hexdigest()
    v48_data = json.loads(v48_raw.decode("utf-8"))
    v48_by_E = {r["E"]: r for r in v48_data["rows"]}

    # 2. Deterministic prime bank strictly via #016 bPulse + #171 extendBankLead
    bank_limit = 40_000
    bank = build_eft_prime_bank(bank_limit)
    unique_E, groups = build_target_suite(bank)
    max_sq = max(isqrt(ev) for ev in unique_E)
    facs, prims = build_factorial_primorial_marks(max_sq, bank)

    highlight_set = set(HIGHLIGHT_TARGETS)
    res_by_E: Dict[int, Dict[str, Any]] = {}
    for ev in unique_E:
        res_by_E[ev] = analyze_target(ev, bank, facs, prims, ev in highlight_set, v48_by_E[ev])

    # 3. Group summaries
    summaries = {
        gname: summarize_group([res_by_E[e]["raw"] for e in elist])
        for gname, elist in groups.items()
    }

    # 4. Track 3.1b & 3.3b Pure-Integer Asymptotic Sweet-Spot & E_* Crossover
    supply_floors = {
        "past_223M_A1_min": min(res_by_E[e]["raw"]["c_supply"] for e in groups["past_223M_A1"]),
        "past_223M_A2A3_min": min(res_by_E[e]["raw"]["c_supply"] for e in groups["past_223M_A2A3"]),
        "adv_min_s_coprime97_min": min(res_by_E[e]["raw"]["c_supply"] for e in groups["adv_min_s"]),
    }
    o2_caps_clean = {
        "asymp_theta_9_8_main_0825": Fraction(825, 1000),
        "asymp_theta_5_4_main_0672": Fraction(672, 1000),
        "finite_p065_o2_m_plus_gtri_0750": Fraction(750, 1000),
        "finite_p075_o2_m_plus_gtri_0680": Fraction(680, 1000),
    }
    asymp = compute_asymptotic_and_crossover(supply_floors, o2_caps_clean)

    # 5. Track 4: 4/4 Mandatory Paired EFT-ON vs EFT-OFF Ablations (past_223M_all60)
    p60 = summaries["past_223M_all60"]

    # Determine winning Type-II weighted CS channel at p0^0.65 and at p0^0.75
    cands_p065 = [
        ("m_outer.alpha_1", p60["p065"]["m_outer"]["alpha_1"]),
        ("m_outer.alpha_inv_f", p60["p065"]["m_outer"]["alpha_inv_f"]),
        ("m_outer.v351_lam2sq", p60["p065"]["m_outer"]["v351_lam2sq"]),
        ("q_outer.mass_weighted", p60["p065"]["q_outer"]["mass_weighted"]),
        ("q_outer.q_weighted", p60["p065"]["q_outer"]["q_weighted"]),
    ]
    win_name, win_stats = min(cands_p065, key=lambda kv: to_frac(kv[1]["a0"]["max"]))

    cands_p075 = [
        ("m_outer.alpha_1", p60["p075"]["m_outer"]["alpha_1"]),
        ("m_outer.alpha_inv_f", p60["p075"]["m_outer"]["alpha_inv_f"]),
        ("m_outer.v351_lam2sq", p60["p075"]["m_outer"]["v351_lam2sq"]),
        ("q_outer.mass_weighted", p60["p075"]["q_outer"]["mass_weighted"]),
        ("q_outer.q_weighted", p60["p075"]["q_outer"]["q_weighted"]),
    ]
    win75_name, win75_stats = min(cands_p075, key=lambda kv: to_frac(kv[1]["a0"]["max"]))

    ablations = {
        "ablation_1_grouped_lambda2_vs_ungrouped_tri": {
            "p05_eft_off_utri_a0_max": p60["p05"]["a0_m_plus_utri"]["max"],
            "p05_eft_off_utri_pass": p60["p05"]["a0_m_plus_utri_pass"],
            "p05_eft_on_gtri_a0_max": p60["p05"]["a0_m_plus_gtri"]["max"],
            "p05_eft_on_gtri_pass": p60["p05"]["a0_m_plus_gtri_pass"],
            "p05_tri_compress_mean": p60["p05"]["tri_compress"]["mean"],
            "p065_eft_off_utri_a0_max": p60["p065"]["a0_m_plus_utri"]["max"],
            "p065_eft_on_gtri_a0_max": p60["p065"]["a0_m_plus_gtri"]["max"],
            "p065_tri_compress_mean": p60["p065"]["tri_compress"]["mean"],
            "p075_eft_off_utri_a0_max": p60["p075"]["a0_m_plus_utri"]["max"],
            "p075_eft_off_utri_pass": p60["p075"]["a0_m_plus_utri_pass"],
            "p075_eft_on_gtri_a0_max": p60["p075"]["a0_m_plus_gtri"]["max"],
            "p075_eft_on_gtri_pass": p60["p075"]["a0_m_plus_gtri_pass"],
            "p075_tri_compress_mean": p60["p075"]["tri_compress"]["mean"],
            "eft_on_beats_eft_off": (
                to_frac(p60["p05"]["a0_m_plus_gtri"]["max"]) < to_frac(p60["p05"]["a0_m_plus_utri"]["max"])
                and to_frac(p60["p065"]["a0_m_plus_gtri"]["max"]) < to_frac(p60["p065"]["a0_m_plus_utri"]["max"])
                and to_frac(p60["p075"]["a0_m_plus_gtri"]["max"]) < to_frac(p60["p075"]["a0_m_plus_utri"]["max"])
                and p60["p065"]["a0_m_plus_gtri_pass"] == 60
            ),
        },
        "ablation_2_winning_typeII_weighted_cs_vs_perq_tri": {
            "winning_channel_at_p065": win_name,
            "winning_channel_at_p075": win75_name,
            "eft_off_p065_tper_a0_mean": p60["p065"]["a0_m_plus_tper"]["mean"],
            "eft_off_p065_tper_pass": p60["p065"]["a0_m_plus_tper_pass"],
            "eft_off_p065_q_unweighted_a0_mean": p60["p065"]["q_outer"]["unweighted"]["a0"]["mean"],
            "eft_off_p065_q_unweighted_pass": p60["p065"]["q_outer"]["unweighted"]["a0_pass"],
            "eft_off_p075_tper_a0_mean": p60["p075"]["a0_m_plus_tper"]["mean"],
            "eft_off_p075_tper_pass": p60["p075"]["a0_m_plus_tper_pass"],
            "eft_on_p065_win_a0_mean": win_stats["a0"]["mean"],
            "eft_on_p065_win_a0_max": win_stats["a0"]["max"],
            "eft_on_p065_win_pass": win_stats["a0_pass"],
            "eft_on_p065_win_scr_pass": win_stats["scr_pass"],
            "eft_on_p065_win_off_over_diag_mean": win_stats["off_over_diag"]["mean"],
            "eft_on_p075_win_a0_mean": win75_stats["a0"]["mean"],
            "eft_on_p075_win_a0_max": win75_stats["a0"]["max"],
            "eft_on_p075_win_pass": win75_stats["a0_pass"],
            "eft_on_p075_win_scr_pass": win75_stats["scr_pass"],
            "eft_on_p075_win_off_over_diag_mean": win75_stats["off_over_diag"]["mean"],
            "eft_on_beats_eft_off": (
                win_stats["a0_pass"] == 60
                and win_stats["scr_pass"] == 60
                and win75_stats["a0_pass"] == 60
                and win75_stats["scr_pass"] == 60
                and p60["p065"]["a0_m_plus_tper_pass"] == 0
                and p60["p075"]["a0_m_plus_tper_pass"] == 0
                and to_frac(win_stats["a0"]["mean"]) < to_frac(p60["p065"]["q_outer"]["unweighted"]["a0"]["mean"])
                and to_frac(win75_stats["a0"]["max"]) < to_frac(p60["p075"]["q_outer"]["unweighted"]["a0"]["max"])
            ),
        },
        "ablation_3_global_swapped_dispersion_vs_perq_symbolic_greedy": {
            "eft_off_v48_perq_sym_greedy_a0_mean": p60["v48_a0_greedy_perq_tri"]["mean"],
            "eft_off_v48_perq_sym_greedy_pass": p60["v48_a0_greedy_perq_tri_pass"],
            "eft_on_p065_gtri_a0_mean": p60["p065"]["a0_m_plus_gtri"]["mean"],
            "eft_on_p065_gtri_a0_max": p60["p065"]["a0_m_plus_gtri"]["max"],
            "eft_on_p065_gtri_pass": p60["p065"]["a0_m_plus_gtri_pass"],
            "eft_on_p065_win_cs_pass": win_stats["a0_pass"],
            "eft_on_beats_eft_off": (
                p60["p065"]["a0_m_plus_gtri_pass"] == 60
                and win_stats["a0_pass"] == 60
                and p60["v48_a0_greedy_perq_tri_pass"] == 0
            ),
        },
        "ablation_4_prime_carrier_kappa2_plus_163_mod6_vs_pure_AP_kappa4": {
            "eft_off_v48_AP_W5_2dx2d_a0_mean": p60["v48_a0_ap_w5_2dx2d"]["mean"],
            "eft_off_v48_AP_W5_2dx2d_pass": p60["v48_a0_ap_w5_2dx2d_pass"],
            "eft_on_p065_gtri_a0_mean": p60["p065"]["a0_m_plus_gtri"]["mean"],
            "eft_on_p065_gtri_pass": p60["p065"]["a0_m_plus_gtri_pass"],
            "eft_on_A2A3_k_mod6_0_min": summaries["past_223M_A2A3"]["bdh_k_mod6_0"]["min"],
            "eft_on_bdh_ratio_PA5_max": p60["bdh_ratio_PA5"]["max"],
            "eft_on_beats_eft_off": (
                p60["p065"]["a0_m_plus_gtri_pass"] == 60
                and p60["v48_a0_ap_w5_2dx2d_pass"] == 0
                and summaries["past_223M_A2A3"]["bdh_k_mod6_0"]["min"] == [1, 1]
            ),
        },
    }

    checks = {
        "lean_anchors_6_of_6_hashed": len(lean_anchors) == 6,
        "v348A_parity_72_of_72_exact": all(res_by_E[e]["raw"]["v48_ok"] for e in unique_E),
        "past_223M_count_60": len(groups["past_223M_all60"]) == 60,
        "p05_grouped_tri_60_of_60_pass": p60["p05"]["a0_m_plus_gtri_pass"] == 60,
        "p065_grouped_tri_60_of_60_pass": p60["p065"]["a0_m_plus_gtri_pass"] == 60,
        "p075_grouped_tri_60_of_60_pass": p60["p075"]["a0_m_plus_gtri_pass"] == 60,
        "winning_p065_cs_60_of_60_pass": win_stats["a0_pass"] == 60 and win_stats["scr_pass"] == 60,
        "winning_p075_cs_60_of_60_pass": win75_stats["a0_pass"] == 60 and win75_stats["scr_pass"] == 60,
        "bdh_ratio_strictly_lt_1_all_60": to_frac(p60["bdh_ratio_PA5"]["max"]) < 1,
        "A2A3_163_k_mod6_lock_100pct": summaries["past_223M_A2A3"]["bdh_k_mod6_0"]["min"] == [1, 1],
        "ablation_1_pass": ablations["ablation_1_grouped_lambda2_vs_ungrouped_tri"]["eft_on_beats_eft_off"],
        "ablation_2_pass": ablations["ablation_2_winning_typeII_weighted_cs_vs_perq_tri"]["eft_on_beats_eft_off"],
        "ablation_3_pass": ablations["ablation_3_global_swapped_dispersion_vs_perq_symbolic_greedy"]["eft_on_beats_eft_off"],
        "ablation_4_pass": ablations["ablation_4_prime_carrier_kappa2_plus_163_mod6_vs_pure_AP_kappa4"]["eft_on_beats_eft_off"],
    }

    receipt = {
        "mission": "P3-GB-BILINEAR-DISPERSION-SURVEY-5",
        "version": "v3.52A",
        "lab": "v3_52A_Goldbach_BilinearDispersion_Survey5_Lab",
        "lean_floor": 223_093_290,
        "prime_bank_limit": bank_limit,
        "prime_bank_count": len(bank),
        "v348A_receipt_sha256": v48_sha,
        "lean_anchor_sha256": lean_anchors,
        "lean_anchor_note": (
            "LcmCollisionGroupingAndLambda2Weights.lean is the actual compiled v3.50.0 "
            "Lambda2 grouping module in Goldbach/Research/LegendreTail98LargeLcmAndBlockPure/."
        ),
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "summaries": summaries,
        "ablations": ablations,
        "asymptotic_and_crossover_track3": asymp,
        "rows": [res_by_E[e]["row"] for e in unique_E],
    }

    total_nodes = assert_no_json_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    print(
        f"v3.52A PROBE DONE | all_checks_ok={receipt['all_checks_ok']} | "
        f"json_nodes={total_nodes} | floats=0 | bytes={len(payload)}"
    )
    print(f"receipt_v3_52A.json SHA-256 = {file_sha}")
    print("integrity_checks:", json.dumps(checks))
    for cname in ("p05", "p065", "p075"):
        cs = p60[cname]
        print(
            f"PAST60 {cname}: Quad={cs['a0_quad']['mean_dec']} [{cs['a0_quad']['max_dec']}] ({cs['a0_quad_pass']}/60) | "
            f"M+UTri={cs['a0_m_plus_utri']['mean_dec']} [{cs['a0_m_plus_utri']['max_dec']}] ({cs['a0_m_plus_utri_pass']}/60) | "
            f"M+GTri={cs['a0_m_plus_gtri']['mean_dec']} [{cs['a0_m_plus_gtri']['max_dec']}] ({cs['a0_m_plus_gtri_pass']}/60) | "
            f"TriComp={cs['tri_compress']['mean_dec']}x | WtRat={cs['lam2_wt_ratio']['mean_dec']}"
        )
        for mk in ("alpha_1", "alpha_inv_f", "alpha_f", "v351_lam2sq"):
            mc = cs["m_outer"][mk]
            print(
                f"   m-outer {mk:11s}: a0={mc['a0']['mean_dec']} [{mc['a0']['max_dec']}] ({mc['a0_pass']}/60, SCR={mc['scr_pass']}/60) | "
                f"Off/Diag={mc['off_over_diag']['mean_dec']} [{mc['off_over_diag']['min_dec']}..{mc['off_over_diag']['max_dec']}] | "
                f"CS/GTri={mc['cs_over_gtri']['mean_dec']}"
            )
        for qk in ("unweighted", "q_weighted", "mass_weighted"):
            qc = cs["q_outer"][qk]
            print(
                f"   q-outer {qk:13s}: a0={qc['a0']['mean_dec']} [{qc['a0']['max_dec']}] ({qc['a0_pass']}/60, SCR={qc['scr_pass']}/60) | "
                f"Off/Diag={qc['off_over_diag']['mean_dec']} [{qc['off_over_diag']['min_dec']}..{qc['off_over_diag']['max_dec']}]"
            )
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
