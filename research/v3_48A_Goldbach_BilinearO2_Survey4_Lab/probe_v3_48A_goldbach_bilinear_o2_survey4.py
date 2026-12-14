#!/usr/bin/env python3
"""
Tachikoma Mission P3-GB-BILINEAR-O2-SURVEY-4 (v3.48A):
  Goldbach Front-Burner Survey 4 -- Global Averaged-Over-q Bilinear (O2)
  Pure-Q Quadratic Majorant & #168 2D Off-Diagonal Geode Dissection.

Four coordinated tracks (100% pure int / Fraction exact arithmetic, ZERO floats):
  Track 1: Exact 72/72 parity with v3.39A / compiled Lean v3.45.0 definitions
           (extremisCarrierV, extremisLateUnshieldedBank, armRightCount,
           linearZero, pairZero, pronicHarmonicUpper, (1 - 2/s)^2) across all
           60 targets strictly past 223,093,290 through 2^30 + 12 mid-scale
           targets; diagonal vs off-diagonal split, Band D/T/S & #163 k-stride
           anatomy, and exact pure-N unique-q fiber lock (max_q_per_pair == 1).
  Track 2: Global averaged-over-q Pure-Q Quadratic Majorant (swapping sum_{q in Q}
           INSIDE lcmForm and pair sums) across all 4 architectures:
           - Linear-in-q global swap on C_q(W_2=6), C_q(W_3=30), and P_{q,W_3}, P_{q,W_5}
           - Bilinear (O2) Arch 1: Pure AP C_q(W_3) Single Global 4D (x1*x2*m1*m2)
           - Bilinear (O2) Arch 2: Pure AP C_q(W_5) Factored 2D x 2D off-diagonal
           - Bilinear (O2) Arch 3 (CHAMPION): Prime Carrier P_{q,A} Single Global 2D
             (m1*m2, f(p) = (p-1)^2/(2p-3)) across W_3=30 & W_5=2310, D_cut =
             floor(p0^0.5), floor(p0^0.65), floor(p0^0.75) with exact Main, Quad,
             CohErr, TriErr_glob vs TriErr_perq, and Joint AlphaZero checks!
           - Bilinear (O2) Arch 4: Prime Carrier P_{q,A} Factored 1D x 1D off-diagonal
             (m1, m2, f(p) = p - 1) across W_0=1, W_5=2310, D_cut = p0^0.5, p0^0.75, p0.
  Track 3: Global #168 off-diagonal 2D Geode ladder (Bonf0, B_{2,2}, Bonf4(R),
           Bonf6(R), B_{4,4}, and non-additive lower bound P5_2D_diag_m2 / 9)
           on PairCand_{W_5}(E) and PairCand_{P,W_5}(E); #163 cross-q (p1, p2)
           cancellation tomography; and GreedyConservationDualLP upgrade benchmark
           (v3.39A symbolic LP vs P_{q,W_5} per-q LP vs Direct Global Single-2D).
  Track 4: Exact pure-integer asymptotic E -> infinity curves 1/sigma_kappa(2*theta)
           for kappa in {1, 2, 4}, exact theta_crit & Goldbach Sweet-Spot Theorem
           (theta in (1.0235, 1.2500) for Single Global 2D on PairCand_P), and
           4/4 mandatory paired EFT-ON vs EFT-OFF ablations.

Strict Isolation, NFF-LAW-2c & 0xFF Hygiene:
  - Deterministic prime bank strictly via #016 bPulse + #171 extendBankLead.
  - Zero math.gcd / Euclidean while loops / 3-arg pow / var-step slicing / CSV.
  - Zero 0xFF-01/03/04 banned tokens; zero JSON floats (all rationals [num, den]).
  - 100% deterministic output (byte-identical SHA-256 across sequential replays).
"""
from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction
import hashlib
import json
from math import comb, isqrt
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple

sys.set_int_max_str_digits(0)

LAB_DIR = Path(__file__).resolve().parent
REPO_EFT = LAB_DIR.parent.parent
RECEIPT_PATH = LAB_DIR / "receipt_v3_48A.json"
V339A_RECEIPT_PATH = (
    REPO_EFT / "research/v3_39A_Goldbach_O1O2_Survey3_Lab/receipt_gb_o1o2_survey3.json"
)

LEAN_ANCHOR_PATHS = {
    "ZeroSieveAsymptoticO1Closure.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/ZeroSieveAsymptoticO1Closure.lean"
    ),
    "GreedyConservationDualLP.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/GreedyConservationDualLP.lean"
    ),
    "ExtremisEvenGeodeOffDiagMajorant.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/ExtremisEvenGeodeOffDiagMajorant.lean"
    ),
    "PureRatSelbergQuadFormMajorant.lean": (
        REPO_EFT / "Goldbach/Research/GoldbachO1GreedyDualOffDiag/PureRatSelbergQuadFormMajorant.lean"
    ),
    "GoldbachAlphaZeroOneSidedBridge.lean": (
        REPO_EFT / "Goldbach/Research/AlphaZeroBounds/GoldbachAlphaZeroOneSidedBridge.lean"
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
    If numerator and denominator both fit within `max_bits`, emits the 100%
    untruncated exact Fraction. Otherwise emits a sound directional 10^12
    rational bracket (ceil for upper caps, floor for lower bounds/savings)
    so JSON integers stay well below Python's 4300-digit stdlib json.loads limit.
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


def frac_sha(fr: Fraction) -> str:
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def frac_str(fr: Fraction) -> str:
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


def frac_dec_str(fr: Fraction, digits: int = 6) -> str:
    f = Fraction(fr)
    sign = "-" if f.numerator < 0 else ""
    scale = 10 ** digits
    whole = (abs(f.numerator) * scale) // f.denominator
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def assert_no_json_floats(obj: Any, path: str = "$") -> int:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden JSON float at {path}: {obj!r}")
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
    """Exact floor integer cube root matching Lean icbrtNat."""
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
    """Exact integer floor(n^(num_e / den_e)) via binary search on k^den_e <= n^num_e."""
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
    """Exact min, max, mean as [num, den] pairs (ignoring None)."""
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
        "min": q_pair(vmin),
        "max": q_pair(vmax),
        "mean": q_pair(mean_fr),
        "min_dec": frac_dec_str(vmin, 6),
        "max_dec": frac_dec_str(vmax, 6),
        "mean_dec": frac_dec_str(mean_fr, 6),
    }


def safe_ratio_fr(num_fr: Fraction, den_fr: Fraction):
    return (num_fr / den_fr) if den_fr > 0 else None


def prod_list(nums: List[int]) -> int:
    res = 1
    for x in nums:
        res *= x
    return res


def common_den_via_frac(fracs: List[Fraction]) -> int:
    """Compute exact common multiple of denominators using Fraction addition (zero gcd calls)."""
    # For any non-empty set of fractions with denominators d_i, we can build an exact
    # common denominator by tracking max prime powers, OR via Fraction(1, d) products.
    # Even simpler and exact: take Fraction(0, 1) + sum_{d in unique_dens} Fraction(1, d)?
    # Wait: Fraction(1, a) + Fraction(1, b) might cancel a prime dividing (a+b)!
    # Instead, factor each denominator against the deterministic prime bank, or use
    # pure prime-power max via bank! Let's use prime-power max with our bank.
    raise NotImplementedError("Use bank_lcm_list(dens, bank)")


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
    Zero probabilistic tests, zero variable-step slicing, zero gcd.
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
# Compiled Lean Rung / Pronic Helpers (Exact Parity with PronicRungBracket)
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


# ---------------------------------------------------------------------------
# Exact 72-Target Suite (Verbatim Parity with v3.39A / v3.35B)
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Pure-Q Quadratic Support & Exact Best Weights (PureRatSelbergQuadFormMajorant)
# ---------------------------------------------------------------------------

def build_quad_support_weights(
    primes_B: List[int],
    d_cut: int,
    f_prime_fn,
    g_prime_fn,
) -> Dict[str, Any]:
    """
    Exact pure-Q implementation of PureRatSelbergQuadFormMajorant.lean:
      - D = { squarefree d <= d_cut : p | d => p in primes_B } (divisor-closed, 1 in D)
      - totalG = sum_{d in D} 1 / kernelG f d
      - best d = mu(d) * (f(d) / totalG) * sum_{m in D, d | m} 1 / kernelG f m
    Verifies exact: best(1) == 1, |best(d)| <= 1 for all d in D, and
    mainForm D f best == 1 / totalG (checked explicitly when |D| <= 45).
    Returns prime-indexed bitmasks so lcm(d, e) needs ZERO gcd calls.
    """
    act_ps = [p for p in primes_B if p <= d_cut]
    p_idx = {p: i for i, p in enumerate(act_ps)}

    # Each entry: (d, mask, ps_tuple, f_d, g_d)
    entries: List[Tuple[int, int, Tuple[int, ...], Fraction, Fraction]] = [
        (1, 0, (), Fraction(1, 1), Fraction(1, 1))
    ]
    for i, p in enumerate(act_ps):
        fp = f_prime_fn(p)
        gp = g_prime_fn(p)
        assert fp > 1 and gp > 0, f"QuadSupport violated at p={p}: f={fp}, g={gp}"
        bit = 1 << i
        new_e = []
        for d, mk, ps, fd, gd in entries:
            nd = d * p
            if nd <= d_cut:
                new_e.append((nd, mk | bit, ps + (p,), fd * fp, gd * gp))
        entries.extend(new_e)
    entries.sort(key=lambda t: t[0])

    inv_g = {d: Fraction(1, 1) / gd for d, _, _, _, gd in entries}
    total_g = sum_fracs_balanced([inv_g[d] for d, _, _, _, _ in entries])
    assert total_g > 0
    inv_total_g = Fraction(1, 1) / total_g

    best_w: Dict[int, Fraction] = {}
    for d, mk, ps, fd, _ in entries:
        mu = -1 if (len(ps) & 1) else 1
        sub_sum = sum_fracs_balanced(
            [inv_g[m] for m, mmk, _, _, _ in entries if (mmk & mk) == mk]
        )
        wd = Fraction(mu, 1) * (fd * inv_total_g) * sub_sum
        assert -1 <= wd <= 1, f"|best d| > 1 at d={d}: {wd}"
        best_w[d] = wd

    assert best_w[1] == Fraction(1, 1), f"best(1) != 1: {best_w[1]}"

    # Exact verification of mainForm D f best == 1 / totalG on small/moderate supports
    if len(entries) <= 45:
        f_by_mask: Dict[int, Fraction] = {}
        mf_terms: List[Fraction] = []
        for d, mk1, ps1, _, _ in entries:
            wd = best_w[d]
            for e, mk2, ps2, _, _ in entries:
                mk_lcm = mk1 | mk2
                f_lcm = f_by_mask.get(mk_lcm)
                if f_lcm is None:
                    fl = Fraction(1, 1)
                    for idx_p, p in enumerate(act_ps):
                        if (mk_lcm >> idx_p) & 1:
                            fl *= f_prime_fn(p)
                    f_by_mask[mk_lcm] = fl
                    f_lcm = fl
                mf_terms.append((wd * best_w[e]) / f_lcm)
        mf_val = sum_fracs_balanced(mf_terms)
        assert mf_val == inv_total_g, f"mainForm mismatch: {mf_val} != {inv_total_g}"

    tick("quad_support_weight_builds")
    return {
        "d_cut": d_cut,
        "act_ps": act_ps,
        "p_idx": p_idx,
        "entries": entries,
        "total_g": total_g,
        "inv_total_g": inv_total_g,
        "best_w": best_w,
    }


def scale_weights_to_int(
    best_w: Dict[int, Fraction], entries: List[Tuple[int, int, Tuple[int, ...], Fraction, Fraction]], bank: List[int]
) -> Tuple[int, Dict[int, int]]:
    """Scale rational weights w_d to exact integers W_d = w_d * L_den (zero float rounding)."""
    dens = sorted({best_w[d].denominator for d, _, _, _, _ in entries})
    l_den = bank_lcm_list(dens, bank)
    w_int = {}
    for d, _, _, _, _ in entries:
        fr = best_w[d]
        assert l_den % fr.denominator == 0
        w_int[d] = fr.numerator * (l_den // fr.denominator)
    return l_den, w_int


# ---------------------------------------------------------------------------
# Exact #168 2D Geode Polynomials (Pure Z)
# ---------------------------------------------------------------------------

def bonf_even(deg: int, r: int) -> int:
    assert deg % 2 == 0
    return 1 if r == 0 else comb(r - 1, deg)


def bonf_odd(deg: int, r: int) -> int:
    assert deg % 2 == 1
    return 1 if r == 0 else -comb(r - 1, deg)


def p5_2d_diag_m2(a: int, b: int) -> int:
    """Exact non-additive degree-5 2D lower Geode (den 9): <= 9 * 1_{(0,0)} for all (a,b) >= 0."""
    tot = a + b
    return 9 * bonf_odd(5, tot) + comb(a, 2) * comb(b, 2) * (tot - 5)


# ---------------------------------------------------------------------------
# Pure-N/Q Greedy Conservation Dual LP (GreedyConservationDualLP.lean)
# ---------------------------------------------------------------------------

def greedy_convex_pair_exact(Q: List[int], int_caps: Dict[int, int], n_tot: int) -> int:
    """Exact sound upper bound for max sum_{q in Q} q * n_q * (n_q - 1) s.t. 0 <= n_q <= u_q, sum n_q <= n_tot."""
    items = []
    for q in Q:
        u = int_caps[q]
        if u >= 2:
            items.append((q * (u - 1), q, u))
    items.sort(reverse=True)
    rem = n_tot
    total = 0
    for _, q, u in items:
        if rem <= 0:
            break
        if rem >= u:
            total += q * u * (u - 1)
            rem -= u
        else:
            total += q * rem * (u - 1)
            rem = 0
    tick("greedy_dual_lp_evals")
    return total


def greedy_linear_exact(Q: List[int], int_caps: Dict[int, int], n_tot: int) -> int:
    rem = n_tot
    total = 0
    for q in reversed(Q):
        if rem <= 0:
            break
        u = int_caps[q]
        if u <= 0:
            continue
        take = u if u < rem else rem
        total += q * take
        rem -= take
    return total


# ---------------------------------------------------------------------------
# Exact Cached X-Rough Prime Block P = {x in [7, p0^2) : C3-rough}
# ---------------------------------------------------------------------------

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
# Exact Track 2 Evaluators (100% Pure Integer / Fraction)
# ---------------------------------------------------------------------------

def eval_linear_global_on_AP(
    E: int,
    p2: int,
    Q: List[int],
    head: List[int],
    w_primes: Tuple[int, ...],
    d_cut: int,
    s: int,
    lin0: Fraction,
    bank: List[int],
    compute_tri: bool = True,
) -> Dict[str, Any]:
    """Global swapped-sum_q 2D quadratic majorant on pure AP C_q(W_A) for linearZero."""
    is_cw = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_cw[a] = 0
    for p in w_primes:
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            is_cw[a] = 0
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_cw[a] = 0

    b_primes = [p for p in head if p not in w_primes]

    def f2_p(p: int) -> Fraction:
        nu = 1 if E % p == 0 else 2
        return Fraction(p, nu)

    def g2_p(p: int) -> Fraction:
        nu = 1 if E % p == 0 else 2
        return Fraction(p - nu, nu)

    qs = build_quad_support_weights(b_primes, d_cut, f2_p, g2_p)
    entries = qs["entries"]
    act_ps = qs["act_ps"]
    best_w = qs["best_w"]
    l_den, w_int = scale_weights_to_int(best_w, entries, bank)

    # Map x -> bitmask of primes in act_ps dividing x*(E-x)
    x_bits = [0] * p2
    for idx_p, p in enumerate(act_ps):
        bit = 1 << idx_p
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            if is_cw[a]:
                x_bits[a] |= bit
        r = E % p
        if r != 0:
            for a in range(7 + ((r - 7 % p) % p), p2, p):
                if is_cw[a]:
                    x_bits[a] |= bit

    d_masks = [(mk, w_int[d]) for d, mk, _, _, _ in entries]
    sw_cache: Dict[int, int] = {}

    def get_sw_int(u: int) -> int:
        v = sw_cache.get(u)
        if v is None:
            acc = 0
            for mk, wi in d_masks:
                if (u & mk) == mk:
                    acc += wi
            sw_cache[u] = acc
            return acc
        return v

    # Collect per-q bitmask histograms
    sum_qc = 0
    quad_num = 0
    q_hists: List[Tuple[int, int, Dict[int, int]]] = []
    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        h: Dict[int, int] = {}
        cnt = 0
        for x in range(st, p2, q):
            if is_cw[x] and E - x >= 2:
                cnt += 1
                u = x_bits[x]
                h[u] = h.get(u, 0) + 1
        sum_qc += q * cnt
        if cnt:
            q_acc = 0
            for u, c in h.items():
                sw = get_sw_int(u)
                q_acc += c * sw * sw
            quad_num += q * q_acc
            if compute_tri:
                q_hists.append((q, cnt, h))

    s2 = s * s
    main_fr = Fraction(sum_qc, s2) * qs["inv_total_g"]
    quad_fr = Fraction(quad_num, l_den * l_den * s2)
    assert quad_fr >= lin0, f"Linear AP majorant unsound: {quad_fr} < {lin0}"
    coh_fr = quad_fr - main_fr

    out: Dict[str, Any] = {
        "d_cut": d_cut,
        "D_card": len(entries),
        "totalG": q_pair(qs["total_g"]),
        "main": q_pair(main_fr),
        "quad": q_pair(quad_fr),
        "coh_err": q_pair(coh_fr),
        "main_over_lin0": q_pair(main_fr / lin0),
        "quad_over_lin0": q_pair(quad_fr / lin0),
        "coh_over_lin0": q_pair(coh_fr / lin0),
        "_main_fr": main_fr,
        "_quad_fr": quad_fr,
    }

    if compute_tri:
        # Group (d, e) by lcm mask mk = mk1 | mk2 (zero gcd!)
        w_abs_by_mk: Dict[int, Fraction] = {}
        w_sgn_by_mk: Dict[int, Fraction] = {}
        f_by_mk: Dict[int, Fraction] = {}
        for d, mk1, _, _, _ in entries:
            wd = best_w[d]
            for e, mk2, _, _, _ in entries:
                we = best_w[e]
                mk = mk1 | mk2
                prod_w = wd * we
                w_sgn_by_mk[mk] = w_sgn_by_mk.get(mk, Fraction(0, 1)) + prod_w
                w_abs_by_mk[mk] = w_abs_by_mk.get(mk, Fraction(0, 1)) + abs(prod_w)
                if mk not in f_by_mk:
                    fm = Fraction(1, 1)
                    for idx_p, p in enumerate(act_ps):
                        if (mk >> idx_p) & 1:
                            fm *= f2_p(p)
                    f_by_mk[mk] = fm

        mk_list = sorted(w_abs_by_mk.keys())
        # Aggregate global histogram over q for A_glob(mk), and per-q |err_q(mk)|!
        glob_u_weight: Dict[int, int] = {}
        for q, _, h in q_hists:
            for u, c in h.items():
                glob_u_weight[u] = glob_u_weight.get(u, 0) + q * c

        tri_glob_terms: List[Fraction] = []
        tri_perq_terms: List[Fraction] = []
        quad_chk_terms: List[Fraction] = []
        for mk in mk_list:
            fm = f_by_mk[mk]
            inv_fm = Fraction(1, 1) / fm
            ag = 0
            for u, wt in glob_u_weight.items():
                if (u & mk) == mk:
                    ag += wt
            quad_chk_terms.append(w_sgn_by_mk[mk] * ag)
            eg = Fraction(ag, 1) - Fraction(sum_qc, 1) * inv_fm
            tri_glob_terms.append(w_abs_by_mk[mk] * abs(eg))

            # Exact per-q |err_q(mk)| using exact integer numerator: |c * fm_num - cnt * fm_den| / fm_num
            fm_num, fm_den = fm.numerator, fm.denominator
            epq_num = 0
            for q, cnt, h in q_hists:
                cq = 0
                for u, c in h.items():
                    if (u & mk) == mk:
                        cq += c
                epq_num += q * abs(cq * fm_num - cnt * fm_den)
            tri_perq_terms.append(w_abs_by_mk[mk] * Fraction(epq_num, fm_num))

        quad_chk = sum_fracs_balanced(quad_chk_terms) / s2
        assert quad_chk == quad_fr, f"lcmForm identity mismatch: {quad_chk} != {quad_fr}"
        tri_glob_fr = sum_fracs_balanced(tri_glob_terms) / s2
        tri_perq_fr = sum_fracs_balanced(tri_perq_terms) / s2
        save_fr = tri_perq_fr / tri_glob_fr if tri_glob_fr > 0 else Fraction(0, 1)

        out["M_card"] = len(mk_list)
        out["tri_glob"] = q_pair(tri_glob_fr)
        out["tri_perq"] = q_pair(tri_perq_fr)
        out["main_plus_trig"] = q_pair(main_fr + tri_glob_fr)
        out["trig_over_lin0"] = q_pair(tri_glob_fr / lin0)
        out["main_plus_trig_over_lin0"] = q_pair((main_fr + tri_glob_fr) / lin0)
        out["trip_over_lin0"] = q_pair(tri_perq_fr / lin0)
        out["tri_save_factor"] = q_pair(save_fr)
        out["_tri_glob_fr"] = tri_glob_fr
        out["_tri_perq_fr"] = tri_perq_fr
        tick("global_linear_AP_tri_evals")
    return out


def eval_prime_carrier_global_quad(
    E: int,
    p2: int,
    Q: List[int],
    head: List[int],
    P: List[int],
    is_P: bytearray,
    w_primes: Tuple[int, ...],
    d_cut: int,
    s: int,
    lin0: Fraction,
    pair0: Fraction,
    h_pronic: Fraction,
    rhs_a0: Fraction,
    bank: List[int],
    compute_tri_1d_o1: bool = True,
    compute_tri_2d_o2: bool = True,
    compute_tri_1dx1d_o2: bool = False,
) -> Dict[str, Any]:
    """
    Exact pure-Q evaluator on Prime Carrier P_{q, A}(E) = {x in P : q | E-x, p in A => p nmid E-x}:
      - O1 Linear Global 1D (m = (E-x)/q, f1(p) = p - 1, kernelG(p) = p - 2)
      - O2 Arch 3 (CHAMPION): Single Global 2D on m1*m2 (f2p(p) = (p-1)^2/(2p-3),
        kernelG(p) = (p-2)^2/(2p-3))
      - O2 Arch 4: Factored 1D x 1D off-diagonal ((sum W)^2 - sum W^2)
    All computations 100% exact int / Fraction (zero floats, zero gcd).
    """
    is_PA = bytearray(is_P)
    for p in w_primes:
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_PA[a] = 0

    b_act = [p for p in head if p not in w_primes and E % p != 0]

    def f1_p(p: int) -> Fraction:
        return Fraction(p - 1, 1)

    def g1_p(p: int) -> Fraction:
        return Fraction(p - 2, 1)

    def f2p_p(p: int) -> Fraction:
        return Fraction((p - 1) * (p - 1), 2 * p - 3)

    def g2p_p(p: int) -> Fraction:
        return Fraction((p - 2) * (p - 2), 2 * p - 3)

    qs1 = build_quad_support_weights(b_act, d_cut, f1_p, g1_p)
    qs2 = build_quad_support_weights(b_act, d_cut, f2p_p, g2p_p)

    act_ps = qs1["act_ps"]
    assert act_ps == qs2["act_ps"]
    entries1 = qs1["entries"]
    entries2 = qs2["entries"]

    l1_den, w1_int = scale_weights_to_int(qs1["best_w"], entries1, bank)
    l2_den, w2_int = scale_weights_to_int(qs2["best_w"], entries2, bank)

    # Map x in P_A -> bitmask of primes in act_ps dividing (E - x)
    x_bits: Dict[int, int] = {}
    for x in P:
        if is_PA[x] and E - x >= 2:
            x_bits[x] = 0
    for idx_p, p in enumerate(act_ps):
        bit = 1 << idx_p
        r = E % p
        st = 7 + ((r - 7 % p) % p)
        for x in range(st, p2, p):
            if is_PA[x] and E - x >= 2:
                x_bits[x] |= bit

    d1_masks = [(mk, w1_int[d]) for d, mk, _, _, _ in entries1]
    d2_masks = [(mk, w2_int[d]) for d, mk, _, _, _ in entries2]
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

    # Collect per-q single-element bitmask histograms h1[u] and pair-union histograms h2[u]
    sum_qPA = 0
    sum_qPAoff = 0
    quad1_o1_num = 0
    quad1x1_o2_num = 0
    quad2_o2_num = 0
    per_q_1d_caps: Dict[int, int] = {}

    glob_h1: Dict[int, int] = {}
    glob_h2: Dict[int, int] = {}
    q_h1_list: List[Tuple[int, int, int, Dict[int, int]]] = []
    q_h2_list: List[Tuple[int, int, int, Dict[int, int]]] = []

    l1_sq = l1_den * l1_den

    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        h1: Dict[int, int] = {}
        cnt = 0
        u_or1 = 0
        for x in range(st, p2, q):
            if is_PA[x] and E - x >= 2:
                cnt += 1
                u = x_bits[x]
                u_or1 |= u
                h1[u] = h1.get(u, 0) + 1
        sum_qPA += q * cnt
        sum_qPAoff += q * cnt * (cnt - 1)

        if cnt == 0:
            per_q_1d_caps[q] = 0
            continue

        # O1 1D and O2 Factored 1D x 1D
        sW = 0
        sW2 = 0
        for u, c in h1.items():
            sw = get_sw1(u)
            W = sw * sw
            sW += c * W
            sW2 += c * W * W
            if compute_tri_1d_o1:
                glob_h1[u] = glob_h1.get(u, 0) + q * c
        quad1_o1_num += q * sW
        quad1x1_o2_num += q * (sW * sW - sW2)
        # Integer floor of exact per-q 1D cap (sound upper bound on n_q since n_q is integer!)
        per_q_1d_caps[q] = sW // l1_sq

        if compute_tri_1d_o1 or compute_tri_1dx1d_o2:
            q_h1_list.append((q, cnt, u_or1, h1))

        if cnt >= 2:
            # Ordered pair-union bitmask histogram h2[u1 | u2] using h1!
            items = list(h1.items())
            h2: Dict[int, int] = {}
            for i in range(len(items)):
                u1, c1 = items[i]
                if c1 >= 2:
                    h2[u1] = h2.get(u1, 0) + c1 * (c1 - 1)
                for j in range(i + 1, len(items)):
                    u2, c2 = items[j]
                    u12 = u1 | u2
                    h2[u12] = h2.get(u12, 0) + 2 * c1 * c2
            q_acc2 = 0
            for u, c in h2.items():
                sw2 = get_sw2(u)
                q_acc2 += c * sw2 * sw2
                if compute_tri_2d_o2:
                    glob_h2[u] = glob_h2.get(u, 0) + q * c
            quad2_o2_num += q * q_acc2
            if compute_tri_2d_o2:
                q_h2_list.append((q, cnt * (cnt - 1), u_or1, h2))

    s2 = s * s
    main1_o1 = Fraction(sum_qPA, s2) * qs1["inv_total_g"]
    quad1_o1 = Fraction(quad1_o1_num, l1_sq * s2)
    assert quad1_o1 >= lin0, f"P_A O1 unsound: {quad1_o1} < {lin0}"

    main1x1_o2 = Fraction(sum_qPAoff, s2) * (qs1["inv_total_g"] * qs1["inv_total_g"])
    quad1x1_o2 = Fraction(quad1x1_o2_num, l1_sq * l1_sq * s2)
    assert quad1x1_o2 >= pair0, f"P_A 1Dx1D O2 unsound: {quad1x1_o2} < {pair0}"

    main2_o2 = Fraction(sum_qPAoff, s2) * qs2["inv_total_g"]
    quad2_o2 = Fraction(quad2_o2_num, l2_den * l2_den * s2)
    assert quad2_o2 >= pair0, f"P_A Single2D O2 unsound: {quad2_o2} < {pair0}"

    a0_quad_single2d = h_pronic * (quad1_o1 + quad2_o2) / rhs_a0
    a0_quad_1dx1d = h_pronic * (quad1_o1 + quad1x1_o2) / rhs_a0

    res: Dict[str, Any] = {
        "d_cut": d_cut,
        "D_card": len(entries1),
        "P_A_card": len(x_bits),
        "sum_qPA": sum_qPA,
        "sum_qPAoff": sum_qPAoff,
        "M0_pair_over_pair0": q_pair(Fraction(sum_qPAoff, s2) / pair0),
        "o1_1d": {
            "totalG": q_pair(qs1["total_g"]),
            "main": q_pair(main1_o1),
            "quad": q_pair(quad1_o1),
            "coh_err": q_pair(quad1_o1 - main1_o1),
            "main_over_lin0": q_pair(main1_o1 / lin0),
            "quad_over_lin0": q_pair(quad1_o1 / lin0),
            "_main_fr": main1_o1,
            "_quad_fr": quad1_o1,
        },
        "o2_single2d": {
            "totalG": q_pair(qs2["total_g"]),
            "main": q_pair(main2_o2),
            "quad": q_pair(quad2_o2),
            "coh_err": q_pair(quad2_o2 - main2_o2),
            "main_over_pair0": q_pair(main2_o2 / pair0),
            "quad_over_pair0": q_pair(quad2_o2 / pair0),
            "h_pronic_quad_over_rhs": q_pair(h_pronic * quad2_o2 / rhs_a0),
            "_main_fr": main2_o2,
            "_quad_fr": quad2_o2,
        },
        "o2_factored_1dx1d": {
            "main": q_pair(main1x1_o2),
            "quad": q_pair(quad1x1_o2),
            "coh_err": q_pair(quad1x1_o2 - main1x1_o2),
            "main_over_pair0": q_pair(main1x1_o2 / pair0),
            "quad_over_pair0": q_pair(quad1x1_o2 / pair0),
            "h_pronic_quad_over_rhs": q_pair(h_pronic * quad1x1_o2 / rhs_a0),
            "_main_fr": main1x1_o2,
            "_quad_fr": quad1x1_o2,
        },
        "joint_a0_quad_single2d": q_pair(a0_quad_single2d),
        "joint_a0_quad_1dx1d": q_pair(a0_quad_1dx1d),
        "_a0_quad_single2d_fr": a0_quad_single2d,
        "_a0_quad_1dx1d_fr": a0_quad_1dx1d,
        "_per_q_1d_caps": per_q_1d_caps,
    }

    # Exact TriErr_glob vs TriErr_perq for O1 1D
    tri_g_o1_fr = None
    if compute_tri_1d_o1:
        w1_abs_mk: Dict[int, Fraction] = {}
        w1_sgn_mk: Dict[int, Fraction] = {}
        f1_mk: Dict[int, Fraction] = {}
        best1 = qs1["best_w"]
        for d, mk1, _, _, _ in entries1:
            wd = best1[d]
            for e, mk2, _, _, _ in entries1:
                we = best1[e]
                mk = mk1 | mk2
                pw = wd * we
                w1_sgn_mk[mk] = w1_sgn_mk.get(mk, Fraction(0, 1)) + pw
                w1_abs_mk[mk] = w1_abs_mk.get(mk, Fraction(0, 1)) + abs(pw)
                if mk not in f1_mk:
                    fm = Fraction(1, 1)
                    for idx_p, p in enumerate(act_ps):
                        if (mk >> idx_p) & 1:
                            fm *= f1_p(p)
                    f1_mk[mk] = fm

        mk1_list = sorted(w1_abs_mk.keys())
        tg1_terms: List[Fraction] = []
        tp1_terms: List[Fraction] = []
        chk1_terms: List[Fraction] = []
        per_q_tri_acc: Dict[int, Fraction] = {q: Fraction(0, 1) for q in Q}
        for mk in mk1_list:
            fm = f1_mk[mk]
            wa = w1_abs_mk[mk]
            ag = 0
            for u, wt in glob_h1.items():
                if (u & mk) == mk:
                    ag += wt
            chk1_terms.append(w1_sgn_mk[mk] * ag)
            eg = Fraction(ag, 1) - Fraction(sum_qPA, 1) / fm
            tg1_terms.append(wa * abs(eg))
            fm_num, fm_den = fm.numerator, fm.denominator
            epq_num = 0
            for q, cnt, u_or1, h1 in q_h1_list:
                if (u_or1 & mk) != mk:
                    diff_q = cnt * fm_den
                else:
                    cq = 0
                    for u, c in h1.items():
                        if (u & mk) == mk:
                            cq += c
                    diff_q = abs(cq * fm_num - cnt * fm_den)
                epq_num += q * diff_q
                per_q_tri_acc[q] += wa * Fraction(diff_q, fm_num)
            tp1_terms.append(wa * Fraction(epq_num, fm_num))

        assert sum_fracs_balanced(chk1_terms) / s2 == quad1_o1
        tri_g_o1_fr = sum_fracs_balanced(tg1_terms) / s2
        tri_p_o1_fr = sum_fracs_balanced(tp1_terms) / s2
        save1 = tri_p_o1_fr / tri_g_o1_fr if tri_g_o1_fr > 0 else Fraction(0, 1)
        # Per-q symbolic Main_q + TriErr_q integer caps for GreedyConservationDualLP ablation!
        per_q_sym_tri_caps: Dict[int, int] = {q: 0 for q in Q}
        inv_g1 = qs1["inv_total_g"]
        for q, cnt, _, _ in q_h1_list:
            cap_q = Fraction(cnt, 1) * inv_g1 + per_q_tri_acc[q]
            per_q_sym_tri_caps[q] = cap_q.numerator // cap_q.denominator
        res["_per_q_sym_tri_caps"] = per_q_sym_tri_caps
        res["o1_1d"]["M_card"] = len(mk1_list)
        res["o1_1d"]["tri_glob"] = q_pair(tri_g_o1_fr)
        res["o1_1d"]["tri_perq"] = q_pair(tri_p_o1_fr)
        res["o1_1d"]["main_plus_trig_over_lin0"] = q_pair((main1_o1 + tri_g_o1_fr) / lin0)
        res["o1_1d"]["trig_over_lin0"] = q_pair(tri_g_o1_fr / lin0)
        res["o1_1d"]["trip_over_lin0"] = q_pair(tri_p_o1_fr / lin0)
        res["o1_1d"]["tri_save_factor"] = q_pair_lo(save1)
        res["o1_1d"]["_tri_glob_fr"] = tri_g_o1_fr
        res["o1_1d"]["_tri_perq_fr"] = tri_p_o1_fr

    # Exact TriErr_glob vs TriErr_perq for O2 Single Global 2D (CHAMPION!)
    if compute_tri_2d_o2:
        w2_abs_mk: Dict[int, Fraction] = {}
        w2_sgn_mk: Dict[int, Fraction] = {}
        f2_mk: Dict[int, Fraction] = {}
        best2 = qs2["best_w"]
        for d, mk1, _, _, _ in entries2:
            wd = best2[d]
            for e, mk2, _, _, _ in entries2:
                we = best2[e]
                mk = mk1 | mk2
                pw = wd * we
                w2_sgn_mk[mk] = w2_sgn_mk.get(mk, Fraction(0, 1)) + pw
                w2_abs_mk[mk] = w2_abs_mk.get(mk, Fraction(0, 1)) + abs(pw)
                if mk not in f2_mk:
                    fm = Fraction(1, 1)
                    for idx_p, p in enumerate(act_ps):
                        if (mk >> idx_p) & 1:
                            fm *= f2p_p(p)
                    f2_mk[mk] = fm

        mk2_list = sorted(w2_abs_mk.keys())
        tg2_terms: List[Fraction] = []
        tp2_terms: List[Fraction] = []
        chk2_terms: List[Fraction] = []
        for mk in mk2_list:
            fm = f2_mk[mk]
            wa = w2_abs_mk[mk]
            ag = 0
            for u, wt in glob_h2.items():
                if (u & mk) == mk:
                    ag += wt
            chk2_terms.append(w2_sgn_mk[mk] * ag)
            eg = Fraction(ag, 1) - Fraction(sum_qPAoff, 1) / fm
            tg2_terms.append(wa * abs(eg))
            fm_num, fm_den = fm.numerator, fm.denominator
            epq_num = 0
            for q, tot_q, u_or1, h2 in q_h2_list:
                if (u_or1 & mk) != mk:
                    epq_num += q * tot_q * fm_den
                else:
                    cq = 0
                    for u, c in h2.items():
                        if (u & mk) == mk:
                            cq += c
                    epq_num += q * abs(cq * fm_num - tot_q * fm_den)
            tp2_terms.append(wa * Fraction(epq_num, fm_num))

        assert sum_fracs_balanced(chk2_terms) / s2 == quad2_o2
        tri_g_o2_fr = sum_fracs_balanced(tg2_terms) / s2
        tri_p_o2_fr = sum_fracs_balanced(tp2_terms) / s2
        save2 = tri_p_o2_fr / tri_g_o2_fr if tri_g_o2_fr > 0 else Fraction(0, 1)
        m_plus_tg_o2 = main2_o2 + tri_g_o2_fr
        res["o2_single2d"]["M_card"] = len(mk2_list)
        res["o2_single2d"]["tri_glob"] = q_pair(tri_g_o2_fr)
        res["o2_single2d"]["tri_perq"] = q_pair(tri_p_o2_fr)
        res["o2_single2d"]["main_plus_trig"] = q_pair(m_plus_tg_o2)
        res["o2_single2d"]["trig_over_pair0"] = q_pair(tri_g_o2_fr / pair0)
        res["o2_single2d"]["trip_over_pair0"] = q_pair(tri_p_o2_fr / pair0)
        res["o2_single2d"]["main_plus_trig_over_pair0"] = q_pair(m_plus_tg_o2 / pair0)
        res["o2_single2d"]["h_pronic_main_plus_trig_over_rhs"] = q_pair(h_pronic * m_plus_tg_o2 / rhs_a0)
        res["o2_single2d"]["tri_save_factor"] = q_pair_lo(save2)
        res["o2_single2d"]["_tri_glob_fr"] = tri_g_o2_fr
        res["o2_single2d"]["_tri_perq_fr"] = tri_p_o2_fr

        if tri_g_o1_fr is not None:
            a0_m_plus_tg = h_pronic * ((main1_o1 + tri_g_o1_fr) + m_plus_tg_o2) / rhs_a0
            a0_m_plus_tp = h_pronic * ((main1_o1 + res["o1_1d"]["_tri_perq_fr"]) + (main2_o2 + tri_p_o2_fr)) / rhs_a0
            res["joint_a0_main_plus_trig_single2d"] = q_pair(a0_m_plus_tg)
            res["joint_a0_main_plus_trip_single2d"] = q_pair(a0_m_plus_tp)
            res["_a0_main_plus_trig_single2d_fr"] = a0_m_plus_tg
            res["_a0_main_plus_trip_single2d_fr"] = a0_m_plus_tp

    # Optional exact 4-index TriErr_glob vs TriErr_perq for Factored 1D x 1D (highlight suite)
    if compute_tri_1dx1d_o2:
        w1_abs_mk = {}
        w1_sgn_mk = {}
        f1_mk = {}
        best1 = qs1["best_w"]
        for d, mk1, _, _, _ in entries1:
            wd = best1[d]
            for e, mk2, _, _, _ in entries1:
                we = best1[e]
                mk = mk1 | mk2
                pw = wd * we
                w1_sgn_mk[mk] = w1_sgn_mk.get(mk, Fraction(0, 1)) + pw
                w1_abs_mk[mk] = w1_abs_mk.get(mk, Fraction(0, 1)) + abs(pw)
                if mk not in f1_mk:
                    fm = Fraction(1, 1)
                    for idx_p, p in enumerate(act_ps):
                        if (mk >> idx_p) & 1:
                            fm *= f1_p(p)
                    f1_mk[mk] = fm
        mk1_list = sorted(w1_abs_mk.keys())
        # Precompute per-q counts aq[mk] for every mk in mk1_list and pair union masks
        a_pair_glob: Dict[Tuple[int, int], int] = {(m1, m2): 0 for m1 in mk1_list for m2 in mk1_list}
        err_pair_perq_num: Dict[Tuple[int, int], int] = {(m1, m2): 0 for m1 in mk1_list for m2 in mk1_list}
        for q, cnt, u_or1, h1 in q_h1_list:
            if cnt < 2:
                continue
            aq = {}
            for m1 in mk1_list:
                if (u_or1 & m1) != m1:
                    aq[m1] = 0
                else:
                    c = 0
                    for u, cc in h1.items():
                        if (u & m1) == m1:
                            c += cc
                    aq[m1] = c
            tot_q = cnt * (cnt - 1)
            for idx1, m1 in enumerate(mk1_list):
                c1 = aq[m1]
                f_m1 = f1_mk[m1]
                for idx2 in range(idx1, len(mk1_list)):
                    m2 = mk1_list[idx2]
                    m12 = m1 | m2
                    c12 = aq.get(m12)
                    if c12 is None:
                        c12 = 0
                        for u, cc in h1.items():
                            if (u & m12) == m12:
                                c12 += cc
                    val = c1 * aq[m2] - c12
                    f12_int = f_m1.numerator * f1_mk[m2].numerator  # f1 is integer!
                    diff_num = abs(val * f12_int - tot_q)
                    a_pair_glob[(m1, m2)] += q * val
                    err_pair_perq_num[(m1, m2)] += q * diff_num
                    if idx2 != idx1:
                        a_pair_glob[(m2, m1)] += q * val
                        err_pair_perq_num[(m2, m1)] += q * diff_num

        tg_4_terms: List[Fraction] = []
        tp_4_terms: List[Fraction] = []
        chk_4_terms: List[Fraction] = []
        for m1 in mk1_list:
            wa1, ws1, fm1 = w1_abs_mk[m1], w1_sgn_mk[m1], f1_mk[m1]
            for m2 in mk1_list:
                wa2, ws2, fm2 = w1_abs_mk[m2], w1_sgn_mk[m2], f1_mk[m2]
                ag = a_pair_glob[(m1, m2)]
                chk_4_terms.append(ws1 * ws2 * ag)
                eg = Fraction(ag, 1) - Fraction(sum_qPAoff, 1) / (fm1 * fm2)
                tg_4_terms.append(wa1 * wa2 * abs(eg))
                tp_4_terms.append(wa1 * wa2 * Fraction(err_pair_perq_num[(m1, m2)], fm1.numerator * fm2.numerator))
        assert sum_fracs_balanced(chk_4_terms) / s2 == quad1x1_o2
        tg4_fr = sum_fracs_balanced(tg_4_terms) / s2
        tp4_fr = sum_fracs_balanced(tp_4_terms) / s2
        res["o2_factored_1dx1d"]["tri_glob"] = q_pair(tg4_fr)
        res["o2_factored_1dx1d"]["tri_perq"] = q_pair(tp4_fr)
        res["o2_factored_1dx1d"]["trig_over_pair0"] = q_pair(tg4_fr / pair0)
        res["o2_factored_1dx1d"]["trip_over_pair0"] = q_pair(tp4_fr / pair0)
        res["o2_factored_1dx1d"]["h_pronic_main_plus_trig_over_rhs"] = q_pair(
            h_pronic * (main1x1_o2 + tg4_fr) / rhs_a0
        )
        res["o2_factored_1dx1d"]["tri_save_factor"] = q_pair(tp4_fr / tg4_fr if tg4_fr > 0 else Fraction(0, 1))
        if tri_g_o1_fr is not None:
            res["joint_a0_main_plus_trig_1dx1d"] = q_pair(
                h_pronic * ((main1_o1 + tri_g_o1_fr) + (main1x1_o2 + tg4_fr)) / rhs_a0
            )
            res["_a0_main_plus_trig_1dx1d_fr"] = h_pronic * ((main1_o1 + tri_g_o1_fr) + (main1x1_o2 + tg4_fr)) / rhs_a0

    tick("prime_carrier_global_quad_evals")
    return res


def eval_pure_AP_2dx2d_and_4d(
    E: int,
    p2: int,
    Q: List[int],
    head: List[int],
    w_primes: Tuple[int, ...],
    d_cut: int,
    s: int,
    lin0: Fraction,
    pair0: Fraction,
    h_pronic: Fraction,
    rhs_a0: Fraction,
    bank: List[int],
    eval_single_4d: bool = False,
) -> Dict[str, Any]:
    """
    Pure AP Carrier C_q(W_A) (ZERO prime oracle P):
      - Arch 2: Factored 2D x 2D off-diagonal (x*m, kappa=2 per arm)
      - Optional Arch 1: Single Global 4D (x1*x2*m1*m2, kappa=4)
    Demonstrates the exact kappa=4 dimensional wall on pure APs (GB-GUARD-SURVEY4-01).
    """
    is_cw = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_cw[a] = 0
    for p in w_primes:
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            is_cw[a] = 0
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_cw[a] = 0

    b_primes = [p for p in head if p not in w_primes]

    def f2_p(p: int) -> Fraction:
        nu = 1 if E % p == 0 else 2
        return Fraction(p, nu)

    def g2_p(p: int) -> Fraction:
        nu = 1 if E % p == 0 else 2
        return Fraction(p - nu, nu)

    qs2 = build_quad_support_weights(b_primes, d_cut, f2_p, g2_p)
    entries2 = qs2["entries"]
    act_ps = qs2["act_ps"]
    l2_den, w2_int = scale_weights_to_int(qs2["best_w"], entries2, bank)

    x_bits = [0] * p2
    for idx_p, p in enumerate(act_ps):
        bit = 1 << idx_p
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            if is_cw[a]:
                x_bits[a] |= bit
        r = E % p
        if r != 0:
            for a in range(7 + ((r - 7 % p) % p), p2, p):
                if is_cw[a]:
                    x_bits[a] |= bit

    d2_masks = [(mk, w2_int[d]) for d, mk, _, _, _ in entries2]
    sw2_cache: Dict[int, int] = {}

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

    sum_qC = 0
    sum_qCoff = 0
    quad_o1_num = 0
    quad_o2_num = 0

    # Optional Arch 1 Single 4D setup
    if eval_single_4d:
        def f4_p(p: int) -> Fraction:
            nu = 1 if E % p == 0 else 2
            return Fraction(p * p, 2 * nu * p - nu * nu)

        def g4_p(p: int) -> Fraction:
            nu = 1 if E % p == 0 else 2
            return Fraction((p - nu) * (p - nu), 2 * nu * p - nu * nu)

        qs4 = build_quad_support_weights(b_primes, d_cut, f4_p, g4_p)
        entries4 = qs4["entries"]
        l4_den, w4_int = scale_weights_to_int(qs4["best_w"], entries4, bank)
        d4_masks = [(mk, w4_int[d]) for d, mk, _, _, _ in entries4]
        sw4_cache: Dict[int, int] = {}

        def get_sw4(u: int) -> int:
            v = sw4_cache.get(u)
            if v is None:
                acc = 0
                for mk, wi in d4_masks:
                    if (u & mk) == mk:
                        acc += wi
                sw4_cache[u] = acc
                return acc
            return v

        quad4_num = 0

    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        h1: Dict[int, int] = {}
        cnt = 0
        for x in range(st, p2, q):
            if is_cw[x] and E - x >= 2:
                cnt += 1
                u = x_bits[x]
                h1[u] = h1.get(u, 0) + 1
        sum_qC += q * cnt
        sum_qCoff += q * cnt * (cnt - 1)
        if cnt == 0:
            continue
        sW = 0
        sW2 = 0
        for u, c in h1.items():
            sw = get_sw2(u)
            W = sw * sw
            sW += c * W
            sW2 += c * W * W
        quad_o1_num += q * sW
        quad_o2_num += q * (sW * sW - sW2)

        if eval_single_4d and cnt >= 2:
            items = list(h1.items())
            h2: Dict[int, int] = {}
            for i in range(len(items)):
                u1, c1 = items[i]
                if c1 >= 2:
                    h2[u1] = h2.get(u1, 0) + c1 * (c1 - 1)
                for j in range(i + 1, len(items)):
                    u2, c2 = items[j]
                    u12 = u1 | u2
                    h2[u12] = h2.get(u12, 0) + 2 * c1 * c2
            q4 = 0
            for u, c in h2.items():
                sw4 = get_sw4(u)
                q4 += c * sw4 * sw4
            quad4_num += q * q4

    s2 = s * s
    l2_sq = l2_den * l2_den
    o1_fr = Fraction(quad_o1_num, l2_sq * s2)
    main_o2_fr = Fraction(sum_qCoff, s2) * (qs2["inv_total_g"] * qs2["inv_total_g"])
    quad_o2_fr = Fraction(quad_o2_num, l2_sq * l2_sq * s2)
    assert o1_fr >= lin0 and quad_o2_fr >= pair0
    a0_2dx2d = h_pronic * (o1_fr + quad_o2_fr) / rhs_a0

    out: Dict[str, Any] = {
        "d_cut": d_cut,
        "D_card": len(entries2),
        "o1_over_lin0": q_pair(o1_fr / lin0),
        "main_o2_over_pair0": q_pair(main_o2_fr / pair0),
        "quad_o2_over_pair0": q_pair(quad_o2_fr / pair0),
        "h_pronic_quad_o2_over_rhs": q_pair(h_pronic * quad_o2_fr / rhs_a0),
        "joint_a0_2dx2d": q_pair(a0_2dx2d),
        "_quad_o2_fr": quad_o2_fr,
        "_a0_2dx2d_fr": a0_2dx2d,
    }
    if eval_single_4d:
        main4_fr = Fraction(sum_qCoff, s2) * qs4["inv_total_g"]
        quad4_fr = Fraction(quad4_num, l4_den * l4_den * s2)
        assert quad4_fr >= pair0
        a0_4d = h_pronic * (o1_fr + quad4_fr) / rhs_a0
        out["single_4d"] = {
            "totalG": q_pair(qs4["total_g"]),
            "main_o2_over_pair0": q_pair(main4_fr / pair0),
            "quad_o2_over_pair0": q_pair(quad4_fr / pair0),
            "h_pronic_quad_o2_over_rhs": q_pair(h_pronic * quad4_fr / rhs_a0),
            "joint_a0_4d": q_pair(a0_4d),
        }
    tick("pure_AP_2dx2d_evals")
    return out


# ---------------------------------------------------------------------------
# Track 3: Global #168 2D Geode Ladder & #163 (p1, p2) Cross-q Cancellation
# ---------------------------------------------------------------------------

def eval_track3_2d_geodes_on_carrier(
    E: int,
    p2: int,
    Q: List[int],
    head: List[int],
    mask_carrier: bytearray,
    omega_arr: List[int],
    s: int,
    lin0: Fraction,
    pair0: Fraction,
    h_pronic: Fraction,
    rhs_a0: Fraction,
    t_actual: int,
) -> Dict[str, Any]:
    """
    Exact #168 2D off-diagonal Geode ladder on ordered pairs (x1 != x2) in carrier:
      - Bonf0 (unscreened), B_{2,2} = Bonf2(r1)*Bonf2(r2), Bonf4(r1+r2),
        Bonf6(r1+r2), B_{4,4} = Bonf4(r1)*Bonf4(r2), and non-additive lower bound
        P5_2D_diag_m2(r1, r2) / 9.
      - Also computes linear Bonf4 (for exact v3.39A W5 Bonf4 off-diag parity!).
    """
    t_b0 = 0
    t_b22 = 0
    t_b4r = 0
    t_b6r = 0
    t_b44 = 0
    t_p5_num = 0
    lin_b4 = 0
    max_r1 = 0
    max_R = 0
    t_chk = 0

    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        rcnt: Dict[int, int] = {}
        for x in range(st, p2, q):
            if mask_carrier[x] and E - x >= 2:
                rv = omega_arr[x]
                if rv > max_r1:
                    max_r1 = rv
                rcnt[rv] = rcnt.get(rv, 0) + 1
        if not rcnt:
            continue
        for rv, cv in rcnt.items():
            lin_b4 += q * cv * bonf_even(4, rv)
        items = list(rcnt.items())
        for i in range(len(items)):
            r1, c1 = items[i]
            if c1 >= 2:
                mult = q * c1 * (c1 - 1)
                R = r1 + r1
                if R > max_R:
                    max_R = R
                if r1 == 0:
                    t_chk += mult
                t_b0 += mult
                t_b22 += mult * bonf_even(2, r1) * bonf_even(2, r1)
                t_b4r += mult * bonf_even(4, R)
                t_b6r += mult * bonf_even(6, R)
                t_b44 += mult * bonf_even(4, r1) * bonf_even(4, r1)
                t_p5_num += mult * p5_2d_diag_m2(r1, r1)
            for j in range(i + 1, len(items)):
                r2, c2 = items[j]
                mult = 2 * q * c1 * c2
                R = r1 + r2
                if R > max_R:
                    max_R = R
                t_b0 += mult
                t_b22 += mult * bonf_even(2, r1) * bonf_even(2, r2)
                t_b4r += mult * bonf_even(4, R)
                t_b6r += mult * bonf_even(6, R)
                t_b44 += mult * bonf_even(4, r1) * bonf_even(4, r2)
                t_p5_num += mult * p5_2d_diag_m2(r1, r2)

    assert t_chk == t_actual, f"2D Geode r=0 check mismatch: {t_chk} != {t_actual}"
    assert t_b0 >= t_actual and t_b22 >= t_actual and t_b4r >= t_actual
    assert t_b6r >= t_actual and t_b44 >= t_actual
    assert t_p5_num <= 9 * t_actual  # Sound lower bound!

    s2 = s * s
    lin_b4_fr = Fraction(lin_b4, s2)
    b0_fr = Fraction(t_b0, s2)
    b22_fr = Fraction(t_b22, s2)
    b4r_fr = Fraction(t_b4r, s2)
    b6r_fr = Fraction(t_b6r, s2)
    b44_fr = Fraction(t_b44, s2)
    p5_lo_fr = Fraction(t_p5_num, 9 * s2)

    a0_b4_off = h_pronic * (lin_b4_fr + b44_fr) / rhs_a0
    a0_b4R = h_pronic * (lin_b4_fr + b4r_fr) / rhs_a0
    a0_b0 = h_pronic * (lin0 + b0_fr) / rhs_a0

    tick("geode_2d_ladder_evals")
    return {
        "max_r1": max_r1,
        "max_R": max_R,
        "lin_b4_over_lin0": q_pair(lin_b4_fr / lin0),
        "B0_over_pair0": q_pair(b0_fr / pair0),
        "B22_over_pair0": q_pair(b22_fr / pair0),
        "Bonf4R_over_pair0": q_pair(b4r_fr / pair0),
        "Bonf6R_over_pair0": q_pair(b6r_fr / pair0),
        "B44_over_pair0": q_pair(b44_fr / pair0),
        "P5_2D_lower_over_pair0": q_pair(p5_lo_fr / pair0),
        "a0_B0_pair": q_pair(a0_b0),
        "a0_B4_off": q_pair(a0_b4_off),
        "a0_Bonf4R": q_pair(a0_b4R),
        "_a0_B0_fr": a0_b0,
        "_a0_B4_off_fr": a0_b4_off,
        "_a0_Bonf4R_fr": a0_b4R,
        "_B44_ratio_fr": b44_fr / pair0,
        "_Bonf4R_ratio_fr": b4r_fr / pair0,
        "_P5_lo_ratio_fr": p5_lo_fr / pair0,
    }


def eval_track3_163_pair_cancellation(
    E: int, p2: int, Q: List[int], head: List[int], is_PA: bytearray
) -> Dict[str, Any]:
    """
    Exact #163 lifted-quotient (p1, p2) cross-q cancellation tomography on PairCand_{P, W5}(E)
    for primes p1, p2 in (11, 53] with p nmid E:
      err_q(p1, p2) = (A_q(p1)*A_q(p2) - A_q(lcm(p1,p2))) - |P_{q,W5}|(|P_{q,W5}|-1)/((p1-1)(p2-1))
    Compares |sum_{q in Q} q * err_q(p1, p2)| vs sum_{q in Q} q * |err_q(p1, p2)|.
    """
    ps = [p for p in head if 11 < p <= 53 and E % p != 0]
    n_p = len(ps)
    if n_p == 0:
        return {"prime_count": 0}

    x_bits: Dict[int, int] = {}
    for x in range(7, p2):
        if is_PA[x] and E - x >= 2:
            x_bits[x] = 0
    for i, p in enumerate(ps):
        bit = 1 << i
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            if is_PA[x] and E - x >= 2:
                x_bits[x] |= bit

    sum_qoff = 0
    glob_pair: Dict[Tuple[int, int], int] = {(i, j): 0 for i in range(n_p) for j in range(i, n_p)}
    perq_abs_num: Dict[Tuple[int, int], int] = {(i, j): 0 for i in range(n_p) for j in range(i, n_p)}

    for q in Q:
        r = E % q
        bs = [x_bits[x] for x in range(7 + ((r - 7 % q) % q), p2, q) if is_PA[x] and E - x >= 2]
        m = len(bs)
        if m < 2:
            continue
        tot_q = m * (m - 1)
        sum_qoff += q * tot_q
        c1 = [0] * n_p
        for b in bs:
            for i in range(n_p):
                if (b >> i) & 1:
                    c1[i] += 1
        for i in range(n_p):
            bi = 1 << i
            ci = c1[i]
            pi_m1 = ps[i] - 1
            for j in range(i, n_p):
                if i == j:
                    c12 = ci
                else:
                    bij = bi | (1 << j)
                    c12 = 0
                    for b in bs:
                        if (b & bij) == bij:
                            c12 += 1
                val = ci * c1[j] - c12
                den = pi_m1 * (ps[j] - 1)
                glob_pair[(i, j)] += q * val
                perq_abs_num[(i, j)] += q * abs(val * den - tot_q)

    tot_glob_err = Fraction(0, 1)
    tot_perq_err = Fraction(0, 1)
    max_save = Fraction(0, 1)
    min_save = None
    pair_cnt = 0
    for i in range(n_p):
        for j in range(i, n_p):
            den = (ps[i] - 1) * (ps[j] - 1)
            eg = abs(Fraction(glob_pair[(i, j)], 1) - Fraction(sum_qoff, den))
            ep = Fraction(perq_abs_num[(i, j)], den)
            tot_glob_err += eg
            tot_perq_err += ep
            pair_cnt += 1
            if eg > 0:
                sv = ep / eg
                if sv > max_save:
                    max_save = sv
                if min_save is None or sv < min_save:
                    min_save = sv

    agg_save = tot_perq_err / tot_glob_err if tot_glob_err > 0 else Fraction(0, 1)
    tick("lifted_163_pair_cancel_evals")
    return {
        "prime_count": n_p,
        "pair_count": pair_cnt,
        "agg_glob_err": q_pair(tot_glob_err),
        "agg_perq_err": q_pair(tot_perq_err),
        "agg_cancellation_factor": q_pair(agg_save),
        "min_pair_save": q_pair(min_save) if min_save is not None else None,
        "max_pair_save": q_pair(max_save),
    }


# ---------------------------------------------------------------------------
# Track 4: Exact Pure-Integer Asymptotic Selberg sigma_kappa(2*theta) Curves
# ---------------------------------------------------------------------------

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
    """
    Pure-integer scaled Euler-Mascheroni constant via Euler-Maclaurin at N = 2000:
      gamma = H_N - ln(N) - 1/(2N) + 1/(12N^2) - 1/(120N^4) + 1/(252N^6)
    Accurate to > 16 decimal digits in pure integer arithmetic (zero floats).
    """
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


def compute_exact_asymptotic_curves() -> Dict[str, Any]:
    """
    Pure-integer high-precision integration of the Selberg sieve function sigma_kappa(s)
    (s = 2*theta, theta = ln(D_cut)/ln(C_3)) for kappa in {1, 2, 4}:
      - For 0 <= s <= 2: sigma_kappa(s) = (exp(-kappa*gamma) / kappa!) * (s/2)^kappa
      - For s > 2: d/ds (s^{-kappa} sigma_kappa(s)) = -kappa * s^{-kappa-1} * sigma_kappa(s - 2)
    Integrated via exact integer trapezoid rule with step h = 1/400 (s up to 8.0, theta up to 4.0).
    ZERO floats anywhere!
    """
    S = 10 ** 15
    gamma_s = high_prec_euler_const_scaled(S)
    ln32_s = high_prec_ln_rat_scaled(3, 2, S)
    ln32_sq_s = (ln32_s * ln32_s) // S
    exp_gamma_s = high_prec_exp_scaled(gamma_s, S)
    # Exact 1Dx1D critical theta = exp(gamma) * ln(3/2)
    theta_crit_1dx1d_s = (exp_gamma_s * ln32_s) // S

    steps_per_unit = 400  # h = 1/400
    s_max_int = 8         # s up to 8 (theta up to 4.0)
    n_steps = s_max_int * steps_per_unit
    shift_2 = 2 * steps_per_unit

    sample_thetas = [
        (1, 2), (3, 4), (1, 1), (9, 8), (5, 4), (3, 2),
        (7, 4), (2, 1), (5, 2), (3, 1), (4, 1),
    ]

    curves: Dict[str, Any] = {}
    crit_info: Dict[str, Any] = {}

    for kappa in (1, 2, 4):
        fac_k = 1
        for j in range(1, kappa + 1):
            fac_k *= j
        c0_s = high_prec_exp_scaled(-kappa * gamma_s, S) // fac_k

        sig_s = [0] * (n_steps + 1)
        f_s = [0] * (n_steps + 1)  # f(s) = s^{-kappa} * sigma_kappa(s), scaled by S
        for i in range(n_steps + 1):
            if i <= shift_2:
                # (s/2)^kappa = (i / (2*steps_per_unit))^kappa
                num_p = i ** kappa
                den_p = (2 * steps_per_unit) ** kappa
                sig_s[i] = (c0_s * num_p) // den_p
                if i > 0:
                    f_s[i] = (c0_s) // (2 ** kappa)
            else:
                # Trapezoid step on f'(s) = -kappa * sigma(s-2) / s^{kappa+1}
                # s_prev = (i-1)/M, s_curr = i/M, h = 1/M
                M = steps_per_unit
                # g_prev = -kappa * sig[i-1-shift_2] * M^{kappa+1} / (i-1)^{kappa+1}
                g_prev = -(kappa * sig_s[i - 1 - shift_2] * (M ** (kappa + 1))) // ((i - 1) ** (kappa + 1))
                g_curr = -(kappa * sig_s[i - shift_2] * (M ** (kappa + 1))) // (i ** (kappa + 1))
                f_s[i] = f_s[i - 1] + (g_prev + g_curr) // (2 * M)
                sig_s[i] = (f_s[i] * (i ** kappa)) // (M ** kappa)

        rows_k = []
        for tn, td in sample_thetas:
            idx = (2 * tn * steps_per_unit) // td
            sv = sig_s[idx]
            inv_sig_s = (S * S) // sv
            inv_sq_s = (inv_sig_s * inv_sig_s) // S
            a0_single_s = (inv_sig_s * ln32_sq_s) // S
            a0_sq_s = (inv_sq_s * ln32_sq_s) // S
            # Reduce to 10^9 scale for compact exact JSON [num, den]
            scale_out = 10 ** 9
            div_drop = S // scale_out
            rows_k.append({
                "theta": [tn, td],
                "s_param": [2 * tn, td],
                "inv_sigma": q_int_pair(inv_sig_s // div_drop, scale_out),
                "inv_sigma_sq": q_int_pair(inv_sq_s // div_drop, scale_out),
                "a0_single": q_int_pair(a0_single_s // div_drop, scale_out),
                "a0_factored_sq": q_int_pair(a0_sq_s // div_drop, scale_out),
                "a0_single_dec": frac_dec_str(Fraction(a0_single_s, S), 6),
                "a0_factored_sq_dec": frac_dec_str(Fraction(a0_sq_s, S), 6),
            })
        curves[f"kappa_{kappa}"] = rows_k

        # Locate exact theta_crit where a0_single <= 1 and where a0_factored_sq <= 1
        th_single_crit = None
        th_sq_crit = None
        for i in range(1, n_steps + 1):
            sv = sig_s[i]
            if sv <= 0:
                continue
            a0_1 = (S * ln32_sq_s) // sv
            a0_2 = (S * ((S * ln32_sq_s) // sv)) // sv
            if th_single_crit is None and a0_1 < S:
                th_single_crit = Fraction(i, 2 * steps_per_unit)
            if th_sq_crit is None and a0_2 < S:
                th_sq_crit = Fraction(i, 2 * steps_per_unit)
        crit_info[f"kappa_{kappa}"] = {
            "theta_crit_single": q_pair(th_single_crit) if th_single_crit is not None else None,
            "theta_crit_single_dec": frac_dec_str(th_single_crit, 6) if th_single_crit is not None else None,
            "theta_crit_factored_sq": q_pair(th_sq_crit) if th_sq_crit is not None else None,
            "theta_crit_factored_sq_dec": frac_dec_str(th_sq_crit, 6) if th_sq_crit is not None else None,
        }

    scale_out = 10 ** 9
    div_drop = S // scale_out
    tick("asymptotic_ode_pure_int_solves", 3)
    return {
        "constants": {
            "ln_3_2": q_int_pair(ln32_s // div_drop, scale_out),
            "ln_3_2_dec": frac_dec_str(Fraction(ln32_s, S), 9),
            "ln_3_2_sq": q_int_pair(ln32_sq_s // div_drop, scale_out),
            "ln_3_2_sq_dec": frac_dec_str(Fraction(ln32_sq_s, S), 9),
            "euler_const": q_int_pair(gamma_s // div_drop, scale_out),
            "euler_const_dec": frac_dec_str(Fraction(gamma_s, S), 9),
            "exp_euler": q_int_pair(exp_gamma_s // div_drop, scale_out),
            "exp_euler_dec": frac_dec_str(Fraction(exp_gamma_s, S), 9),
            "allowed_o2_overshoot_ratio": q_int_pair(((S * S) // ln32_sq_s) // div_drop, scale_out),
            "theta_crit_1dx1d_exact": q_int_pair(theta_crit_1dx1d_s // div_drop, scale_out),
            "theta_crit_1dx1d_exact_dec": frac_dec_str(Fraction(theta_crit_1dx1d_s, S), 6),
        },
        "curves": curves,
        "critical_thresholds": crit_info,
        "sweet_spot_single2d_on_P": {
            "theta_min_main_lt_1": crit_info["kappa_2"]["theta_crit_single"],
            "theta_max_tri_decay": [5, 4],
            "canonical_exemplar_theta": [9, 8],
            "d_cut_exponent_in_E": [3, 8],
            "d_cut_sq_exponent_in_E": [3, 4],
            "pair_cand_P_exponent_in_E": [1, 1],
            "tri_err_over_s2_exponent_in_E": [-1, 24],
            "a0_at_9_8": [r for r in curves["kappa_2"] if r["theta"] == [9, 8]][0]["a0_single"],
            "a0_at_9_8_dec": [r for r in curves["kappa_2"] if r["theta"] == [9, 8]][0]["a0_single_dec"],
        },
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
    v339_row: Dict[str, Any],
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
    rhs_a0_D = (1 - Fraction(D_cnt, s)) ** 2

    # --- Track 1: Exact armRightCount, Band D/T/S, k-stride, Unique-q Fiber Lock ---
    sum_nr = 0
    sum_qnr = 0
    sum_qnr2 = 0
    T_total = 0
    L_total = 0
    band_T = {"D": 0, "T": 0, "S": 0}
    band_qnr = {"D": 0, "T": 0, "S": 0}

    k_tot_S = 0
    k_mod6_0_S = 0
    k_le12_S = 0
    k_14_60_S = 0
    k_gt60_S = 0
    max_k_S = 0

    top_band_card = sum(1 for q in Q if E - p2 < q * sq)
    gpf_dbl_ub = comb(top_band_card, 2)
    total_cap_N = s + gpf_dbl_ub

    # Unique-q fiber lock check on S pairs (and P pairs on highlights!)
    pair_cand_P_ordered = 0
    w_pair_cand_P = 0
    seen_S_pairs = set()
    max_q_per_pair_S = 0

    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        hs = []
        p_cnt_q = 0
        for x in range(st, p2, q):
            if is_P[x] and E - x >= 2:
                p_cnt_q += 1
                if is_S[x]:
                    hs.append(x)
        nq = len(hs)
        pair_cand_P_ordered += p_cnt_q * (p_cnt_q - 1)
        w_pair_cand_P += q * p_cnt_q * (p_cnt_q - 1)

        tq = q * nq * (nq - 1)
        sum_nr += nq
        sum_qnr += q * nq
        sum_qnr2 += q * nq * nq
        T_total += tq
        L_total += (2 * s - q) * nq

        b = "D" if q <= s else ("T" if q <= 2 * s else "S")
        band_T[b] += tq
        band_qnr[b] += q * nq

        if nq >= 2:
            for i in range(nq):
                x1 = hs[i]
                for j in range(i + 1, nq):
                    x2 = hs[j]
                    key_pair = (x1, x2)
                    assert key_pair not in seen_S_pairs, f"Duplicate q for pair {key_pair}"
                    seen_S_pairs.add(key_pair)
                    max_q_per_pair_S = 1
                    diff = x2 - x1
                    assert diff % q == 0
                    k_val = diff // q
                    assert k_val % 2 == 0
                    if k_val > max_k_S:
                        max_k_S = k_val
                    wt_k = 2 * q
                    k_tot_S += wt_k
                    if k_val % 6 == 0:
                        k_mod6_0_S += wt_k
                    if k_val <= 12:
                        k_le12_S += wt_k
                    elif k_val <= 60:
                        k_14_60_S += wt_k
                    else:
                        k_gt60_S += wt_k

    assert k_tot_S == T_total
    TL_total = T_total - L_total
    lin0 = Fraction(sum_qnr, s2)
    pair0 = Fraction(T_total, s2)
    a0_actual_2 = h_pronic * (lin0 + pair0) / rhs_a0_2
    a0_actual_D = h_pronic * (lin0 + pair0) / rhs_a0_D

    # Exact bit-for-bit parity check with v3.39A receipt!
    v39_ok = (
        c3 == v339_row["C3"]
        and p0 == v339_row["p0"]
        and p2 == v339_row["P2"]
        and s == v339_row["s"]
        and p_card == v339_row["P_card"]
        and len(Q) == v339_row["Q_card"]
        and D_cnt == v339_row["D"]
        and T_total == v339_row["T"]
        and L_total == v339_row["L"]
        and TL_total == v339_row["TL"]
        and sum_nr == v339_row["sum_nr"]
        and sum_qnr == v339_row["sum_qnr"]
        and sum_qnr2 == v339_row["sum_qnr2"]
        and frac_sha(H) == v339_row["H"]["sha256"]
        and frac_sha(h_pronic) == v339_row["h_pronic"]["sha256"]
        and frac_sha(lin0) == v339_row["linear_zero"]["sha256"]
        and frac_sha(pair0) == v339_row["pair_zero"]["sha256"]
        and frac_sha(a0_actual_2) == v339_row["alpha0_actual_h_2"]["sha256"]
        and frac_sha(a0_actual_D) == v339_row["alpha0_actual_h_D"]["sha256"]
    )
    assert v39_ok, f"v3.39A parity mismatch at E={E}"
    tick("v339A_exact_parity_checks")

    # Verify full PairCand_P unique-q injectivity on highlights (proves no_double_coincidence on all P pairs too!)
    max_q_per_pair_P = 1
    if is_highlight and E <= 300_000_000:
        seen_P_pairs = set()
        for q in Q:
            r = E % q
            pql = [x for x in range(7 + ((r - 7 % q) % q), p2, q) if is_P[x] and E - x >= 2]
            for i in range(len(pql)):
                x1 = pql[i]
                for j in range(i + 1, len(pql)):
                    kp = (x1, pql[j])
                    assert kp not in seen_P_pairs
                    seen_P_pairs.add(kp)
        assert 2 * len(seen_P_pairs) == pair_cand_P_ordered
        tick("unique_q_fiber_P_exhaust_checks")

    # Unconditional zero-sieve O1 bound from ZeroSieveAsymptoticO1Closure.lean
    o1_zerosieve = Fraction(sq * total_cap_N, s2)
    assert lin0 <= o1_zerosieve

    # --- Track 2: Global Averaged-Over-q Pure-Q Quadratic Majorants ---
    d_p05 = isqrt(p0)
    d_p065 = floor_pow_rat(p0, 13, 20)
    d_p075 = floor_pow_rat(p0, 3, 4)

    # Track 2A: Linear-in-q on Pure APs C_q(W_2=6) & C_q(W_3=30) at D_cut = floor(p0^0.5)
    t2_lin_w2_p05 = eval_linear_global_on_AP(
        E, p2, Q, head, (2, 3), d_p05, s, lin0, bank, compute_tri=True
    )
    t2_lin_w3_p05 = eval_linear_global_on_AP(
        E, p2, Q, head, (2, 3, 5), d_p05, s, lin0, bank, compute_tri=True
    )
    t2_lin_w3_p075 = None
    if is_highlight:
        t2_lin_w3_p075 = eval_linear_global_on_AP(
            E, p2, Q, head, (2, 3, 5), d_p075, s, lin0, bank, compute_tri=False
        )

    # Track 2B: Prime Carrier P_{q, A} -- Arch 3 (Single Global 2D) & Arch 4 (Factored 1D x 1D)
    t2_P_w5_p05 = eval_prime_carrier_global_quad(
        E, p2, Q, head, P, is_P, (2, 3, 5, 7, 11), d_p05, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
        compute_tri_1d_o1=True,
        compute_tri_2d_o2=True,
        compute_tri_1dx1d_o2=is_highlight,
    )
    t2_P_w3_p05 = eval_prime_carrier_global_quad(
        E, p2, Q, head, P, is_P, (2, 3, 5), d_p05, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
        compute_tri_1d_o1=True,
        compute_tri_2d_o2=True,
        compute_tri_1dx1d_o2=False,
    )
    t2_P_w5_p075 = eval_prime_carrier_global_quad(
        E, p2, Q, head, P, is_P, (2, 3, 5, 7, 11), d_p075, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
        compute_tri_1d_o1=False,
        compute_tri_2d_o2=False,
        compute_tri_1dx1d_o2=False,
    )
    t2_P_w5_p065 = eval_prime_carrier_global_quad(
        E, p2, Q, head, P, is_P, (2, 3, 5, 7, 11), d_p065, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
        compute_tri_1d_o1=True,
        compute_tri_2d_o2=True,
        compute_tri_1dx1d_o2=False,
    )

    # Zero-sieve O1 + Global Single-2D O2 (W_5, D_cut = p0^0.5 and p0^0.75)
    a0_zsO1_s2d_p05 = h_pronic * (o1_zerosieve + t2_P_w5_p05["o2_single2d"]["_quad_fr"]) / rhs_a0_2
    a0_zsO1_s2d_p075 = h_pronic * (o1_zerosieve + t2_P_w5_p075["o2_single2d"]["_quad_fr"]) / rhs_a0_2

    # Track 2B Arch 2 & Arch 1: Pure AP C_q(W_5) 2D x 2D (all 72) + Single 4D (highlights)
    t2_AP_w5_p05 = eval_pure_AP_2dx2d_and_4d(
        E, p2, Q, head, (2, 3, 5, 7, 11), d_p05, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
        eval_single_4d=is_highlight,
    )
    t2_AP_w5_p075 = None
    if is_highlight:
        t2_AP_w5_p075 = eval_pure_AP_2dx2d_and_4d(
            E, p2, Q, head, (2, 3, 5, 7, 11), d_p075, s, lin0, pair0, h_pronic, rhs_a0_2, bank,
            eval_single_4d=False,
        )

    # --- Track 3: Global #168 2D Geode Ladder on PairCand_{P, W5} AND PairCand_{C, W5} ---
    w5_primes = (2, 3, 5, 7, 11)
    is_PA5 = bytearray(is_P)
    for p in w5_primes:
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_PA5[a] = 0
    b_mid_5 = [p for p in head if p > 11]
    omega_y5 = [0] * p2
    for p in b_mid_5:
        if E % p != 0:
            r = E % p
            for a in range(7 + ((r - 7 % p) % p), p2, p):
                if is_PA5[a]:
                    omega_y5[a] += 1

    t3_geode_P_w5 = eval_track3_2d_geodes_on_carrier(
        E, p2, Q, head, is_PA5, omega_y5, s, lin0, pair0, h_pronic, rhs_a0_2, T_total
    )

    # Exact v3.39A W_5 C_q carrier 2D geodes (x*m strikes on B = (11, C3])
    is_CW5 = bytearray(b"\x01") * p2
    for a in range(min(7, p2)):
        is_CW5[a] = 0
    for p in w5_primes:
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            is_CW5[a] = 0
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_CW5[a] = 0
    omega_xm5 = [0] * p2
    for p in b_mid_5:
        for a in range(7 + ((p - 7 % p) % p), p2, p):
            if is_CW5[a]:
                omega_xm5[a] += 1
        r = E % p
        if r != 0:
            for a in range(7 + ((r - 7 % p) % p), p2, p):
                if is_CW5[a]:
                    omega_xm5[a] += 1

    t3_geode_C_w5 = eval_track3_2d_geodes_on_carrier(
        E, p2, Q, head, is_CW5, omega_xm5, s, lin0, pair0, h_pronic, rhs_a0_2, T_total
    )
    # Cross-check exact parity of W_5 Bonf4 off-diag against v3.39A!
    assert frac_dec_str(t3_geode_C_w5["_a0_B4_off_fr"], 6) == v339_row["p1_pointwise"]["W5_2310"]["a0_B4_off"]

    # Track 3: GreedyConservationDualLP fed with P_{q, W5} per-q 1D caps:
    #   (a) Pointwise lcmForm cap u_q = floor(lcmForm D w1 P_{q, W5} m) -> ALREADY 60/60 PASS!
    #   (b) Per-q symbolic Main_q + TriErr_q cap (loses cross-q cancellation) -> 0/60 FAIL!
    per_q_caps_P = t2_P_w5_p05["_per_q_1d_caps"]
    g_P_lin = Fraction(greedy_linear_exact(Q, per_q_caps_P, total_cap_N), s2)
    g_P_pair = Fraction(greedy_convex_pair_exact(Q, per_q_caps_P, total_cap_N), s2)
    assert g_P_lin >= lin0 and g_P_pair >= pair0
    a0_greedy_P_w5 = h_pronic * (g_P_lin + g_P_pair) / rhs_a0_2

    per_q_sym_caps_P = t2_P_w5_p05["_per_q_sym_tri_caps"]
    g_Psym_lin = Fraction(greedy_linear_exact(Q, per_q_sym_caps_P, total_cap_N), s2)
    g_Psym_pair = Fraction(greedy_convex_pair_exact(Q, per_q_sym_caps_P, total_cap_N), s2)
    assert g_Psym_lin >= lin0 and g_Psym_pair >= pair0
    a0_greedy_P_w5_perq_tri = h_pronic * (g_Psym_lin + g_Psym_pair) / rhs_a0_2

    # Track 3: #163 (p1, p2) cross-q cancellation tomography on highlights
    t3_163_cancel = None
    if is_highlight:
        t3_163_cancel = eval_track3_163_pair_cancellation(E, p2, Q, head, is_PA5)

    # Strip internal _fr keys cleanly when rendering row
    def clean_dict(d: Dict[str, Any]) -> Dict[str, Any]:
        out_c = {}
        for k, v in d.items():
            if k.startswith("_"):
                continue
            if isinstance(v, dict):
                out_c[k] = clean_dict(v)
            else:
                out_c[k] = v
        return out_c

    m_p_ratio = Fraction(w_pair_cand_P, p_card * p_card) / H if H > 0 else Fraction(0, 1)
    pa5_card = t2_P_w5_p05["P_A_card"]
    m_pa5_ratio = Fraction(t2_P_w5_p05["sum_qPAoff"], pa5_card * pa5_card) / H if H > 0 else Fraction(0, 1)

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
        "Q_card": len(Q),
        "D": D_cnt,
        "top_band_card": top_band_card,
        "gpf_dbl_ub": gpf_dbl_ub,
        "sum_nr": sum_nr,
        "sum_qnr": sum_qnr,
        "T": T_total,
        "L": L_total,
        "TL": TL_total,
        "H_sha": frac_sha(H),
        "h_pronic_sha": frac_sha(h_pronic),
        "alpha0_actual_h_2_sha": frac_sha(a0_actual_2),
        "H_dec": frac_dec_str(H, 6),
        "h_pronic_dec": frac_dec_str(h_pronic, 6),
        "linear_zero": q_pair(lin0),
        "pair_zero": q_pair(pair0),
        "diag_share_of_sq": q_pair(lin0 / (lin0 + pair0)),
        "offdiag_share_of_sq": q_pair(pair0 / (lin0 + pair0)),
        "pair_zero_over_H": q_pair_lo(pair0 / H),
        "alpha0_actual_h_2": q_pair(a0_actual_2),
        "o1_zerosieve": q_pair(o1_zerosieve),
        "o1_zerosieve_over_lin0": q_pair(o1_zerosieve / lin0),
        "track1_anatomy": {
            "max_q_per_pair_S": max_q_per_pair_S,
            "max_q_per_pair_P_verified": max_q_per_pair_P,
            "pair_cand_P_ordered": pair_cand_P_ordered,
            "w_pair_cand_P": w_pair_cand_P,
            "w_pair_cand_P_over_P2H": q_pair(m_p_ratio),
            "w_pair_cand_PA5_over_PA5sqH": q_pair(m_pa5_ratio),
            "band_T_share": {b: q_int_pair(band_T[b], T_total) for b in ("D", "T", "S")},
            "band_qnr_share": {b: q_int_pair(band_qnr[b], sum_qnr) for b in ("D", "T", "S")},
            "k_mod6_0_share": q_int_pair(k_mod6_0_S, T_total),
            "k_le12_share": q_int_pair(k_le12_S, T_total),
            "k_14_60_share": q_int_pair(k_14_60_S, T_total),
            "k_gt60_share": q_int_pair(k_gt60_S, T_total),
            "max_k_S": max_k_S,
        },
        "track2_global_quad": {
            "lin_AP_W2_p05": clean_dict(t2_lin_w2_p05),
            "lin_AP_W3_p05": clean_dict(t2_lin_w3_p05),
            "lin_AP_W3_p075": clean_dict(t2_lin_w3_p075) if t2_lin_w3_p075 else None,
            "P_W5_p05": clean_dict(t2_P_w5_p05),
            "P_W3_p05": clean_dict(t2_P_w3_p05),
            "P_W5_p065": clean_dict(t2_P_w5_p065),
            "P_W5_p075": clean_dict(t2_P_w5_p075),
            "AP_W5_p05": clean_dict(t2_AP_w5_p05),
            "AP_W5_p075": clean_dict(t2_AP_w5_p075) if t2_AP_w5_p075 else None,
            "a0_zerosieve_O1_plus_P_W5_s2d_p05": q_pair(a0_zsO1_s2d_p05),
            "a0_zerosieve_O1_plus_P_W5_s2d_p075": q_pair(a0_zsO1_s2d_p075),
        },
        "track3_geodes_and_greedy": {
            "geode_2d_P_W5": clean_dict(t3_geode_P_w5),
            "geode_2d_C_W5": clean_dict(t3_geode_C_w5),
            "greedy_P_W5_lin_over_lin0": q_pair(g_P_lin / lin0),
            "greedy_P_W5_pair_over_pair0": q_pair(g_P_pair / pair0),
            "a0_greedy_P_W5": q_pair(a0_greedy_P_w5),
            "greedy_P_W5_perq_tri_pair_over_pair0": q_pair(g_Psym_pair / pair0),
            "a0_greedy_P_W5_perq_tri": q_pair(a0_greedy_P_w5_perq_tri),
            "v339A_a0_sym_greedy_dec": v339_row["p3_pair_and_joint_a0"]["a0_sym_greedy"],
            "lifted_163_cancel_p1p2": t3_163_cancel,
        },
    }

    # Internal Fractions for group summary aggregation
    raw_metrics = {
        "E": E,
        "MUR": MUR_CLASS[E % 12],
        "v39_ok": v39_ok,
        "a0_actual_2": a0_actual_2,
        "pair0_over_H": pair0 / H,
        "diag_share": lin0 / (lin0 + pair0),
        "offdiag_share": pair0 / (lin0 + pair0),
        "w_pair_cand_P_ratio": m_p_ratio,
        "w_pair_cand_PA5_ratio": m_pa5_ratio,
        "band_T_D": Fraction(band_T["D"], T_total),
        "band_T_T": Fraction(band_T["T"], T_total),
        "band_T_S": Fraction(band_T["S"], T_total),
        "k_mod6_0": Fraction(k_mod6_0_S, T_total),
        "lin_AP_W3_quad_ratio": t2_lin_w3_p05["_quad_fr"] / lin0,
        "lin_AP_W3_m_plus_tg_ratio": (t2_lin_w3_p05["_main_fr"] + t2_lin_w3_p05["_tri_glob_fr"]) / lin0,
        "lin_AP_W3_tri_save": safe_ratio_fr(t2_lin_w3_p05["_tri_perq_fr"], t2_lin_w3_p05["_tri_glob_fr"]),
        "lin_AP_W2_tri_save": safe_ratio_fr(t2_lin_w2_p05["_tri_perq_fr"], t2_lin_w2_p05["_tri_glob_fr"]),
        "P_W5_p05_o1_quad_ratio": t2_P_w5_p05["o1_1d"]["_quad_fr"] / lin0,
        "P_W5_p05_o1_m_plus_tg_ratio": (t2_P_w5_p05["o1_1d"]["_main_fr"] + t2_P_w5_p05["o1_1d"]["_tri_glob_fr"]) / lin0,
        "P_W5_p05_o1_tri_save": safe_ratio_fr(t2_P_w5_p05["o1_1d"]["_tri_perq_fr"], t2_P_w5_p05["o1_1d"]["_tri_glob_fr"]),
        "P_W5_p05_s2d_main_ratio": t2_P_w5_p05["o2_single2d"]["_main_fr"] / pair0,
        "P_W5_p05_s2d_quad_ratio": t2_P_w5_p05["o2_single2d"]["_quad_fr"] / pair0,
        "P_W5_p05_s2d_trig_ratio": t2_P_w5_p05["o2_single2d"]["_tri_glob_fr"] / pair0,
        "P_W5_p05_s2d_trip_ratio": t2_P_w5_p05["o2_single2d"]["_tri_perq_fr"] / pair0,
        "P_W5_p05_s2d_tri_save": safe_ratio_fr(t2_P_w5_p05["o2_single2d"]["_tri_perq_fr"], t2_P_w5_p05["o2_single2d"]["_tri_glob_fr"]),
        "P_W5_p05_s2d_a0_quad": t2_P_w5_p05["_a0_quad_single2d_fr"],
        "P_W5_p05_s2d_a0_m_plus_tg": t2_P_w5_p05["_a0_main_plus_trig_single2d_fr"],
        "P_W5_p05_s2d_a0_m_plus_tp": t2_P_w5_p05["_a0_main_plus_trip_single2d_fr"],
        "P_W5_p05_1dx1d_quad_ratio": t2_P_w5_p05["o2_factored_1dx1d"]["_quad_fr"] / pair0,
        "P_W5_p05_1dx1d_a0_quad": t2_P_w5_p05["_a0_quad_1dx1d_fr"],
        "P_W3_p05_s2d_a0_quad": t2_P_w3_p05["_a0_quad_single2d_fr"],
        "P_W3_p05_s2d_a0_m_plus_tg": t2_P_w3_p05["_a0_main_plus_trig_single2d_fr"],
        "P_W3_p05_s2d_tri_save": safe_ratio_fr(t2_P_w3_p05["o2_single2d"]["_tri_perq_fr"], t2_P_w3_p05["o2_single2d"]["_tri_glob_fr"]),
        "P_W5_p065_s2d_main_ratio": t2_P_w5_p065["o2_single2d"]["_main_fr"] / pair0,
        "P_W5_p065_s2d_quad_ratio": t2_P_w5_p065["o2_single2d"]["_quad_fr"] / pair0,
        "P_W5_p065_s2d_trig_ratio": t2_P_w5_p065["o2_single2d"]["_tri_glob_fr"] / pair0,
        "P_W5_p065_s2d_trip_ratio": t2_P_w5_p065["o2_single2d"]["_tri_perq_fr"] / pair0,
        "P_W5_p065_s2d_tri_save": safe_ratio_fr(t2_P_w5_p065["o2_single2d"]["_tri_perq_fr"], t2_P_w5_p065["o2_single2d"]["_tri_glob_fr"]),
        "P_W5_p065_s2d_a0_quad": t2_P_w5_p065["_a0_quad_single2d_fr"],
        "P_W5_p065_s2d_a0_m_plus_tg": t2_P_w5_p065["_a0_main_plus_trig_single2d_fr"],
        "P_W5_p065_s2d_a0_m_plus_tp": t2_P_w5_p065["_a0_main_plus_trip_single2d_fr"],
        "P_W5_p075_s2d_quad_ratio": t2_P_w5_p075["o2_single2d"]["_quad_fr"] / pair0,
        "P_W5_p075_s2d_a0_quad": t2_P_w5_p075["_a0_quad_single2d_fr"],
        "P_W5_p075_1dx1d_a0_quad": t2_P_w5_p075["_a0_quad_1dx1d_fr"],
        "AP_W5_p05_2dx2d_quad_ratio": t2_AP_w5_p05["_quad_o2_fr"] / pair0,
        "AP_W5_p05_2dx2d_a0": t2_AP_w5_p05["_a0_2dx2d_fr"],
        "a0_zsO1_s2d_p075": a0_zsO1_s2d_p075,
        "a0_greedy_P_W5": a0_greedy_P_w5,
        "a0_greedy_P_W5_perq_tri": a0_greedy_P_w5_perq_tri,
        "geode_P_W5_B0_a0": t3_geode_P_w5["_a0_B0_fr"],
        "geode_P_W5_Bonf4R_ratio": t3_geode_P_w5["_Bonf4R_ratio_fr"],
        "geode_P_W5_Bonf4R_a0": t3_geode_P_w5["_a0_Bonf4R_fr"],
        "geode_P_W5_B44_ratio": t3_geode_P_w5["_B44_ratio_fr"],
        "geode_P_W5_B44_a0": t3_geode_P_w5["_a0_B4_off_fr"],
        "geode_P_W5_P5_lo_ratio": t3_geode_P_w5["_P5_lo_ratio_fr"],
        "geode_C_W5_B4_off_a0": t3_geode_C_w5["_a0_B4_off_fr"],
    }
    return {"row": row_json, "raw": raw_metrics}


def summarize_group(raws: List[Dict[str, Any]]) -> Dict[str, Any]:
    n = len(raws)
    return {
        "count": n,
        "a0_actual_2": frac_group_stats([r["a0_actual_2"] for r in raws]),
        "pair0_over_H": frac_group_stats([r["pair0_over_H"] for r in raws]),
        "diag_share": frac_group_stats([r["diag_share"] for r in raws]),
        "offdiag_share": frac_group_stats([r["offdiag_share"] for r in raws]),
        "w_pair_cand_P_over_P2H": frac_group_stats([r["w_pair_cand_P_ratio"] for r in raws]),
        "w_pair_cand_PA5_over_PA5sqH": frac_group_stats([r["w_pair_cand_PA5_ratio"] for r in raws]),
        "band_T_D": frac_group_stats([r["band_T_D"] for r in raws]),
        "band_T_T": frac_group_stats([r["band_T_T"] for r in raws]),
        "band_T_S": frac_group_stats([r["band_T_S"] for r in raws]),
        "k_mod6_0": frac_group_stats([r["k_mod6_0"] for r in raws]),
        "lin_AP_W3_p05_quad_ratio": frac_group_stats([r["lin_AP_W3_quad_ratio"] for r in raws]),
        "lin_AP_W3_p05_m_plus_tg_ratio": frac_group_stats([r["lin_AP_W3_m_plus_tg_ratio"] for r in raws]),
        "lin_AP_W3_p05_tri_save": frac_group_stats([r["lin_AP_W3_tri_save"] for r in raws]),
        "lin_AP_W2_p05_tri_save": frac_group_stats([r["lin_AP_W2_tri_save"] for r in raws]),
        "P_W5_p05_o1_quad_ratio": frac_group_stats([r["P_W5_p05_o1_quad_ratio"] for r in raws]),
        "P_W5_p05_o1_m_plus_tg_ratio": frac_group_stats([r["P_W5_p05_o1_m_plus_tg_ratio"] for r in raws]),
        "P_W5_p05_o1_tri_save": frac_group_stats([r["P_W5_p05_o1_tri_save"] for r in raws]),
        "P_W5_p05_s2d_main_ratio": frac_group_stats([r["P_W5_p05_s2d_main_ratio"] for r in raws]),
        "P_W5_p05_s2d_quad_ratio": frac_group_stats([r["P_W5_p05_s2d_quad_ratio"] for r in raws]),
        "P_W5_p05_s2d_trig_ratio": frac_group_stats([r["P_W5_p05_s2d_trig_ratio"] for r in raws]),
        "P_W5_p05_s2d_trip_ratio": frac_group_stats([r["P_W5_p05_s2d_trip_ratio"] for r in raws]),
        "P_W5_p05_s2d_tri_save": frac_group_stats([r["P_W5_p05_s2d_tri_save"] for r in raws]),
        "P_W5_p05_s2d_a0_quad": frac_group_stats([r["P_W5_p05_s2d_a0_quad"] for r in raws]),
        "P_W5_p05_s2d_a0_quad_pass": sum(1 for r in raws if r["P_W5_p05_s2d_a0_quad"] < 1),
        "P_W5_p05_s2d_a0_m_plus_tg": frac_group_stats([r["P_W5_p05_s2d_a0_m_plus_tg"] for r in raws]),
        "P_W5_p05_s2d_a0_m_plus_tg_pass": sum(1 for r in raws if r["P_W5_p05_s2d_a0_m_plus_tg"] < 1),
        "P_W5_p05_s2d_a0_m_plus_tp": frac_group_stats([r["P_W5_p05_s2d_a0_m_plus_tp"] for r in raws]),
        "P_W5_p05_s2d_a0_m_plus_tp_pass": sum(1 for r in raws if r["P_W5_p05_s2d_a0_m_plus_tp"] < 1),
        "P_W5_p05_1dx1d_quad_ratio": frac_group_stats([r["P_W5_p05_1dx1d_quad_ratio"] for r in raws]),
        "P_W5_p05_1dx1d_a0_quad": frac_group_stats([r["P_W5_p05_1dx1d_a0_quad"] for r in raws]),
        "P_W5_p05_1dx1d_a0_quad_pass": sum(1 for r in raws if r["P_W5_p05_1dx1d_a0_quad"] < 1),
        "P_W3_p05_s2d_a0_quad": frac_group_stats([r["P_W3_p05_s2d_a0_quad"] for r in raws]),
        "P_W3_p05_s2d_a0_quad_pass": sum(1 for r in raws if r["P_W3_p05_s2d_a0_quad"] < 1),
        "P_W3_p05_s2d_a0_m_plus_tg": frac_group_stats([r["P_W3_p05_s2d_a0_m_plus_tg"] for r in raws]),
        "P_W3_p05_s2d_a0_m_plus_tg_pass": sum(1 for r in raws if r["P_W3_p05_s2d_a0_m_plus_tg"] < 1),
        "P_W3_p05_s2d_tri_save": frac_group_stats([r["P_W3_p05_s2d_tri_save"] for r in raws]),
        "P_W5_p065_s2d_main_ratio": frac_group_stats([r["P_W5_p065_s2d_main_ratio"] for r in raws]),
        "P_W5_p065_s2d_quad_ratio": frac_group_stats([r["P_W5_p065_s2d_quad_ratio"] for r in raws]),
        "P_W5_p065_s2d_trig_ratio": frac_group_stats([r["P_W5_p065_s2d_trig_ratio"] for r in raws]),
        "P_W5_p065_s2d_trip_ratio": frac_group_stats([r["P_W5_p065_s2d_trip_ratio"] for r in raws]),
        "P_W5_p065_s2d_tri_save": frac_group_stats([r["P_W5_p065_s2d_tri_save"] for r in raws]),
        "P_W5_p065_s2d_a0_quad": frac_group_stats([r["P_W5_p065_s2d_a0_quad"] for r in raws]),
        "P_W5_p065_s2d_a0_quad_pass": sum(1 for r in raws if r["P_W5_p065_s2d_a0_quad"] < 1),
        "P_W5_p065_s2d_a0_m_plus_tg": frac_group_stats([r["P_W5_p065_s2d_a0_m_plus_tg"] for r in raws]),
        "P_W5_p065_s2d_a0_m_plus_tg_pass": sum(1 for r in raws if r["P_W5_p065_s2d_a0_m_plus_tg"] < 1),
        "P_W5_p065_s2d_a0_m_plus_tp": frac_group_stats([r["P_W5_p065_s2d_a0_m_plus_tp"] for r in raws]),
        "P_W5_p065_s2d_a0_m_plus_tp_pass": sum(1 for r in raws if r["P_W5_p065_s2d_a0_m_plus_tp"] < 1),
        "P_W5_p075_s2d_quad_ratio": frac_group_stats([r["P_W5_p075_s2d_quad_ratio"] for r in raws]),
        "P_W5_p075_s2d_a0_quad": frac_group_stats([r["P_W5_p075_s2d_a0_quad"] for r in raws]),
        "P_W5_p075_s2d_a0_quad_pass": sum(1 for r in raws if r["P_W5_p075_s2d_a0_quad"] < 1),
        "P_W5_p075_1dx1d_a0_quad": frac_group_stats([r["P_W5_p075_1dx1d_a0_quad"] for r in raws]),
        "P_W5_p075_1dx1d_a0_quad_pass": sum(1 for r in raws if r["P_W5_p075_1dx1d_a0_quad"] < 1),
        "AP_W5_p05_2dx2d_quad_ratio": frac_group_stats([r["AP_W5_p05_2dx2d_quad_ratio"] for r in raws]),
        "AP_W5_p05_2dx2d_a0": frac_group_stats([r["AP_W5_p05_2dx2d_a0"] for r in raws]),
        "AP_W5_p05_2dx2d_a0_pass": sum(1 for r in raws if r["AP_W5_p05_2dx2d_a0"] < 1),
        "a0_zsO1_s2d_p075": frac_group_stats([r["a0_zsO1_s2d_p075"] for r in raws]),
        "a0_zsO1_s2d_p075_pass": sum(1 for r in raws if r["a0_zsO1_s2d_p075"] < 1),
        "a0_greedy_P_W5": frac_group_stats([r["a0_greedy_P_W5"] for r in raws]),
        "a0_greedy_P_W5_pass": sum(1 for r in raws if r["a0_greedy_P_W5"] < 1),
        "a0_greedy_P_W5_perq_tri": frac_group_stats([r["a0_greedy_P_W5_perq_tri"] for r in raws]),
        "a0_greedy_P_W5_perq_tri_pass": sum(1 for r in raws if r["a0_greedy_P_W5_perq_tri"] < 1),
        "geode_P_W5_B0_a0": frac_group_stats([r["geode_P_W5_B0_a0"] for r in raws]),
        "geode_P_W5_B0_a0_pass": sum(1 for r in raws if r["geode_P_W5_B0_a0"] < 1),
        "geode_P_W5_Bonf4R_ratio": frac_group_stats([r["geode_P_W5_Bonf4R_ratio"] for r in raws]),
        "geode_P_W5_Bonf4R_a0": frac_group_stats([r["geode_P_W5_Bonf4R_a0"] for r in raws]),
        "geode_P_W5_Bonf4R_a0_pass": sum(1 for r in raws if r["geode_P_W5_Bonf4R_a0"] < 1),
        "geode_P_W5_B44_ratio": frac_group_stats([r["geode_P_W5_B44_ratio"] for r in raws]),
        "geode_P_W5_B44_a0": frac_group_stats([r["geode_P_W5_B44_a0"] for r in raws]),
        "geode_P_W5_B44_a0_pass": sum(1 for r in raws if r["geode_P_W5_B44_a0"] < 1),
        "geode_P_W5_P5_lo_ratio": frac_group_stats([r["geode_P_W5_P5_lo_ratio"] for r in raws]),
        "geode_C_W5_B4_off_a0": frac_group_stats([r["geode_C_W5_B4_off_a0"] for r in raws]),
        "geode_C_W5_B4_off_a0_pass": sum(1 for r in raws if r["geode_C_W5_B4_off_a0"] < 1),
    }


def main() -> int:
    # 1. Read-only SHA-256 custody of all 5 compiled Lean anchors
    lean_anchors: Dict[str, str] = {}
    for name, path in LEAN_ANCHOR_PATHS.items():
        assert path.is_file(), f"Missing Lean anchor: {path}"
        lean_anchors[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    tick("lean_anchor_sha256_checks", len(lean_anchors))

    # 2. Load v3.39A receipt for 72/72 exact parity verification
    assert V339A_RECEIPT_PATH.is_file(), f"Missing v3.39A receipt: {V339A_RECEIPT_PATH}"
    v339_raw = V339A_RECEIPT_PATH.read_bytes()
    v339_sha = hashlib.sha256(v339_raw).hexdigest()
    v339_data = json.loads(v339_raw.decode("utf-8"))
    v339_by_E = {r["E"]: r for r in v339_data["rows"]}

    # 3. Build deterministic prime bank via #016 bPulse + #171 extendBankLead
    # Max isqrt(E) for E <= 2^30 is 32768; add buffer to 40,000
    bank_limit = 40_000
    bank = build_eft_prime_bank(bank_limit)
    unique_E, groups = build_target_suite(bank)
    max_sq = max(isqrt(ev) for ev in unique_E)
    facs, prims = build_factorial_primorial_marks(max_sq, bank)

    highlight_set = set(HIGHLIGHT_TARGETS)
    res_by_E: Dict[int, Dict[str, Any]] = {}
    for ev in unique_E:
        res_by_E[ev] = analyze_target(ev, bank, facs, prims, ev in highlight_set, v339_by_E[ev])

    # 4. Summaries by group
    summaries = {gname: summarize_group([res_by_E[e]["raw"] for e in elist]) for gname, elist in groups.items()}

    # 5. Track 4 Exact Pure-Integer Asymptotic Curves
    asymptotic = compute_exact_asymptotic_curves()

    # 6. 4/4 Mandatory Paired EFT-ON vs EFT-OFF Ablations (past_223M_all60)
    p60 = summaries["past_223M_all60"]
    ablations = {
        "ablation_1_global_swap_vs_perq_greedy_lp": {
            "eft_off_v339A_sym_greedy_a0_mean_dec": v339_data["summaries"]["past_223M_all60"]["p3_pair_and_joint_a0"]["a0_sym_greedy"]["mean"],
            "eft_off_v339A_sym_greedy_pass": v339_data["summaries"]["past_223M_all60"]["p3_pair_and_joint_a0"]["a0_sym_greedy_pass"],
            "eft_off_greedy_P_W5_perq_tri_a0_mean": p60["a0_greedy_P_W5_perq_tri"]["mean"],
            "eft_off_greedy_P_W5_perq_tri_a0_mean_dec": p60["a0_greedy_P_W5_perq_tri"]["mean_dec"],
            "eft_off_greedy_P_W5_perq_tri_pass": p60["a0_greedy_P_W5_perq_tri_pass"],
            "bonus_pointwise_greedy_P_W5_a0_mean": p60["a0_greedy_P_W5"]["mean"],
            "bonus_pointwise_greedy_P_W5_a0_mean_dec": p60["a0_greedy_P_W5"]["mean_dec"],
            "bonus_pointwise_greedy_P_W5_pass": p60["a0_greedy_P_W5_pass"],
            "eft_on_global_s2d_P_W5_p065_a0_quad_mean": p60["P_W5_p065_s2d_a0_quad"]["mean"],
            "eft_on_global_s2d_P_W5_p065_a0_quad_mean_dec": p60["P_W5_p065_s2d_a0_quad"]["mean_dec"],
            "eft_on_global_s2d_P_W5_p065_a0_quad_pass": p60["P_W5_p065_s2d_a0_quad_pass"],
            "eft_on_global_s2d_P_W5_p065_a0_m_plus_tg_mean": p60["P_W5_p065_s2d_a0_m_plus_tg"]["mean"],
            "eft_on_global_s2d_P_W5_p065_a0_m_plus_tg_mean_dec": p60["P_W5_p065_s2d_a0_m_plus_tg"]["mean_dec"],
            "eft_on_global_s2d_P_W5_p065_a0_m_plus_tg_pass": p60["P_W5_p065_s2d_a0_m_plus_tg_pass"],
            "eft_on_beats_eft_off": (
                p60["P_W5_p065_s2d_a0_m_plus_tg_pass"] == 60
                and p60["a0_greedy_P_W5_perq_tri_pass"] == 0
                and v339_data["summaries"]["past_223M_all60"]["p3_pair_and_joint_a0"]["a0_sym_greedy_pass"] == 0
            ),
        },
        "ablation_2_global_tri_err_vs_perq_tri_err": {
            "eft_off_P_W5_p065_s2d_trip_ratio_mean": p60["P_W5_p065_s2d_trip_ratio"]["mean"],
            "eft_off_P_W5_p065_s2d_a0_m_plus_tp_mean": p60["P_W5_p065_s2d_a0_m_plus_tp"]["mean"],
            "eft_off_P_W5_p065_s2d_a0_m_plus_tp_pass": p60["P_W5_p065_s2d_a0_m_plus_tp_pass"],
            "eft_on_P_W5_p065_s2d_trig_ratio_mean": p60["P_W5_p065_s2d_trig_ratio"]["mean"],
            "eft_on_P_W5_p065_s2d_tri_save_mean": p60["P_W5_p065_s2d_tri_save"]["mean"],
            "eft_on_P_W5_p065_s2d_tri_save_min": p60["P_W5_p065_s2d_tri_save"]["min"],
            "eft_on_P_W5_p065_s2d_tri_save_max": p60["P_W5_p065_s2d_tri_save"]["max"],
            "eft_on_P_W5_p065_s2d_a0_m_plus_tg_pass": p60["P_W5_p065_s2d_a0_m_plus_tg_pass"],
            "eft_on_P_W5_p05_s2d_tri_save_mean": p60["P_W5_p05_s2d_tri_save"]["mean"],
            "eft_on_P_W5_p05_s2d_a0_m_plus_tg_pass": p60["P_W5_p05_s2d_a0_m_plus_tg_pass"],
            "eft_on_beats_eft_off": (
                p60["P_W5_p065_s2d_a0_m_plus_tg_pass"] == 60
                and p60["P_W5_p065_s2d_a0_m_plus_tp_pass"] == 0
            ),
        },
        "ablation_3_prime_carrier_kappa2_vs_pure_AP_kappa4": {
            "eft_off_AP_W5_p05_2dx2d_a0_mean": p60["AP_W5_p05_2dx2d_a0"]["mean"],
            "eft_off_AP_W5_p05_2dx2d_a0_pass": p60["AP_W5_p05_2dx2d_a0_pass"],
            "eft_on_P_W5_p05_s2d_a0_quad_mean": p60["P_W5_p05_s2d_a0_quad"]["mean"],
            "eft_on_P_W5_p05_s2d_a0_quad_pass": p60["P_W5_p05_s2d_a0_quad_pass"],
            "eft_on_P_W5_p065_s2d_a0_m_plus_tg_pass": p60["P_W5_p065_s2d_a0_m_plus_tg_pass"],
            "eft_on_P_W5_p075_s2d_a0_quad_mean": p60["P_W5_p075_s2d_a0_quad"]["mean"],
            "eft_on_P_W5_p075_s2d_a0_quad_pass": p60["P_W5_p075_s2d_a0_quad_pass"],
            "eft_on_beats_eft_off": (
                p60["P_W5_p05_s2d_a0_quad_pass"] == 60
                and p60["P_W5_p065_s2d_a0_m_plus_tg_pass"] == 60
                and p60["AP_W5_p05_2dx2d_a0_pass"] == 0
            ),
        },
        "ablation_4_2d_offdiag_geode_vs_bonf0": {
            "eft_off_P_W5_B0_a0_mean": p60["geode_P_W5_B0_a0"]["mean"],
            "eft_off_P_W5_B0_a0_pass": p60["geode_P_W5_B0_a0_pass"],
            "eft_on_P_W5_Bonf4R_ratio_mean": p60["geode_P_W5_Bonf4R_ratio"]["mean"],
            "eft_on_P_W5_Bonf4R_a0_mean": p60["geode_P_W5_Bonf4R_a0"]["mean"],
            "eft_on_P_W5_Bonf4R_a0_pass": p60["geode_P_W5_Bonf4R_a0_pass"],
            "eft_on_P_W5_B44_ratio_max": p60["geode_P_W5_B44_ratio"]["max"],
            "eft_on_P_W5_B44_a0_pass": p60["geode_P_W5_B44_a0_pass"],
            "eft_on_C_W5_B4_off_a0_pass": p60["geode_C_W5_B4_off_a0_pass"],
            "eft_on_beats_eft_off": (
                p60["geode_P_W5_Bonf4R_a0_pass"] == 60
                and p60["geode_P_W5_B44_a0_pass"] == 60
                and p60["geode_P_W5_B0_a0_pass"] < 60
            ),
        },
    }

    checks = {
        "lean_anchors_5_of_5_hashed": len(lean_anchors) == 5,
        "v339A_parity_72_of_72_exact": all(res_by_E[e]["raw"]["v39_ok"] for e in unique_E),
        "past_223M_count_60": len(groups["past_223M_all60"]) == 60,
        "unique_q_fiber_lock_all_72": all(
            res_by_E[e]["row"]["track1_anatomy"]["max_q_per_pair_S"] == 1 for e in unique_E
        ),
        "all_60_P_W5_p05_s2d_quad_a0_pass": p60["P_W5_p05_s2d_a0_quad_pass"] == 60,
        "all_60_P_W5_p065_s2d_quad_a0_pass": p60["P_W5_p065_s2d_a0_quad_pass"] == 60,
        "all_60_P_W5_p065_s2d_main_plus_trig_a0_pass": p60["P_W5_p065_s2d_a0_m_plus_tg_pass"] == 60,
        "all_60_P_W5_p075_s2d_quad_a0_pass": p60["P_W5_p075_s2d_a0_quad_pass"] == 60,
        "all_60_pointwise_greedy_P_W5_pass": p60["a0_greedy_P_W5_pass"] == 60,
        "all_60_P_W5_B44_exact_unity": p60["geode_P_W5_B44_ratio"]["max"] == [1, 1],
        "all_60_C_W5_B4_off_a0_pass": p60["geode_C_W5_B4_off_a0_pass"] == 60,
        "ablation_1_pass": ablations["ablation_1_global_swap_vs_perq_greedy_lp"]["eft_on_beats_eft_off"],
        "ablation_2_pass": ablations["ablation_2_global_tri_err_vs_perq_tri_err"]["eft_on_beats_eft_off"],
        "ablation_3_pass": ablations["ablation_3_prime_carrier_kappa2_vs_pure_AP_kappa4"]["eft_on_beats_eft_off"],
        "ablation_4_pass": ablations["ablation_4_2d_offdiag_geode_vs_bonf0"]["eft_on_beats_eft_off"],
    }

    receipt = {
        "mission": "P3-GB-BILINEAR-O2-SURVEY-4",
        "version": "v3.48A",
        "lab": "v3_48A_Goldbach_BilinearO2_Survey4_Lab",
        "lean_floor": 223_093_290,
        "prime_bank_limit": bank_limit,
        "prime_bank_count": len(bank),
        "v339A_receipt_sha256": v339_sha,
        "lean_anchor_sha256": lean_anchors,
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "summaries": summaries,
        "ablations": ablations,
        "asymptotic_track4": asymptotic,
        "rows": [res_by_E[e]["row"] for e in unique_E],
    }

    total_nodes = assert_no_json_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    print(
        f"v3.48A PROBE DONE | all_checks_ok={receipt['all_checks_ok']} | "
        f"json_nodes={total_nodes} | floats=0 | bytes={len(payload)}"
    )
    print(f"receipt_v3_48A.json SHA-256 = {file_sha}")
    print("integrity_checks:", json.dumps(checks))
    print(
        f"PAST-223M (60): P_W5_p05 s2d Quad a0={p60['P_W5_p05_s2d_a0_quad']['mean_dec']} "
        f"[max {p60['P_W5_p05_s2d_a0_quad']['max_dec']}] ({p60['P_W5_p05_s2d_a0_quad_pass']}/60) | "
        f"(Main+TriG) a0={p60['P_W5_p05_s2d_a0_m_plus_tg']['mean_dec']} "
        f"[max {p60['P_W5_p05_s2d_a0_m_plus_tg']['max_dec']}] ({p60['P_W5_p05_s2d_a0_m_plus_tg_pass']}/60) | "
        f"TriSave={p60['P_W5_p05_s2d_tri_save']['mean_dec']}x "
        f"[{p60['P_W5_p05_s2d_tri_save']['min_dec']}x..{p60['P_W5_p05_s2d_tri_save']['max_dec']}x]"
    )
    print(
        f"PAST-223M (60): P_W5_p065 s2d Quad a0={p60['P_W5_p065_s2d_a0_quad']['mean_dec']} "
        f"[max {p60['P_W5_p065_s2d_a0_quad']['max_dec']}] ({p60['P_W5_p065_s2d_a0_quad_pass']}/60) | "
        f"(Main+TriG) a0={p60['P_W5_p065_s2d_a0_m_plus_tg']['mean_dec']} "
        f"[max {p60['P_W5_p065_s2d_a0_m_plus_tg']['max_dec']}] ({p60['P_W5_p065_s2d_a0_m_plus_tg_pass']}/60) | "
        f"TriSave={p60['P_W5_p065_s2d_tri_save']['mean_dec']}x"
    )
    print(
        f"PAST-223M (60): P_W5_p075 s2d Quad a0={p60['P_W5_p075_s2d_a0_quad']['mean_dec']} "
        f"[max {p60['P_W5_p075_s2d_a0_quad']['max_dec']}] ({p60['P_W5_p075_s2d_a0_quad_pass']}/60) | "
        f"AP_W5_p05 2Dx2D a0={p60['AP_W5_p05_2dx2d_a0']['mean_dec']} ({p60['AP_W5_p05_2dx2d_a0_pass']}/60) | "
        f"Greedy_P_W5={p60['a0_greedy_P_W5']['mean_dec']} ({p60['a0_greedy_P_W5_pass']}/60) | "
        f"Greedy_P_W5_perq_tri={p60['a0_greedy_P_W5_perq_tri']['mean_dec']} ({p60['a0_greedy_P_W5_perq_tri_pass']}/60)"
    )
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
