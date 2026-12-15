#!/usr/bin/env python3
"""
Tachikoma Mission P3-GB-ROWSPACE-DUAL-O2-SURVEY-6 (v3.55A):
  Front-Burner Goldbach Survey 6 -- Exact Row-Space Dual Identity on
  PairCand_{P, W_5}(E) q-Outer & Orthogonal Conditional-x_1 Slices,
  Zero-GCD Mobius Coprime vs Shared-Factor OffDiag Anatomy, and
  BDH Sub-Poisson Fano Dissection.

Four Core Scientific Experiments (100% pure int / Fraction arithmetic, ZERO JSON floats):
  Experiment 1: Exact Row-Space Dual Identity on Goldbach Global Single-2D
                PairCand_{P, W_5}(E) q-Outer slices across all 72 targets
                (60 past 223,093,290 at p_0^{0.5}, p_0^{0.65}, p_0^{0.75})
                and all 13 p_0^{0.85} highlights (bit-for-bit v3.52A parity):
                - Verifies sliceErr_q == sum_{v in S_q} rowCentered_{2P}(v) and
                  Diag_q + OffDiag_q == RowDiag_q + RowOffDiag_q (both mass_weighted
                  and unweighted) with 0 rational discrepancy.
                - Exact 3-way anatomy RowOffDiag_q == MirrorTwin (+100%) + SharedArm + Disjoint.
                - Exact max |sw_{2P}(v)|, max sw_{2P}(v)^2 * G_{2P}(D), RowDiag_q / sum q,
                  and exact zero-gcd Mobius coprime vs shared-factor + sign + order anatomy
                  on 8 representative A1/A2/A3/adv_min_s targets across p_0^{0.5}..p_0^{0.85}.
  Experiment 2: Exact Row-Space Dual Identity on Goldbach Orthogonal Cond-x_1 Champion
                (E_raw == E_cond + E_bias) vs Raw x_1 across ALL 60 past_223M_all60
                targets at p_0^{0.75} AND all 13 highlight targets across
                p_0^{0.5}..p_0^{0.85}, plus 250M -> 500M -> 1B scaling ladders.
  Experiment 3: Exact Dissection of BDH Sub-Poisson Fano_BDH = V_BDH / DiagSub <= 0.7018 < 1
                across all 60 past_223M_all60 targets:
                - 3-band split (Band D/T/S), per-q fano(q) stats, pure-int ln(q)/ln(P_2)
                  Montgomery BDH bins, 3-carrier attribution (C_{W_5} vs P vs P_{W_5} vs
                  random-thinning prediction), phi(q)-centering delta, and explicit pure-Q
                  upper-bound checks (V_BDH <= DiagSub, V_BDH <= (3/4)*DiagSub,
                  V_BDH + MeanShift <= DiagSub).
  Experiment 4: Mandatory 4/4 paired EFT-ON vs EFT-OFF ablations (including classical
                raw-capacity subtraction R50-DRIFT-RETIRE-HEADROUGH).

Strict Custody, NFF-LAW-2c & 0xFF Hygiene:
  - Pure Python stdlib ONLY; native #016 bPulse + #171 extendBankLead prime bank.
  - Zero gcd / Euclidean loops / 3-arg pow / var-step slices / flat spf-lpf tables / CSV.
  - Zero JSON floats; all rationals as reduced [num, den] pairs (< 3600 digits).
  - Verifies 6/6 master Crystal SHA-256s matching v3.54.0 and pins 9/9 upstream anchors.
  - 100% deterministic JSON output (byte-identical SHA-256 across 2x fresh replays).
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
WORKSPACE_ROOT = REPO_EFT.parent
CRYSTAL_DIR = WORKSPACE_ROOT / "EFT_Precomputed_Space/theorem_crystal"
RECEIPT_PATH = LAB_DIR / "receipt_v3_55A_goldbach_rowspace_dual_o2.json"

V352A_LAB = REPO_EFT / "research/v3_52A_Goldbach_BilinearDispersion_Survey5_Lab"
V352A_RECEIPT_PATH = V352A_LAB / "receipt_v3_52A.json"

MASTER_CRYSTAL_EXPECTED = {
    "eft_theorem_crystal_ro.sqlite": "86b045d76337236a0d916def2e4e6e34ee49712ca4f7f5d7168f32c8807ad479",
    "es_zeros_crystal_ro.sqlite": "10b7ff834fc5a49e206257328c2b52936ce0238c1a26860ce8adc63336c090ea",
    "fiberspace_5iber_crystal_ro.sqlite": "cbc3fec19b5b244a34e90e7bde14f73575b04ba51bff6df5ccc4e0d2bf354b50",
    "mission_roadmap_crystal_ro.sqlite": "2e668c9aff81a35375c3d1f2b07776bf822296f881a456d62420330cd04f2e88",
    "python_tools_crystal_ro.sqlite": "053dad4ebfb8ab2d08dd26ad611d8896c32ad8d13e605f28f0f713e78619759d",
    "research_runs_crystal_ro.sqlite": "23264bf73a2766e7f81f03fa3aef0c598a784e4b258da29fce084c54bd134373",
}

UPSTREAM_ANCHORS = {
    "RESULTS_v3_52A_GOLDBACH_BILINEAR_DISPERSION_SURVEY5.md": (
        V352A_LAB / "RESULTS_v3_52A_GOLDBACH_BILINEAR_DISPERSION_SURVEY5.md"
    ),
    "receipt_v3_52A.json": V352A_RECEIPT_PATH,
    "probe_v3_52A_goldbach_bilinear_dispersion_survey5.py": (
        V352A_LAB / "probe_v3_52A_goldbach_bilinear_dispersion_survey5.py"
    ),
    "RESULTS_v3_54A_LEGENDRE_STAGE5_DISPERSION_SURVEY6.md": (
        REPO_EFT / "research/v3_54A_Legendre_Stage5_Dispersion_Survey6_Lab/RESULTS_v3_54A_LEGENDRE_STAGE5_DISPERSION_SURVEY6.md"
    ),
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

MOBIUS_ANATOMY_TARGETS = (
    1_000_022,
    250_002_060,
    250_000_094,
    268_435_456,
    500_000_024,
    1_000_000_002,
    1_000_000_094,
    1_073_741_824,
)

SCALING_LADDERS = {
    "A1_primorial": [250_002_060, 500_029_530, 1_000_089_090],
    "A2_hard": [250_000_094, 493_896_118, 1_000_000_094],
    "A3_hard": [250_297_508, 500_000_024, 1_015_530_248],
    "adv_min_s_pow2": [268_435_456, 536_870_912, 1_073_741_824],
}

OPS: Dict[str, int] = {}


def tick(name: str, count: int = 1) -> None:
    OPS[name] = OPS.get(name, 0) + count


# ---------------------------------------------------------------------------
# Pure-Integer / Pure-Q Exact Helpers (ZERO Floats Anywhere)
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def q_pair(fr: Fraction, rounding: str = "ceil", max_bits: int = 512) -> List[int]:
    """
    Canonical reduced [num, den] exact rational pair (den > 0).
    Emits exact Fraction whenever num and den fit within max_bits (<= 155 digits,
    far below Python's 4300-digit stdlib json.loads limit); otherwise emits a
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


def to_frac(pair: List[int]) -> Fraction:
    return Fraction(pair[0], pair[1])


def frac_sha(fr: Fraction) -> str:
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def frac_dec_str(fr: Fraction, digits: int = 6) -> str:
    f = Fraction(fr)
    sign = "-" if f.numerator < 0 else ""
    scale = 10 ** digits
    whole = (abs(f.numerator) * scale + f.denominator // 2) // f.denominator
    ip, fp = divmod(whole, scale)
    if whole == 0:
        sign = ""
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


def assert_no_json_floats(obj: Any, path: str = "$") -> int:
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden JSON float at {path}: {obj!r}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        if abs(obj).bit_length() > 11_000:
            raise AssertionError(f"Oversized JSON integer (>3300 digits) at {path}")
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


def frac_group_stats(vals: List[Optional[Fraction]]) -> Dict[str, Any]:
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
# Compiled Lean Rung / Pronic & Exact 72-Target Suite (v3.52A Bit-For-Bit)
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

    high_v335a: List[int] = []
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
# Pure-Q QuadSupport + Exact v3.50.0 Signed Lambda2(D, m)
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
    Exact pure-Q implementation matching PureRatSelbergQuadFormMajorant.lean and
    LcmCollisionGroupingAndLambda2Weights.lean. Zero gcd calls via prime bitmasks.
    """
    act_ps = [p for p in primes_B if p <= d_cut]
    f_vals = [f_prime_fn(p) for p in act_ps]
    g_vals = [g_prime_fn(p) for p in act_ps]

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
        assert -1 <= wd <= 1
        best_w[d] = wd
    assert best_w[1] == Fraction(1, 1)

    dens = sorted({best_w[d].denominator for d, _, _, _, _ in entries})
    l_den = bank_lcm_list(dens, bank)
    w_int = {
        d: best_w[d].numerator * (l_den // best_w[d].denominator)
        for d, _, _, _, _ in entries
    }

    lam2_int: Dict[int, int] = {}
    f_by_mk: Dict[int, Fraction] = {0: Fraction(1, 1)}
    m_om_by_mk: Dict[int, int] = {0: 0}

    n_ent = len(entries)
    d_list = [(d, mk, w_int[d]) for d, mk, _, _, _ in entries]
    for i in range(n_ent):
        _, mk1, wi1 = d_list[i]
        lam2_int[mk1] = lam2_int.get(mk1, 0) + wi1 * wi1
        for j in range(i + 1, n_ent):
            _, mk2, wi2 = d_list[j]
            mk = mk1 | mk2
            lam2_int[mk] = lam2_int.get(mk, 0) + 2 * wi1 * wi2

    l_sq = l_den * l_den
    lam2: Dict[int, Fraction] = {}
    for mk, l_i in lam2_int.items():
        lam2[mk] = Fraction(l_i, l_sq)
        if mk not in f_by_mk:
            fm = Fraction(1, 1)
            om = 0
            tmp = mk
            while tmp:
                lb = tmp & -tmp
                idx_p = lb.bit_length() - 1
                fm *= f_vals[idx_p]
                om += 1
                tmp ^= lb
            f_by_mk[mk] = fm
            m_om_by_mk[mk] = om

    assert lam2[0] == Fraction(1, 1)
    mk_all = sorted(lam2.keys())
    main_chk = sum_fracs_balanced([lam2[mk] / f_by_mk[mk] for mk in mk_all])
    assert main_chk == inv_total_g

    d_nonempty_masks = [mk for _, mk, _, _, _ in entries if mk != 0]
    max_omega_d = max(om for _, _, om, _, _ in entries)
    tick("lambda2_support_builds")
    return {
        "d_cut": d_cut,
        "act_ps": act_ps,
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
        "mk_gt1": [mk for mk in mk_all if mk != 0],
        "lam2": lam2,
        "lam2_int": lam2_int,
        "f_by_mk": f_by_mk,
        "m_om_by_mk": m_om_by_mk,
    }


def make_submask_enumerator(qs: Dict[str, Any]):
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
# Experiments 1 & 2: Exact Row-Space Dual (q-Outer & Cond-x_1) + Mobius Anatomy
# ---------------------------------------------------------------------------

def eval_cutoff_rowspace_dual(
    E: int,
    s: int,
    pair0: Fraction,
    h_pronic: Fraction,
    rhs_a0: Fraction,
    b_act: List[int],
    d_cut: int,
    q_pa5_xs: List[Tuple[int, List[int]]],
    x_bits_max: Dict[int, int],
    bank: List[int],
    v52_cut: Dict[str, Any],
    do_mobius_anatomy: bool,
    do_x_rowspace: bool,
) -> Dict[str, Any]:
    """
    100% Exact Fraction/int evaluation for a single (E, d_cut):
      - Matches receipt_v3_52A.json bit-for-bit on totalG, main, quad, GroupedTri, q_outer!
      - Verifies exact q-outer Row-Space Dual Identity:
          sliceErr_q == sum_{v in S_q} rowCentered_{2P}(v),
          Diag_q + OffDiag_q == RowDiag_q + RowOffDiag_q (mass_weighted & unweighted),
          RowOffDiag_q == RowDiag_q (MirrorTwin) + RowSharedArm_q + RowDisjoint_q!
      - Optional zero-gcd Mobius coprime vs shared-factor & sign/order anatomy of OffDiag_q_mass.
      - Optional Orthogonal Cond-x_1 vs Raw x_1 Row-Space Dual Identity (E_raw == E_cond + E_bias).
    """
    qs1 = build_quad_support_and_lambda2(b_act, d_cut, f1_p, g1_p, bank)
    qs2 = build_quad_support_and_lambda2(b_act, d_cut, f2p_p, g2p_p, bank)
    k_act = len(qs2["act_ps"])
    bit_mask_k = (1 << k_act) - 1

    d1_masks = qs1["d_masks"]
    d2_masks = qs2["d_masks"]
    l1_sq = qs1["l_sq"]
    l2_den = qs2["l_den"]
    l2_sq = qs2["l_sq"]
    g2 = qs2["total_g"]
    inv_g2 = qs2["inv_total_g"]
    g2_n, g2_d = g2.numerator, g2.denominator
    den_q = l2_sq * g2_n
    den_q2 = den_q * den_q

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

    # Accumulators
    N_1 = 0
    N_2 = 0
    sum_q_act = 0
    q_act_card = 0
    sum_q2_tot = 0
    sum_q2_tot2 = 0
    quad1_num = 0
    quad2_num = 0

    A1_glob: Dict[int, int] = {mk: 0 for mk in mk1_gt1}
    A2_glob: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q2_A2: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_q2_tot_A: Dict[int, int] = {mk: 0 for mk in mk2_gt1}
    sum2_qA2_by_tot: Dict[int, Dict[int, int]] = {mk: {} for mk in mk2_gt1}

    # Exact q-outer Row-Space Dual accumulators (pure int scaled by den_q / den_q2!)
    sum_q_se_int = 0
    sum_q2_se2_int = 0
    sum_q2_rd_int = 0
    sum_q2_sh_int = 0
    mass_se2_by_tot: Dict[int, int] = {}
    mass_rd_by_tot: Dict[int, int] = {}
    mass_sh_by_tot: Dict[int, int] = {}
    unwt_mean_rd_by_tot: Dict[int, int] = {}
    max_abs_sw_i = 0

    # Optional x-outer map
    x_to_qinfo: Dict[int, List[Tuple[int, int, int, Dict[int, int]]]] = {}

    # Optional Mobius zero-gcd coprime vs shared-factor precomputation
    if do_mobius_anatomy:
        lam2_int = qs2["lam2_int"]
        om2 = qs2["m_om_by_mk"]
        L_f = bank_lcm_list(list({f2_by_mk[m].numerator for m in mk2_gt1}), bank) if mk2_gt1 else 1
        invf_int = {m: f2_by_mk[m].denominator * (L_f // f2_by_mk[m].numerator) for m in mk2_gt1}
        mults_g: Dict[int, List[int]] = {}
        for mk in mk2_gt1:
            sub = mk
            while sub:
                mults_g.setdefault(sub, []).append(mk)
                sub = (sub - 1) & mk
        multi_g = {g: ms for g, ms in mults_g.items() if len(ms) >= 2}
        single_g_set = {g for g, ms in mults_g.items() if len(ms) == 1}
        for g in single_g_set:
            assert mults_g[g] == [g], f"Divisor-closure check failed at mask {g}"
        m_to_mg: Dict[int, List[int]] = {mk: [] for mk in mk2_gt1}
        for g, ms in multi_g.items():
            for mk in ms:
                m_to_mg[mk].append(g)
        mu_mk = {g: (1 if (g.bit_count() % 2 == 0) else -1) for g in mults_g}

        C_d_m = sum((lam2_int[m] * invf_int[m]) ** 2 for m in mk2_gt1)
        C_p_m = sum((lam2_int[m] * invf_int[m]) ** 2 for m in mk2_gt1 if lam2_int[m] > 0)
        C_n_m = sum((lam2_int[m] * invf_int[m]) ** 2 for m in mk2_gt1 if lam2_int[m] < 0)
        C_1_m = sum((lam2_int[m] * invf_int[m]) ** 2 for m in mk2_gt1 if om2[m] == 1)
        C_2_m = sum((lam2_int[m] * invf_int[m]) ** 2 for m in mk2_gt1 if om2[m] >= 2)
        S_p_m = sum(lam2_int[m] * invf_int[m] for m in mk2_gt1 if lam2_int[m] > 0)
        S_n_m = sum(lam2_int[m] * invf_int[m] for m in mk2_gt1 if lam2_int[m] < 0)
        S_1_m = sum(lam2_int[m] * invf_int[m] for m in mk2_gt1 if om2[m] == 1)
        S_2_m = sum(lam2_int[m] * invf_int[m] for m in mk2_gt1 if om2[m] >= 2)
        sgC_m = sum(mu_mk[g] * (lam2_int[g] * invf_int[g]) ** 2 for g in single_g_set)
        mg_list = [
            (g, mu_mk[g], sum(lam2_int[m] * invf_int[m] for m in ms))
            for g, ms in multi_g.items()
        ]
        l2_L = {m: lam2_int[m] * L_f for m in mk2_gt1}
        l2_sq_L2 = {m: l2_L[m] * l2_L[m] for m in mk2_gt1}
        l2_sq_2Lf = {m: 2 * lam2_int[m] * lam2_int[m] * L_f * invf_int[m] for m in mk2_gt1}

        mob_b_diag: Dict[int, int] = {}
        mob_b_off: Dict[int, int] = {}
        mob_b_same: Dict[int, int] = {}
        mob_b_opp: Dict[int, int] = {}
        mob_b_11: Dict[int, int] = {}
        mob_b_12: Dict[int, int] = {}
        mob_b_22: Dict[int, int] = {}
        mob_b_cop: Dict[int, int] = {}

    for q, pa5_xs in q_pa5_xs:
        cnt = len(pa5_xs)
        if cnt == 0:
            continue
        N_1 += q * cnt
        h1: Dict[int, int] = {}
        for x in pa5_xs:
            u = x_bits_max[x] & bit_mask_k
            h1[u] = h1.get(u, 0) + 1

        # O1 1D exact quad & A1_glob
        q1_acc = 0
        for u, c in h1.items():
            sw1 = get_sw1(u)
            q1_acc += c * sw1 * sw1
            if u != 0:
                for mk in subs1(u):
                    A1_glob[mk] += q * c
        quad1_num += q * q1_acc

        if cnt < 2:
            continue

        tot_q = cnt * (cnt - 1)
        N_2 += q * tot_q
        q_act_card += 1
        sum_q_act += q
        sum_q2_tot += q * q * tot_q
        sum_q2_tot2 += q * q * tot_q * tot_q

        if do_x_rowspace:
            for x in pa5_xs:
                u1 = x_bits_max[x] & bit_mask_k
                lst = x_to_qinfo.get(x)
                if lst is None:
                    x_to_qinfo[x] = [(q, cnt, u1, h1)]
                else:
                    lst.append((q, cnt, u1, h1))

        # Exact O2 Row-Space & Pair-Union Pass over distinct bitmasks in h1
        items = list(h1.items())
        n_it = len(items)
        h2: Dict[int, int] = {}
        se_row_i = 0
        rd_row_i = 0
        sum_Rx2_i = 0
        q2_acc = 0

        for i in range(n_it):
            u1, c1 = items[i]
            rx_i = 0
            if c1 >= 2:
                ce_diag = c1 - 1
                h2[u1] = h2.get(u1, 0) + c1 * ce_diag
                sw = get_sw2(u1)
                asw = abs(sw)
                if asw > max_abs_sw_i:
                    max_abs_sw_i = asw
                sw2 = sw * sw
                q2_acc += c1 * ce_diag * sw2
                ri = sw2 * g2_n - l2_sq * g2_d
                rx_i += ce_diag * ri
                rd_row_i += c1 * ce_diag * ri * ri
            for j in range(n_it):
                if j == i:
                    continue
                u2, c2 = items[j]
                u12 = u1 | u2
                if j > i:
                    h2[u12] = h2.get(u12, 0) + 2 * c1 * c2
                sw = get_sw2(u12)
                asw = abs(sw)
                if asw > max_abs_sw_i:
                    max_abs_sw_i = asw
                sw2 = sw * sw
                if j > i:
                    q2_acc += 2 * c1 * c2 * sw2
                ri = sw2 * g2_n - l2_sq * g2_d
                rx_i += c2 * ri
                rd_row_i += c1 * c2 * ri * ri
            se_row_i += c1 * rx_i
            sum_Rx2_i += c1 * rx_i * rx_i

        # Exact algebraic check: sliceErr_q == sum_{v in S_q} rowCentered_{2P}(v)!
        se_mod_i = q2_acc * g2_n - tot_q * l2_sq * g2_d
        assert se_row_i == se_mod_i, f"sliceErr_q row-space mismatch at E={E}, q={q}"
        quad2_num += q * q2_acc
        sum_q_se_int += q * se_row_i

        se2_i = se_row_i * se_row_i
        sh_row_i = 4 * (sum_Rx2_i - rd_row_i)
        q2_val = q * q
        sum_q2_se2_int += q2_val * se2_i
        sum_q2_rd_int += q2_val * rd_row_i
        sum_q2_sh_int += q2_val * sh_row_i

        mass_se2_by_tot[tot_q] = mass_se2_by_tot.get(tot_q, 0) + q * se2_i
        mass_rd_by_tot[tot_q] = mass_rd_by_tot.get(tot_q, 0) + q * rd_row_i
        mass_sh_by_tot[tot_q] = mass_sh_by_tot.get(tot_q, 0) + q * sh_row_i
        unwt_mean_rd_by_tot[tot_q] = unwt_mean_rd_by_tot.get(tot_q, 0) + rd_row_i

        # Sparse divisor counts aq2_nz for Diag_q & Mobius anatomy
        aq2_nz: Dict[int, int] = {}
        for u, c in h2.items():
            if u != 0:
                for mk in subs2(u):
                    aq2_nz[mk] = aq2_nz.get(mk, 0) + c

        for mk, cq in aq2_nz.items():
            A2_glob[mk] += q * cq
            qcq2 = q * cq * cq
            sum2_q2_A2[mk] += q2_val * cq * cq
            sum2_q2_tot_A[mk] += q2_val * tot_q * cq
            bkt = sum2_qA2_by_tot[mk]
            bkt[tot_q] = bkt.get(tot_q, 0) + qcq2

        if do_mobius_anatomy:
            tq2 = tot_q * tot_q
            da = tq2 * C_d_m
            dp = tq2 * C_p_m
            dn = tq2 * C_n_m
            d1 = tq2 * C_1_m
            d2 = tq2 * C_2_m
            Ep = -tot_q * S_p_m
            En = -tot_q * S_n_m
            E1 = -tot_q * S_1_m
            E2 = -tot_q * S_2_m
            mg_hits: Dict[int, int] = {}
            ss_m = tq2 * sgC_m
            for mk, cq in aq2_nz.items():
                td = cq * cq * l2_sq_L2[mk] - cq * tot_q * l2_sq_2Lf[mk]
                lc = cq * l2_L[mk]
                da += td
                if lam2_int[mk] > 0:
                    dp += td
                    Ep += lc
                else:
                    dn += td
                    En += lc
                if om2[mk] == 1:
                    d1 += td
                    E1 += lc
                else:
                    d2 += td
                    E2 += lc
                for g in m_to_mg[mk]:
                    mg_hits[g] = mg_hits.get(g, 0) + lc
                if mk in single_g_set:
                    ss_m += mu_mk[mk] * td
            Eq = Ep + En
            Eq2 = Eq * Eq
            mob_b_diag[tot_q] = mob_b_diag.get(tot_q, 0) + q * da
            mob_b_off[tot_q] = mob_b_off.get(tot_q, 0) + q * (Eq2 - da)
            mob_b_same[tot_q] = mob_b_same.get(tot_q, 0) + q * ((Ep * Ep - dp) + (En * En - dn))
            mob_b_opp[tot_q] = mob_b_opp.get(tot_q, 0) + q * (2 * Ep * En)
            mob_b_11[tot_q] = mob_b_11.get(tot_q, 0) + q * (E1 * E1 - d1)
            mob_b_12[tot_q] = mob_b_12.get(tot_q, 0) + q * (2 * E1 * E2)
            mob_b_22[tot_q] = mob_b_22.get(tot_q, 0) + q * (E2 * E2 - d2)
            cop_q = Eq2 + ss_m
            for g, mug, bg in mg_list:
                sg = mg_hits.get(g, 0) - tot_q * bg
                cop_q += mug * sg * sg
            mob_b_cop[tot_q] = mob_b_cop.get(tot_q, 0) + q * cop_q

    s2 = s * s
    s4 = s2 * s2

    # --- O1 1D exact Main, Quad, GroupedTri ---
    main1 = Fraction(N_1, s2) * qs1["inv_total_g"]
    quad1 = Fraction(quad1_num, l1_sq * s2)
    lam1 = qs1["lam2"]
    gtri1 = sum_fracs_balanced([
        abs(lam1[mk]) * abs(Fraction(A1_glob[mk], 1) - Fraction(N_1, 1) / f1_by_mk[mk])
        for mk in mk1_gt1
    ]) / s2
    L_cap_gtri = main1 + gtri1
    P_room_gtri = (rhs_a0 / h_pronic) - L_cap_gtri

    # --- O2 Single-2D exact Main, Quad, CohErr, GroupedTri ---
    main2 = Fraction(N_2, s2) * inv_g2
    quad2 = Fraction(quad2_num, l2_sq * s2)
    coh2 = quad2 - main2
    E_raw = coh2 * s2
    assert Fraction(sum_q_se_int, den_q) == E_raw
    tick("q_outer_rowspace_slice_identities", q_act_card)

    lam2 = qs2["lam2"]
    gtri2_terms: List[Fraction] = []
    c_lam2_f2_terms: List[Fraction] = []
    q_diag_unwt_terms: List[Fraction] = []
    q_diag_mass_corr: List[Fraction] = []

    for mk in mk2_gt1:
        fm = f2_by_mk[mk]
        l_m = lam2[mk]
        l_sq_m = l_m * l_m
        eg = Fraction(A2_glob[mk], 1) - Fraction(N_2, 1) / fm
        gtri2_terms.append(abs(l_m) * abs(eg))
        dm = (
            Fraction(sum2_q2_A2[mk], 1)
            - Fraction(2 * sum2_q2_tot_A[mk], 1) / fm
            + Fraction(sum_q2_tot2, 1) / (fm * fm)
        )
        c_lam2_f2_terms.append(l_sq_m / (fm * fm))
        q_diag_unwt_terms.append(l_sq_m * dm)
        bkt = sum2_qA2_by_tot[mk]
        qA2_div_tot = sum_pairs_balanced([(nv, tq) for tq, nv in bkt.items()]) if bkt else Fraction(0, 1)
        q_diag_mass_corr.append(l_sq_m * (qA2_div_tot - Fraction(2 * A2_glob[mk], 1) / fm))

    gtri2 = sum_fracs_balanced(gtri2_terms) / s2
    c_lam2_f2 = sum_fracs_balanced(c_lam2_f2_terms)

    # Exact Modulus-Space Diag_q + OffDiag_q
    S_q_mass = sum_pairs_balanced([(nv, tq) for tq, nv in mass_se2_by_tot.items()]) / den_q2
    S_q_unwt = Fraction(sum_q2_se2_int, den_q2)
    Diag_q_mass = Fraction(N_2, 1) * c_lam2_f2 + sum_fracs_balanced(q_diag_mass_corr)
    OffDiag_q_mass = S_q_mass - Diag_q_mass
    Diag_q_unwt = sum_fracs_balanced(q_diag_unwt_terms)
    OffDiag_q_unwt = S_q_unwt - Diag_q_unwt

    # Exact Row-Space RowDiag_q + RowOffDiag_q (mass_weighted & unweighted!)
    RowDiag_q_mass = sum_pairs_balanced([(nv, tq) for tq, nv in mass_rd_by_tot.items()]) / den_q2
    RowOffDiag_q_mass = S_q_mass - RowDiag_q_mass
    RowSharedArm_q_mass = sum_pairs_balanced([(nv, tq) for tq, nv in mass_sh_by_tot.items()]) / den_q2
    RowDisjoint_q_mass = RowOffDiag_q_mass - RowDiag_q_mass - RowSharedArm_q_mass

    RowDiag_q_unwt = Fraction(sum_q2_rd_int, den_q2)
    RowOffDiag_q_unwt = S_q_unwt - RowDiag_q_unwt
    RowSharedArm_q_unwt = Fraction(sum_q2_sh_int, den_q2)
    RowDisjoint_q_unwt = RowOffDiag_q_unwt - RowDiag_q_unwt - RowSharedArm_q_unwt

    unwt_mean_r2 = (
        sum_pairs_balanced([(nv, tq) for tq, nv in unwt_mean_rd_by_tot.items()]) / (den_q2 * q_act_card)
        if q_act_card > 0 else Fraction(0, 1)
    )

    # STRICT 0-DISCREPANCY ALGEBRAIC DUALITY ASSERTIONS!
    assert Diag_q_mass + OffDiag_q_mass == RowDiag_q_mass + RowOffDiag_q_mass
    assert Diag_q_unwt + OffDiag_q_unwt == RowDiag_q_unwt + RowOffDiag_q_unwt
    assert RowDiag_q_mass + RowSharedArm_q_mass + RowDisjoint_q_mass == RowOffDiag_q_mass
    assert RowDiag_q_unwt + RowSharedArm_q_unwt + RowDisjoint_q_unwt == RowOffDiag_q_unwt
    tick("rowspace_dual_exact_identities", 2)

    # Exact BIT-FOR-BIT PARITY with receipt_v3_52A.json!
    assert q_pair(g2) == v52_cut["o2_single2d"]["totalG"], f"totalG mismatch at E={E}, d={d_cut}"
    assert q_pair(main2) == v52_cut["o2_single2d"]["main"], f"main mismatch at E={E}, d={d_cut}"
    assert q_pair(quad2) == v52_cut["o2_single2d"]["quad"], f"quad mismatch at E={E}, d={d_cut}"
    assert q_pair(gtri2) == v52_cut["o2_single2d"]["grouped_tri_glob"], f"gtri mismatch at E={E}, d={d_cut}"
    assert q_pair(Diag_q_mass / s4) == v52_cut["q_outer"]["mass_weighted"]["diag_wt_norm"]
    assert q_pair(OffDiag_q_mass / s4) == v52_cut["q_outer"]["mass_weighted"]["offdiag_wt_norm"]
    assert q_pair(Diag_q_unwt / s4) == v52_cut["q_outer"]["unweighted"]["diag_wt_norm"]
    assert q_pair(OffDiag_q_unwt / s4) == v52_cut["q_outer"]["unweighted"]["offdiag_wt_norm"]
    tick("v352A_bit_for_bit_parity_checks")

    # Helper to compute CS ub, joint a0, and zero-sqrt SCR
    def cs_metrics(A_raw: Fraction, S_raw: Fraction, extra_err_norm: Fraction = Fraction(0, 1)) -> Dict[str, Any]:
        assert S_raw >= 0
        cs_sq_n = (A_raw * S_raw) / s4
        cs_ub = rat_sqrt_ub(cs_sq_n)
        a0 = h_pronic * (L_cap_gtri + main2 + cs_ub + extra_err_norm) / rhs_a0
        gap = P_room_gtri - main2 - extra_err_norm
        scr_ok = (gap > 0) and (cs_sq_n < gap * gap)
        return {
            "cs_ub": cs_ub,
            "a0": a0,
            "scr_ok": scr_ok,
            "m_plus_err_over_pair0": (main2 + cs_ub + extra_err_norm) / pair0,
        }

    q_mass_full = cs_metrics(Fraction(N_2, 1), S_q_mass)
    q_mass_diag_only = cs_metrics(Fraction(N_2, 1), Diag_q_mass)
    q_mass_rowdiag_ref = cs_metrics(Fraction(N_2, 1), RowDiag_q_mass)
    q_unwt_full = cs_metrics(Fraction(q_act_card, 1), S_q_unwt)
    assert q_pair(q_mass_full["a0"]) == v52_cut["q_outer"]["mass_weighted"]["joint_a0_cs"]

    max_abs_sw = Fraction(max_abs_sw_i, l2_den)
    max_sw2_G = max_abs_sw * max_abs_sw * g2
    rd_mass_per_sumq = RowDiag_q_mass / Fraction(sum_q_act, 1) if sum_q_act > 0 else Fraction(0, 1)
    ro_over_rd_mass = RowOffDiag_q_mass / RowDiag_q_mass if RowDiag_q_mass > 0 else Fraction(0, 1)
    sh_over_rd_mass = RowSharedArm_q_mass / RowDiag_q_mass if RowDiag_q_mass > 0 else Fraction(0, 1)
    disj_over_rd_mass = RowDisjoint_q_mass / RowDiag_q_mass if RowDiag_q_mass > 0 else Fraction(0, 1)
    off_over_diag_mass = OffDiag_q_mass / Diag_q_mass if Diag_q_mass > 0 else Fraction(0, 1)

    rd_unwt_per_qact = RowDiag_q_unwt / Fraction(q_act_card, 1) if q_act_card > 0 else Fraction(0, 1)
    rd_unwt_per_q2tot = RowDiag_q_unwt / Fraction(sum_q2_tot, 1) if sum_q2_tot > 0 else Fraction(0, 1)
    ro_over_rd_unwt = RowOffDiag_q_unwt / RowDiag_q_unwt if RowDiag_q_unwt > 0 else Fraction(0, 1)
    off_over_diag_unwt = OffDiag_q_unwt / Diag_q_unwt if Diag_q_unwt > 0 else Fraction(0, 1)

    # --- Optional Zero-GCD Mobius Coprime vs Shared-Factor Anatomy ---
    mobius_anatomy = None
    if do_mobius_anatomy:
        DT2 = (l2_sq * L_f) ** 2
        m_diag = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_diag.items()]) / DT2
        m_off = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_off.items()]) / DT2
        m_same = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_same.items()]) / DT2
        m_opp = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_opp.items()]) / DT2
        m_11 = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_11.items()]) / DT2
        m_12 = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_12.items()]) / DT2
        m_22 = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_22.items()]) / DT2
        m_cop = sum_pairs_balanced([(nv, tq) for tq, nv in mob_b_cop.items()]) / DT2
        m_shared = m_off - m_cop

        assert m_diag == Diag_q_mass, "Mobius Diag_q_mass mismatch!"
        assert m_off == OffDiag_q_mass, "Mobius OffDiag_q_mass mismatch!"
        assert m_same + m_opp == m_off, "Sign split mismatch!"
        assert m_11 + m_12 + m_22 == m_off, "Order split mismatch!"
        assert m_cop + m_shared == m_off, "Coprime+Shared mismatch!"
        tick("mobius_zero_gcd_anatomy_evals")

        mobius_anatomy = {
            "multi_g_card": len(multi_g),
            "single_g_card": len(single_g_set),
            "off_over_diag": q_pair_lo(m_off / m_diag) if m_diag > 0 else [0, 1],
            "off_over_diag_pct_dec": frac_dec_str(100 * m_off / m_diag, 4) if m_diag > 0 else "0.0000",
            "same_sign_pct_diag_dec": frac_dec_str(100 * m_same / m_diag, 4) if m_diag > 0 else "0.0000",
            "opp_sign_pct_diag_dec": frac_dec_str(100 * m_opp / m_diag, 4) if m_diag > 0 else "0.0000",
            "order_1_1_pct_diag_dec": frac_dec_str(100 * m_11 / m_diag, 4) if m_diag > 0 else "0.0000",
            "order_1_ge2_pct_diag_dec": frac_dec_str(100 * m_12 / m_diag, 4) if m_diag > 0 else "0.0000",
            "order_ge2_ge2_pct_diag_dec": frac_dec_str(100 * m_22 / m_diag, 4) if m_diag > 0 else "0.0000",
            "coprime_pct_diag_dec": frac_dec_str(100 * m_cop / m_diag, 4) if m_diag > 0 else "0.0000",
            "shared_pct_diag_dec": frac_dec_str(100 * m_shared / m_diag, 4) if m_diag > 0 else "0.0000",
            "shared_share_of_offdiag_pct_dec": (
                frac_dec_str(100 * m_shared / m_off, 4) if m_off != 0 else "0.0000"
            ),
            "same_sign_norm": q_pair(m_same / s4),
            "opp_sign_norm": q_pair(m_opp / s4),
            "coprime_norm": q_pair(m_cop / s4),
            "shared_norm": q_pair(m_shared / s4),
        }

    # --- Optional Experiment 2: Orthogonal Cond-x_1 vs Raw x_1 Row-Space Dual ---
    x_rowspace = None
    x_raw_metrics: Dict[str, Any] = {}
    if do_x_rowspace:
        act_ps2 = qs2["act_ps"]
        max_om_d = qs2["max_omega_d"]
        f1_lcm = bank_lcm_list([p - 1 for p in act_ps2], bank) if act_ps2 else 1
        f1_scale = f1_lcm ** max_om_d
        D_mu = l2_sq * f1_scale * f1_scale
        dmu_over_l2sq = f1_scale * f1_scale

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
                val_i = col0 * col0 + (C_diag_all_int - sub_d)
            else:
                not_u1 = ~u1
                w_eff: Dict[int, int] = {}
                for mk_d, wi in d2_masks:
                    dp = mk_d & not_u1
                    w_eff[dp] = w_eff.get(dp, 0) + wi
                dp_items = [(dp, wi * (f1_scale // f1_div_cache[dp])) for dp, wi in w_eff.items()]
                val_i = 0
                for r_mk in w_eff.keys():
                    col_r = 0
                    for dp, sw_i in dp_items:
                        if (dp & r_mk) == r_mk:
                            col_r += sw_i
                    val_i += g1_div_cache[r_mk] * col_r * col_r
            mu_int_cache[u1] = val_i
            return val_i

        N_x_sum = 0
        E_x_raw_int = 0
        E_x_cond_int = 0
        E_bias_by_u1: Dict[int, int] = {}
        Qnorm_single = 0
        Qnorm_multi: List[Tuple[int, int]] = []

        Sx_raw_s: Dict[int, int] = {}
        RDx_raw_s: Dict[int, int] = {}
        Sx_raw_m: List[Tuple[int, int]] = []
        RDx_raw_m: List[Tuple[int, int]] = []

        Sx_cond_s: Dict[int, int] = {}
        RDx_cond_s: Dict[int, int] = {}
        Sx_cond_m: List[Tuple[int, int]] = []
        RDx_cond_m: List[Tuple[int, int]] = []

        sq_cache: Dict[Tuple[int, int], Tuple[int, int, int, int]] = {}
        double_hit_x = 0

        for x1, q_lst in x_to_qinfo.items():
            assert 1 <= len(q_lst) <= 2
            if len(q_lst) == 1:
                q, cnt, u1, h1 = q_lst[0]
                cm1 = cnt - 1
                Nx = q * cm1
                N_x_sum += Nx
                Qnorm_single += q
                ck = (q, u1)
                cval = sq_cache.get(ck)
                if cval is None:
                    se_raw = 0
                    rd_raw = 0
                    se_c = 0
                    rd_c = 0
                    mu_i = get_mu_cond_int(u1)
                    for u2, c2 in h1.items():
                        ce = c2 - 1 if u2 == u1 else c2
                        if ce <= 0:
                            continue
                        sw = get_sw2(u1 | u2)
                        sw2 = sw * sw
                        rr = sw2 * g2_n - l2_sq * g2_d
                        rc = sw2 * dmu_over_l2sq - mu_i
                        se_raw += ce * rr
                        rd_raw += ce * rr * rr
                        se_c += ce * rc
                        rd_c += ce * rc * rc
                    cval = (se_raw, rd_raw, se_c, rd_c)
                    sq_cache[ck] = cval
                else:
                    se_raw, rd_raw, se_c, rd_c = cval
                E_x_raw_int += q * se_raw
                E_x_cond_int += q * se_c
                Sx_raw_s[cm1] = Sx_raw_s.get(cm1, 0) + q * se_raw * se_raw
                RDx_raw_s[cm1] = RDx_raw_s.get(cm1, 0) + q * rd_raw
                Sx_cond_s[cm1] = Sx_cond_s.get(cm1, 0) + q * se_c * se_c
                RDx_cond_s[cm1] = RDx_cond_s.get(cm1, 0) + q * rd_c
                E_bias_by_u1[u1] = E_bias_by_u1.get(u1, 0) + Nx
            else:
                double_hit_x += 1
                u1 = q_lst[0][2]
                mu_i = get_mu_cond_int(u1)
                Nx = 0
                q2_sum = 0
                se_raw = 0
                rd_raw = 0
                se_c = 0
                rd_c = 0
                for q, cnt, _, h1 in q_lst:
                    Nx += q * (cnt - 1)
                    q2_sum += q * q * (cnt - 1)
                    q2_v = q * q
                    for u2, c2 in h1.items():
                        ce = c2 - 1 if u2 == u1 else c2
                        if ce <= 0:
                            continue
                        sw = get_sw2(u1 | u2)
                        sw2 = sw * sw
                        rr = sw2 * g2_n - l2_sq * g2_d
                        rc = sw2 * dmu_over_l2sq - mu_i
                        se_raw += q * ce * rr
                        rd_raw += q2_v * ce * rr * rr
                        se_c += q * ce * rc
                        rd_c += q2_v * ce * rc * rc
                N_x_sum += Nx
                Qnorm_multi.append((q2_sum, Nx))
                E_x_raw_int += se_raw
                E_x_cond_int += se_c
                Sx_raw_m.append((se_raw * se_raw, Nx))
                RDx_raw_m.append((rd_raw, Nx))
                Sx_cond_m.append((se_c * se_c, Nx))
                RDx_cond_m.append((rd_c, Nx))
                E_bias_by_u1[u1] = E_bias_by_u1.get(u1, 0) + Nx

        assert N_x_sum == N_2
        assert Fraction(E_x_raw_int, den_q) == E_raw
        E_cond_raw = Fraction(E_x_cond_int, D_mu)
        E_bias_num = sum(wt * get_mu_cond_int(u1) for u1, wt in E_bias_by_u1.items())
        E_bias_raw = Fraction(E_bias_num, D_mu) - Fraction(N_2, 1) * inv_g2
        assert E_cond_raw + E_bias_raw == E_raw

        D_mu_sq = D_mu * D_mu
        Q_norm_x = Fraction(Qnorm_single, 1) + sum_pairs_balanced(Qnorm_multi)
        S_x_raw = (
            sum_pairs_balanced([(nv, k) for k, nv in Sx_raw_s.items()]) + sum_pairs_balanced(Sx_raw_m)
        ) / den_q2
        RowDiag_x_raw = (
            sum_pairs_balanced([(nv, k) for k, nv in RDx_raw_s.items()]) + sum_pairs_balanced(RDx_raw_m)
        ) / den_q2
        RowOffDiag_x_raw = S_x_raw - RowDiag_x_raw

        S_x_cond = (
            sum_pairs_balanced([(nv, k) for k, nv in Sx_cond_s.items()]) + sum_pairs_balanced(Sx_cond_m)
        ) / D_mu_sq
        RowDiag_x_cond = (
            sum_pairs_balanced([(nv, k) for k, nv in RDx_cond_s.items()]) + sum_pairs_balanced(RDx_cond_m)
        ) / D_mu_sq
        RowOffDiag_x_cond = S_x_cond - RowDiag_x_cond

        assert RowDiag_x_raw + RowOffDiag_x_raw == S_x_raw
        assert RowDiag_x_cond + RowOffDiag_x_cond == S_x_cond
        assert E_raw * E_raw <= Fraction(N_2, 1) * S_x_raw
        assert E_cond_raw * E_cond_raw <= Fraction(N_2, 1) * S_x_cond

        # Bit-for-bit parity with v3.52A x_outer whenever present!
        if v52_cut.get("x_outer") is not None:
            v52_x = v52_cut["x_outer"]
            assert len(x_to_qinfo) == v52_x["x_active_card"]
            assert double_hit_x == v52_x["double_hit_x_count"]
            assert q_pair(E_cond_raw / s2) == v52_x["conditional_x1_split"]["E_cond_norm"]
            assert q_pair(E_bias_raw / s2) == v52_x["conditional_x1_split"]["E_bias_norm"]
            tick("v352A_x_outer_parity_checks")

        e_bias_norm = abs(E_bias_raw) / s2
        x_raw_cs = cs_metrics(Fraction(N_2, 1), S_x_raw)
        x_cond_cs = cs_metrics(Fraction(N_2, 1), S_x_cond, extra_err_norm=e_bias_norm)
        x_cond_rd_only_cs = cs_metrics(Fraction(N_2, 1), RowDiag_x_cond, extra_err_norm=e_bias_norm)

        rd_x_raw_per_qnorm = RowDiag_x_raw / Q_norm_x if Q_norm_x > 0 else Fraction(0, 1)
        ro_over_rd_x_raw = RowOffDiag_x_raw / RowDiag_x_raw if RowDiag_x_raw > 0 else Fraction(0, 1)
        rd_x_cond_per_qnorm = RowDiag_x_cond / Q_norm_x if Q_norm_x > 0 else Fraction(0, 1)
        ro_over_rd_x_cond = RowOffDiag_x_cond / RowDiag_x_cond if RowDiag_x_cond > 0 else Fraction(0, 1)
        s_cond_over_s_raw = S_x_cond / S_x_raw if S_x_raw > 0 else Fraction(1, 1)

        tick("cond_x1_rowspace_dual_evals")
        x_rowspace = {
            "x_active_card": len(x_to_qinfo),
            "double_hit_x_count": double_hit_x,
            "Q_norm_x": q_pair(Q_norm_x),
            "raw_x1": {
                "S_x_raw_norm": q_pair(S_x_raw / s4),
                "RowDiag_x_raw_norm": q_pair(RowDiag_x_raw / s4),
                "RowOffDiag_x_raw_norm": q_pair(RowOffDiag_x_raw / s4),
                "RowDiag_over_Qnorm": q_pair(rd_x_raw_per_qnorm),
                "RowDiag_over_Qnorm_dec": frac_dec_str(rd_x_raw_per_qnorm, 6),
                "RowOff_over_RowDiag": q_pair(ro_over_rd_x_raw),
                "RowOff_over_RowDiag_pct_dec": frac_dec_str(100 * ro_over_rd_x_raw, 4),
                "cs_over_pair0": q_pair(x_raw_cs["cs_ub"] / pair0),
                "cs_over_pair0_dec": frac_dec_str(x_raw_cs["cs_ub"] / pair0, 6),
                "main_plus_cs_over_pair0_dec": frac_dec_str(x_raw_cs["m_plus_err_over_pair0"], 6),
                "joint_a0": q_pair(x_raw_cs["a0"]),
                "joint_a0_dec": frac_dec_str(x_raw_cs["a0"], 6),
            },
            "cond_x1": {
                "E_cond_norm": q_pair(E_cond_raw / s2),
                "E_bias_norm": q_pair(E_bias_raw / s2),
                "abs_E_bias_over_pair0": q_pair(e_bias_norm / pair0),
                "abs_E_bias_over_pair0_dec": frac_dec_str(e_bias_norm / pair0, 6),
                "S_x_cond_norm": q_pair(S_x_cond / s4),
                "RowDiag_x_cond_norm": q_pair(RowDiag_x_cond / s4),
                "RowOffDiag_x_cond_norm": q_pair(RowOffDiag_x_cond / s4),
                "RowOffDiag_x_cond_lt_0": (RowOffDiag_x_cond < 0),
                "RowOffDiag_x_cond_le_0": (RowOffDiag_x_cond <= 0),
                "RowDiag_over_Qnorm": q_pair(rd_x_cond_per_qnorm),
                "RowDiag_over_Qnorm_dec": frac_dec_str(rd_x_cond_per_qnorm, 6),
                "RowOff_over_RowDiag": q_pair_lo(ro_over_rd_x_cond),
                "RowOff_over_RowDiag_pct_dec": frac_dec_str(100 * ro_over_rd_x_cond, 4),
                "S_cond_over_S_raw": q_pair(s_cond_over_s_raw),
                "S_cond_over_S_raw_dec": frac_dec_str(s_cond_over_s_raw, 6),
                "cs_cond_over_pair0_dec": frac_dec_str(x_cond_cs["cs_ub"] / pair0, 6),
                "main_plus_cs_cond_bias_over_pair0": q_pair(x_cond_cs["m_plus_err_over_pair0"]),
                "main_plus_cs_cond_bias_over_pair0_dec": frac_dec_str(x_cond_cs["m_plus_err_over_pair0"], 6),
                "joint_a0_cond_full": q_pair(x_cond_cs["a0"]),
                "joint_a0_cond_full_dec": frac_dec_str(x_cond_cs["a0"], 6),
                "scr_cond_full_pass": x_cond_cs["scr_ok"],
                "cs_rowdiag_only_over_pair0_dec": frac_dec_str(x_cond_rd_only_cs["cs_ub"] / pair0, 6),
                "main_plus_rowdiag_only_bias_over_pair0": q_pair(x_cond_rd_only_cs["m_plus_err_over_pair0"]),
                "main_plus_rowdiag_only_bias_over_pair0_dec": frac_dec_str(x_cond_rd_only_cs["m_plus_err_over_pair0"], 6),
                "joint_a0_cond_rowdiag_only": q_pair(x_cond_rd_only_cs["a0"]),
                "joint_a0_cond_rowdiag_only_dec": frac_dec_str(x_cond_rd_only_cs["a0"], 6),
                "scr_cond_rowdiag_only_pass": x_cond_rd_only_cs["scr_ok"],
            },
        }
        x_raw_metrics = {
            "rd_x_raw_qnorm": rd_x_raw_per_qnorm,
            "ro_over_rd_x_raw": ro_over_rd_x_raw,
            "x_raw_cs_over_pair0": x_raw_cs["cs_ub"] / pair0,
            "x_raw_a0": x_raw_cs["a0"],
            "rd_x_cond_qnorm": rd_x_cond_per_qnorm,
            "ro_over_rd_x_cond": ro_over_rd_x_cond,
            "ro_x_cond_lt_0": (RowOffDiag_x_cond < 0),
            "ro_x_cond_le_0": (RowOffDiag_x_cond <= 0),
            "s_cond_over_s_raw": s_cond_over_s_raw,
            "e_bias_over_pair0": e_bias_norm / pair0,
            "x_cond_a0": x_cond_cs["a0"],
            "x_cond_scr": x_cond_cs["scr_ok"],
            "x_cond_m_err_pair0": x_cond_cs["m_plus_err_over_pair0"],
            "x_cond_rd_only_a0": x_cond_rd_only_cs["a0"],
            "x_cond_rd_only_scr": x_cond_rd_only_cs["scr_ok"],
            "x_cond_rd_only_m_err_pair0": x_cond_rd_only_cs["m_plus_err_over_pair0"],
        }

    return {
        "json": {
            "d_cut": d_cut,
            "D_card": qs2["D_card"],
            "M_card": qs2["M_card"],
            "N_2": N_2,
            "q_active_card": q_act_card,
            "sum_q_active": sum_q_act,
            "totalG_2P": q_pair(g2),
            "totalG_2P_dec": frac_dec_str(g2, 6),
            "main_2P": q_pair(main2),
            "quad_2P": q_pair(quad2),
            "grouped_tri_2P": q_pair(gtri2),
            "max_abs_sw_2P": q_pair(max_abs_sw),
            "max_abs_sw_2P_dec": frac_dec_str(max_abs_sw, 6),
            "abs_sw_2P_le_1": (max_abs_sw <= 1),
            "max_sw2_times_G_2P": q_pair(max_sw2_G),
            "max_sw2_times_G_2P_dec": frac_dec_str(max_sw2_G, 6),
            "q_outer_mass_weighted": {
                "Diag_q_norm": q_pair(Diag_q_mass / s4),
                "OffDiag_q_norm": q_pair(OffDiag_q_mass / s4),
                "OffDiag_over_Diag_pct_dec": frac_dec_str(100 * off_over_diag_mass, 4),
                "RowDiag_q_norm": q_pair(RowDiag_q_mass / s4),
                "RowOffDiag_q_norm": q_pair(RowOffDiag_q_mass / s4),
                "RowSharedArm_q_norm": q_pair(RowSharedArm_q_mass / s4),
                "RowDisjoint_q_norm": q_pair(RowDisjoint_q_mass / s4),
                "RowDiag_over_sumQ": q_pair(rd_mass_per_sumq),
                "RowDiag_over_sumQ_dec": frac_dec_str(rd_mass_per_sumq, 6),
                "RowDiag_over_sumQ_lt_quarter": (RowDiag_q_mass * 4 < sum_q_act),
                "RowOff_over_RowDiag": q_pair(ro_over_rd_mass),
                "RowOff_over_RowDiag_pct_dec": frac_dec_str(100 * ro_over_rd_mass, 4),
                "SharedArm_over_RowDiag_pct_dec": frac_dec_str(100 * sh_over_rd_mass, 4),
                "Disjoint_over_RowDiag_pct_dec": frac_dec_str(100 * disj_over_rd_mass, 4),
                "cs_full_over_pair0_dec": frac_dec_str(q_mass_full["cs_ub"] / pair0, 6),
                "main_plus_cs_full_over_pair0_dec": frac_dec_str(q_mass_full["m_plus_err_over_pair0"], 6),
                "joint_a0_full": q_pair(q_mass_full["a0"]),
                "joint_a0_full_dec": frac_dec_str(q_mass_full["a0"], 6),
                "scr_full_pass": q_mass_full["scr_ok"],
                "joint_a0_diag_only_eft_off": q_pair(q_mass_diag_only["a0"]),
                "joint_a0_diag_only_eft_off_dec": frac_dec_str(q_mass_diag_only["a0"], 6),
                "scr_diag_only_pass": q_mass_diag_only["scr_ok"],
                "main_plus_rowdiag_ref_over_pair0_dec": frac_dec_str(q_mass_rowdiag_ref["m_plus_err_over_pair0"], 6),
            },
            "q_outer_unweighted": {
                "Diag_q_norm": q_pair(Diag_q_unwt / s4),
                "OffDiag_q_norm": q_pair(OffDiag_q_unwt / s4),
                "OffDiag_over_Diag_pct_dec": frac_dec_str(100 * off_over_diag_unwt, 4),
                "RowDiag_q_norm": q_pair(RowDiag_q_unwt / s4),
                "RowOffDiag_q_norm": q_pair(RowOffDiag_q_unwt / s4),
                "RowDiag_over_Qact": q_pair(rd_unwt_per_qact),
                "RowDiag_over_sumQ2tot": q_pair(rd_unwt_per_q2tot),
                "RowDiag_over_sumQ2tot_dec": frac_dec_str(rd_unwt_per_q2tot, 6),
                "unwt_mean_r2_per_Qact": q_pair(unwt_mean_r2),
                "unwt_mean_r2_per_Qact_dec": frac_dec_str(unwt_mean_r2, 6),
                "RowOff_over_RowDiag_pct_dec": frac_dec_str(100 * ro_over_rd_unwt, 4),
                "joint_a0_full": q_pair(q_unwt_full["a0"]),
                "joint_a0_full_dec": frac_dec_str(q_unwt_full["a0"], 6),
            },
            "mobius_coprime_vs_shared_anatomy": mobius_anatomy,
            "x_outer_rowspace_dual": x_rowspace,
        },
        "raw": {
            "totalG": g2,
            "max_abs_sw": max_abs_sw,
            "max_sw2_G": max_sw2_G,
            "abs_sw_le_1": (max_abs_sw <= 1),
            "rd_mass_sumQ": rd_mass_per_sumq,
            "rd_mass_lt_quarter": (RowDiag_q_mass * 4 < sum_q_act),
            "ro_over_rd_mass": ro_over_rd_mass,
            "sh_over_rd_mass": sh_over_rd_mass,
            "disj_over_rd_mass": disj_over_rd_mass,
            "off_over_diag_mass": off_over_diag_mass,
            "unwt_mean_r2": unwt_mean_r2,
            "rd_unwt_q2tot": rd_unwt_per_q2tot,
            "ro_over_rd_unwt": ro_over_rd_unwt,
            "q_mass_a0": q_mass_full["a0"],
            "q_mass_scr": q_mass_full["scr_ok"],
            "q_mass_m_err_pair0": q_mass_full["m_plus_err_over_pair0"],
            "q_mass_diag_only_a0": q_mass_diag_only["a0"],
            "q_mass_diag_only_scr": q_mass_diag_only["scr_ok"],
            "q_unwt_a0": q_unwt_full["a0"],
            "x_raw": x_raw_metrics,
        },
    }


# ---------------------------------------------------------------------------
# Per-Target Complete 4-Experiment Analysis
# ---------------------------------------------------------------------------

def analyze_target(
    E: int,
    bank: List[int],
    facs: List[int],
    prims: List[int],
    is_highlight: bool,
    is_mobius: bool,
    is_past223m: bool,
    v52_row: Dict[str, Any],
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
    s = len(S)
    s2 = s * s
    p_card = len(P)

    H, h_pronic = exact_harmonic_and_pronic(Q, facs, prims)
    rhs_a0_2 = (1 - Fraction(2, s)) ** 2

    # Build P_{W_5}(E) and C_{W_5}(E) (pure W_5-coprime carrier for Experiment 3 attribution)
    w5 = (2, 3, 5, 7, 11)
    is_PA5 = bytearray(is_P)
    for p in w5:
        r = E % p
        for a in range(7 + ((r - 7 % p) % p), p2, p):
            is_PA5[a] = 0
    pa5_xs_all = [x for x in P if is_PA5[x] and E - x >= 2]
    pa5_card = len(pa5_xs_all)

    is_CW5 = None
    cw5_card = 0
    if is_past223m:
        is_CW5 = bytearray(b"\x01") * p2
        for a in range(min(7, p2)):
            is_CW5[a] = 0
        for p in w5:
            for a in range(7 + ((p - 7 % p) % p), p2, p):
                is_CW5[a] = 0
            r = E % p
            for a in range(7 + ((r - 7 % p) % p), p2, p):
                is_CW5[a] = 0
        cw5_card = is_CW5.count(1)
        tick("bdh_cw5_carrier_builds")

    # Active prime bitmasks up to maximal cutoff for this target
    d_p05 = isqrt(p0)
    d_p065 = floor_pow_rat(p0, 13, 20)
    d_p075 = floor_pow_rat(p0, 3, 4)
    d_p085 = floor_pow_rat(p0, 17, 20)
    d_cut_max = d_p085 if is_highlight else d_p075

    b_act = [p for p in head if p not in w5 and E % p != 0]
    act_ps_max = [p for p in b_act if p <= d_cut_max]
    x_bits_max: Dict[int, int] = {x: 0 for x in pa5_xs_all}
    for idx_p, p in enumerate(act_ps_max):
        bit = 1 << idx_p
        r = E % p
        for x in range(7 + ((r - 7 % p) % p), p2, p):
            if is_PA5[x] and E - x >= 2:
                x_bits_max[x] |= bit

    # Pure-integer boundaries for ln(q)/ln(P_2) in [0.50, 0.5625), [0.5625, 0.625), [0.625, 0.6875), [0.6875, 0.75]
    # q^16 < P_2^9  <=> ln q / ln P_2 < 9/16 = 0.5625
    # q^8  < P_2^5  <=> ln q / ln P_2 < 5/8  = 0.6250
    # q^16 < P_2^11 <=> ln q / ln P_2 < 11/16 = 0.6875
    p2_b1 = floor_pow_rat(p2, 9, 16)
    p2_b2 = floor_pow_rat(p2, 5, 8)
    p2_b3 = floor_pow_rat(p2, 11, 16)

    # Single scan over Q for pair counts, q_pa5_xs, and Experiment 3 BDH Fano dissection
    sum_nr = 0
    sum_qnr = 0
    T_total = 0
    q_pa5_xs: List[Tuple[int, List[int]]] = []

    # BDH accumulators (pure int!)
    sum_nPA5 = 0
    sum_q_nPA5 = 0
    sum_q_nPA5_sq = 0
    w_pair_PA5 = 0

    sum_nP = 0
    sum_q_nP = 0
    sum_q_nP_sq = 0

    sum_nCW5 = 0
    sum_q_nCW5 = 0
    sum_q_nCW5_sq = 0

    # 3-band accumulators (D: q<=s, T: s<q<=2s, S: q>2s)
    band_nPA5 = {"D": 0, "T": 0, "S": 0}
    band_qnPA5 = {"D": 0, "T": 0, "S": 0}
    band_qnPA5_sq = {"D": 0, "T": 0, "S": 0}
    band_H_pairs: Dict[str, List[Tuple[int, int]]] = {"D": [], "T": [], "S": []}

    band_nP = {"D": 0, "T": 0, "S": 0}
    band_qnP = {"D": 0, "T": 0, "S": 0}
    band_qnP_sq = {"D": 0, "T": 0, "S": 0}

    # 4 log-ratio bins
    lbin_nPA5 = [0, 0, 0, 0]
    lbin_qnPA5 = [0, 0, 0, 0]
    lbin_qnPA5_sq = [0, 0, 0, 0]
    lbin_H_pairs: List[List[Tuple[int, int]]] = [[], [], [], []]

    lbin_nP = [0, 0, 0, 0]
    lbin_qnP = [0, 0, 0, 0]
    lbin_qnP_sq = [0, 0, 0, 0]

    # Per-q fano(q) stats & zero-hit V share + phi(q)-centering sum
    per_q_fano_nz: List[Fraction] = []
    zero_hit_q_cnt = 0
    zero_hit_H_pairs: List[Tuple[int, int]] = []
    phi_center_cross_pairs: List[Tuple[int, int]] = []  # (q * n_q, q - 1)
    phi_center_sq_pairs: List[Tuple[int, int]] = []     # (q, (q - 1)^2)

    # Classical raw-capacity subtraction baseline (R50-DRIFT-RETIRE-HEADROUGH):
    # Summing raw capacities across all composite-owning primes 13 <= p <= sqrt(E), p nmid E
    raw_head_cap_sum = 0
    for p in b_act:
        raw_head_cap_sum += ceil_div_exact(pa5_card, p - 1)
    for q in Q:
        raw_head_cap_sum += ceil_div_exact(pa5_card, q)

    for q in Q:
        r = E % q
        st = 7 + ((r - 7 % q) % q)
        nq_S = 0
        np_q = 0
        ncw5_q = 0
        pa5_list: List[int] = []
        if is_CW5 is not None:
            for x in range(st, p2, q):
                if is_CW5[x]:
                    ncw5_q += 1
                if is_P[x] and E - x >= 2:
                    np_q += 1
                    if is_PA5[x]:
                        pa5_list.append(x)
                        if is_S[x]:
                            nq_S += 1
        else:
            for x in range(st, p2, q):
                if is_P[x] and E - x >= 2:
                    np_q += 1
                    if is_PA5[x]:
                        pa5_list.append(x)
                        if is_S[x]:
                            nq_S += 1

        sum_nr += nq_S
        sum_qnr += q * nq_S
        T_total += q * nq_S * (nq_S - 1)

        c_pa5 = len(pa5_list)
        q_pa5_xs.append((q, pa5_list))

        sum_nPA5 += c_pa5
        sum_q_nPA5 += q * c_pa5
        sum_q_nPA5_sq += q * c_pa5 * c_pa5
        w_pair_PA5 += q * c_pa5 * (c_pa5 - 1)

        sum_nP += np_q
        sum_q_nP += q * np_q
        sum_q_nP_sq += q * np_q * np_q

        if is_CW5 is not None:
            sum_nCW5 += ncw5_q
            sum_q_nCW5 += q * ncw5_q
            sum_q_nCW5_sq += q * ncw5_q * ncw5_q

        if is_past223m:
            b = "D" if q <= s else ("T" if q <= 2 * s else "S")
            band_nPA5[b] += c_pa5
            band_qnPA5[b] += q * c_pa5
            band_qnPA5_sq[b] += q * c_pa5 * c_pa5
            band_H_pairs[b].append((1, q))
            band_nP[b] += np_q
            band_qnP[b] += q * np_q
            band_qnP_sq[b] += q * np_q * np_q

            bi = 0 if q <= p2_b1 else (1 if q <= p2_b2 else (2 if q <= p2_b3 else 3))
            lbin_nPA5[bi] += c_pa5
            lbin_qnPA5[bi] += q * c_pa5
            lbin_qnPA5_sq[bi] += q * c_pa5 * c_pa5
            lbin_H_pairs[bi].append((1, q))
            lbin_nP[bi] += np_q
            lbin_qnP[bi] += q * np_q
            lbin_qnP_sq[bi] += q * np_q * np_q

            qm1 = q - 1
            phi_center_cross_pairs.append((q * c_pa5, qm1))
            phi_center_sq_pairs.append((q, qm1 * qm1))

            if c_pa5 == 0:
                zero_hit_q_cnt += 1
                zero_hit_H_pairs.append((1, q))
            else:
                # fano(q) = q * (c_pa5 - M/q)^2 / (q * c_pa5) = (q*c_pa5 - M)^2 / (q^2 * c_pa5)
                diff_q = q * c_pa5 - pa5_card
                per_q_fano_nz.append(Fraction(diff_q * diff_q, q * q * c_pa5))

    lin0 = Fraction(sum_qnr, s2)
    pair0 = Fraction(T_total, s2)
    a0_actual = h_pronic * (lin0 + pair0) / rhs_a0_2

    # Base bit-for-bit parity check with receipt_v3_52A.json!
    assert c3 == v52_row["C3"]
    assert p0 == v52_row["p0"]
    assert p2 == v52_row["P2"]
    assert sq == v52_row["sq"]
    assert s == v52_row["s"]
    assert p_card == v52_row["P_card"]
    assert pa5_card == v52_row["PA5_card"]
    assert len(Q) == v52_row["Q_card"]
    assert sum_nr == v52_row["sum_nr"]
    assert sum_qnr == v52_row["sum_qnr"]
    assert T_total == v52_row["T"]
    assert frac_sha(H) == v52_row["H_sha"]
    assert frac_sha(h_pronic) == v52_row["h_pronic_sha"]
    assert frac_sha(a0_actual) == v52_row["alpha0_actual_h_2_sha"]

    # --- Experiments 1 & 2 across cutoffs ---
    c52 = v52_row["track1_2_cutoffs"]
    cut_p05 = eval_cutoff_rowspace_dual(
        E, s, pair0, h_pronic, rhs_a0_2, b_act, d_p05, q_pa5_xs, x_bits_max, bank,
        c52["p0_05"], do_mobius_anatomy=is_mobius, do_x_rowspace=is_highlight,
    )
    cut_p065 = eval_cutoff_rowspace_dual(
        E, s, pair0, h_pronic, rhs_a0_2, b_act, d_p065, q_pa5_xs, x_bits_max, bank,
        c52["p0_065"], do_mobius_anatomy=is_mobius, do_x_rowspace=is_highlight,
    )
    cut_p075 = eval_cutoff_rowspace_dual(
        E, s, pair0, h_pronic, rhs_a0_2, b_act, d_p075, q_pa5_xs, x_bits_max, bank,
        c52["p0_075"], do_mobius_anatomy=is_mobius, do_x_rowspace=(is_past223m or is_highlight),
    )
    cut_p085 = None
    if is_highlight:
        cut_p085 = eval_cutoff_rowspace_dual(
            E, s, pair0, h_pronic, rhs_a0_2, b_act, d_p085, q_pa5_xs, x_bits_max, bank,
            c52["p0_085"], do_mobius_anatomy=is_mobius, do_x_rowspace=True,
        )

    # --- Experiment 3: Exact BDH Fano Dissection (full detail on past_223M_all60) ---
    M_sq = pa5_card * pa5_card
    M_sq_H = Fraction(M_sq, 1) * H
    V_BDH = Fraction(sum_q_nPA5_sq, 1) - Fraction(2 * pa5_card * sum_nPA5, 1) + M_sq_H
    MeanShift = Fraction(2 * pa5_card, 1) * (Fraction(sum_nPA5, 1) - Fraction(pa5_card, 1) * H)
    DiagSub = Fraction(sum_q_nPA5, 1)
    bdh_ratio = Fraction(w_pair_PA5, 1) / M_sq_H
    full_sq_ratio = Fraction(sum_q_nPA5_sq, 1) / M_sq_H
    assert Fraction(1, 1) + (V_BDH + MeanShift - DiagSub) / M_sq_H == bdh_ratio
    fano_PA5 = V_BDH / DiagSub
    assert q_pair(bdh_ratio) == v52_row["track3_bdh_second_moment"]["bdh_ratio_PA5"]
    assert q_pair(fano_PA5) == v52_row["track3_bdh_second_moment"]["fano_bdh_V_over_Diag"]

    bdh_exp3_json = None
    bdh_exp3_raw: Dict[str, Any] = {}
    if is_past223m:
        # 3-carrier Fano attribution
        V_P = Fraction(sum_q_nP_sq, 1) - Fraction(2 * p_card * sum_nP, 1) + Fraction(p_card * p_card, 1) * H
        DS_P = Fraction(sum_q_nP, 1)
        fano_P = V_P / DS_P

        V_CW5 = Fraction(sum_q_nCW5_sq, 1) - Fraction(2 * cw5_card * sum_nCW5, 1) + Fraction(cw5_card * cw5_card, 1) * H
        DS_CW5 = Fraction(sum_q_nCW5, 1)
        fano_CW5 = V_CW5 / DS_CW5

        tau_W5 = Fraction(pa5_card, p_card)
        rand_thin_pred = Fraction(1, 1) - tau_W5 * (Fraction(1, 1) - fano_P)
        det_W5_bonus = rand_thin_pred - fano_PA5

        # Exact phi(q)-centering vs q-centering: sum_q q * (n_q - M/(q-1))^2
        V_BDH_phi = (
            Fraction(sum_q_nPA5_sq, 1)
            - Fraction(2 * pa5_card, 1) * sum_pairs_balanced(phi_center_cross_pairs)
            + Fraction(M_sq, 1) * sum_pairs_balanced(phi_center_sq_pairs)
        )
        fano_PA5_phi = V_BDH_phi / DiagSub
        phi_center_delta = fano_PA5_phi - fano_PA5

        # Exact 3-band Fano & V/DiagSub breakdown
        band_json: Dict[str, Any] = {}
        band_fano_raw: Dict[str, Optional[Fraction]] = {}
        band_fano_P_raw: Dict[str, Optional[Fraction]] = {}
        for b in ("D", "T", "S"):
            hb = sum_pairs_balanced(band_H_pairs[b])
            vb = Fraction(band_qnPA5_sq[b], 1) - Fraction(2 * pa5_card * band_nPA5[b], 1) + Fraction(M_sq, 1) * hb
            dsb = Fraction(band_qnPA5[b], 1)
            msb = Fraction(2 * pa5_card, 1) * (Fraction(band_nPA5[b], 1) - Fraction(pa5_card, 1) * hb)
            fb = vb / dsb if dsb > 0 else None

            vbp = Fraction(band_qnP_sq[b], 1) - Fraction(2 * p_card * band_nP[b], 1) + Fraction(p_card * p_card, 1) * hb
            dsbp = Fraction(band_qnP[b], 1)
            fbp = vbp / dsbp if dsbp > 0 else None

            band_fano_raw[b] = fb
            band_fano_P_raw[b] = fbp
            band_json[b] = {
                "q_count": len(band_H_pairs[b]),
                "V_share": q_pair(vb / V_BDH) if V_BDH > 0 else [0, 1],
                "DiagSub_share": q_pair(dsb / DiagSub) if DiagSub > 0 else [0, 1],
                "fano_PA5": q_pair(fb) if fb is not None else None,
                "fano_PA5_dec": frac_dec_str(fb, 6) if fb is not None else None,
                "fano_P": q_pair(fbp) if fbp is not None else None,
                "fano_P_dec": frac_dec_str(fbp, 6) if fbp is not None else None,
                "V_plus_MS_over_DiagSub_dec": frac_dec_str((vb + msb) / dsb, 6) if dsb > 0 else None,
            }

        # Exact 4 pure-int Montgomery ln(q)/ln(P_2) bins
        lbin_names = ("0.5000_0.5625", "0.5625_0.6250", "0.6250_0.6875", "0.6875_0.7500")
        lbin_json: Dict[str, Any] = {}
        lbin_fano_raw: List[Optional[Fraction]] = []
        lbin_fano_P_raw: List[Optional[Fraction]] = []
        for bi, bname in enumerate(lbin_names):
            hb = sum_pairs_balanced(lbin_H_pairs[bi])
            vb = Fraction(lbin_qnPA5_sq[bi], 1) - Fraction(2 * pa5_card * lbin_nPA5[bi], 1) + Fraction(M_sq, 1) * hb
            dsb = Fraction(lbin_qnPA5[bi], 1)
            fb = vb / dsb if dsb > 0 else None

            vbp = Fraction(lbin_qnP_sq[bi], 1) - Fraction(2 * p_card * lbin_nP[bi], 1) + Fraction(p_card * p_card, 1) * hb
            dsbp = Fraction(lbin_qnP[bi], 1)
            fbp = vbp / dsbp if dsbp > 0 else None

            lbin_fano_raw.append(fb)
            lbin_fano_P_raw.append(fbp)
            lbin_json[bname] = {
                "q_count": len(lbin_H_pairs[bi]),
                "fano_PA5": q_pair(fb) if fb is not None else None,
                "fano_PA5_dec": frac_dec_str(fb, 6) if fb is not None else None,
                "fano_P": q_pair(fbp) if fbp is not None else None,
                "fano_P_dec": frac_dec_str(fbp, 6) if fbp is not None else None,
            }

        # Per-q fano(q) stats & zero-hit share of V_BDH
        nz_sorted = sorted(per_q_fano_nz)
        nz_med = nz_sorted[len(nz_sorted) // 2] if nz_sorted else Fraction(0, 1)
        zero_hit_V = Fraction(M_sq, 1) * sum_pairs_balanced(zero_hit_H_pairs)
        zero_hit_V_share = zero_hit_V / V_BDH if V_BDH > 0 else Fraction(0, 1)

        # Pure-Q upper-bound headroom checks
        v_plus_ms_over_ds = (V_BDH + MeanShift) / DiagSub
        headroom_m2h = (DiagSub - V_BDH - MeanShift) / M_sq_H
        assert headroom_m2h == Fraction(1, 1) - bdh_ratio
        v_le_ds = (V_BDH <= DiagSub)
        v_le_3_4_ds = (4 * V_BDH <= 3 * DiagSub)
        v_ms_le_ds = (V_BDH + MeanShift <= DiagSub)

        tick("bdh_fano_deep_dissection_evals")
        bdh_exp3_json = {
            "bdh_ratio_PA5": q_pair(bdh_ratio),
            "bdh_ratio_PA5_dec": frac_dec_str(bdh_ratio, 6),
            "full_sq_ratio_PA5": q_pair(full_sq_ratio),
            "full_sq_ratio_PA5_dec": frac_dec_str(full_sq_ratio, 6),
            "fano_CW5": q_pair(fano_CW5),
            "fano_CW5_dec": frac_dec_str(fano_CW5, 6),
            "fano_P": q_pair(fano_P),
            "fano_P_dec": frac_dec_str(fano_P, 6),
            "fano_PA5": q_pair(fano_PA5),
            "fano_PA5_dec": frac_dec_str(fano_PA5, 6),
            "tau_W5": q_pair(tau_W5),
            "tau_W5_dec": frac_dec_str(tau_W5, 6),
            "rand_thin_pred": q_pair(rand_thin_pred),
            "rand_thin_pred_dec": frac_dec_str(rand_thin_pred, 6),
            "det_W5_anti_clustering_bonus": q_pair(det_W5_bonus),
            "det_W5_anti_clustering_bonus_dec": frac_dec_str(det_W5_bonus, 6),
            "fano_PA5_phi_centered_dec": frac_dec_str(fano_PA5_phi, 6),
            "phi_center_delta_dec": frac_dec_str(phi_center_delta, 6),
            "zero_hit_q_count": zero_hit_q_cnt,
            "zero_hit_V_share_dec": frac_dec_str(zero_hit_V_share, 6),
            "per_q_nz_fano_stats": frac_group_stats(per_q_fano_nz),
            "per_q_nz_fano_median_dec": frac_dec_str(nz_med, 6),
            "bands_D_T_S": band_json,
            "montgomery_log_bins": lbin_json,
            "V_plus_MeanShift_over_DiagSub": q_pair(v_plus_ms_over_ds),
            "V_plus_MeanShift_over_DiagSub_dec": frac_dec_str(v_plus_ms_over_ds, 6),
            "headroom_1_minus_bdh_ratio": q_pair_lo(headroom_m2h),
            "headroom_1_minus_bdh_ratio_dec": frac_dec_str(headroom_m2h, 6),
            "V_le_DiagSub": v_le_ds,
            "V_le_3_4_DiagSub": v_le_3_4_ds,
            "V_plus_MeanShift_le_DiagSub": v_ms_le_ds,
            "raw_head_cap_sub_margin_eft_off": pa5_card - raw_head_cap_sum,
            "raw_head_cap_ratio_eft_off_dec": frac_dec_str(Fraction(raw_head_cap_sum, pa5_card), 6),
        }
        bdh_exp3_raw = {
            "bdh_ratio": bdh_ratio,
            "full_sq_ratio": full_sq_ratio,
            "fano_CW5": fano_CW5,
            "fano_P": fano_P,
            "fano_PA5": fano_PA5,
            "tau_W5": tau_W5,
            "rand_thin_pred": rand_thin_pred,
            "det_W5_bonus": det_W5_bonus,
            "phi_center_delta": phi_center_delta,
            "zero_hit_V_share": zero_hit_V_share,
            "nz_fano_med": nz_med,
            "band_fano_D": band_fano_raw["D"],
            "band_fano_T": band_fano_raw["T"],
            "band_fano_S": band_fano_raw["S"],
            "band_fano_P_D": band_fano_P_raw["D"],
            "band_fano_P_T": band_fano_P_raw["T"],
            "band_fano_P_S": band_fano_P_raw["S"],
            "lbin_fano": lbin_fano_raw,
            "lbin_fano_P": lbin_fano_P_raw,
            "v_plus_ms_over_ds": v_plus_ms_over_ds,
            "headroom_m2h": headroom_m2h,
            "v_le_ds": v_le_ds,
            "v_le_3_4_ds": v_le_3_4_ds,
            "v_ms_le_ds": v_ms_le_ds,
            "raw_head_cap_margin": pa5_card - raw_head_cap_sum,
            "raw_head_cap_ratio": Fraction(raw_head_cap_sum, pa5_card),
        }

    # Pinned v3.52A baselines for Ablations 1, 3, 4
    v52_tper_p065 = to_frac(c52["p0_065"]["joint_a0_main_plus_tper"])
    v52_tper_p075 = to_frac(c52["p0_075"]["joint_a0_main_plus_tper"])
    v52_ap_w5 = to_frac(v52_row["v348A_pinned_baselines"]["a0_AP_W5_p05_2dx2d"])
    v52_k_mod6 = to_frac(v52_row["track3_bdh_second_moment"]["k_mod6_0_share"])

    row_json = {
        "E": E,
        "MUR": MUR_CLASS[E % 12],
        "is_highlight": is_highlight,
        "is_mobius_target": is_mobius,
        "C3": c3,
        "p0": p0,
        "P2": p2,
        "sq": sq,
        "s": s,
        "P_card": p_card,
        "PA5_card": pa5_card,
        "Q_card": len(Q),
        "T": T_total,
        "cutoffs": {
            "p0_05": cut_p05["json"],
            "p0_065": cut_p065["json"],
            "p0_075": cut_p075["json"],
            "p0_085": cut_p085["json"] if cut_p085 is not None else None,
        },
        "exp3_bdh_fano_dissection": bdh_exp3_json,
    }

    raw_row = {
        "E": E,
        "MUR": MUR_CLASS[E % 12],
        "p05": cut_p05["raw"],
        "p065": cut_p065["raw"],
        "p075": cut_p075["raw"],
        "p085": cut_p085["raw"] if cut_p085 is not None else None,
        "bdh": bdh_exp3_raw,
        "v52_tper_p065": v52_tper_p065,
        "v52_tper_p075": v52_tper_p075,
        "v52_ap_w5": v52_ap_w5,
        "v52_k_mod6": v52_k_mod6,
    }
    return {"row": row_json, "raw": raw_row}


def summarize_group_exp1_2_3(raws: List[Dict[str, Any]], include_bdh: bool, include_p085: bool = False) -> Dict[str, Any]:
    out: Dict[str, Any] = {"count": len(raws), "exp1_q_outer_rowspace": {}}
    cut_keys = ("p05", "p065", "p075", "p085") if include_p085 else ("p05", "p065", "p075")
    for ck in cut_keys:
        cs = [r[ck] for r in raws if r[ck] is not None]
        out["exp1_q_outer_rowspace"][ck] = {
            "totalG": frac_group_stats([c["totalG"] for c in cs]),
            "max_abs_sw": frac_group_stats([c["max_abs_sw"] for c in cs]),
            "max_sw2_G": frac_group_stats([c["max_sw2_G"] for c in cs]),
            "abs_sw_le_1_pass": sum(1 for c in cs if c["abs_sw_le_1"]),
            "RowDiag_mass_over_sumQ": frac_group_stats([c["rd_mass_sumQ"] for c in cs]),
            "RowDiag_mass_lt_quarter_pass": sum(1 for c in cs if c["rd_mass_lt_quarter"]),
            "RowOff_over_RowDiag_mass": frac_group_stats([c["ro_over_rd_mass"] for c in cs]),
            "SharedArm_over_RowDiag_mass": frac_group_stats([c["sh_over_rd_mass"] for c in cs]),
            "Disjoint_over_RowDiag_mass": frac_group_stats([c["disj_over_rd_mass"] for c in cs]),
            "OffDiag_over_Diag_mass": frac_group_stats([c["off_over_diag_mass"] for c in cs]),
            "unwt_mean_r2": frac_group_stats([c["unwt_mean_r2"] for c in cs]),
            "RowDiag_unwt_over_sumQ2tot": frac_group_stats([c["rd_unwt_q2tot"] for c in cs]),
            "RowOff_over_RowDiag_unwt": frac_group_stats([c["ro_over_rd_unwt"] for c in cs]),
            "q_mass_a0": frac_group_stats([c["q_mass_a0"] for c in cs]),
            "q_mass_a0_pass": sum(1 for c in cs if c["q_mass_a0"] < 1),
            "q_mass_scr_pass": sum(1 for c in cs if c["q_mass_scr"]),
            "q_mass_diag_only_a0": frac_group_stats([c["q_mass_diag_only_a0"] for c in cs]),
            "q_mass_diag_only_a0_pass": sum(1 for c in cs if c["q_mass_diag_only_a0"] < 1),
            "q_mass_diag_only_scr_pass": sum(1 for c in cs if c["q_mass_diag_only_scr"]),
        }

    # Exp 2 summaries for cutoffs where x_raw is populated
    out["exp2_cond_x1_rowspace"] = {}
    for ck in cut_keys:
        xs = [r[ck]["x_raw"] for r in raws if r[ck] is not None and r[ck]["x_raw"]]
        if not xs:
            continue
        out["exp2_cond_x1_rowspace"][ck] = {
            "count": len(xs),
            "raw_RowDiag_over_Qnorm": frac_group_stats([x["rd_x_raw_qnorm"] for x in xs]),
            "raw_RowOff_over_RowDiag": frac_group_stats([x["ro_over_rd_x_raw"] for x in xs]),
            "raw_cs_over_pair0": frac_group_stats([x["x_raw_cs_over_pair0"] for x in xs]),
            "raw_a0": frac_group_stats([x["x_raw_a0"] for x in xs]),
            "raw_a0_pass": sum(1 for x in xs if x["x_raw_a0"] < 1),
            "cond_RowDiag_over_Qnorm": frac_group_stats([x["rd_x_cond_qnorm"] for x in xs]),
            "cond_RowOff_over_RowDiag": frac_group_stats([x["ro_over_rd_x_cond"] for x in xs]),
            "cond_RowOff_lt_0_count": sum(1 for x in xs if x["ro_x_cond_lt_0"]),
            "cond_RowOff_le_0_count": sum(1 for x in xs if x["ro_x_cond_le_0"]),
            "S_cond_over_S_raw": frac_group_stats([x["s_cond_over_s_raw"] for x in xs]),
            "abs_E_bias_over_pair0": frac_group_stats([x["e_bias_over_pair0"] for x in xs]),
            "cond_full_m_err_over_pair0": frac_group_stats([x["x_cond_m_err_pair0"] for x in xs]),
            "cond_full_a0": frac_group_stats([x["x_cond_a0"] for x in xs]),
            "cond_full_a0_pass": sum(1 for x in xs if x["x_cond_a0"] < 1),
            "cond_full_scr_pass": sum(1 for x in xs if x["x_cond_scr"]),
            "cond_rowdiag_only_m_err_over_pair0": frac_group_stats([x["x_cond_rd_only_m_err_pair0"] for x in xs]),
            "cond_rowdiag_only_a0": frac_group_stats([x["x_cond_rd_only_a0"] for x in xs]),
            "cond_rowdiag_only_a0_pass": sum(1 for x in xs if x["x_cond_rd_only_a0"] < 1),
            "cond_rowdiag_only_scr_pass": sum(1 for x in xs if x["x_cond_rd_only_scr"]),
        }

    if include_bdh:
        bs = [r["bdh"] for r in raws if r["bdh"]]
        lbin_names = ("0.5000_0.5625", "0.5625_0.6250", "0.6250_0.6875", "0.6875_0.7500")
        out["exp3_bdh_fano"] = {
            "count": len(bs),
            "bdh_ratio_PA5": frac_group_stats([b["bdh_ratio"] for b in bs]),
            "full_sq_ratio_PA5": frac_group_stats([b["full_sq_ratio"] for b in bs]),
            "fano_CW5": frac_group_stats([b["fano_CW5"] for b in bs]),
            "fano_P": frac_group_stats([b["fano_P"] for b in bs]),
            "fano_PA5": frac_group_stats([b["fano_PA5"] for b in bs]),
            "tau_W5": frac_group_stats([b["tau_W5"] for b in bs]),
            "rand_thin_pred": frac_group_stats([b["rand_thin_pred"] for b in bs]),
            "det_W5_bonus": frac_group_stats([b["det_W5_bonus"] for b in bs]),
            "phi_center_delta": frac_group_stats([b["phi_center_delta"] for b in bs]),
            "zero_hit_V_share": frac_group_stats([b["zero_hit_V_share"] for b in bs]),
            "per_q_nz_fano_median": frac_group_stats([b["nz_fano_med"] for b in bs]),
            "band_fano_PA5": {
                "D": frac_group_stats([b["band_fano_D"] for b in bs]),
                "T": frac_group_stats([b["band_fano_T"] for b in bs]),
                "S": frac_group_stats([b["band_fano_S"] for b in bs]),
            },
            "band_fano_P": {
                "D": frac_group_stats([b["band_fano_P_D"] for b in bs]),
                "T": frac_group_stats([b["band_fano_P_T"] for b in bs]),
                "S": frac_group_stats([b["band_fano_P_S"] for b in bs]),
            },
            "montgomery_log_bins_PA5": {
                lbin_names[i]: frac_group_stats([b["lbin_fano"][i] for b in bs])
                for i in range(4)
            },
            "montgomery_log_bins_P": {
                lbin_names[i]: frac_group_stats([b["lbin_fano_P"][i] for b in bs])
                for i in range(4)
            },
            "V_plus_MeanShift_over_DiagSub": frac_group_stats([b["v_plus_ms_over_ds"] for b in bs]),
            "headroom_1_minus_bdh_ratio": frac_group_stats([b["headroom_m2h"] for b in bs]),
            "V_le_DiagSub_pass": sum(1 for b in bs if b["v_le_ds"]),
            "V_le_3_4_DiagSub_pass": sum(1 for b in bs if b["v_le_3_4_ds"]),
            "V_plus_MeanShift_le_DiagSub_pass": sum(1 for b in bs if b["v_ms_le_ds"]),
            "raw_head_cap_ratio_eft_off": frac_group_stats([b["raw_head_cap_ratio"] for b in bs]),
            "raw_head_cap_positive_pass": sum(1 for b in bs if b["raw_head_cap_margin"] > 0),
        }
    return out


def main() -> int:
    # 1. Verify all 6/6 master Crystals match v3.54.0 BEFORE computation
    crystals_verified: Dict[str, str] = {}
    for cname, expected in sorted(MASTER_CRYSTAL_EXPECTED.items()):
        cpath = CRYSTAL_DIR / cname
        assert cpath.is_file(), f"Missing master Crystal: {cpath}"
        live = sha256_file(cpath)
        assert live == expected, f"Crystal SHA mismatch for {cname}: {live} != {expected}"
        crystals_verified[cname] = live
    tick("master_crystal_sha256_checks", len(crystals_verified))

    # 2. Record SHA-256 of all 9/9 read-only upstream anchors
    upstream_sha: Dict[str, str] = {}
    for label, upath in sorted(UPSTREAM_ANCHORS.items()):
        assert upath.is_file(), f"Missing upstream anchor: {upath}"
        upstream_sha[label] = sha256_file(upath)
    tick("upstream_anchor_sha256_checks", len(upstream_sha))

    # Load v3.52A receipt (read-only) for 72/72 bit-for-bit parity verification
    v52_data = json.loads(V352A_RECEIPT_PATH.read_text(encoding="utf-8"))
    v52_by_E = {r["E"]: r for r in v52_data["rows"]}

    # 3. Deterministic prime bank (#016 bPulse + #171 extendBankLead)
    bank_limit = 40_000
    bank = build_eft_prime_bank(bank_limit)
    unique_E, groups = build_target_suite(bank)
    max_sq = max(isqrt(ev) for ev in unique_E)
    facs, prims = build_factorial_primorial_marks(max_sq, bank)

    highlight_set = set(HIGHLIGHT_TARGETS)
    mobius_set = set(MOBIUS_ANATOMY_TARGETS)
    past60_set = set(groups["past_223M_all60"])

    res_by_E: Dict[int, Dict[str, Any]] = {}
    for ev in unique_E:
        res_by_E[ev] = analyze_target(
            ev, bank, facs, prims,
            is_highlight=(ev in highlight_set),
            is_mobius=(ev in mobius_set),
            is_past223m=(ev in past60_set),
            v52_row=v52_by_E[ev],
        )

    # 4. Group summaries
    summaries = {
        "past_223M_all60": summarize_group_exp1_2_3(
            [res_by_E[e]["raw"] for e in groups["past_223M_all60"]], include_bdh=True
        ),
        "past_223M_A1": summarize_group_exp1_2_3(
            [res_by_E[e]["raw"] for e in groups["past_223M_A1"]], include_bdh=True
        ),
        "past_223M_A2A3": summarize_group_exp1_2_3(
            [res_by_E[e]["raw"] for e in groups["past_223M_A2A3"]], include_bdh=True
        ),
        "adv_min_s": summarize_group_exp1_2_3(
            [res_by_E[e]["raw"] for e in groups["adv_min_s"]], include_bdh=True
        ),
        "highlight_13": summarize_group_exp1_2_3(
            [res_by_E[e]["raw"] for e in groups["highlight_13"]], include_bdh=False, include_p085=True
        ),
    }

    # 5. Experiment 2 Scaling Ladders (250M -> 500M -> 1B)
    ladders_out: Dict[str, List[Dict[str, Any]]] = {}
    for lname, es in SCALING_LADDERS.items():
        pts = []
        for ev in es:
            rj = res_by_E[ev]["row"]
            c75 = rj["cutoffs"]["p0_075"]
            c85 = rj["cutoffs"]["p0_085"]
            pts.append({
                "E": ev,
                "MUR": rj["MUR"],
                "p0_075": {
                    "q_RowDiag_over_sumQ_dec": c75["q_outer_mass_weighted"]["RowDiag_over_sumQ_dec"],
                    "q_RowOff_over_RowDiag_pct_dec": c75["q_outer_mass_weighted"]["RowOff_over_RowDiag_pct_dec"],
                    "q_SharedArm_pct_dec": c75["q_outer_mass_weighted"]["SharedArm_over_RowDiag_pct_dec"],
                    "q_Disjoint_pct_dec": c75["q_outer_mass_weighted"]["Disjoint_over_RowDiag_pct_dec"],
                    "q_joint_a0_dec": c75["q_outer_mass_weighted"]["joint_a0_full_dec"],
                    "x_cond_RowDiag_over_Qnorm_dec": c75["x_outer_rowspace_dual"]["cond_x1"]["RowDiag_over_Qnorm_dec"],
                    "x_cond_RowOff_pct_dec": c75["x_outer_rowspace_dual"]["cond_x1"]["RowOff_over_RowDiag_pct_dec"],
                    "x_cond_joint_a0_dec": c75["x_outer_rowspace_dual"]["cond_x1"]["joint_a0_cond_full_dec"],
                    "x_cond_rowdiag_only_a0_dec": c75["x_outer_rowspace_dual"]["cond_x1"]["joint_a0_cond_rowdiag_only_dec"],
                    "x_raw_joint_a0_dec": c75["x_outer_rowspace_dual"]["raw_x1"]["joint_a0_dec"],
                },
                "p0_085": (
                    {
                        "q_RowDiag_over_sumQ_dec": c85["q_outer_mass_weighted"]["RowDiag_over_sumQ_dec"],
                        "q_RowOff_over_RowDiag_pct_dec": c85["q_outer_mass_weighted"]["RowOff_over_RowDiag_pct_dec"],
                        "q_SharedArm_pct_dec": c85["q_outer_mass_weighted"]["SharedArm_over_RowDiag_pct_dec"],
                        "q_Disjoint_pct_dec": c85["q_outer_mass_weighted"]["Disjoint_over_RowDiag_pct_dec"],
                        "q_joint_a0_dec": c85["q_outer_mass_weighted"]["joint_a0_full_dec"],
                        "x_cond_RowDiag_over_Qnorm_dec": c85["x_outer_rowspace_dual"]["cond_x1"]["RowDiag_over_Qnorm_dec"],
                        "x_cond_RowOff_pct_dec": c85["x_outer_rowspace_dual"]["cond_x1"]["RowOff_over_RowDiag_pct_dec"],
                        "x_cond_joint_a0_dec": c85["x_outer_rowspace_dual"]["cond_x1"]["joint_a0_cond_full_dec"],
                        "x_cond_rowdiag_only_a0_dec": c85["x_outer_rowspace_dual"]["cond_x1"]["joint_a0_cond_rowdiag_only_dec"],
                        "x_raw_joint_a0_dec": c85["x_outer_rowspace_dual"]["raw_x1"]["joint_a0_dec"],
                    }
                    if c85 is not None else None
                ),
            })
        ladders_out[lname] = pts

    # 6. Experiment 4: Mandatory 4/4 Paired EFT-ON vs EFT-OFF Ablations
    p60 = summaries["past_223M_all60"]
    p60_raws = [res_by_E[e]["raw"] for e in groups["past_223M_all60"]]
    hi13 = summaries["highlight_13"]
    p60_a2a3_raws = [res_by_E[e]["raw"] for e in groups["past_223M_A2A3"]]

    tper_p065_stats = frac_group_stats([r["v52_tper_p065"] for r in p60_raws])
    tper_p075_stats = frac_group_stats([r["v52_tper_p075"] for r in p60_raws])
    ap_w5_stats = frac_group_stats([r["v52_ap_w5"] for r in p60_raws])
    k_mod6_a2a3_min = min(r["v52_k_mod6"] for r in p60_a2a3_raws)

    abl1_pass = (
        p60["exp1_q_outer_rowspace"]["p075"]["q_mass_a0_pass"] == 60
        and p60["exp1_q_outer_rowspace"]["p075"]["q_mass_scr_pass"] == 60
        and p60["exp1_q_outer_rowspace"]["p075"]["q_mass_diag_only_a0_pass"] < 60
        and to_frac(p60["exp1_q_outer_rowspace"]["p075"]["q_mass_a0"]["max"])
        < to_frac(p60["exp1_q_outer_rowspace"]["p075"]["q_mass_diag_only_a0"]["max"])
        and sum(1 for r in p60_raws if r["v52_tper_p075"] < 1) == 0
    )

    abl2_pass = (
        p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0_pass"] == 60
        and p60["exp2_cond_x1_rowspace"]["p075"]["cond_rowdiag_only_a0_pass"] == 60
        and p60["exp2_cond_x1_rowspace"]["p075"]["cond_RowOff_lt_0_count"] >= 55
        and to_frac(p60["exp2_cond_x1_rowspace"]["p075"]["cond_RowOff_over_RowDiag"]["max"])
        < to_frac(p60["exp2_cond_x1_rowspace"]["p075"]["raw_RowOff_over_RowDiag"]["min"])
        and hi13["exp2_cond_x1_rowspace"]["p085"]["cond_full_a0_pass"] == 13
        and hi13["exp2_cond_x1_rowspace"]["p085"]["cond_rowdiag_only_a0_pass"] == 13
        and hi13["exp2_cond_x1_rowspace"]["p085"]["cond_RowOff_lt_0_count"] >= 11
        and to_frac(hi13["exp2_cond_x1_rowspace"]["p085"]["cond_full_a0"]["max"])
        < to_frac(hi13["exp2_cond_x1_rowspace"]["p085"]["raw_a0"]["max"])
    )

    abl3_pass = (
        sum(1 for r in p60_raws if r["v52_ap_w5"] < 1) == 0
        and p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0_pass"] == 60
        and k_mod6_a2a3_min == Fraction(1, 1)
    )

    abl4_pass = (
        p60["exp3_bdh_fano"]["V_le_DiagSub_pass"] == 60
        and p60["exp3_bdh_fano"]["V_plus_MeanShift_le_DiagSub_pass"] == 60
        and to_frac(p60["exp3_bdh_fano"]["full_sq_ratio_PA5"]["min"]) > 1
        and to_frac(p60["exp3_bdh_fano"]["bdh_ratio_PA5"]["max"]) < 1
        and p60["exp3_bdh_fano"]["raw_head_cap_positive_pass"] == 0
    )

    assert abl1_pass and abl2_pass and abl3_pass and abl4_pass, (
        f"Ablation failure: {(abl1_pass, abl2_pass, abl3_pass, abl4_pass)} | "
        f"p075_cond_lt0={p60['exp2_cond_x1_rowspace']['p075']['cond_RowOff_lt_0_count']} | "
        f"p075_cond_rd_pass={p60['exp2_cond_x1_rowspace']['p075']['cond_rowdiag_only_a0_pass']} | "
        f"p085_cond_lt0={hi13['exp2_cond_x1_rowspace']['p085']['cond_RowOff_lt_0_count']} | "
        f"p085_cond_rd_pass={hi13['exp2_cond_x1_rowspace']['p085']['cond_rowdiag_only_a0_pass']} | "
        f"raw_cap_pos={p60['exp3_bdh_fano']['raw_head_cap_positive_pass']}"
    )
    tick("mandatory_ablations_4_of_4_verified", 4)

    ablations = {
        "all_4_of_4_ablations_passed": True,
        "ablation_1_q_outer_rowspace_dual_vs_diag_only_and_tri_perq": {
            "passed": abl1_pass,
            "p075_eft_on_q_rowspace_a0": p60["exp1_q_outer_rowspace"]["p075"]["q_mass_a0"],
            "p075_eft_on_q_rowspace_pass": p60["exp1_q_outer_rowspace"]["p075"]["q_mass_a0_pass"],
            "p075_eft_on_q_rowspace_scr_pass": p60["exp1_q_outer_rowspace"]["p075"]["q_mass_scr_pass"],
            "p075_eft_off_modulus_diag_only_a0": p60["exp1_q_outer_rowspace"]["p075"]["q_mass_diag_only_a0"],
            "p075_eft_off_modulus_diag_only_pass": p60["exp1_q_outer_rowspace"]["p075"]["q_mass_diag_only_a0_pass"],
            "p065_eft_off_tri_perq_a0": tper_p065_stats,
            "p075_eft_off_tri_perq_a0": tper_p075_stats,
            "p085_hi13_eft_on_q_rowspace_a0": hi13["exp1_q_outer_rowspace"]["p085"]["q_mass_a0"],
            "p085_hi13_eft_off_modulus_diag_only_a0": hi13["exp1_q_outer_rowspace"]["p085"]["q_mass_diag_only_a0"],
            "p085_hi13_eft_off_modulus_diag_only_pass": hi13["exp1_q_outer_rowspace"]["p085"]["q_mass_diag_only_a0_pass"],
        },
        "ablation_2_cond_x1_rowspace_vs_raw_x1_bias_wall": {
            "passed": abl2_pass,
            "p075_eft_on_cond_full_a0": p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0"],
            "p075_eft_on_cond_full_pass": p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0_pass"],
            "p075_eft_on_cond_rowdiag_only_a0": p60["exp2_cond_x1_rowspace"]["p075"]["cond_rowdiag_only_a0"],
            "p075_eft_on_cond_rowdiag_only_pass": p60["exp2_cond_x1_rowspace"]["p075"]["cond_rowdiag_only_a0_pass"],
            "p075_eft_on_cond_RowOff_lt_0_count": p60["exp2_cond_x1_rowspace"]["p075"]["cond_RowOff_lt_0_count"],
            "p075_eft_off_raw_x1_a0": p60["exp2_cond_x1_rowspace"]["p075"]["raw_a0"],
            "p075_eft_off_raw_x1_RowOff_over_RowDiag": p60["exp2_cond_x1_rowspace"]["p075"]["raw_RowOff_over_RowDiag"],
            "p085_hi13_eft_on_cond_full_a0": hi13["exp2_cond_x1_rowspace"]["p085"]["cond_full_a0"],
            "p085_hi13_eft_on_cond_rowdiag_only_a0": hi13["exp2_cond_x1_rowspace"]["p085"]["cond_rowdiag_only_a0"],
            "p085_hi13_eft_on_cond_RowOff_lt_0_count": hi13["exp2_cond_x1_rowspace"]["p085"]["cond_RowOff_lt_0_count"],
            "p085_hi13_eft_off_raw_x1_a0": hi13["exp2_cond_x1_rowspace"]["p085"]["raw_a0"],
            "p085_hi13_eft_off_raw_x1_cs_over_pair0": hi13["exp2_cond_x1_rowspace"]["p085"]["raw_cs_over_pair0"],
        },
        "ablation_3_prime_carrier_kappa2_and_6divk_vs_pure_ap_kappa4": {
            "passed": abl3_pass,
            "eft_off_pure_ap_kappa4_a0": ap_w5_stats,
            "eft_off_pure_ap_kappa4_pass": sum(1 for r in p60_raws if r["v52_ap_w5"] < 1),
            "eft_on_paircand_p075_cond_a0": p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0"],
            "eft_on_paircand_p075_cond_pass": p60["exp2_cond_x1_rowspace"]["p075"]["cond_full_a0_pass"],
            "eft_on_A2A3_6divk_min_share": q_pair(k_mod6_a2a3_min),
            "eft_on_det_W5_fano_bonus_A2A3": summaries["past_223M_A2A3"]["exp3_bdh_fano"]["det_W5_bonus"],
        },
        "ablation_4_bdh_fano_vs_undeleted_full_sq_and_raw_capacity_sub": {
            "passed": abl4_pass,
            "eft_on_bdh_ratio_PA5": p60["exp3_bdh_fano"]["bdh_ratio_PA5"],
            "eft_on_fano_PA5": p60["exp3_bdh_fano"]["fano_PA5"],
            "eft_on_V_le_DiagSub_pass": p60["exp3_bdh_fano"]["V_le_DiagSub_pass"],
            "eft_on_V_le_3_4_DiagSub_pass": p60["exp3_bdh_fano"]["V_le_3_4_DiagSub_pass"],
            "eft_on_V_plus_MS_le_DiagSub_pass": p60["exp3_bdh_fano"]["V_plus_MeanShift_le_DiagSub_pass"],
            "eft_off_undeleted_full_sq_ratio": p60["exp3_bdh_fano"]["full_sq_ratio_PA5"],
            "eft_off_raw_capacity_sub_ratio": p60["exp3_bdh_fano"]["raw_head_cap_ratio_eft_off"],
            "eft_off_raw_capacity_sub_positive_pass": p60["exp3_bdh_fano"]["raw_head_cap_positive_pass"],
        },
    }

    # Re-verify all 6/6 master Crystals post-computation
    for cname, expected in sorted(MASTER_CRYSTAL_EXPECTED.items()):
        assert sha256_file(CRYSTAL_DIR / cname) == expected

    receipt = {
        "mission": "P3-GB-ROWSPACE-DUAL-O2-SURVEY-6",
        "version": "v3.55A",
        "conjecture": "Goldbach",
        "lab": "v3_55A_Goldbach_RowSpaceDual_O2_Survey6_Lab",
        "all_checks_ok": True,
        "master_crystals_sha256_verified": crystals_verified,
        "upstream_anchors_sha256": upstream_sha,
        "prime_bank_limit": bank_limit,
        "prime_bank_count": len(bank),
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "summaries": summaries,
        "exp2_scaling_ladders_250M_to_1B": ladders_out,
        "exp4_mandatory_ablations_4_of_4": ablations,
        "rows": [res_by_E[e]["row"] for e in unique_E],
    }

    total_nodes = assert_no_json_floats(receipt)
    receipt["integrity_checks"] = {
        "zero_json_floats": True,
        "total_json_nodes_audited": total_nodes,
        "all_72_v352A_parity_passed": True,
        "all_rowspace_dual_identities_zero_discrepancy": True,
        "all_mobius_anatomy_identities_zero_discrepancy": True,
        "all_4_of_4_ablations_passed": True,
        "all_6_of_6_master_crystals_unchanged": True,
    }

    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(
        f"PRODUCER_OK | bytes={len(payload)} | nodes={total_nodes} | floats=0 | "
        f"sha256={digest}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
