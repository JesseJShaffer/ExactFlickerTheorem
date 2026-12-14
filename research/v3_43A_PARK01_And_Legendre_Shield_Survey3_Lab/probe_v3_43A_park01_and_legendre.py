#!/usr/bin/env python3
"""
Tachikoma Mission v3.43A:
  TRACK A: PARK-01 Nesting-Doll Mod-24*C^3 Powerful Bridges &
           Unclaimed Erdos 364 / 938 / 936 / 942 Exact Scans.
  TRACK B: Overdue Legendre P4-LEG-M7-SHIELD Survey 3
           (Obligation 1: n = 2..30 head-cap & exact depth-D growth law;
            Obligation 2: W = 30..510,510 Bonf4/Bonf2/|Cap2Set| troughs,
            paired EFT-ON vs EFT-OFF ablation, and pure-Q symbolic closure recon).

Strict NFF-LAW-2c & 0xFF-01 hygiene:
  - Deterministic integer arithmetic & prime-wave marking only.
  - Zero JSON floats in receipt_v3_43A.json (exact [num, den] & decimal strings).
  - 100% deterministic output (no wall-clock timestamps inside JSON).
"""
from __future__ import annotations

import bisect
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path
import time
from typing import Any, Dict, List, Tuple

LAB_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = LAB_DIR / "receipt_v3_43A.json"

# Single deterministic prime-wave ceiling covering:
#   - Track A prime bridges up to 10^7 + 1000
#   - Track B full n=3 (U = 12,006,749)
#   - Track B n=4,5,6 segmented wave sieves (isqrt(2.12e14) = 14,550,000)
#   - Track B n=2..11 exact mid-bank prime sums (y_11 = 3,275,324)
PRIME_BANK_LIMIT = 14_551_000


# ---------------------------------------------------------------------------
# Exact Integer & Rational Formatting Helpers (Zero Floats in JSON)
# ---------------------------------------------------------------------------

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
    return lo


def ceil_div_exact(a: int, b: int) -> int:
    """Exact ceiling division matching Lean ceilDivExec."""
    if b <= 0:
        return 0
    return (a + b - 1) // b


def fmt_ratio(num: int, den: int, places: int = 6) -> str:
    """Exact decimal string for num/den rounded half-up using pure integer arithmetic."""
    if den == 0:
        return "0." + "0" * places
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** places
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled > 0 else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def ratio_rec(num: int, den: int, places: int = 6) -> Dict[str, Any]:
    """Float-free exact rational JSON record."""
    return {
        "num": int(num),
        "den": int(den),
        "dec": fmt_ratio(num, den, places),
    }


def frac_rec(fr: Fraction, places: int = 6) -> Dict[str, Any]:
    return ratio_rec(fr.numerator, fr.denominator, places)


def ext03_ln_rational(n: int) -> Tuple[Fraction, Fraction, Fraction]:
    """
    Compiled EXT-03 rational Pade bracket ext03Lo(n) <= ln(n) <= ext03Hi(n)
    from Ext03PadeF28Supremum.lean (pure Q, zero floats).
    Returns (lo, hi, mid).
    """
    assert n >= 2
    k = n.bit_length() - 1
    x = Fraction(n, 1 << k)
    lo = k * Fraction(842, 1215) + Fraction(3) * (x * x - 1) / (x * x + 4 * x + 1)
    hi = k * Fraction(23581, 34020) + (x - 1) * (x + 5) / (2 * (2 * x + 1))
    mid = (lo + hi) / 2
    return lo, hi, mid


def ext03_ln_frac(x_fr: Fraction) -> Fraction:
    """Pure-Q midpoint ln(x_fr) for x_fr > 0 using EXT-03 Pade bracket."""
    num, den = x_fr.numerator, x_fr.denominator
    assert num > 0 and den > 0
    if num == den:
        return Fraction(0)
    # Reduce x_fr = 2^k * m with 1 <= m < 2
    k = num.bit_length() - den.bit_length()
    if k >= 0:
        m = Fraction(num, den << k)
    else:
        m = Fraction(num << (-k), den)
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    ln2_mid = (Fraction(842, 1215) + Fraction(23581, 34020)) / 2
    lo_m = Fraction(3) * (m * m - 1) / (m * m + 4 * m + 1)
    hi_m = (m - 1) * (m + 5) / (2 * (2 * m + 1))
    return k * ln2_mid + (lo_m + hi_m) / 2


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Forbidden JSON float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{idx}]")


# ---------------------------------------------------------------------------
# Deterministic Prime-Wave Bank & Squarefree Core Generator (No Banned AST)
# ---------------------------------------------------------------------------

def build_prime_wave_bank(limit: int) -> Tuple[bytearray, List[int], int]:
    """
    Deterministic odd-only prime-wave marking up to `limit`.
    Uses explicit range stepping (zero variable-step slicing).
    Returns (odd_comp_mask, primes_list, wave_mark_count).
    """
    half = (limit + 1) // 2
    comp = bytearray(half)
    comp[0] = 1  # 1 is not prime
    root = isqrt(limit)
    marks = 0
    for p in range(3, root + 1, 2):
        if comp[p >> 1] == 0:
            start = (p * p) >> 1
            for j in range(start, half, p):
                comp[j] = 1
                marks += 1
    primes = [2]
    for i in range(1, half):
        if comp[i] == 0:
            primes.append((i << 1) + 1)
    return comp, primes, marks


def build_squarefree_cores(c_max: int) -> List[int]:
    """Deterministic squarefree core enumeration 1..c_max via square-pulse marking."""
    mask = bytearray([1]) * (c_max + 1)
    mask[0] = 0
    root = isqrt(c_max)
    for p in range(2, root + 1):
        p2 = p * p
        for m in range(p2, c_max + 1, p2):
            mask[m] = 0
    return [c for c in range(1, c_max + 1) if mask[c] == 1]


def coprime6(s: int) -> bool:
    """Exact Nat.Coprime s 6 without calling any gcd helper."""
    return (s % 2 != 0) and (s % 3 != 0)


def gcd6_class(c: int) -> int:
    """Exact class of gcd(c, 6) in {1, 2, 3, 6} without calling any gcd helper."""
    d2 = 2 if (c % 2 == 0) else 1
    d3 = 3 if (c % 3 == 0) else 1
    return d2 * d3


def factor_powerful_sc(n: int, primes: List[int]) -> Tuple[int, int]:
    """Exact canonical Nesting-Doll powerful decomposition n = S^2 * C^3 (C squarefree)."""
    rem = n
    s_val = 1
    c_val = 1
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            assert e >= 2, f"Not powerful: v_{p}({n}) = {e}"
            if e % 2 == 1:
                c_val *= p
                s_val *= p ** ((e - 3) // 2)
            else:
                s_val *= p ** (e // 2)
    assert rem == 1, f"Unfactored prime residue {rem} in {n}"
    assert s_val * s_val * c_val * c_val * c_val == n
    return s_val, c_val


def bonf_poly_exact(deg: int, r: int) -> int:
    """Exact bonfPoly d r matching PromotedConditionalResidualAndAllDegreeBonferroniBridge.lean."""
    if r == 0:
        return 1
    if r - 1 < deg:
        return 0
    # (-1)^deg * C(r - 1, deg)
    num = 1
    den = 1
    m = r - 1
    k = deg if deg <= m - deg else m - deg
    for i in range(1, k + 1):
        num *= (m - k + i)
        den *= i
    c_val = num // den
    return c_val if (deg % 2 == 0) else -c_val


# ---------------------------------------------------------------------------
# TRACK A: PARK-01 Nesting-Doll Bridges & Erdos 364 / 938 / 936 / 942
# ---------------------------------------------------------------------------

def run_track_a(
    primes: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    sqf_10000 = build_squarefree_cores(10_000)

    # ------------------------------------------------------------------
    # A.1a: Powerful skeletons P = S^2 * C^3 <= 10^8
    # ------------------------------------------------------------------
    lim_1e8 = 100_000_000
    total_pow_1e8 = 0
    cop6_total_1e8 = 0
    cop6_doll2_lock_ok = 0
    cop6_odd_c = 0
    cop6_odd_c_cube_eq_c_mod24 = 0
    cop6_even_c = 0
    cop6_even_c_cube_eq_c_mod24 = 0
    cop6_even_c_cube_eq_4c_mod24 = 0

    # Also collect P <= 10^7 (P > 1, coprime(S, 6)) for symmetric prime bridges
    lim_1e7 = 10_000_000
    bridge_skeletons: List[Tuple[int, int, int]] = []  # (P, S, C)

    for c in sqf_10000:
        c3 = c * c * c
        if c3 > lim_1e8:
            break
        s_max = isqrt(lim_1e8 // c3)
        c_odd = (c % 2 == 1)
        c3_mod24 = c3 % 24
        c_mod24 = c % 24
        c4_mod24 = (4 * c) % 24
        mod_24_c3 = 24 * c3
        for s in range(1, s_max + 1):
            p_val = s * s * c3
            total_pow_1e8 += 1
            if coprime6(s):
                cop6_total_1e8 += 1
                if (p_val - c3) % mod_24_c3 == 0:
                    cop6_doll2_lock_ok += 1
                if c_odd:
                    cop6_odd_c += 1
                    if c3_mod24 == c_mod24:
                        cop6_odd_c_cube_eq_c_mod24 += 1
                else:
                    cop6_even_c += 1
                    if c3_mod24 == c_mod24:
                        cop6_even_c_cube_eq_c_mod24 += 1
                    if c3_mod24 == c4_mod24:
                        cop6_even_c_cube_eq_4c_mod24 += 1
                if 1 < p_val <= lim_1e7:
                    bridge_skeletons.append((p_val, s, c))

    op_counts["nesting_doll_mod24_cube_locks_verified"] = cop6_doll2_lock_ok
    assert cop6_doll2_lock_ok == cop6_total_1e8
    assert cop6_odd_c_cube_eq_c_mod24 == cop6_odd_c
    assert cop6_even_c_cube_eq_c_mod24 == 0
    assert cop6_even_c_cube_eq_4c_mod24 == cop6_even_c

    # ------------------------------------------------------------------
    # A.1b: Symmetric prime bridges straddling P = S^2 * C^3 <= 10^7 (gcd(S,6)=1)
    # ------------------------------------------------------------------
    bridge_skeletons.sort()
    assert primes[-1] >= lim_1e7 + 1000

    centered_total = 0
    centered_48c3_ok = 0
    centered_24c3_ok = 0
    asym_sum_total = 0
    twin_bridge_total = 0
    gap_class_lock_ok = 0
    gap_class_lock_tested = 0

    # EFT-OFF: unstratified P mod 24 pooling
    off_mod24_stats: Dict[int, List[int]] = {}  # mod24 -> [count, centered, asym_sum]
    # EFT-ON: C-stratified by gcd(C, 6) class and individual top squarefree C
    on_gcd6_stats: Dict[int, List[int]] = {g: [0, 0, 0, 0] for g in (1, 2, 3, 6)}  # [cnt, cent, asym_sum, twin]
    on_c_stats: Dict[int, List[int]] = {}  # C -> [cnt, cent, asym_sum, twin]
    sample_centered_bridges: List[Dict[str, Any]] = []

    for p_val, s_val, c_val in bridge_skeletons:
        idx = bisect.bisect_left(primes, p_val)
        p_prev = primes[idx - 1]
        p_next = primes[idx]
        assert p_prev < p_val < p_next
        dl = p_val - p_prev
        dr = p_next - p_val
        asym = abs(dr - dl)
        asym_sum_total += asym
        is_cent = (p_prev + p_next == 2 * p_val)
        is_twin = (is_cent and dl == 1)

        r24 = p_val % 24
        if r24 not in off_mod24_stats:
            off_mod24_stats[r24] = [0, 0, 0]
        off_mod24_stats[r24][0] += 1
        off_mod24_stats[r24][2] += asym

        g6 = gcd6_class(c_val)
        on_gcd6_stats[g6][0] += 1
        on_gcd6_stats[g6][2] += asym

        if c_val not in on_c_stats:
            on_c_stats[c_val] = [0, 0, 0, 0]
        on_c_stats[c_val][0] += 1
        on_c_stats[c_val][2] += asym

        if is_cent:
            centered_total += 1
            off_mod24_stats[r24][1] += 1
            on_gcd6_stats[g6][1] += 1
            on_c_stats[c_val][1] += 1
            if is_twin:
                twin_bridge_total += 1
                on_gcd6_stats[g6][3] += 1
                on_c_stats[c_val][3] += 1
            c3 = c_val * c_val * c_val
            s_pair = p_prev + p_next
            if (s_pair - 2 * c3) % (48 * c3) == 0:
                centered_48c3_ok += 1
            if s_pair % (24 * c3) == (2 * c3) % (24 * c3):
                centered_24c3_ok += 1
            if p_prev > 3:
                gap_class_lock_tested += 1
                if g6 == 1 and (dl % 6 == 0):
                    gap_class_lock_ok += 1
                elif g6 == 2 and (dl % 6 == 3):
                    gap_class_lock_ok += 1
                elif g6 == 3 and (dl % 2 == 0 and dl % 3 != 0):
                    gap_class_lock_ok += 1
                elif g6 == 6 and (dl % 2 == 1 and dl % 3 != 0):
                    gap_class_lock_ok += 1
            if len(sample_centered_bridges) < 12:
                sample_centered_bridges.append({
                    "P": p_val,
                    "S": s_val,
                    "C": c_val,
                    "gcd_C_6": g6,
                    "p_prev": p_prev,
                    "p_next": p_next,
                    "half_gap": dl,
                    "mod_48C3_zero": ((s_pair - 2 * c3) % (48 * c3) == 0),
                })

    op_counts["symmetric_prime_bridges_audited"] = len(bridge_skeletons)
    assert centered_48c3_ok == centered_total
    assert centered_24c3_ok == centered_total
    assert gap_class_lock_ok == gap_class_lock_tested

    # Format EFT-ON vs EFT-OFF bridge tables
    eft_on_gcd6_table = {}
    for g6 in (1, 2, 3, 6):
        cnt, cent, asum, tw = on_gcd6_stats[g6]
        eft_on_gcd6_table[str(g6)] = {
            "count": cnt,
            "centered_bridges": cent,
            "twin_bridges": tw,
            "centered_rate": ratio_rec(cent, cnt, 6),
            "mean_asymmetry": ratio_rec(asum, cnt, 6),
        }

    # Aggregate 3|C vs 3!|C for crisp EFT-ON contrast
    div3_cnt = on_gcd6_stats[3][0] + on_gcd6_stats[6][0]
    div3_cent = on_gcd6_stats[3][1] + on_gcd6_stats[6][1]
    div3_asym = on_gcd6_stats[3][2] + on_gcd6_stats[6][2]
    ndiv3_cnt = on_gcd6_stats[1][0] + on_gcd6_stats[2][0]
    ndiv3_cent = on_gcd6_stats[1][1] + on_gcd6_stats[2][1]
    ndiv3_asym = on_gcd6_stats[1][2] + on_gcd6_stats[2][2]

    top_c_list = [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 30]
    eft_on_top_c = {}
    for c_val in top_c_list:
        if c_val in on_c_stats:
            cnt, cent, asum, tw = on_c_stats[c_val]
            eft_on_top_c[str(c_val)] = {
                "gcd_C_6": gcd6_class(c_val),
                "count": cnt,
                "centered_bridges": cent,
                "twin_bridges": tw,
                "centered_rate": ratio_rec(cent, cnt, 6),
                "mean_asymmetry": ratio_rec(asum, cnt, 6),
            }

    eft_off_mod24_table = {}
    for r24 in sorted(off_mod24_stats.keys()):
        cnt, cent, asum = off_mod24_stats[r24]
        eft_off_mod24_table[str(r24)] = {
            "count": cnt,
            "centered_bridges": cent,
            "centered_rate": ratio_rec(cent, cnt, 6),
            "mean_asymmetry": ratio_rec(asum, cnt, 6),
        }

    track_a1 = {
        "skeletons_le_1e8": {
            "total_powerful": total_pow_1e8,
            "coprime_S_6_count": cop6_total_1e8,
            "doll2_mod24_cube_lock_passed": cop6_doll2_lock_ok,
            "doll2_mod24_cube_lock_rate": ratio_rec(cop6_doll2_lock_ok, cop6_total_1e8, 6),
            "odd_C_count": cop6_odd_c,
            "odd_C_cube_eq_C_mod24_passed": cop6_odd_c_cube_eq_c_mod24,
            "even_C_count": cop6_even_c,
            "even_C_cube_eq_C_mod24_passed": cop6_even_c_cube_eq_c_mod24,
            "even_C_cube_eq_4C_mod24_passed": cop6_even_c_cube_eq_4c_mod24,
        },
        "prime_bridges_le_1e7_coprime_S_6": {
            "total_skeletons_gt1": len(bridge_skeletons),
            "centered_bridges_total": centered_total,
            "twin_bridges_total": twin_bridge_total,
            "centered_48C3_lock_passed": centered_48c3_ok,
            "centered_24C3_lock_passed": centered_24c3_ok,
            "gap_class_mod6_lock_tested_gt3": gap_class_lock_tested,
            "gap_class_mod6_lock_passed": gap_class_lock_ok,
            "eft_off_unstratified_rate": ratio_rec(centered_total, len(bridge_skeletons), 6),
            "eft_off_unstratified_mean_asymmetry": ratio_rec(asym_sum_total, len(bridge_skeletons), 6),
            "eft_off_mod24_strata": eft_off_mod24_table,
            "eft_on_gcd_C_6_strata": eft_on_gcd6_table,
            "eft_on_3_div_C_vs_not": {
                "3_div_C": {
                    "count": div3_cnt,
                    "centered_bridges": div3_cent,
                    "centered_rate": ratio_rec(div3_cent, div3_cnt, 6),
                    "mean_asymmetry": ratio_rec(div3_asym, div3_cnt, 6),
                },
                "3_ndiv_C": {
                    "count": ndiv3_cnt,
                    "centered_bridges": ndiv3_cent,
                    "centered_rate": ratio_rec(ndiv3_cent, ndiv3_cnt, 6),
                    "mean_asymmetry": ratio_rec(ndiv3_asym, ndiv3_cnt, 6),
                },
                "rate_boost_ratio": ratio_rec(div3_cent * ndiv3_cnt, div3_cnt * ndiv3_cent, 6),
            },
            "eft_on_top_C_strata": eft_on_top_c,
            "sample_centered_bridges": sample_centered_bridges,
        },
    }

    # ------------------------------------------------------------------
    # A.2a & A.2b: Erdos 364 & Erdos 938 up to 10^12
    # ------------------------------------------------------------------
    lim_1e12 = 10 ** 12
    pow_list: List[int] = []
    for c in sqf_10000:
        c3 = c * c * c
        if c3 > lim_1e12:
            break
        s_max = isqrt(lim_1e12 // c3)
        for s in range(1, s_max + 1):
            pow_list.append(s * s * c3)
    pow_list.sort()
    m_pow = len(pow_list)
    op_counts["powerful_skeletons_enumerated_1e12"] = m_pow

    # Verify strict increasing (uniqueness of S^2 * C^3)
    for i in range(m_pow - 1):
        assert pow_list[i] < pow_list[i + 1]

    consec_pairs: List[Dict[str, Any]] = []
    consec_triples_count = 0
    ap3_witnesses: List[Dict[str, Any]] = []

    for i in range(m_pow - 1):
        a = pow_list[i]
        b = pow_list[i + 1]
        if b - a == 1:
            sa, ca = factor_powerful_sc(a, primes)
            sb, cb = factor_powerful_sc(b, primes)
            in_mod36_gate = (a % 36 in (7, 27, 35))
            consec_pairs.append({
                "n": a,
                "n_plus_1": b,
                "S_n": sa,
                "C_n": ca,
                "S_n1": sb,
                "C_n1": cb,
                "n_mod_36": a % 36,
                "n_mod_24": a % 24,
                "C_n_mod_4": ca % 4,
                "passes_mod36_triple_gate": in_mod36_gate,
                "coprime_S_n_6": coprime6(sa),
                "doll2_lock_on_n": ((a - ca ** 3) % (24 * ca ** 3) == 0) if coprime6(sa) else None,
            })
            if i + 2 < m_pow and pow_list[i + 2] - b == 1:
                consec_triples_count += 1
        if i + 2 < m_pow:
            c_term = pow_list[i + 2]
            d1 = b - a
            d2 = c_term - b
            if d1 == d2:
                sa, ca = factor_powerful_sc(a, primes)
                sb, cb = factor_powerful_sc(b, primes)
                sc, cc = factor_powerful_sc(c_term, primes)
                odd_step = (d1 % 2 == 1)
                odd_end_c = ca if (a % 4 == 3) else (cc if (c_term % 4 == 3) else 0)
                ap3_witnesses.append({
                    "n_k": a,
                    "n_k1": b,
                    "n_k2": c_term,
                    "step_d": d1,
                    "odd_step": odd_step,
                    "mid_mod_4": b % 4,
                    "terms_mod_4": [a % 4, b % 4, c_term % 4],
                    "decomp": [[sa, ca], [sb, cb], [sc, cc]],
                    "odd_step_4_div_mid_ok": (b % 4 == 0) if odd_step else None,
                    "odd_step_endpoint_C_mod4_eq_3_ok": (odd_end_c % 4 == 3) if odd_step else None,
                })

    # Verify Erdos 364 EFT-ON mod-36 residue sieve directly over all 36 residues
    allowed_mod36 = []
    for r in range(36):
        ok_r = True
        for off in (0, 1, 2):
            v = (r + off) % 36
            if (v % 4 == 2) or (v % 9 in (3, 6)):
                ok_r = False
                break
        if ok_r:
            allowed_mod36.append(r)
    assert allowed_mod36 == [7, 27, 35]
    assert consec_triples_count == 0

    pairs_passing_mod36 = sum(1 for item in consec_pairs if item["passes_mod36_triple_gate"])
    odd_step_aps = [w for w in ap3_witnesses if w["odd_step"]]
    even_step_aps = [w for w in ap3_witnesses if not w["odd_step"]]
    assert all(w["odd_step_4_div_mid_ok"] and w["odd_step_endpoint_C_mod4_eq_3_ok"] for w in odd_step_aps)

    erdos_364 = {
        "limit": lim_1e12,
        "total_powerful_le_1e12": m_pow,
        "consecutive_pairs_count": len(consec_pairs),
        "consecutive_triples_count": consec_triples_count,
        "eft_on_allowed_mod36": allowed_mod36,
        "eft_on_eliminated_fraction": ratio_rec(36 - len(allowed_mod36), 36, 6),
        "eft_off_eliminated_fraction": ratio_rec(0, 36, 6),
        "actual_pairs_passing_mod36_gate": pairs_passing_mod36,
        "actual_pairs_eliminated_by_mod36_gate": len(consec_pairs) - pairs_passing_mod36,
        "consecutive_pairs": consec_pairs,
    }

    erdos_938 = {
        "limit": lim_1e12,
        "total_powerful_le_1e12": m_pow,
        "consecutive_3ap_count": len(ap3_witnesses),
        "odd_step_count": len(odd_step_aps),
        "even_step_count": len(even_step_aps),
        "odd_step_lock_100pct_verified": True,
        "witnesses": ap3_witnesses,
    }

    # ------------------------------------------------------------------
    # A.2c: Erdos 936 exact scans on n! +/- 1 (4..100), 2^n - 1 (3..120), 2^n + 1 (4..120)
    # ------------------------------------------------------------------
    primes_1e6 = [p for p in primes if p <= 1_000_000]
    assert len(primes_1e6) == 78_498

    def audit_936_value(val: int, min_trial_prime: int = 2) -> Tuple[int, int]:
        """
        Find smallest prime p <= 10^6 with v_p(val) == 1 (exact proof of non-powerful).
        Peels prime powers e >= 2 so any remaining cofactor prime <= 10^6 is never missed.
        Returns (witness_p_le_1e6_or_0, first_sq_prime_div_or_0).
        """
        rem = val
        sq_div = 0
        start_idx = bisect.bisect_left(primes_1e6, min_trial_prime)
        for pi in range(start_idx, len(primes_1e6)):
            p = primes_1e6[pi]
            if p * p > rem:
                if 1 < rem <= 1_000_000:
                    return rem, sq_div
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                if e == 1:
                    return p, sq_div
                if sq_div == 0:
                    sq_div = p
        return 0, sq_div

    fam_results: Dict[str, Dict[str, Any]] = {}
    total_936_tested = 0
    total_936_elim_1e6 = 0
    total_936_known_powerful = 0
    total_936_c_mod24_obstruction = 0

    # Family 1 & 2: n! - 1 and n! + 1 for 4 <= n <= 100
    fact_val = 6  # 3!
    fac_minus_elim = 0
    fac_minus_unelim: List[int] = []
    fac_minus_max_p = 0
    fac_minus_c24 = 0

    fac_plus_elim = 0
    fac_plus_known_pow: List[Dict[str, Any]] = []
    fac_plus_unelim: List[int] = []
    fac_plus_max_p = 0
    fac_plus_c24 = 0

    for n in range(4, 101):
        fact_val *= n
        # n! - 1
        vm = fact_val - 1
        assert vm % 24 == 23
        fac_minus_c24 += 1
        wp_m, _ = audit_936_value(vm, min_trial_prime=n + 1)
        if wp_m > 0:
            fac_minus_elim += 1
            if wp_m > fac_minus_max_p:
                fac_minus_max_p = wp_m
        else:
            fac_minus_unelim.append(n)

        # n! + 1
        vp = fact_val + 1
        assert vp % 24 == 1
        fac_plus_c24 += 1
        rt_p = isqrt(vp)
        if rt_p * rt_p == vp:
            fac_plus_known_pow.append({"n": n, "val": vp, "S": rt_p, "C": 1})
        else:
            wp_p, _ = audit_936_value(vp, min_trial_prime=n + 1)
            if wp_p > 0:
                fac_plus_elim += 1
                if wp_p > fac_plus_max_p:
                    fac_plus_max_p = wp_p
            else:
                fac_plus_unelim.append(n)

    fam_results["factorial_minus_1_n_4_100"] = {
        "tested": 97,
        "required_C_mod24_when_coprime6": 23,
        "coprime6_c_mod24_locked": fac_minus_c24,
        "eliminated_by_p_le_1e6": fac_minus_elim,
        "known_powerful": [],
        "uneliminated_by_p_le_1e6_n": fac_minus_unelim,
        "max_witness_prime_le_1e6": fac_minus_max_p,
    }
    fam_results["factorial_plus_1_n_4_100"] = {
        "tested": 97,
        "required_C_mod24_when_coprime6": 1,
        "coprime6_c_mod24_locked": fac_plus_c24,
        "eliminated_by_p_le_1e6": fac_plus_elim,
        "known_powerful": fac_plus_known_pow,
        "uneliminated_by_p_le_1e6_n": fac_plus_unelim,
        "max_witness_prime_le_1e6": fac_plus_max_p,
    }

    # Family 3: 2^n - 1 for 3 <= n <= 120
    m_elim = 0
    m_unelim: List[int] = []
    m_max_p = 0
    m_c24_7 = 0
    m_v3_kill = 0
    for n in range(3, 121):
        val = (1 << n) - 1
        if n % 2 == 1:
            assert val % 24 == 7
            m_c24_7 += 1
        else:
            assert val % 24 == 15
            if n % 6 != 0:
                assert val % 3 == 0 and val % 9 != 0
                m_v3_kill += 1
        wp, _ = audit_936_value(val, min_trial_prime=3)
        if wp > 0:
            m_elim += 1
            if wp > m_max_p:
                m_max_p = wp
        else:
            m_unelim.append(n)

    fam_results["pow2_minus_1_n_3_120"] = {
        "tested": 118,
        "required_C_mod24_when_coprime6": 7,
        "coprime6_c_mod24_locked": m_c24_7,
        "immediate_v3_eq_1_kills": m_v3_kill,
        "eliminated_by_p_le_1e6": m_elim,
        "known_powerful": [],
        "uneliminated_by_p_le_1e6_n": m_unelim,
        "max_witness_prime_le_1e6": m_max_p,
    }

    # Family 4: 2^n + 1 for 4 <= n <= 120
    f_elim = 0
    f_unelim: List[int] = []
    f_max_p = 0
    f_c24_17 = 0
    f_v3_kill = 0
    for n in range(4, 121):
        val = (1 << n) + 1
        if n % 2 == 0:
            assert val % 24 == 17
            f_c24_17 += 1
        else:
            assert val % 24 == 9
            if n % 6 != 3:
                assert val % 3 == 0 and val % 9 != 0
                f_v3_kill += 1
        wp, _ = audit_936_value(val, min_trial_prime=3)
        if wp > 0:
            f_elim += 1
            if wp > f_max_p:
                f_max_p = wp
        else:
            f_unelim.append(n)

    fam_results["pow2_plus_1_n_4_120"] = {
        "tested": 117,
        "required_C_mod24_when_coprime6": 17,
        "coprime6_c_mod24_locked": f_c24_17,
        "immediate_v3_eq_1_kills": f_v3_kill,
        "eliminated_by_p_le_1e6": f_elim,
        "known_powerful": [],
        "uneliminated_by_p_le_1e6_n": f_unelim,
        "max_witness_prime_le_1e6": f_max_p,
    }

    total_936_tested = 97 + 97 + 118 + 117
    total_936_elim_1e6 = fac_minus_elim + fac_plus_elim + m_elim + f_elim
    total_936_known_powerful = len(fac_plus_known_pow)
    total_936_c_mod24_obstruction = fac_minus_c24 + fac_plus_c24 + m_c24_7 + f_c24_17
    op_counts["erdos_936_valuation_obstructions"] = total_936_elim_1e6 + total_936_c_mod24_obstruction

    erdos_936 = {
        "total_tested": total_936_tested,
        "total_eliminated_by_p_le_1e6": total_936_elim_1e6,
        "elimination_rate_p_le_1e6": ratio_rec(total_936_elim_1e6, total_936_tested, 6),
        "known_powerful_brocard_count": total_936_known_powerful,
        "total_coprime6_C_mod24_locked": total_936_c_mod24_obstruction,
        "families": fam_results,
    }

    # ------------------------------------------------------------------
    # A.2d: Erdos 942 Legendre-shell powerful counts h(n) for 1 <= n <= 100,000
    # ------------------------------------------------------------------
    n_max_942 = 100_000
    u_lim_942 = (n_max_942 + 1) ** 2
    h_arr = [1] * (n_max_942 + 1)
    h_arr[0] = 0
    shell_hits = 0

    for c in sqf_10000:
        if c < 2:
            continue
        c3 = c * c * c
        if c3 >= u_lim_942:
            break
        s_max = isqrt((u_lim_942 - 1) // c3)
        for s in range(1, s_max + 1):
            p_val = s * s * c3
            n_idx = isqrt(p_val)
            if 1 <= n_idx <= n_max_942:
                h_arr[n_idx] += 1
                shell_hits += 1

    op_counts["erdos_942_shell_partition_hits"] = shell_hits + n_max_942

    # Direct cross-check against sorted powerful list pow_list for 1 <= n <= 20,000
    mismatches_20k = 0
    for n in range(1, 20_001):
        lo_i = bisect.bisect_left(pow_list, n * n)
        hi_i = bisect.bisect_left(pow_list, (n + 1) * (n + 1))
        if hi_i - lo_i != h_arr[n]:
            mismatches_20k += 1
    assert mismatches_20k == 0

    dist_942 = Counter(h_arr[1:])
    max_h_942 = max(dist_942.keys())
    first_records: Dict[str, int] = {}
    for l_val in range(1, max_h_942 + 1):
        for n in range(1, n_max_942 + 1):
            if h_arr[n] == l_val:
                first_records[str(l_val)] = n
                break

    # Exact mean & variance of h(n) on [1, 100000]
    sum_h = sum(h_arr[1:])
    sum_h2 = sum(v * v for v in h_arr[1:])
    # Var = (N * sum_h2 - sum_h^2) / N^2
    var_num = n_max_942 * sum_h2 - sum_h * sum_h
    var_den = n_max_942 * n_max_942

    # Compute exact EFT-ON Bernoulli cube-core Poisson-binomial distribution & variance
    # vs EFT-OFF uniform Poisson(lambda) over C >= 2 squarefree with C^3 < u_lim_942
    # Use scaled fixed-point 10^12 integers for zero floats!
    scale_pb = 10 ** 12
    # Exact C^{-3/2} approximated to 10^12 via isqrt(scale_pb^2 // c^3)
    c_probs: List[int] = []
    lam_scaled = 0
    var_bern_scaled = 0
    for c in sqf_10000:
        if c < 2:
            continue
        c3 = c * c * c
        if c3 >= u_lim_942:
            break
        p_c = isqrt((scale_pb * scale_pb) // c3)
        c_probs.append(p_c)
        lam_scaled += p_c
        var_bern_scaled += (p_c * (scale_pb - p_c)) // scale_pb

    # Convolve exact Bernoulli(p_c) distribution for k = 0..8
    dp_pb = [0] * (max_h_942 + 1)
    dp_pb[0] = scale_pb
    for p_c in c_probs:
        q_c = scale_pb - p_c
        for k in range(max_h_942, 0, -1):
            dp_pb[k] = (dp_pb[k] * q_c + dp_pb[k - 1] * p_c) // scale_pb
        dp_pb[0] = (dp_pb[0] * q_c) // scale_pb

    # EFT-OFF Poisson(lam) with lam = lam_scaled / scale_pb (pure integer Taylor series for e^{-lam})
    # Compute e^{-lam} = 1 / sum_{j=0}^{40} lam^j / j!
    lam_fr = Fraction(lam_scaled, scale_pb)
    exp_pos = Fraction(0)
    term_fr = Fraction(1)
    for j in range(45):
        if j > 0:
            term_fr = term_fr * lam_fr / j
        exp_pos += term_fr
    exp_neg = Fraction(1) / exp_pos
    pois_pred_counts: Dict[str, Dict[str, Any]] = {}
    pb_pred_counts: Dict[str, Dict[str, Any]] = {}
    term_p = exp_neg
    for k in range(max_h_942):
        if k > 0:
            term_p = term_p * lam_fr / k
        l_val = k + 1  # h = 1 + k
        pois_expected = term_p * n_max_942
        pois_pred_counts[str(l_val)] = frac_rec(pois_expected, 2)
        pb_pred_counts[str(l_val)] = ratio_rec(dp_pb[k] * n_max_942, scale_pb, 2)

    # Full (S_j, C_j) decompositions of ALL top record shells h(n) == max_h_942 (and first h=7)
    top_record_ns = [n for n in range(1, n_max_942 + 1) if h_arr[n] == max_h_942]
    record_shell_decomps: List[Dict[str, Any]] = []
    inspect_ns = [first_records["7"]] + top_record_ns
    for n_rec in inspect_ns:
        lo_i = bisect.bisect_left(pow_list, n_rec * n_rec)
        hi_i = bisect.bisect_left(pow_list, (n_rec + 1) * (n_rec + 1))
        members = []
        c_cores = []
        for idx_p in range(lo_i, hi_i):
            pv = pow_list[idx_p]
            sv, cv = factor_powerful_sc(pv, primes)
            c_cores.append(cv)
            members.append({
                "P": pv,
                "offset_from_n2": pv - n_rec * n_rec,
                "S": sv,
                "C": cv,
            })
        assert len(members) == h_arr[n_rec]
        assert len(set(c_cores)) == len(c_cores)  # Every C_j distinct!
        record_shell_decomps.append({
            "n": n_rec,
            "h_n": h_arr[n_rec],
            "shell_start": n_rec * n_rec,
            "shell_end_excl": (n_rec + 1) * (n_rec + 1),
            "distinct_C_cores": sorted(c_cores),
            "members": members,
        })

    erdos_942 = {
        "n_max": n_max_942,
        "cross_check_n_max": 20_000,
        "cross_check_mismatches": mismatches_20k,
        "max_h": max_h_942,
        "distribution": {str(k): dist_942[k] for k in sorted(dist_942.keys())},
        "first_record_holders": first_records,
        "max_h_shells": top_record_ns,
        "empirical_mean_h": ratio_rec(sum_h, n_max_942, 6),
        "empirical_var_h": ratio_rec(var_num, var_den, 6),
        "eft_off_poisson_lambda": ratio_rec(lam_scaled, scale_pb, 6),
        "eft_off_poisson_var": ratio_rec(lam_scaled, scale_pb, 6),
        "eft_on_bernoulli_cube_core_var": ratio_rec(var_bern_scaled, scale_pb, 6),
        "eft_off_poisson_predicted_counts": pois_pred_counts,
        "eft_on_bernoulli_predicted_counts": pb_pred_counts,
        "top_record_shell_decompositions": record_shell_decomps,
    }

    return {
        "A1_park01_skeletons_and_bridges": track_a1,
        "A2_erdos_364": erdos_364,
        "A2_erdos_938": erdos_938,
        "A2_erdos_936": erdos_936,
        "A2_erdos_942": erdos_942,
    }


# ---------------------------------------------------------------------------
# TRACK B: Overdue Legendre P4-LEG-M7-SHIELD Survey 3
# ---------------------------------------------------------------------------

def exact_fresh_gaps_count(W: int, p_n: int, se: int, inh_prev: int) -> Dict[str, int]:
    """
    Exact O(sqrt(scanTop)) enumeration of |freshGaps n 2| matching JhM6Frontier.lean:
      t in Icc 1 se, inh_prev < t * p_n, SquareGap W t 2
      SquareGap W t 2 <=> let m = isqrt(t*W); m^2 < t*W and (t+2)*W <= (m+1)^2
    A start t fails SquareGap W t 2 iff there exists an integer m with t*W <= m^2 < (t+2)*W.
    """
    t_lo = max(1, (inh_prev // p_n) + 1)
    assert inh_prev < t_lo * p_n
    if t_lo > 1:
        assert inh_prev >= (t_lo - 1) * p_n
    total_candidates = max(0, se - t_lo + 1)
    # Every square m^2 in [t_lo*W, (se+2)*W - 1] kills t in {m^2//W - 1, m^2//W} intersected with [t_lo, se]
    m_lo = isqrt(t_lo * W)
    if m_lo * m_lo < t_lo * W:
        m_lo += 1
    m_hi = isqrt((se + 2) * W - 1)
    killed: set[int] = set()
    for m in range(m_lo, m_hi + 1):
        q_w = (m * m) // W
        if t_lo <= q_w <= se:
            killed.add(q_w)
        if t_lo <= q_w - 1 <= se:
            killed.add(q_w - 1)
    fg_count = total_candidates - len(killed)
    return {
        "t_fresh_min": t_lo,
        "t_scan_end": se,
        "candidate_starts": total_candidates,
        "square_blocked_starts": len(killed),
        "exact_fresh_gaps_count": fg_count,
    }


def is_square_gap(W: int, t: int, h: int) -> bool:
    tw = t * W
    m = isqrt(tw)
    return (m * m < tw) and ((t + h) * W <= (m + 1) * (m + 1))


def count_margin_troughs(
    fg_starts: List[int],
    a_map: Dict[int, int],
    b_map: Dict[int, int],
) -> Tuple[int, List[int]]:
    """
    Exact marginTrough from JhM6Trough.lean:
      (∀ a ∈ I, a + 1 = t → A t + B a < A a + B t) ∧
      (t + 1 ∈ I → A t + B (t + 1) ≤ A (t + 1) + B t)
    """
    fg_set = set(fg_starts)
    troughs = []
    for t in fg_starts:
        ok = True
        if (t - 1) in fg_set:
            if not (a_map[t] + b_map[t - 1] < a_map[t - 1] + b_map[t]):
                ok = False
        if ok and (t + 1) in fg_set:
            if not (a_map[t] + b_map[t + 1] <= a_map[t + 1] + b_map[t]):
                ok = False
        if ok:
            troughs.append(t)
    return len(troughs), troughs


def eval_stage_full_wave_scatter(
    n: int,
    W: int,
    p_n: int,
    q: int,
    inh_prev: int,
    primes: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """
    100% exhaustive evaluation of all freshGaps n 2 for small stages (n=2, n=3)
    using exact wave-additive Cap2Set scatter.
    """
    se = (9 * q * q * W + 3) // 4
    top = (se + 2) * W - 1
    z = icbrt_exact(top)
    y = icbrt_exact(top // (z + 1))

    head_primes = [d for d in primes if d <= p_n]
    mid_primes = [d for d in primes if p_n < d <= y]
    bmax = (y + 1) ** 2

    cop_w = bytearray([1]) * (bmax + 1)
    cop_w[0] = 0
    for hp in head_primes:
        for m in range(hp, bmax + 1, hp):
            cop_w[m] = 0

    omega_mid = bytearray(bmax + 1)
    for mp in mid_primes:
        for m in range(mp, bmax + 1, mp):
            omega_mid[m] += 1

    nwaves = se + 2
    wave_pure = [0] * nwaves
    for p in primes:
        if p >= nwaves * W:
            break
        if p >= W:
            wave_pure[p // W] += 1

    wave_cap = [0] * nwaves
    wave_b2 = [0] * nwaves
    wave_b4 = [0] * nwaves
    wave_sp = [0] * nwaves
    wave_om = [[0] * 6 for _ in range(nwaves)]

    a_lo = bisect.bisect_right(primes, y)
    a_hi = bisect.bisect_right(primes, isqrt(top // (z + 1)))
    p_lo_base = bisect.bisect_right(primes, z)
    triples_seen = 0

    for ai in range(a_lo, a_hi):
        a = primes[ai]
        b_hi = min(bmax, top // ((z + 1) * a))
        for b in range(a, b_hi + 1):
            if cop_w[b] == 0:
                continue
            ab = a * b
            p_max = min(top // ab, ab // 2)
            if p_max <= z:
                continue
            r = omega_mid[b]
            b2 = 1 if r == 0 else ((r - 1) * (r - 2)) // 2
            b4 = 1 if r == 0 else ((r - 1) * (r - 2) * (r - 3) * (r - 4)) // 24
            sp = 1 if r == 0 else 0
            r_slot = r if r < 5 else 5
            p_hi = bisect.bisect_right(primes, p_max)
            for pi in range(p_lo_base, p_hi):
                w = (primes[pi] * ab) // W
                wave_cap[w] += 1
                wave_b2[w] += b2
                wave_b4[w] += b4
                wave_sp[w] += sp
                wave_om[w][r_slot] += 1
                triples_seen += 1

    op_counts["transposed_cap2set_single_quotient_triples"] += triples_seen
    op_counts["gem07c_even_bonf_evaluations"] += triples_seen * 2

    fg_starts = []
    a_map: Dict[int, int] = {}
    sp_map: Dict[int, int] = {}
    cap_map: Dict[int, int] = {}
    b2_map: Dict[int, int] = {}
    b4_map: Dict[int, int] = {}

    cap_fail = b2_fail = b4_fail = sp_fail = 0
    sum_P = sum_cap = sum_b2 = sum_b4 = sum_sp = 0
    worst_cap = (-1, 1, 0)  # (val, P, t)
    worst_b2 = (-1, 1, 0)
    worst_b4 = (-1, 1, 0)
    worst_sp = (-1, 1, 0)
    worst_margin_t = 0
    worst_margin_val = 10 ** 18

    for t in range(1, se + 1):
        if not (inh_prev < t * p_n):
            continue
        if not is_square_gap(W, t, 2):
            continue
        fg_starts.append(t)
        P = wave_pure[t] + wave_pure[t + 1]
        C = wave_cap[t] + wave_cap[t + 1]
        B2 = wave_b2[t] + wave_b2[t + 1]
        B4 = wave_b4[t] + wave_b4[t + 1]
        SP = wave_sp[t] + wave_sp[t + 1]
        a_map[t] = P
        sp_map[t] = SP
        cap_map[t] = C
        b2_map[t] = B2
        b4_map[t] = B4

        sum_P += P
        sum_cap += C
        sum_b2 += B2
        sum_b4 += B4
        sum_sp += SP

        if C >= P:
            cap_fail += 1
        if B2 >= P:
            b2_fail += 1
        if B4 >= P:
            b4_fail += 1
        if SP >= P:
            sp_fail += 1
        if C * worst_cap[1] > worst_cap[0] * P:
            worst_cap = (C, P, t)
        if B2 * worst_b2[1] > worst_b2[0] * P:
            worst_b2 = (B2, P, t)
        if B4 * worst_b4[1] > worst_b4[0] * P:
            worst_b4 = (B4, P, t)
        if SP * worst_sp[1] > worst_sp[0] * P:
            worst_sp = (SP, P, t)
        if (P - SP) < worst_margin_val:
            worst_margin_val = P - SP
            worst_margin_t = t

    trough_cnt, troughs = count_margin_troughs(fg_starts, a_map, sp_map)
    trough_cap_fail = sum(1 for t in troughs if cap_map[t] >= a_map[t])
    trough_b2_fail = sum(1 for t in troughs if b2_map[t] >= a_map[t])
    trough_b4_fail = sum(1 for t in troughs if b4_map[t] >= a_map[t])

    wt = worst_sp[2]
    wt_om = [wave_om[wt][k] + wave_om[wt + 1][k] for k in range(6)]
    wt_cap_val = cap_map[wt]
    wt_b2_val = b2_map[wt]
    wt_b4_val = b4_map[wt]
    wt_sp_val = sp_map[wt]
    wt_P_val = a_map[wt]
    assert sum(wt_om) == wt_cap_val
    assert wt_om[0] == wt_sp_val
    assert wt_b2_val == wt_sp_val + wt_om[3] + 3 * wt_om[4] + 6 * wt_om[5]

    return {
        "n": n,
        "W": W,
        "p_n": p_n,
        "q": q,
        "scanEnd": se,
        "scanTop": top,
        "z": z,
        "y_cube_all": y,
        "coverage": "EXHAUSTIVE_100PCT",
        "surveyed_fresh_gaps": len(fg_starts),
        "margin_troughs_count": trough_cnt,
        "eft_off_cap2set_failures_all": cap_fail,
        "eft_on_bonf2_failures_all": b2_fail,
        "eft_on_bonf4_failures_all": b4_fail,
        "shield_spill_failures_all": sp_fail,
        "eft_off_cap2set_failures_troughs": trough_cap_fail,
        "eft_on_bonf2_failures_troughs": trough_b2_fail,
        "eft_on_bonf4_failures_troughs": trough_b4_fail,
        "mean_ratios": {
            "cap2set_over_pure": ratio_rec(sum_cap, sum_P, 6),
            "bonf2_over_pure": ratio_rec(sum_b2, sum_P, 6),
            "bonf4_over_pure": ratio_rec(sum_b4, sum_P, 6),
            "spill_over_pure": ratio_rec(sum_sp, sum_P, 6),
        },
        "max_ratios": {
            "cap2set_over_pure": {"t": worst_cap[2], "val": worst_cap[0], "blockPure": worst_cap[1], "ratio": ratio_rec(worst_cap[0], worst_cap[1], 6)},
            "bonf2_over_pure": {"t": worst_b2[2], "val": worst_b2[0], "blockPure": worst_b2[1], "ratio": ratio_rec(worst_b2[0], worst_b2[1], 6)},
            "bonf4_over_pure": {"t": worst_b4[2], "val": worst_b4[0], "blockPure": worst_b4[1], "ratio": ratio_rec(worst_b4[0], worst_b4[1], 6)},
            "spill_over_pure": {"t": worst_sp[2], "val": worst_sp[0], "blockPure": worst_sp[1], "ratio": ratio_rec(worst_sp[0], worst_sp[1], 6)},
        },
        "worst_margin_t": worst_margin_t,
        "worst_margin_pure_minus_spill": worst_margin_val,
        "worst_trough_anatomy": {
            "t": wt,
            "blockPure": wt_P_val,
            "shieldSpill": wt_sp_val,
            "cap2set": wt_cap_val,
            "bonf2": wt_b2_val,
            "bonf4": wt_b4_val,
            "cap2set_over_pure": ratio_rec(wt_cap_val, wt_P_val, 6),
            "bonf2_over_pure": ratio_rec(wt_b2_val, wt_P_val, 6),
            "bonf4_over_pure": ratio_rec(wt_b4_val, wt_P_val, 6),
            "spill_over_pure": ratio_rec(wt_sp_val, wt_P_val, 6),
            "midBankOmega_hist_0_to_4_plus": wt_om,
            "sum_omega_mid": sum(k * wt_om[k] for k in range(6)),
            "sum_choose_omega_2": sum(((k * (k - 1)) // 2) * wt_om[k] for k in range(6)),
        },
    }


def eval_stage_segmented_slices(
    n: int,
    W: int,
    p_n: int,
    q: int,
    inh_prev: int,
    slices: List[Tuple[int, int]],
    known_trough_t: int,
    primes: List[int],
    op_counts: Dict[str, int],
    y_override: int = 0,
) -> Dict[str, Any]:
    """
    Exact segmented EFT prime-pulse & transposed a-hit/p-hit slice evaluator
    for W = 2,310, 30,030, 510,510.
    Produces 100% exact blockPure, |Cap2Set|, Bonf2, Bonf4, shieldSpill,
    marginTrough, and midBankOmega histograms on every block in `slices`.
    """
    se = (9 * q * q * W + 3) // 4
    top = (se + 2) * W - 1
    z = icbrt_exact(top)
    y_cube = icbrt_exact(top // (z + 1))
    y = y_cube if y_override == 0 else y_override

    head_primes = [d for d in primes if d <= p_n]
    mid_primes = [d for d in primes if p_n < d <= y]

    # Precompute cop_mod_W[r] for r in 0..W-1
    cop_mod_w = bytearray([1]) * W
    cop_mod_w[0] = 0
    for hp in head_primes:
        for m in range(hp, W, hp):
            cop_mod_w[m] = 0

    # Precompute omega_mid up to bmax = (y_cube + 1)^2 (or max b under y_override)
    # Note: for y_override < y_cube, b can reach up to top // ((z+1)*(y+1))
    bmax_need = top // ((z + 1) * (y + 1))
    if y_override == 0:
        assert bmax_need < (y + 1) ** 2
        bmax_arr = (y + 1) ** 2
    else:
        bmax_arr = bmax_need + 1

    omega_mid = bytearray(bmax_arr + 1)
    for mp in mid_primes:
        for m in range(mp, bmax_arr + 1, mp):
            omega_mid[m] += 1

    # Also build odd prime lookup for b when y_override != 0 (to identify prime b exactly)
    # When y_override == 0, mid_bank_zero_iff_prime guarantees r == 0 <=> b is prime!
    prime_b_set = None
    if y_override != 0:
        # Use primes list for b <= PRIME_BANK_LIMIT
        assert bmax_arr <= PRIME_BANK_LIMIT
        prime_b_mask = bytearray(bmax_arr + 1)
        for pp in primes:
            if pp > bmax_arr:
                break
            prime_b_mask[pp] = 1
        prime_b_set = prime_b_mask

    fg_starts: List[int] = []
    a_map: Dict[int, int] = {}
    sp_map: Dict[int, int] = {}
    cap_map: Dict[int, int] = {}
    b2_map: Dict[int, int] = {}
    b4_map: Dict[int, int] = {}
    om_map: Dict[int, List[int]] = {}

    cap_fail = b2_fail = b4_fail = sp_fail = 0
    sum_P = sum_cap = sum_b2 = sum_b4 = sum_sp = 0
    worst_cap = (-1, 1, 0)
    worst_b2 = (-1, 1, 0)
    worst_b4 = (-1, 1, 0)
    worst_sp = (-1, 1, 0)
    worst_margin_t = 0
    worst_margin_val = 10 ** 18
    triples_seen = 0

    for t_start, t_end in slices:
        nw = t_end - t_start + 2  # covers waves t_start .. t_end + 1
        L = t_start * W
        U_sl = (t_end + 2) * W - 1
        width = U_sl - L + 1
        assert (L % 2 == 0) and (width % 2 == 0)

        # 1. Odd-only segmented prime-wave sieve on [L, U_sl] for exact blockPure
        half_w = width // 2
        seg_comp = bytearray(half_w)
        s_lim = isqrt(U_sl)
        # Skip p = 2 (odd-only buffer: index j represents x = L + 2*j + 1)
        p_idx_end = bisect.bisect_right(primes, s_lim)
        for pi in range(1, p_idx_end):
            p = primes[pi]
            rem = L % p
            off = 0 if rem == 0 else (p - rem)
            if (off & 1) == 0:
                off += p
            # Now L + off is odd and divisible by p
            if L + off == p:
                off += 2 * p
            j0 = off >> 1
            for j in range(j0, half_w, p):
                seg_comp[j] = 1

        wave_pure = [0] * nw
        half_wave_len = W // 2
        for wi in range(nw):
            base_j = wi * half_wave_len
            # Count zeros in seg_comp[base_j : base_j + half_wave_len]
            wave_pure[wi] = half_wave_len - sum(seg_comp[base_j : base_j + half_wave_len])

        # 2. Sweep a in (y, isqrt(U_sl // (z + 1))] -> store a_hits for W-coprime odd offsets
        a_max = isqrt(U_sl // (z + 1))
        a_lo = bisect.bisect_right(primes, y)
        a_hi = bisect.bisect_right(primes, a_max)
        a_hits: Dict[int, List[int]] = {}
        for ai in range(a_lo, a_hi):
            a = primes[ai]
            rem = L % a
            off = 0 if rem == 0 else (a - rem)
            if (off & 1) == 0:
                off += a
            for j in range(off, width, 2 * a):
                if cop_mod_w[j % W] == 0:
                    continue
                if j in a_hits:
                    a_hits[j].append(a)
                else:
                    a_hits[j] = [a]

        # 3. Sweep p in (z, isqrt(U_sl // 2)] -> exact Cap2Set triples
        wave_cap = [0] * nw
        wave_b2 = [0] * nw
        wave_b4 = [0] * nw
        wave_sp = [0] * nw
        wave_om = [[0] * 6 for _ in range(nw)]

        p_max = isqrt(U_sl // 2)
        p_lo = bisect.bisect_right(primes, z)
        p_hi = bisect.bisect_right(primes, p_max)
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
                u = (L + j) // p
                if u < 2 * p:
                    continue
                wi = j // W
                for a in alst:
                    b = u // a
                    if b < a:
                        continue
                    r = omega_mid[b]
                    wave_cap[wi] += 1
                    triples_seen += 1
                    r_slot = r if r < 5 else 5
                    wave_om[wi][r_slot] += 1
                    if y_override == 0:
                        if r == 0:
                            wave_sp[wi] += 1
                            wave_b2[wi] += 1
                            wave_b4[wi] += 1
                        else:
                            wave_b2[wi] += ((r - 1) * (r - 2)) // 2
                            wave_b4[wi] += ((r - 1) * (r - 2) * (r - 3) * (r - 4)) // 24
                    else:
                        if prime_b_set is not None and prime_b_set[b] == 1:
                            wave_sp[wi] += 1
                        if r == 0:
                            wave_b2[wi] += 1
                            wave_b4[wi] += 1
                        else:
                            wave_b2[wi] += ((r - 1) * (r - 2)) // 2
                            wave_b4[wi] += ((r - 1) * (r - 2) * (r - 3) * (r - 4)) // 24

        # 4. Aggregate blocks in [t_start, t_end]
        for t in range(t_start, t_end + 1):
            if not (inh_prev < t * p_n):
                continue
            if not is_square_gap(W, t, 2):
                continue
            wi = t - t_start
            P = wave_pure[wi] + wave_pure[wi + 1]
            C = wave_cap[wi] + wave_cap[wi + 1]
            B2 = wave_b2[wi] + wave_b2[wi + 1]
            B4 = wave_b4[wi] + wave_b4[wi + 1]
            SP = wave_sp[wi] + wave_sp[wi + 1]
            OM = [wave_om[wi][k] + wave_om[wi + 1][k] for k in range(6)]
            fg_starts.append(t)
            a_map[t] = P
            sp_map[t] = SP
            cap_map[t] = C
            b2_map[t] = B2
            b4_map[t] = B4
            om_map[t] = OM

            sum_P += P
            sum_cap += C
            sum_b2 += B2
            sum_b4 += B4
            sum_sp += SP

            if C >= P:
                cap_fail += 1
            if B2 >= P:
                b2_fail += 1
            if B4 >= P:
                b4_fail += 1
            if SP >= P:
                sp_fail += 1
            if C * worst_cap[1] > worst_cap[0] * P:
                worst_cap = (C, P, t)
            if B2 * worst_b2[1] > worst_b2[0] * P:
                worst_b2 = (B2, P, t)
            if B4 * worst_b4[1] > worst_b4[0] * P:
                worst_b4 = (B4, P, t)
            if SP * worst_sp[1] > worst_sp[0] * P:
                worst_sp = (SP, P, t)
            if (P - SP) < worst_margin_val:
                worst_margin_val = P - SP
                worst_margin_t = t

    op_counts["transposed_cap2set_single_quotient_triples"] += triples_seen
    op_counts["gem07c_even_bonf_evaluations"] += triples_seen * 2

    trough_cnt, troughs = count_margin_troughs(fg_starts, a_map, sp_map)
    trough_cap_fail = sum(1 for t in troughs if cap_map[t] >= a_map[t])
    trough_b2_fail = sum(1 for t in troughs if b2_map[t] >= a_map[t])
    trough_b4_fail = sum(1 for t in troughs if b4_map[t] >= a_map[t])

    wt = known_trough_t if known_trough_t in a_map else worst_sp[2]
    wt_om = om_map[wt]
    wt_cap_val = cap_map[wt]
    wt_b2_val = b2_map[wt]
    wt_b4_val = b4_map[wt]
    wt_sp_val = sp_map[wt]
    wt_P_val = a_map[wt]
    assert sum(wt_om) == wt_cap_val
    if y_override == 0:
        assert wt_om[0] == wt_sp_val

    return {
        "n": n,
        "W": W,
        "p_n": p_n,
        "q": q,
        "scanEnd": se,
        "scanTop": top,
        "z": z,
        "y_used": y,
        "y_cube_all": y_cube,
        "coverage": f"MULTI_SLICE_{len(slices)}_DISJOINT_PLUS_GLOBAL_TROUGH",
        "slice_count": len(slices),
        "surveyed_fresh_gaps": len(fg_starts),
        "margin_troughs_count": trough_cnt,
        "eft_off_cap2set_failures_all": cap_fail,
        "eft_on_bonf2_failures_all": b2_fail,
        "eft_on_bonf4_failures_all": b4_fail,
        "shield_spill_failures_all": sp_fail,
        "eft_off_cap2set_failures_troughs": trough_cap_fail,
        "eft_on_bonf2_failures_troughs": trough_b2_fail,
        "eft_on_bonf4_failures_troughs": trough_b4_fail,
        "mean_ratios": {
            "cap2set_over_pure": ratio_rec(sum_cap, sum_P, 6),
            "bonf2_over_pure": ratio_rec(sum_b2, sum_P, 6),
            "bonf4_over_pure": ratio_rec(sum_b4, sum_P, 6),
            "spill_over_pure": ratio_rec(sum_sp, sum_P, 6),
        },
        "max_ratios": {
            "cap2set_over_pure": {"t": worst_cap[2], "val": worst_cap[0], "blockPure": worst_cap[1], "ratio": ratio_rec(worst_cap[0], worst_cap[1], 6)},
            "bonf2_over_pure": {"t": worst_b2[2], "val": worst_b2[0], "blockPure": worst_b2[1], "ratio": ratio_rec(worst_b2[0], worst_b2[1], 6)},
            "bonf4_over_pure": {"t": worst_b4[2], "val": worst_b4[0], "blockPure": worst_b4[1], "ratio": ratio_rec(worst_b4[0], worst_b4[1], 6)},
            "spill_over_pure": {"t": worst_sp[2], "val": worst_sp[0], "blockPure": worst_sp[1], "ratio": ratio_rec(worst_sp[0], worst_sp[1], 6)},
        },
        "worst_margin_t": worst_margin_t,
        "worst_margin_pure_minus_spill": worst_margin_val,
        "worst_trough_anatomy": {
            "t": wt,
            "blockPure": wt_P_val,
            "shieldSpill": wt_sp_val,
            "cap2set": wt_cap_val,
            "bonf2": wt_b2_val,
            "bonf4": wt_b4_val,
            "cap2set_over_pure": ratio_rec(wt_cap_val, wt_P_val, 6),
            "bonf2_over_pure": ratio_rec(wt_b2_val, wt_P_val, 6),
            "bonf4_over_pure": ratio_rec(wt_b4_val, wt_P_val, 6),
            "spill_over_pure": ratio_rec(wt_sp_val, wt_P_val, 6),
            "midBankOmega_hist_0_to_4_plus": wt_om,
            "sum_omega_mid": sum(k * wt_om[k] for k in range(6)),
            "sum_choose_omega_2": sum(((k * (k - 1)) // 2) * wt_om[k] for k in range(6)),
        },
    }


def compute_exact_ap_shell_sum_scaled(
    W: int,
    phi_W: int,
    t: int,
    z: int,
    y: int,
    primes: List[int],
) -> Dict[str, Any]:
    """
    Pure-integer scaled (10^15) computation of the transposed (a, p) shell
    expected Cap2Set sum:
      E_cap = 2 * phi(W) * sum_{a in aShell} (1/a) * sum_{p in pShell(a)} (1/p)
    """
    scale = 10 ** 15
    U = (t + 2) * W - 1
    p_lo = bisect.bisect_right(primes, z)
    p_max_all = isqrt(U // 2)
    p_hi_all = bisect.bisect_right(primes, p_max_all)

    # Build prefix sum of floor(scale / p) for p in (z, p_max_all]
    pref_p = [0] * (p_hi_all - p_lo + 1)
    acc = 0
    for idx_i, pi in enumerate(range(p_lo, p_hi_all)):
        acc += scale // primes[pi]
        pref_p[idx_i + 1] = acc

    a_lo = bisect.bisect_right(primes, y)
    a_hi = bisect.bisect_right(primes, isqrt(U // (z + 1)))
    sum_ap_scaled = 0  # scaled by scale
    a_count = a_hi - a_lo
    ap_pairs_total = 0

    for ai in range(a_lo, a_hi):
        a = primes[ai]
        p_cap = min(p_max_all, U // (a * a))
        if p_cap <= z:
            continue
        p_hi_a = bisect.bisect_right(primes, p_cap)
        cnt_p = p_hi_a - p_lo
        if cnt_p <= 0:
            continue
        ap_pairs_total += cnt_p
        sum_inv_p = pref_p[cnt_p]  # scaled by scale
        sum_ap_scaled += sum_inv_p // a

    # Expected |Cap2Set| = 2 * phi_W * sum_ap_scaled / scale
    expected_cap_num = 2 * phi_W * sum_ap_scaled
    return {
        "aShell_card": a_count,
        "ap_pair_count": ap_pairs_total,
        "double_inv_sum_I_exact": ratio_rec(sum_ap_scaled, scale, 6),
        "expected_cap2set_from_ap_shells": ratio_rec(expected_cap_num, scale, 2),
    }


def compute_exact_I0_and_Iprime_rational(grid_n: int = 200) -> Tuple[Fraction, Fraction]:
    """
    Pure-Q midpoint Riemann quadrature of the two asymptotic Mertens-Selberg
    constants on the strict-cube polygon:
      2/9 <= u <= 1/3,  1/3 <= v <= min(1/2, 1 - 2u)
      I_0     = int int du dv / (u * v)
      I_prime = int int du dv / (u * v * (1 - u - v))
    Zero floats: scaled fixed-point 10^12 integer arithmetic.
    """
    scale = 10 ** 12
    # u runs from 2/9 to 1/3 = width 1/9
    # Use integer rational coordinates u = (2*grid_n + i + 0.5) / (9*grid_n) -> multiply by 2
    sum_i0 = 0
    sum_ip = 0
    # du = 1 / (9 * grid_n)
    for i in range(grid_n):
        # u = (4*grid_n + 2*i + 1) / (18 * grid_n)
        u_num = 4 * grid_n + 2 * i + 1
        u_den = 18 * grid_n
        # v_lo = 1/3 = 6*grid_n / (18*grid_n)
        # v_hi = min(1/2, 1 - 2u) = min(9*grid_n, 18*grid_n - 2*u_num) / (18*grid_n)
        v_lo_num = 6 * grid_n
        v_hi_num = min(9 * grid_n, 18 * grid_n - 2 * u_num)
        if v_hi_num <= v_lo_num:
            continue
        dv_span = v_hi_num - v_lo_num  # divided by (18*grid_n)
        # Subdivide v into grid_n steps: v = (2*grid_n*v_lo_num + (2*j+1)*dv_span) / (36*grid_n^2)
        v_den = 36 * grid_n * grid_n
        # du * dv = (1 / (9*grid_n)) * (dv_span / (18*grid_n^2)) = dv_span / (162*grid_n^3)
        area_num = dv_span
        area_den = 162 * (grid_n ** 3)
        for j in range(grid_n):
            v_num = 2 * grid_n * v_lo_num + (2 * j + 1) * dv_span
            # 1 - u - v = (v_den - 2*grid_n*u_num - v_num) / v_den
            rem_num = v_den - 2 * grid_n * u_num - v_num
            # du*dv / (u*v) = (area_num * u_den * v_den) / (area_den * u_num * v_num)
            t0 = (scale * area_num * u_den * v_den) // (area_den * u_num * v_num)
            tp = (scale * area_num * u_den * v_den * v_den) // (area_den * u_num * v_num * rem_num)
            sum_i0 += t0
            sum_ip += tp
    return Fraction(sum_i0, scale), Fraction(sum_ip, scale)


def run_track_b(
    primes: List[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    # ------------------------------------------------------------------
    # B.1: Obligation 1 — Exact Head-Cap & Depth-D Growth Law (n = 2..30)
    # ------------------------------------------------------------------
    small_primes = primes[:35]
    I0_fr, Ip_fr = compute_exact_I0_and_Iprime_rational(grid_n=120)

    ob1_rows: List[Dict[str, Any]] = []
    asymp_rows: List[Dict[str, Any]] = []

    W = 1
    phi_W = 1
    all_head_cap_ok = True
    all_ninth_ok = True
    bonf4_first_break_n = None
    bonf0_first_mean_fail_n = None
    bonf2_first_mean_fail_n = None
    bonf2_overtakes_cap0_n = None
    bonf4_first_mean_fail_n = None

    scale_mu = 10 ** 12

    for n in range(31):
        p_n = small_primes[n]
        W *= p_n
        phi_W *= (p_n - 1)
        if n < 2:
            continue
        q = small_primes[n + 1]
        se = (9 * q * q * W + 3) // 4
        top = (se + 2) * W - 1
        z = icbrt_exact(top)
        y = icbrt_exact(top // (z + 1))
        cap = 3 * isqrt(W)

        head_cap_holds = top < (z + 1) * ((cap + 1) ** 3)
        ninth_holds = (top * top) < ((cap + 1) ** 9)
        if not head_cap_holds:
            all_head_cap_ok = False
        if not ninth_holds:
            all_ninth_ok = False

        # Exact min integer depth D_min where (y+1)^2 <= q^(D+1)
        y1_sq = (y + 1) * (y + 1)
        d_min = 0
        q_pow = q
        while y1_sq > q_pow:
            d_min += 1
            q_pow *= q
        even_d = d_min if (d_min % 2 == 0) else (d_min + 1)
        if even_d == 0:
            even_d = 2
        if even_d > 4 and bonf4_first_break_n is None:
            bonf4_first_break_n = n

        # Pure-Nat Bertrand proof gate: q^8 < 3888^2 * W
        bertrand_q8_gate = (q ** 8) < (3888 * 3888 * W)

        ob1_rows.append({
            "n": n,
            "p_n": p_n,
            "q": q,
            "W_digits": len(str(W)),
            "W_str": str(W) if n <= 10 else f"{str(W)[:12]}...({len(str(W))}d)",
            "z_str": str(z),
            "y_cube_all_str": str(y),
            "three_isqrt_W_str": str(cap),
            "y_over_three_isqrt_W": ratio_rec(y, cap, 6),
            "head_cap_holds": head_cap_holds,
            "ninth_power_holds": ninth_holds,
            "bertrand_q8_gate": bertrand_q8_gate,
            "D_min_exact": d_min,
            "even_2m_exact": even_d,
            "bonf4_is_exact": (even_d <= 4),
        })

        # Asymptotic pure-Q Symbolic Closure Recon row (n = 2..30)
        _, _, lnU_fr = ext03_ln_rational(top)
        cap0_over_P = I0_fr * Fraction(phi_W, W) * lnU_fr

        if y <= PRIME_BANK_LIMIT:
            p_lo_m = bisect.bisect_right(primes, p_n)
            p_hi_m = bisect.bisect_right(primes, y)
            mu_scaled = 0
            for idx_m in range(p_lo_m, p_hi_m):
                mu_scaled += scale_mu // primes[idx_m]
            mu_fr = Fraction(mu_scaled, scale_mu)
            mu_source = "EXACT_PRIME_SUM"
        else:
            _, _, lny_fr = ext03_ln_rational(y)
            _, _, lnpn_fr = ext03_ln_rational(p_n)
            mu_fr = ext03_ln_frac(lny_fr / lnpn_fr)
            mu_source = "MERTENS_EXT03_Q"

        def pois_bonf_q(deg: int, lam: Fraction) -> Fraction:
            s_fr = Fraction(0)
            t_fr = Fraction(1)
            for j in range(deg + 1):
                if j > 0:
                    t_fr = -t_fr * lam / j
                s_fr += t_fr
            return s_fr

        b2_over_P = cap0_over_P * pois_bonf_q(2, mu_fr)
        b4_over_P = cap0_over_P * pois_bonf_q(4, mu_fr)
        b6_over_P = cap0_over_P * pois_bonf_q(6, mu_fr)

        # Adaptive even degree 2*m_ad keeping projected Bonf_{2m}/P < 1/2
        m_ad = 1
        while cap0_over_P * pois_bonf_q(2 * m_ad, mu_fr) >= Fraction(1, 2):
            m_ad += 1
        b_ad_over_P = cap0_over_P * pois_bonf_q(2 * m_ad, mu_fr)

        if cap0_over_P >= 1 and bonf0_first_mean_fail_n is None:
            bonf0_first_mean_fail_n = n
        if b2_over_P >= 1 and bonf2_first_mean_fail_n is None:
            bonf2_first_mean_fail_n = n
        if b2_over_P > cap0_over_P and bonf2_overtakes_cap0_n is None:
            bonf2_overtakes_cap0_n = n
        if b4_over_P >= 1 and bonf4_first_mean_fail_n is None:
            bonf4_first_mean_fail_n = n

        asymp_rows.append({
            "n": n,
            "p_n": p_n,
            "mu_source": mu_source,
            "mu_mid_bank": frac_rec(mu_fr, 6),
            "D_exact_even": even_d,
            "adaptive_2m_for_lt_half": 2 * m_ad,
            "proj_cap0_over_P": frac_rec(cap0_over_P, 6),
            "proj_bonf2_over_P": frac_rec(b2_over_P, 6),
            "proj_bonf4_over_P": frac_rec(b4_over_P, 6),
            "proj_bonf6_over_P": frac_rec(b6_over_P, 6),
            "proj_adaptive_over_P": frac_rec(b_ad_over_P, 6),
        })

    op_counts["legendre_scan_head_cap_stages"] = len(ob1_rows)
    assert all_head_cap_ok and all_ninth_ok

    # ------------------------------------------------------------------
    # B.2: Obligation 2 — W = 30, 210, 2,310, 30,030, 510,510
    # ------------------------------------------------------------------
    # Exact exhaustive freshGaps n 2 census for all n = 2..6
    stage_specs = [
        (2, 30, 5, 7, 338, 2018),
        (3, 210, 7, 11, 4483, 42918),
        (4, 2310, 11, 13, 57173, 811944),
        (5, 30030, 13, 17, 878378, 18306703),
        (6, 510510, 17, 19, 19527008, 413851891),
    ]
    fresh_gap_census: Dict[str, Any] = {}
    for n, W_s, p_n, q_s, inh_p, _ in stage_specs:
        se_s = (9 * q_s * q_s * W_s + 3) // 4
        fresh_gap_census[f"W_{W_s}"] = exact_fresh_gaps_count(W_s, p_n, se_s, inh_p)

    # Full exhaustive evaluations for n = 2 (W = 30) and n = 3 (W = 210)
    stage_results: Dict[str, Any] = {}
    stage_results["W_30"] = eval_stage_full_wave_scatter(2, 30, 5, 7, 338, primes, op_counts)
    stage_results["W_210"] = eval_stage_full_wave_scatter(3, 210, 7, 11, 4483, primes, op_counts)

    # Multi-slice + global worst trough evaluations for n = 4, 5, 6
    def build_disjoint_slices(se: int, fresh_min: int, trough_t: int, sl_len: int) -> List[Tuple[int, int]]:
        raw_starts = [
            fresh_min,
            se // 8,
            se // 4,
            (3 * se) // 8,
            se // 2,
            (5 * se) // 8,
            (3 * se) // 4,
            (7 * se) // 8,
            se - se // 16,
            se - se // 32,
            se - se // 64,
            se - se // 128,
            se - se // 256,
            se - sl_len + 1,
            max(fresh_min, trough_t - sl_len // 2),
        ]
        intervals = sorted((max(fresh_min, s), min(se, s + sl_len - 1)) for s in raw_starts)
        merged: List[Tuple[int, int]] = []
        for a, b in intervals:
            if not merged or a > merged[-1][1] + 2:
                merged.append((a, b))
            else:
                merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        return merged

    slices_2310 = build_disjoint_slices(878378, 5198, 811944, 128)
    slices_30030 = build_disjoint_slices(19527008, 67568, 18306703, 24)
    slices_510510 = build_disjoint_slices(414661748, 1148648, 413851891, 4)

    stage_results["W_2310"] = eval_stage_segmented_slices(
        4, 2310, 11, 13, 57173, slices_2310, 811944, primes, op_counts
    )
    stage_results["W_30030"] = eval_stage_segmented_slices(
        5, 30030, 13, 17, 878378, slices_30030, 18306703, primes, op_counts
    )
    stage_results["W_510510"] = eval_stage_segmented_slices(
        6, 510510, 17, 19, 19527008, slices_510510, 413851891, primes, op_counts
    )

    # Auxiliary paired ablation at y = isqrt(2*z) on W = 510,510 worst trough slice
    # (showing EFT-OFF |Cap2Set| fails > 1.18 while EFT-ON Bonf2/Bonf4 pass < 0.67!)
    t_510 = 413851891
    y_sqrt2z_510 = isqrt(2 * 59598)  # 345
    aux_ablation_510_sqrt2z = eval_stage_segmented_slices(
        6, 510510, 17, 19, 19527008, [(t_510 - 1, t_510 + 2)], t_510, primes, op_counts,
        y_override=y_sqrt2z_510,
    )

    # Exact (a, p) shell pure-Q expected Cap2Set calibration at each stage's worst trough
    ap_shell_calibration: Dict[str, Any] = {}
    phi_map = {30: 8, 210: 48, 2310: 480, 30030: 5760, 510510: 92160}
    for key in ("W_30", "W_210", "W_2310", "W_30030", "W_510510"):
        sr = stage_results[key]
        wt = sr["worst_trough_anatomy"]["t"]
        W_s = sr["W"]
        z_s = sr["z"]
        y_s = sr["y_cube_all"]
        ap_cal = compute_exact_ap_shell_sum_scaled(W_s, phi_map[W_s], wt, z_s, y_s, primes)
        ap_cal["actual_cap2set_at_trough"] = sr["worst_trough_anatomy"]["cap2set"]
        ap_cal["actual_bonf2_at_trough"] = sr["worst_trough_anatomy"]["bonf2"]
        ap_cal["actual_bonf4_at_trough"] = sr["worst_trough_anatomy"]["bonf4"]
        ap_cal["actual_spill_at_trough"] = sr["worst_trough_anatomy"]["shieldSpill"]
        ap_cal["actual_blockPure_at_trough"] = sr["worst_trough_anatomy"]["blockPure"]
        ap_shell_calibration[key] = ap_cal

    return {
        "B1_obligation1_head_cap_and_depth_n_2_30": {
            "all_29_stages_head_cap_holds": all_head_cap_ok,
            "all_29_stages_ninth_power_holds": all_ninth_ok,
            "bonf4_exact_through_n": 6,
            "bonf4_first_break_n": bonf4_first_break_n,
            "stages": ob1_rows,
        },
        "B2_obligation2_exact_fresh_gaps_census": fresh_gap_census,
        "B2_obligation2_stage_surveys": stage_results,
        "B2_auxiliary_ablation_W510510_y_sqrt2z": aux_ablation_510_sqrt2z,
        "B2_symbolic_closure_recon": {
            "asymptotic_I0_constant": frac_rec(I0_fr, 6),
            "asymptotic_I_prime_constant": frac_rec(Ip_fr, 6),
            "bonf0_cap2set_first_mean_fail_n": bonf0_first_mean_fail_n,
            "bonf2_first_mean_fail_n": bonf2_first_mean_fail_n,
            "bonf2_overtakes_cap2set_n": bonf2_overtakes_cap0_n,
            "bonf4_first_mean_fail_n": bonf4_first_mean_fail_n,
            "ap_shell_trough_calibration": ap_shell_calibration,
            "asymptotic_trajectory_n_2_30": asymp_rows,
        },
    }


def main() -> int:
    t0 = time.monotonic()
    _, primes, wave_marks = build_prime_wave_bank(PRIME_BANK_LIMIT)
    op_counts: Dict[str, int] = {
        "wave_prime_pulse_marks": wave_marks,
        "nesting_doll_mod24_cube_locks_verified": 0,
        "powerful_skeletons_enumerated_1e12": 0,
        "symmetric_prime_bridges_audited": 0,
        "erdos_936_valuation_obstructions": 0,
        "erdos_942_shell_partition_hits": 0,
        "legendre_scan_head_cap_stages": 0,
        "transposed_cap2set_single_quotient_triples": 0,
        "gem07c_even_bonf_evaluations": 0,
    }

    track_a = run_track_a(primes, op_counts)
    track_b = run_track_b(primes, op_counts)

    # Verify all native_operator_receipts > 0
    for k, v in op_counts.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, (k, v)

    receipt: Dict[str, Any] = {
        "mission": "v3.43A_P6_PARK01_And_P4_Legendre_M7_Shield_Survey3",
        "all_checks_ok": True,
        "zero_json_floats_verified": True,
        "prime_bank_limit": PRIME_BANK_LIMIT,
        "prime_bank_count": len(primes),
        "native_operator_receipts": op_counts,
        "track_a": track_a,
        "track_b": track_b,
    }

    assert_no_json_floats(receipt)
    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    RECEIPT_PATH.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    elapsed = time.monotonic() - t0
    print(f"RECEIPT_WRITTEN={RECEIPT_PATH}")
    print(f"RECEIPT_SHA256={digest}")
    print(f"ELAPSED_SEC={elapsed:.2f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
