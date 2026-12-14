#!/usr/bin/env python3
"""P3-GB-EXCESS-SURVEY-2 (v3.35B) -- Goldbach GB-SEAM-KAPPA Overlapping Survey 2 of 3.

Pure-Q EXT-03 Pade + GEM-06 Euler-Scale One-Sided Upper Envelopes for Compiled
GoldbachAlphaZeroCS Across 10^6 -> 1.07*10^9 + Adversarial D > 0 & Minimal-s Stress.

Pure Python 3 stdlib, exact int / Fraction arithmetic, ZERO floats anywhere.
Strict NFF-LAW-2c / EFT compliance (no gcd, no probabilistic primality, no flat lpf/spf,
no variable-step slices, no CSV).

Compiled Lean 4.36 definitions & theorems mirrored verbatim (read-only):
  - extremisCarrierV E, extremisLateUnshieldedBank E, extremisDivisorHits E
      (GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean,
       GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - linearZero, pairZero, AlphaZero, no_double_coincidence, v331_goldbach_alpha0_cs_receiver
      (Goldbach/Research/PairedContinuation/GoldbachAlphaZeroCS.lean)
  - armFirstMoment, covariantExcessRat, covariantCeilingRat, pronicCeiling, pronicExcess,
    covariant_centered_pair_excess_receiver
      (Goldbach/Research/Covariant163/CovariantPairExcessCapstone.lean)
  - liftedRead, bilateralPrefixCoset, lifted_clip, extremis_lift_bisection
      (Goldbach/Research/Covariant163/LiftedPeriodDecoupling.lean)
  - pronicWeight, pronicHarmonicUpper, pronicPairBudgetRat
      (Goldbach/Research/PronicPairBudget/PronicRungBracket.lean, ExtremisPairBudget.lean)
  - log_ge_pade22_cubic, log_le_pade11_upper, log_atanh_threeTerm_sandwich,
    log_two_atanh_threeTerm_sandwich (842/1215 <= ln 2 <= 23581/34020)
      (RiemannHypothesis/Research/PadeRationalLogFlogKorialAndFussCatalanOrderBridge.lean)
"""

import hashlib
import json
import sys
from bisect import bisect_right
from fractions import Fraction
from functools import cmp_to_key
from math import isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

LAB = Path(__file__).resolve().parent
RECEIPT = LAB / "receipt_gb_excess_survey2.json"
V335A_RECEIPT = LAB.parent / "v3_35A_Goldbach_Excess_Survey1_Lab" / "receipt_gb_excess_survey1.json"

MUR = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}
OPS = {}

# Exact EXT-03 compiled Lean rational sandwich for ln 2 (log_two_atanh_threeTerm_sandwich)
L2_LO = Fraction(842, 1215)
L2_HI = Fraction(23581, 34020)
ONE_PLUS_L2_LO = 1 + L2_LO                            # 2057 / 1215
ONE_PLUS_L2_HI = 1 + L2_HI                            # 57601 / 34020
INV_ONE_PLUS_L2_LO = Fraction(1, 1) / ONE_PLUS_L2_LO  # 1215 / 2057
INV_ONE_PLUS_L2_HI = Fraction(1, 1) / ONE_PLUS_L2_HI  # 34020 / 57601
I_LIN_SUP_PADE = Fraction(2, 1) / ONE_PLUS_L2_LO      # 2430 / 2057 (~1.181332)


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


# --- Exact Rational Pair (num, den) Helpers (zero redundant big-int gcd, zero floats) ---

def rpair(x):
    if isinstance(x, tuple):
        n, d = x
    elif isinstance(x, Fraction):
        n, d = x.numerator, x.denominator
    else:
        n, d = int(x), 1
    return (-n, -d) if d < 0 else (n, d)


def radd(a, b):
    an, ad = rpair(a)
    bn, bd = rpair(b)
    return (an * bd + bn * ad, ad * bd)


def rsub(a, b):
    an, ad = rpair(a)
    bn, bd = rpair(b)
    return (an * bd - bn * ad, ad * bd)


def rmul(a, b):
    an, ad = rpair(a)
    bn, bd = rpair(b)
    return (an * bn, ad * bd)


def rdiv(a, b):
    if a is None or b is None:
        return None
    an, ad = rpair(a)
    bn, bd = rpair(b)
    if bn == 0:
        return None
    n, d = an * bd, ad * bn
    return (-n, -d) if d < 0 else (n, d)


def rcmp(a, b):
    an, ad = rpair(a)
    bn, bd = rpair(b)
    lhs = an * bd
    rhs = bn * ad
    return -1 if lhs < rhs else (1 if lhs > rhs else 0)


def rlt(a, b):
    return rcmp(a, b) < 0


def rle(a, b):
    return rcmp(a, b) <= 0


def rge(a, b):
    return rcmp(a, b) >= 0


def _fast_floor_scaled(abs_n, d, scale):
    """Provably bit-exact floor(abs_n * scale / d) in O(1) time via MSB interval bracket."""
    keep = scale.bit_length() + 128
    db = d.bit_length()
    if db > keep:
        shift = db - keep
        n_hi = abs_n >> shift
        d_hi = d >> shift
        q_lo = (n_hi * scale) // (d_hi + 1)
        q_hi = ((n_hi + 1) * scale) // d_hi
        if q_lo == q_hi:
            return q_lo
    return (abs_n * scale) // d


def dec(fr, digits=12):
    """Exact Fraction or (num, den) pair -> truncated fixed-precision decimal string."""
    if fr is None:
        return None
    n, d = rpair(fr)
    sign = "-" if n < 0 else ""
    scale = 10 ** digits
    whole = _fast_floor_scaled(abs(n), d, scale)
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def rsc18(fr, extra_scale=10 ** 18):
    n, d = rpair(fr)
    val = _fast_floor_scaled(abs(n), d, extra_scale)
    return val if n >= 0 else -val


def format_scaled_int(val, extra_digits=18, digits=6):
    sign = "-" if val < 0 else ""
    aval = abs(val)
    drop = 10 ** (extra_digits - digits)
    whole = aval // drop
    scale = 10 ** digits
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def mm_mean_dec(vals, digits=6):
    vs = [rpair(v) for v in vals if v is not None]
    if not vs:
        return {"count": 0, "min": None, "max": None, "mean": None}
    # Precompute exact 18-digit truncated integer once per element; break 18-digit ties with exact rcmp
    tagged = [(rsc18(v), v) for v in vs]
    sc_sum = sum(t[0] for t in tagged)
    n = len(tagged)
    mean_sc = sc_sum // n if sc_sum >= 0 else -((-sc_sum) // n)

    def _cmp_tagged(a, b):
        if a[0] < b[0]:
            return -1
        if a[0] > b[0]:
            return 1
        return rcmp(a[1], b[1])

    vmin = min(tagged, key=cmp_to_key(_cmp_tagged))[1]
    vmax = max(tagged, key=cmp_to_key(_cmp_tagged))[1]
    return {
        "count": n,
        "min": dec(vmin, digits),
        "max": dec(vmax, digits),
        "mean": format_scaled_int(mean_sc, 18, digits),
    }


def fstr(fr):
    if fr is None:
        return None
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


def fsha(fr):
    if fr is None:
        return None
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def qrec(fr, digits=12, include_exact_if_short=True):
    if fr is None:
        return None
    f = Fraction(fr)
    out = {
        "dec": dec(f, digits),
        "sha256": fsha(f),
    }
    if include_exact_if_short and f.numerator.bit_length() <= 256 and f.denominator.bit_length() <= 256:
        out["exact"] = f"{f.numerator}/{f.denominator}"
    return out


def assert_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def icbrt(n):
    lo, hi = 0, 1
    while hi * hi * hi <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def promote_bank(limit):
    """#171-style recursive prime bank promotion up to `limit` (inclusive)."""
    if limit < 2:
        return []
    bank = [2]
    n = 3
    while n <= limit:
        owned = False
        for p in bank:
            if p * p > n:
                break
            if n % p == 0:
                owned = True
                break
        if not owned:
            bank.append(n)
        n += 2
    tick("bank_promotions_171", len(bank))
    return bank


def next_prime_above(c, bank):
    for p in bank:
        if p > c:
            return p
    raise ValueError(f"Prime bank too small for c={c}")


def sum_pairs_bs(pairs):
    """Exact binary-splitting sum of (num, den) integer pairs -> reduced Fraction."""
    if not pairs:
        return Fraction(0, 1)

    def rec(lo, hi):
        if hi - lo == 1:
            return pairs[lo]
        mid = (lo + hi) // 2
        n1, d1 = rec(lo, mid)
        n2, d2 = rec(mid, hi)
        return (n1 * d2 + n2 * d1, d1 * d2)

    num, den = rec(0, len(pairs))
    return Fraction(num, den)


def sum_fracs_bs(fs):
    """Exact binary-splitting sum of Fractions (cancels shared factors at every tree level)."""
    if not fs:
        return Fraction(0, 1)

    def rec(lo, hi):
        if hi - lo == 1:
            return fs[lo]
        mid = (lo + hi) // 2
        return rec(lo, mid) + rec(mid, hi)

    return rec(0, len(fs))


def harmonic_exact(Q):
    tick("harmonic_exact_evals")
    return sum_pairs_bs([(1, q) for q in Q])


# --- EXT-03 Pure-Q Rational Log Sandwiches (exact compiled Lean formulas) --------

def pade22_lo(t):
    """log_ge_pade22_cubic: 3 * (t^2 - 1) / (t^2 + 4*t + 1) <= ln(t) for t >= 1."""
    return (3 * (t * t - 1)) / (t * t + 4 * t + 1)


def pade11_hi(t):
    """log_le_pade11_upper: ln(t) <= (t - 1) * (t + 5) / (2 * (2*t + 1)) for t >= 1."""
    return ((t - 1) * (t + 5)) / (2 * (2 * t + 1))


def atanh3_lo(t):
    """log_atanh_threeTerm_sandwich lower bound for t >= 1."""
    u = (t - 1) / (t + 1)
    u2 = u * u
    return 2 * u * (1 + u2 / 3 + (u2 * u2) / 5)


def atanh3_hi(t):
    """log_atanh_threeTerm_sandwich upper bound for t >= 1."""
    u = (t - 1) / (t + 1)
    u2 = u * u
    return 2 * u * (1 + u2 / 3 + (u2 * u2) / 5) + (2 * u * (u2 * u2 * u2)) / (7 * (1 - u2))


LN_PADE_CACHE = {}


def ln_pade_bounds(n):
    """Pure-Q EXT-03 Pade [2/2]/[1/1] + dyadic 842/1215..23581/34020 enclosure of ln(n) (n >= 1)."""
    res = LN_PADE_CACHE.get(n)
    if res is None:
        m = n.bit_length() - 1
        t = Fraction(n, 1 << m)
        lo = m * L2_LO + pade22_lo(t)
        hi = m * L2_HI + pade11_hi(t)
        assert lo <= hi
        res = (lo, hi)
        LN_PADE_CACHE[n] = res
        tick("ext03_pade_log_evals")
    return res


def ln_at3_bounds(n):
    """Pure-Q EXT-03 3-term atanh + dyadic 842/1215..23581/34020 enclosure of ln(n)."""
    m = n.bit_length() - 1
    t = Fraction(n, 1 << m)
    lo = m * L2_LO + atanh3_lo(t)
    hi = m * L2_HI + atanh3_hi(t)
    assert lo <= hi
    tick("ext03_atanh3_log_evals")
    return (lo, hi)


# Closed-form pure-Q integral constants via EXT-03 Pade & atanh3
LN32_PADE_LO = pade22_lo(Fraction(3, 2))   # 15 / 37
LN32_AT3_LO = atanh3_lo(Fraction(3, 2))    # 19006 / 46875
I_COF_PADE = (Fraction(1, 2) + L2_HI) / (ONE_PLUS_L2_LO * ONE_PLUS_L2_LO * LN32_PADE_LO)
I_COF_AT3 = (Fraction(1, 2) + L2_HI) / (ONE_PLUS_L2_LO * ONE_PLUS_L2_LO * LN32_AT3_LO)
I_LIN_HARM_PADE = L2_HI / (ONE_PLUS_L2_LO * LN32_PADE_LO)


# --- Literal Lean PronicRungBracket.lean definitions -----------------------------

def build_factorial_primorial_marks(limit, bank):
    facs = [1]
    f, k = 1, 1
    while f * (k + 1) <= limit:
        k += 1
        f *= k
        facs.append(f)

    prims = [1]
    P = 1
    for p in bank:
        if P * p <= limit:
            P *= p
            prims.append(P)
        else:
            break
    return facs, prims


def pronic_anchor_denom(q, facs, prims):
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    pronic_val = pf * (pf + 1)
    fi = bisect_right(facs, q) - 1
    pi = bisect_right(prims, q) - 1
    return max(facs[fi], prims[pi], pronic_val)


def pronic_harmonic_upper(Q, facs, prims):
    tick("pronic_harmonic_upper_evals")
    return sum_pairs_bs([(1, pronic_anchor_denom(q, facs, prims)) for q in Q])


# --- Pure-Prime-Bank LCM (zero math.gcd, zero Euclidean while) -------------------

def bank_lcm(nums, bank):
    max_exp = {}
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


# --- First-owner rough mask & cached P_ext / Avg(P) pair histograms --------------

P_BLOCK_CACHE = {}
AVG_K_CACHE = {}


def build_x_rough_block(c3, p0, head):
    P2 = p0 * p0
    key = (c3, P2)
    if key not in P_BLOCK_CACHE:
        is_rough = bytearray(b"\x01") * P2
        for a in range(min(7, P2)):
            is_rough[a] = 0
        owned_total = 0
        for p in head:
            start = 7 + ((p - 7 % p) % p)
            c = 0
            for a in range(start, P2, p):
                if is_rough[a]:
                    is_rough[a] = 0
                    c += 1
            owned_total += c
            tick("owner_phase_strides_x")
        P = [x for x in range(7, P2) if is_rough[x]]
        assert owned_total + len(P) == P2 - 7
        mask_odd = 0
        for x in P:
            assert (x & 1) == 1
            mask_odd |= 1 << ((x - 1) >> 1)
        P_BLOCK_CACHE[key] = (P, is_rough, mask_odd)
    return P_BLOCK_CACHE[key]


def build_y_rough_mask(E, P2, head):
    is_y_rough = bytearray(b"\x01") * P2
    for a in range(min(7, P2)):
        is_y_rough[a] = 0
    owned_total = 0
    for p in head:
        r = E % p
        start = 7 + ((r - 7 % p) % p)
        c = 0
        for x in range(start, P2, p):
            if is_y_rough[x]:
                is_y_rough[x] = 0
                c += 1
        owned_total += c
        tick("owner_phase_strides_y")
    rough_cnt = sum(is_y_rough)
    assert owned_total + rough_cnt == P2 - 7
    return is_y_rough, rough_cnt


def get_rung_qk_counts(c3, P2, mask_odd, late):
    key = (c3, P2, late[-1] if late else 0)
    if key not in AVG_K_CACHE:
        per_q_k = {}
        per_q_pairsum = {}
        lim = P2 >> 1
        for q in late:
            m = q
            k = 2
            qk = []
            psum = 0
            while m < lim:
                c = (mask_odd & (mask_odd >> m)).bit_count()
                if c:
                    qk.append((k, c))
                    psum += 2 * c
                k += 2
                m += q
            per_q_k[q] = qk
            per_q_pairsum[q] = psum
            tick("pair_k_bitmask_scans")
        AVG_K_CACHE[key] = (per_q_k, per_q_pairsum)
    return AVG_K_CACHE[key]


def build_scaled_model_weights(E, head, max_k, bank):
    odd_act = [p for p in head if p >= 3 and E % p != 0]
    act_ge5 = [p for p in odd_act if p >= 5]
    has3 = 3 in odd_act
    act_div_k = [p for p in act_ge5 if p <= max_k]

    b_num = 1
    b_den = 1
    for p in act_ge5:
        b_num *= (p - 3) * (p - 1)
        b_den *= (p - 2) * (p - 2)
    B_ge5 = Fraction(b_num, b_den)

    per_k_raw = {}
    r3_dens = []
    r1b_dens = []
    for k in range(2, max_k + 1, 2):
        r3_num = 1
        r3_den = 1
        r1b_num = 1
        r1b_den = 1
        for p in act_div_k:
            if k % p == 0:
                r3_num *= (p - 2)
                r3_den *= (p - 3)
                r1b_num *= (p - 1) * (p - 1)
                r1b_den *= (p - 2) * (p - 2)
        f3 = Fraction(r3_num, r3_den)
        f1b = Fraction(r1b_num, r1b_den)
        per_k_raw[k] = (f3, f1b)
        r3_dens.append(f3.denominator)
        r1b_dens.append(f1b.denominator)

    L_m3 = bank_lcm(r3_dens, bank)
    L_m1b = bank_lcm(r1b_dens, bank)

    int_w3 = {}
    int_w1b = {}
    for k in range(2, max_k + 1, 2):
        f3, f1b = per_k_raw[k]
        assert L_m3 % f3.denominator == 0
        assert L_m1b % f1b.denominator == 0
        if has3:
            if k % 3 == 0:
                w3_scaled = 2 * (L_m3 // f3.denominator) * f3.numerator
                w1b_scaled = 4 * (L_m1b // f1b.denominator) * f1b.numerator
            else:
                w3_scaled = 0
                w1b_scaled = (L_m1b // f1b.denominator) * f1b.numerator
        else:
            w3_scaled = (L_m3 // f3.denominator) * f3.numerator
            w1b_scaled = (L_m1b // f1b.denominator) * f1b.numerator
        int_w3[k] = w3_scaled
        int_w1b[k] = w1b_scaled

    tick("model_weight_tables")
    return B_ge5, L_m3, int_w3, L_m1b, int_w1b


def build_bilateral_coset_mask(W, primes_W, E):
    """Exact bilateralPrefixCoset(W, E) mask in [0, W) using prime-bank divisibility (zero gcd)."""
    mask = bytearray(W)
    cnt = 0
    for u in range(W):
        ok = True
        for p in primes_W:
            if u % p == 0 or (E - u) % p == 0:
                ok = False
                break
        if ok:
            mask[u] = 1
            cnt += 1
    expected = 1
    for p in primes_W:
        expected *= (p - 1) if (E % p == 0) else (p - 2)
    assert cnt == expected
    tick("lifted_163_coset_builds")
    return mask, cnt


# --- Target Suite Builder (48 Survey-1 Overlap + 24 Adversarial = 72 Unique) -----

def build_target_suite():
    small_bank = promote_bank(47)
    small = [p for p in small_bank if 5 <= p <= 47]

    def hard_evens_at(B):
        out = []
        for r in (0, 2, 4, 6, 8, 10):
            E = B + ((r - B % 12) % 12)
            while any(E % p == 0 for p in small):
                E += 12
            out.append(E)
        return out

    # 1. Survey-1 Overlap Set (48 targets):
    #    - 12 hard evens at 10^6, 10^7, 10^8 (4 per scale: both A1 [E00, E06] + A2 [E02] + A3 [E04])
    hard_1e6_all = hard_evens_at(10 ** 6)
    hard_1e7_all = hard_evens_at(10 ** 7)
    hard_1e8_all = hard_evens_at(10 ** 8)
    overlap12_1e6 = [hard_1e6_all[0], hard_1e6_all[3], hard_1e6_all[1], hard_1e6_all[2]]
    overlap12_1e7 = [hard_1e7_all[0], hard_1e7_all[3], hard_1e7_all[1], hard_1e7_all[2]]
    overlap12_1e8 = [hard_1e8_all[0], hard_1e8_all[3], hard_1e8_all[1], hard_1e8_all[2]]
    overlap12_mid = overlap12_1e6 + overlap12_1e7 + overlap12_1e8
    assert len(overlap12_mid) == 12

    #    - ALL 36 unique high-scale targets from v3.35A (2.5e8, 5e8, 1e9)
    hard_250m = hard_evens_at(250_000_000)
    hard_500m = hard_evens_at(500_000_000)
    hard_1b = hard_evens_at(1_000_000_000)
    consec12_250m = [250_000_000 + 2 * i for i in range(12)]
    consec12_1b = [1_000_000_000 + 2 * i for i in range(12)]

    high_v335a = []
    seen_hi = set()
    for E in hard_250m + consec12_250m + hard_500m + hard_1b + consec12_1b:
        if E not in seen_hi:
            seen_hi.add(E)
            high_v335a.append(E)
    assert len(high_v335a) == 36
    overlap48 = overlap12_mid + high_v335a
    assert len(overlap48) == 48 and len(set(overlap48)) == 48

    # 2. New Adversarial Stress Suite Past 223,093,290 (24 unique new targets):
    #    (a) 8 Dense-Small-Divisor (P_5#, P_6#, P_7# multiples) & explicit D in {1, 2} targets
    #        (D <= 2 unconditionally since extremisP0^3 > E forbids 3 late prime divisors!)
    adv_primorials = [
        250_002_060,     # 108226 * P_5# (2310), E00 A1, D=1 (hit [1021])
        500_029_530,     # 16651 * P_6# (30030), E06 A1, D=1 (hit [16651])
        1_000_089_090,   # 1959 * P_7# (510510), E06 A1, D=0 (maximal s)
    ]
    adv_D_stress = [
        250_013_558,     # E02 A2, coprime to 3,5,7, D=1 (hit [631])
        500_001_138,     # E06 A1, D=1 (hit [797])
        250_297_508,     # E08 A3, coprime to 3,5,7, D=2 (hits [631, 757])
        493_896_118,     # E10 A2, coprime to 3,5,7, D=2 (hits [797, 809])
        1_015_530_248,   # E08 A3, coprime to 3,5,7, D=2 (hits [1009, 1297])
    ]
    adv_dense_D = adv_primorials + adv_D_stress
    assert len(adv_dense_D) == 8

    #    (b) 8 Extreme Minimal-s A2/A3 targets: 2^28, 2^29, 2^30 + 5 coprime-to-(P_25#/2) [3..97]
    adv_pow2 = [
        2 ** 28,         # 268,435,456 (E04 A3)
        2 ** 29,         # 536,870,912 (E08 A3)
        2 ** 30,         # 1,073,741,824 (E04 A3)
    ]
    adv_coprime97 = [
        250_000_094,     # E02 A2, coprime to all odd primes 3..97, D=0
        250_000_084,     # E04 A3, coprime to all odd primes 3..97, D=1
        500_000_024,     # E08 A3, coprime to all odd primes 3..97, D=0
        1_000_000_094,   # E02 A2, coprime to all odd primes 3..97, D=1
        1_000_000_042,   # E10 A2, coprime to all odd primes 3..97, D=0
    ]
    adv_min_s = adv_pow2 + adv_coprime97
    assert len(adv_min_s) == 8

    #    (c) 8 Same-Rung E -> E+6 & E -> E+12 Contrast Targets at 5e8 (C3=793) and 1e9 (C3=1000)
    adv_contrast_5e8 = [
        500_000_022,     # 500000016 + 6  (E06 A1, C3=793)
        500_000_028,     # 500000016 + 12 (E00 A1, C3=793)
        500_000_048,     # 500000042 + 6  (E08 A3, C3=793)
        500_000_054,     # 500000042 + 12 (E02 A2, C3=793)
    ]
    adv_contrast_1e9 = [
        1_000_000_030,   # 1000000024 + 6  (E10 A2, C3=1000)
        1_000_000_036,   # 1000000024 + 12 (E04 A3, C3=1000)
        1_000_000_044,   # 1000000032 + 12 / 1000000038 + 6 (E00 A1, C3=1000)
        1_000_000_050,   # 1000000038 + 12 / 1000000044 + 6 (E06 A1, C3=1000)
    ]
    adv_contrast_6_12 = adv_contrast_5e8 + adv_contrast_1e9
    assert len(adv_contrast_6_12) == 8

    adv24 = adv_dense_D + adv_min_s + adv_contrast_6_12
    assert len(adv24) == 24 and len(set(adv24)) == 24
    assert len(set(overlap48) & set(adv24)) == 0
    assert all(E > 223_093_290 for E in adv24)

    unique_E = overlap48 + adv24
    assert len(unique_E) == 72 and len(set(unique_E)) == 72

    groups = {
        "overlap48": overlap48,
        "overlap12_mid": overlap12_mid,
        "overlap12_1e6": overlap12_1e6,
        "overlap12_1e7": overlap12_1e7,
        "overlap12_1e8": overlap12_1e8,
        "high_v335a": high_v335a,
        "hard_2.5e8": hard_250m,
        "hard_5e8": hard_500m,
        "hard_1e9": hard_1b,
        "consec12_2.5e8": consec12_250m,
        "consec12_1e9": consec12_1b,
        "adv24": adv24,
        "adv_dense_D": adv_dense_D,
        "adv_primorials": adv_primorials,
        "adv_D_stress": adv_D_stress,
        "adv_min_s": adv_min_s,
        "adv_pow2": adv_pow2,
        "adv_coprime97": adv_coprime97,
        "adv_contrast_6_12": adv_contrast_6_12,
        "rung_5e8_contrast": sorted(set(hard_500m) | set(adv_contrast_5e8)),
        "rung_1e9_contrast": sorted(set(hard_1b) | set(consec12_1b) | set(adv_contrast_1e9)),
        "past_223M_all60": [E for E in unique_E if E > 223_093_290],
        "all_unique": unique_E,
    }
    return unique_E, groups


# --- Per-Target Comprehensive Analysis (Experiments 1, 2, 3, 4) ------------------

W_SPEC = (
    ("W3_30", 30, (2, 3, 5)),
    ("W4_210", 210, (2, 3, 5, 7)),
    ("W5_2310", 2310, (2, 3, 5, 7, 11)),
)

SAFETY_GRID = (
    ("1", Fraction(1, 1)),
    ("21/20", Fraction(21, 20)),
    ("11/10", Fraction(11, 10)),
    ("23/20", Fraction(23, 20)),
    ("6/5", Fraction(6, 5)),
    ("5/4", Fraction(5, 4)),
    ("13/10", Fraction(13, 10)),
)


def analyze_target(E, bank, facs, prims):
    c3 = icbrt(E)
    p0 = next_prime_above(c3, bank)
    P2 = p0 * p0
    sq = isqrt(E)
    lo = 7
    window_len = P2 - lo
    head = [p for p in bank if p <= c3]
    late = [q for q in bank if c3 < q <= sq]
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]
    assert len(Qdiv) <= 2, f"Theorem D<=2 violation on E={E}: Qdiv={Qdiv}"

    P, is_P, mask_odd = build_x_rough_block(c3, p0, head)
    is_y_rough, y_rough_total = build_y_rough_mask(E, P2, head)

    S = [x for x in P if E - x >= 2 and is_y_rough[x]]
    is_S = bytearray(P2)
    for x in S:
        is_S[x] = 1
    tick("extremisCarrierV")

    s = len(S)
    s2 = s * s
    sF = Fraction(s)
    P_card = len(P)
    rho = Fraction(s, P_card)
    rho2 = rho * rho
    rho_y_global = Fraction(y_rough_total, window_len)

    # Divisor hits D = |extremisDivisorHits E| (unconditionally <= |Qdiv| <= 2)
    div_hit_set = set()
    for q in Qdiv:
        r = E % q
        start = lo + ((r - lo % q) % q)
        for x in range(start, P2, q):
            if is_S[x]:
                div_hit_set.add(x)
    D = len(div_hit_set)
    assert D <= len(Qdiv) <= 2

    # Build #163 bilateralPrefixCoset masks for W_3=30, W_4=210, W_5=2310
    w_cosets = {}
    for wkey, W, wp in W_SPEC:
        w_cosets[wkey] = (W, *build_bilateral_coset_mask(W, wp, E))

    # Exact per-q hits on S, hits on P, empirical rho_cof(q), and dual x-arm incidence
    NR = {}
    hits_S = {}
    hits_P = {}
    cof_num = {}
    cof_den = {}
    x_mult_Q = {x: 0 for x in S}
    x_qsum = {x: 0 for x in S}

    for q in Q:
        r = E % q
        start = lo + ((r - lo % q) % q)
        hs = []
        hp = []
        yc = 0
        yt = 0
        for x in range(start, P2, q):
            yt += 1
            if is_y_rough[x]:
                yc += 1
            if is_P[x]:
                hp.append(x)
                if is_S[x]:
                    hs.append(x)
                    x_mult_Q[x] += 1
                    x_qsum[x] += q
        NR[q] = len(hs)
        hits_S[q] = hs
        hits_P[q] = hp
        cof_num[q] = yc
        cof_den[q] = yt
        tick("armRightCount")

    H = harmonic_exact(Q)
    h_pronic = pronic_harmonic_upper(Q, facs, prims)
    assert H <= h_pronic
    u_div = Fraction(D, s)
    one_minus_u = 1 - u_div
    rhs_a0 = one_minus_u * one_minus_u
    margin_H = 1 - H - u_div
    margin_h = 1 - h_pronic - u_div

    # =========================================================================
    # EXPERIMENT 1: linearZero Anatomy + 4 Pure-Q Formulas (L1, L2, L3, L4)
    # =========================================================================
    bands = ("D", "T", "S")
    lnE_pade_lo, lnE_pade_hi = ln_pade_bounds(E)

    T_total = 0
    L_total = 0
    sum_nr = 0
    sum_qnr = 0
    sum_qnr2 = 0

    band_q_cnt = {b: 0 for b in bands}
    band_T = {b: 0 for b in bands}
    band_L = {b: 0 for b in bands}
    band_TL = {b: 0 for b in bands}
    band_qnr = {b: 0 for b in bands}
    band_of_q = {}

    L1_qnr_total = 0
    L1_qnr_band = {b: 0 for b in bands}

    inv_one_minus_a_hi = {}
    inv_one_minus_a_lo = {}
    L2_pade_terms_band = {b: [] for b in bands}
    L2_emp_terms_all = []

    L3_exact_qnr = {wkey: 0 for wkey, _, _ in W_SPEC}
    L3_sym_qnr = {wkey: 0 for wkey, _, _ in W_SPEC}
    L3_exact_band = {wkey: {b: 0 for b in bands} for wkey, _, _ in W_SPEC}
    L3_sym_band = {wkey: {b: 0 for b in bands} for wkey, _, _ in W_SPEC}
    L3_t_ge1_band = {wkey: {b: 0 for b in bands} for wkey, _, _ in W_SPEC}

    exp3_LD_terms = []
    exp3_absLS_terms = []

    for q in Q:
        nq = NR[q]
        tq = q * nq * (nq - 1)
        lq = (2 * s - q) * nq
        tlq = tq - lq

        T_total += tq
        L_total += lq
        sum_nr += nq
        sum_qnr += q * nq
        sum_qnr2 += q * nq * nq

        b = "D" if q <= s else ("T" if q <= 2 * s else "S")
        band_of_q[q] = b
        band_q_cnt[b] += 1
        band_T[b] += tq
        band_L[b] += lq
        band_TL[b] += tlq
        band_qnr[b] += q * nq

        # (L1) Naive cap: n_q <= floor(s/q) + 1
        cap_l1 = (s // q) + 1
        L1_qnr_total += q * cap_l1
        L1_qnr_band[b] += q * cap_l1

        # (L2) Pure-Q EXT-03 Pade + GEM-06 Euler scale alpha_q in (1/3, 1/2]
        lnq_p_lo, lnq_p_hi = ln_pade_bounds(q)
        a_p_hi = min(Fraction(1, 2), lnq_p_hi / lnE_pade_lo)
        a_p_lo = max(Fraction(1, 3), lnq_p_lo / lnE_pade_hi)
        inv_hi = Fraction(1, 1) / (1 - a_p_hi)
        inv_lo = Fraction(1, 1) / (1 - a_p_lo)
        inv_one_minus_a_hi[q] = inv_hi
        inv_one_minus_a_lo[q] = inv_lo
        L2_pade_terms_band[b].append(inv_hi)
        L2_emp_terms_all.append((cof_num[q], cof_den[q]))

        if b == "D":
            exp3_LD_terms.append(Fraction(2 * s - q, q) * inv_lo)
        elif b == "S":
            exp3_absLS_terms.append(Fraction(q - 2 * s, q) * inv_hi)

        # (L3) Exact #163 lifted_clip upper count for W_3, W_4, W_5
        r = E % q
        start = lo + ((r - lo % q) % q)
        for wkey, _, _ in W_SPEC:
            W, bmask, B_cnt = w_cosets[wkey]
            A_per = q * W
            t_full, rem_len = divmod(window_len, A_per)
            if t_full >= 1:
                L3_t_ge1_band[wkey][b] += 1
            tail_end = lo + rem_len
            tail_cnt = 0
            for x in range(start, tail_end, q):
                if bmask[x % W]:
                    tail_cnt += 1
            n_exact = t_full * B_cnt + tail_cnt
            rem_slots = (rem_len + q - 1) // q
            n_sym = t_full * B_cnt + (B_cnt if B_cnt < rem_slots else rem_slots)
            assert nq <= n_exact <= n_sym, f"#163 upper violated on E={E}, q={q}, {wkey}"
            L3_exact_qnr[wkey] += q * n_exact
            L3_sym_qnr[wkey] += q * n_sym
            L3_exact_band[wkey][b] += q * n_exact
            L3_sym_band[wkey][b] += q * n_sym
        tick("lifted_163_upper_evals")

    # (L4) Dual x-arm incidence + no_double_coincidence verification
    m0_cnt = 0
    m1_cnt = 0
    m2_cnt = 0
    m3p_cnt = 0
    w_ext_good = 0
    dual_qsum_total = 0
    dual_qsum_m1 = 0
    dual_qsum_m2 = 0
    for x in S:
        mq = x_mult_Q[x]
        qs = x_qsum[x]
        dual_qsum_total += qs
        if mq == 0:
            m0_cnt += 1
            if x not in div_hit_set:
                w_ext_good += 1
        elif mq == 1:
            m1_cnt += 1
            dual_qsum_m1 += qs
        elif mq == 2:
            m2_cnt += 1
            dual_qsum_m2 += qs
        else:
            m3p_cnt += 1
    assert m3p_cnt == 0
    assert dual_qsum_total == sum_qnr
    assert dual_qsum_m1 + dual_qsum_m2 == sum_qnr
    assert w_ext_good >= 1

    seen_xy_pairs = set()
    double_coinc_viol = 0
    for q in Q:
        xs = hits_S[q]
        cS = len(xs)
        for i in range(cS):
            xi = xs[i]
            for j in range(i + 1, cS):
                pair = (xi, xs[j])
                if pair in seen_xy_pairs:
                    double_coinc_viol += 1
                else:
                    seen_xy_pairs.add(pair)
    assert double_coinc_viol == 0
    tick("no_double_coincidence_checks")

    # Assemble linearZero & all L1/L2/L3/L4 quantities
    TL_total = T_total - L_total
    linear_zero = Fraction(sum_qnr, s2)
    pair_zero = Fraction(T_total, s2)
    E_zero = linear_zero + pair_zero
    Q_over_s = Fraction(len(Q), s)
    lin0_band = {b: Fraction(band_qnr[b], s2) for b in bands}
    assert sum(lin0_band.values(), Fraction(0)) == linear_zero

    lin0_L1_naive = Fraction(L1_qnr_total, s2)
    lin0_L1_band = {b: Fraction(L1_qnr_band[b], s2) for b in bands}

    lin0_L2_F28_pade_band = {
        b: (INV_ONE_PLUS_L2_LO * sum_fracs_bs(L2_pade_terms_band[b])) / sF
        for b in bands
    }
    lin0_L2_F28_pade = sum(lin0_L2_F28_pade_band.values(), Fraction(0))
    lin0_L2_const = I_LIN_SUP_PADE * Q_over_s
    lin0_emp_F28 = sum_pairs_bs(L2_emp_terms_all) / (rho_y_global * sF)

    lin0_L3_exact = {wkey: Fraction(L3_exact_qnr[wkey], s2) for wkey, _, _ in W_SPEC}
    lin0_L3_sym = {wkey: Fraction(L3_sym_qnr[wkey], s2) for wkey, _, _ in W_SPEC}
    lin0_L3_exact_band = {
        wkey: {b: Fraction(L3_exact_band[wkey][b], s2) for b in bands}
        for wkey, _, _ in W_SPEC
    }
    lin0_L3_sym_band = {
        wkey: {b: Fraction(L3_sym_band[wkey][b], s2) for b in bands}
        for wkey, _, _ in W_SPEC
    }

    # Exact Covariant / Gram / Budget / AlphaZero actual quantities (for Survey-1 parity & Exp 3)
    weighted_gram = Fraction(sum_qnr2, s2) - Fraction(2 * sum_nr, s) + H
    pronic_ceiling = s2 * (margin_h * margin_h / h_pronic - H)
    discrep = Fraction(sum_nr, s) - H
    pair_baseline = s * (s - 1) * (H + 2 * discrep)
    diag_rat = (Fraction(sum_qnr) - 2 * sum_nr + sF * H) / s2
    pronic_pair_budget = pair_baseline + s2 * (margin_h * margin_h / h_pronic - diag_rat)
    assert pronic_ceiling - TL_total == pronic_pair_budget - T_total

    cov_pronic_gram_ratio = (h_pronic * weighted_gram) / (margin_h * margin_h)
    alpha0_actual_H = (H * E_zero) / rhs_a0
    alpha0_actual_h = (h_pronic * E_zero) / rhs_a0

    # =========================================================================
    # EXPERIMENT 2: Pure-Q EXT-03 Pade + GEM-06 F28 M3_cof_pade & M3 / M1b
    # =========================================================================
    per_q_k, _ = get_rung_qk_counts(c3, P2, mask_odd, late)
    max_k = (P2 - 1) // late[0] if late else 2
    if max_k % 2 == 1:
        max_k -= 1
    if max_k < 2:
        max_k = 2
    B_ge5, L_m3, int_w3, L_m1b, int_w1b = build_scaled_model_weights(E, head, max_k, bank)

    def kbin_of(k):
        return "k_le_10" if k <= 10 else ("k_11_60" if k <= 60 else "k_gt_60")

    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    S_kbin = {kb: 0 for kb in kbins}
    exP_m3_int_total = 0

    avg_m1b_pairs = []
    avg_m3_band_pairs = {b: [] for b in bands}
    avg_m3_kbin_pairs = {kb: [] for kb in kbins}
    avg_m3_emp_cof_pairs = []
    avg_m3_pade_band_terms = {b: [] for b in bands}
    avg_m3_pade_kbin_terms = {kb: [] for kb in kbins}

    for q in Q:
        b = band_of_q[q]
        n_nz = q - 1

        xs_s = hits_S[q]
        cS = len(xs_s)
        for i in range(cS):
            xi = xs_s[i]
            for j in range(i + 1, cS):
                kq, rem = divmod(xs_s[j] - xi, q)
                assert rem == 0
                S_kbin[kbin_of(kq)] += 2 * q

        xs_p = hits_P[q]
        cP = len(xs_p)
        for i in range(cP):
            xi = xs_p[i]
            for j in range(i + 1, cP):
                kq, rem = divmod(xs_p[j] - xi, q)
                assert rem == 0
                exP_m3_int_total += 2 * q * int_w3[kq]

        qk = per_q_k[q]
        q_m3_tot = 0
        q_m1b_tot = 0
        q_m3_kb = {"k_le_10": 0, "k_11_60": 0, "k_gt_60": 0}
        for k, c in qk:
            two_c = 2 * c
            w3t = two_c * int_w3[k]
            q_m3_tot += w3t
            q_m3_kb[kbin_of(k)] += w3t
            q_m1b_tot += two_c * int_w1b[k]

        if q_m1b_tot:
            avg_m1b_pairs.append((q * q_m1b_tot, n_nz))
        if q_m3_tot:
            pe = (q * q_m3_tot, n_nz)
            avg_m3_band_pairs[b].append(pe)

            cn2 = cof_num[q] * cof_num[q]
            cd2 = cof_den[q] * cof_den[q]
            avg_m3_emp_cof_pairs.append((q * q_m3_tot * cn2, n_nz * cd2))

            inv_hi = inv_one_minus_a_hi[q]
            inv_hi2 = inv_hi * inv_hi
            avg_m3_pade_band_terms[b].append(Fraction(q * q_m3_tot, n_nz) * inv_hi2)

            for kb in kbins:
                if q_m3_kb[kb]:
                    avg_m3_kbin_pairs[kb].append((q * q_m3_kb[kb], n_nz))
                    avg_m3_pade_kbin_terms[kb].append(Fraction(q * q_m3_kb[kb], n_nz) * inv_hi2)

    assert sum(S_kbin.values()) == T_total

    m3_scale = rho2 * B_ge5 / L_m3
    m3_pade_scale = m3_scale * (INV_ONE_PLUS_L2_LO * INV_ONE_PLUS_L2_LO)
    m3_emp_scale = m3_scale / (rho_y_global * rho_y_global)
    m1b_scale = rho2 / L_m1b

    M1b_pred_avg = m1b_scale * sum_pairs_bs(avg_m1b_pairs)
    M3_avg_band = {b: m3_scale * sum_pairs_bs(avg_m3_band_pairs[b]) for b in bands}
    M3_pred_avg = sum(M3_avg_band.values(), Fraction(0))
    M3_pred_exP = m3_scale * exP_m3_int_total
    M3_emp_cof_pred = m3_emp_scale * sum_pairs_bs(avg_m3_emp_cof_pairs)
    M3_cof_pade_band = {b: m3_pade_scale * sum_fracs_bs(avg_m3_pade_band_terms[b]) for b in bands}
    M3_cof_pade = sum(M3_cof_pade_band.values(), Fraction(0))
    M3_Icof_pade = I_COF_PADE * M3_pred_avg

    M3_avg_kbin = {kb: m3_scale * sum_pairs_bs(avg_m3_kbin_pairs[kb]) for kb in kbins}
    M3_cof_pade_kbin = {kb: m3_pade_scale * sum_fracs_bs(avg_m3_pade_kbin_terms[kb]) for kb in kbins}
    kbin_sum_pair = radd(radd(M3_cof_pade_kbin["k_le_10"], M3_cof_pade_kbin["k_11_60"]), M3_cof_pade_kbin["k_gt_60"])
    assert rcmp(kbin_sum_pair, M3_cof_pade) == 0

    pair0_M3_raw = M3_pred_avg / s2
    pair0_M1b = M1b_pred_avg / s2
    pair0_M3_emp_cof = M3_emp_cof_pred / s2
    pair0_M3_cof_pade = (M3_cof_pade.numerator, M3_cof_pade.denominator * s2)
    pair0_M3_Icof_pade = M3_Icof_pade / s2
    tick("m3_cof_pade_evals")

    # Joint GoldbachAlphaZeroCS Certification (exact zero-gcd rational pair arithmetic!)
    a0_factor_h = rdiv(h_pronic, rhs_a0)
    a0_factor_H = rdiv(H, rhs_a0)

    a0_envA_h = rmul(a0_factor_h, radd(lin0_L2_F28_pade, pair0_M3_cof_pade))
    a0_envA_H = rmul(a0_factor_H, radd(lin0_L2_F28_pade, pair0_M3_cof_pade))
    a0_envB_h = rmul(a0_factor_h, radd(lin0_L2_const, pair0_M3_cof_pade))
    a0_envB_H = rmul(a0_factor_H, radd(lin0_L2_const, pair0_M3_cof_pade))

    # Candidate Certified Pure-Q Envelopes:
    #   Env C1 (past-223M): const-lin (2430/2057 * |Q|/s) + (11/10) * M3_cof_pade
    #   Env C2 (universal): (11/10) * const-lin + (6/5) * M3_cof_pade
    #   Env C3 (per-q):     (6/5) * lin0_F28_pade + (6/5) * M3_cof_pade
    env_C1_lin = rpair(lin0_L2_const)
    env_C1_pair = rmul((11, 10), pair0_M3_cof_pade)
    a0_envC1_h = rmul(a0_factor_h, radd(env_C1_lin, env_C1_pair))

    env_C2_lin = rmul((11, 10), lin0_L2_const)
    env_C2_pair = rmul((6, 5), pair0_M3_cof_pade)
    a0_envC2_h = rmul(a0_factor_h, radd(env_C2_lin, env_C2_pair))

    env_C3_lin = rmul((6, 5), lin0_L2_F28_pade)
    env_C3_pair = rmul((6, 5), pair0_M3_cof_pade)
    a0_envC3_h = rmul(a0_factor_h, radd(env_C3_lin, env_C3_pair))

    # EFT-OFF ablations inside GoldbachAlphaZeroCS & Pronic PairBudget
    a0_off2_M1b_h = rmul(a0_factor_h, radd(lin0_L2_F28_pade, pair0_M1b))
    a0_off3_naive_actual_h = rmul(a0_factor_h, radd(lin0_L1_naive, pair_zero))
    a0_off3_naive_pade_h = rmul(a0_factor_h, radd(lin0_L1_naive, pair0_M3_cof_pade))

    # =========================================================================
    # EXPERIMENT 3: CovariantPairExcessCapstone vs GoldbachAlphaZeroCS Obligations
    # =========================================================================
    L_D_actual = band_L["D"]
    L_T_actual = band_L["T"]
    abs_L_S_actual = -band_L["S"]
    assert L_D_actual >= 0 and L_T_actual >= 0 and abs_L_S_actual >= 0

    L_D_F28_lo = sF * INV_ONE_PLUS_L2_HI * sum_fracs_bs(exp3_LD_terms)
    abs_L_S_F28_hi = sF * INV_ONE_PLUS_L2_LO * sum_fracs_bs(exp3_absLS_terms)
    T_env_cov = rmul((11, 10), M3_cof_pade)
    abs_LS_env_cov = rmul((11, 10), abs_L_S_F28_hi)
    cov_num_base = radd(T_env_cov, abs_LS_env_cov)

    cov_C0_no_LD = rdiv(cov_num_base, pronic_ceiling)
    cov_C1_half_LD = rdiv(rsub(cov_num_base, rmul((1, 2), L_D_F28_lo)), pronic_ceiling)
    cov_C2_3q_LD = rdiv(rsub(cov_num_base, rmul((3, 4), L_D_F28_lo)), pronic_ceiling)
    cov_C3_90_LD = rdiv(rsub(cov_num_base, rmul((9, 10), L_D_F28_lo)), pronic_ceiling)
    cov_C4_oracle_LD = rdiv(rsub(cov_num_base, L_D_actual), pronic_ceiling)
    tick("exp3_obligation_comparisons")

    # Precompute 18-digit exact truncated values on huge-denominator pairs for instant cross-group checks
    lin0_sc = rsc18(linear_zero)
    pair0_sc = rsc18(pair_zero)
    lin0_pade_sc = rsc18(lin0_L2_F28_pade)
    lin0_const_sc = rsc18(lin0_L2_const)
    pair0_pade_sc = rsc18(pair0_M3_cof_pade)
    pair0_raw_sc = rsc18(pair0_M3_raw)

    return {
        "E": E,
        "class": f"E{E % 12:02d}",
        "MUR": MUR[E % 12],
        "C3": c3,
        "p0": p0,
        "P2": P2,
        "sq": sq,
        "s": s,
        "P_card": P_card,
        "Q_card": len(Q),
        "Qdiv": Qdiv,
        "D": D,
        "s_over_sq": Fraction(s, sq),
        "two_s_over_sq": Fraction(2 * s, sq),
        "one_minus_D_over_s_sq": rhs_a0,
        "H": H,
        "h_pronic": h_pronic,
        "T": T_total,
        "L": L_total,
        "TL": TL_total,
        "sum_nr": sum_nr,
        "sum_qnr": sum_qnr,
        "sum_qnr2": sum_qnr2,
        "pronic_ceiling": pronic_ceiling,
        "pronic_pair_budget": pronic_pair_budget,
        "cov_pronic_gram_ratio": cov_pronic_gram_ratio,
        "alpha0_actual_H": alpha0_actual_H,
        "alpha0_actual_h": alpha0_actual_h,
        "band_q_cnt": band_q_cnt,
        "band_T": band_T,
        "band_L": band_L,
        "band_TL": band_TL,
        "sc_cache": {
            "lin0": lin0_sc,
            "pair0": pair0_sc,
            "lin0_pade": lin0_pade_sc,
            "lin0_const": lin0_const_sc,
            "pair0_pade": pair0_pade_sc,
            "pair0_raw": pair0_raw_sc,
        },
        # Experiment 1
        "linear_zero": linear_zero,
        "pair_zero": pair_zero,
        "Q_over_s": Q_over_s,
        "lin0_over_Q_over_s": rdiv(linear_zero, Q_over_s),
        "lin0_band": lin0_band,
        "lin0_L1_naive": lin0_L1_naive,
        "lin0_L1_band": lin0_L1_band,
        "lin0_L2_F28_pade": lin0_L2_F28_pade,
        "lin0_L2_F28_pade_band": lin0_L2_F28_pade_band,
        "lin0_L2_const": lin0_L2_const,
        "lin0_emp_F28": lin0_emp_F28,
        "lin0_L3_exact": lin0_L3_exact,
        "lin0_L3_sym": lin0_L3_sym,
        "lin0_L3_exact_band": lin0_L3_exact_band,
        "lin0_L3_sym_band": lin0_L3_sym_band,
        "L3_t_ge1_band": L3_t_ge1_band,
        "L4_m0_cnt": m0_cnt,
        "L4_m1_cnt": m1_cnt,
        "L4_m2_cnt": m2_cnt,
        "L4_w_ext_good": w_ext_good,
        "L4_m0_frac": Fraction(m0_cnt, s),
        "L4_m1_frac": Fraction(m1_cnt, s),
        "L4_m2_frac": Fraction(m2_cnt, s),
        "L4_lin0_m1_share": Fraction(dual_qsum_m1, sum_qnr) if sum_qnr > 0 else Fraction(0),
        "L4_lin0_m2_share": Fraction(dual_qsum_m2, sum_qnr) if sum_qnr > 0 else Fraction(0),
        "L4_double_coinc_viol": double_coinc_viol,
        # Experiment 2
        "M1b_pred_avg": M1b_pred_avg,
        "M3_pred_avg": M3_pred_avg,
        "M3_pred_exP": M3_pred_exP,
        "M3_emp_cof_pred": M3_emp_cof_pred,
        "M3_cof_pade": M3_cof_pade,
        "M3_Icof_pade": M3_Icof_pade,
        "M3_avg_band": M3_avg_band,
        "M3_cof_pade_band": M3_cof_pade_band,
        "S_kbin": S_kbin,
        "M3_avg_kbin": M3_avg_kbin,
        "M3_cof_pade_kbin": M3_cof_pade_kbin,
        "pair0_M3_raw": pair0_M3_raw,
        "pair0_M1b": pair0_M1b,
        "pair0_M3_emp_cof": pair0_M3_emp_cof,
        "pair0_M3_cof_pade": pair0_M3_cof_pade,
        "pair0_M3_Icof_pade": pair0_M3_Icof_pade,
        "a0_envA_h": a0_envA_h,
        "a0_envA_H": a0_envA_H,
        "a0_envB_h": a0_envB_h,
        "a0_envB_H": a0_envB_H,
        "a0_envC1_h": a0_envC1_h,
        "a0_envC2_h": a0_envC2_h,
        "a0_envC3_h": a0_envC3_h,
        "env_C1_contained": bool(rle(linear_zero, env_C1_lin) and rle(pair_zero, env_C1_pair)),
        "env_C2_contained": bool(rle(linear_zero, env_C2_lin) and rle(pair_zero, env_C2_pair)),
        "env_C3_contained": bool(rle(linear_zero, env_C3_lin) and rle(pair_zero, env_C3_pair)),
        # Precomputed exact zero-gcd ratios for instant group summaries
        "r_lin0_over_L2_pade": rdiv(linear_zero, lin0_L2_F28_pade),
        "r_lin0_over_L2_const": rdiv(linear_zero, lin0_L2_const),
        "r_L2_pade_over_emp": rdiv(lin0_L2_F28_pade, lin0_emp_F28),
        "r_L1_over_lin0": rdiv(lin0_L1_naive, linear_zero),
        "r_T_over_M3_raw": rdiv(T_total, M3_pred_avg),
        "r_T_over_M3_emp_cof": rdiv(T_total, M3_emp_cof_pred),
        "r_T_over_M3_cof_pade": rdiv(T_total, M3_cof_pade),
        "r_T_over_M3_Icof_pade": rdiv(T_total, M3_Icof_pade),
        "r_M3_pade_over_emp": rdiv(M3_cof_pade, M3_emp_cof_pred),
        # Experiment 3
        "L_D_actual": L_D_actual,
        "L_T_actual": L_T_actual,
        "abs_L_S_actual": abs_L_S_actual,
        "L_D_F28_lo": L_D_F28_lo,
        "abs_L_S_F28_hi": abs_L_S_F28_hi,
        "L_D_actual_over_F28_lo": rdiv(L_D_actual, L_D_F28_lo) if L_D_F28_lo > 0 else None,
        "abs_LS_actual_over_F28_hi": rdiv(abs_L_S_actual, abs_L_S_F28_hi) if abs_L_S_F28_hi > 0 else None,
        "cov_C0_no_LD": cov_C0_no_LD,
        "cov_C1_half_LD": cov_C1_half_LD,
        "cov_C2_3q_LD": cov_C2_3q_LD,
        "cov_C3_90_LD": cov_C3_90_LD,
        "cov_C4_oracle_LD": cov_C4_oracle_LD,
        # Experiment 4 ablations
        "M1b_over_pronic_budget": rdiv(M1b_pred_avg, pronic_pair_budget),
        "a0_off2_M1b_h": a0_off2_M1b_h,
        "a0_off3_naive_actual_h": a0_off3_naive_actual_h,
        "a0_off3_naive_pade_h": a0_off3_naive_pade_h,
    }


def summarize_group(rows_list):
    if not rows_list:
        return {"count": 0}
    bands = ("D", "T", "S")
    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    SC18 = 10 ** 18

    def sum_sc(fr_iter):
        return sum(rsc18(x, SC18) for x in fr_iter)

    def ratio_int_over_sc(int_num, sc_den, digits=6):
        if sc_den == 0:
            return None
        return dec((int_num * SC18, sc_den), digits)

    def fast_le_scaled(x_sc, y_sc, mult_f, x_exact, y_exact):
        # Fast exact-safe check using 18-digit floor bounds; falls back to exact rle near boundary
        mn, md = mult_f.numerator, mult_f.denominator
        if (x_sc + 1) * md <= y_sc * mn:
            return True
        if x_sc * md > (y_sc + 1) * mn:
            return False
        return rle(x_exact, rmul((mn, md), y_exact))

    containment_grid = {}
    for lbl, mult in SAFETY_GRID:
        containment_grid[lbl] = {
            "lin_F28_pade_contained": sum(
                1 for r in rows_list
                if fast_le_scaled(r["sc_cache"]["lin0"], r["sc_cache"]["lin0_pade"], mult, r["linear_zero"], r["lin0_L2_F28_pade"])
            ),
            "lin_const_contained": sum(
                1 for r in rows_list
                if fast_le_scaled(r["sc_cache"]["lin0"], r["sc_cache"]["lin0_const"], mult, r["linear_zero"], r["lin0_L2_const"])
            ),
            "pair_M3_cof_pade_contained": sum(
                1 for r in rows_list
                if fast_le_scaled(r["sc_cache"]["pair0"], r["sc_cache"]["pair0_pade"], mult, r["pair_zero"], r["pair0_M3_cof_pade"])
            ),
            "pair_M3_raw_contained": sum(
                1 for r in rows_list
                if fast_le_scaled(r["sc_cache"]["pair0"], r["sc_cache"]["pair0_raw"], mult, r["pair_zero"], r["pair0_M3_raw"])
            ),
        }

    l3_summary = {}
    for wkey, _, _ in W_SPEC:
        l3_summary[wkey] = {
            "exact_over_lin0": mm_mean_dec([rdiv(r["lin0_L3_exact"][wkey], r["linear_zero"]) for r in rows_list], 4),
            "sym_over_lin0": mm_mean_dec([rdiv(r["lin0_L3_sym"][wkey], r["linear_zero"]) for r in rows_list], 4),
            "by_band_exact_over_lin0": {
                b: mm_mean_dec(
                    [rdiv(r["lin0_L3_exact_band"][wkey][b], r["lin0_band"][b]) for r in rows_list if r["lin0_band"][b] > 0],
                    4,
                )
                for b in bands
            },
            "by_band_sym_over_lin0": {
                b: mm_mean_dec(
                    [rdiv(r["lin0_L3_sym_band"][wkey][b], r["lin0_band"][b]) for r in rows_list if r["lin0_band"][b] > 0],
                    4,
                )
                for b in bands
            },
            "by_band_t_ge1_q_cnt": {
                b: mm_mean_dec([r["L3_t_ge1_band"][wkey][b] for r in rows_list], 2)
                for b in bands
            },
        }

    return {
        "count": len(rows_list),
        "s_over_sq": mm_mean_dec([r["s_over_sq"] for r in rows_list], 6),
        "D_max": max(r["D"] for r in rows_list),
        "D_gt_0_count": sum(1 for r in rows_list if r["D"] > 0),
        "D_eq_2_count": sum(1 for r in rows_list if r["D"] == 2),
        # Exp 1 linearZero
        "linear_zero": mm_mean_dec([r["linear_zero"] for r in rows_list], 6),
        "Q_over_s": mm_mean_dec([r["Q_over_s"] for r in rows_list], 6),
        "lin0_over_Q_over_s": mm_mean_dec([r["lin0_over_Q_over_s"] for r in rows_list], 6),
        "lin0_band_share": {
            b: mm_mean_dec([rdiv(r["lin0_band"][b], r["linear_zero"]) for r in rows_list], 6)
            for b in bands
        },
        "L1_naive": mm_mean_dec([r["lin0_L1_naive"] for r in rows_list], 6),
        "L1_over_lin0": mm_mean_dec([r["r_L1_over_lin0"] for r in rows_list], 6),
        "L1_bandS_over_lin0_bandS": mm_mean_dec(
            [rdiv(r["lin0_L1_band"]["S"], r["lin0_band"]["S"]) for r in rows_list if r["lin0_band"]["S"] > 0],
            4,
        ),
        "L2_F28_pade": mm_mean_dec([r["lin0_L2_F28_pade"] for r in rows_list], 6),
        "lin0_over_L2_F28_pade": mm_mean_dec([r["r_lin0_over_L2_pade"] for r in rows_list], 6),
        "lin0_over_L2_const": mm_mean_dec([r["r_lin0_over_L2_const"] for r in rows_list], 6),
        "L2_pade_over_emp_F28": mm_mean_dec([r["r_L2_pade_over_emp"] for r in rows_list], 6),
        "lin0_band_over_L2_pade": {
            b: mm_mean_dec(
                [rdiv(r["lin0_band"][b], r["lin0_L2_F28_pade_band"][b]) for r in rows_list if r["lin0_L2_F28_pade_band"][b] > 0],
                6,
            )
            for b in bands
        },
        "L3_163": l3_summary,
        "L4_m0_frac": mm_mean_dec([r["L4_m0_frac"] for r in rows_list], 6),
        "L4_m1_frac": mm_mean_dec([r["L4_m1_frac"] for r in rows_list], 6),
        "L4_m2_gpf_dbl_frac": mm_mean_dec([r["L4_m2_frac"] for r in rows_list], 6),
        "L4_m2_gpf_dbl_cnt": mm_mean_dec([r["L4_m2_cnt"] for r in rows_list], 2),
        "L4_lin0_m2_share": mm_mean_dec([r["L4_lin0_m2_share"] for r in rows_list], 6),
        "L4_w_ext_good_min": min(r["L4_w_ext_good"] for r in rows_list),
        # Exp 2 pairZero & M3_cof_pade & AlphaZero
        "pair_zero": mm_mean_dec([r["pair_zero"] for r in rows_list], 6),
        "T_over_M3_raw": mm_mean_dec([r["r_T_over_M3_raw"] for r in rows_list], 6),
        "T_over_M3_emp_cof": mm_mean_dec([r["r_T_over_M3_emp_cof"] for r in rows_list], 6),
        "T_over_M3_cof_pade": mm_mean_dec([r["r_T_over_M3_cof_pade"] for r in rows_list], 6),
        "T_over_M3_Icof_pade": mm_mean_dec([r["r_T_over_M3_Icof_pade"] for r in rows_list], 6),
        "M3_cof_pade_over_emp_cof": mm_mean_dec([r["r_M3_pade_over_emp"] for r in rows_list], 6),
        "M3_raw_band_agg": {
            b: ratio_int_over_sc(sum(r["band_T"][b] for r in rows_list), sum_sc(r["M3_avg_band"][b] for r in rows_list), 6)
            for b in bands
        },
        "M3_cof_pade_band_agg": {
            b: ratio_int_over_sc(sum(r["band_T"][b] for r in rows_list), sum_sc(r["M3_cof_pade_band"][b] for r in rows_list), 6)
            for b in bands
        },
        "M3_raw_kbin_agg": {
            kb: ratio_int_over_sc(sum(r["S_kbin"][kb] for r in rows_list), sum_sc(r["M3_avg_kbin"][kb] for r in rows_list), 6)
            for kb in kbins
        },
        "M3_cof_pade_kbin_agg": {
            kb: ratio_int_over_sc(sum(r["S_kbin"][kb] for r in rows_list), sum_sc(r["M3_cof_pade_kbin"][kb] for r in rows_list), 6)
            for kb in kbins
        },
        "containment_grid": containment_grid,
        "alpha0_actual_h": mm_mean_dec([r["alpha0_actual_h"] for r in rows_list], 6),
        "alpha0_actual_h_pass": sum(1 for r in rows_list if rlt(r["alpha0_actual_h"], 1)),
        "a0_envA_h": mm_mean_dec([r["a0_envA_h"] for r in rows_list], 6),
        "a0_envA_h_pass": sum(1 for r in rows_list if rlt(r["a0_envA_h"], 1)),
        "a0_envB_h": mm_mean_dec([r["a0_envB_h"] for r in rows_list], 6),
        "a0_envB_h_pass": sum(1 for r in rows_list if rlt(r["a0_envB_h"], 1)),
        "a0_envC1_h": mm_mean_dec([r["a0_envC1_h"] for r in rows_list], 6),
        "a0_envC1_h_pass": sum(1 for r in rows_list if rlt(r["a0_envC1_h"], 1)),
        "a0_envC1_contained_and_pass": sum(1 for r in rows_list if r["env_C1_contained"] and rlt(r["a0_envC1_h"], 1)),
        "a0_envC2_h": mm_mean_dec([r["a0_envC2_h"] for r in rows_list], 6),
        "a0_envC2_h_pass": sum(1 for r in rows_list if rlt(r["a0_envC2_h"], 1)),
        "a0_envC2_contained_and_pass": sum(1 for r in rows_list if r["env_C2_contained"] and rlt(r["a0_envC2_h"], 1)),
        "a0_envC3_h": mm_mean_dec([r["a0_envC3_h"] for r in rows_list], 6),
        "a0_envC3_h_pass": sum(1 for r in rows_list if rlt(r["a0_envC3_h"], 1)),
        "a0_envC3_contained_and_pass": sum(1 for r in rows_list if r["env_C3_contained"] and rlt(r["a0_envC3_h"], 1)),
        # Exp 3 Covariant vs AlphaZero
        "L_D_actual_over_F28_lo": mm_mean_dec([r["L_D_actual_over_F28_lo"] for r in rows_list], 6),
        "L_D_ge_100pct_F28_lo": sum(1 for r in rows_list if rge(r["L_D_actual"], r["L_D_F28_lo"])),
        "L_D_ge_90pct_F28_lo": sum(1 for r in rows_list if rge(r["L_D_actual"], rmul((9, 10), r["L_D_F28_lo"]))),
        "L_D_ge_75pct_F28_lo": sum(1 for r in rows_list if rge(r["L_D_actual"], rmul((3, 4), r["L_D_F28_lo"]))),
        "L_D_ge_50pct_F28_lo": sum(1 for r in rows_list if rge(r["L_D_actual"], rmul((1, 2), r["L_D_F28_lo"]))),
        "abs_LS_actual_over_F28_hi": mm_mean_dec([r["abs_LS_actual_over_F28_hi"] for r in rows_list], 6),
        "abs_LS_le_110pct_F28_hi": sum(1 for r in rows_list if rle(r["abs_L_S_actual"], rmul((11, 10), r["abs_L_S_F28_hi"]))),
        "cov_C0_no_LD": mm_mean_dec([r["cov_C0_no_LD"] for r in rows_list], 6),
        "cov_C0_no_LD_pass": sum(1 for r in rows_list if rlt(r["cov_C0_no_LD"], 1)),
        "cov_C1_half_LD": mm_mean_dec([r["cov_C1_half_LD"] for r in rows_list], 6),
        "cov_C1_half_LD_pass": sum(1 for r in rows_list if rlt(r["cov_C1_half_LD"], 1)),
        "cov_C2_3q_LD": mm_mean_dec([r["cov_C2_3q_LD"] for r in rows_list], 6),
        "cov_C2_3q_LD_pass": sum(1 for r in rows_list if rlt(r["cov_C2_3q_LD"], 1)),
        "cov_C3_90_LD": mm_mean_dec([r["cov_C3_90_LD"] for r in rows_list], 6),
        "cov_C3_90_LD_pass": sum(1 for r in rows_list if rlt(r["cov_C3_90_LD"], 1)),
        "cov_C4_oracle_LD": mm_mean_dec([r["cov_C4_oracle_LD"] for r in rows_list], 6),
        "cov_C4_oracle_LD_pass": sum(1 for r in rows_list if rlt(r["cov_C4_oracle_LD"], 1)),
        # Exp 4 EFT-OFF Ablations
        "off1_M3_raw_underestimate_cnt": sum(1 for r in rows_list if rlt(r["M3_pred_avg"], r["T"])),
        "off2_M1b_over_pronic_budget": mm_mean_dec([r["M1b_over_pronic_budget"] for r in rows_list], 6),
        "off2_M1b_pronic_budget_pass": sum(1 for r in rows_list if rlt(r["M1b_over_pronic_budget"], 1)),
        "off2_M1b_a0_h": mm_mean_dec([r["a0_off2_M1b_h"] for r in rows_list], 6),
        "off2_M1b_a0_h_pass": sum(1 for r in rows_list if rlt(r["a0_off2_M1b_h"], 1)),
        "off3_naive_actual_a0_h": mm_mean_dec([r["a0_off3_naive_actual_h"] for r in rows_list], 6),
        "off3_naive_actual_a0_h_pass": sum(1 for r in rows_list if rlt(r["a0_off3_naive_actual_h"], 1)),
        "off3_naive_pade_a0_h": mm_mean_dec([r["a0_off3_naive_pade_h"] for r in rows_list], 6),
        "off3_naive_pade_a0_h_pass": sum(1 for r in rows_list if rlt(r["a0_off3_naive_pade_h"], 1)),
    }


def analyze_contrast_pairs(rows_list, label):
    by_E = {r["E"]: r for r in rows_list}
    pairs_6 = []
    pairs_12 = []
    for r in sorted(rows_list, key=lambda x: x["E"]):
        E = r["E"]
        for step, bucket in ((6, pairs_6), (12, pairs_12)):
            E2 = E + step
            if E2 in by_E and by_E[E2]["C3"] == r["C3"]:
                r2 = by_E[E2]
                bucket.append({
                    "E": E,
                    "E_next": E2,
                    "step": step,
                    "C3": r["C3"],
                    "class_pair": f"{r['class']}->{r2['class']}",
                    "MUR_pair": f"{r['MUR']}->{r2['MUR']}",
                    "s_pair": [r["s"], r2["s"]],
                    "D_pair": [r["D"], r2["D"]],
                    "lin0_over_F28_pair": [
                        dec(r["r_lin0_over_L2_pade"], 6),
                        dec(r2["r_lin0_over_L2_pade"], 6),
                    ],
                    "T_over_M3_cof_pade_pair": [
                        dec(r["r_T_over_M3_cof_pade"], 6),
                        dec(r2["r_T_over_M3_cof_pade"], 6),
                    ],
                    "a0_envC1_h_pair": [dec(r["a0_envC1_h"], 6), dec(r2["a0_envC1_h"], 6)],
                    "a0_envC2_h_pair": [dec(r["a0_envC2_h"], 6), dec(r2["a0_envC2_h"], 6)],
                    "both_C1_pass": bool(
                        r["env_C1_contained"] and rlt(r["a0_envC1_h"], 1)
                        and r2["env_C1_contained"] and rlt(r2["a0_envC1_h"], 1)
                    ),
                    "both_C2_pass": bool(
                        r["env_C2_contained"] and rlt(r["a0_envC2_h"], 1)
                        and r2["env_C2_contained"] and rlt(r2["a0_envC2_h"], 1)
                    ),
                })
    return {
        "label": label,
        "count": len(rows_list),
        "pairs_plus6_count": len(pairs_6),
        "pairs_plus12_count": len(pairs_12),
        "pairs_plus6": pairs_6,
        "pairs_plus12": pairs_12,
    }


def render_row(r):
    bands = ("D", "T", "S")
    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    return {
        "E": r["E"],
        "class": r["class"],
        "MUR": r["MUR"],
        "C3": r["C3"],
        "p0": r["p0"],
        "P2": r["P2"],
        "sq": r["sq"],
        "s": r["s"],
        "P_card": r["P_card"],
        "Q_card": r["Q_card"],
        "Qdiv": r["Qdiv"],
        "D": r["D"],
        "s_over_sq": dec(r["s_over_sq"], 9),
        "two_s_over_sq": dec(r["two_s_over_sq"], 9),
        "one_minus_D_over_s_sq": dec(r["one_minus_D_over_s_sq"], 9),
        "H": qrec(r["H"]),
        "h_pronic": qrec(r["h_pronic"]),
        "T": r["T"],
        "L": r["L"],
        "TL": r["TL"],
        "sum_nr": r["sum_nr"],
        "sum_qnr": r["sum_qnr"],
        "sum_qnr2": r["sum_qnr2"],
        "alpha0_actual_H": qrec(r["alpha0_actual_H"]),
        "alpha0_actual_h": qrec(r["alpha0_actual_h"]),
        "cov_pronic_gram_ratio": qrec(r["cov_pronic_gram_ratio"]),
        "exp1_linear_zero": {
            "linear_zero": qrec(r["linear_zero"]),
            "Q_over_s": qrec(r["Q_over_s"]),
            "lin0_over_Q_over_s": dec(r["lin0_over_Q_over_s"], 9),
            "by_band": {
                b: {
                    "q_cnt": r["band_q_cnt"][b],
                    "actual": dec(r["lin0_band"][b], 9),
                    "L1_naive": dec(r["lin0_L1_band"][b], 9),
                    "L2_F28_pade": dec(r["lin0_L2_F28_pade_band"][b], 9),
                    "actual_over_L2_pade": dec(rdiv(r["lin0_band"][b], r["lin0_L2_F28_pade_band"][b]), 9),
                }
                for b in bands
            },
            "L1_naive": qrec(r["lin0_L1_naive"]),
            "L1_over_lin0": dec(r["r_L1_over_lin0"], 9),
            "L2_F28_pade": qrec(r["lin0_L2_F28_pade"]),
            "L2_const": qrec(r["lin0_L2_const"]),
            "L2_emp_F28": qrec(r["lin0_emp_F28"]),
            "lin0_over_L2_F28_pade": dec(r["r_lin0_over_L2_pade"], 9),
            "lin0_over_L2_const": dec(r["r_lin0_over_L2_const"], 9),
            "L3_163": {
                wkey: {
                    "exact": dec(r["lin0_L3_exact"][wkey], 9),
                    "sym": dec(r["lin0_L3_sym"][wkey], 9),
                    "exact_over_lin0": dec(rdiv(r["lin0_L3_exact"][wkey], r["linear_zero"]), 6),
                    "sym_over_lin0": dec(rdiv(r["lin0_L3_sym"][wkey], r["linear_zero"]), 6),
                    "t_ge1_band": r["L3_t_ge1_band"][wkey],
                    "band_exact_over_lin0": {
                        b: dec(rdiv(r["lin0_L3_exact_band"][wkey][b], r["lin0_band"][b]), 6)
                        for b in bands
                    },
                }
                for wkey, _, _ in W_SPEC
            },
            "L4_dual_incidence": {
                "m0_cnt": r["L4_m0_cnt"],
                "m1_cnt": r["L4_m1_cnt"],
                "m2_gpf_dbl_cnt": r["L4_m2_cnt"],
                "w_ext_good": r["L4_w_ext_good"],
                "m0_frac": dec(r["L4_m0_frac"], 9),
                "m1_frac": dec(r["L4_m1_frac"], 9),
                "m2_gpf_dbl_frac": dec(r["L4_m2_frac"], 9),
                "lin0_m1_share": dec(r["L4_lin0_m1_share"], 9),
                "lin0_m2_share": dec(r["L4_lin0_m2_share"], 9),
                "double_coinc_viol": r["L4_double_coinc_viol"],
            },
        },
        "exp2_pair_and_alpha0": {
            "pair_zero": qrec(r["pair_zero"]),
            "pair0_M3_raw": qrec(r["pair0_M3_raw"]),
            "pair0_M3_emp_cof": qrec(r["pair0_M3_emp_cof"]),
            "pair0_M3_cof_pade_dec": dec(r["pair0_M3_cof_pade"], 12),
            "M3_cof_pade": qrec(r["M3_cof_pade"]),
            "pair0_M3_Icof_pade": qrec(r["pair0_M3_Icof_pade"]),
            "T_over_M3_raw": dec(r["r_T_over_M3_raw"], 9),
            "T_over_M3_emp_cof": dec(r["r_T_over_M3_emp_cof"], 9),
            "T_over_M3_cof_pade": dec(r["r_T_over_M3_cof_pade"], 9),
            "T_over_M3_Icof_pade": dec(r["r_T_over_M3_Icof_pade"], 9),
            "by_band_T_over_M3_cof_pade": {
                b: dec(rdiv(r["band_T"][b], r["M3_cof_pade_band"][b]), 9)
                for b in bands
            },
            "by_kbin_T_over_M3_cof_pade": {
                kb: dec(rdiv(r["S_kbin"][kb], r["M3_cof_pade_kbin"][kb]), 9)
                for kb in kbins
            },
            "a0_envA_h": dec(r["a0_envA_h"], 9),
            "a0_envB_h": dec(r["a0_envB_h"], 9),
            "a0_envC1_h": dec(r["a0_envC1_h"], 9),
            "env_C1_contained": r["env_C1_contained"],
            "a0_envC2_h": dec(r["a0_envC2_h"], 9),
            "env_C2_contained": r["env_C2_contained"],
            "a0_envC3_h": dec(r["a0_envC3_h"], 9),
            "env_C3_contained": r["env_C3_contained"],
        },
        "exp3_covariant_vs_alpha0": {
            "L_D_actual": r["L_D_actual"],
            "L_T_actual": r["L_T_actual"],
            "abs_L_S_actual": r["abs_L_S_actual"],
            "L_D_F28_lo": qrec(r["L_D_F28_lo"]),
            "abs_L_S_F28_hi": qrec(r["abs_L_S_F28_hi"]),
            "L_D_actual_over_F28_lo": dec(r["L_D_actual_over_F28_lo"], 9),
            "abs_LS_actual_over_F28_hi": dec(r["abs_LS_actual_over_F28_hi"], 9),
            "cov_C0_no_LD": dec(r["cov_C0_no_LD"], 9),
            "cov_C1_half_LD": dec(r["cov_C1_half_LD"], 9),
            "cov_C2_3q_LD": dec(r["cov_C2_3q_LD"], 9),
            "cov_C3_90_LD": dec(r["cov_C3_90_LD"], 9),
            "cov_C4_oracle_LD": dec(r["cov_C4_oracle_LD"], 9),
        },
        "exp4_ablation": {
            "off1_T_over_M3_raw": dec(r["r_T_over_M3_raw"], 9),
            "off2_M1b_over_pronic_budget": dec(r["M1b_over_pronic_budget"], 9),
            "off2_M1b_a0_h": dec(r["a0_off2_M1b_h"], 9),
            "off3_naive_actual_a0_h": dec(r["a0_off3_naive_actual_h"], 9),
            "off3_naive_pade_a0_h": dec(r["a0_off3_naive_pade_h"], 9),
        },
    }


def build_headline_entry(r):
    return {
        "E": r["E"],
        "C3": r["C3"],
        "p0": r["p0"],
        "s": r["s"],
        "P_card": r["P_card"],
        "Q_card": r["Q_card"],
        "D": r["D"],
        "T": r["T"],
        "L": r["L"],
        "TL": r["TL"],
        "sum_nr": r["sum_nr"],
        "sum_qnr": r["sum_qnr"],
        "sum_qnr2": r["sum_qnr2"],
        "H_sha": fsha(r["H"]),
        "h_pronic_sha": fsha(r["h_pronic"]),
        "linear_zero_exact": fstr(r["linear_zero"]),
        "pair_zero_exact": fstr(r["pair_zero"]),
        "alpha0_actual_h_sha": fsha(r["alpha0_actual_h"]),
        "lin0_L1_naive_exact": fstr(r["lin0_L1_naive"]),
        "lin0_L2_F28_pade_sha": fsha(r["lin0_L2_F28_pade"]),
        "lin0_L2_const_exact": fstr(r["lin0_L2_const"]),
        "M3_cof_pade_sha": fsha(r["M3_cof_pade"]),
        "a0_envC1_h_dec": dec(r["a0_envC1_h"], 12),
        "a0_envC2_h_dec": dec(r["a0_envC2_h"], 12),
        "L4_m0_m1_m2_good": [r["L4_m0_cnt"], r["L4_m1_cnt"], r["L4_m2_cnt"], r["L4_w_ext_good"]],
    }


def main():
    unique_E, groups = build_target_suite()
    max_sq = max(isqrt(E + 12) for E in unique_E)
    bank = promote_bank(max_sq)
    facs, prims = build_factorial_primorial_marks(max_sq, bank)

    raw_by_E = {}
    for E in unique_E:
        raw_by_E[E] = analyze_target(E, bank, facs, prims)

    def pick(names):
        return [raw_by_E[E] for E in names]

    # Bit-for-bit Survey-1 (v3.35A) overlap cross-verification (48/48 targets)
    v335a_verified = 0
    v335a_ok = True
    if V335A_RECEIPT.is_file():
        v1_data = json.loads(V335A_RECEIPT.read_text(encoding="utf-8"))
        v1_by_E = {row["E"]: row for row in v1_data["headline"]}
        for E in groups["overlap48"]:
            if E not in v1_by_E:
                v335a_ok = False
                continue
            vrow = v1_by_E[E]
            r = raw_by_E[E]
            ok_e = (
                r["C3"] == vrow["C3"]
                and r["p0"] == vrow["p0"]
                and r["s"] == vrow["s"]
                and r["P_card"] == vrow["P_card"]
                and r["Q_card"] == vrow["Q_card"]
                and r["D"] == vrow["D"]
                and r["T"] == vrow["T"]
                and r["L"] == vrow["L"]
                and r["TL"] == vrow["TL"]
                and r["sum_nr"] == vrow["sum_nr"]
                and r["sum_qnr"] == vrow["sum_qnr"]
                and r["sum_qnr2"] == vrow["sum_qnr2"]
                and fsha(r["H"]) == vrow["H_sha"]
                and fsha(r["h_pronic"]) == vrow["h_pronic_sha"]
                and fstr(r["linear_zero"]) == vrow["linear_zero_exact"]
                and fstr(r["pair_zero"]) == vrow["pair_zero_exact"]
                and fsha(r["alpha0_actual_H"]) == vrow["alpha0_lean_exactH_sha"]
                and fsha(r["alpha0_actual_h"]) == vrow["alpha0_lean_pronic_sha"]
                and fsha(r["M3_pred_avg"]) == vrow["M3_pred_avg_sha"]
                and fsha(r["M3_pred_exP"]) == vrow["M3_pred_exP_sha"]
                and fsha(r["M1b_pred_avg"]) == vrow["M1b_pred_avg_sha"]
            )
            if ok_e:
                v335a_verified += 1
            else:
                v335a_ok = False
        tick("v335a_exact_overlap_checks", v335a_verified)
    else:
        v335a_ok = False

    # EXT-03 Pade vs 3-term atanh spot comparison on 5 anchor integers
    ext03_log_spot = []
    for x in (1009, 31622, 10 ** 6, 10 ** 9, 2 ** 30):
        pl, ph = ln_pade_bounds(x)
        al, ah = ln_at3_bounds(x)
        ext03_log_spot.append({
            "x": x,
            "pade_lo": dec(pl, 9),
            "pade_hi": dec(ph, 9),
            "at3_lo": dec(al, 9),
            "at3_hi": dec(ah, 9),
            "pade_width": dec(ph - pl, 9),
            "at3_width": dec(ah - al, 9),
        })

    summaries = {}
    for gname, elist in groups.items():
        rs = pick(elist)
        summaries[gname] = summarize_group(rs)
        a1 = [r for r in rs if r["MUR"] == "A1"]
        a23 = [r for r in rs if r["MUR"] != "A1"]
        if a1 and a23:
            summaries[f"{gname}_A1"] = summarize_group(a1)
            summaries[f"{gname}_A2A3"] = summarize_group(a23)

    contrast_reports = {
        "rung_5e8": analyze_contrast_pairs(pick(groups["rung_5e8_contrast"]), "5e8 rung (C3=793)"),
        "rung_1e9": analyze_contrast_pairs(pick(groups["rung_1e9_contrast"]), "1e9 rung (C3=1000)"),
    }

    all_rows = pick(unique_E)
    past_rows = pick(groups["past_223M_all60"])
    headline = [build_headline_entry(r) for r in all_rows]
    headline_sha = hashlib.sha256(
        json.dumps(headline, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    checks = {
        "v335a_overlap_48_exact_match": bool(v335a_ok and v335a_verified == 48),
        "all_72_unique_targets": len(unique_E) == 72,
        "all_72_D_le_2_unconditional": all(r["D"] <= 2 for r in all_rows),
        "adversarial_D_eq_2_witnessed": sum(1 for r in all_rows if r["D"] == 2) >= 3,
        "all_72_zero_double_coincidence": all(r["L4_double_coinc_viol"] == 0 for r in all_rows),
        "all_72_w_ext_ge_1": all(r["L4_w_ext_good"] >= 1 for r in all_rows),
        "all_72_alpha0_actual_pronic_pass": all(rlt(r["alpha0_actual_h"], 1) for r in all_rows),
        "all_60_past_223M_envC1_a0_pass": all(rlt(r["a0_envC1_h"], 1) for r in past_rows),
        "all_72_envC2_a0_pass": all(rlt(r["a0_envC2_h"], 1) for r in all_rows),
    }

    receipt = {
        "suite": "P3-GB-EXCESS-SURVEY-2",
        "version": "v3.35B",
        "lab": "v3_35B_Goldbach_Excess_Survey2_Lab",
        "unique_target_count": len(unique_E),
        "overlap48_count": len(groups["overlap48"]),
        "adv24_count": len(groups["adv24"]),
        "past_223M_count": len(past_rows),
        "lean_floor": 223_093_290,
        "dynamic_prime_bank_limit": max_sq,
        "ext03_pure_q_constants": {
            "L2_LO": fstr(L2_LO),
            "L2_HI": fstr(L2_HI),
            "ONE_PLUS_L2_LO": fstr(ONE_PLUS_L2_LO),
            "ONE_PLUS_L2_HI": fstr(ONE_PLUS_L2_HI),
            "LN32_PADE_LO": fstr(LN32_PADE_LO),
            "LN32_AT3_LO": fstr(LN32_AT3_LO),
            "I_LIN_SUP_PADE": fstr(I_LIN_SUP_PADE),
            "I_LIN_SUP_PADE_dec": dec(I_LIN_SUP_PADE, 12),
            "I_COF_PADE": fstr(I_COF_PADE),
            "I_COF_PADE_dec": dec(I_COF_PADE, 12),
            "I_COF_AT3": fstr(I_COF_AT3),
            "I_COF_AT3_dec": dec(I_COF_AT3, 12),
            "I_LIN_HARM_PADE": fstr(I_LIN_HARM_PADE),
            "I_LIN_HARM_PADE_dec": dec(I_LIN_HARM_PADE, 12),
            "spot_comparison": ext03_log_spot,
        },
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "v335a_overlap_verified_count": v335a_verified,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "contrast_reports": contrast_reports,
        "summaries": summaries,
        "rows": [render_row(r) for r in all_rows],
        "headline": headline,
        "headline_sha256": headline_sha,
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"all_checks_ok={receipt['all_checks_ok']} unique={len(unique_E)} past223M={len(past_rows)} v335a_match={v335a_verified}/48")
    print("checks:", json.dumps(checks))
    print("headline_sha256:", headline_sha)
    print("receipt_file_sha256:", file_sha)
    print("receipt_bytes:", len(payload))
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
