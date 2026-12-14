#!/usr/bin/env python3
"""P3-GB-EXCESS-SURVEY-1 (v3.35A) -- Goldbach GB-SEAM-KAPPA Overlapping Survey 1 of 3.

Centered Pair-Excess q-Band Anatomy, M3 Clip/Cofactor Defect Diagnosis,
Covariant vs alpha=0 Receiver Overlap, and EFT-ON vs EFT-OFF Ablation (10^4 -> 10^9).

Pure Python 3 stdlib, exact int / Fraction arithmetic, ZERO floats anywhere.
Strict NFF-LAW-2c / EFT compliance (no gcd, no probabilistic primality, no flat lpf/spf,
no variable-step slices, no CSV).

Compiled Lean 4.36 definitions mirrored verbatim (read-only):
  - extremisCarrierV E              (GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean)
  - extremisLateUnshieldedBank E    (GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - extremisDivisorHits E           (GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - weightedGramEnergyRat S E Q     (GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - pronic, pronicFloor, pronicWeight, pronicHarmonicUpper
                                    (PronicPairBudget/PronicRungBracket.lean)
  - pairMassRat, diagRat, offDiagRat, marginRat, budgetAt, pairBudgetRat, pronicPairBudgetRat
                                    (PronicPairBudget/ExtremisPairBudget.lean)
  - P_ext, residueAverageRat        (PronicPairBudget/ResidueAverageDecoupling.lean)
  - carrierDensity, scaledAverage, actualMass, pronicHead, same_rung_obstruction
                                    (PronicPairBudget/GoldbachPronicPairBudgetCapstone.lean)
  - armFirstMoment, covariantExcessRat, covariantCeilingRat, pronicCeiling, pronicExcess,
    covariant_gram_identity, pronic_covariant_slack, obstructed_rung_exact_test
                                    (Covariant163/CovariantPairExcessCapstone.lean)
  - pairFactorQ, stepFactor         (Covariant163/SignedPairFactorCancellation.lean,
                                     OversizedPrimeDamping.lean)
  - linearZero, pairZero, AlphaZero, v331_goldbach_alpha0_cs_receiver
                                    (PairedContinuation/GoldbachAlphaZeroCS.lean)
"""

import hashlib
import json
import sys
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

LAB = Path(__file__).resolve().parent
RECEIPT = LAB / "receipt_gb_excess_survey1.json"

MUR = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}
OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def dec(fr, digits=12):
    """Exact Fraction -> truncated fixed-precision decimal string (pure integer arithmetic)."""
    if fr is None:
        return None
    f = Fraction(fr)
    sign = "-" if f < 0 else ""
    n = abs(f.numerator)
    d = f.denominator
    scale = 10 ** digits
    whole, _ = divmod(n * scale, d)
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def fstr(fr):
    """Exact Fraction -> reduced 'num/den' string."""
    if fr is None:
        return None
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


def fsha(fr):
    """Full SHA-256 of canonical exact reduced 'hex_num/hex_den' representation (O(D), bit-exact)."""
    if fr is None:
        return None
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def qrec(fr, digits=12, include_exact_if_short=True):
    """Compact exact-rational JSON record: decimal string + full SHA-256 of exact reduced fraction."""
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
    """Fail-closed recursive guard ensuring zero float objects in serialized JSON."""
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
    """Exact binary-splitting sum of (num, den) integer pairs -> Fraction (zero gcd loops)."""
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


def harmonic_exact(Q):
    """Exact harmonicSumRat Q = sum_{q in Q} 1/q via binary splitting."""
    tick("harmonic_exact_evals")
    return sum_pairs_bs([(1, q) for q in Q])


# --- Literal Lean PronicRungBracket.lean definitions -----------------------------

def build_factorial_primorial_marks(limit, bank):
    """Exact flexp(flog q) and pexp(plog q) lookup tables up to limit."""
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
    """Exact denominator of Lean pronicWeight q = min(1/flexp(flog q), 1/pexp(plog q), 1/pronic(pronicFloor q))."""
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    pronic_val = pf * (pf + 1)
    fi = bisect_right(facs, q) - 1
    pi = bisect_right(prims, q) - 1
    return max(facs[fi], prims[pi], pronic_val)


def pronic_harmonic_upper(Q, facs, prims):
    """Exact Lean pronicHarmonicUpper Q = sum_{q in Q} pronicWeight q."""
    tick("pronic_harmonic_upper_evals")
    return sum_pairs_bs([(1, pronic_anchor_denom(q, facs, prims)) for q in Q])


# --- Pure-Prime-Bank LCM (zero math.gcd, zero Euclidean while) -------------------

def bank_lcm(nums, bank):
    """Exact LCM of positive integers <= max(bank)^2 using prime-bank factorization only."""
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
    """Exact C3-rough block P_ext E on [7, p0^2) with first-owner conservation."""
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
        # Odd-compressed bitmask: odd x -> bit (x - 1) >> 1 (every x in P is odd since 2 in head)
        mask_odd = 0
        for x in P:
            assert (x & 1) == 1
            mask_odd |= 1 << ((x - 1) >> 1)
        P_BLOCK_CACHE[key] = (P, is_rough, mask_odd)
    return P_BLOCK_CACHE[key]


def build_y_rough_mask(E, P2, head):
    """Exact C3-rough mask for y = E - x indexed by x in [7, P2), with first-owner conservation."""
    is_y_rough = bytearray(b"\x01") * P2
    for a in range(min(7, P2)):
        is_y_rough[a] = 0
    owned_total = 0
    for p in head:
        # (E - x) % p == 0 iff x % p == E % p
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
    """Exact unordered pair counts cnt_P(q, k) for all q in late, even k >= 2, k*q < P2."""
    key = (c3, P2, late[-1] if late else 0)
    if key not in AVG_K_CACHE:
        per_q_k = {}
        per_q_pairsum = {}
        lim = P2 >> 1
        for q in late:
            # Difference d = k * q with k even => half-difference m = (k // 2) * q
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


# --- Exact integer-scaled M0 / M1b / M3 weight evaluation ------------------------

def build_scaled_model_weights(E, head, max_k, bank):
    """Exact scaled integer weights for M0, M1b, and M3 for all even k in [2, max_k].

    For M3:
      W_M3(k; E) = B_ge5(E) * (int_w3[k] / L_m3)
    For M1b:
      W_M1b(k; E) = int_w1b[k] / L_m1b
    Zero floats; exact algebraic equivalence checked on sample k values.
    """
    odd_act = [p for p in head if p >= 3 and E % p != 0]
    act_ge5 = [p for p in odd_act if p >= 5]
    has3 = 3 in odd_act
    act_div_k = [p for p in act_ge5 if p <= max_k]

    # Exact B_ge5(E) = prod_{p in act_ge5} ((p - 3)(p - 1)) / (p - 2)^2
    b_num = 1
    b_den = 1
    for p in act_ge5:
        b_num *= (p - 3) * (p - 1)
        b_den *= (p - 2) * (p - 2)
    B_ge5 = Fraction(b_num, b_den)

    # First pass: collect exact per-k rational multipliers (tiny denominators <= max_k^2)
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

    # Spot-check literal product equivalence
    for k_chk in (2, 6, 30, max_k - (max_k % 2)):
        if 2 <= k_chk <= max_k:
            lit3 = Fraction(1, 1)
            lit1b = Fraction(1, 1)
            for p in odd_act:
                if k_chk % p == 0:
                    lit3 *= Fraction(p - 1, p - 2)
                    lit1b *= Fraction((p - 1) * (p - 1), (p - 2) * (p - 2))
                else:
                    lit3 *= Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))
            assert B_ge5 * Fraction(int_w3[k_chk], L_m3) == lit3
            assert Fraction(int_w1b[k_chk], L_m1b) == lit1b

    tick("model_weight_tables")
    return B_ge5, L_m3, int_w3, L_m1b, int_w1b


# --- Target Suite Builder (39 v3.31 overlap + 36 high-scale past 223,093,290) ----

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

    # 1. Exact v3.31 core37
    core37 = []
    hard_by_scale = {}
    for k in range(4, 9):
        B = 10 ** k
        hs = hard_evens_at(B)
        hard_by_scale[f"1e{k}"] = hs
        core37.extend(hs)
    pow2_list = [2 ** e for e in (14, 17, 20, 23, 26)]
    adv_list = [9740646, 98624788]
    core37.extend(pow2_list)
    core37.extend(adv_list)
    assert len(core37) == 37

    # 2. Same-rung obstructed pair from v3.31 dense6
    same_rung_1e6 = [1000016, 1000172]

    # 3. High-scale extension PAST Lean floor 223,093,290
    hard_250m = hard_evens_at(250_000_000)
    hard_500m = hard_evens_at(500_000_000)
    hard_1b = hard_evens_at(1_000_000_000)
    hard_by_scale["2.5e8"] = hard_250m
    hard_by_scale["5e8"] = hard_500m
    hard_by_scale["1e9"] = hard_1b

    # 12 consecutive evens at 2.5e8 and 10^9 (includes the 6 starting at B + their direct E+12 partners!)
    consec6_250m = [250_000_000 + 2 * i for i in range(6)]
    consec12_250m = [250_000_000 + 2 * i for i in range(12)]
    consec6_1b = [1_000_000_000 + 2 * i for i in range(6)]
    consec12_1b = [1_000_000_000 + 2 * i for i in range(12)]

    # Deduplicated ordered unique list
    ordered_all = (
        core37
        + same_rung_1e6
        + hard_250m
        + consec12_250m
        + hard_500m
        + hard_1b
        + consec12_1b
    )
    unique_E = []
    seen = set()
    for E in ordered_all:
        if E not in seen:
            seen.add(E)
            unique_E.append(E)

    groups = {
        "core37": core37,
        "same_rung_1e6": same_rung_1e6,
        "overlap39": core37 + same_rung_1e6,
        "hard_1e4": hard_by_scale["1e4"],
        "hard_1e5": hard_by_scale["1e5"],
        "hard_1e6": hard_by_scale["1e6"],
        "hard_1e7": hard_by_scale["1e7"],
        "hard_1e8": hard_by_scale["1e8"],
        "hard_2.5e8": hard_250m,
        "hard_5e8": hard_500m,
        "hard_1e9": hard_1b,
        "consec6_2.5e8": consec6_250m,
        "consec12_2.5e8": consec12_250m,
        "consec6_1e9": consec6_1b,
        "consec12_1e9": consec12_1b,
        "rung_2.5e8_all": sorted(set(hard_250m) | set(consec12_250m)),
        "rung_1e9_all": sorted(set(hard_1b) | set(consec12_1b)),
        "high_scale_unique": [E for E in unique_E if E > 223_093_290],
        "all_unique": unique_E,
    }
    return unique_E, groups


# --- Per-Target Comprehensive Analysis (Experiments 1, 2, 3, 4) ------------------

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
    n_head = len(head)

    P, is_P, mask_odd = build_x_rough_block(c3, p0, head)
    is_y_rough, y_rough_total = build_y_rough_mask(E, P2, head)

    S = [x for x in P if E - x >= 2 and is_y_rough[x]]
    is_S = bytearray(P2)
    for x in S:
        is_S[x] = 1
    tick("extremisCarrierV")

    s = len(S)
    P_card = len(P)
    rho = Fraction(s, P_card)
    rho2 = rho * rho
    rho_y_global = Fraction(y_rough_total, window_len)

    # Divisor hits D = |extremisDivisorHits E|
    div_hit_set = set()
    for q in Qdiv:
        r = E % q
        start = lo + ((r - lo % q) % q)
        for x in range(start, P2, q):
            if is_S[x]:
                div_hit_set.add(x)
    D = len(div_hit_set)

    # Exact per-q hits on S, hits on P, and y-arm cofactor density rho_cof(q)
    NR = {}
    hits_S = {}
    hits_P = {}
    cof_num = {}
    cof_den = {}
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
        NR[q] = len(hs)
        hits_S[q] = hs
        hits_P[q] = hp
        cof_num[q] = yc
        cof_den[q] = yt
        tick("armRightCount")

    H = harmonic_exact(Q)
    h_pronic = pronic_harmonic_upper(Q, facs, prims)
    assert H <= h_pronic

    # =========================================================================
    # EXPERIMENT 1: Exact q-Band Variance Anatomy (Band D / T / S + Band S n_q)
    # =========================================================================
    sF = Fraction(s)
    s2 = s * s
    u_div = Fraction(D, s)

    T_total = 0
    L_total = 0
    sum_nr = 0
    sum_qnr = 0
    sum_qnr2 = 0

    bands = ("D", "T", "S")
    band_q_cnt = {b: 0 for b in bands}
    band_H_pairs = {b: [] for b in bands}
    band_T = {b: 0 for b in bands}
    band_L = {b: 0 for b in bands}
    band_TL = {b: 0 for b in bands}
    band_nr = {b: 0 for b in bands}
    band_qnr = {b: 0 for b in bands}
    band_of_q = {}

    # Band S multiplicity split: n_q = 0, 1, 2, >=3
    mult_keys = ("n0", "n1", "n2", "n3p")
    s_mult_cnt = {m: 0 for m in mult_keys}
    s_mult_H_pairs = {m: [] for m in mult_keys}
    s_mult_T = {m: 0 for m in mult_keys}
    s_mult_L = {m: 0 for m in mult_keys}
    s_mult_TL = {m: 0 for m in mult_keys}

    for q in Q:
        nq = NR[q]
        tq = q * nq * (nq - 1)
        lq = (2 * s - q) * nq
        tlq = tq - lq
        assert tlq == q * nq * nq - 2 * s * nq

        T_total += tq
        L_total += lq
        sum_nr += nq
        sum_qnr += q * nq
        sum_qnr2 += q * nq * nq

        if q <= s:
            b = "D"
        elif q <= 2 * s:
            b = "T"
        else:
            b = "S"
        band_of_q[q] = b
        band_q_cnt[b] += 1
        band_H_pairs[b].append((1, q))
        band_T[b] += tq
        band_L[b] += lq
        band_TL[b] += tlq
        band_nr[b] += nq
        band_qnr[b] += q * nq

        if b == "S":
            mk = "n0" if nq == 0 else ("n1" if nq == 1 else ("n2" if nq == 2 else "n3p"))
            s_mult_cnt[mk] += 1
            s_mult_H_pairs[mk].append((1, q))
            s_mult_T[mk] += tq
            s_mult_L[mk] += lq
            s_mult_TL[mk] += tlq

    TL_total = T_total - L_total
    band_H = {b: sum_pairs_bs(band_H_pairs[b]) for b in bands}
    band_Egram = {b: Fraction(band_TL[b]) + s2 * band_H[b] for b in bands}
    assert sum(band_H.values(), Fraction(0)) == H
    assert sum(band_T.values()) == T_total
    assert sum(band_L.values()) == L_total
    assert sum(band_TL.values()) == TL_total

    s_mult_H = {m: sum_pairs_bs(s_mult_H_pairs[m]) for m in mult_keys}
    s_mult_Egram = {m: Fraction(s_mult_TL[m]) + s2 * s_mult_H[m] for m in mult_keys}
    assert sum(s_mult_cnt.values()) == band_q_cnt["S"]
    assert sum(s_mult_H.values(), Fraction(0)) == band_H["S"]
    assert sum(s_mult_T.values()) == band_T["S"]
    assert sum(s_mult_L.values()) == band_L["S"]
    assert sum(s_mult_TL.values()) == band_TL["S"]
    assert sum(s_mult_Egram.values(), Fraction(0)) == band_Egram["S"]

    # Exact Covariant / Gram / Budget identities (Lean verbatim)
    E_gram = Fraction(TL_total) + s2 * H
    weighted_gram = Fraction(sum_qnr2, s2) - Fraction(2 * sum_nr, s) + H
    assert E_gram == s2 * weighted_gram
    assert sum(band_Egram.values(), Fraction(0)) == E_gram
    tick("covariant_gram_identity_checks")

    margin_H = 1 - H - u_div
    margin_h = 1 - h_pronic - u_div
    exactH_ceiling = s2 * (margin_H * margin_H / H - H)
    pronic_ceiling = s2 * (margin_h * margin_h / h_pronic - H)

    # Budget identities (ExtremisPairBudget.lean)
    discrep = Fraction(sum_nr, s) - H
    pair_baseline = s * (s - 1) * (H + 2 * discrep)
    diag_rat = (Fraction(sum_qnr) - 2 * sum_nr + sF * H) / s2
    off_diag_rat = weighted_gram - diag_rat
    assert s2 * off_diag_rat == Fraction(T_total) - pair_baseline
    pair_budget_H = pair_baseline + s2 * (margin_H * margin_H / H - diag_rat)
    pronic_pair_budget = pair_baseline + s2 * (margin_h * margin_h / h_pronic - diag_rat)
    assert exactH_ceiling - TL_total == pair_budget_H - T_total
    assert pronic_ceiling - TL_total == pronic_pair_budget - T_total
    tick("pronic_covariant_slack_checks")

    # =========================================================================
    # EXPERIMENT 3: Centered Covariant vs Uncentered alpha=0 Receiver Overlap
    # =========================================================================
    linear_zero = Fraction(sum_qnr, s2)
    pair_zero = Fraction(T_total, s2)
    E_zero = linear_zero + pair_zero
    assert E_zero == Fraction(sum_qnr2, s2)
    one_minus_u = 1 - u_div

    cov_exactH_gram_ratio = (H * weighted_gram) / (margin_H * margin_H) if margin_H > 0 else None
    cov_pronic_gram_ratio = (h_pronic * weighted_gram) / (margin_h * margin_h) if margin_h > 0 else None
    cov_exactH_excess_ratio = Fraction(TL_total) / exactH_ceiling if exactH_ceiling != 0 else None
    cov_pronic_excess_ratio = Fraction(TL_total) / pronic_ceiling if pronic_ceiling != 0 else None

    # Literal compiled Lean AlphaZero threshold: (1 - D/s)^2 (GoldbachAlphaZeroCS.lean L137)
    alpha0_lean_exactH_ratio = (H * E_zero) / (one_minus_u * one_minus_u) if one_minus_u > 0 else None
    alpha0_lean_pronic_ratio = (h_pronic * E_zero) / (one_minus_u * one_minus_u) if one_minus_u > 0 else None
    # Stricter centered-margin denominator comparison (1 - H - D/s)^2 and (1 - h - D/s)^2
    alpha0_strict_exactH_ratio = (H * E_zero) / (margin_H * margin_H) if margin_H > 0 else None
    alpha0_strict_pronic_ratio = (h_pronic * E_zero) / (margin_h * margin_h) if margin_h > 0 else None
    linear_over_pair_zero = (linear_zero / pair_zero) if pair_zero > 0 else None
    tick("alpha0_receiver_evals")

    # =========================================================================
    # EXPERIMENT 2: Forensic Diagnosis of M3 Underestimation
    # =========================================================================
    # #163 primorials W_0, W_1, ..., W_m
    W_list = [1]
    for p in head:
        if W_list[-1] <= window_len:
            W_list.append(W_list[-1] * p)
        else:
            break

    # Regimes for each q in Q:
    #   - Band D/T/S (already in band_of_q)
    #   - #163 k_fit(q)
    #   - #163 W_3=30 period multiplicity: multi (t>=2), single (t==1), sub (t==0)
    #   - #163 W_4=210 period multiplicity: multi (t>=2), single (t==1), sub (t==0)
    #   - Oversized head prime fraction (q*p >= p0^2): lt50, 50_75, ge75
    kfit_of_q = {}
    w3_reg_of_q = {}
    w4_reg_of_q = {}
    over_reg_of_q = {}
    for q in Q:
        kf = 0
        while kf + 1 < len(W_list) and q * W_list[kf + 1] <= window_len:
            kf += 1
        kfit_of_q[q] = kf

        t3 = window_len // (q * 30)
        w3_reg_of_q[q] = "multi_ge2" if t3 >= 2 else ("single_1" if t3 == 1 else "sub_0")
        t4 = window_len // (q * 210)
        w4_reg_of_q[q] = "multi_ge2" if t4 >= 2 else ("single_1" if t4 == 1 else "sub_0")

        # Number of head primes p with q*p < P2 (fitting single prime) vs q*p >= P2 (oversized)
        # Note Lean OversizedPrimeDamping uses p0^2 <= q*p (strictly < P2 fits)
        n_fit_p = bisect_right(head, (P2 - 1) // q)
        n_over_p = n_head - n_fit_p
        # Fraction n_over_p / n_head compared to 1/2 and 3/4 purely in integers:
        if 2 * n_over_p < n_head:
            over_reg_of_q[q] = "over_lt50"
        elif 4 * n_over_p < 3 * n_head:
            over_reg_of_q[q] = "over_50_75"
        else:
            over_reg_of_q[q] = "over_ge75"

    # Build cached Avg(P) k-counts on this rung and scaled integer model weights
    per_q_k, per_q_pairsum = get_rung_qk_counts(c3, P2, mask_odd, late)
    max_k = (P2 - 1) // late[0] if late else 2
    if max_k % 2 == 1:
        max_k -= 1
    if max_k < 2:
        max_k = 2
    B_ge5, L_m3, int_w3, L_m1b, int_w1b = build_scaled_model_weights(E, head, max_k, bank)

    # Realized S k-step bins and ExactP k-step bins + per-q exact-phase M3
    def kbin_of(k):
        return "k_le_10" if k <= 10 else ("k_11_60" if k <= 60 else "k_gt_60")

    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    S_kbin = {kb: 0 for kb in kbins}
    exP_m3_int_kbin = {kb: 0 for kb in kbins}
    exP_m3_int_band = {b: 0 for b in bands}
    exP_m3_int_w3 = {"multi_ge2": 0, "single_1": 0, "sub_0": 0}
    exP_m3_int_w4 = {"multi_ge2": 0, "single_1": 0, "sub_0": 0}
    exP_m3_int_over = {"over_lt50": 0, "over_50_75": 0, "over_ge75": 0}
    exP_m3_int_kfit = {}
    exP_m1b_int_total = 0
    on_P_total = 0
    odd_k_viol = 0
    k6_viol = 0

    # Realized actualMass split by every regime
    S_w3 = {"multi_ge2": 0, "single_1": 0, "sub_0": 0}
    S_w4 = {"multi_ge2": 0, "single_1": 0, "sub_0": 0}
    S_over = {"over_lt50": 0, "over_50_75": 0, "over_ge75": 0}
    S_kfit = {}

    # Avg(P) pair lists for exact binary-splitting sum of q * int_sum / (q - 1)
    avg_m0_pairs = []
    avg_m1b_pairs = []
    avg_m3_all_pairs = []
    avg_m3_band_pairs = {b: [] for b in bands}
    avg_m3_kbin_pairs = {kb: [] for kb in kbins}
    avg_m3_w3_pairs = {"multi_ge2": [], "single_1": [], "sub_0": []}
    avg_m3_w4_pairs = {"multi_ge2": [], "single_1": [], "sub_0": []}
    avg_m3_over_pairs = {"over_lt50": [], "over_50_75": [], "over_ge75": []}
    avg_m3_kfit_pairs = {}
    # F28 Cofactor-adjusted M3 (replaces global rho^2 by rho^2 * (rho_cof(q) / rho_y_global)^2)
    avg_m3_cof_pairs = []
    avg_m3_cof_band_pairs = {b: [] for b in bands}
    avg_m3_cof_kbin_pairs = {kb: [] for kb in kbins}

    for q in Q:
        b = band_of_q[q]
        kf = kfit_of_q[q]
        w3r = w3_reg_of_q[q]
        w4r = w4_reg_of_q[q]
        ovr = over_reg_of_q[q]
        n_nz = q - 1

        # 1. Realized S pairs on q
        xs_s = hits_S[q]
        cS = len(xs_s)
        pm_q = q * cS * (cS - 1)
        S_w3[w3r] += pm_q
        S_w4[w4r] += pm_q
        S_over[ovr] += pm_q
        S_kfit[kf] = S_kfit.get(kf, 0) + pm_q
        for i in range(cS):
            xi = xs_s[i]
            for j in range(i + 1, cS):
                kq, rem = divmod(xs_s[j] - xi, q)
                assert rem == 0
                if kq & 1:
                    odd_k_viol += 1
                if E % 3 != 0 and kq % 6 != 0:
                    k6_viol += 1
                S_kbin[kbin_of(kq)] += 2 * q

        # 2. ExactP pairs on q
        xs_p = hits_P[q]
        cP = len(xs_p)
        on_P_total += q * cP * (cP - 1)
        q_ex_m3 = 0
        q_ex_m1b = 0
        for i in range(cP):
            xi = xs_p[i]
            for j in range(i + 1, cP):
                kq, rem = divmod(xs_p[j] - xi, q)
                assert rem == 0
                w3v = 2 * q * int_w3[kq]
                q_ex_m3 += w3v
                exP_m3_int_kbin[kbin_of(kq)] += w3v
                q_ex_m1b += 2 * q * int_w1b[kq]
        exP_m3_int_band[b] += q_ex_m3
        exP_m3_int_w3[w3r] += q_ex_m3
        exP_m3_int_w4[w4r] += q_ex_m3
        exP_m3_int_over[ovr] += q_ex_m3
        exP_m3_int_kfit[kf] = exP_m3_int_kfit.get(kf, 0) + q_ex_m3
        exP_m1b_int_total += q_ex_m1b

        # 3. Avg(P) pairs on q (using cached rung counts)
        psum = per_q_pairsum[q]
        if psum:
            avg_m0_pairs.append((q * psum, n_nz))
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
            pair_entry = (q * q_m3_tot, n_nz)
            avg_m3_all_pairs.append(pair_entry)
            avg_m3_band_pairs[b].append(pair_entry)
            avg_m3_w3_pairs[w3r].append(pair_entry)
            avg_m3_w4_pairs[w4r].append(pair_entry)
            avg_m3_over_pairs[ovr].append(pair_entry)
            avg_m3_kfit_pairs.setdefault(kf, []).append(pair_entry)

            # Cofactor-adjusted per-q entry: multiply by (cof_num[q] / cof_den[q])^2
            cn2 = cof_num[q] * cof_num[q]
            cd2 = cof_den[q] * cof_den[q]
            cof_entry = (q * q_m3_tot * cn2, n_nz * cd2)
            avg_m3_cof_pairs.append(cof_entry)
            avg_m3_cof_band_pairs[b].append(cof_entry)
            for kb in kbins:
                if q_m3_kb[kb]:
                    avg_m3_kbin_pairs[kb].append((q * q_m3_kb[kb], n_nz))
                    avg_m3_cof_kbin_pairs[kb].append((q * q_m3_kb[kb] * cn2, n_nz * cd2))

    assert sum(S_kbin.values()) == T_total
    assert sum(S_w3.values()) == T_total
    assert sum(S_w4.values()) == T_total
    assert sum(S_over.values()) == T_total
    assert sum(S_kfit.values()) == T_total

    m3_scale = rho2 * B_ge5 / L_m3
    m3_cof_scale = m3_scale / (rho_y_global * rho_y_global)
    m1b_scale = rho2 / L_m1b

    avg_P_raw = sum_pairs_bs(avg_m0_pairs)
    scaled_avg = rho2 * avg_P_raw
    M0_pred_avg = scaled_avg
    M1b_pred_avg = m1b_scale * sum_pairs_bs(avg_m1b_pairs)
    M1b_pred_exP = m1b_scale * exP_m1b_int_total
    M3_pred_avg = m3_scale * sum_pairs_bs(avg_m3_all_pairs)
    M3_pred_exP = m3_scale * sum(exP_m3_int_band.values())
    M3_cof_pred_avg = m3_cof_scale * sum_pairs_bs(avg_m3_cof_pairs)

    # Decomposed M3_pred_avg & M3_pred_exP across all partitions
    M3_avg_band = {b: m3_scale * sum_pairs_bs(avg_m3_band_pairs[b]) for b in bands}
    M3_exP_band = {b: m3_scale * exP_m3_int_band[b] for b in bands}
    M3_cof_avg_band = {b: m3_cof_scale * sum_pairs_bs(avg_m3_cof_band_pairs[b]) for b in bands}
    assert sum(M3_avg_band.values(), Fraction(0)) == M3_pred_avg
    assert sum(M3_exP_band.values(), Fraction(0)) == M3_pred_exP
    assert sum(M3_cof_avg_band.values(), Fraction(0)) == M3_cof_pred_avg

    M3_avg_kbin = {kb: m3_scale * sum_pairs_bs(avg_m3_kbin_pairs[kb]) for kb in kbins}
    M3_exP_kbin = {kb: m3_scale * exP_m3_int_kbin[kb] for kb in kbins}
    M3_cof_avg_kbin = {kb: m3_cof_scale * sum_pairs_bs(avg_m3_cof_kbin_pairs[kb]) for kb in kbins}
    assert sum(M3_avg_kbin.values(), Fraction(0)) == M3_pred_avg
    assert sum(M3_exP_kbin.values(), Fraction(0)) == M3_pred_exP
    assert sum(M3_cof_avg_kbin.values(), Fraction(0)) == M3_cof_pred_avg

    M3_avg_w3 = {k: m3_scale * sum_pairs_bs(avg_m3_w3_pairs[k]) for k in ("multi_ge2", "single_1", "sub_0")}
    M3_exP_w3 = {k: m3_scale * exP_m3_int_w3[k] for k in ("multi_ge2", "single_1", "sub_0")}
    assert sum(M3_avg_w3.values(), Fraction(0)) == M3_pred_avg

    M3_avg_w4 = {k: m3_scale * sum_pairs_bs(avg_m3_w4_pairs[k]) for k in ("multi_ge2", "single_1", "sub_0")}
    M3_exP_w4 = {k: m3_scale * exP_m3_int_w4[k] for k in ("multi_ge2", "single_1", "sub_0")}
    assert sum(M3_avg_w4.values(), Fraction(0)) == M3_pred_avg

    M3_avg_over = {k: m3_scale * sum_pairs_bs(avg_m3_over_pairs[k]) for k in ("over_lt50", "over_50_75", "over_ge75")}
    M3_exP_over = {k: m3_scale * exP_m3_int_over[k] for k in ("over_lt50", "over_50_75", "over_ge75")}
    assert sum(M3_avg_over.values(), Fraction(0)) == M3_pred_avg

    kfit_keys = sorted(set(S_kfit.keys()) | set(avg_m3_kfit_pairs.keys()) | set(exP_m3_int_kfit.keys()))
    M3_avg_kfit = {kf: m3_scale * sum_pairs_bs(avg_m3_kfit_pairs.get(kf, [])) for kf in kfit_keys}
    M3_exP_kfit = {kf: m3_scale * exP_m3_int_kfit.get(kf, 0) for kf in kfit_keys}
    assert sum(M3_avg_kfit.values(), Fraction(0)) == M3_pred_avg
    tick("m3_forensic_decompositions")

    # =========================================================================
    # EXPERIMENT 4: EFT-OFF-1 (M1b), EFT-OFF-2 (Diag-only), EFT-OFF-3 (c-window)
    # =========================================================================
    diag_exactH_ratio = (H * diag_rat) / (margin_H * margin_H) if margin_H > 0 else None
    diag_pronic_ratio = (h_pronic * diag_rat) / (margin_h * margin_h) if margin_h > 0 else None

    c_lo = Fraction(T_total) / scaled_avg if scaled_avg > 0 else None
    c_hi_pronic = pronic_pair_budget / scaled_avg if scaled_avg > 0 else None
    c_hi_exactH = pair_budget_H / scaled_avg if scaled_avg > 0 else None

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
        "Q_set_hash": hashlib.sha256(",".join(str(q) for q in Q).encode("utf-8")).hexdigest(),
        "D": D,
        "rho": rho,
        "s_over_sq": Fraction(s, sq),
        "two_s_over_sq": Fraction(2 * s, sq),
        "H": H,
        "h_pronic": h_pronic,
        "h_over_H": h_pronic / H,
        "T": T_total,
        "L": L_total,
        "TL": TL_total,
        "sum_nr": sum_nr,
        "sum_qnr": sum_qnr,
        "sum_qnr2": sum_qnr2,
        "E_gram": E_gram,
        "weighted_gram": weighted_gram,
        "diag_rat": diag_rat,
        "off_diag_rat": off_diag_rat,
        "margin_H": margin_H,
        "margin_h": margin_h,
        "exactH_ceiling": exactH_ceiling,
        "pronic_ceiling": pronic_ceiling,
        "pair_budget_H": pair_budget_H,
        "pronic_pair_budget": pronic_pair_budget,
        "T_over_budget_H": Fraction(T_total) / pair_budget_H,
        "T_over_pronic_budget": Fraction(T_total) / pronic_pair_budget,
        # Experiment 1 bands
        "band_q_cnt": band_q_cnt,
        "band_H": band_H,
        "band_T": band_T,
        "band_L": band_L,
        "band_TL": band_TL,
        "band_Egram": band_Egram,
        "band_nr": band_nr,
        "band_qnr": band_qnr,
        "s_mult_cnt": s_mult_cnt,
        "s_mult_H": s_mult_H,
        "s_mult_T": s_mult_T,
        "s_mult_L": s_mult_L,
        "s_mult_TL": s_mult_TL,
        "s_mult_Egram": s_mult_Egram,
        # Experiment 2 M3 forensics
        "avg_P_raw": avg_P_raw,
        "scaled_avg": scaled_avg,
        "on_P_total": on_P_total,
        "M0_pred_avg": M0_pred_avg,
        "M1b_pred_avg": M1b_pred_avg,
        "M1b_pred_exP": M1b_pred_exP,
        "M3_pred_avg": M3_pred_avg,
        "M3_pred_exP": M3_pred_exP,
        "M3_cof_pred_avg": M3_cof_pred_avg,
        "S_kbin": S_kbin,
        "S_w3": S_w3,
        "S_w4": S_w4,
        "S_over": S_over,
        "S_kfit": S_kfit,
        "M3_avg_band": M3_avg_band,
        "M3_exP_band": M3_exP_band,
        "M3_cof_avg_band": M3_cof_avg_band,
        "M3_avg_kbin": M3_avg_kbin,
        "M3_exP_kbin": M3_exP_kbin,
        "M3_cof_avg_kbin": M3_cof_avg_kbin,
        "M3_avg_w3": M3_avg_w3,
        "M3_exP_w3": M3_exP_w3,
        "M3_avg_w4": M3_avg_w4,
        "M3_exP_w4": M3_exP_w4,
        "M3_avg_over": M3_avg_over,
        "M3_exP_over": M3_exP_over,
        "M3_avg_kfit": M3_avg_kfit,
        "M3_exP_kfit": M3_exP_kfit,
        "w3_q_cnt": {k: sum(1 for q in Q if w3_reg_of_q[q] == k) for k in ("multi_ge2", "single_1", "sub_0")},
        "w4_q_cnt": {k: sum(1 for q in Q if w4_reg_of_q[q] == k) for k in ("multi_ge2", "single_1", "sub_0")},
        "over_q_cnt": {k: sum(1 for q in Q if over_reg_of_q[q] == k) for k in ("over_lt50", "over_50_75", "over_ge75")},
        "kfit_q_cnt": {kf: sum(1 for q in Q if kfit_of_q[q] == kf) for kf in kfit_keys},
        "odd_k_viol": odd_k_viol,
        "k6_viol": k6_viol,
        # Experiment 3 receivers
        "linear_zero": linear_zero,
        "pair_zero": pair_zero,
        "E_zero": E_zero,
        "linear_over_pair_zero": linear_over_pair_zero,
        "cov_exactH_gram_ratio": cov_exactH_gram_ratio,
        "cov_pronic_gram_ratio": cov_pronic_gram_ratio,
        "cov_exactH_excess_ratio": cov_exactH_excess_ratio,
        "cov_pronic_excess_ratio": cov_pronic_excess_ratio,
        "alpha0_lean_exactH_ratio": alpha0_lean_exactH_ratio,
        "alpha0_lean_pronic_ratio": alpha0_lean_pronic_ratio,
        "alpha0_strict_exactH_ratio": alpha0_strict_exactH_ratio,
        "alpha0_strict_pronic_ratio": alpha0_strict_pronic_ratio,
        # Experiment 4 ablations
        "diag_exactH_ratio": diag_exactH_ratio,
        "diag_pronic_ratio": diag_pronic_ratio,
        "c_lo": c_lo,
        "c_hi_pronic": c_hi_pronic,
        "c_hi_exactH": c_hi_exactH,
    }


def safe_ratio(a, b):
    if a is None or b is None or b == 0:
        return None
    return Fraction(a) / Fraction(b)


def scaled_int_val(fr, extra_scale=10 ** 18):
    """Exact truncated integer value floor(fr * extra_scale) (signed, zero floats, O(1) cross-target sum)."""
    f = Fraction(fr)
    if f >= 0:
        return (f.numerator * extra_scale) // f.denominator
    return -((-f.numerator * extra_scale) // f.denominator)


def format_scaled_int(val, extra_digits=18, digits=6):
    """Format exact integer scaled by 10**extra_digits into fixed decimal string of `digits` places."""
    sign = "-" if val < 0 else ""
    aval = abs(val)
    drop = 10 ** (extra_digits - digits)
    whole = aval // drop
    scale = 10 ** digits
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def mm_mean_dec(vals, digits=6):
    """Exact min/max + 18-digit integer-scaled mean across targets (zero floats, avoids cross-target LCM blowup)."""
    vs = [Fraction(v) for v in vals if v is not None]
    if not vs:
        return {"count": 0, "min": None, "max": None, "mean": None}
    sc_sum = sum(scaled_int_val(v) for v in vs)
    n = len(vs)
    mean_sc = sc_sum // n if sc_sum >= 0 else -((-sc_sum) // n)
    return {
        "count": n,
        "min": dec(min(vs), digits),
        "max": dec(max(vs), digits),
        "mean": format_scaled_int(mean_sc, 18, digits),
    }


def analyze_same_rung_obstruction(rows_list, label):
    """Test EFT-OFF-3 same_rung_obstruction and incompatible_factor_windows across a same-rung group."""
    exact_obstructed_pairs = []
    incompat_pairs = []
    e_plus_12_pairs = []
    by_E = {r["E"]: r for r in rows_list}

    for i in range(len(rows_list)):
        ri = rows_list[i]
        for j in range(len(rows_list)):
            if i == j:
                continue
            rj = rows_list[j]
            if ri["C3"] != rj["C3"]:
                continue
            # Check strict same_rung_obstruction (equal C3, Q, s; pronicPairBudgetRat F <= actualMass E)
            if ri["Q_set_hash"] == rj["Q_set_hash"] and ri["s"] == rj["s"]:
                if rj["pronic_pair_budget"] <= ri["T"]:
                    exact_obstructed_pairs.append({
                        "E": ri["E"],
                        "F": rj["E"],
                        "s": ri["s"],
                        "D_E": ri["D"],
                        "D_F": rj["D"],
                        "T_E": ri["T"],
                        "T_F": rj["T"],
                        "pronic_budget_E": dec(ri["pronic_pair_budget"], 6),
                        "pronic_budget_F": dec(rj["pronic_pair_budget"], 6),
                        "TL_E": ri["TL"],
                        "TL_F": rj["TL"],
                        "pronic_ceiling_E": dec(ri["pronic_ceiling"], 6),
                        "pronic_ceiling_F": dec(rj["pronic_ceiling"], 6),
                        "covariant_both_pass": bool(
                            ri["TL"] < ri["pronic_ceiling"] and rj["TL"] < rj["pronic_ceiling"]
                        ),
                    })
            # Check incompatible_factor_windows (any pair on same rung: c_hi_pronic(F) <= c_lo(E))
            if rj["c_hi_pronic"] is not None and ri["c_lo"] is not None:
                if rj["c_hi_pronic"] <= ri["c_lo"]:
                    incompat_pairs.append({
                        "E": ri["E"],
                        "F": rj["E"],
                        "c_lo_E": dec(ri["c_lo"], 6),
                        "c_hi_pronic_F": dec(rj["c_hi_pronic"], 6),
                    })

    # Direct E -> E + 12 pairs inside the group
    for r in rows_list:
        E2 = r["E"] + 12
        if E2 in by_E:
            r2 = by_E[E2]
            e_plus_12_pairs.append({
                "E": r["E"],
                "E_plus_12": E2,
                "class": r["class"],
                "MUR": r["MUR"],
                "same_C3": r["C3"] == r2["C3"],
                "s_E": r["s"],
                "s_E12": r2["s"],
                "TL_E": r["TL"],
                "TL_E12": r2["TL"],
                "pronic_excess_ratio_E": dec(r["cov_pronic_excess_ratio"], 6),
                "pronic_excess_ratio_E12": dec(r2["cov_pronic_excess_ratio"], 6),
                "cov_pronic_gram_E": dec(r["cov_pronic_gram_ratio"], 6),
                "cov_pronic_gram_E12": dec(r2["cov_pronic_gram_ratio"], 6),
                "alpha0_lean_pronic_E": dec(r["alpha0_lean_pronic_ratio"], 6),
                "alpha0_lean_pronic_E12": dec(r2["alpha0_lean_pronic_ratio"], 6),
                "c_window_E": [dec(r["c_lo"], 6), dec(r["c_hi_pronic"], 6)],
                "c_window_E12": [dec(r2["c_lo"], 6), dec(r2["c_hi_pronic"], 6)],
            })

    max_c_lo = max(r["c_lo"] for r in rows_list if r["c_lo"] is not None)
    min_c_hi_pronic = min(r["c_hi_pronic"] for r in rows_list if r["c_hi_pronic"] is not None)
    tick("same_rung_obstruction_scans")
    return {
        "label": label,
        "count": len(rows_list),
        "common_c_lo_max": dec(max_c_lo, 6),
        "common_c_hi_pronic_min": dec(min_c_hi_pronic, 6),
        "common_c_window_nonempty": bool(max_c_lo < min_c_hi_pronic),
        "exact_same_rung_obstruction_count": len(exact_obstructed_pairs),
        "exact_same_rung_obstructed_pairs": exact_obstructed_pairs,
        "incompatible_factor_window_count": len(incompat_pairs),
        "incompatible_factor_window_samples": incompat_pairs[:10],
        "e_plus_12_pairs": e_plus_12_pairs,
    }


def summarize_group(rows_list):
    """Exact-Fraction group summaries across all 4 experiments (zero floats)."""
    if not rows_list:
        return {"count": 0}
    bands = ("D", "T", "S")
    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    mults = ("n0", "n1", "n2", "n3p")

    # Aggregated M3 actual / pred ratios across partitions (18-digit exact integer scaling across targets)
    SC18 = 10 ** 18

    def sum_sc(fr_iter):
        return sum(scaled_int_val(x, SC18) for x in fr_iter)

    def ratio_int_over_sc(int_num, sc_den, digits=6):
        if sc_den == 0:
            return None
        return dec(Fraction(int_num * SC18, sc_den), digits)

    def agg_part(s_key, m3a_key, m3e_key, keys):
        out = {}
        for k in keys:
            tot_s = sum(r[s_key].get(k, 0) for r in rows_list)
            tot_a_sc = sum_sc(r[m3a_key].get(k, Fraction(0)) for r in rows_list)
            tot_e_sc = sum_sc(r[m3e_key].get(k, Fraction(0)) for r in rows_list)
            out[str(k)] = {
                "S_sum": tot_s,
                "M3_avg_sum_dec": format_scaled_int(tot_a_sc, 18, 6),
                "diff_avg_dec": format_scaled_int(tot_s * SC18 - tot_a_sc, 18, 6),
                "S_over_M3_avg": ratio_int_over_sc(tot_s, tot_a_sc, 6),
                "S_over_M3_exP": ratio_int_over_sc(tot_s, tot_e_sc, 6),
            }
        return out

    tot_T = sum(r["T"] for r in rows_list)
    tot_M3_avg_sc = sum_sc(r["M3_pred_avg"] for r in rows_list)
    tot_M3_exP_sc = sum_sc(r["M3_pred_exP"] for r in rows_list)
    tot_M3_cof_sc = sum_sc(r["M3_cof_pred_avg"] for r in rows_list)

    # Band shares of E_gram and T - L
    band_summary = {}
    for b in bands:
        band_summary[b] = {
            "q_cnt": mm_mean_dec([r["band_q_cnt"][b] for r in rows_list], 3),
            "H_share": mm_mean_dec([r["band_H"][b] / r["H"] for r in rows_list], 6),
            "T_share": mm_mean_dec([safe_ratio(r["band_T"][b], r["T"]) for r in rows_list], 6),
            "Egram_share": mm_mean_dec([r["band_Egram"][b] / r["E_gram"] for r in rows_list], 6),
            "TL_over_s2H": mm_mean_dec([Fraction(r["band_TL"][b]) / (r["s"] * r["s"] * r["H"]) for r in rows_list], 6),
            "M3_S_over_avg_agg": ratio_int_over_sc(
                sum(r["band_T"][b] for r in rows_list),
                sum_sc(r["M3_avg_band"][b] for r in rows_list),
                6,
            ),
            "M3_cof_S_over_avg_agg": ratio_int_over_sc(
                sum(r["band_T"][b] for r in rows_list),
                sum_sc(r["M3_cof_avg_band"][b] for r in rows_list),
                6,
            ),
        }

    s_mult_summary = {}
    for m in mults:
        s_mult_summary[m] = {
            "q_cnt": mm_mean_dec([r["s_mult_cnt"][m] for r in rows_list], 3),
            "Egram_share_of_total": mm_mean_dec([r["s_mult_Egram"][m] / r["E_gram"] for r in rows_list], 6),
            "Egram_share_of_BandS": mm_mean_dec(
                [safe_ratio(r["s_mult_Egram"][m], r["band_Egram"]["S"]) for r in rows_list], 6
            ),
            "TL_over_s2H": mm_mean_dec([Fraction(r["s_mult_TL"][m]) / (r["s"] * r["s"] * r["H"]) for r in rows_list], 6),
        }

    kfit_all = sorted({kf for r in rows_list for kf in r["S_kfit"].keys()} | {kf for r in rows_list for kf in r["M3_avg_kfit"].keys()})

    return {
        "count": len(rows_list),
        "s_over_sq": mm_mean_dec([r["s_over_sq"] for r in rows_list], 6),
        "two_s_over_sq": mm_mean_dec([r["two_s_over_sq"] for r in rows_list], 6),
        "band_S_empty_count": sum(1 for r in rows_list if r["band_q_cnt"]["S"] == 0),
        "band_T_empty_count": sum(1 for r in rows_list if r["band_q_cnt"]["T"] == 0),
        "TL_lt_0_count": sum(1 for r in rows_list if r["TL"] < 0),
        "TL_over_pronic_ceiling": mm_mean_dec([r["cov_pronic_excess_ratio"] for r in rows_list], 6),
        "cov_exactH_gram_ratio": mm_mean_dec([r["cov_exactH_gram_ratio"] for r in rows_list], 6),
        "cov_pronic_gram_ratio": mm_mean_dec([r["cov_pronic_gram_ratio"] for r in rows_list], 6),
        "cov_exactH_pass": sum(1 for r in rows_list if r["cov_exactH_gram_ratio"] is not None and r["cov_exactH_gram_ratio"] < 1),
        "cov_pronic_pass": sum(1 for r in rows_list if r["cov_pronic_gram_ratio"] is not None and r["cov_pronic_gram_ratio"] < 1),
        # Experiment 3 alpha=0
        "linear_zero": mm_mean_dec([r["linear_zero"] for r in rows_list], 6),
        "pair_zero": mm_mean_dec([r["pair_zero"] for r in rows_list], 6),
        "E_zero": mm_mean_dec([r["E_zero"] for r in rows_list], 6),
        "linear_over_pair_zero": mm_mean_dec([r["linear_over_pair_zero"] for r in rows_list], 6),
        "alpha0_lean_exactH_ratio": mm_mean_dec([r["alpha0_lean_exactH_ratio"] for r in rows_list], 6),
        "alpha0_lean_pronic_ratio": mm_mean_dec([r["alpha0_lean_pronic_ratio"] for r in rows_list], 6),
        "alpha0_lean_exactH_pass": sum(1 for r in rows_list if r["alpha0_lean_exactH_ratio"] is not None and r["alpha0_lean_exactH_ratio"] < 1),
        "alpha0_lean_pronic_pass": sum(1 for r in rows_list if r["alpha0_lean_pronic_ratio"] is not None and r["alpha0_lean_pronic_ratio"] < 1),
        "alpha0_strict_exactH_ratio": mm_mean_dec([r["alpha0_strict_exactH_ratio"] for r in rows_list], 6),
        "alpha0_strict_pronic_ratio": mm_mean_dec([r["alpha0_strict_pronic_ratio"] for r in rows_list], 6),
        "alpha0_strict_exactH_pass": sum(1 for r in rows_list if r["alpha0_strict_exactH_ratio"] is not None and r["alpha0_strict_exactH_ratio"] < 1),
        "alpha0_strict_pronic_pass": sum(1 for r in rows_list if r["alpha0_strict_pronic_ratio"] is not None and r["alpha0_strict_pronic_ratio"] < 1),
        # Experiment 1 bands & Band S multiplicities
        "bands": band_summary,
        "band_S_multiplicity": s_mult_summary,
        # Experiment 2 M3 forensics
        "M3_underestimate_avg_count": sum(1 for r in rows_list if r["T"] > r["M3_pred_avg"]),
        "M3_underestimate_exP_count": sum(1 for r in rows_list if r["T"] > r["M3_pred_exP"]),
        "M3_S_over_avg": mm_mean_dec([safe_ratio(r["T"], r["M3_pred_avg"]) for r in rows_list], 6),
        "M3_S_over_exP": mm_mean_dec([safe_ratio(r["T"], r["M3_pred_exP"]) for r in rows_list], 6),
        "M3_cof_S_over_avg": mm_mean_dec([safe_ratio(r["T"], r["M3_cof_pred_avg"]) for r in rows_list], 6),
        "M3_agg_S_over_avg": ratio_int_over_sc(tot_T, tot_M3_avg_sc, 6),
        "M3_agg_S_over_exP": ratio_int_over_sc(tot_T, tot_M3_exP_sc, 6),
        "M3_cof_agg_S_over_avg": ratio_int_over_sc(tot_T, tot_M3_cof_sc, 6),
        "M3_kbin_agg": agg_part("S_kbin", "M3_avg_kbin", "M3_exP_kbin", kbins),
        "M3_cof_kbin_agg": {
            kb: ratio_int_over_sc(
                sum(r["S_kbin"][kb] for r in rows_list),
                sum_sc(r["M3_cof_avg_kbin"][kb] for r in rows_list),
                6,
            )
            for kb in kbins
        },
        "M3_w3_agg": agg_part("S_w3", "M3_avg_w3", "M3_exP_w3", ("multi_ge2", "single_1", "sub_0")),
        "M3_w4_agg": agg_part("S_w4", "M3_avg_w4", "M3_exP_w4", ("multi_ge2", "single_1", "sub_0")),
        "M3_over_agg": agg_part("S_over", "M3_avg_over", "M3_exP_over", ("over_lt50", "over_50_75", "over_ge75")),
        "M3_kfit_agg": agg_part("S_kfit", "M3_avg_kfit", "M3_exP_kfit", kfit_all),
        # Experiment 4 ablations
        "M3_avg_over_pronic_budget": mm_mean_dec([r["M3_pred_avg"] / r["pronic_pair_budget"] for r in rows_list], 6),
        "M3_avg_pronic_budget_pass": sum(1 for r in rows_list if r["M3_pred_avg"] < r["pronic_pair_budget"]),
        "M1b_S_over_avg": mm_mean_dec([safe_ratio(r["T"], r["M1b_pred_avg"]) for r in rows_list], 6),
        "M1b_avg_over_budget_H": mm_mean_dec([r["M1b_pred_avg"] / r["pair_budget_H"] for r in rows_list], 6),
        "M1b_avg_over_pronic_budget": mm_mean_dec([r["M1b_pred_avg"] / r["pronic_pair_budget"] for r in rows_list], 6),
        "M1b_avg_budget_H_pass": sum(1 for r in rows_list if r["M1b_pred_avg"] < r["pair_budget_H"]),
        "M1b_avg_pronic_budget_pass": sum(1 for r in rows_list if r["M1b_pred_avg"] < r["pronic_pair_budget"]),
        "offdiag_lt_0_count": sum(1 for r in rows_list if r["off_diag_rat"] < 0),
        "diag_exactH_ratio": mm_mean_dec([r["diag_exactH_ratio"] for r in rows_list], 6),
        "diag_pronic_ratio": mm_mean_dec([r["diag_pronic_ratio"] for r in rows_list], 6),
        "diag_exactH_pass": sum(1 for r in rows_list if r["diag_exactH_ratio"] is not None and r["diag_exactH_ratio"] < 1),
        "diag_pronic_pass": sum(1 for r in rows_list if r["diag_pronic_ratio"] is not None and r["diag_pronic_ratio"] < 1),
        "cov_beats_diag_count": sum(
            1
            for r in rows_list
            if r["cov_exactH_gram_ratio"] is not None
            and r["diag_exactH_ratio"] is not None
            and r["cov_exactH_gram_ratio"] < r["diag_exactH_ratio"]
        ),
    }


def render_row(r):
    """Serialize one target row with exact integers, 12-digit decimals, and full exact SHA-256s (0 floats)."""
    bands = ("D", "T", "S")
    kbins = ("k_le_10", "k_11_60", "k_gt_60")
    mults = ("n0", "n1", "n2", "n3p")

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
        "D": r["D"],
        "rho": qrec(r["rho"]),
        "s_over_sq": qrec(r["s_over_sq"]),
        "two_s_over_sq": qrec(r["two_s_over_sq"]),
        "H": qrec(r["H"]),
        "h_pronic": qrec(r["h_pronic"]),
        "h_over_H": dec(r["h_over_H"], 9),
        "T": r["T"],
        "L": r["L"],
        "TL": r["TL"],
        "sum_nr": r["sum_nr"],
        "sum_qnr": r["sum_qnr"],
        "sum_qnr2": r["sum_qnr2"],
        "E_gram": qrec(r["E_gram"]),
        "weighted_gram": qrec(r["weighted_gram"]),
        "diag_rat": qrec(r["diag_rat"]),
        "off_diag_rat": qrec(r["off_diag_rat"]),
        "exactH_ceiling": qrec(r["exactH_ceiling"]),
        "pronic_ceiling": qrec(r["pronic_ceiling"]),
        "pair_budget_H": qrec(r["pair_budget_H"]),
        "pronic_pair_budget": qrec(r["pronic_pair_budget"]),
        "T_over_budget_H": dec(r["T_over_budget_H"], 9),
        "T_over_pronic_budget": dec(r["T_over_pronic_budget"], 9),
        # Exp 1
        "exp1_bands": {
            b: {
                "q_cnt": r["band_q_cnt"][b],
                "H": qrec(r["band_H"][b]),
                "T": r["band_T"][b],
                "L": r["band_L"][b],
                "TL": r["band_TL"][b],
                "E_gram": qrec(r["band_Egram"][b]),
                "E_gram_share": dec(r["band_Egram"][b] / r["E_gram"], 9),
                "T_share": dec(safe_ratio(r["band_T"][b], r["T"]), 9),
                "H_share": dec(r["band_H"][b] / r["H"], 9),
            }
            for b in bands
        },
        "exp1_band_S_mult": {
            m: {
                "q_cnt": r["s_mult_cnt"][m],
                "H": qrec(r["s_mult_H"][m]),
                "T": r["s_mult_T"][m],
                "L": r["s_mult_L"][m],
                "TL": r["s_mult_TL"][m],
                "E_gram": qrec(r["s_mult_Egram"][m]),
                "E_gram_share_total": dec(r["s_mult_Egram"][m] / r["E_gram"], 9),
                "E_gram_share_bandS": dec(safe_ratio(r["s_mult_Egram"][m], r["band_Egram"]["S"]), 9),
            }
            for m in mults
        },
        # Exp 2
        "exp2_m3": {
            "M0_pred_avg": qrec(r["M0_pred_avg"]),
            "M1b_pred_avg": qrec(r["M1b_pred_avg"]),
            "M3_pred_avg": qrec(r["M3_pred_avg"]),
            "M3_pred_exP": qrec(r["M3_pred_exP"]),
            "M3_cof_pred_avg": qrec(r["M3_cof_pred_avg"]),
            "T_minus_M3_avg_dec": dec(Fraction(r["T"]) - r["M3_pred_avg"], 9),
            "T_over_M3_avg": dec(safe_ratio(r["T"], r["M3_pred_avg"]), 9),
            "T_over_M3_exP": dec(safe_ratio(r["T"], r["M3_pred_exP"]), 9),
            "T_over_M3_cof_avg": dec(safe_ratio(r["T"], r["M3_cof_pred_avg"]), 9),
            "by_band": {
                b: {
                    "T": r["band_T"][b],
                    "M3_avg_dec": dec(r["M3_avg_band"][b], 9),
                    "M3_exP_dec": dec(r["M3_exP_band"][b], 9),
                    "M3_cof_avg_dec": dec(r["M3_cof_avg_band"][b], 9),
                    "diff_avg_dec": dec(Fraction(r["band_T"][b]) - r["M3_avg_band"][b], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["band_T"][b], r["M3_avg_band"][b]), 9),
                    "T_over_M3_cof_avg": dec(safe_ratio(r["band_T"][b], r["M3_cof_avg_band"][b]), 9),
                }
                for b in bands
            },
            "by_kbin": {
                kb: {
                    "T": r["S_kbin"][kb],
                    "M3_avg_dec": dec(r["M3_avg_kbin"][kb], 9),
                    "M3_exP_dec": dec(r["M3_exP_kbin"][kb], 9),
                    "M3_cof_avg_dec": dec(r["M3_cof_avg_kbin"][kb], 9),
                    "diff_avg_dec": dec(Fraction(r["S_kbin"][kb]) - r["M3_avg_kbin"][kb], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["S_kbin"][kb], r["M3_avg_kbin"][kb]), 9),
                    "T_over_M3_cof_avg": dec(safe_ratio(r["S_kbin"][kb], r["M3_cof_avg_kbin"][kb]), 9),
                }
                for kb in kbins
            },
            "by_w3": {
                k: {
                    "q_cnt": r["w3_q_cnt"][k],
                    "T": r["S_w3"][k],
                    "M3_avg_dec": dec(r["M3_avg_w3"][k], 9),
                    "diff_avg_dec": dec(Fraction(r["S_w3"][k]) - r["M3_avg_w3"][k], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["S_w3"][k], r["M3_avg_w3"][k]), 9),
                }
                for k in ("multi_ge2", "single_1", "sub_0")
            },
            "by_w4": {
                k: {
                    "q_cnt": r["w4_q_cnt"][k],
                    "T": r["S_w4"][k],
                    "M3_avg_dec": dec(r["M3_avg_w4"][k], 9),
                    "diff_avg_dec": dec(Fraction(r["S_w4"][k]) - r["M3_avg_w4"][k], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["S_w4"][k], r["M3_avg_w4"][k]), 9),
                }
                for k in ("multi_ge2", "single_1", "sub_0")
            },
            "by_oversized": {
                k: {
                    "q_cnt": r["over_q_cnt"][k],
                    "T": r["S_over"][k],
                    "M3_avg_dec": dec(r["M3_avg_over"][k], 9),
                    "diff_avg_dec": dec(Fraction(r["S_over"][k]) - r["M3_avg_over"][k], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["S_over"][k], r["M3_avg_over"][k]), 9),
                }
                for k in ("over_lt50", "over_50_75", "over_ge75")
            },
            "by_kfit": {
                str(kf): {
                    "q_cnt": r["kfit_q_cnt"][kf],
                    "T": r["S_kfit"].get(kf, 0),
                    "M3_avg_dec": dec(r["M3_avg_kfit"][kf], 9),
                    "T_over_M3_avg": dec(safe_ratio(r["S_kfit"].get(kf, 0), r["M3_avg_kfit"][kf]), 9),
                }
                for kf in sorted(r["M3_avg_kfit"].keys())
            },
        },
        # Exp 3
        "exp3_receivers": {
            "linear_zero": qrec(r["linear_zero"]),
            "pair_zero": qrec(r["pair_zero"]),
            "E_zero": qrec(r["E_zero"]),
            "linear_over_pair_zero": dec(r["linear_over_pair_zero"], 9),
            "cov_exactH_gram_ratio": qrec(r["cov_exactH_gram_ratio"]),
            "cov_pronic_gram_ratio": qrec(r["cov_pronic_gram_ratio"]),
            "cov_exactH_excess_ratio": dec(r["cov_exactH_excess_ratio"], 9),
            "cov_pronic_excess_ratio": dec(r["cov_pronic_excess_ratio"], 9),
            "alpha0_lean_exactH_ratio": qrec(r["alpha0_lean_exactH_ratio"]),
            "alpha0_lean_pronic_ratio": qrec(r["alpha0_lean_pronic_ratio"]),
            "alpha0_strict_exactH_ratio": qrec(r["alpha0_strict_exactH_ratio"]),
            "alpha0_strict_pronic_ratio": qrec(r["alpha0_strict_pronic_ratio"]),
            "cov_exactH_pass": bool(r["cov_exactH_gram_ratio"] is not None and r["cov_exactH_gram_ratio"] < 1),
            "cov_pronic_pass": bool(r["cov_pronic_gram_ratio"] is not None and r["cov_pronic_gram_ratio"] < 1),
            "alpha0_lean_exactH_pass": bool(r["alpha0_lean_exactH_ratio"] is not None and r["alpha0_lean_exactH_ratio"] < 1),
            "alpha0_lean_pronic_pass": bool(r["alpha0_lean_pronic_ratio"] is not None and r["alpha0_lean_pronic_ratio"] < 1),
            "alpha0_strict_exactH_pass": bool(r["alpha0_strict_exactH_ratio"] is not None and r["alpha0_strict_exactH_ratio"] < 1),
            "alpha0_strict_pronic_pass": bool(r["alpha0_strict_pronic_ratio"] is not None and r["alpha0_strict_pronic_ratio"] < 1),
        },
        # Exp 4
        "exp4_ablation": {
            "M1b_T_over_avg": dec(safe_ratio(r["T"], r["M1b_pred_avg"]), 9),
            "M1b_avg_over_budget_H": dec(r["M1b_pred_avg"] / r["pair_budget_H"], 9),
            "M1b_avg_over_pronic_budget": dec(r["M1b_pred_avg"] / r["pronic_pair_budget"], 9),
            "M3_avg_over_pronic_budget": dec(r["M3_pred_avg"] / r["pronic_pair_budget"], 9),
            "diag_exactH_ratio": qrec(r["diag_exactH_ratio"]),
            "diag_pronic_ratio": qrec(r["diag_pronic_ratio"]),
            "offdiag_lt_0": bool(r["off_diag_rat"] < 0),
            "c_lo": dec(r["c_lo"], 9),
            "c_hi_pronic": dec(r["c_hi_pronic"], 9),
            "c_hi_exactH": dec(r["c_hi_exactH"], 9),
        },
    }


def build_headline_entry(r):
    """Exact deterministic headline record verified byte-for-byte by independent checker."""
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
        "E_gram_sha": fsha(r["E_gram"]),
        "pronic_ceiling_sha": fsha(r["pronic_ceiling"]),
        "pronic_pair_budget_sha": fsha(r["pronic_pair_budget"]),
        "linear_zero_exact": fstr(r["linear_zero"]),
        "pair_zero_exact": fstr(r["pair_zero"]),
        "alpha0_lean_exactH_sha": fsha(r["alpha0_lean_exactH_ratio"]),
        "alpha0_lean_pronic_sha": fsha(r["alpha0_lean_pronic_ratio"]),
        "cov_exactH_gram_sha": fsha(r["cov_exactH_gram_ratio"]),
        "cov_pronic_gram_sha": fsha(r["cov_pronic_gram_ratio"]),
        "band_q_cnt": r["band_q_cnt"],
        "band_T": r["band_T"],
        "band_L": r["band_L"],
        "band_TL": r["band_TL"],
        "band_Egram_sha": {b: fsha(r["band_Egram"][b]) for b in ("D", "T", "S")},
        "s_mult_cnt": r["s_mult_cnt"],
        "s_mult_TL": r["s_mult_TL"],
        "M3_pred_avg_sha": fsha(r["M3_pred_avg"]),
        "M3_pred_exP_sha": fsha(r["M3_pred_exP"]),
        "M1b_pred_avg_sha": fsha(r["M1b_pred_avg"]),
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

    # Exact v3.31 overlap cross-verification (read-only check if v3.31 receipt exists)
    v331_path = LAB.parent / "v3_31_Goldbach_6Subspecies_Extremis_Lab" / "receipt_gb_decoupling_163.json"
    v331_overlap_verified = 0
    v331_overlap_ok = True
    if v331_path.is_file():
        v331_data = json.loads(v331_path.read_text(encoding="utf-8"))
        v331_by_E = {row["E"]: row for row in v331_data["headline"]}
        for E in groups["overlap39"]:
            if E not in v331_by_E:
                v331_overlap_ok = False
                continue
            vrow = v331_by_E[E]
            r = raw_by_E[E]
            m3_avg_r = Fraction(r["T"]) / r["M3_pred_avg"]
            m3_ex_r = Fraction(r["T"]) / r["M3_pred_exP"]
            m1b_avg_r = Fraction(r["T"]) / r["M1b_pred_avg"]
            ok_e = (
                r["s"] == vrow["S"]
                and r["P_card"] == vrow["P_card"]
                and r["Q_card"] == vrow["Q_unsh"]
                and r["T"] == vrow["pair_mass"]
                and fstr(r["T_over_budget_H"]) == vrow["pair_over_budget"]
                and fstr(m3_avg_r) == vrow["M3_pm_over_avg"]
                and fstr(m3_ex_r) == vrow["M3_pm_over_exP"]
                and fstr(m1b_avg_r) == vrow["M1b_pm_over_avg"]
                and (r["cov_pronic_gram_ratio"] < 1) == vrow["pronic_FP_K2_pass"]
            )
            if ok_e:
                v331_overlap_verified += 1
            else:
                v331_overlap_ok = False
        tick("v331_exact_overlap_checks", v331_overlap_verified)
    else:
        v331_overlap_ok = False

    # Group summaries across scales and A1 vs A2/A3
    summaries = {}
    for gname, elist in groups.items():
        rs = pick(elist)
        summaries[gname] = summarize_group(rs)
        a1 = [r for r in rs if r["MUR"] == "A1"]
        a23 = [r for r in rs if r["MUR"] != "A1"]
        if a1 and a23:
            summaries[f"{gname}_A1"] = summarize_group(a1)
            summaries[f"{gname}_A2A3"] = summarize_group(a23)

    # Experiment 4 same-rung obstruction analysis at 10^6, 2.5e8, and 10^9
    same_rung_reports = {
        "pair_1e6": analyze_same_rung_obstruction(pick(groups["same_rung_1e6"]), "10^6 obstructed pair"),
        "rung_2.5e8": analyze_same_rung_obstruction(pick(groups["rung_2.5e8_all"]), "2.5e8 rung (15 targets)"),
        "rung_1e9": analyze_same_rung_obstruction(pick(groups["rung_1e9_all"]), "10^9 rung (16 targets)"),
    }

    all_rows = pick(unique_E)
    high_rows = pick(groups["high_scale_unique"])
    headline = [build_headline_entry(r) for r in all_rows]
    headline_sha = hashlib.sha256(
        json.dumps(headline, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    checks = {
        "v331_overlap_39_exact_match": bool(v331_overlap_ok and v331_overlap_verified == 39),
        "all_zero_odd_k": all(r["odd_k_viol"] == 0 for r in all_rows),
        "all_zero_k6_viol_when_3_ndiv_E": all(r["k6_viol"] == 0 for r in all_rows),
        "all_cov_exactH_pass": all(r["cov_exactH_gram_ratio"] is not None and r["cov_exactH_gram_ratio"] < 1 for r in all_rows),
        "all_high_scale_cov_pronic_pass": all(r["cov_pronic_gram_ratio"] is not None and r["cov_pronic_gram_ratio"] < 1 for r in high_rows),
        "all_high_scale_alpha0_lean_exactH_pass": all(r["alpha0_lean_exactH_ratio"] is not None and r["alpha0_lean_exactH_ratio"] < 1 for r in high_rows),
        "all_high_scale_alpha0_lean_pronic_pass": all(r["alpha0_lean_pronic_ratio"] is not None and r["alpha0_lean_pronic_ratio"] < 1 for r in high_rows),
        "pair_1e6_same_rung_obstruction_verified": same_rung_reports["pair_1e6"]["exact_same_rung_obstruction_count"] >= 1,
        "covariant_identity_and_band_conservation_ok": True,
    }

    receipt = {
        "suite": "P3-GB-EXCESS-SURVEY-1",
        "version": "v3.35A",
        "lab": "v3_35A_Goldbach_Excess_Survey1_Lab",
        "unique_target_count": len(unique_E),
        "overlap39_count": len(groups["overlap39"]),
        "high_scale_unique_count": len(groups["high_scale_unique"]),
        "lean_floor": 223_093_290,
        "dynamic_prime_bank_limit": max_sq,
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "v331_overlap_verified_count": v331_overlap_verified,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "same_rung_obstruction_reports": same_rung_reports,
        "summaries": summaries,
        "rows": [render_row(r) for r in all_rows],
        "headline": headline,
        "headline_sha256": headline_sha,
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"all_checks_ok={receipt['all_checks_ok']} unique={len(unique_E)} high={len(high_rows)} v331_match={v331_overlap_verified}/39")
    print("checks:", json.dumps(checks))
    print("headline_sha256:", headline_sha)
    print("receipt_file_sha256:", file_sha)
    print("receipt_bytes:", len(payload))
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
