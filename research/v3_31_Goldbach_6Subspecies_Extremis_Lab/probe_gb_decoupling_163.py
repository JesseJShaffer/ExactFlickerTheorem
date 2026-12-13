#!/usr/bin/env python3
"""P3-GB-DECOUPLING-PROBE -- Goldbach Extremis #163 Lifted-Period & Exact Signed Pair-Factor Probe.

Pure Python 3 stdlib, exact integer / Fraction arithmetic, ZERO floats.
Strict NFF-LAW-2c / EFT compliance (no gcd, no probabilistic primality, no flat spf/lpf arrays).

Mirrors live Lean definitions (read-only):
  - extremisCarrierV E             (GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean L423)
  - extremisLateUnshieldedBank E   (GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - weightedGramEnergyRat S E Q    (GoldbachExtremisWeightedGramCSAndSignedOMCBridge.lean)
  - lifted_quotient_remainder_identity / lifted_remainder_eq / anchored_prefix_tail_bisection_sum
                                   (#163 LiftedQuotientGeodesAndT5Recurrence.lean L20-78)
  - Pronic K(a, 2) rung bracket    (ExtremisScales.lean + Opus v3.31 pair-budget lab)

Four mission parts:
  Part 1: Exact #163 lifted-period (q * W_k) independence, maximal fitting stage k_fit(q),
          and single-prime period (q * p <= window_len) coverage.
  Part 2: Exact #163 anchored prefix/tail bisection decomposition of DR(E) - 1 into
          (a) fitting-stage W_{k_fit} boundary/tail clipping (+ self-pair sub-split),
          (b) oversized head-prime (p > p_{k_fit}) defect, and
          (c) prime-set P vs integer-window I structure, plus stage-by-stage W_1..W_m curves.
  Part 3: Exact signed pair-factor cancellation (p-2) + (p-2)(p-3) = (p-2)^2 and Models 0..3
          (both on E-independent Avg(P) and exact E-phase On_P(E)), per-step k slices,
          PairMass/Budget < 1 on all 257 targets, and Pronic K(a, 2) bracket on 10^8.
  Part 4: Deterministic exact-Fraction JSON receipt (zero floats) for replay & independent check.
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
RECEIPT = LAB / "receipt_gb_decoupling_163.json"

MUR = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}
OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def fstr(fr):
    """Serialize exact Fraction or int as exact 'num/den' string (zero floats)."""
    if fr is None:
        return None
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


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


def harmonic_exact(Q):
    prod_q = 1
    for q in Q:
        prod_q *= q
    num = 0
    for q in Q:
        num += prod_q // q
    return Fraction(num, prod_q)


def owner_ledger(lo, hi, head):
    """Exact first-owner (LPF) ledger on [lo, hi): returns owner dict and rough count."""
    owner = {}
    slice_card = {}
    for p in head:
        start = lo + ((p - lo % p) % p)
        c = 0
        for a in range(start, hi, p):
            if a not in owner:
                owner[a] = p
                c += 1
        slice_card[p] = c
        tick("owner_phase_strides")
    rough = (hi - lo) - len(owner)
    assert sum(slice_card.values()) + rough == hi - lo
    return owner, rough


def build_targets():
    """Exact 237 targets from Opus's pair-budget lab + 20 consecutive evens at 10^8 (257 total)."""
    small_bank = promote_bank(47)
    small = [p for p in small_bank if 5 <= p <= 47]
    core37 = []
    for k in range(4, 9):
        B = 10 ** k
        for r in (0, 2, 4, 6, 8, 10):
            E = B + ((r - B % 12) % 12)
            while any(E % p == 0 for p in small):
                E += 12
            core37.append(("hard", k, E))
    for e in (14, 17, 20, 23, 26):
        core37.append(("pow2", None, 2 ** e))
    for E in (9740646, 98624788):
        core37.append(("adv_gpf_dbl", None, E))
    dense6 = [10 ** 6 + 2 * i for i in range(100)]
    dense7 = [10 ** 7 + 2 * i for i in range(100)]
    dense8 = [10 ** 8 + 2 * i for i in range(20)]
    return core37, dense6, dense7, dense8


# --- Pronic K(a, 2) rung rulers (pure Q) -----------------------------------------

def build_pronic_rulers(limit, bank):
    fac = []
    f, k = 1, 1
    while f <= limit:
        fac.append(f)
        k += 1
        f *= k
    fac.append(f)

    prim = [1]
    P = 1
    for p in bank:
        P *= p
        prim.append(P)
        if P > limit:
            break

    k2 = []
    a = 1
    while True:
        v = a * (a + 1)
        k2.append(v)
        if v > limit:
            break
        a += 1

    base_fp = set(fac) | set(prim)
    return {
        "rung_FP_K2": sorted(base_fp | set(k2)),
        "rung_K2_only": sorted({1} | set(k2)),
    }


def rung_bracket(Q, ruler):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        i = bisect_right(ruler, q)
        hi += Fraction(1, ruler[i - 1])
        lo += Fraction(1, ruler[i]) if ruler[i] > q else Fraction(1, ruler[i + 1])
    tick("pronic_k2_bracket_evals")
    return lo, hi


# --- Part 1: #163 Lifted-Period Coordinates & Exact Independence -----------------

def lifted_coord_163(X, W_k, q):
    """Explicit #163 lifted quotient-remainder coordinates (t_wave, r_slot, u_cof, t_mod_q)."""
    r_slot = X % W_k
    t_wave = X // W_k
    u_cof = t_wave // q
    t_mod_q = t_wave % q
    r_lifted = r_slot + W_k * t_mod_q
    # Verify Lean #163 lifted_remainder_eq and lifted_quotient_remainder_identity
    assert X % (q * W_k) == r_lifted
    assert (q * W_k) * u_cof + r_lifted == X
    assert 0 <= r_lifted < q * W_k
    return t_wave, r_slot, u_cof, t_mod_q, r_lifted


def verify_full_period_independence_163(E, head_prefix, q, anchor_a):
    """Exhaustively verify #163 lifted coords & exact integer independence on [anchor_a, anchor_a + q*W_k)."""
    W_k = 1
    phi_W = 1
    s_W = 1
    for p in head_prefix:
        W_k *= p
        phi_W *= (p - 1)
        nu_p = 1 if (E % p == 0) else 2
        s_W *= (p - nu_p)
    period = q * W_k

    seen_coords = set()
    n_I = [0] * q
    n_Y = [0] * q
    n_P = [0] * q
    n_S = [0] * q
    for X in range(anchor_a, anchor_a + period):
        _, r_slot, _, t_mod_q, _ = lifted_coord_163(X, W_k, q)
        seen_coords.add((r_slot, t_mod_q))
        rq = X % q
        n_I[rq] += 1
        x_rough = all(r_slot % p != 0 for p in head_prefix)
        y_rough = all((E - r_slot) % p != 0 for p in head_prefix)
        if y_rough:
            n_Y[rq] += 1
        if x_rough:
            n_P[rq] += 1
            if y_rough:
                n_S[rq] += 1
    tick("lifted_163_coord_checks", period)
    tick("lifted_163_full_period_checks")

    bijection_ok = (len(seen_coords) == period)
    all_I_eq = all(c == W_k for c in n_I)
    all_Y_eq = all(c == phi_W for c in n_Y)
    all_P_eq = all(c == phi_W for c in n_P)
    all_S_eq = all(c == s_W for c in n_S)

    rE = E % q
    rho_y = Fraction(phi_W, W_k)
    rho_sp = Fraction(s_W, phi_W)

    dr_y_density = Fraction(n_Y[rE], 1) / (rho_y * n_I[rE])
    dr_y_L2 = Fraction(n_Y[rE] * n_Y[rE], 1) / (rho_y * rho_y * n_I[rE] * n_I[rE])
    dr_y_pair = (
        Fraction(n_Y[rE] * (n_Y[rE] - 1), 1)
        / (rho_y * rho_y * n_I[rE] * (n_I[rE] - 1))
        if n_I[rE] > 1 else Fraction(1, 1)
    )
    dr_y_pair_formula = Fraction(phi_W - 1, 1) / (phi_W - rho_y) if n_I[rE] > 1 else Fraction(1, 1)

    dr_sp_density = Fraction(n_S[rE], 1) / (rho_sp * n_P[rE])
    dr_sp_L2 = Fraction(n_S[rE] * n_S[rE], 1) / (rho_sp * rho_sp * n_P[rE] * n_P[rE])
    dr_sp_pair = (
        Fraction(n_S[rE] * (n_S[rE] - 1), 1)
        / (rho_sp * rho_sp * n_P[rE] * (n_P[rE] - 1))
        if n_P[rE] > 1 else Fraction(1, 1)
    )
    dr_sp_pair_formula = Fraction(s_W - 1, 1) / (s_W - rho_sp) if n_P[rE] > 1 else Fraction(1, 1)

    ok = (
        bijection_ok and all_I_eq and all_Y_eq and all_P_eq and all_S_eq
        and dr_y_density == 1 and dr_y_L2 == 1 and dr_y_pair == dr_y_pair_formula and dr_y_pair <= 1
        and dr_sp_density == 1 and dr_sp_L2 == 1 and dr_sp_pair == dr_sp_pair_formula and dr_sp_pair <= 1
    )
    return {
        "E": E, "class": f"E{E % 12:02d}", "k": len(head_prefix), "W_k": W_k, "q": q,
        "period": period, "anchor_a": anchor_a, "phi_W": phi_W, "S_W": s_W,
        "bijection_ok": bijection_ok,
        "all_classes_uniform_ok": all_I_eq and all_Y_eq and all_P_eq and all_S_eq,
        "DR_y_density": fstr(dr_y_density),
        "DR_y_L2": fstr(dr_y_L2),
        "DR_y_pair": fstr(dr_y_pair),
        "DR_sp_density": fstr(dr_sp_density),
        "DR_sp_L2": fstr(dr_sp_L2),
        "DR_sp_pair": fstr(dr_sp_pair),
        "ok": ok,
    }


def verify_anchored_bisection_163(E, head_prefix, q, lo, hi):
    """Verify #163 anchored_prefix_tail_bisection_sum on [lo, hi) for 1_{x==E(q) & y W_k-rough}."""
    W_k = 1
    phi_W = 1
    for p in head_prefix:
        W_k *= p
        phi_W *= (p - 1)
    A = q * W_k
    length = hi - lo

    def f_obs(x):
        if x % q != E % q:
            return 0
        for p in head_prefix:
            if (E - x) % p == 0:
                return 0
        return 1

    total = sum(f_obs(x) for x in range(lo, hi))
    t0, r0 = divmod(length, A)
    tail0 = sum(f_obs(lo + i) for i in range(r0))
    ok0 = (total == t0 * phi_W + tail0)
    H1 = (A - lo % A) % A
    if H1 <= length:
        t1, r1 = divmod(length - H1, A)
        pref1 = sum(f_obs(lo + i) for i in range(H1))
        tail1 = sum(f_obs(lo + H1 + i) for i in range(r1))
        ok1 = (total == pref1 + t1 * phi_W + tail1)
    else:
        ok1 = True
    tick("anchored_163_bisection_evals")
    return ok0 and ok1


# --- Part 3A: Exact Signed Pair-Factor Algebraic & Exhaustive Residue Identity ---

def verify_signed_pair_identity(odd_primes):
    """Verify (p-2) + (p-2)(p-3) == (p-2)^2 and exact weighted cancellation == 1 for all odd p <= C3."""
    all_alg_ok = True
    all_enum_ok = True
    checked_primes = 0
    enum_checked_pairs = 0
    for p in odd_primes:
        assert p >= 3
        lhs = (p - 2) + (p - 2) * (p - 3)
        rhs = (p - 2) * (p - 2)
        if lhs != rhs:
            all_alg_ok = False
        w_eq = Fraction(p - 1, p - 2)
        w_neq = Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))
        avg_w = Fraction(1, p - 1) * w_eq + Fraction(p - 2, p - 1) * w_neq
        if avg_w != 1 or w_neq != (1 - Fraction(1, (p - 2) * (p - 2))):
            all_alg_ok = False

        es = range(1, p) if p <= 47 else (1, 2, p - 1)
        for e in es:
            n_p_eq = 0
            n_s_eq = 0
            n_p_neq = 0
            n_s_neq = 0
            for x1 in range(1, p):
                s1 = (x1 != e)
                for x2 in range(1, p):
                    s2 = (x2 != e)
                    if x1 == x2:
                        n_p_eq += 1
                        if s1 and s2:
                            n_s_eq += 1
                    else:
                        n_p_neq += 1
                        if s1 and s2:
                            n_s_neq += 1
            enum_checked_pairs += (p - 1) * (p - 1)
            if not (n_p_eq == p - 1 and n_s_eq == p - 2
                    and n_p_neq == (p - 1) * (p - 2) and n_s_neq == (p - 2) * (p - 3)
                    and n_s_eq + n_s_neq == (p - 2) * (p - 2)):
                all_enum_ok = False
        checked_primes += 1
        tick("signed_pair_identity_checks")
    return {
        "odd_primes_checked": checked_primes,
        "max_prime_checked": odd_primes[-1],
        "exhaustive_residue_pairs_checked": enum_checked_pairs,
        "algebraic_identity_ok": all_alg_ok,
        "exhaustive_enumeration_ok": all_enum_ok,
    }


# --- Cached Prime Block P & Bitmask k-Histograms ---------------------------------

P_BLOCK_CACHE = {}
AVG_K_CACHE = {}


def get_prime_block(c3, p0, head):
    """Exact C3-rough block P on [7, p0^2) and its integer bitmask."""
    P2 = p0 * p0
    key = (c3, P2)
    if key not in P_BLOCK_CACHE:
        own, rough_cnt = owner_ledger(7, P2, head)
        P = [x for x in range(7, P2) if x not in own]
        assert len(P) == rough_cnt
        mask_P = 0
        for x in P:
            mask_P |= (1 << x)
        P_BLOCK_CACHE[key] = (P, mask_P)
    return P_BLOCK_CACHE[key]


def get_q_k_counts(c3, P2, mask_P, late):
    """For each q in late, exact unordered pair counts cnt_P(q, k) for even k >= 2, k*q < P2."""
    key = (c3, P2, late[-1] if late else 0)
    if key not in AVG_K_CACHE:
        per_q_k = {}
        k_max_all = (P2 - 1) // late[0] if late else 0
        A_k_late = {}
        avg_full_late = Fraction(0)
        for q in late:
            step_q = 2 * q
            k = 2
            d = step_q
            qk = {}
            q_pair_sum = 0
            n_nz = q - 1
            while d < P2:
                c = (mask_P & (mask_P >> d)).bit_count()
                if c:
                    qk[k] = c
                    q_pair_sum += 2 * c
                    A_k_late[k] = A_k_late.get(k, Fraction(0)) + Fraction(2 * q * c, n_nz)
                k += 2
                d += step_q
            per_q_k[q] = (qk, q_pair_sum)
            avg_full_late += Fraction(q * q_pair_sum, n_nz)
            tick("pair_k_bitmask_scans")
        AVG_K_CACHE[key] = (per_q_k, A_k_late, avg_full_late, k_max_all)
    return AVG_K_CACHE[key]


# --- Integer Window Avg(I) exact O(1) per q --------------------------------------

def int_window_avg_q(lo, length, q):
    """Exact residue-average over r in {1..q-1} of c_I(q, r)*(c_I(q, r) - 1) and c_I(q, r)^2."""
    m, rem = divmod(length, q)
    off0 = (q - lo % q) % q
    c0 = m + 1 if off0 < rem else m
    sum_pair_all = rem * (m + 1) * m + (q - rem) * m * (m - 1)
    sum_sq_all = rem * (m + 1) * (m + 1) + (q - rem) * m * m
    n_nz = q - 1
    avg_pair = Fraction(q * (sum_pair_all - c0 * (c0 - 1)), n_nz)
    avg_sq = Fraction(q * (sum_sq_all - c0 * c0), n_nz)
    return avg_pair, avg_sq


# --- Model 0..3 Exact Signed & One-Sided Weights ---------------------------------

def build_model_weights(E, head, max_k):
    """Exact Fraction weights W_M(k; E) for all even k in [2, max_k] across Models 0, 1a, 1b, 1c, 2, 3."""
    odd_act = [p for p in head if p >= 3 and E % p != 0]
    act_ge5 = [p for p in odd_act if p >= 5]
    has3 = (3 in odd_act)

    base_m3_ge5 = Fraction(1, 1)
    for p in act_ge5:
        base_m3_ge5 *= Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))

    W = {m: {} for m in ("M0", "M1a", "M1b", "M1c", "M2", "M3")}
    for k in range(2, max_k + 1, 2):
        w1a = Fraction(1, 1)
        w2_ge5 = Fraction(1, 1)
        w3_ratio = Fraction(1, 1)
        for p in act_ge5:
            if k % p == 0:
                f = Fraction(p - 1, p - 2)
                w1a *= f * f
                w2_ge5 *= f
                w3_ratio *= Fraction(p - 2, p - 3)
        if has3:
            if k % 3 == 0:
                w1b = Fraction(4, 1) * w1a
                w1c = Fraction(2, 1) * w1a
                w2 = Fraction(2, 1) * w2_ge5
                w3 = Fraction(2, 1) * base_m3_ge5 * w3_ratio
            else:
                w1b = w1a
                w1c = Fraction(0, 1)
                w2 = w2_ge5
                w3 = Fraction(0, 1)
        else:
            w1b = w1a
            w1c = w1a
            w2 = w2_ge5
            w3 = base_m3_ge5 * w3_ratio

        W["M0"][k] = Fraction(1, 1)
        W["M1a"][k] = w1a
        W["M1b"][k] = w1b
        W["M1c"][k] = w1c
        W["M2"][k] = w2
        W["M3"][k] = w3

    for k_chk in (2, 6, 30, max_k - (max_k % 2)):
        if 2 <= k_chk <= max_k:
            lit = Fraction(1, 1)
            for p in odd_act:
                if k_chk % p == 0:
                    lit *= Fraction(p - 1, p - 2)
                else:
                    lit *= Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))
            assert lit == W["M3"][k_chk], f"M3 fast vs literal mismatch at E={E}, k={k_chk}"
    tick("model_0_to_3_evals")
    return W


# --- Per-E Full Analysis ---------------------------------------------------------

def compute_k_slices(k_dict):
    """Aggregate any exact-Fraction/int k-histogram into the 9 required k-slices."""
    s = {
        "k_le_10": Fraction(0), "k_11_60": Fraction(0), "k_gt_60": Fraction(0),
        "div3": Fraction(0), "ndiv3": Fraction(0),
        "div5": Fraction(0), "ndiv5": Fraction(0),
        "div7": Fraction(0), "ndiv7": Fraction(0),
    }
    for k, v in k_dict.items():
        if not v:
            continue
        fv = Fraction(v)
        if k <= 10:
            s["k_le_10"] += fv
        elif k <= 60:
            s["k_11_60"] += fv
        else:
            s["k_gt_60"] += fv
        s["div3" if k % 3 == 0 else "ndiv3"] += fv
        s["div5" if k % 5 == 0 else "ndiv5"] += fv
        s["div7" if k % 7 == 0 else "ndiv7"] += fv
    return s


def analyze_target(E, bank, rulers, compute_full_stage_curve=False):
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
    qdiv_set = set(Qdiv)
    ylo, yhi = E - P2 + 1, E - lo

    P, mask_P = get_prime_block(c3, p0, head)
    Pset = set(P)

    yown, _ = owner_ledger(ylo, yhi + 1, head)
    S = [x for x in P if E - x >= 2 and (E - x) not in yown]
    tick("extremisCarrierV")
    Sset = set(S)
    s = len(S)
    rho = Fraction(s, len(P))

    late_of = {}
    NR = {q: 0 for q in Q}
    hits_S = {q: [] for q in Q}
    hits_P = {q: [] for q in Q}
    for q in late:
        start_y = ylo + ((q - ylo % q) % q)
        for y in range(start_y, yhi + 1, q):
            x = E - y
            if x in Sset:
                late_of.setdefault(x, []).append(q)
                if q in NR:
                    NR[q] += 1
                    hits_S[q].append(x)
            if x in Pset and q in hits_P:
                hits_P[q].append(x)

    Udiv = sum(1 for qs in late_of.values() if any(q in qdiv_set for q in qs))
    sum_nr = sum(NR.values())
    H = harmonic_exact(Q)

    sF = Fraction(s)
    sum_qnr = sum(q * NR[q] for q in Q)
    sum_qnr2 = sum(q * NR[q] * NR[q] for q in Q)
    e169 = Fraction(sum_qnr2) / (sF * sF) - 2 * Fraction(sum_nr) / sF + H
    diag = (Fraction(sum_qnr) - 2 * sum_nr + sF * H) / (sF * sF)
    u = Fraction(Udiv, s)
    M_margin = 1 - H - u
    lean_ratio = (H * e169) / (M_margin * M_margin) if M_margin > 0 else None
    Dfirst = Fraction(sum_nr, s) - H
    pair_mass = sum(q * NR[q] * (NR[q] - 1) for q in Q)
    budget = s * (s - 1) * (H + 2 * Dfirst) + s * s * (M_margin * M_margin / H - diag)
    pair_over_budget = Fraction(pair_mass) / budget
    budget_equiv_ok = (M_margin > 0 and ((Fraction(pair_mass) < budget) == (lean_ratio < 1)))
    tick("weightedGramEnergyRat")

    pronic_res = {}
    for rname, ruler in rulers.items():
        blo, bhi = rung_bracket(Q, ruler)
        mu = 1 - bhi - u
        cpass = bool(bhi + u < 1 and mu > 0 and bhi * e169 < mu * mu)
        pronic_res[rname] = {
            "lo_over_H": blo / H,
            "hi_over_H": bhi / H,
            "encloses_H": bool(blo <= H <= bhi),
            "curve_pass": cpass,
        }

    # --- Part 1B: k_fit(q) and single-prime period coverage across Q ---
    W_list = [1]
    phi_list = [1]
    for p in head:
        W_list.append(W_list[-1] * p)
        phi_list.append(phi_list[-1] * (p - 1))

    k_fit_of_q = {}
    k_fit_counts = {}
    k_fit_harm = {}
    k_fit_pm = {}
    p_fit_counts = []
    p_fit_pm_num = 0
    for q in Q:
        kf = 0
        while kf + 1 <= len(head) and q * W_list[kf + 1] <= window_len:
            kf += 1
        k_fit_of_q[q] = kf
        k_fit_counts[kf] = k_fit_counts.get(kf, 0) + 1
        k_fit_harm[kf] = k_fit_harm.get(kf, Fraction(0)) + Fraction(1, q)
        pm_q = q * NR[q] * (NR[q] - 1)
        k_fit_pm[kf] = k_fit_pm.get(kf, 0) + pm_q
        npf = bisect_right(head, window_len // q)
        p_fit_counts.append(npf)
        p_fit_pm_num += pm_q * npf

    n_head = len(head)
    mean_p_fit_frac = Fraction(sum(p_fit_counts), len(Q) * n_head)
    pm_weighted_p_fit_frac = Fraction(p_fit_pm_num, pair_mass * n_head) if pair_mass > 0 else None
    single_prime_coverage = {
        "n_head": n_head,
        "Q_count": len(Q),
        "window_len": window_len,
        "min_p_fit": min(p_fit_counts),
        "max_p_fit": max(p_fit_counts),
        "mean_p_fit_frac": mean_p_fit_frac,
        "pm_weighted_p_fit_frac": pm_weighted_p_fit_frac,
        "k_fit_counts": {str(k): v for k, v in sorted(k_fit_counts.items())},
        "k_fit_harm_share": {str(k): v / H for k, v in sorted(k_fit_harm.items())},
        "k_fit_pm_share": {
            str(k): Fraction(v, pair_mass) if pair_mass > 0 else Fraction(0)
            for k, v in sorted(k_fit_pm.items())
        },
    }

    # --- Part 3: Cached Avg(P) k-histogram, ExactP k-histogram, Realized S k-histogram ---
    per_q_k, A_k_late, avg_full_late, _ = get_q_k_counts(c3, P2, mask_P, late)
    A_k = dict(A_k_late)
    avg_P = avg_full_late
    for q in Qdiv:
        qk, q_ps = per_q_k[q]
        n_nz = q - 1
        avg_P -= Fraction(q * q_ps, n_nz)
        for k, c in qk.items():
            nv = A_k[k] - Fraction(2 * q * c, n_nz)
            if nv:
                A_k[k] = nv
            else:
                del A_k[k]
    assert sum(A_k.values(), Fraction(0)) == avg_P

    E_k = {}
    S_k = {}
    on_P = 0
    odd_k = 0
    k6_viol = 0
    for q in Q:
        xs_p = sorted(hits_P[q])
        cP = len(xs_p)
        on_P += q * cP * (cP - 1)
        for i in range(cP):
            xi = xs_p[i]
            for j in range(i + 1, cP):
                kq, rem = divmod(xs_p[j] - xi, q)
                assert rem == 0
                E_k[kq] = E_k.get(kq, 0) + 2 * q
        xs_s = sorted(hits_S[q])
        cS = len(xs_s)
        for i in range(cS):
            xi = xs_s[i]
            for j in range(i + 1, cS):
                kq, rem = divmod(xs_s[j] - xi, q)
                assert rem == 0
                if kq % 2:
                    odd_k += 1
                if E % 3 != 0 and kq % 6:
                    k6_viol += 1
                S_k[kq] = S_k.get(kq, 0) + 2 * q
    assert sum(E_k.values()) == on_P
    assert sum(S_k.values()) == pair_mass

    DR_exact = Fraction(pair_mass) / (rho * rho * avg_P)

    # --- Part 2: Exact #163 Anchored Prefix/Tail Bisection Decomposition of DR(E) - 1 ---
    avg_I_q = {}
    avg_I_sq_q = {}
    avg_I_total = Fraction(0)
    for q in Q:
        ap, asq = int_window_avg_q(lo, window_len, q)
        avg_I_q[q] = ap
        avg_I_sq_q[q] = asq
        avg_I_total += ap

    needed_stages = sorted(set(k_fit_of_q.values()) | {k for k in (1, 2, 3, 4) if k <= n_head} | {n_head})
    if compute_full_stage_curve:
        needed_stages = list(range(1, n_head + 1))

    alive_y = bytearray(b"\x01") * window_len
    stage_y_cnt = {}
    stage_sp_cnt = {}
    stage_NR_I = {}
    stage_NR_P = {}
    stage_DR_I = {}
    stage_DR_P = {}

    P_offsets = [x - lo for x in P]
    q_start_off = {q: (E - lo) % q for q in Q}
    q_hits_P_off = {q: [x - lo for x in hits_P[q]] for q in Q}

    cur_k = 0
    for st in needed_stages:
        while cur_k < st:
            p = head[cur_k]
            off = (E - lo) % p
            for idx in range(off, window_len, p):
                alive_y[idx] = 0
            cur_k += 1
        y_cnt = sum(alive_y)
        sp_cnt = sum(alive_y[idx] for idx in P_offsets)
        stage_y_cnt[st] = y_cnt
        stage_sp_cnt[st] = sp_cnt

        nr_i = {}
        nr_p = {}
        pm_i = 0
        pm_p = 0
        for q in Q:
            c_i = 0
            for idx in range(q_start_off[q], window_len, q):
                if alive_y[idx]:
                    c_i += 1
            nr_i[q] = c_i
            pm_i += q * c_i * (c_i - 1)

            c_p = 0
            for idx in q_hits_P_off[q]:
                if alive_y[idx]:
                    c_p += 1
            nr_p[q] = c_p
            pm_p += q * c_p * (c_p - 1)
        stage_NR_I[st] = nr_i
        stage_NR_P[st] = nr_p

        rho_i = Fraction(y_cnt, window_len)
        rho_p = Fraction(sp_cnt, len(P))
        stage_DR_I[st] = Fraction(pm_i) / (rho_i * rho_i * avg_I_total)
        stage_DR_P[st] = Fraction(pm_p) / (rho_p * rho_p * avg_P)

    assert stage_sp_cnt[n_head] == s
    assert stage_NR_P[n_head] == NR
    assert stage_DR_P[n_head] == DR_exact

    full_pair_num = Fraction(0)
    full_pair_den = Fraction(0)
    dr1_num = Fraction(0)
    dr1_den = Fraction(0)
    dr1_L2_num = Fraction(0)
    dr1_L2_den = Fraction(0)
    drP_kfit_num = Fraction(0)
    drP_kfit_den = Fraction(0)
    for q in Q:
        kf = k_fit_of_q[q]
        Wk = W_list[kf]
        phik = phi_list[kf]
        tq = window_len // (q * Wk)
        assert tq >= 1
        nI_full = tq * Wk
        nY_full = tq * phik
        rho_per = Fraction(phik, Wk)
        full_pair_num += q * nY_full * (nY_full - 1)
        full_pair_den += rho_per * rho_per * q * nI_full * (nI_full - 1)

        c_i = stage_NR_I[kf][q]
        rho_win_i = Fraction(stage_y_cnt[kf], window_len)
        dr1_num += q * c_i * (c_i - 1)
        dr1_den += rho_win_i * rho_win_i * avg_I_q[q]
        dr1_L2_num += q * c_i * c_i
        dr1_L2_den += rho_win_i * rho_win_i * avg_I_sq_q[q]

        c_p = stage_NR_P[kf][q]
        rho_win_p = Fraction(stage_sp_cnt[kf], len(P))
        _, q_ps = per_q_k[q]
        avg_P_q = Fraction(q * q_ps, q - 1)
        drP_kfit_num += q * c_p * (c_p - 1)
        drP_kfit_den += rho_win_p * rho_win_p * avg_P_q

    DR_full_pair = full_pair_num / full_pair_den
    DR_1 = dr1_num / dr1_den
    DR_1_L2 = dr1_L2_num / dr1_L2_den
    DR_2 = stage_DR_I[n_head]
    DR_P0 = Fraction(on_P, 1) / avg_P
    DR_P_kfit = drP_kfit_num / drP_kfit_den

    def_a = DR_1 - 1
    def_a1_diag = DR_full_pair - 1
    def_a2_tail = DR_1 - DR_full_pair
    def_b = DR_2 - DR_1
    def_c = DR_exact - DR_2
    def_B_ep = DR_P0 - 1
    def_B_ykfit = DR_P_kfit - DR_P0
    def_B_yover = DR_exact - DR_P_kfit
    bisection_identity_ok = (
        def_a1_diag + def_a2_tail == def_a
        and def_a + def_b + def_c == DR_exact - 1
        and def_B_ep + def_B_ykfit + def_B_yover == DR_exact - 1
    )
    assert bisection_identity_ok

    bisection_raw = {
        "DR": DR_exact,
        "DR_minus_1": DR_exact - 1,
        "DR_full_pair": DR_full_pair,
        "DR_1_kfit_I": DR_1,
        "DR_1_L2_kfit_I": DR_1_L2,
        "DR_1_L2_minus_1": DR_1_L2 - 1,
        "DR_2_C3_I": DR_2,
        "defect_a_fitting_clip": def_a,
        "defect_a1_full_period_diag": def_a1_diag,
        "defect_a2_pure_tail_clip": def_a2_tail,
        "defect_b_oversized_head": def_b,
        "defect_c_prime_vs_int": def_c,
        "DR_P0_ephas": DR_P0,
        "DR_P_kfit": DR_P_kfit,
        "defect_B_ephas_on_P": def_B_ep,
        "defect_B_y_kfit_on_P": def_B_ykfit,
        "defect_B_y_oversized_on_P": def_B_yover,
        "key_stages_DR_I": {k: stage_DR_I[k] for k in (1, 2, 3, 4, n_head) if k in stage_DR_I},
        "key_stages_DR_P": {k: stage_DR_P[k] for k in (1, 2, 3, 4, n_head) if k in stage_DR_P},
    }
    if compute_full_stage_curve:
        # Record compact sampled curve (k=1..12, every 5th up to n_head, plus n_head) + exact min stage
        min_k_I = min(range(1, n_head + 1), key=lambda k: stage_DR_I[k])
        min_k_P = min(range(1, n_head + 1), key=lambda k: stage_DR_P[k])
        pick = sorted(set(range(1, min(13, n_head + 1))) | set(range(15, n_head + 1, 5)) | {min_k_I, min_k_P, n_head})
        bisection_raw["min_stage_I"] = {"k": min_k_I, "p_k": head[min_k_I - 1], "DR_I": stage_DR_I[min_k_I]}
        bisection_raw["min_stage_P"] = {"k": min_k_P, "p_k": head[min_k_P - 1], "DR_P": stage_DR_P[min_k_P]}
        bisection_raw["stage_curve_sampled"] = [
            {"k": k, "p_k": head[k - 1], "DR_I": stage_DR_I[k], "DR_P": stage_DR_P[k]}
            for k in pick
        ]

    # --- Part 3B & 3C: Models 0, 1a, 1b, 1c, 2, 3 on Avg(P) and ExactP + k-slices ---
    max_k_needed = max(max(A_k.keys(), default=2), max(E_k.keys(), default=2), max(S_k.keys(), default=2))
    W_models = build_model_weights(E, head, max_k_needed)
    rho2 = rho * rho

    S_slices = compute_k_slices(S_k)
    k_slice_conservation_ok = (
        S_slices["k_le_10"] + S_slices["k_11_60"] + S_slices["k_gt_60"] == pair_mass
        and S_slices["div3"] + S_slices["ndiv3"] == pair_mass
        and S_slices["div5"] + S_slices["ndiv5"] == pair_mass
        and S_slices["div7"] + S_slices["ndiv7"] == pair_mass
    )
    assert k_slice_conservation_ok

    models_out = {}
    for mname in ("M0", "M1a", "M1b", "M1c", "M2", "M3"):
        wm = W_models[mname]
        avg_weighted_k = {k: rho2 * v * wm[k] for k, v in A_k.items()}
        exP_weighted_k = {k: rho2 * Fraction(v) * wm[k] for k, v in E_k.items()}
        pred_avg = sum(avg_weighted_k.values(), Fraction(0))
        pred_exP = sum(exP_weighted_k.values(), Fraction(0))
        avg_sl = compute_k_slices(avg_weighted_k)
        exP_sl = compute_k_slices(exP_weighted_k)
        if mname == "M0":
            assert pred_avg == rho2 * avg_P
            assert pred_exP == rho2 * on_P
        models_out[mname] = {
            "pred_avg": pred_avg,
            "pred_exP": pred_exP,
            "pm_over_pred_avg": (Fraction(pair_mass) / pred_avg) if pred_avg > 0 else None,
            "pm_over_pred_exP": (Fraction(pair_mass) / pred_exP) if pred_exP > 0 else None,
            "pred_avg_over_budget": pred_avg / budget,
            "pred_exP_over_budget": pred_exP / budget,
            "avg_slices": avg_sl,
            "exP_slices": exP_sl,
        }

    return {
        "E": E, "class": f"E{E % 12:02d}", "MUR": MUR[E % 12],
        "C3": c3, "p0": p0, "P2": P2, "sq": sq,
        "S": s, "P_card": len(P), "Q_unsh": len(Q), "U_div": Udiv,
        "rho": rho, "H": H, "e169": e169, "lean_ratio": lean_ratio,
        "pair_mass": pair_mass, "budget": budget, "pair_over_budget": pair_over_budget,
        "budget_equiv_ok": budget_equiv_ok, "odd_k": odd_k, "k6_viol": k6_viol,
        "bisection_identity_ok": bisection_identity_ok,
        "k_slice_conservation_ok": k_slice_conservation_ok,
        "on_P": on_P, "avg_P": avg_P, "DR": DR_exact,
        "pronic": pronic_res,
        "period_coverage": single_prime_coverage,
        "bisection": bisection_raw,
        "S_slices": S_slices,
        "models": models_out,
    }


def serialize_period_coverage(pc):
    return {
        "n_head": pc["n_head"],
        "Q_count": pc["Q_count"],
        "window_len": pc["window_len"],
        "min_p_fit": pc["min_p_fit"],
        "max_p_fit": pc["max_p_fit"],
        "mean_p_fit_frac": fstr(pc["mean_p_fit_frac"]),
        "pm_weighted_p_fit_frac": fstr(pc["pm_weighted_p_fit_frac"]),
        "k_fit_counts": pc["k_fit_counts"],
        "k_fit_harm_share": {k: fstr(v) for k, v in pc["k_fit_harm_share"].items()},
        "k_fit_pm_share": {k: fstr(v) for k, v in pc["k_fit_pm_share"].items()},
    }


def serialize_bisection(b):
    out = {
        k: fstr(b[k]) for k in (
            "DR", "DR_minus_1", "DR_full_pair", "DR_1_kfit_I", "DR_1_L2_kfit_I",
            "DR_1_L2_minus_1", "DR_2_C3_I", "defect_a_fitting_clip",
            "defect_a1_full_period_diag", "defect_a2_pure_tail_clip",
            "defect_b_oversized_head", "defect_c_prime_vs_int",
            "DR_P0_ephas", "DR_P_kfit", "defect_B_ephas_on_P",
            "defect_B_y_kfit_on_P", "defect_B_y_oversized_on_P",
        )
    }
    out["key_stages_DR_I"] = {str(k): fstr(v) for k, v in b["key_stages_DR_I"].items()}
    out["key_stages_DR_P"] = {str(k): fstr(v) for k, v in b["key_stages_DR_P"].items()}
    if "min_stage_I" in b:
        out["min_stage_I"] = {"k": b["min_stage_I"]["k"], "p_k": b["min_stage_I"]["p_k"],
                              "DR_I": fstr(b["min_stage_I"]["DR_I"])}
        out["min_stage_P"] = {"k": b["min_stage_P"]["k"], "p_k": b["min_stage_P"]["p_k"],
                              "DR_P": fstr(b["min_stage_P"]["DR_P"])}
        out["stage_curve_sampled"] = [
            {"k": pt["k"], "p_k": pt["p_k"], "DR_I": fstr(pt["DR_I"]), "DR_P": fstr(pt["DR_P"])}
            for pt in b["stage_curve_sampled"]
        ]
    return out


def render_target_row(r):
    """Serialize one target row with ZERO floats (compact exact 'num/den' strings)."""
    models_ser = {}
    for mname, md in r["models"].items():
        models_ser[mname] = {
            "pm_over_pred_avg": fstr(md["pm_over_pred_avg"]),
            "pm_over_pred_exP": fstr(md["pm_over_pred_exP"]),
            "pred_avg_over_budget": fstr(md["pred_avg_over_budget"]),
            "pred_exP_over_budget": fstr(md["pred_exP_over_budget"]),
        }
    pronic_ser = {
        rn: {
            "lo_over_H": fstr(pv["lo_over_H"]),
            "hi_over_H": fstr(pv["hi_over_H"]),
            "encloses_H": pv["encloses_H"],
            "curve_pass": pv["curve_pass"],
        }
        for rn, pv in r["pronic"].items()
    }
    return {
        "E": r["E"], "class": r["class"], "MUR": r["MUR"],
        "C3": r["C3"], "p0": r["p0"], "S": r["S"], "P_card": r["P_card"], "Q_unsh": r["Q_unsh"],
        "rho": fstr(r["rho"]),
        "pair_mass": r["pair_mass"],
        "pair_over_budget": fstr(r["pair_over_budget"]),
        "lean_ratio": fstr(r["lean_ratio"]),
        "budget_equiv_ok": r["budget_equiv_ok"],
        "odd_k": r["odd_k"], "k6_viol": r["k6_viol"],
        "DR": fstr(r["DR"]),
        "pronic": pronic_ser,
        "period_coverage": serialize_period_coverage(r["period_coverage"]),
        "bisection": serialize_bisection(r["bisection"]),
        "S_slices": {k: int(v) for k, v in r["S_slices"].items()},
        "models": models_ser,
    }


def summarize_group(rows_list):
    """Exact Fraction min/max/mean summaries for a list of raw target dicts (zero floats)."""
    n = len(rows_list)

    def mm_mean(vals):
        vs = [v for v in vals if v is not None]
        if not vs:
            return {"count": 0, "min": None, "max": None, "mean": None}
        return {
            "count": len(vs),
            "min": fstr(min(vs)),
            "max": fstr(max(vs)),
            "mean": fstr(sum(vs, Fraction(0)) / len(vs)),
        }

    out = {
        "count": n,
        "pair_over_budget_lt_1": sum(1 for r in rows_list if r["pair_over_budget"] < 1),
        "pair_over_budget": mm_mean([r["pair_over_budget"] for r in rows_list]),
        "DR": mm_mean([r["DR"] for r in rows_list]),
        "DR_lt_2": sum(1 for r in rows_list if r["DR"] < 2),
        "DR_ge_2_targets": [r["E"] for r in rows_list if r["DR"] >= 2],
        "pronic_FP_K2_pass": sum(1 for r in rows_list if r["pronic"]["rung_FP_K2"]["curve_pass"]),
        "pronic_FP_K2_hi_over_H": mm_mean([r["pronic"]["rung_FP_K2"]["hi_over_H"] for r in rows_list]),
        "pronic_K2_only_pass": sum(1 for r in rows_list if r["pronic"]["rung_K2_only"]["curve_pass"]),
        "pronic_K2_only_hi_over_H": mm_mean([r["pronic"]["rung_K2_only"]["hi_over_H"] for r in rows_list]),
        "period_coverage": {
            "mean_p_fit_frac": mm_mean([r["period_coverage"]["mean_p_fit_frac"] for r in rows_list]),
            "pm_weighted_p_fit_frac": mm_mean([r["period_coverage"]["pm_weighted_p_fit_frac"] for r in rows_list]),
        },
        "bisection_defects": {
            k: mm_mean([r["bisection"][k] for r in rows_list])
            for k in (
                "DR_minus_1", "defect_a_fitting_clip", "defect_a1_full_period_diag",
                "defect_a2_pure_tail_clip", "DR_1_L2_minus_1", "defect_b_oversized_head",
                "defect_c_prime_vs_int", "defect_B_ephas_on_P", "defect_B_y_kfit_on_P",
                "defect_B_y_oversized_on_P",
            )
        },
        "models": {},
        "k_slices_aggregate": {},
    }
    for mname in ("M0", "M1a", "M1b", "M1c", "M2", "M3"):
        out["models"][mname] = {
            "pm_over_pred_avg": mm_mean([r["models"][mname]["pm_over_pred_avg"] for r in rows_list]),
            "pm_over_pred_exP": mm_mean([r["models"][mname]["pm_over_pred_exP"] for r in rows_list]),
            "pred_avg_over_budget_lt_1": sum(
                1 for r in rows_list if r["models"][mname]["pred_avg_over_budget"] < 1
            ),
            "pred_avg_over_budget": mm_mean([r["models"][mname]["pred_avg_over_budget"] for r in rows_list]),
        }
    for sl in ("k_le_10", "k_11_60", "k_gt_60", "div3", "ndiv3", "div5", "ndiv5", "div7", "ndiv7"):
        tot_S = sum((r["S_slices"][sl] for r in rows_list), Fraction(0))
        sl_entry = {"S_sum": int(tot_S)}
        for mname in ("M0", "M1a", "M1b", "M1c", "M2", "M3"):
            tot_avg = sum((r["models"][mname]["avg_slices"][sl] for r in rows_list), Fraction(0))
            tot_exP = sum((r["models"][mname]["exP_slices"][sl] for r in rows_list), Fraction(0))
            sl_entry[f"{mname}_S_over_avg"] = fstr(tot_S / tot_avg) if tot_avg > 0 else None
            sl_entry[f"{mname}_S_over_exP"] = fstr(tot_S / tot_exP) if tot_exP > 0 else None
        out["k_slices_aggregate"][sl] = sl_entry
    return out


def main():
    core37_meta, dense6, dense7, dense8 = build_targets()
    core37 = [E for _, _, E in core37_meta]
    all_targets = core37 + dense6 + dense7 + dense8
    max_sq = max(isqrt(E + 12) for E in all_targets)
    bank = promote_bank(max_sq)
    rulers = build_pronic_rulers(max_sq, bank)

    max_c3 = max(icbrt(E) for E in all_targets)
    odd_head_all = [p for p in bank if 3 <= p <= max_c3]
    identity_report = verify_signed_pair_identity(odd_head_all)

    part1_tests = []
    bisection_163_checks = []
    showcase_E = {E for kind, sc, E in core37_meta if kind == "hard" and sc in (6, 7, 8)}
    hard_by_scale = {sc: [E for kind, s, E in core37_meta if kind == "hard" and s == sc] for sc in (4, 6, 7, 8)}

    for E in hard_by_scale[6]:
        c3 = icbrt(E)
        p0 = next_prime_above(c3, bank)
        head = [p for p in bank if p <= c3]
        late = [q for q in bank if c3 < q <= isqrt(E) and E % q != 0]
        for k in (1, 2, 3):
            part1_tests.append(verify_full_period_independence_163(E, head[:k], late[0], 7))
            bisection_163_checks.append(verify_anchored_bisection_163(E, head[:k], late[0], 7, p0 * p0))
        part1_tests.append(verify_full_period_independence_163(E, head[:2], late[-1], 7))
        bisection_163_checks.append(verify_anchored_bisection_163(E, head[:2], late[-1], 7, p0 * p0))

    for sc in (7, 8):
        for idx, E in enumerate(hard_by_scale[sc]):
            c3 = icbrt(E)
            p0 = next_prime_above(c3, bank)
            head = [p for p in bank if p <= c3]
            late = [q for q in bank if c3 < q <= isqrt(E) and E % q != 0]
            anchor = 7 if idx % 2 == 0 else 7 + 19
            part1_tests.append(verify_full_period_independence_163(E, head[:4], late[0], anchor))
            bisection_163_checks.append(verify_anchored_bisection_163(E, head[:4], late[0], 7, p0 * p0))

    E4_sample = hard_by_scale[4][0]
    head4 = [p for p in bank if p <= icbrt(E4_sample)]
    late4 = [q for q in bank if icbrt(E4_sample) < q <= isqrt(E4_sample) and E4_sample % q != 0]
    part1_tests.append(verify_full_period_independence_163(E4_sample, head4[:5], late4[0], 7))

    raw_by_E = {}
    for E in all_targets:
        if E not in raw_by_E:
            raw_by_E[E] = analyze_target(E, bank, rulers, compute_full_stage_curve=(E in showcase_E))

    core_raw = [raw_by_E[E] for E in core37]
    d6_raw = [raw_by_E[E] for E in dense6]
    d7_raw = [raw_by_E[E] for E in dense7]
    d8_raw = [raw_by_E[E] for E in dense8]
    all_raw = core_raw + d6_raw + d7_raw + d8_raw

    summaries = {
        "all_257": summarize_group(all_raw),
        "all_257_A1": summarize_group([r for r in all_raw if r["MUR"] == "A1"]),
        "all_257_A2A3": summarize_group([r for r in all_raw if r["MUR"] != "A1"]),
        "core37": summarize_group(core_raw),
        "dense_1e6": summarize_group(d6_raw),
        "dense_1e7": summarize_group(d7_raw),
        "dense_1e8": summarize_group(d8_raw),
        "dense_1e8_A1": summarize_group([r for r in d8_raw if r["MUR"] == "A1"]),
        "dense_1e8_A2A3": summarize_group([r for r in d8_raw if r["MUR"] != "A1"]),
        "hard_1e8": summarize_group([raw_by_E[E] for E in hard_by_scale[8]]),
        "hard_1e7": summarize_group([raw_by_E[E] for E in hard_by_scale[7]]),
        "hard_1e6": summarize_group([raw_by_E[E] for E in hard_by_scale[6]]),
    }

    headline = []
    for r in all_raw:
        headline.append({
            "E": r["E"], "S": r["S"], "P_card": r["P_card"], "Q_unsh": r["Q_unsh"],
            "pair_mass": r["pair_mass"],
            "pair_over_budget": fstr(r["pair_over_budget"]),
            "DR": fstr(r["DR"]),
            "DR_full_pair": fstr(r["bisection"]["DR_full_pair"]),
            "DR_1_kfit_I": fstr(r["bisection"]["DR_1_kfit_I"]),
            "DR_1_L2_kfit_I": fstr(r["bisection"]["DR_1_L2_kfit_I"]),
            "DR_2_C3_I": fstr(r["bisection"]["DR_2_C3_I"]),
            "DR_P0_ephas": fstr(r["bisection"]["DR_P0_ephas"]),
            "DR_P_kfit": fstr(r["bisection"]["DR_P_kfit"]),
            "M0_pm_over_avg": fstr(r["models"]["M0"]["pm_over_pred_avg"]),
            "M1a_pm_over_avg": fstr(r["models"]["M1a"]["pm_over_pred_avg"]),
            "M1b_pm_over_avg": fstr(r["models"]["M1b"]["pm_over_pred_avg"]),
            "M1c_pm_over_avg": fstr(r["models"]["M1c"]["pm_over_pred_avg"]),
            "M2_pm_over_avg": fstr(r["models"]["M2"]["pm_over_pred_avg"]),
            "M3_pm_over_avg": fstr(r["models"]["M3"]["pm_over_pred_avg"]),
            "M3_pm_over_exP": fstr(r["models"]["M3"]["pm_over_pred_exP"]),
            "pronic_FP_K2_pass": r["pronic"]["rung_FP_K2"]["curve_pass"],
            "pronic_K2_only_pass": r["pronic"]["rung_K2_only"]["curve_pass"],
            "S_slices": {k: int(v) for k, v in r["S_slices"].items()},
        })

    checks = {
        "signed_pair_algebraic_identity_ok": identity_report["algebraic_identity_ok"],
        "signed_pair_exhaustive_enum_ok": identity_report["exhaustive_enumeration_ok"],
        "part1_lifted_163_independence_all_ok": all(t["ok"] for t in part1_tests),
        "part1_anchored_163_bisection_all_ok": all(bisection_163_checks),
        "all_257_pair_mass_lt_budget": all(r["pair_over_budget"] < 1 for r in all_raw),
        "all_257_budget_equiv_ok": all(r["budget_equiv_ok"] for r in all_raw),
        "all_257_zero_odd_k": all(r["odd_k"] == 0 for r in all_raw),
        "all_257_zero_k6_viol_when_3_ndiv_E": all(r["k6_viol"] == 0 for r in all_raw),
        "all_257_pronic_encloses_H": all(
            r["pronic"]["rung_FP_K2"]["encloses_H"] and r["pronic"]["rung_K2_only"]["encloses_H"]
            for r in all_raw
        ),
        "all_257_bisection_additive_identity_ok": all(r["bisection_identity_ok"] for r in all_raw),
        "all_257_k_slice_conservation_ok": all(r["k_slice_conservation_ok"] for r in all_raw),
    }

    receipt = {
        "suite": "P3-GB-DECOUPLING-PROBE",
        "lab": "v3_31_Goldbach_6Subspecies_Extremis_Lab",
        "target_count": len(all_raw),
        "unique_E_count": len(raw_by_E),
        "dynamic_prime_bank_limit": max_sq,
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "part1_lifted_independence_163": part1_tests,
        "part3a_signed_pair_identity": identity_report,
        "summaries": summaries,
        "core37_rows": [render_target_row(r) for r in core_raw],
        "dense_1e8_rows": [render_target_row(r) for r in d8_raw],
        "headline": headline,
        "headline_sha256": hashlib.sha256(
            json.dumps(headline, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("all_checks_ok", receipt["all_checks_ok"], "targets", len(all_raw), "unique_E", len(raw_by_E))
    print("checks", json.dumps(checks))
    print("headline_sha256", receipt["headline_sha256"])
    print("receipt_file_sha256", file_sha)
    print("receipt_bytes", len(payload))
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
