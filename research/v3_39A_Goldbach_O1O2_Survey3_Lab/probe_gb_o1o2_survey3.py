#!/usr/bin/env python3
"""P3-GB-O1O2-SURVEY-3 (v3.39A) -- Goldbach One-Sided (O1)/(O2) Closure Survey.

Attacks (O1) linearZero and (O2) pairZero directly inside compiled Lean 4.36
GoldbachAlphaZeroOneSidedBridge.binary_alpha0_after_prefix across the exact
72-target v3.35B suite (10^6 -> 2^30; 60 targets strictly past 223,093,290).

Pure Python 3 stdlib, exact int / Fraction arithmetic, ZERO floats anywhere.
Strict NFF-LAW-2c / EFT compliance (no gcd, no probabilistic primality, no flat
divisor tables, no variable-step slices, no CSV, zero JSON floats).

Four required probes:
  - Probe 1: (O1) linearZero via #168 bonfPoly(2m) even-Geode screening on
    (p_k, C_3] (pointwise W_3/W_4/W_5 Bonf0/2/4/6 + factored Bonf2x2 + W_5
    z-sweep + power-stretch depth exactness) AND purely symbolic Main + Rem
    expansions (Bonf2, Buchstab-LPF beta=2 recursive tree, pure-Q Selberg 2D
    quadratic form on W_0/W_1/W_2/W_3 with fixed vs q-adaptive levels, plus
    global Rem=0 main-term floor).
  - Probe 2: Dual x-arm q_sum(x) profile, unconditional gpf_dbl_ub cap,
    zero-sieve dual bound (sqrt(E)/s), pure-N/Q Greedy Conservation Dual LP,
    and transposed (q, m) cofactor duality across splits E^{5/12}, s, 2s.
  - Probe 3: (O2) pairZero band/k/n_q-histogram anatomy, direct 4-tuple
    (x, x+kq, m_1, m_1-k) symbolic #163 + 4-tuple Selberg + GEM-08 p|k
    residue-count drop nu_4 in {1,2,3,4}, off-diagonal #168 Bonf4/Bonf6 pair
    majorant ((sum b_x)^2 - sum b_x^2), Greedy Convex Conservation Dual, and
    joint AlphaZero margin test across all 60 targets past 223,093,290.
  - Probe 4: Paired EFT-ON vs EFT-OFF ablation kill-switch (4 controls:
    EFT-OFF-1 fixed W_5 #163, EFT-OFF-2 raw M3 without F28 tilt, EFT-OFF-3
    naive L1 pointwise soundness failure + Band S blowup, EFT-OFF-4 unscreened
    Bonf0 rough bound).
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
RECEIPT = LAB / "receipt_gb_o1o2_survey3.json"
V335B_RECEIPT = (
    LAB.parent / "v3_35B_Goldbach_Excess_Survey2_Lab" / "receipt_gb_excess_survey2.json"
)

MUR = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}
OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


# --- Exact Rational Pair (num, den) Helpers (zero floats, fast exact scaling) ---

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


def rfloor(a):
    n, d = rpair(a)
    return n // d


def _fast_floor_scaled(abs_n, d, scale):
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


def dec(fr, digits=6):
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


def qrec(fr, digits=9):
    if fr is None:
        return None
    f = Fraction(fr)
    out = {"dec": dec(f, digits), "sha256": fsha(f)}
    if f.numerator.bit_length() <= 256 and f.denominator.bit_length() <= 256:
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


# --- Exact Integer Roots & #171 Recursive Prime Bank Promotion ------------------

def icbrt(n):
    lo, hi = 0, 1
    while hi * hi * hi <= n:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def floor_pow_5_12(E):
    """Exact integer floor(E^(5/12)) via binary search on k^12 <= E^5 (zero floats)."""
    rhs = E ** 5
    lo, hi = 0, 1
    while (hi ** 12) <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if (mid ** 12) <= rhs:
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
    idx = bisect_right(bank, c)
    if idx >= len(bank):
        raise ValueError(f"Prime bank too small for c={c}")
    return bank[idx]


def sum_pairs_bs(pairs):
    if not pairs:
        return Fraction(0, 1)

    def rec(lo, hi):
        if hi - lo == 1:
            return pairs[lo]
        mid = (lo + hi) >> 1
        n1, d1 = rec(lo, mid)
        n2, d2 = rec(mid, hi)
        return (n1 * d2 + n2 * d1, d1 * d2)

    num, den = rec(0, len(pairs))
    return Fraction(num, den)


def sum_fracs_bs(fs):
    if not fs:
        return Fraction(0, 1)

    def rec(lo, hi):
        if hi - lo == 1:
            return fs[lo]
        mid = (lo + hi) >> 1
        return rec(lo, mid) + rec(mid, hi)

    return rec(0, len(fs))


def harmonic_exact(Q):
    tick("harmonic_exact_evals")
    return sum_pairs_bs([(1, q) for q in Q])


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


# --- Exact #168 bonfPoly(2m, r) Table (pure Z/N) --------------------------------

def build_even_bonf_table(degs=(0, 2, 4, 6), max_r=64):
    """Exact bonfPoly(2m, r) = 1 if r=0 else C(r-1, 2m) for even degree 2m."""
    tbl = {}
    for d in degs:
        assert d % 2 == 0
        row = [1]
        for r in range(1, max_r + 1):
            if r - 1 < d:
                row.append(0)
            else:
                num = 1
                den = 1
                for i in range(d):
                    num *= (r - 1 - i)
                    den *= (i + 1)
                row.append(num // den)
        tbl[d] = row
    return tbl


BONF_TBL = build_even_bonf_table((0, 2, 4, 6), max_r=64)


# --- Exact Pure-Q Quadratic-Form (Selberg-Style) 2D Upper Majorant -------------

def quad_2d_exact(E, sieve_primes, R, compute_rem=True):
    """Pure-Q quadratic-form 2D upper majorant (lam_1 = 1, d <= R, squarefree).

    Returns (invG: Fraction, rem_abs: Fraction or None, num_divs: int).
    Verifies exact |lam_d| <= 1 unconditionally whenever compute_rem=True.
    """
    divs = [(1, 1, Fraction(1, 1), ())]
    for p in sieve_primes:
        if p > R:
            break
        nu_p = 1 if E % p == 0 else 2
        g_p = Fraction(nu_p, p - nu_p)
        new_d = []
        for d, nu, g, ps in divs:
            nd = d * p
            if nd <= R:
                new_d.append((nd, nu * nu_p, g * g_p, ps + (p,)))
        divs.extend(new_d)

    G = sum_fracs_bs([x[2] for x in divs])
    invG = Fraction(1, 1) / G
    tick("quad_2d_exact_evals")

    if not compute_rem:
        return invG, None, len(divs)

    divs.sort(key=lambda x: x[0])
    lam_map = []
    for d, nu, g, ps in divs:
        lim = R // d
        pset = set(ps)
        sk_terms = []
        for k, _, gk, kps in divs:
            if k > lim:
                break
            if not (pset & set(kps)):
                sk_terms.append(gk)
        sk = sum_fracs_bs(sk_terms)
        fac = Fraction(1, 1)
        for p in ps:
            nu_p = 1 if E % p == 0 else 2
            fac *= Fraction(p, p - nu_p)
        lam_abs = fac * sk * invG
        assert 0 <= lam_abs <= 1, f"Quad weight |lam_d| > 1 for d={d}, R={R}"
        lam_map.append((d, nu, lam_abs, pset))

    rem_terms = []
    n_d = len(lam_map)
    for i in range(n_d):
        _, nu1, l1, s1 = lam_map[i]
        # Diagonal term
        rem_terms.append(l1 * l1 * nu1)
        for j in range(i + 1, n_d):
            _, nu2, l2, s2 = lam_map[j]
            gnu = 1
            for p in s1 & s2:
                gnu *= (1 if E % p == 0 else 2)
            rem_terms.append(2 * l1 * l2 * Fraction(nu1 * nu2, gnu))
    rem_abs = sum_fracs_bs(rem_terms)
    return invG, rem_abs, n_d


# --- Exact Pure-N/Z LPF Recursive Upper Divisor Tree (beta=2, d <= D) ----------

def lpf_tree_2d_exact(E, sieve_primes, D):
    """Exact #168 first-owner recursive upper divisor tree (beta=2: p_{2j-1}^2 * d <= D).

    Every emitted squarefree divisor satisfies d <= D; pointwise sum mu(d) >= 1_{rough}.
    Returns (main_coeff: Fraction, rem_sum: int, term_count: int).
    """
    ps_all = [p for p in sieve_primes if p <= D]
    main_terms = []
    rem_sum = 0
    cnt = 0

    def rec_even(d, nu_d, max_idx):
        nonlocal rem_sum, cnt
        main_terms.append(Fraction(nu_d, d))
        rem_sum += nu_d
        cnt += 1
        lim = isqrt(D // d)
        for i in range(max_idx):
            p1 = ps_all[i]
            if p1 > lim:
                break
            nu1 = 1 if E % p1 == 0 else 2
            d1 = d * p1
            nu_d1 = nu_d * nu1
            main_terms.append(Fraction(-nu_d1, d1))
            rem_sum += nu_d1
            cnt += 1
            for j in range(i):
                p2 = ps_all[j]
                nu2 = 1 if E % p2 == 0 else 2
                rec_even(d1 * p2, nu_d1 * nu2, j)

    rec_even(1, 1, len(ps_all))
    tick("lpf_tree_2d_evals")
    return sum_fracs_bs(main_terms), rem_sum, cnt


# --- Exact Symbolic #168 Bonf2 Expansion (Main + Rem on B = (p_k, z]) ----------

def sym_bonf2_2d_exact(E, sieve_primes, z_cut):
    """Exact symbolic Bonf2 main_coeff & remainder on primes in sieve_primes <= z_cut."""
    ps = [p for p in sieve_primes if p <= z_cut]
    nus = [1 if E % p == 0 else 2 for p in ps]
    m_terms = [Fraction(1, 1)]
    rem = 1
    n = len(ps)
    for i in range(n):
        m_terms.append(Fraction(-nus[i], ps[i]))
        rem += nus[i]
    for i in range(n):
        pi, ni = ps[i], nus[i]
        for j in range(i + 1, n):
            m_terms.append(Fraction(ni * nus[j], pi * ps[j]))
            rem += ni * nus[j]
    tick("sym_bonf2_2d_evals")
    return sum_fracs_bs(m_terms), rem


# --- Exact Pure-Q 4-Tuple Quadratic-Form Table (cached by (nu5, nu7, nu11)) ----

QUAD4_CACHE = {}


def get_quad4_options(nu5, nu7, nu11):
    """Exact pure-Q (invG, rem_abs) options for R in {1, 5, 7, 11} on 4-tuple."""
    key = (nu5, nu7, nu11)
    if key in QUAD4_CACHE:
        return QUAD4_CACHE[key]
    nu_map = {5: nu5, 7: nu7, 11: nu11}
    opts = [(Fraction(1, 1), Fraction(1, 1))]
    for R in (5, 7, 11):
        divs = [(1, 1, Fraction(1, 1), ())]
        zero_out = False
        for p in (5, 7, 11):
            if p > R:
                continue
            nup = nu_map[p]
            if nup >= p:
                zero_out = True
                break
            gp = Fraction(nup, p - nup)
            nd = []
            for d, nu, g, ps in divs:
                if d * p <= R:
                    nd.append((d * p, nu * nup, g * gp, ps + (p,)))
            divs.extend(nd)
        if zero_out:
            opts = [(Fraction(0, 1), Fraction(0, 1))]
            break
        G = sum_fracs_bs([x[2] for x in divs])
        invG = Fraction(1, 1) / G
        divs.sort(key=lambda x: x[0])
        lm = []
        for d, nu, _, ps in divs:
            lim = R // d
            pset = set(ps)
            sk = sum_fracs_bs(
                [gk for kd, _, gk, kps in divs if kd <= lim and not (pset & set(kps))]
            )
            fac = Fraction(1, 1)
            for p in ps:
                fac *= Fraction(p, p - nu_map[p])
            lam_abs = fac * sk * invG
            assert 0 <= lam_abs <= 1
            lm.append((d, nu, lam_abs, pset))
        r_terms = []
        n_d = len(lm)
        for i in range(n_d):
            _, nu1, l1, s1 = lm[i]
            r_terms.append(l1 * l1 * nu1)
            for j in range(i + 1, n_d):
                _, nu2, l2, s2 = lm[j]
                gnu = 1
                for p in s1 & s2:
                    gnu *= nu_map[p]
                r_terms.append(2 * l1 * l2 * Fraction(nu1 * nu2, gnu))
        opts.append((invG, sum_fracs_bs(r_terms)))
    QUAD4_CACHE[key] = opts
    tick("quad4_gem08_table_builds")
    return opts


# --- Pure-N/Q Greedy Conservation Dual Bounds (exact integer arithmetic) --------

def greedy_linear_exact(Q, int_caps, N_tot):
    """Exact max sum_{q in Q} q * n_q s.t. 0 <= n_q <= int_caps[q], sum n_q <= N_tot."""
    rem = N_tot
    total = 0
    q_cut = Q[0] if Q else 0
    for q in reversed(Q):
        if rem <= 0:
            break
        u = int_caps[q]
        if u <= 0:
            continue
        take = u if u < rem else rem
        total += q * take
        rem -= take
        q_cut = q
    tick("greedy_conservation_dual_evals")
    return total, q_cut


def greedy_convex_pair_exact(Q, int_caps, N_tot):
    """Exact sound upper bound for max sum q*n_q*(n_q-1) s.t. 0 <= n_q <= u_q, sum n_q <= N_tot."""
    items = []
    for q in Q:
        u = int_caps[q]
        if u >= 2:
            items.append((q * (u - 1), q, u))
    items.sort(reverse=True)
    rem = N_tot
    total = 0
    for _, q, u in items:
        if rem <= 0:
            break
        if rem >= u:
            total += q * u * (u - 1)
            rem -= u
        else:
            # Convexity on [0, u]: rem*(rem-1) <= rem*(u-1)
            total += q * rem * (u - 1)
            rem = 0
    return total


def greedy_total_sq_exact(Q, int_caps, N_tot):
    """Exact sound upper bound for max sum q*n_q^2 s.t. 0 <= n_q <= u_q, sum n_q <= N_tot."""
    items = []
    for q in Q:
        u = int_caps[q]
        if u >= 1:
            items.append((q * u, q, u))
    items.sort(reverse=True)
    rem = N_tot
    total = 0
    for _, q, u in items:
        if rem <= 0:
            break
        if rem >= u:
            total += q * u * u
            rem -= u
        else:
            total += q * u * rem
            rem = 0
    return total


# --- First-Owner Rough Masks & Cached Rung Tables (matching v3.35B verbatim) ---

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
        lim = P2 >> 1
        for q in late:
            m = q
            k = 2
            qk = []
            while m < lim:
                c = (mask_odd & (mask_odd >> m)).bit_count()
                if c:
                    qk.append((k, c))
                k += 2
                m += q
            per_q_k[q] = qk
            tick("pair_k_bitmask_scans")
        AVG_K_CACHE[key] = per_q_k
    return AVG_K_CACHE[key]


def build_scaled_m3_weights(E, head, max_k, bank):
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
    for k in range(2, max_k + 1, 2):
        r3_num = 1
        r3_den = 1
        for p in act_div_k:
            if k % p == 0:
                r3_num *= (p - 2)
                r3_den *= (p - 3)
        f3 = Fraction(r3_num, r3_den)
        per_k_raw[k] = f3
        r3_dens.append(f3.denominator)

    L_m3 = bank_lcm(r3_dens, bank)
    int_w3 = {}
    for k in range(2, max_k + 1, 2):
        f3 = per_k_raw[k]
        assert L_m3 % f3.denominator == 0
        if has3:
            int_w3[k] = 2 * (L_m3 // f3.denominator) * f3.numerator if k % 3 == 0 else 0
        else:
            int_w3[k] = (L_m3 // f3.denominator) * f3.numerator
    return B_ge5, L_m3, int_w3


def build_bilateral_coset_mask(W, primes_W, E):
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


# --- Exact 72-Target Suite Builder (verbatim parity with v3.35B) ----------------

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

    hard_1e6_all = hard_evens_at(10 ** 6)
    hard_1e7_all = hard_evens_at(10 ** 7)
    hard_1e8_all = hard_evens_at(10 ** 8)
    overlap12_1e6 = [hard_1e6_all[0], hard_1e6_all[3], hard_1e6_all[1], hard_1e6_all[2]]
    overlap12_1e7 = [hard_1e7_all[0], hard_1e7_all[3], hard_1e7_all[1], hard_1e7_all[2]]
    overlap12_1e8 = [hard_1e8_all[0], hard_1e8_all[3], hard_1e8_all[1], hard_1e8_all[2]]
    overlap12_mid = overlap12_1e6 + overlap12_1e7 + overlap12_1e8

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
    overlap48 = overlap12_mid + high_v335a

    adv_primorials = [250_002_060, 500_029_530, 1_000_089_090]
    adv_D_stress = [250_013_558, 500_001_138, 250_297_508, 493_896_118, 1_015_530_248]
    adv_dense_D = adv_primorials + adv_D_stress
    adv_pow2 = [2 ** 28, 2 ** 29, 2 ** 30]
    adv_coprime97 = [250_000_094, 250_000_084, 500_000_024, 1_000_000_094, 1_000_000_042]
    adv_min_s = adv_pow2 + adv_coprime97
    adv_contrast_5e8 = [500_000_022, 500_000_028, 500_000_048, 500_000_054]
    adv_contrast_1e9 = [1_000_000_030, 1_000_000_036, 1_000_000_044, 1_000_000_050]
    adv_contrast_6_12 = adv_contrast_5e8 + adv_contrast_1e9
    adv24 = adv_dense_D + adv_min_s + adv_contrast_6_12

    unique_E = overlap48 + adv24
    assert len(unique_E) == 72 and len(set(unique_E)) == 72

    groups = {
        "overlap48": overlap48,
        "overlap12_mid": overlap12_mid,
        "overlap12_1e6": overlap12_1e6,
        "overlap12_1e7": overlap12_1e7,
        "overlap12_1e8": overlap12_1e8,
        "hard_2.5e8": hard_250m,
        "hard_5e8": hard_500m,
        "hard_1e9": hard_1b,
        "adv24": adv24,
        "adv_dense_D": adv_dense_D,
        "adv_min_s": adv_min_s,
        "adv_contrast_6_12": adv_contrast_6_12,
        "past_223M_all60": [E for E in unique_E if E > 223_093_290],
        "all_unique": unique_E,
    }
    return unique_E, groups


# --- Per-Target Analysis (Probes 1, 2, 3, 4) ------------------------------------

W_SPEC = (
    ("W3_30", 30, (2, 3, 5)),
    ("W4_210", 210, (2, 3, 5, 7)),
    ("W5_2310", 2310, (2, 3, 5, 7, 11)),
)

Z_SWEEP_CUTS = (23, 37, 53, 97, 199, 0)  # 0 denotes full C_3


def analyze_target(E, bank_all, facs, prims):
    c3 = icbrt(E)
    p0 = next_prime_above(c3, bank_all)
    P2 = p0 * p0
    sq = isqrt(E)
    lo = 7
    win = P2 - lo

    idx_c3 = bisect_right(bank_all, c3)
    idx_sq = bisect_right(bank_all, sq)
    head = bank_all[:idx_c3]
    late = bank_all[idx_c3:idx_sq]
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]
    assert len(Qdiv) <= 2

    P, is_P, mask_odd = build_x_rough_block(c3, p0, head)
    is_y_rough, _ = build_y_rough_mask(E, P2, head)

    S = [x for x in P if E - x >= 2 and is_y_rough[x]]
    is_S = bytearray(P2)
    for x in S:
        is_S[x] = 1
    tick("extremisCarrierV")

    s = len(S)
    s2 = s * s
    P_card = len(P)
    rho = Fraction(s, P_card)
    rho2 = rho * rho

    # Exact divisor hits D (unconditionally <= 2)
    div_hit_set = set()
    for q in Qdiv:
        r = E % q
        start = lo + ((r - lo % q) % q)
        for x in range(start, P2, q):
            if is_S[x]:
                div_hit_set.add(x)
    D = len(div_hit_set)
    assert D <= len(Qdiv) <= 2

    H = harmonic_exact(Q)
    h_pronic = pronic_harmonic_upper(Q, facs, prims)
    assert H <= h_pronic
    one_minus_D = 1 - Fraction(D, s)
    rhs_a0_D = one_minus_D * one_minus_D
    one_minus_2 = 1 - Fraction(2, s)
    rhs_a0_2 = one_minus_2 * one_minus_2  # Compiled binary_alpha0_after_prefix RHS!

    # Exact per-q counts + dual x-arm incidence + band split
    bands = ("D", "T", "S")
    NR = {}
    hits_S = {}
    x_qs = {x: [] for x in S}
    band_of_q = {}
    band_q_cnt = {b: 0 for b in bands}
    band_qnr = {b: 0 for b in bands}
    band_T = {b: 0 for b in bands}
    band_max_nq = {b: 0 for b in bands}
    band_hist = {b: {"0": 0, "1": 0, "2": 0, "3": 0, "4+": 0} for b in bands}

    sum_nr = 0
    sum_qnr = 0
    sum_qnr2 = 0
    T_total = 0
    L_total = 0

    # EFT-OFF-3 naive L1 pointwise soundness audit
    L1_qnr_total = 0
    L1_qnr_bandS = 0
    L1_false_q_cnt = 0
    L1_false_bandTS_cnt = 0

    for q in Q:
        r = E % q
        start = lo + ((r - lo % q) % q)
        hs = [x for x in range(start, P2, q) if is_S[x]]
        nq = len(hs)
        NR[q] = nq
        hits_S[q] = hs
        for x in hs:
            x_qs[x].append(q)

        b = "D" if q <= s else ("T" if q <= 2 * s else "S")
        band_of_q[q] = b
        band_q_cnt[b] += 1
        tq = q * nq * (nq - 1)
        lq = (2 * s - q) * nq
        sum_nr += nq
        sum_qnr += q * nq
        sum_qnr2 += q * nq * nq
        T_total += tq
        L_total += lq
        band_qnr[b] += q * nq
        band_T[b] += tq
        if nq > band_max_nq[b]:
            band_max_nq[b] = nq
        hk = str(nq) if nq <= 3 else "4+"
        band_hist[b][hk] += 1

        cap_l1 = (s // q) + 1
        L1_qnr_total += q * cap_l1
        if b == "S":
            L1_qnr_bandS += q * cap_l1
        if nq > cap_l1:
            L1_false_q_cnt += 1
            if b != "D":
                L1_false_bandTS_cnt += 1
        tick("armRightCount")

    TL_total = T_total - L_total
    linear_zero = Fraction(sum_qnr, s2)
    pair_zero = Fraction(T_total, s2)
    E_zero = linear_zero + pair_zero
    alpha0_actual_h_D = (h_pronic * E_zero) / rhs_a0_D
    alpha0_actual_h_2 = (h_pronic * E_zero) / rhs_a0_2

    # =========================================================================
    # PROBE 1A: Pointwise #168 bonfPoly(2m) Even-Geode on W_3, W_4, W_5 + z-sweep
    # =========================================================================
    # Build W_k coprime masks and mid-bank omega arrays for W_3, W_4, W_5
    # Optimization: compute W_5 coprime & separate omega_x / omega_y on (11, C_3] once,
    # and compute W_3/W_4 omega directly in O(P2 * log log C3).
    p1_pointwise = {}
    w5_caps_exact = {}
    w5_bonf4_caps = {}
    w5_bonf4_offdiag_T = 0
    w5_bonf6_offdiag_T = 0
    w5_bonf4_lin = 0
    w5_bonf6_lin = 0
    w5_sym_163_lin = 0

    for wkey, W_mod, w_primes in W_SPEC:
        pmax_w = w_primes[-1]
        wcop = bytearray(b"\x01") * P2
        for a in range(lo):
            wcop[a] = 0
        for p in w_primes:
            stx = lo + ((p - lo % p) % p)
            for a in range(stx, P2, p):
                wcop[a] = 0
            r = E % p
            sty = lo + ((r - lo % p) % p)
            for a in range(sty, P2, p):
                wcop[a] = 0

        om = bytearray(P2)
        om_x = bytearray(P2) if wkey == "W5_2310" else None
        om_y = bytearray(P2) if wkey == "W5_2310" else None
        for p in head:
            if p <= pmax_w:
                continue
            stx = lo + ((p - lo % p) % p)
            r = E % p
            sty = lo + ((r - lo % p) % p)
            for a in range(stx, P2, p):
                om[a] += 1
                if om_x is not None:
                    om_x[a] += 1
            if r != 0:
                for a in range(sty, P2, p):
                    om[a] += 1
                    if om_y is not None:
                        om_y[a] += 1
            elif om_y is not None:
                for a in range(sty, P2, p):
                    om_y[a] += 1
        tick("bonf_omega_bank_builds")

        # Also check exact #163 symbolic clip for W_5 (EFT-OFF-1 baseline)
        b_cnt_w = 1
        for p in w_primes:
            b_cnt_w *= (p - 1) if (E % p == 0) else (p - 2)

        b0_lin = 0
        b2_lin = 0
        b4_lin = 0
        b6_lin = 0
        b2x2_lin = 0
        b0_T = 0
        b2_T_off = 0
        b4_T_sq = 0
        b4_T_off = 0
        b6_T_off = 0
        b4_min_lin = 0
        b4_min_T_sq = 0
        max_om_seen = 0

        bt2 = BONF_TBL[2]
        bt4 = BONF_TBL[4]
        bt6 = BONF_TBL[6]

        for q in Q:
            r = E % q
            st = lo + ((r - lo % q) % q)
            s0 = 0
            s2_b = 0
            s2_sq = 0
            s4_b = 0
            s4_sq = 0
            s6_b = 0
            s6_sq = 0
            s22 = 0
            for x in range(st, P2, q):
                if wcop[x]:
                    s0 += 1
                    o = om[x]
                    if o > max_om_seen:
                        max_om_seen = o
                    v2 = bt2[o]
                    v4 = bt4[o]
                    v6 = bt6[o]
                    s2_b += v2
                    s2_sq += v2 * v2
                    s4_b += v4
                    s4_sq += v4 * v4
                    s6_b += v6
                    s6_sq += v6 * v6
                    if om_x is not None:
                        s22 += bt2[om_x[x]] * bt2[om_y[x]]

            nq = NR[q]
            assert nq <= s0 and nq <= s2_b and nq <= s4_b and nq <= s6_b
            assert nq * (nq - 1) <= s2_b * s2_b - s2_sq
            assert nq * (nq - 1) <= s4_b * s4_b - s4_sq <= s4_b * (s4_b - 1 if s4_b > 0 else 0)
            assert nq * (nq - 1) <= s6_b * s6_b - s6_sq

            b0_lin += q * s0
            b2_lin += q * s2_b
            b4_lin += q * s4_b
            b6_lin += q * s6_b
            b0_T += q * s0 * (s0 - 1 if s0 > 0 else 0)
            b2_T_off += q * (s2_b * s2_b - s2_sq)
            b4_T_sq += q * s4_b * (s4_b - 1 if s4_b > 0 else 0)
            b4_T_off += q * (s4_b * s4_b - s4_sq)
            b6_T_off += q * (s6_b * s6_b - s6_sq)
            c4m = s4_b if s4_b < s0 else s0
            b4_min_lin += q * c4m
            b4_min_T_sq += q * c4m * (c4m - 1 if c4m > 0 else 0)

            if wkey == "W5_2310":
                assert nq <= s22
                b2x2_lin += q * s22
                w5_caps_exact[q] = s0
                w5_bonf4_caps[q] = c4m
                t_full, rem_len = divmod(win, q * W_mod)
                rem_slots = (rem_len + q - 1) // q
                n_sym = t_full * b_cnt_w + (b_cnt_w if b_cnt_w < rem_slots else rem_slots)
                assert s0 <= n_sym
                w5_sym_163_lin += q * n_sym

        a0_b0 = rdiv(rmul(h_pronic, Fraction(b0_lin + b0_T, s2)), rhs_a0_2)
        a0_b2 = rdiv(rmul(h_pronic, Fraction(b2_lin + b2_T_off, s2)), rhs_a0_2)
        a0_b4_sq = rdiv(rmul(h_pronic, Fraction(b4_lin + b4_T_sq, s2)), rhs_a0_2)
        a0_b4_off = rdiv(rmul(h_pronic, Fraction(b4_lin + b4_T_off, s2)), rhs_a0_2)
        a0_b6_off = rdiv(rmul(h_pronic, Fraction(b6_lin + b6_T_off, s2)), rhs_a0_2)

        entry = {
            "max_omega_seen": max_om_seen,
            "B0_lin_ratio": Fraction(b0_lin, sum_qnr),
            "B2_lin_ratio": Fraction(b2_lin, sum_qnr),
            "B4_lin_ratio": Fraction(b4_lin, sum_qnr),
            "B6_lin_ratio": Fraction(b6_lin, sum_qnr),
            "B4_min_lin_ratio": Fraction(b4_min_lin, sum_qnr),
            "B0_pair_ratio": Fraction(b0_T, T_total) if T_total else Fraction(1),
            "B2_pair_off_ratio": Fraction(b2_T_off, T_total) if T_total else Fraction(1),
            "B4_pair_sq_ratio": Fraction(b4_T_sq, T_total) if T_total else Fraction(1),
            "B4_pair_off_ratio": Fraction(b4_T_off, T_total) if T_total else Fraction(1),
            "B6_pair_off_ratio": Fraction(b6_T_off, T_total) if T_total else Fraction(1),
            "a0_B0": a0_b0,
            "a0_B2_off": a0_b2,
            "a0_B4_sq": a0_b4_sq,
            "a0_B4_off": a0_b4_off,
            "a0_B6_off": a0_b6_off,
        }
        if wkey == "W5_2310":
            entry["B2x2_lin_ratio"] = Fraction(b2x2_lin, sum_qnr)
            # Power-stretch depth check: 13*17*19*23*29 = 2,800,733 > P2 => omega_x <= 4, omega_y <= 4 => omega <= 8!
            entry["depth_le_8_certified"] = bool(P2 < 2_800_733 and max_om_seen <= 8)
            w5_bonf4_lin = b4_lin
            w5_bonf4_offdiag_T = b4_T_off
            w5_bonf6_lin = b6_lin
            w5_bonf6_offdiag_T = b6_T_off
        p1_pointwise[wkey] = entry

    # W_5 z-sweep for Bonf2 and Bonf4 (showing U-shaped Bonf2 trough vs monotonic Bonf4!)
    w5_cop = bytearray(b"\x01") * P2
    for a in range(lo):
        w5_cop[a] = 0
    for p in (2, 3, 5, 7, 11):
        for a in range(lo + ((p - lo % p) % p), P2, p):
            w5_cop[a] = 0
        r = E % p
        for a in range(lo + ((r - lo % p) % p), P2, p):
            w5_cop[a] = 0

    w5_z_sweep = {}
    om_inc = bytearray(P2)
    prev_z = 11
    bt2 = BONF_TBL[2]
    bt4 = BONF_TBL[4]
    for z_raw in Z_SWEEP_CUTS:
        z_eff = c3 if z_raw == 0 else min(z_raw, c3)
        z_lbl = "C3" if z_raw == 0 else str(z_raw)
        for p in head:
            if prev_z < p <= z_eff:
                for a in range(lo + ((p - lo % p) % p), P2, p):
                    om_inc[a] += 1
                r = E % p
                if r != 0:
                    for a in range(lo + ((r - lo % p) % p), P2, p):
                        om_inc[a] += 1
        prev_z = z_eff
        z_b2_lin = 0
        z_b4_lin = 0
        for q in Q:
            r = E % q
            st = lo + ((r - lo % q) % q)
            s2v = 0
            s4v = 0
            for x in range(st, P2, q):
                if w5_cop[x]:
                    o = om_inc[x]
                    s2v += bt2[o]
                    s4v += bt4[o]
            assert NR[q] <= s2v and NR[q] <= s4v
            z_b2_lin += q * s2v
            z_b4_lin += q * s4v
        w5_z_sweep[z_lbl] = {
            "z_eff": z_eff,
            "Bonf2_over_lin0": Fraction(z_b2_lin, sum_qnr),
            "Bonf4_over_lin0": Fraction(z_b4_lin, sum_qnr),
        }
    tick("bonf_w5_z_sweeps")

    # =========================================================================
    # PROBE 1B: Purely Symbolic Main + Rem (Bonf2, LPF-Tree, Quad-2D Selberg)
    # =========================================================================
    B6 = 2 if E % 3 == 0 else 1
    B30 = B6 * (4 if E % 5 == 0 else 3)
    ps_ge3 = [p for p in head if p >= 3]
    ps_ge5 = [p for p in head if p >= 5]
    ps_ge7 = [p for p in head if p >= 7]

    # (i) Purely Symbolic Bonf2 on W_2 = 6: fixed z in (7, 13, 29) vs q-adaptive z_q
    sym_b2_grid = [3, 5, 7, 11, 13, 17, 19, 23, 29, 37]
    sym_b2_tbl = {
        z: sym_bonf2_2d_exact(E, ps_ge5, z) for z in sym_b2_grid if z <= c3
    }
    sym_b2_fixed = {7: Fraction(0), 13: Fraction(0), 29: Fraction(0)}
    sym_b2_adapt = Fraction(0)

    # (ii) Purely Symbolic LPF Recursive Tree (beta=2, d <= D) on W_2 = 6: fixed vs q-adaptive
    sym_tree_grid = [1, 25, 49, 121, 200, 400]
    sym_tree_tbl = {D_lim: lpf_tree_2d_exact(E, ps_ge5, D_lim) for D_lim in sym_tree_grid}
    sym_tree_fixed49 = Fraction(0)
    sym_tree_adapt = Fraction(0)

    # (iii) Pure-Q Selberg 2D Quadratic Form on W_0=1, W_1=2, W_2=6, W_3=30
    q2_w0_tbl = {R: quad_2d_exact(E, head, R, True) for R in (1, 2, 3, 5, 7, 10, 14, 20)}
    q2_w1_tbl = {R: quad_2d_exact(E, ps_ge3, R, True) for R in (1, 3, 5, 7, 11, 15, 21)}
    q2_w2_tbl = {R: quad_2d_exact(E, ps_ge5, R, True) for R in (1, 5, 7, 11, 13, 17, 23, 30, 40)}
    q2_w3_tbl = {R: quad_2d_exact(E, ps_ge7, R, True) for R in (1, 7, 11, 13, 17)}

    # Global Rem=0 Main-Term-Only floor at R in {10, 30, 100, 300, min(600, C3)}
    global_main_only = {}
    for R_m in (10, 30, 100, 300, 600):
        R_eff = min(R_m, c3)
        invG0, _, _ = quad_2d_exact(E, head, R_eff, False)
        invG2, _, _ = quad_2d_exact(E, ps_ge5, R_eff, False)
        m0_tot = len(Q) * win * invG0
        m2_tot = len(Q) * Fraction(win * B6, 6) * invG2
        global_main_only[f"R{R_m}"] = {
            "R_eff": R_eff,
            "W0_main_over_lin0": m0_tot / sum_qnr,
            "W2_main_over_lin0": m2_tot / sum_qnr,
        }

    # Evaluate per-q symbolic bounds (fixed vs q-adaptive) and combined best integer cap u_q^{sym}
    selb_w0_fixed5 = Fraction(0)
    selb_w0_adapt = Fraction(0)
    selb_w1_adapt = Fraction(0)
    selb_w2_fixed7 = Fraction(0)
    selb_w2_adapt = Fraction(0)
    selb_w2_adapt_main = Fraction(0)
    selb_w2_adapt_rem = Fraction(0)
    selb_w3_adapt = Fraction(0)
    selb_w2_band = {b: Fraction(0) for b in bands}
    selb_w3_band = {b: Fraction(0) for b in bands}
    R_w2_sum_band = {b: 0 for b in bands}

    caps_sym_int = {}
    sym_best_lin_int = 0
    sym_best_band_int = {b: 0 for b in bands}
    w0_bonf0_lin_int = 0

    for q in Q:
        b = band_of_q[q]
        nq = NR[q]
        Lq1 = Fraction(win, q)
        Lq2 = Fraction(win, 2 * q)
        Lq6 = Fraction(win, 6 * q)
        Lq30 = Fraction(win, 30 * q)

        # EFT-OFF-4 unscreened Bonf0 on W_0 = 1: exact ceil(win / q)
        u_bonf0 = (win + q - 1) // q
        assert nq <= u_bonf0
        w0_bonf0_lin_int += q * u_bonf0

        # Symbolic Bonf2 on W_2 = 6
        best_b2 = None
        for z_c, (mc, rm) in sym_b2_tbl.items():
            val = B6 * (Lq6 * mc + rm)
            assert nq <= val
            if z_c in sym_b2_fixed:
                sym_b2_fixed[z_c] += q * val
            if best_b2 is None or val < best_b2:
                best_b2 = val
        sym_b2_adapt += q * best_b2

        # Symbolic LPF-Tree on W_2 = 6
        best_tr = None
        for D_lim, (mc, rm, _) in sym_tree_tbl.items():
            val = B6 * (Lq6 * mc + rm)
            assert nq <= val
            if D_lim == 49:
                sym_tree_fixed49 += q * val
            if best_tr is None or val < best_tr:
                best_tr = val
        sym_tree_adapt += q * best_tr

        # Pure-Q Selberg 2D: W_0, W_1, W_2, W_3
        best_w0 = None
        for R, (invG, rem_abs, _) in q2_w0_tbl.items():
            val = Lq1 * invG + rem_abs
            if R == 5:
                selb_w0_fixed5 += q * val
            if best_w0 is None or val < best_w0:
                best_w0 = val
        assert nq <= best_w0
        selb_w0_adapt += q * best_w0

        best_w1 = min(Lq2 * invG + rem_abs for invG, rem_abs, _ in q2_w1_tbl.values())
        assert nq <= best_w1
        selb_w1_adapt += q * best_w1

        best_w2 = None
        best_w2_m = None
        best_w2_r = None
        best_w2_R = 1
        for R, (invG, rem_abs, _) in q2_w2_tbl.items():
            m_part = B6 * Lq6 * invG
            r_part = B6 * rem_abs
            val = m_part + r_part
            if R == 7:
                selb_w2_fixed7 += q * val
            if best_w2 is None or val < best_w2:
                best_w2 = val
                best_w2_m = m_part
                best_w2_r = r_part
                best_w2_R = R
        assert nq <= best_w2
        selb_w2_adapt += q * best_w2
        selb_w2_adapt_main += q * best_w2_m
        selb_w2_adapt_rem += q * best_w2_r
        selb_w2_band[b] += q * best_w2
        R_w2_sum_band[b] += best_w2_R

        best_w3 = min(B30 * (Lq30 * invG + rem_abs) for invG, rem_abs, _ in q2_w3_tbl.values())
        assert nq <= best_w3
        selb_w3_adapt += q * best_w3
        selb_w3_band[b] += q * best_w3

        # Exact #163 symbolic floor on W_2=6 and W_3=30
        t6, rem6 = divmod(win, 6 * q)
        c6_163 = t6 * B6 + (B6 if B6 < (rem6 + q - 1) // q else (rem6 + q - 1) // q)
        t30, rem30 = divmod(win, 30 * q)
        c30_163 = t30 * B30 + (B30 if B30 < (rem30 + q - 1) // q else (rem30 + q - 1) // q)

        # Best 100% sound integer symbolic cap u_q^{sym} = floor(min(...))
        u_sym = min(rfloor(best_w2), rfloor(best_w3), rfloor(best_tr), c6_163, c30_163)
        assert nq <= u_sym, f"Symbolic cap unsound on E={E}, q={q}: nq={nq} > u_sym={u_sym}"
        caps_sym_int[q] = u_sym
        sym_best_lin_int += q * u_sym
        sym_best_band_int[b] += q * u_sym

    # =========================================================================
    # PROBE 2: Dual x-Arm Profile + Greedy Conservation Dual + Transposed (q, m)
    # =========================================================================
    m0_cnt = 0
    m1_cnt = 0
    m2_cnt = 0
    dual_qsum_m1 = 0
    dual_qsum_m2 = 0
    max_m2_gap = 0
    for x in S:
        qs = x_qs[x]
        lq_len = len(qs)
        if lq_len == 0:
            m0_cnt += 1
        elif lq_len == 1:
            m1_cnt += 1
            dual_qsum_m1 += qs[0]
        elif lq_len == 2:
            m2_cnt += 1
            q1, q2 = (qs[0], qs[1]) if qs[0] < qs[1] else (qs[1], qs[0])
            assert q1 * q2 == E - x
            dual_qsum_m2 += q1 + q2
            if q2 - q1 > max_m2_gap:
                max_m2_gap = q2 - q1
        else:
            raise AssertionError(f"m_Q(x) >= 3 impossible on E={E}, x={x}")
    assert dual_qsum_m1 + dual_qsum_m2 == sum_qnr
    amiss_cnt = m1_cnt + m2_cnt
    assert amiss_cnt + m2_cnt == sum_nr

    # Unconditional pure-N upper bound on |gpf_dbl_ext|:
    # Any x in S with m_Q(x) = 2 has E - x = q1*q2 with q1 < q2 <= sq and E - x > E - P2,
    # hence q1 > (E - P2) // sq, so both q1, q2 lie in Q_top = {q in Q : q > (E - P2)//sq}!
    q_dbl_lo = (E - P2) // sq
    q_dbl_cnt = sum(1 for q in Q if q > q_dbl_lo)
    gpf_dbl_ub = q_dbl_cnt * (q_dbl_cnt - 1) // 2
    assert m2_cnt <= gpf_dbl_ub
    N_tot_ub = s + gpf_dbl_ub
    assert sum_nr <= N_tot_ub

    # Zero-sieve dual x-arm bound: sum q*n_q <= sq * (s + gpf_dbl_ub)
    dual_triv_lin = Fraction(sq * N_tot_ub, s2)
    assert linear_zero <= dual_triv_lin

    # Greedy Conservation Dual LP on: (a) symbolic u_sym, (b) exact W_5, (c) pointwise Bonf4
    g_sym_lin_int, g_sym_qcut = greedy_linear_exact(Q, caps_sym_int, N_tot_ub)
    g_sym_pair_int = greedy_convex_pair_exact(Q, caps_sym_int, N_tot_ub)
    g_sym_tot_int = greedy_total_sq_exact(Q, caps_sym_int, N_tot_ub)
    assert sum_qnr <= g_sym_lin_int and T_total <= g_sym_pair_int and (sum_qnr + T_total) <= g_sym_tot_int

    g_w5_lin_int, g_w5_qcut = greedy_linear_exact(Q, w5_caps_exact, N_tot_ub)
    g_w5_pair_int = greedy_convex_pair_exact(Q, w5_caps_exact, N_tot_ub)
    g_w5_tot_int = greedy_total_sq_exact(Q, w5_caps_exact, N_tot_ub)
    assert sum_qnr <= g_w5_lin_int and T_total <= g_w5_pair_int and (sum_qnr + T_total) <= g_w5_tot_int

    g_b4_lin_int, g_b4_qcut = greedy_linear_exact(Q, w5_bonf4_caps, N_tot_ub)
    g_b4_pair_int = greedy_convex_pair_exact(Q, w5_bonf4_caps, N_tot_ub)
    g_b4_tot_int = greedy_total_sq_exact(Q, w5_bonf4_caps, N_tot_ub)
    assert sum_qnr <= g_b4_lin_int and T_total <= g_b4_pair_int and (sum_qnr + T_total) <= g_b4_tot_int

    # Transposed (q, m) cofactor duality across splits Q_split in {floor(E^{5/12}), s, 2s}
    Q_512 = floor_pow_5_12(E)
    split_specs = [("E_5_12", Q_512), ("s", s), ("2s", 2 * s)]
    transposed_splits = {}
    for sp_lbl, Q_sp in split_specs:
        if Q_sp >= sq:
            transposed_splits[sp_lbl] = {"active": False, "Q_split": Q_sp}
            continue
        Q_hi = [q for q in Q if q > Q_sp]
        act_hi = sum(q * NR[q] for q in Q_hi)
        # Direct q-side #163 symbolic W_2=6 & W_3=30 on Q_hi
        dir_w2 = 0
        dir_w3 = 0
        for q in Q_hi:
            t6, r6 = divmod(win, 6 * q)
            dir_w2 += q * (t6 * B6 + (B6 if B6 < (r6 + q - 1) // q else (r6 + q - 1) // q))
            t30, r30 = divmod(win, 30 * q)
            dir_w3 += q * (t30 * B30 + (B30 if B30 < (r30 + q - 1) // q else (r30 + q - 1) // q))

        # Transposed m-side: ALL primes m in ((E - P2)//sq, (E - 7)//Q_sp] (100% sound, includes any m | E!)
        m_lo = (E - P2) // sq
        m_hi = (E - lo) // Q_sp
        i_lo = bisect_right(bank_all, m_lo)
        i_hi = bisect_right(bank_all, m_hi)
        M_primes = bank_all[i_lo:i_hi]
        trans_w2 = 0
        trans_w3 = 0
        for m in M_primes:
            q_lo_m = (E - P2) // m
            if Q_sp > q_lo_m:
                q_lo_m = Q_sp
            q_hi_m = (E - lo) // m
            if sq < q_hi_m:
                q_hi_m = sq
            if q_hi_m <= q_lo_m:
                continue
            seg_len = q_hi_m - q_lo_m
            # For fixed prime m > C3: q and E - q*m are W_k-coprime -> at most B_k(E) classes per W_k
            # (or if m | E, x = E - q*m = m*(E/m - q) can't be prime unless E/m - q = 1, at most 1 hit <= B_k!)
            t6, r6 = divmod(seg_len, 6)
            c6 = t6 * B6 + (B6 if B6 < r6 else r6)
            t30, r30 = divmod(seg_len, 30)
            c30 = t30 * B30 + (B30 if B30 < r30 else r30)
            trans_w2 += q_hi_m * c6
            trans_w3 += q_hi_m * c30
        assert act_hi <= dir_w2 and act_hi <= dir_w3
        assert act_hi <= trans_w2 and act_hi <= trans_w3
        tick("transposed_qm_split_evals")
        transposed_splits[sp_lbl] = {
            "active": True,
            "Q_split": Q_sp,
            "Q_hi_card": len(Q_hi),
            "M_primes_card": len(M_primes),
            "act_hi": act_hi,
            "L_q_min": Fraction(win, sq),
            "L_q_max": Fraction(win, Q_sp),
            "L_m_min": Fraction(win, m_hi) if m_hi > 0 else Fraction(0),
            "L_m_max": Fraction(win, m_lo + 1),
            "Dir_W2_over_act": Fraction(dir_w2, act_hi) if act_hi else None,
            "Trans_W2_over_act": Fraction(trans_w2, act_hi) if act_hi else None,
            "Dir_W3_over_act": Fraction(dir_w3, act_hi) if act_hi else None,
            "Trans_W3_over_act": Fraction(trans_w3, act_hi) if act_hi else None,
        }

    # =========================================================================
    # PROBE 3: (O2) pairZero Anatomy + 4-Tuple GEM-08 Symbolic + Joint AlphaZero
    # =========================================================================
    k_mod6_T = {0: 0, 2: 0, 4: 0}
    k_bin_T = {"k_le_10": 0, "k_11_60": 0, "k_gt_60": 0}
    for q in Q:
        hs = hits_S[q]
        cS = len(hs)
        for i in range(cS):
            xi = hs[i]
            for j in range(i + 1, cS):
                kq, rem = divmod(hs[j] - xi, q)
                assert rem == 0
                k_mod6_T[kq % 6] += 2 * q
                kb = "k_le_10" if kq <= 10 else ("k_11_60" if kq <= 60 else "k_gt_60")
                k_bin_T[kb] += 2 * q
    assert sum(k_mod6_T.values()) == T_total

    # Direct per-(q, k) 4-tuple symbolic bounds (W_2=6, W_3=30 + GEM-08 vs no-GEM-08, W_2 + Quad4 Selberg)
    step_k = 6 if (E % 3 != 0) else 2
    sym4_w2 = 0
    sym4_w3_gem08 = 0
    sym4_w3_nogem08 = 0
    sym4_selb_gem08 = 0
    b5_worst = 4 if (E % 5 == 0) else 3
    e_mod5 = E % 5
    e_mod7 = E % 7
    e_mod11 = E % 11
    e_mod3_zero = (E % 3 == 0)

    for q in Q:
        kmax = (win - 1) // q
        q5 = q % 5
        q7 = q % 7
        q11 = q % 11
        for k in range(step_k, kmax + 1, step_k):
            seg = win - k * q
            b6_4 = 1 if (not e_mod3_zero) else (2 if k % 3 == 0 else 1)
            t6, r6 = divmod(seg, 6 * q)
            r6_s = (r6 + q - 1) // q
            c6 = t6 * b6_4 + (b6_4 if b6_4 < r6_s else r6_s)
            sym4_w2 += 2 * q * c6

            kq5 = (k * q5) % 5
            nu5 = len({0, (-kq5) % 5, e_mod5, (e_mod5 - kq5) % 5})
            b5_4 = 5 - nu5
            b30_4 = b6_4 * b5_4
            t30, r30 = divmod(seg, 30 * q)
            r30_s = (r30 + q - 1) // q
            c30 = t30 * b30_4 + (b30_4 if b30_4 < r30_s else r30_s)
            sym4_w3_gem08 += 2 * q * c30

            b30_w = b6_4 * b5_worst
            c30_w = t30 * b30_w + (b30_w if b30_w < r30_s else r30_s)
            sym4_w3_nogem08 += 2 * q * c30_w

            # 4-tuple pure-Q Selberg on W_2=6 with exact GEM-08 (nu5, nu7, nu11)
            kq7 = (k * q7) % 7
            nu7 = len({0, (-kq7) % 7, e_mod7, (e_mod7 - kq7) % 7})
            kq11 = (k * q11) % 11
            nu11 = len({0, (-kq11) % 11, e_mod11, (e_mod11 - kq11) % 11})
            opts4 = get_quad4_options(nu5, nu7, nu11)
            Lq6_qk = Fraction(seg, 6 * q)
            best_qk_int = c30
            for invG4, rem4 in opts4:
                val4 = rfloor(b6_4 * (Lq6_qk * invG4 + rem4))
                if val4 < best_qk_int:
                    best_qk_int = val4
            sym4_selb_gem08 += 2 * q * best_qk_int
    assert T_total <= sym4_selb_gem08 <= sym4_w3_gem08 <= sym4_w3_nogem08
    tick("sym4_gem08_pair_evals")

    # Band-decoupled oracle check: sum_b (max_{q in b} n_q - 1) * sum_{q in b} q*n_q
    band_max_decoupled_T = sum(
        (band_max_nq[b] - 1 if band_max_nq[b] > 0 else 0) * band_qnr[b] for b in bands
    )
    assert T_total <= band_max_decoupled_T

    # Joint AlphaZero Margin Test (using compiled (1 - 2/s)^2 denominator!)
    a0_sym_raw_pair4 = rdiv(
        rmul(h_pronic, Fraction(sym_best_lin_int + sym4_selb_gem08, s2)), rhs_a0_2
    )
    a0_sym_greedy = rdiv(rmul(h_pronic, Fraction(g_sym_tot_int, s2)), rhs_a0_2)
    a0_w5_greedy = rdiv(rmul(h_pronic, Fraction(g_w5_tot_int, s2)), rhs_a0_2)
    a0_b4_greedy = rdiv(rmul(h_pronic, Fraction(g_b4_tot_int, s2)), rhs_a0_2)
    a0_w5_sym163_lin_only = rdiv(rmul(h_pronic, Fraction(w5_sym_163_lin, s2)), rhs_a0_2)

    # =========================================================================
    # PROBE 4: EFT-OFF-2 Raw M3 (recomputed exactly for 46/60 breach verification)
    # =========================================================================
    per_q_k = get_rung_qk_counts(c3, P2, mask_odd, late)
    max_k = (P2 - 1) // late[0] if late else 2
    if max_k % 2 == 1:
        max_k -= 1
    if max_k < 2:
        max_k = 2
    B_ge5, L_m3, int_w3 = build_scaled_m3_weights(E, head, max_k, bank_all)
    avg_m3_pairs = []
    for q in Q:
        q_m3 = 0
        for k, c in per_q_k[q]:
            q_m3 += 2 * c * int_w3[k]
        if q_m3:
            avg_m3_pairs.append((q * q_m3, q - 1))
    M3_raw = (rho2 * B_ge5 / L_m3) * sum_pairs_bs(avg_m3_pairs)
    tick("m3_raw_ablation_evals")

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
        "D": D,
        "T": T_total,
        "L": L_total,
        "TL": TL_total,
        "sum_nr": sum_nr,
        "sum_qnr": sum_qnr,
        "sum_qnr2": sum_qnr2,
        "H": H,
        "h_pronic": h_pronic,
        "linear_zero": linear_zero,
        "pair_zero": pair_zero,
        "alpha0_actual_h_D": alpha0_actual_h_D,
        "alpha0_actual_h_2": alpha0_actual_h_2,
        # Probe 1
        "p1_pointwise": p1_pointwise,
        "w5_z_sweep": w5_z_sweep,
        "sym_b2_fixed7": sym_b2_fixed[7] / sum_qnr,
        "sym_b2_fixed13": sym_b2_fixed[13] / sum_qnr,
        "sym_b2_fixed29": sym_b2_fixed[29] / sum_qnr,
        "sym_b2_adapt": sym_b2_adapt / sum_qnr,
        "sym_tree_fixed49": sym_tree_fixed49 / sum_qnr,
        "sym_tree_adapt": sym_tree_adapt / sum_qnr,
        "selb_w0_fixed5": selb_w0_fixed5 / sum_qnr,
        "selb_w0_adapt": selb_w0_adapt / sum_qnr,
        "selb_w1_adapt": selb_w1_adapt / sum_qnr,
        "selb_w2_fixed7": selb_w2_fixed7 / sum_qnr,
        "selb_w2_adapt": selb_w2_adapt / sum_qnr,
        "selb_w2_adapt_main": selb_w2_adapt_main / sum_qnr,
        "selb_w2_adapt_rem": selb_w2_adapt_rem / sum_qnr,
        "selb_w3_adapt": selb_w3_adapt / sum_qnr,
        "selb_w2_band": {
            b: (selb_w2_band[b] / band_qnr[b] if band_qnr[b] else None) for b in bands
        },
        "selb_w3_band": {
            b: (selb_w3_band[b] / band_qnr[b] if band_qnr[b] else None) for b in bands
        },
        "R_w2_avg_band": {
            b: (Fraction(R_w2_sum_band[b], band_q_cnt[b]) if band_q_cnt[b] else None)
            for b in bands
        },
        "global_main_only": global_main_only,
        "sym_best_lin_over_lin0": Fraction(sym_best_lin_int, sum_qnr),
        "sym_best_lin_val": Fraction(sym_best_lin_int, s2),
        "sym_best_band_over_lin0": {
            b: (Fraction(sym_best_band_int[b], band_qnr[b]) if band_qnr[b] else None)
            for b in bands
        },
        # Probe 2
        "amiss_over_s": Fraction(amiss_cnt, s),
        "m2_cnt": m2_cnt,
        "m2_over_s": Fraction(m2_cnt, s),
        "m2_lin0_share": Fraction(dual_qsum_m2, sum_qnr),
        "avg_q_over_sq_given_hit": Fraction(sum_qnr, amiss_cnt * sq) if amiss_cnt else Fraction(0),
        "max_m2_gap": max_m2_gap,
        "P2_over_2sq": Fraction(P2, 2 * sq),
        "gpf_dbl_ub": gpf_dbl_ub,
        "dual_triv_lin": dual_triv_lin,
        "dual_triv_over_lin0": dual_triv_lin / linear_zero,
        "g_sym_lin": Fraction(g_sym_lin_int, s2),
        "g_sym_lin_over_lin0": Fraction(g_sym_lin_int, sum_qnr),
        "g_sym_qcut": g_sym_qcut,
        "g_sym_pair": Fraction(g_sym_pair_int, s2),
        "g_sym_pair_over_pair0": Fraction(g_sym_pair_int, T_total) if T_total else Fraction(1),
        "g_w5_lin_over_lin0": Fraction(g_w5_lin_int, sum_qnr),
        "g_w5_pair_over_pair0": Fraction(g_w5_pair_int, T_total) if T_total else Fraction(1),
        "g_b4_lin_over_lin0": Fraction(g_b4_lin_int, sum_qnr),
        "g_b4_pair_over_pair0": Fraction(g_b4_pair_int, T_total) if T_total else Fraction(1),
        "transposed_splits": transposed_splits,
        # Probe 3
        "band_T_share": {b: Fraction(band_T[b], T_total) if T_total else Fraction(0) for b in bands},
        "band_T_over_qnr": {
            b: (Fraction(band_T[b], band_qnr[b]) if band_qnr[b] else None) for b in bands
        },
        "band_max_nq": band_max_nq,
        "band_hist": band_hist,
        "k_mod6_share": {
            str(r6): (Fraction(k_mod6_T[r6], T_total) if T_total else Fraction(0))
            for r6 in (0, 2, 4)
        },
        "k_bin_share": {
            kb: (Fraction(k_bin_T[kb], T_total) if T_total else Fraction(0))
            for kb in ("k_le_10", "k_11_60", "k_gt_60")
        },
        "sym4_w2_over_T": Fraction(sym4_w2, T_total) if T_total else Fraction(1),
        "sym4_w3_gem08_over_T": Fraction(sym4_w3_gem08, T_total) if T_total else Fraction(1),
        "sym4_w3_nogem08_over_T": Fraction(sym4_w3_nogem08, T_total) if T_total else Fraction(1),
        "sym4_selb_gem08_over_T": Fraction(sym4_selb_gem08, T_total) if T_total else Fraction(1),
        "gem08_p5_gain": Fraction(sym4_w3_nogem08, sym4_w3_gem08) if sym4_w3_gem08 else Fraction(1),
        "band_max_decoupled_over_T": Fraction(band_max_decoupled_T, T_total) if T_total else Fraction(1),
        "a0_sym_raw_pair4": a0_sym_raw_pair4,
        "a0_sym_greedy": a0_sym_greedy,
        "a0_w5_greedy": a0_w5_greedy,
        "a0_b4_greedy": a0_b4_greedy,
        # Probe 4 ablations
        "off1_w5_sym163_over_lin0": Fraction(w5_sym_163_lin, sum_qnr),
        "off1_w5_sym163_a0_lin_only": a0_w5_sym163_lin_only,
        "off2_T_over_M3_raw": rdiv(T_total, M3_raw),
        "off2_M3_raw_underestimates": bool(rlt(M3_raw, T_total)),
        "off3_L1_over_lin0": Fraction(L1_qnr_total, sum_qnr),
        "off3_L1_bandS_over_lin0_bandS": (
            Fraction(L1_qnr_bandS, band_qnr["S"]) if band_qnr["S"] else None
        ),
        "off3_L1_false_q_cnt": L1_false_q_cnt,
        "off3_L1_false_bandTS_cnt": L1_false_bandTS_cnt,
        "off4_w0_bonf0_over_lin0": Fraction(w0_bonf0_lin_int, sum_qnr),
    }


def summarize_group(rows_list):
    if not rows_list:
        return {"count": 0}
    bands = ("D", "T", "S")
    n = len(rows_list)

    p1_pw_sum = {}
    for wkey, _, _ in W_SPEC:
        p1_pw_sum[wkey] = {
            "max_omega_seen": max(r["p1_pointwise"][wkey]["max_omega_seen"] for r in rows_list),
            "B0_lin_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B0_lin_ratio"] for r in rows_list], 4),
            "B2_lin_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B2_lin_ratio"] for r in rows_list], 4),
            "B4_lin_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B4_lin_ratio"] for r in rows_list], 4),
            "B6_lin_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B6_lin_ratio"] for r in rows_list], 4),
            "B4_pair_sq_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B4_pair_sq_ratio"] for r in rows_list], 4),
            "B4_pair_off_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B4_pair_off_ratio"] for r in rows_list], 4),
            "B6_pair_off_ratio": mm_mean_dec([r["p1_pointwise"][wkey]["B6_pair_off_ratio"] for r in rows_list], 4),
            "a0_B0": mm_mean_dec([r["p1_pointwise"][wkey]["a0_B0"] for r in rows_list], 4),
            "a0_B4_sq": mm_mean_dec([r["p1_pointwise"][wkey]["a0_B4_sq"] for r in rows_list], 4),
            "a0_B4_sq_pass": sum(1 for r in rows_list if rlt(r["p1_pointwise"][wkey]["a0_B4_sq"], 1)),
            "a0_B4_off": mm_mean_dec([r["p1_pointwise"][wkey]["a0_B4_off"] for r in rows_list], 4),
            "a0_B4_off_pass": sum(1 for r in rows_list if rlt(r["p1_pointwise"][wkey]["a0_B4_off"], 1)),
            "a0_B6_off": mm_mean_dec([r["p1_pointwise"][wkey]["a0_B6_off"] for r in rows_list], 4),
            "a0_B6_off_pass": sum(1 for r in rows_list if rlt(r["p1_pointwise"][wkey]["a0_B6_off"], 1)),
        }
        if wkey == "W5_2310":
            p1_pw_sum[wkey]["B2x2_lin_ratio"] = mm_mean_dec(
                [r["p1_pointwise"][wkey]["B2x2_lin_ratio"] for r in rows_list], 4
            )
            p1_pw_sum[wkey]["depth_le_8_certified_cnt"] = sum(
                1 for r in rows_list if r["p1_pointwise"][wkey]["depth_le_8_certified"]
            )

    z_sweep_sum = {}
    for z_raw in Z_SWEEP_CUTS:
        zl = "C3" if z_raw == 0 else str(z_raw)
        z_sweep_sum[zl] = {
            "Bonf2_over_lin0": mm_mean_dec([r["w5_z_sweep"][zl]["Bonf2_over_lin0"] for r in rows_list], 4),
            "Bonf4_over_lin0": mm_mean_dec([r["w5_z_sweep"][zl]["Bonf4_over_lin0"] for r in rows_list], 4),
        }

    gm_sum = {}
    for R_m in (10, 30, 100, 300, 600):
        rk = f"R{R_m}"
        gm_sum[rk] = {
            "W0_main_over_lin0": mm_mean_dec([r["global_main_only"][rk]["W0_main_over_lin0"] for r in rows_list], 4),
            "W2_main_over_lin0": mm_mean_dec([r["global_main_only"][rk]["W2_main_over_lin0"] for r in rows_list], 4),
        }

    trans_sum = {}
    for sp_lbl in ("E_5_12", "s", "2s"):
        act_rows = [r["transposed_splits"][sp_lbl] for r in rows_list if r["transposed_splits"][sp_lbl]["active"]]
        trans_sum[sp_lbl] = {
            "active_count": len(act_rows),
            "Dir_W2": mm_mean_dec([x["Dir_W2_over_act"] for x in act_rows], 4),
            "Trans_W2": mm_mean_dec([x["Trans_W2_over_act"] for x in act_rows], 4),
            "Dir_W3": mm_mean_dec([x["Dir_W3_over_act"] for x in act_rows], 4),
            "Trans_W3": mm_mean_dec([x["Trans_W3_over_act"] for x in act_rows], 4),
        }

    # Aggregate n_q histogram across group
    agg_hist = {b: {"0": 0, "1": 0, "2": 0, "3": 0, "4+": 0} for b in bands}
    for r in rows_list:
        for b in bands:
            for k_h, cnt_h in r["band_hist"][b].items():
                agg_hist[b][k_h] += cnt_h

    return {
        "count": n,
        "linear_zero": mm_mean_dec([r["linear_zero"] for r in rows_list], 6),
        "pair_zero": mm_mean_dec([r["pair_zero"] for r in rows_list], 6),
        "alpha0_actual_h_2": mm_mean_dec([r["alpha0_actual_h_2"] for r in rows_list], 6),
        # Probe 1
        "p1_pointwise": p1_pw_sum,
        "p1_w5_z_sweep": z_sweep_sum,
        "p1_symbolic": {
            "bonf2_W2_fixed7": mm_mean_dec([r["sym_b2_fixed7"] for r in rows_list], 4),
            "bonf2_W2_fixed13": mm_mean_dec([r["sym_b2_fixed13"] for r in rows_list], 4),
            "bonf2_W2_fixed29": mm_mean_dec([r["sym_b2_fixed29"] for r in rows_list], 4),
            "bonf2_W2_adapt": mm_mean_dec([r["sym_b2_adapt"] for r in rows_list], 4),
            "lpf_tree_W2_fixed49": mm_mean_dec([r["sym_tree_fixed49"] for r in rows_list], 4),
            "lpf_tree_W2_adapt": mm_mean_dec([r["sym_tree_adapt"] for r in rows_list], 4),
            "selb_W0_fixed5": mm_mean_dec([r["selb_w0_fixed5"] for r in rows_list], 4),
            "selb_W0_adapt": mm_mean_dec([r["selb_w0_adapt"] for r in rows_list], 4),
            "selb_W1_adapt": mm_mean_dec([r["selb_w1_adapt"] for r in rows_list], 4),
            "selb_W2_fixed7": mm_mean_dec([r["selb_w2_fixed7"] for r in rows_list], 4),
            "selb_W2_adapt": mm_mean_dec([r["selb_w2_adapt"] for r in rows_list], 4),
            "selb_W2_adapt_main": mm_mean_dec([r["selb_w2_adapt_main"] for r in rows_list], 4),
            "selb_W2_adapt_rem": mm_mean_dec([r["selb_w2_adapt_rem"] for r in rows_list], 4),
            "selb_W3_adapt": mm_mean_dec([r["selb_w3_adapt"] for r in rows_list], 4),
            "sym_best_lin_over_lin0": mm_mean_dec([r["sym_best_lin_over_lin0"] for r in rows_list], 4),
            "sym_best_band_over_lin0": {
                b: mm_mean_dec([r["sym_best_band_over_lin0"][b] for r in rows_list], 4)
                for b in bands
            },
            "global_main_only_Rem0": gm_sum,
        },
        # Probe 2
        "p2_dual_and_transposed": {
            "amiss_over_s": mm_mean_dec([r["amiss_over_s"] for r in rows_list], 6),
            "m2_over_s": mm_mean_dec([r["m2_over_s"] for r in rows_list], 6),
            "m2_lin0_share": mm_mean_dec([r["m2_lin0_share"] for r in rows_list], 6),
            "avg_q_over_sq_given_hit": mm_mean_dec([r["avg_q_over_sq_given_hit"] for r in rows_list], 6),
            "gpf_dbl_ub_max": max(r["gpf_dbl_ub"] for r in rows_list),
            "dual_triv_lin": mm_mean_dec([r["dual_triv_lin"] for r in rows_list], 4),
            "dual_triv_over_lin0": mm_mean_dec([r["dual_triv_over_lin0"] for r in rows_list], 4),
            "g_sym_lin": mm_mean_dec([r["g_sym_lin"] for r in rows_list], 4),
            "g_sym_lin_over_lin0": mm_mean_dec([r["g_sym_lin_over_lin0"] for r in rows_list], 4),
            "g_w5_lin_over_lin0": mm_mean_dec([r["g_w5_lin_over_lin0"] for r in rows_list], 4),
            "g_b4_lin_over_lin0": mm_mean_dec([r["g_b4_lin_over_lin0"] for r in rows_list], 4),
            "transposed_splits": trans_sum,
        },
        # Probe 3
        "p3_pair_and_joint_a0": {
            "band_T_share": {b: mm_mean_dec([r["band_T_share"][b] for r in rows_list], 4) for b in bands},
            "band_T_over_qnr": {b: mm_mean_dec([r["band_T_over_qnr"][b] for r in rows_list], 4) for b in bands},
            "band_max_nq_max": {b: max(r["band_max_nq"][b] for r in rows_list) for b in bands},
            "agg_nq_hist": agg_hist,
            "k_mod6_0_share": mm_mean_dec([r["k_mod6_share"]["0"] for r in rows_list], 4),
            "sym4_w2_over_T": mm_mean_dec([r["sym4_w2_over_T"] for r in rows_list], 2),
            "sym4_w3_gem08_over_T": mm_mean_dec([r["sym4_w3_gem08_over_T"] for r in rows_list], 2),
            "sym4_w3_nogem08_over_T": mm_mean_dec([r["sym4_w3_nogem08_over_T"] for r in rows_list], 2),
            "sym4_selb_gem08_over_T": mm_mean_dec([r["sym4_selb_gem08_over_T"] for r in rows_list], 2),
            "gem08_p5_gain": mm_mean_dec([r["gem08_p5_gain"] for r in rows_list], 4),
            "g_sym_pair_over_pair0": mm_mean_dec([r["g_sym_pair_over_pair0"] for r in rows_list], 4),
            "g_w5_pair_over_pair0": mm_mean_dec([r["g_w5_pair_over_pair0"] for r in rows_list], 4),
            "g_b4_pair_over_pair0": mm_mean_dec([r["g_b4_pair_over_pair0"] for r in rows_list], 4),
            "band_max_decoupled_over_T": mm_mean_dec([r["band_max_decoupled_over_T"] for r in rows_list], 4),
            "a0_sym_raw_pair4": mm_mean_dec([r["a0_sym_raw_pair4"] for r in rows_list], 4),
            "a0_sym_raw_pair4_pass": sum(1 for r in rows_list if rlt(r["a0_sym_raw_pair4"], 1)),
            "a0_sym_greedy": mm_mean_dec([r["a0_sym_greedy"] for r in rows_list], 4),
            "a0_sym_greedy_pass": sum(1 for r in rows_list if rlt(r["a0_sym_greedy"], 1)),
            "a0_w5_greedy": mm_mean_dec([r["a0_w5_greedy"] for r in rows_list], 4),
            "a0_w5_greedy_pass": sum(1 for r in rows_list if rlt(r["a0_w5_greedy"], 1)),
            "a0_b4_greedy": mm_mean_dec([r["a0_b4_greedy"] for r in rows_list], 4),
            "a0_b4_greedy_pass": sum(1 for r in rows_list if rlt(r["a0_b4_greedy"], 1)),
        },
        # Probe 4
        "p4_ablation": {
            "off1_w5_exact_over_lin0": mm_mean_dec([r["p1_pointwise"]["W5_2310"]["B0_lin_ratio"] for r in rows_list], 4),
            "off1_w5_sym163_over_lin0": mm_mean_dec([r["off1_w5_sym163_over_lin0"] for r in rows_list], 4),
            "off1_w5_exact_a0": mm_mean_dec([r["p1_pointwise"]["W5_2310"]["a0_B0"] for r in rows_list], 4),
            "off1_w5_exact_a0_pass": sum(1 for r in rows_list if rlt(r["p1_pointwise"]["W5_2310"]["a0_B0"], 1)),
            "off2_T_over_M3_raw": mm_mean_dec([r["off2_T_over_M3_raw"] for r in rows_list], 6),
            "off2_M3_raw_underestimate_cnt": sum(1 for r in rows_list if r["off2_M3_raw_underestimates"]),
            "off3_L1_over_lin0": mm_mean_dec([r["off3_L1_over_lin0"] for r in rows_list], 4),
            "off3_L1_bandS_over_lin0_bandS": mm_mean_dec([r["off3_L1_bandS_over_lin0_bandS"] for r in rows_list], 4),
            "off3_L1_false_q_total": sum(r["off3_L1_false_q_cnt"] for r in rows_list),
            "off3_L1_false_bandTS_total": sum(r["off3_L1_false_bandTS_cnt"] for r in rows_list),
            "off3_L1_targets_with_false_q": sum(1 for r in rows_list if r["off3_L1_false_q_cnt"] > 0),
            "off4_w0_bonf0_over_lin0": mm_mean_dec([r["off4_w0_bonf0_over_lin0"] for r in rows_list], 4),
        },
    }


def render_row(r):
    bands = ("D", "T", "S")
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
        "T": r["T"],
        "L": r["L"],
        "TL": r["TL"],
        "sum_nr": r["sum_nr"],
        "sum_qnr": r["sum_qnr"],
        "sum_qnr2": r["sum_qnr2"],
        "H": qrec(r["H"]),
        "h_pronic": qrec(r["h_pronic"]),
        "linear_zero": qrec(r["linear_zero"]),
        "pair_zero": qrec(r["pair_zero"]),
        "alpha0_actual_h_D": qrec(r["alpha0_actual_h_D"]),
        "alpha0_actual_h_2": qrec(r["alpha0_actual_h_2"]),
        "p1_pointwise": {
            wkey: {
                "max_omega_seen": r["p1_pointwise"][wkey]["max_omega_seen"],
                "B0_lin_ratio": dec(r["p1_pointwise"][wkey]["B0_lin_ratio"], 6),
                "B2_lin_ratio": dec(r["p1_pointwise"][wkey]["B2_lin_ratio"], 6),
                "B4_lin_ratio": dec(r["p1_pointwise"][wkey]["B4_lin_ratio"], 6),
                "B6_lin_ratio": dec(r["p1_pointwise"][wkey]["B6_lin_ratio"], 6),
                "B4_pair_sq_ratio": dec(r["p1_pointwise"][wkey]["B4_pair_sq_ratio"], 6),
                "B4_pair_off_ratio": dec(r["p1_pointwise"][wkey]["B4_pair_off_ratio"], 6),
                "B6_pair_off_ratio": dec(r["p1_pointwise"][wkey]["B6_pair_off_ratio"], 6),
                "a0_B4_sq": dec(r["p1_pointwise"][wkey]["a0_B4_sq"], 6),
                "a0_B4_off": dec(r["p1_pointwise"][wkey]["a0_B4_off"], 6),
                "a0_B6_off": dec(r["p1_pointwise"][wkey]["a0_B6_off"], 6),
            }
            for wkey, _, _ in W_SPEC
        },
        "p1_w5_z_sweep": {
            zl: {
                "z_eff": v["z_eff"],
                "Bonf2_over_lin0": dec(v["Bonf2_over_lin0"], 6),
                "Bonf4_over_lin0": dec(v["Bonf4_over_lin0"], 6),
            }
            for zl, v in r["w5_z_sweep"].items()
        },
        "p1_symbolic": {
            "bonf2_W2_adapt": dec(r["sym_b2_adapt"], 6),
            "lpf_tree_W2_adapt": dec(r["sym_tree_adapt"], 6),
            "selb_W0_adapt": dec(r["selb_w0_adapt"], 6),
            "selb_W1_adapt": dec(r["selb_w1_adapt"], 6),
            "selb_W2_adapt": dec(r["selb_w2_adapt"], 6),
            "selb_W2_adapt_main": dec(r["selb_w2_adapt_main"], 6),
            "selb_W2_adapt_rem": dec(r["selb_w2_adapt_rem"], 6),
            "selb_W3_adapt": dec(r["selb_w3_adapt"], 6),
            "sym_best_lin_over_lin0": dec(r["sym_best_lin_over_lin0"], 6),
            "global_main_R600_W2": dec(r["global_main_only"]["R600"]["W2_main_over_lin0"], 6),
        },
        "p2_dual_and_transposed": {
            "amiss_over_s": dec(r["amiss_over_s"], 6),
            "m2_cnt": r["m2_cnt"],
            "gpf_dbl_ub": r["gpf_dbl_ub"],
            "avg_q_over_sq_given_hit": dec(r["avg_q_over_sq_given_hit"], 6),
            "dual_triv_lin": dec(r["dual_triv_lin"], 6),
            "dual_triv_over_lin0": dec(r["dual_triv_over_lin0"], 6),
            "g_sym_lin": dec(r["g_sym_lin"], 6),
            "g_sym_lin_over_lin0": dec(r["g_sym_lin_over_lin0"], 6),
            "g_sym_qcut": r["g_sym_qcut"],
            "transposed_splits": {
                sp: (
                    {
                        "active": True,
                        "Q_split": v["Q_split"],
                        "Q_hi_card": v["Q_hi_card"],
                        "M_primes_card": v["M_primes_card"],
                        "Dir_W2": dec(v["Dir_W2_over_act"], 6),
                        "Trans_W2": dec(v["Trans_W2_over_act"], 6),
                        "Dir_W3": dec(v["Dir_W3_over_act"], 6),
                        "Trans_W3": dec(v["Trans_W3_over_act"], 6),
                    }
                    if v["active"]
                    else {"active": False, "Q_split": v["Q_split"]}
                )
                for sp, v in r["transposed_splits"].items()
            },
        },
        "p3_pair_and_joint_a0": {
            "band_T_share": {b: dec(r["band_T_share"][b], 6) for b in bands},
            "band_max_nq": r["band_max_nq"],
            "band_hist": r["band_hist"],
            "k_mod6_0_share": dec(r["k_mod6_share"]["0"], 6),
            "sym4_w3_gem08_over_T": dec(r["sym4_w3_gem08_over_T"], 4),
            "sym4_w3_nogem08_over_T": dec(r["sym4_w3_nogem08_over_T"], 4),
            "sym4_selb_gem08_over_T": dec(r["sym4_selb_gem08_over_T"], 4),
            "g_sym_pair_over_pair0": dec(r["g_sym_pair_over_pair0"], 4),
            "a0_sym_raw_pair4": dec(r["a0_sym_raw_pair4"], 6),
            "a0_sym_greedy": dec(r["a0_sym_greedy"], 6),
            "a0_w5_greedy": dec(r["a0_w5_greedy"], 6),
            "a0_b4_greedy": dec(r["a0_b4_greedy"], 6),
        },
        "p4_ablation": {
            "off1_w5_sym163_over_lin0": dec(r["off1_w5_sym163_over_lin0"], 4),
            "off2_T_over_M3_raw": dec(r["off2_T_over_M3_raw"], 6),
            "off2_M3_raw_underestimates": r["off2_M3_raw_underestimates"],
            "off3_L1_over_lin0": dec(r["off3_L1_over_lin0"], 6),
            "off3_L1_false_q_cnt": r["off3_L1_false_q_cnt"],
            "off4_w0_bonf0_over_lin0": dec(r["off4_w0_bonf0_over_lin0"], 4),
        },
    }


def build_headline_entry(r):
    return {
        "E": r["E"],
        "C3": r["C3"],
        "p0": r["p0"],
        "s": r["s"],
        "Q_card": r["Q_card"],
        "D": r["D"],
        "sum_qnr": r["sum_qnr"],
        "T": r["T"],
        "H_sha": fsha(r["H"]),
        "h_pronic_sha": fsha(r["h_pronic"]),
        "linear_zero_exact": fstr(r["linear_zero"]),
        "pair_zero_exact": fstr(r["pair_zero"]),
        "alpha0_actual_h_2_dec": dec(r["alpha0_actual_h_2"], 9),
        "W5_B4_lin_ratio_exact": fstr(r["p1_pointwise"]["W5_2310"]["B4_lin_ratio"]),
        "W5_B4_off_a0_dec": dec(r["p1_pointwise"]["W5_2310"]["a0_B4_off"], 9),
        "W5_B6_off_a0_dec": dec(r["p1_pointwise"]["W5_2310"]["a0_B6_off"], 9),
        "sym_best_lin_over_lin0_exact": fstr(r["sym_best_lin_over_lin0"]),
        "g_sym_lin_over_lin0_exact": fstr(r["g_sym_lin_over_lin0"]),
        "g_sym_pair_over_pair0_exact": fstr(r["g_sym_pair_over_pair0"]),
        "a0_sym_greedy_dec": dec(r["a0_sym_greedy"], 9),
        "off3_L1_false_q_cnt": r["off3_L1_false_q_cnt"],
    }


def main():
    unique_E, groups = build_target_suite()
    max_sq = max(isqrt(E + 12) for E in unique_E)
    # Transposed m_hi reaches E / E^(5/12) ~ E^(7/12) <= 190,000 at 2^30
    max_m_lim = max(E // floor_pow_5_12(E) for E in unique_E) + 100
    bank_limit = max(max_sq, max_m_lim)
    bank_all = promote_bank(bank_limit)
    facs, prims = build_factorial_primorial_marks(max_sq, bank_all)

    raw_by_E = {}
    for E in unique_E:
        raw_by_E[E] = analyze_target(E, bank_all, facs, prims)

    def pick(elist):
        return [raw_by_E[E] for E in elist]

    # Bit-for-bit 72/72 parity verification against v3.35B receipt
    v335b_verified = 0
    v335b_ok = True
    if V335B_RECEIPT.is_file():
        v2_data = json.loads(V335B_RECEIPT.read_text(encoding="utf-8"))
        v2_by_E = {row["E"]: row for row in v2_data["headline"]}
        for E in unique_E:
            if E not in v2_by_E:
                v335b_ok = False
                continue
            vrow = v2_by_E[E]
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
                and fsha(r["alpha0_actual_h_D"]) == vrow["alpha0_actual_h_sha"]
            )
            if ok_e:
                v335b_verified += 1
            else:
                v335b_ok = False
        tick("v335b_exact_parity_checks", v335b_verified)
    else:
        v335b_ok = False

    summaries = {}
    for gname, elist in groups.items():
        rs = pick(elist)
        summaries[gname] = summarize_group(rs)
        a1 = [r for r in rs if r["MUR"] == "A1"]
        a23 = [r for r in rs if r["MUR"] != "A1"]
        if a1 and a23:
            summaries[f"{gname}_A1"] = summarize_group(a1)
            summaries[f"{gname}_A2A3"] = summarize_group(a23)

    all_rows = pick(unique_E)
    past_rows = pick(groups["past_223M_all60"])
    headline = [build_headline_entry(r) for r in all_rows]
    headline_sha = hashlib.sha256(
        json.dumps(headline, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    checks = {
        "v335b_parity_72_exact_match": bool(v335b_ok and v335b_verified == 72),
        "all_72_unique_targets": len(unique_E) == 72,
        "past_223M_count_60": len(past_rows) == 60,
        "all_72_D_le_2_unconditional": all(r["D"] <= 2 for r in all_rows),
        "all_72_gpf_dbl_ub_sound": all(r["m2_cnt"] <= r["gpf_dbl_ub"] for r in all_rows),
        "all_72_W5_depth_le_8_certified": all(
            r["p1_pointwise"]["W5_2310"]["depth_le_8_certified"] for r in all_rows
        ),
        "all_60_past_223M_W5_Bonf4_off_a0_pass": all(
            rlt(r["p1_pointwise"]["W5_2310"]["a0_B4_off"], 1) for r in past_rows
        ),
        "all_72_W5_Bonf4_off_a0_pass": all(
            rlt(r["p1_pointwise"]["W5_2310"]["a0_B4_off"], 1) for r in all_rows
        ),
        "all_72_W5_Bonf6_off_a0_pass": all(
            rlt(r["p1_pointwise"]["W5_2310"]["a0_B6_off"], 1) for r in all_rows
        ),
        "all_60_past_223M_W5_Bonf4_sq_a0_pass": all(
            rlt(r["p1_pointwise"]["W5_2310"]["a0_B4_sq"], 1) for r in past_rows
        ),
        "ablation_off2_M3_raw_breaches_46_of_60": (
            sum(1 for r in past_rows if r["off2_M3_raw_underestimates"]) == 46
        ),
        "ablation_off3_L1_pointwise_false_witnessed": (
            sum(r["off3_L1_false_q_cnt"] for r in past_rows) > 0
        ),
    }

    receipt = {
        "suite": "P3-GB-O1O2-SURVEY-3",
        "version": "v3.39A",
        "lab": "v3_39A_Goldbach_O1O2_Survey3_Lab",
        "unique_target_count": len(unique_E),
        "past_223M_count": len(past_rows),
        "lean_floor": 223_093_290,
        "prime_bank_limit": bank_limit,
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "v335b_parity_verified_count": v335b_verified,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "groups": groups,
        "summaries": summaries,
        "rows": [render_row(r) for r in all_rows],
        "headline": headline,
        "headline_sha256": headline_sha,
    }

    assert_no_floats(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    RECEIPT.write_text(payload, encoding="utf-8")
    file_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(
        f"all_checks_ok={receipt['all_checks_ok']} unique={len(unique_E)} "
        f"past223M={len(past_rows)} v335b_match={v335b_verified}/72"
    )
    print("checks:", json.dumps(checks))
    print("headline_sha256:", headline_sha)
    print("receipt_file_sha256:", file_sha)
    print("receipt_bytes:", len(payload))
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
