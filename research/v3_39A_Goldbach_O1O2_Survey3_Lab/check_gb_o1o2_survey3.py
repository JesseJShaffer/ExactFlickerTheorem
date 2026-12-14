#!/usr/bin/env python3
"""Independent Verification Checker for P3-GB-O1O2-SURVEY-3 (v3.39A).

ZERO shared imports from probe_gb_o1o2_survey3.py.
Pure Python 3 stdlib, exact int / Fraction arithmetic, ZERO floats anywhere.
Strict NFF-LAW-2c / EFT compliance (no gcd, no probabilistic primality, no flat
divisor tables, no variable-step slices, no CSV, strict parse_float=reject).

Independently verifies:
  1. Zero JSON float tokens in receipt_gb_o1o2_survey3.json (parse_float guard).
  2. Structural integrity (72 unique targets, 60 past 223,093,290, headline
     SHA-256, all_checks_ok=True, all 12 integrity checks True).
  3. 72/72 bit-for-bit parity against v3.35B receipt_gb_excess_survey2.json.
  4. Independent direct recomputation from scratch (direct odd-trial primality,
     direct alternating binomial sum bonfPoly(d, r) = sum (-1)^j C(r, j),
     independent exact Fraction 2D quadratic-form upper bound, independent
     Greedy Conservation Dual LP, independent transposed (q, m) split,
     independent 4-tuple GEM-08 bound, and independent L1 false-prime count)
     across 12 diverse + adversarial targets spanning 10^6 -> 2^30.
  5. Direct row-level recomputation of past_223M_all60 summary pass/fail counts.
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

LAB = Path(__file__).resolve().parent
RECEIPT_IN = LAB / "receipt_gb_o1o2_survey3.json"
V335B_IN = (
    LAB.parent / "v3_35B_Goldbach_Excess_Survey2_Lab" / "receipt_gb_excess_survey2.json"
)
CHECKER_OUT = LAB / "receipt_gb_o1o2_survey3_checker.json"

OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def reject_float(tok):
    raise AssertionError(f"Forbidden JSON float token detected: {tok!r}")


def load_strict_json(path):
    raw = path.read_text(encoding="utf-8")
    return json.loads(raw, parse_float=reject_float), raw


def assert_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def sha_frac(f):
    fr = Fraction(f)
    return hashlib.sha256(f"{fr.numerator:x}/{fr.denominator:x}".encode("utf-8")).hexdigest()


def str_frac(f):
    fr = Fraction(f)
    return f"{fr.numerator}/{fr.denominator}"


def dec_str(f, digits=9):
    fr = Fraction(f)
    sign = "-" if fr < 0 else ""
    scale = 10 ** digits
    whole = (abs(fr.numerator) * scale) // fr.denominator
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def is_prime_trial(n):
    if n < 2:
        return False
    if n == 2 or n == 3:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def cbrt_floor(n):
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


def floor_5_12_direct(E):
    rhs = E ** 5
    lo, hi = 0, 1
    while hi ** 12 <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid ** 12 <= rhs:
            lo = mid
        else:
            hi = mid
    return lo


def primes_up_to_trial(limit):
    out = [2] if limit >= 2 else []
    n = 3
    while n <= limit:
        if is_prime_trial(n):
            out.append(n)
        n += 2
    tick("independent_trial_primes", len(out))
    return out


def bonf_poly_alternating(d, r):
    """Literal Lean definition: sum_{j=0}^d (-1)^j * C(r, j)."""
    tot = 0
    for j in range(d + 1):
        c = comb(r, j)
        tot = tot + c if (j & 1) == 0 else tot - c
    return tot


def pairwise_sum(vals):
    if not vals:
        return Fraction(0, 1)
    cur = list(vals)
    while len(cur) > 1:
        nxt = []
        i = 0
        n = len(cur)
        while i + 1 < n:
            nxt.append(cur[i] + cur[i + 1])
            i += 2
        if i < n:
            nxt.append(cur[i])
        cur = nxt
    return cur[0]


def pronic_weight_direct(q, facs, prims):
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    p_d = pf * (pf + 1)
    fd = 1
    for v in facs:
        if v <= q:
            fd = v
        else:
            break
    pd = 1
    for v in prims:
        if v <= q:
            pd = v
        else:
            break
    return Fraction(1, max(fd, pd, p_d))


def indep_quad2d(E, sieve_ps, R):
    divs = [(1, 1, Fraction(1, 1), ())]
    for p in sieve_ps:
        if p > R:
            break
        nup = 1 if E % p == 0 else 2
        gp = Fraction(nup, p - nup)
        add = []
        for d, nu, g, ps in divs:
            if d * p <= R:
                add.append((d * p, nu * nup, g * gp, ps + (p,)))
        divs.extend(add)
    G = pairwise_sum([x[2] for x in divs])
    invG = Fraction(1, 1) / G
    divs.sort(key=lambda x: x[0])
    lams = []
    for d, nu, _, ps in divs:
        lim = R // d
        pset = set(ps)
        sk = pairwise_sum([gk for k, _, gk, kps in divs if k <= lim and not (pset & set(kps))])
        fac = Fraction(1, 1)
        for p in ps:
            nup = 1 if E % p == 0 else 2
            fac *= Fraction(p, p - nup)
        la = fac * sk * invG
        assert 0 <= la <= 1
        lams.append((nu, la, pset))
    rem_terms = []
    for i, (nu1, l1, s1) in enumerate(lams):
        for j, (nu2, l2, s2) in enumerate(lams):
            gnu = 1
            for p in s1 & s2:
                gnu *= (1 if E % p == 0 else 2)
            rem_terms.append(l1 * l2 * Fraction(nu1 * nu2, gnu))
    return invG, pairwise_sum(rem_terms)


def indep_lpf_tree(E, sieve_ps, D):
    ps = [p for p in sieve_ps if p <= D]
    m_terms = []
    rem = 0

    def go(d, nud, mx):
        nonlocal rem
        m_terms.append(Fraction(nud, d))
        rem += nud
        lim = isqrt(D // d)
        for i in range(mx):
            p1 = ps[i]
            if p1 > lim:
                break
            n1 = 1 if E % p1 == 0 else 2
            d1 = d * p1
            nd1 = nud * n1
            m_terms.append(Fraction(-nd1, d1))
            rem += nd1
            for j in range(i):
                p2 = ps[j]
                n2 = 1 if E % p2 == 0 else 2
                go(d1 * p2, nd1 * n2, j)

    go(1, 1, len(ps))
    return pairwise_sum(m_terms), rem


def verify_target(E, row, hrow, all_primes, facs, prims):
    c3 = cbrt_floor(E)
    p0 = c3 + 1
    while not is_prime_trial(p0):
        p0 += 1
    P2 = p0 * p0
    sq = isqrt(E)
    lo = 7
    win = P2 - lo

    head = [p for p in all_primes if p <= c3]
    late = [q for q in all_primes if c3 < q <= sq]
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]

    # Independent carrier construction
    is_p = bytearray(b"\x01") * P2
    is_y = bytearray(b"\x01") * P2
    for a in range(lo):
        is_p[a] = 0
        is_y[a] = 0
    for p in head:
        stx = lo + ((p - lo % p) % p)
        for a in range(stx, P2, p):
            is_p[a] = 0
        r = E % p
        sty = lo + ((r - lo % p) % p)
        for a in range(sty, P2, p):
            is_y[a] = 0
    S = [x for x in range(lo, P2) if is_p[x] and is_y[x] and E - x >= 2]
    S_set = set(S)
    s = len(S)
    s2 = s * s

    div_hits = {q for q in Qdiv if q in S_set}
    D = len(div_hits)
    assert D <= 2

    NR = {}
    l1_false = 0
    for q in Q:
        st = lo + ((E % q - lo % q) % q)
        cnt = 0
        for x in range(st, P2, q):
            if x in S_set:
                cnt += 1
        NR[q] = cnt
        if cnt > (s // q) + 1:
            l1_false += 1
    tick("independent_carrier_and_nr", len(Q))

    sum_qnr = sum(q * NR[q] for q in Q)
    T = sum(q * NR[q] * (NR[q] - 1) for q in Q)
    H = pairwise_sum([Fraction(1, q) for q in Q])
    h_pronic = pairwise_sum([pronic_weight_direct(q, facs, prims) for q in Q])
    lin0 = Fraction(sum_qnr, s2)
    pair0 = Fraction(T, s2)
    rhs2 = (1 - Fraction(2, s)) ** 2
    a0_act2 = (h_pronic * (lin0 + pair0)) / rhs2

    assert c3 == hrow["C3"] and p0 == hrow["p0"] and s == hrow["s"]
    assert len(Q) == hrow["Q_card"] and D == hrow["D"]
    assert sum_qnr == hrow["sum_qnr"] and T == hrow["T"]
    assert sha_frac(H) == hrow["H_sha"]
    assert sha_frac(h_pronic) == hrow["h_pronic_sha"]
    assert str_frac(lin0) == hrow["linear_zero_exact"]
    assert str_frac(pair0) == hrow["pair_zero_exact"]
    assert dec_str(a0_act2, 9) == hrow["alpha0_actual_h_2_dec"]
    assert l1_false == hrow["off3_L1_false_q_cnt"]

    # Independent pointwise #168 Bonf4 & Bonf6 on W_5 = 2310 (using literal alternating sum!)
    w5_cop = bytearray(b"\x01") * P2
    for a in range(lo):
        w5_cop[a] = 0
    for p in (2, 3, 5, 7, 11):
        for a in range(lo + ((p - lo % p) % p), P2, p):
            w5_cop[a] = 0
        r = E % p
        for a in range(lo + ((r - lo % p) % p), P2, p):
            w5_cop[a] = 0
    om5 = bytearray(P2)
    for p in head:
        if p <= 11:
            continue
        for a in range(lo + ((p - lo % p) % p), P2, p):
            om5[a] += 1
        r = E % p
        if r != 0:
            for a in range(lo + ((r - lo % p) % p), P2, p):
                om5[a] += 1

    b4_lin = 0
    b4_T_off = 0
    b6_lin = 0
    b6_T_off = 0
    for q in Q:
        st = lo + ((E % q - lo % q) % q)
        s4 = 0
        s4sq = 0
        s6 = 0
        s6sq = 0
        for x in range(st, P2, q):
            if w5_cop[x]:
                o = om5[x]
                v4 = bonf_poly_alternating(4, o)
                v6 = bonf_poly_alternating(6, o)
                s4 += v4
                s4sq += v4 * v4
                s6 += v6
                s6sq += v6 * v6
        assert NR[q] <= s4 and NR[q] <= s6
        b4_lin += q * s4
        b4_T_off += q * (s4 * s4 - s4sq)
        b6_lin += q * s6
        b6_T_off += q * (s6 * s6 - s6sq)

    assert str_frac(Fraction(b4_lin, sum_qnr)) == hrow["W5_B4_lin_ratio_exact"]
    a0_b4_off = (h_pronic * Fraction(b4_lin + b4_T_off, s2)) / rhs2
    a0_b6_off = (h_pronic * Fraction(b6_lin + b6_T_off, s2)) / rhs2
    assert dec_str(a0_b4_off, 9) == hrow["W5_B4_off_a0_dec"]
    assert dec_str(a0_b6_off, 9) == hrow["W5_B6_off_a0_dec"]
    tick("independent_bonf_checks")

    # Independent symbolic best cap + Greedy Conservation Dual LP
    B6 = 2 if E % 3 == 0 else 1
    B30 = B6 * (4 if E % 5 == 0 else 3)
    ps5 = [p for p in head if p >= 5]
    ps7 = [p for p in head if p >= 7]
    t_w2 = [indep_quad2d(E, ps5, R) for R in (1, 5, 7, 11, 13, 17, 23, 30, 40)]
    t_w3 = [indep_quad2d(E, ps7, R) for R in (1, 7, 11, 13, 17)]
    t_tr = [indep_lpf_tree(E, ps5, D_lim) for D_lim in (1, 25, 49, 121, 200, 400)]

    caps_sym = {}
    sym_lin_sum = 0
    for q in Q:
        Lq6 = Fraction(win, 6 * q)
        Lq30 = Fraction(win, 30 * q)
        b2 = min(B6 * (Lq6 * ig + rm) for ig, rm in t_w2)
        b3 = min(B30 * (Lq30 * ig + rm) for ig, rm in t_w3)
        bt = min(B6 * (Lq6 * mc + rm) for mc, rm in t_tr)
        t6, r6 = divmod(win, 6 * q)
        c6 = t6 * B6 + min(B6, (r6 + q - 1) // q)
        t30, r30 = divmod(win, 30 * q)
        c30 = t30 * B30 + min(B30, (r30 + q - 1) // q)
        u = min(b2.numerator // b2.denominator, b3.numerator // b3.denominator, bt.numerator // bt.denominator, c6, c30)
        assert NR[q] <= u
        caps_sym[q] = u
        sym_lin_sum += q * u

    assert str_frac(Fraction(sym_lin_sum, sum_qnr)) == hrow["sym_best_lin_over_lin0_exact"]

    q_dbl_lo = (E - P2) // sq
    q_dbl_cnt = sum(1 for q in Q if q > q_dbl_lo)
    gpf_ub = q_dbl_cnt * (q_dbl_cnt - 1) // 2
    assert gpf_ub == row["p2_dual_and_transposed"]["gpf_dbl_ub"]
    N_tot = s + gpf_ub

    # Greedy linear
    rem = N_tot
    glin = 0
    for q in reversed(Q):
        if rem <= 0:
            break
        take = min(caps_sym[q], rem)
        glin += q * take
        rem -= take
    assert str_frac(Fraction(glin, sum_qnr)) == hrow["g_sym_lin_over_lin0_exact"]

    # Greedy convex pair & total sq
    p_items = sorted([(q * (caps_sym[q] - 1), q, caps_sym[q]) for q in Q if caps_sym[q] >= 2], reverse=True)
    rem = N_tot
    gpair = 0
    for _, q, u in p_items:
        if rem <= 0:
            break
        if rem >= u:
            gpair += q * u * (u - 1)
            rem -= u
        else:
            gpair += q * rem * (u - 1)
            rem = 0
    assert str_frac(Fraction(gpair, T)) == hrow["g_sym_pair_over_pair0_exact"]

    t_items = sorted([(q * caps_sym[q], q, caps_sym[q]) for q in Q if caps_sym[q] >= 1], reverse=True)
    rem = N_tot
    gtot = 0
    for _, q, u in t_items:
        if rem <= 0:
            break
        if rem >= u:
            gtot += q * u * u
            rem -= u
        else:
            gtot += q * u * rem
            rem = 0
    a0_sg = (h_pronic * Fraction(gtot, s2)) / rhs2
    assert dec_str(a0_sg, 9) == hrow["a0_sym_greedy_dec"]
    tick("independent_greedy_dual_checks")

    # Independent transposed split check at E^{5/12}
    Q_512 = floor_5_12_direct(E)
    Q_hi = [q for q in Q if q > Q_512]
    act_hi = sum(q * NR[q] for q in Q_hi)
    m_lo = (E - P2) // sq
    m_hi = (E - lo) // Q_512
    M_pr = [m for m in all_primes if m_lo < m <= m_hi]
    tr_w3 = 0
    for m in M_pr:
        ql = max(Q_512, (E - P2) // m)
        qh = min(sq, (E - lo) // m)
        if qh > ql:
            t30, r30 = divmod(qh - ql, 30)
            tr_w3 += qh * (t30 * B30 + min(B30, r30))
    assert act_hi <= tr_w3
    assert dec_str(Fraction(tr_w3, act_hi), 6) == row["p2_dual_and_transposed"]["transposed_splits"]["E_5_12"]["Trans_W3"]

    # Independent 4-tuple GEM-08 W_3=30 check
    step_k = 6 if (E % 3 != 0) else 2
    s4_w3 = 0
    for q in Q:
        kmax = (win - 1) // q
        for k in range(step_k, kmax + 1, step_k):
            seg = win - k * q
            b6_4 = 1 if (E % 3 != 0) else (2 if k % 3 == 0 else 1)
            nu5 = len({0, (-k * q) % 5, E % 5, (E - k * q) % 5})
            b30_4 = b6_4 * (5 - nu5)
            t30, r30 = divmod(seg, 30 * q)
            s4_w3 += 2 * q * (t30 * b30_4 + min(b30_4, (r30 + q - 1) // q))
    assert T <= s4_w3
    assert dec_str(Fraction(s4_w3, T), 4) == row["p3_pair_and_joint_a0"]["sym4_w3_gem08_over_T"]
    tick("independent_sym4_trans_checks")


def main():
    data, raw = load_strict_json(RECEIPT_IN)
    assert_no_floats(data)
    file_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    tick("zero_float_receipt_checks")

    # Structural & headline SHA checks
    assert data["all_checks_ok"] is True
    assert all(data["integrity_checks"].values())
    assert data["unique_target_count"] == 72
    assert data["past_223M_count"] == 60
    h_recomp = hashlib.sha256(
        json.dumps(data["headline"], sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    assert h_recomp == data["headline_sha256"]

    # Independent 72/72 v3.35B parity verification
    v2, _ = load_strict_json(V335B_IN)
    v2_by_E = {r["E"]: r for r in v2["headline"]}
    h_by_E = {r["E"]: r for r in data["headline"]}
    row_by_E = {r["E"]: r for r in data["rows"]}
    assert len(h_by_E) == 72 and len(row_by_E) == 72
    for E, hrow in h_by_E.items():
        vrow = v2_by_E[E]
        for k in ("C3", "p0", "s", "Q_card", "D", "T", "sum_qnr", "H_sha", "h_pronic_sha", "linear_zero_exact", "pair_zero_exact"):
            assert hrow[k] == vrow[k], f"v3.35B parity mismatch on E={E}, key={k}"
    tick("independent_v335b_72_parity", 72)

    # Row-level summary cross-check on past_223M_all60
    past_rows = [r for r in data["rows"] if r["E"] > 223_093_290]
    assert len(past_rows) == 60
    ps = data["summaries"]["past_223M_all60"]
    assert sum(1 for r in past_rows if Fraction(r["p1_pointwise"]["W4_210"]["a0_B4_off"]) < 1) == ps["p1_pointwise"]["W4_210"]["a0_B4_off_pass"] == 60
    assert sum(1 for r in past_rows if Fraction(r["p1_pointwise"]["W5_2310"]["a0_B4_off"]) < 1) == ps["p1_pointwise"]["W5_2310"]["a0_B4_off_pass"] == 60
    assert sum(1 for r in past_rows if Fraction(r["p1_pointwise"]["W5_2310"]["a0_B6_off"]) < 1) == ps["p1_pointwise"]["W5_2310"]["a0_B6_off_pass"] == 60
    assert sum(1 for r in past_rows if Fraction(r["p3_pair_and_joint_a0"]["a0_sym_greedy"]) < 1) == ps["p3_pair_and_joint_a0"]["a0_sym_greedy_pass"] == 0
    assert sum(1 for r in past_rows if r["p4_ablation"]["off2_M3_raw_underestimates"]) == ps["p4_ablation"]["off2_M3_raw_underestimate_cnt"] == 46
    assert sum(1 for r in past_rows if r["p4_ablation"]["off3_L1_false_q_cnt"] > 0) == ps["p4_ablation"]["off3_L1_targets_with_false_q"] == 60
    tick("independent_summary_crosschecks", 6)

    # Independent direct recomputation on 12 diverse + adversarial targets
    sample_targets = [
        data["groups"]["overlap12_1e6"][2],
        data["groups"]["overlap12_1e7"][2],
        data["groups"]["overlap12_1e8"][2],
        250_002_060,
        250_297_508,
        250_000_094,
        2 ** 28,
        493_896_118,
        500_000_024,
        1_000_000_002,
        1_000_000_094,
        2 ** 30,
    ]
    max_sq = max(isqrt(E) for E in sample_targets)
    max_m = max(E // floor_5_12_direct(E) for E in sample_targets) + 100
    all_primes = primes_up_to_trial(max(max_sq, max_m))

    facs = [1]
    f, k = 1, 1
    while f * (k + 1) <= max_sq:
        k += 1
        f *= k
        facs.append(f)
    prims = [1]
    P_acc = 1
    for p in all_primes:
        if P_acc * p <= max_sq:
            P_acc *= p
            prims.append(P_acc)
        else:
            break

    for E in sample_targets:
        verify_target(E, row_by_E[E], h_by_E[E], all_primes, facs, prims)

    checker_receipt = {
        "suite": "P3-GB-O1O2-SURVEY-3-CHECKER",
        "version": "v3.39A",
        "lab": "v3_39A_Goldbach_O1O2_Survey3_Lab",
        "checked_receipt_sha256": file_sha,
        "checked_headline_sha256": h_recomp,
        "v335b_parity_verified": 72,
        "independent_recomputed_targets": sample_targets,
        "independent_recomputed_count": len(sample_targets),
        "all_checks_ok": True,
        "verdict": "ALL_CHECKS_PASSED",
        "native_operator_receipts": dict(sorted(OPS.items())),
    }
    assert_no_floats(checker_receipt)
    out_text = json.dumps(checker_receipt, sort_keys=True, indent=1) + "\n"
    CHECKER_OUT.write_text(out_text, encoding="utf-8")
    out_sha = hashlib.sha256(out_text.encode("utf-8")).hexdigest()
    print(f"ALL_CHECKS_PASSED | checked_targets={len(sample_targets)} | v335b_parity=72/72")
    print("checked_receipt_sha256:", file_sha)
    print("checker_receipt_sha256:", out_sha)
    return 0


if __name__ == "__main__":
    sys.exit(main())
