#!/usr/bin/env python3
"""Independent verifier for P3-GB-EXCESS-SURVEY-1 (v3.35A).

Zero shared imports with probe_gb_excess_survey1.py.
Uses completely independent code paths:
  - Direct trial-division primality (no #171 bank promotion cache)
  - Direct per-number bilatHeadRough divisibility checks (no bytearray masks)
  - Direct literal Lean definitions for:
      covariantExcessRat, pronicCeiling, pronicHarmonicUpper (literal rungWalk),
      weightedGramEnergyRat (direct armRightDiscrepancy sum), linearZero, pairZero,
      Band D/T/S & Band S n_q splits
  - Direct non-bitmask residue-class bucketing for Avg(P) + literal pairFactorQ products
    for M3 and M1b (no bitmask shifts, no L_m3 integer scaling)
  - Strict zero-float JSON walk on receipt_gb_excess_survey1.json
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

LAB = Path(__file__).resolve().parent
PROBE_RECEIPT = LAB / "receipt_gb_excess_survey1.json"
CHECKER_RECEIPT = LAB / "receipt_gb_excess_survey1_checker.json"

OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def fsha(fr):
    f = Fraction(fr)
    return hashlib.sha256(f"{f.numerator:x}/{f.denominator:x}".encode("utf-8")).hexdigest()


def fstr(fr):
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


def scan_no_floats(obj, path="root", found=None):
    if found is None:
        found = []
    if isinstance(obj, float):
        found.append(f"{path}={obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            scan_no_floats(v, f"{path}.{k}", found)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            scan_no_floats(v, f"{path}[{i}]", found)
    return found


def is_prime_td(n):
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


def icbrt_newton(n):
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        nx = (2 * x + n // (x * x)) // 3
        if nx >= x:
            break
        x = nx
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def sum_fracs_tree(fracs):
    """Exact balanced tree summation of Fraction objects."""
    if not fracs:
        return Fraction(0, 1)
    cur = list(fracs)
    while len(cur) > 1:
        nxt = []
        i = 0
        while i + 1 < len(cur):
            nxt.append(cur[i] + cur[i + 1])
            i += 2
        if i < len(cur):
            nxt.append(cur[i])
        cur = nxt
    return cur[0]


# --- Literal Lean PronicRungBracket.lean pronicRead (rungWalk, no bisect) --------

def literal_flexp_mark(q):
    f, k = 1, 1
    while f * (k + 1) <= q:
        k += 1
        f *= k
    return f


def literal_pexp_mark(q, primes):
    prod_p = 1
    for p in primes:
        if prod_p * p <= q:
            prod_p *= p
        else:
            break
    return prod_p


def literal_pronic_weight(q, primes):
    a = isqrt(q)
    pf = a if a * (a + 1) <= q else a - 1
    w_fac = Fraction(1, literal_flexp_mark(q))
    w_pri = Fraction(1, literal_pexp_mark(q, primes))
    w_pro = Fraction(1, pf * (pf + 1))
    return min(w_fac, w_pri, w_pro)


# --- Literal Lean pairFactorQ / stepFactor (SignedPairFactorCancellation.lean) ---

def literal_pair_factor_m3(p, divides_k):
    if divides_k:
        return Fraction(p - 1, p - 2)
    return Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))


def literal_m3_weight(odd_active_head, k):
    w = Fraction(1, 1)
    for p in odd_active_head:
        w *= literal_pair_factor_m3(p, (k % p) == 0)
    return w


def literal_m1b_weight(odd_active_head, k):
    w = Fraction(1, 1)
    for p in odd_active_head:
        if k % p == 0:
            f = Fraction(p - 1, p - 2)
            w *= f * f
    return w


# --- Independent direct prime block P (trial division, no masks) -----------------

P_TD_CACHE = {}


def get_P_trial_div(c3, p0):
    P2 = p0 * p0
    key = (c3, P2)
    if key not in P_TD_CACHE:
        # By extremis_lower_prime_and_Lcd_eq_zero, P_ext E = primes in (c3, p0^2)
        P = [x for x in range(max(7, c3 + 1), P2) if is_prime_td(x)]
        P_TD_CACHE[key] = (P, set(P))
        tick("td_prime_blocks")
    return P_TD_CACHE[key]


def is_head_rough_direct(val, head):
    for p in head:
        if val % p == 0:
            return False
    return True


def residue_bucket_qk_direct(P, q):
    """Independent non-bitmask residue bucketing of P mod q -> dict {k: unordered_pair_cnt}."""
    buckets = {}
    for x in P:
        r = x % q
        if r != 0:
            buckets.setdefault(r, []).append(x)
    qk = {}
    for xs in buckets.values():
        m = len(xs)
        if m >= 2:
            for i in range(m):
                xi = xs[i]
                for j in range(i + 1, m):
                    kq, rem = divmod(xs[j] - xi, q)
                    assert rem == 0
                    qk[kq] = qk.get(kq, 0) + 1
    tick("direct_residue_bucket_scans")
    return qk


def main():
    raw_text = PROBE_RECEIPT.read_text(encoding="utf-8")
    probe = json.loads(raw_text)
    probe_sha = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()

    # 1. Zero-float check on probe receipt
    floats_found = scan_no_floats(probe)
    zero_floats_ok = (len(floats_found) == 0)

    headline_probe = probe["headline"]
    overlap39_set = set(probe["groups"]["overlap39"])
    max_sq = max(isqrt(h["E"] + 12) for h in headline_probe)
    primes_td = [n for n in range(2, max_sq + 1) if is_prime_td(n)]
    tick("td_primes_generated", len(primes_td))

    # Cache direct residue-bucket Avg(P) per rung for overlap39 (E <= 10^8)
    direct_avg_rung_cache = {}

    rebuilt_core_matches = 0
    identity_all_ok = True
    band_all_ok = True
    m3_exP_all_ok = True
    m3_avg_overlap39_ok = True
    m1b_avg_overlap39_ok = True
    high_rung_sample_checks = 0
    high_rung_sample_ok = True
    high_rung_sampled_done = set()

    for h in headline_probe:
        E = h["E"]
        c3 = icbrt_newton(E)
        p0 = next(p for p in primes_td if p > c3)
        P2 = p0 * p0
        sq = isqrt(E)
        head = [p for p in primes_td if p <= c3]
        late = [q for q in primes_td if c3 < q <= sq]
        Q = [q for q in late if E % q != 0]
        Qdiv = [q for q in late if E % q == 0]

        P, Pset = get_P_trial_div(c3, p0)
        S = [x for x in P if E - x >= 2 and is_head_rough_direct(E - x, head)]
        Sset = set(S)
        s = len(S)
        s2 = s * s
        tick("direct_carrier_checks")

        # Direct D = |extremisDivisorHits E|
        div_hits = [x for x in S if any((E - x) % q == 0 for q in Qdiv)]
        D = len(div_hits)

        # Direct armRightHits on S and P via set membership (no bytearray)
        NR = {}
        hits_P = {}
        for q in Q:
            r = E % q
            start = 7 + ((r - 7 % q) % q)
            cnt_s = 0
            hp = []
            for x in range(start, P2, q):
                if x in Pset:
                    hp.append(x)
                    if x in Sset:
                        cnt_s += 1
            NR[q] = cnt_s
            hits_P[q] = hp

        # Literal Lean definitions
        T = sum(q * NR[q] * (NR[q] - 1) for q in Q)
        L = sum((2 * s - q) * NR[q] for q in Q)
        TL = T - L
        sum_nr = sum(NR.values())
        sum_qnr = sum(q * NR[q] for q in Q)
        sum_qnr2 = sum(q * NR[q] * NR[q] for q in Q)

        H = sum_fracs_tree([Fraction(1, q) for q in Q])
        h_pronic = sum_fracs_tree([literal_pronic_weight(q, primes_td) for q in Q])

        # Literal weightedGramEnergyRat from armRightDiscrepancy = n_q/s - 1/q
        gram_terms = []
        for q in Q:
            disc = Fraction(NR[q], s) - Fraction(1, q)
            gram_terms.append(q * disc * disc)
        weighted_gram = sum_fracs_tree(gram_terms)
        E_gram = s2 * weighted_gram

        # Verify covariant_gram_identity & pronic_covariant_slack
        margin_H = 1 - H - Fraction(D, s)
        margin_h = 1 - h_pronic - Fraction(D, s)
        pronic_ceiling = s2 * (margin_h * margin_h / h_pronic - H)
        discrep = Fraction(sum_nr, s) - H
        pair_baseline = s * (s - 1) * (H + 2 * discrep)
        diag_rat = (Fraction(sum_qnr) - 2 * sum_nr + s * H) / s2
        pronic_pair_budget = pair_baseline + s2 * (margin_h * margin_h / h_pronic - diag_rat)

        if not (Fraction(TL) + s2 * H == E_gram and pronic_ceiling - TL == pronic_pair_budget - T):
            identity_all_ok = False
        tick("literal_lean_identity_checks")

        # Literal AlphaZero & Covariant ratios
        linear_zero = Fraction(sum_qnr, s2)
        pair_zero = Fraction(T, s2)
        E_zero = linear_zero + pair_zero
        one_minus_u = 1 - Fraction(D, s)
        alpha0_lean_exactH = (H * E_zero) / (one_minus_u * one_minus_u)
        alpha0_lean_pronic = (h_pronic * E_zero) / (one_minus_u * one_minus_u)
        cov_exactH_gram = (H * weighted_gram) / (margin_H * margin_H)
        cov_pronic_gram = (h_pronic * weighted_gram) / (margin_h * margin_h)

        # Literal Band D / T / S & Band S multiplicity check
        b_q = {"D": 0, "T": 0, "S": 0}
        b_T = {"D": 0, "T": 0, "S": 0}
        b_L = {"D": 0, "T": 0, "S": 0}
        b_TL = {"D": 0, "T": 0, "S": 0}
        b_eg_terms = {"D": [], "T": [], "S": []}
        sm_cnt = {"n0": 0, "n1": 0, "n2": 0, "n3p": 0}
        sm_TL = {"n0": 0, "n1": 0, "n2": 0, "n3p": 0}
        for q in Q:
            nq = NR[q]
            b = "D" if q <= s else ("T" if q <= 2 * s else "S")
            b_q[b] += 1
            tq = q * nq * (nq - 1)
            lq = (2 * s - q) * nq
            b_T[b] += tq
            b_L[b] += lq
            b_TL[b] += (tq - lq)
            disc = Fraction(nq, s) - Fraction(1, q)
            b_eg_terms[b].append(s2 * q * disc * disc)
            if b == "S":
                mk = "n0" if nq == 0 else ("n1" if nq == 1 else ("n2" if nq == 2 else "n3p"))
                sm_cnt[mk] += 1
                sm_TL[mk] += (tq - lq)

        b_Egram = {b: sum_fracs_tree(b_eg_terms[b]) for b in ("D", "T", "S")}
        if not (
            b_Egram["D"] + b_Egram["T"] + b_Egram["S"] == E_gram
            and b_TL["D"] + b_TL["T"] + b_TL["S"] == TL
            and sum(sm_cnt.values()) == b_q["S"]
            and sum(sm_TL.values()) == b_TL["S"]
        ):
            band_all_ok = False

        # Independent literal M3_pred_exP on ALL 75 targets (literal pairFactorQ product per k!)
        odd_act = [p for p in head if p >= 3 and E % p != 0]
        # Aggregate exactP k-counts first (pure int), then multiply by literal M3 weight per distinct k!
        exP_k_mass = {}
        for q in Q:
            xs_p = hits_P[q]
            m = len(xs_p)
            for i in range(m):
                xi = xs_p[i]
                for j in range(i + 1, m):
                    kq, rem = divmod(xs_p[j] - xi, q)
                    assert rem == 0
                    exP_k_mass[kq] = exP_k_mass.get(kq, 0) + 2 * q
        rho = Fraction(s, len(P))
        rho2 = rho * rho
        m3_exP_terms = [
            rho2 * mass * literal_m3_weight(odd_act, k)
            for k, mass in sorted(exP_k_mass.items())
        ]
        M3_pred_exP = sum_fracs_tree(m3_exP_terms)
        if fsha(M3_pred_exP) != h["M3_pred_exP_sha"]:
            m3_exP_all_ok = False
        tick("literal_m3_exP_checks")

        # Compare all core + band + receiver headline fields against probe receipt
        core_ok = (
            c3 == h["C3"]
            and p0 == h["p0"]
            and s == h["s"]
            and len(P) == h["P_card"]
            and len(Q) == h["Q_card"]
            and D == h["D"]
            and T == h["T"]
            and L == h["L"]
            and TL == h["TL"]
            and sum_nr == h["sum_nr"]
            and sum_qnr == h["sum_qnr"]
            and sum_qnr2 == h["sum_qnr2"]
            and fsha(H) == h["H_sha"]
            and fsha(h_pronic) == h["h_pronic_sha"]
            and fsha(E_gram) == h["E_gram_sha"]
            and fsha(pronic_ceiling) == h["pronic_ceiling_sha"]
            and fsha(pronic_pair_budget) == h["pronic_pair_budget_sha"]
            and fstr(linear_zero) == h["linear_zero_exact"]
            and fstr(pair_zero) == h["pair_zero_exact"]
            and fsha(alpha0_lean_exactH) == h["alpha0_lean_exactH_sha"]
            and fsha(alpha0_lean_pronic) == h["alpha0_lean_pronic_sha"]
            and fsha(cov_exactH_gram) == h["cov_exactH_gram_sha"]
            and fsha(cov_pronic_gram) == h["cov_pronic_gram_sha"]
            and b_q == h["band_q_cnt"]
            and b_T == h["band_T"]
            and b_L == h["band_L"]
            and b_TL == h["band_TL"]
            and {b: fsha(b_Egram[b]) for b in ("D", "T", "S")} == h["band_Egram_sha"]
            and sm_cnt == h["s_mult_cnt"]
            and sm_TL == h["s_mult_TL"]
        )
        if core_ok:
            rebuilt_core_matches += 1

        # Independent non-bitmask Avg(P) M3 & M1b check on ALL 39 overlap targets (10^4..10^8)
        if E in overlap39_set:
            rkey = (c3, P2, late[-1])
            if rkey not in direct_avg_rung_cache:
                per_q = {}
                for q in late:
                    per_q[q] = residue_bucket_qk_direct(P, q)
                direct_avg_rung_cache[rkey] = per_q
            per_q = direct_avg_rung_cache[rkey]
            # Sum by k across Q (pure Fraction(2*q*c, q-1) via tree sum per k)
            ak_pairs = {}
            for q in Q:
                n_nz = q - 1
                for k, c in per_q[q].items():
                    ak_pairs.setdefault(k, []).append(Fraction(2 * q * c, n_nz))
            m3_terms = []
            m1b_terms = []
            for k, frs in sorted(ak_pairs.items()):
                ak_val = sum_fracs_tree(frs)
                m3_terms.append(rho2 * ak_val * literal_m3_weight(odd_act, k))
                m1b_terms.append(rho2 * ak_val * literal_m1b_weight(odd_act, k))
            M3_pred_avg = sum_fracs_tree(m3_terms)
            M1b_pred_avg = sum_fracs_tree(m1b_terms)
            if fsha(M3_pred_avg) != h["M3_pred_avg_sha"]:
                m3_avg_overlap39_ok = False
            if fsha(M1b_pred_avg) != h["M1b_pred_avg_sha"]:
                m1b_avg_overlap39_ok = False
            tick("direct_avgP_overlap39_checks")
        else:
            # On each of the 3 high rungs (2.5e8, 5e8, 10^9), independently check non-bitmask
            # residue-bucket Avg(P) counts on a 24-prime cross-band sample against odd-bitmask counts!
            rkey = (c3, P2)
            if rkey not in high_rung_sampled_done:
                high_rung_sampled_done.add(rkey)
                mask_odd = 0
                for x in P:
                    mask_odd |= 1 << ((x - 1) >> 1)
                lim = P2 >> 1
                step = max(1, len(Q) // 22)
                sample_qs = sorted(set([Q[i] for i in range(0, len(Q), step)] + [Q[0], Q[-1]]))
                for q in sample_qs:
                    direct_qk = residue_bucket_qk_direct(P, q)
                    bm_qk = {}
                    m = q
                    k = 2
                    while m < lim:
                        c = (mask_odd & (mask_odd >> m)).bit_count()
                        if c:
                            bm_qk[k] = c
                        k += 2
                        m += q
                    if direct_qk != bm_qk:
                        high_rung_sample_ok = False
                    high_rung_sample_checks += 1
                # Also verify literal M3_pred_avg & M1b_pred_avg on this representative high-scale E
                # using direct literal_m3_weight / literal_m1b_weight per k (no B_ge5 / L_m3 scaling!)
                ak_k = {}
                for q in Q:
                    n_nz = q - 1
                    m = q
                    k = 2
                    while m < lim:
                        c = (mask_odd & (mask_odd >> m)).bit_count()
                        if c:
                            ak_k.setdefault(k, []).append(Fraction(2 * q * c, n_nz))
                        k += 2
                        m += q
                m3_terms = []
                m1b_terms = []
                for k, frs in sorted(ak_k.items()):
                    ak_val = sum_fracs_tree(frs)
                    m3_terms.append(rho2 * ak_val * literal_m3_weight(odd_act, k))
                    m1b_terms.append(rho2 * ak_val * literal_m1b_weight(odd_act, k))
                if fsha(sum_fracs_tree(m3_terms)) != h["M3_pred_avg_sha"]:
                    high_rung_sample_ok = False
                if fsha(sum_fracs_tree(m1b_terms)) != h["M1b_pred_avg_sha"]:
                    high_rung_sample_ok = False
                tick("high_rung_literal_m3_avg_checks")

    # Verify headline_sha256 in probe receipt matches its own headline list
    recomputed_headline_sha = hashlib.sha256(
        json.dumps(headline_probe, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    headline_sha_ok = (recomputed_headline_sha == probe["headline_sha256"])

    checks = {
        "zero_json_floats_in_probe_receipt": zero_floats_ok,
        "all_75_core_band_receiver_exact_match": (rebuilt_core_matches == len(headline_probe)),
        "all_75_lean_identities_ok": identity_all_ok,
        "all_75_band_conservation_ok": band_all_ok,
        "all_75_literal_m3_exP_exact_match": m3_exP_all_ok,
        "all_39_overlap_direct_avgP_m3_exact_match": m3_avg_overlap39_ok,
        "all_39_overlap_direct_avgP_m1b_exact_match": m1b_avg_overlap39_ok,
        "all_3_high_rungs_direct_sample_and_literal_m3_ok": high_rung_sample_ok,
        "probe_headline_sha256_consistent": headline_sha_ok,
    }
    all_ok = all(checks.values())

    report = {
        "suite": "P3-GB-EXCESS-SURVEY-1-CHECKER",
        "version": "v3.35A",
        "probe_receipt_sha256": probe_sha,
        "probe_headline_sha256": probe["headline_sha256"],
        "targets_verified": rebuilt_core_matches,
        "targets_total": len(headline_probe),
        "high_rung_direct_q_samples_verified": high_rung_sample_checks,
        "floats_found_count": len(floats_found),
        "all_checks_ok": all_ok,
        "checks": checks,
        "native_operator_receipts": dict(sorted(OPS.items())),
    }
    assert len(scan_no_floats(report)) == 0
    payload = json.dumps(report, sort_keys=True, indent=1) + "\n"
    CHECKER_RECEIPT.write_text(payload, encoding="utf-8")
    checker_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"checker all_checks_ok={all_ok} targets={rebuilt_core_matches}/{len(headline_probe)} high_samples={high_rung_sample_checks}")
    print("checks:", json.dumps(checks))
    print("checker_receipt_sha256:", checker_sha)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
