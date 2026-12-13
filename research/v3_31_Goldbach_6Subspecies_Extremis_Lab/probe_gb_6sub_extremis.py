#!/usr/bin/env python3
"""P3-GB-6SUB-PROBE -- Goldbach 6-Subspecies Partitioned Extremis #169 Gram probe.

Pure stdlib, exact integer / Fraction arithmetic, zero floats.

Live Lean definitions mirrored (read-only):
  extremisCarrierV E   = {x in [7, p0^2) : 2 <= E-x, x and E-x both C3-rough}
                         (GoldbachExtremisSliverZone2AndClampedOverlapBridge.lean L423)
  extremisLateUnshieldedBank E = {q prime : C3 < q <= isqrt E, q not| E}
  weightedGramEnergyRat S E Q  = sum_q q * (N_R(q)/|S| - 1/q)^2
  harmonicLower/Upper  = per-q rung brackets max/min(1/k!, 1/P_m#)
                         (research/FLogPLogGLogCurves/ExtremisScales.lean L76-80)
  extremis_pointwise_gram_cs_receiver_W_pos (general S): certify W >= 1 if
     H + u_div < 1 and H * E169 < (1 - H - u_div)^2.

Prime bank: #171-style recursive promotion (candidate n joins the bank iff no
bank prime p with p*p <= n owns it).  C3-roughness: exact first-owner (LPF)
phase ledger on each arm, with slice conservation receipts.
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

LAB = Path(__file__).resolve().parent
RECEIPT = LAB / "receipt_gb_6sub_extremis.json"

ASYMP_E169 = Fraction(87177, 100000)      # (1 - ln 1.5)^2 / ln 1.5  (spec threshold)
ASYMP_TCOINC = Fraction(24663, 10000)     # 1 / ln 1.5               (spec threshold)
ASYMP_KAPPA = Fraction(24426, 10000)      # (1 + ln 2) / ln 2 = 2.442695..., truncated below (conservative)

MUR = {0: "A1", 6: "A1", 2: "A2", 10: "A2", 4: "A3", 8: "A3"}
OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def dec(fr, digits=6):
    """Exact Fraction -> truncated decimal string (integer arithmetic only)."""
    fr = Fraction(fr)
    sign = "-" if fr < 0 else ""
    n = abs(fr.numerator)
    d = fr.denominator
    scale = 10 ** digits
    whole, rem = divmod(n * scale, d)
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def frac_digest(fr):
    fr = Fraction(fr)
    return hashlib.sha256(f"{fr.numerator}/{fr.denominator}".encode()).hexdigest()[:16]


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
    """#171-style recursive bank promotion up to `limit` (inclusive)."""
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
    tick("bank_promotions", len(bank))
    return bank


def next_prime_above(c, bank):
    for p in bank:
        if p > c:
            return p
    raise ValueError("bank too small")


# --- ExtremisScales rung brackets (pure Q) -------------------------------------

def factorial_rung(x):
    k, f = 1, 1
    while f * (k + 1) <= x:
        k += 1
        f *= k
    return k, f            # k = flog x, f = k!


def primorial_rung(x, bank):
    m, P = 0, 1
    for p in bank:
        if P * p <= x:
            m += 1
            P *= p
        else:
            return m, P, P * p     # P_m#, P_{m+1}#
    raise ValueError("bank too small")


def harmonic_brackets(Q, bank):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        k, f = factorial_rung(q)
        _, P, Pn = primorial_rung(q, bank)
        lo += max(Fraction(1, f * (k + 1)), Fraction(1, Pn))
        hi += min(Fraction(1, f), Fraction(1, P))
        tick("rung_reads")
    return lo, hi


def harmonic_exact(Q):
    P = 1
    for q in Q:
        P *= q
    num = 0
    for q in Q:
        num += P // q
    return Fraction(num, P)


# --- first-owner ledger ---------------------------------------------------------

def owner_ledger(lo, hi, head):
    """Exact first-owner (LPF) ledger on [lo, hi): address -> least head owner."""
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


# --- receiver metrics -------------------------------------------------------------

def receiver(s, Q, NR, H, u_div, xcredit):
    """Exact #169 receiver quantities on a carrier of size s (Q shared)."""
    sF = Fraction(s)
    sum_nr = sum(NR[q] for q in Q)
    sum_qnr = sum(q * NR[q] for q in Q)
    sum_qnr2 = sum(q * NR[q] * NR[q] for q in Q)
    sum_qcoinc = sum(q * NR[q] * (NR[q] - 1) for q in Q)
    e169 = Fraction(sum_qnr2) / (sF * sF) - 2 * Fraction(sum_nr) / sF + H
    diag = (Fraction(sum_qnr) - 2 * sum_nr + sF * H) / (sF * sF)
    off = e169 - diag
    t_co = Fraction(sum_qcoinc) / (sF * sF)
    t_cross = -2 * (sF - 1) * sum_nr / (sF * sF)
    t_const = sF * (sF - 1) * H / (sF * sF)
    d_lin = Fraction(sum_qnr) / (sF * sF)
    ok_split = (off == t_co + t_cross + t_const)
    u = Fraction(u_div) / sF
    M = 1 - H - u
    MX = M + Fraction(xcredit) / sF
    out = {
        "s": s, "sum_NR": sum_nr, "u_div": u_div, "x_credit": xcredit,
        "E169": e169, "Diag": diag, "OffDiag": off, "T_coinc": t_co, "D_lin": d_lin,
        "M": M, "MX": MX, "split_ok": ok_split,
    }
    out["lean_ratio"] = (H * e169) / (M * M) if M > 0 else None
    out["on_ratio"] = (H * e169) / (MX * MX) if MX > 0 else None
    out["off_ratio"] = (H * diag) / (M * M) if M > 0 else None
    one_u = 1 - u
    out["unc_ratio"] = (H * (d_lin + t_co)) / (one_u * one_u) if one_u > 0 else None
    tick("weightedGramEnergyRat")
    return out


def render(r):
    keys = ["E169", "Diag", "OffDiag", "T_coinc", "D_lin", "M", "MX",
            "lean_ratio", "on_ratio", "off_ratio", "unc_ratio"]
    d = {k: r[k] for k in ("s", "sum_NR", "u_div", "x_credit")}
    for k in keys:
        d[k] = None if r[k] is None else dec(r[k])
    d["lean_cert"] = r["lean_ratio"] is not None and r["lean_ratio"] < 1
    d["on_cert"] = r["on_ratio"] is not None and r["on_ratio"] < 1
    d["off_cert"] = r["off_ratio"] is not None and r["off_ratio"] < 1
    d["unc_cert"] = r["unc_ratio"] is not None and r["unc_ratio"] < 1
    d["offdiag_le_0"] = r["OffDiag"] <= 0
    d["on_beats_off"] = (r["on_ratio"] is not None and r["off_ratio"] is not None
                         and r["on_ratio"] < r["off_ratio"])
    return d


# --- per-E analysis -------------------------------------------------------------

def analyze(E, bank):
    c3 = icbrt(E)
    p0 = next_prime_above(c3, bank)
    P2 = p0 * p0
    sq = isqrt(E)
    head = [p for p in bank if p <= c3]
    late = [q for q in bank if c3 < q <= sq]
    lo, hi = 7, P2
    ylo, yhi = E - hi + 1, E - lo          # inclusive y window
    xown, xrough = owner_ledger(lo, hi, head)
    yown, yrough = owner_ledger(ylo, yhi + 1, head)
    S = [x for x in range(lo, hi) if x not in xown and E - x >= 2 and (E - x) not in yown]
    tick("extremisCarrierV")
    Sset = set(S)
    s = len(S)
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]
    qdiv_set = set(Qdiv)

    late_of = {}
    NR = {q: 0 for q in Q}
    rail_rough_late = set()
    for q in late:
        start = ylo + ((q - ylo % q) % q)
        for y in range(start, yhi + 1, q):
            x = E - y
            if x in Sset:
                late_of.setdefault(x, []).append(q)
                if q in NR:
                    NR[q] += 1
            if y not in yown:
                rail_rough_late.add(y)
        tick("armRightCount")
    U = set(late_of)
    Udiv = {x for x, qs in late_of.items() if any(q in qdiv_set for q in qs)}
    mult = [len(qs) for qs in late_of.values()]
    max_mult = max(mult) if mult else 0
    gpf_dbl = sum(1 for m in mult if m >= 2)
    q1q2_pairs = sorted((qs[0], qs[1]) for qs in late_of.values() if len(qs) >= 2)
    sum_nr = sum(NR.values())
    xcred = len(Udiv) + sum_nr - len(U)
    W = s - len(U)

    H = harmonic_exact(Q)
    HL, HU = harmonic_brackets(Q, bank)
    full = receiver(s, Q, NR, H, len(Udiv), xcred)

    # SQ-A: y = q^2 with q late (GEM-01 static square species on the y-arm)
    sqa = {E - q * q for q in late if (E - q * q) in Sset}
    # GEM-01 static carve: move SQ-A addresses out of the stochastic N_R count
    NRg = dict(NR)
    for q in Q:
        if (E - q * q) in Sset:
            NRg[q] -= 1
    known = Udiv | sqa
    xg = len(known) + sum(NRg.values()) - len(U)
    gem = receiver(s, Q, NRg, H, len(known), xg)

    # kappa_U^ext on the active rail (unpaired upper-arm rough window)
    R_U = 0
    U_raw = 0
    for y in range(ylo, yhi + 1):
        if y % 6 not in (1, 5) or (E - y) % 6 not in (1, 5):
            continue
        if y in yown:
            continue
        R_U += 1
        if y in rail_rough_late:
            U_raw += 1
    kappa = (Fraction(len(U), s) * R_U / U_raw) if (s and U_raw) else None
    inv_lambda = Fraction(R_U, U_raw) if U_raw else None

    # channels: rail pairs (x mod 12, y mod 12) and chiral chi_4(x)
    def channel(pred):
        Sc = [x for x in S if pred(x)]
        if not Sc:
            return None
        Scs = set(Sc)
        NRc = {q: 0 for q in Q}
        for x in Sc:
            for q in late_of.get(x, ()):
                if q in NRc:
                    NRc[q] += 1
        Uc = {x for x in Sc if x in U}
        Udc = {x for x in Sc if x in Udiv}
        xc = len(Udc) + sum(NRc.values()) - len(Uc)
        r = receiver(len(Sc), Q, NRc, H, len(Udc), xc)
        d = render(r)
        d["U"] = len(Uc)
        d["W"] = len(Sc) - len(Uc)
        d["SQA"] = len(sqa & Scs)
        d["gpf_dbl"] = sum(1 for x in Sc if len(late_of.get(x, ())) >= 2)
        return d

    rails = {}
    for rx in (1, 5, 7, 11):
        ch = channel(lambda x, rx=rx: x % 12 == rx)
        if ch is not None:
            rails[f"R{rx}xR{(E - rx) % 12}"] = ch
    chiral = {
        "chi4_plus": channel(lambda x: x % 4 == 1),
        "chi4_minus": channel(lambda x: x % 4 == 3),
    }
    tick("subspecies_channels", len(rails) + 2)

    # OffDiag <= 0  <=>  sum_q q*NR(NR-1) <= s(s-1)(H + 2D)   (exact equivalence)
    # LHS = 2 * sum over coinciding unordered pairs of their unique shared late q.
    by_q = {}
    for x, qs in late_of.items():
        for q in qs:
            if q in NR:
                by_q.setdefault(q, []).append(x)
    pair_q = {}
    for q, xs in by_q.items():
        xs.sort()
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                key = (xs[i], xs[j])
                pair_q[key] = pair_q.get(key, 0) + 1
    double_coinc = sum(1 for v in pair_q.values() if v >= 2)
    pair_mass = 0
    for q, xs in by_q.items():
        n = len(xs)
        pair_mass += q * n * (n - 1)
    Dfirst = Fraction(sum_nr, s) - H
    uniform_mass = s * (s - 1) * (H + 2 * Dfirst)
    pair_slack = (Fraction(pair_mass) / uniform_mass) if uniform_mass > 0 else None
    pair_equiv_ok = (pair_slack is not None and ((pair_slack <= 1) == (full["OffDiag"] <= 0)))
    # receiver-level pair budget: H*E169 < M^2  <=>  pair_mass < uniform_mass + s^2 (M^2/H - Diag)
    Mh = full["M"]
    budget_mass = uniform_mass + s * s * (Mh * Mh / H - full["Diag"])
    pair_budget = (Fraction(pair_mass) / budget_mass) if budget_mass > 0 else None
    budget_equiv_ok = (pair_budget is not None and Mh > 0
                       and ((pair_budget < 1) == (full["lean_ratio"] < 1)))
    tick("pair_coincidence_ledger")

    # tolerance: largest H' with H' * E169 < (1 - H' - u)^2  (display-only, integer isqrt)
    one_u = 1 - Fraction(len(Udiv), s)
    bq = 2 * one_u + full["E169"]
    cq = one_u * one_u
    SC = 10 ** 12
    disc = ((bq * bq - 4 * cq) * SC * SC)
    root = Fraction(int(bq * SC) - isqrt(int(disc)), 2 * SC)
    tol = root / H

    hhead_U = HU + Fraction(len(Udiv), s) < 1
    MU = 1 - HU - Fraction(len(Udiv), s)
    hcs_U = MU > 0 and HU * full["E169"] < MU * MU

    rec = {
        "E": E, "class": f"E{E % 12:02d}", "MUR": MUR[E % 12],
        "C3": c3, "p0": p0, "p0_sq": P2, "isqrt_E": sq,
        "head_primes": len(head), "late_primes": len(late), "Q_unsh": len(Q), "Q_div": len(Qdiv),
        "x_arm_rough": xrough, "y_arm_rough": yrough,
        "S": s, "U_cd": len(U), "W_ext": W, "U_div": len(Udiv),
        "gpf_dbl": gpf_dbl, "max_late_mult": max_mult, "x_credit": xcred,
        "q1q2_pairs": q1q2_pairs[:8], "SQA": len(sqa),
        "R_U_rail": R_U, "U_raw_rail": U_raw,
        "kappa_U": None if kappa is None else dec(kappa),
        "inv_lambda_U": None if inv_lambda is None else dec(inv_lambda),
        "kappa_lt_inv_lambda": (kappa is not None and kappa < inv_lambda),
        "H_late": dec(H), "harmonicLower": dec(HL), "harmonicUpper": dec(HU),
        "upper_over_H": dec(HU / H), "upper_minus_H": dec(HU - H),
        "bracket_ok": HL <= H <= HU,
        "curve_cs_hhead": hhead_U, "curve_cs_hcs": hcs_U, "curve_cs_cert": hhead_U and hcs_U,
        "H_star_display": dec(root), "bracket_tolerance_display": dec(tol),
        "pair_mass": pair_mass, "pair_slack": None if pair_slack is None else dec(pair_slack),
        "double_coincidences": double_coinc, "pair_equiv_ok": pair_equiv_ok,
        "pair_budget": None if pair_budget is None else dec(pair_budget),
        "budget_equiv_ok": budget_equiv_ok,
        "E169_thr_exact": None if full["M"] <= 0 else dec(full["M"] * full["M"] / H),
        "E169_lt_asymp": full["E169"] < ASYMP_E169,
        "T_coinc_lt_asymp": full["T_coinc"] < ASYMP_TCOINC,
        "kappa_lt_asymp": (kappa is not None and kappa < ASYMP_KAPPA),
        "full": render(full), "gem01": render(gem),
        "rails": rails, "chiral": chiral,
        "chiral_conservation_ok": (chiral["chi4_plus"]["s"] + chiral["chi4_minus"]["s"] == s
                                   and chiral["chi4_plus"]["W"] + chiral["chi4_minus"]["W"] == W),
        "rail_conservation_ok": sum(c["s"] for c in rails.values()) == s,
        "split_ok": full["split_ok"] and gem["split_ok"],
        "multiplicity_le_2": max_mult <= 2,
        "exact_digest": frac_digest(full["E169"]) + frac_digest(H) + frac_digest(HU),
        "_S": S, "_late_of": late_of,
    }
    return rec


def targets(bank):
    out = []
    small = [p for p in bank if 5 <= p <= 47]
    for k in range(4, 9):
        B = 10 ** k
        for r in (0, 2, 4, 6, 8, 10):
            E = B + ((r - B % 12) % 12)
            while any(E % p == 0 for p in small):
                E += 12
            out.append(("hard", k, E))
    for e in (14, 17, 20, 23, 26):
        out.append(("pow2", None, 2 ** e))
    for E in (9740646, 98624788):
        out.append(("adv_gpf_dbl", None, E))
    return out


def main():
    bank = promote_bank(isqrt(2 ** 26 + 10 ** 8) + 200)
    tlist = targets(bank)
    results = []
    j1 = []
    for kind, k, E in tlist:
        a = analyze(E, bank)
        b = analyze(E + 12, bank)
        same_q = 0
        for x, qs in a["_late_of"].items():
            qs2 = set(b["_late_of"].get(x, ()))
            same_q += len(qs2.intersection(qs))
        both_blocked = len(set(a["_late_of"]) & set(b["_late_of"]))
        j1.append({
            "E": E, "E12": E + 12,
            "same_q_coblocks": same_q,
            "both_blocked_distinct_q": both_blocked,
            "on_ratio_E": a["full"]["on_ratio"], "on_ratio_E12": b["full"]["on_ratio"],
            "W_E": a["W_ext"], "W_E12": b["W_ext"],
        })
        for z in (a, b):
            z.pop("_S")
            z.pop("_late_of")
        a["kind"] = kind
        a["scale"] = k
        results.append(a)
        tick("j1_pairs")

    checks = {
        "bracket_ok": all(r["bracket_ok"] for r in results),
        "split_ok": all(r["split_ok"] for r in results),
        "multiplicity_le_2": all(r["multiplicity_le_2"] for r in results),
        "chiral_conservation_ok": all(r["chiral_conservation_ok"] for r in results),
        "rail_conservation_ok": all(r["rail_conservation_ok"] for r in results),
        "j1_zero_same_q_coblocks": all(z["same_q_coblocks"] == 0 for z in j1),
        "carrier_nonempty": all(r["S"] > 0 for r in results),
        "pair_equiv_ok": all(r["pair_equiv_ok"] for r in results),
        "budget_equiv_ok": all(r["budget_equiv_ok"] for r in results),
        "zero_double_coincidences": all(r["double_coincidences"] == 0 for r in results),
    }
    headline = [{
        "E": r["E"], "S": r["S"], "U_cd": r["U_cd"], "W_ext": r["W_ext"], "U_div": r["U_div"],
        "gpf_dbl": r["gpf_dbl"], "x_credit": r["x_credit"], "SQA": r["SQA"],
        "R_U_rail": r["R_U_rail"], "U_raw_rail": r["U_raw_rail"],
        "H_late": r["H_late"], "harmonicUpper": r["harmonicUpper"],
        "E169": r["full"]["E169"], "OffDiag": r["full"]["OffDiag"], "T_coinc": r["full"]["T_coinc"],
        "exact_digest": r["exact_digest"], "pair_mass": r["pair_mass"],
        "double_coincidences": r["double_coincidences"],
    } for r in results]
    receipt = {
        "suite": "P3-GB-6SUB-PROBE",
        "lab": "v3_31_Goldbach_6Subspecies_Extremis_Lab",
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "native_operator_receipts": dict(sorted(OPS.items())),
        "thresholds": {"E169_asymp": dec(ASYMP_E169), "T_coinc_asymp": dec(ASYMP_TCOINC),
                       "kappa_asymp": dec(ASYMP_KAPPA)},
        "results": results,
        "j1_pairs": [{k: (dec(v) if isinstance(v, Fraction) else v) for k, v in z.items()} for z in j1],
        "headline": headline,
        "headline_sha256": hashlib.sha256(
            json.dumps(headline, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
    }
    RECEIPT.write_text(json.dumps(receipt, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print("all_checks_ok", receipt["all_checks_ok"], "targets", len(results),
          "headline_sha256", receipt["headline_sha256"])
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
