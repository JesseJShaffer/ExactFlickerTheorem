#!/usr/bin/env python3
"""P3-GB-PAIR-BUDGET-AND-BRACKET -- pair-budget anatomy + pure-Q harmonic brackets.

Pure stdlib, exact integer / Fraction arithmetic, zero floats.

Part A  PairMass(E) = sum_q q*N_R(q)(N_R(q)-1)  vs
        Budget(E)   = s(s-1)(H+2D) + s^2 (M^2/H - Diag)
        (PairMass < Budget  <=>  Lean CS receiver certifies; checked per target).
        A1: step-k bins and dyadic q-bands of the pair mass.
        A2: E-independent residue ceilings on P = primes in (C3, p0^2)
            (= C3-rough addresses of [7, p0^2), Lean L_cd_ext = 0) and an AP cap.
Part B  pure-Q upper brackets for H_late fed into extremis_curve_cs.
        Log enclosures mirror the kernel's 3-term atanh sandwich
        (PadeRationalLogFlogKorialAndFussCatalanOrderBridge.log_atanh_threeTerm_sandwich).
"""

import hashlib
import json
import sys
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from pathlib import Path

LAB = Path(__file__).resolve().parent
sys.path.insert(0, str(LAB))
import probe_gb_6sub_extremis as p6  # noqa: E402  (same-lab mirrored definitions)

RECEIPT = LAB / "receipt_gb_pair_budget.json"
OPS = {}
MUR = p6.MUR
dec = p6.dec


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


# --- kernel 3-term atanh log sandwich (pure Q) -----------------------------------

def atanh3(x):
    """For rational x >= 1: (lo, hi) with lo <= ln x <= hi (kernel 3-term form)."""
    u = (x - 1) / (x + 1)
    lo = 2 * (u + u ** 3 / 3 + u ** 5 / 5)
    hi = lo + 2 * u ** 7 / (7 * (1 - u * u))
    return lo, hi


LN2 = atanh3(Fraction(2))


def ln_bounds(x):
    x = Fraction(x)
    n = 0
    while x >= 2:
        x = x / 2
        n += 1
    lo, hi = atanh3(x)
    tick("atanh3_reads")
    return n * LN2[0] + lo, n * LN2[1] + hi


# --- rung rulers -------------------------------------------------------------------

def anchors_upto(limit, bank):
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
    half = []
    n = 1
    while True:
        v = 1
        for j in range(n // 2 + 1, n + 1):
            v *= j
        half.append(v)
        if v > limit:
            break
        n += 1
    k3 = []
    a = 1
    while True:
        v = a * (a + 1) * (a + 2)
        k3.append(v)
        if v > limit:
            break
        a += 1
    k2 = []
    a = 1
    while True:
        v = a * (a + 1)
        k2.append(v)
        if v > limit:
            break
        a += 1
    base = sorted(set(fac) | set(prim))
    return {
        "rung_FP": base,
        "rung_FP_half": sorted(set(base) | set(half)),
        "rung_FP_K3": sorted(set(base) | set(k3)),
        "rung_FP_K2": sorted(set(base) | set(k2)),
    }


def rung_bracket(Q, ruler):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        i = bisect_right(ruler, q)
        hi += Fraction(1, ruler[i - 1])
        lo += Fraction(1, ruler[i]) if ruler[i] > q else Fraction(1, ruler[i + 1])
    return lo, hi


def geometric_bracket(Q, a0, ratio):
    """Blocks [a_j, a_j*ratio) from a0; exact integer counts per block."""
    edges = [Fraction(a0)]
    top = Q[-1] if Q else a0
    while edges[-1] <= top:
        edges.append(edges[-1] * ratio)
    counts = [0] * (len(edges) - 1)
    j = 0
    for q in Q:
        while not (edges[j] <= q < edges[j + 1]):
            j += 1
        counts[j] += 1
    hi = sum(Fraction(c) / edges[i] for i, c in enumerate(counts))
    lo = sum(Fraction(c) / edges[i + 1] for i, c in enumerate(counts))
    return lo, hi


# --- per-E core ------------------------------------------------------------------------

P_CACHE = {}
RES_CACHE = {}


def prime_block(c3, P2, head):
    key = (c3, P2)
    if key not in P_CACHE:
        own, _ = p6.owner_ledger(7, P2, head)
        P_CACHE[key] = [x for x in range(7, P2) if x not in own]
        tick("prime_block_ledgers")
    return P_CACHE[key]


def residue_counts(key, P, q):
    ck = (key, q)
    if ck not in RES_CACHE:
        cnt = [0] * q
        for x in P:
            cnt[x % q] += 1
        nz = cnt[1:]
        pair_sum = 0
        pair_max = 0
        for c in nz:
            v = c * (c - 1)
            pair_sum += v
            if v > pair_max:
                pair_max = v
        RES_CACHE[ck] = (cnt, pair_sum, len(nz), pair_max, max(nz))
        tick("residue_class_tables")
    return RES_CACHE[ck]


def core(E, bank, rulers):
    c3 = p6.icbrt(E)
    p0 = p6.next_prime_above(c3, bank)
    P2 = p0 * p0
    sq = isqrt(E)
    head = [p for p in bank if p <= c3]
    late = [q for q in bank if c3 < q <= sq]
    ylo, yhi = E - P2 + 1, E - 7
    xown, _ = p6.owner_ledger(7, P2, head)
    yown, _ = p6.owner_ledger(ylo, yhi + 1, head)
    S = [x for x in range(7, P2) if x not in xown and E - x >= 2 and (E - x) not in yown]
    Sset = set(S)
    s = len(S)
    Q = [q for q in late if E % q != 0]
    qdiv = {q for q in late if E % q == 0}
    late_of = {}
    for q in late:
        start = ylo + ((q - ylo % q) % q)
        for y in range(start, yhi + 1, q):
            x = E - y
            if x in Sset:
                late_of.setdefault(x, []).append(q)
    NR = {q: 0 for q in Q}
    for qs in late_of.values():
        for q in qs:
            if q in NR:
                NR[q] += 1
    U = len(late_of)
    Udiv = sum(1 for qs in late_of.values() if any(q in qdiv for q in qs))
    xcred = Udiv + sum(NR.values()) - U
    H = p6.harmonic_exact(Q)
    full = p6.receiver(s, Q, NR, H, Udiv, xcred)
    M = full["M"]
    sum_nr = sum(NR.values())
    D = Fraction(sum_nr, s) - H
    pair_mass = sum(q * NR[q] * (NR[q] - 1) for q in Q)
    budget = s * (s - 1) * (H + 2 * D) + s * s * (M * M / H - full["Diag"])
    tick("pair_budget_evals")

    # A1: step-k bins and dyadic q-bands
    by_q = {}
    for x, qs in late_of.items():
        for q in qs:
            if q in NR:
                by_q.setdefault(q, []).append(x)
    kbin = [0, 0, 0]            # k <= 10, 10 < k <= 60, k > 60
    nbands = 0
    while p0 << (nbands + 1) <= sq:
        nbands += 1
    qband = [0] * (nbands + 1)
    k_max = 0
    odd_k = 0
    k6_viol = 0
    for q, xs in by_q.items():
        xs.sort()
        b = 0
        while p0 << (b + 1) <= q:
            b += 1
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                kq, rem = divmod(xs[j] - xs[i], q)
                assert rem == 0
                if kq % 2:
                    odd_k += 1
                if E % 3 != 0 and kq % 6:
                    k6_viol += 1
                if kq > k_max:
                    k_max = kq
                w = 2 * q
                if kq <= 10:
                    kbin[0] += w
                elif kq <= 60:
                    kbin[1] += w
                else:
                    kbin[2] += w
                qband[b] += w
    assert sum(kbin) == pair_mass and sum(qband) == pair_mass
    tick("pair_k_band_ledger")

    # A2: E-independent residue ceilings on P
    P = prime_block(c3, P2, head)
    key = (c3, P2)
    on_P = 0
    ceil_avg = Fraction(0)
    ceil_max = 0
    for q in Q:
        cnt, pair_sum, ncls, pair_max, _ = residue_counts(key, P, q)
        c = cnt[E % q]
        on_P += q * c * (c - 1)
        ceil_avg += Fraction(q * pair_sum, ncls)
        ceil_max += q * pair_max
    rho = Fraction(s, len(P))
    # AP cap N_R(q) <= C * p0^2 / (q * L_q), L_q = kernel 3-term lower log bound of p0^2/q
    A_coef = Fraction(0)
    B_coef = Fraction(0)
    c_obs = Fraction(0)
    c_obs_P = Fraction(0)
    for q in Q:
        Lq = ln_bounds(Fraction(P2, q))[0]
        base = Fraction(P2) / (q * Lq)
        A_coef += q * base * base
        B_coef += q * base
        r = NR[q] / base
        if r > c_obs:
            c_obs = r
        cP = residue_counts(key, P, q)[4] / base
        if cP > c_obs_P:
            c_obs_P = cP
    # smallest valid uniform cap per shape (C = max_q N_R/base_q): does it clear the budget?
    def smallest_cap_clears(base_of):
        a_ = sum(q * base_of(q) * base_of(q) for q in Q)
        b_ = sum(q * base_of(q) for q in Q)
        c_ = max(Fraction(NR[q]) / base_of(q) for q in Q)
        return bool(c_ * c_ * a_ - c_ * b_ < budget)
    ap_shapes = {
        "bt_p0sq_over_qL": bool(c_obs * c_obs * A_coef - c_obs * B_coef < budget),
        "s_over_q": smallest_cap_clears(lambda q: Fraction(s, q)),
        "flat": smallest_cap_clears(lambda q: Fraction(1)),
    }
    tick("ap_cap_shape_tests", 3)
    # largest C (to 1e-6) with C^2 A - C B < Budget (exact bisection)
    lo_c, hi_c = Fraction(0), Fraction(1)
    while hi_c * hi_c * A_coef - hi_c * B_coef < budget:
        hi_c *= 2
    step = Fraction(1, 10 ** 6)
    while hi_c - lo_c > step:
        mid = (lo_c + hi_c) / 2
        if mid * mid * A_coef - mid * B_coef < budget:
            lo_c = mid
        else:
            hi_c = mid
    c_star = Fraction(int(lo_c * 10 ** 6), 10 ** 6)
    tick("ap_cap_bisections")

    # Part B: brackets
    u = Fraction(Udiv, s)
    e169 = full["E169"]

    def curve_pass(hu):
        mu = 1 - hu - u
        return bool(hu + u < 1 and mu > 0 and hu * e169 < mu * mu)

    br = {}
    for name, ruler in rulers.items():
        lo, hi = rung_bracket(Q, ruler)
        br[name] = (lo, hi)
    for tag, ratio in (("geo_2", Fraction(2)), ("geo_3/2", Fraction(3, 2)), ("geo_5/4", Fraction(5, 4))):
        br[tag] = geometric_bracket(Q, c3 + 1, ratio)
    # Mertens-form log enclosure  L(E) in ln( ln isqrt(E) / ln C3 )
    la = ln_bounds(sq)
    lb = ln_bounds(c3)
    L_lo = ln_bounds(la[0] / lb[1])[0]
    L_hi = ln_bounds(la[1] / lb[0])[1]
    H_full = p6.harmonic_exact(late)
    # Mertens-form with zero epsilon: H_late <= ln(ln isqrt E / ln C3) upper enclosure
    br["mertens_eps0"] = (L_lo, L_hi)
    tick("harmonic_brackets", len(br))

    one_u = 1 - u
    bq = 2 * one_u + e169
    disc = bq * bq - 4 * one_u * one_u
    SC = 10 ** 12
    h_star = Fraction(int(bq * SC) - isqrt(int(disc * SC * SC)), 2 * SC)

    return {
        "E": E, "class": f"E{E % 12:02d}", "MUR": MUR[E % 12], "C3": c3, "p0": p0,
        "S": s, "P_card": len(P), "Q_unsh": len(Q),
        "pair_mass": pair_mass, "budget": budget, "lean_ratio": full["lean_ratio"],
        "kbin": kbin, "qband": qband, "k_max": k_max, "odd_k": odd_k, "k6_viol": k6_viol,
        "on_P": on_P, "ceil_avg": ceil_avg, "ceil_max": ceil_max, "rho": rho,
        "c_star": c_star, "c_obs": c_obs, "c_obs_P": c_obs_P, "ap_shapes": ap_shapes,
        "H": H, "H_full": H_full, "L_lo": L_lo, "L_hi": L_hi, "h_star": h_star,
        "brackets": br, "curve_pass": {k: curve_pass(v[1]) for k, v in br.items()},
        "u": u, "e169": e169,
    }


def target_list(bank):
    core37 = [E for _, _, E in p6.targets(bank)]
    dense6 = [10 ** 6 + 2 * i for i in range(100)]
    dense7 = [10 ** 7 + 2 * i for i in range(100)]
    return core37, dense6, dense7


def main():
    bank = p6.promote_bank(isqrt(2 ** 26 + 10 ** 8) + 200)
    core37, dense6, dense7 = target_list(bank)
    # rung anchors derived from the largest late prime needed (max isqrt E over all targets)
    rulers = anchors_upto(max(isqrt(E) for E in core37 + dense6 + dense7), bank)
    rows = {}
    for E in core37 + dense6 + dense7:
        if E not in rows:
            rows[E] = core(E, bank, rulers)

    # Mertens-form bracket: global empirical epsilon over the core targets (not proof-grade)
    eps_hat = max(rows[E]["H_full"] - rows[E]["L_hi"] for E in core37)
    for E, r in rows.items():
        hu = r["L_hi"] + eps_hat
        lo = r["L_lo"] - max(rows[e]["L_lo"] - rows[e]["H_full"] for e in core37)
        r["brackets"]["mertens_eps_hat"] = (lo, hu)
        mu = 1 - hu - r["u"]
        r["curve_pass"]["mertens_eps_hat"] = bool(hu + r["u"] < 1 and mu > 0 and hu * r["e169"] < mu * mu)

    def frac_or_none(v):
        return None if v is None else dec(v)

    def render(r):
        pm = r["pair_mass"]
        d = {
            "E": r["E"], "class": r["class"], "MUR": r["MUR"], "C3": r["C3"], "p0": r["p0"],
            "S": r["S"], "P_card": r["P_card"], "Q_unsh": r["Q_unsh"],
            "pair_mass": pm, "budget": dec(r["budget"]),
            "pair_over_budget": dec(Fraction(pm) / r["budget"]),
            "lean_ratio": frac_or_none(r["lean_ratio"]),
            "budget_equiv_ok": (Fraction(pm) < r["budget"]) == (r["lean_ratio"] < 1),
            "kbin_mass": r["kbin"], "qband_mass": r["qband"], "k_max": r["k_max"],
            "odd_k": r["odd_k"], "k6_viol": r["k6_viol"],
            "kbin_share": [dec(Fraction(v, pm)) if pm else "0.000000" for v in r["kbin"]],
            "on_P_over_budget": dec(Fraction(r["on_P"]) / r["budget"]),
            "ceil_avg_over_budget": dec(r["ceil_avg"] / r["budget"]),
            "ceil_avg_scaled_over_budget": dec(r["rho"] * r["rho"] * r["ceil_avg"] / r["budget"]),
            "ceil_max_over_budget": dec(Fraction(r["ceil_max"]) / r["budget"]),
            "ceil_max_scaled_over_budget": dec(r["rho"] * r["rho"] * r["ceil_max"] / r["budget"]),
            "rho": dec(r["rho"]),
            "c_star": dec(r["c_star"]), "c_obs": dec(r["c_obs"]), "c_obs_P": dec(r["c_obs_P"]),
            "ap_shape_clears": r["ap_shapes"],
            "H_late": dec(r["H"]), "H_full": dec(r["H_full"]),
            "L_lo": dec(r["L_lo"]), "L_hi": dec(r["L_hi"]),
            "eps_full_minus_L_hi": dec(r["H_full"] - r["L_hi"]),
            "H_star_display": dec(r["h_star"]),
            "brackets_over_H": {k: [dec(v[0] / r["H"]), dec(v[1] / r["H"])] for k, v in r["brackets"].items()},
            "bracket_ok": {k: bool(v[0] <= r["H"] <= v[1]) for k, v in r["brackets"].items()
                           if not k.startswith("mertens")},
            "mertens_eps0_upper_ok": bool(r["H_full"] <= r["L_hi"]),
            "curve_pass": r["curve_pass"],
        }
        return d

    core_r = [render(rows[E]) for E in core37]
    d6 = [render(rows[E]) for E in dense6]
    d7 = [render(rows[E]) for E in dense7]
    allr = core_r + d6 + d7
    names = list(core_r[0]["curve_pass"].keys())
    pass_counts = {
        "core37": {n: sum(r["curve_pass"][n] for r in core_r) for n in names},
        "dense_1e6": {n: sum(r["curve_pass"][n] for r in d6) for n in names},
        "dense_1e7": {n: sum(r["curve_pass"][n] for r in d7) for n in names},
    }
    checks = {
        "budget_equiv_ok": all(r["budget_equiv_ok"] for r in allr),
        "zero_odd_k": all(r["odd_k"] == 0 for r in allr),
        "zero_k6_violations_when_3_not_div_E": all(r["k6_viol"] == 0 for r in allr),
        "rung_and_geo_brackets_enclose_H": all(all(r["bracket_ok"].values()) for r in allr),
        "residue_superset_ok": all(Fraction(rows[r["E"]]["pair_mass"]) <= rows[r["E"]]["on_P"]
                                   for r in allr),
    }
    headline = [{
        "E": r["E"], "S": r["S"], "P_card": r["P_card"], "pair_mass": r["pair_mass"],
        "budget": r["budget"], "kbin_mass": r["kbin_mass"], "qband_mass": r["qband_mass"],
        "ceil_avg_over_budget": r["ceil_avg_over_budget"],
        "ceil_max_over_budget": r["ceil_max_over_budget"],
        "c_star": r["c_star"], "ap_shape_clears": r["ap_shape_clears"],
        "brackets_over_H": r["brackets_over_H"], "curve_pass": r["curve_pass"],
    } for r in allr]
    ops = dict(OPS)
    for k, v in p6.OPS.items():
        ops["p6_" + k] = v
    receipt = {
        "suite": "P3-GB-PAIR-BUDGET-AND-BRACKET",
        "lab": "v3_31_Goldbach_6Subspecies_Extremis_Lab",
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "native_operator_receipts": dict(sorted(ops.items())),
        "eps_hat_global": dec(eps_hat),
        "mertens_eps0_upper_holds": {"holds": sum(r["mertens_eps0_upper_ok"] for r in allr),
                                     "of": len(allr)},
        "pass_counts": pass_counts,
        "ap_shape_clear_counts": {sh: sum(r["ap_shape_clears"][sh] for r in allr)
                                  for sh in ("bt_p0sq_over_qL", "s_over_q", "flat")},
        "ap_shape_clear_counts_core37": {sh: sum(r["ap_shape_clears"][sh] for r in core_r)
                                         for sh in ("bt_p0sq_over_qL", "s_over_q", "flat")},
        "core37": core_r, "dense_1e6": d6, "dense_1e7": d7,
        "headline": headline,
        "headline_sha256": hashlib.sha256(
            json.dumps(headline, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
    }
    RECEIPT.write_text(json.dumps(receipt, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print("all_checks_ok", receipt["all_checks_ok"], json.dumps(checks))
    print("pass_counts", json.dumps(pass_counts))
    print("headline_sha256", receipt["headline_sha256"])
    return 0 if receipt["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
