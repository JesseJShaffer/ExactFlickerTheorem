#!/usr/bin/env python3
"""Independent exact-integer checker for P3-GB-PAIR-BUDGET-AND-BRACKET.

Different code path from the probe: per-number trial division, direct per-q
scans of the carrier, literal Lean Gram / Diag sums, independently generated
rung anchors and an independently written 3-term atanh log sandwich.  The AP
cap constant is verified by its defining inequality (C* clears the budget,
C* + 2e-6 does not).  Rebuilds the headline and compares it byte for byte.
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

LAB = Path(__file__).resolve().parent
sys.path.insert(0, str(LAB))
from check_gb_6sub_extremis import dec, is_prime_td, rough  # noqa: E402

PROBE = LAB / "receipt_gb_pair_budget.json"
OUT = LAB / "receipt_gb_pair_budget_checker.json"
OPS = {}
PRIME_CACHE = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def ln3(x):
    """Kernel 3-term atanh sandwich after halving x into [1, 2)."""
    halvings = 0
    while x >= 2:
        x = x / 2
        halvings += 1

    def sandwich(z):
        u = (z - 1) / (z + 1)
        u2 = u * u
        low = 2 * u * (1 + u2 / 3 + u2 * u2 / 5)
        return low, low + 2 * u * u2 * u2 * u2 / (7 * (1 - u2))

    l2 = sandwich(Fraction(2))
    lz = sandwich(x)
    return halvings * l2[0] + lz[0], halvings * l2[1] + lz[1]


def primes_between(a, b):
    key = (a, b)
    if key not in PRIME_CACHE:
        PRIME_CACHE[key] = [n for n in range(a, b) if is_prime_td(n)]
    return PRIME_CACHE[key]


def anchors(limit):
    out = {"rung_FP": set(), "half": set(), "K3": set(), "K2": set()}
    v, n = 1, 0
    while True:
        out["rung_FP"].add(v)
        if v > limit:
            break
        n += 1
        v = v * n
    v = 1
    out["rung_FP"].add(1)
    for p in primes_between(2, 60):
        v = v * p
        out["rung_FP"].add(v)
        if v > limit:
            break
    n = 1
    while True:
        v = 1
        j = n
        while j > n // 2:
            v = v * j
            j -= 1
        out["half"].add(v)
        if v > limit:
            break
        n += 1
    a = 1
    while True:
        v = a * (a + 1) * (a + 2)
        out["K3"].add(v)
        if v > limit:
            break
        a += 1
    a = 1
    while True:
        v = a * (a + 1)
        out["K2"].add(v)
        if v > limit:
            break
        a += 1
    base = out["rung_FP"]
    return {
        "rung_FP": sorted(base),
        "rung_FP_half": sorted(base | out["half"]),
        "rung_FP_K3": sorted(base | out["K3"]),
        "rung_FP_K2": sorted(base | out["K2"]),
    }


def rung(Q, ruler):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        below = 1
        above = None
        for a in ruler:
            if a <= q:
                below = a
            else:
                above = a
                break
        hi += Fraction(1, below)
        lo += Fraction(1, above)
    return lo, hi


def geo(Q, a0, ratio):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        a = Fraction(a0)
        while a * ratio <= q:
            a = a * ratio
        hi += 1 / a
        lo += 1 / (a * ratio)
    return lo, hi


def check(E, rulers):
    c3 = 0
    while (c3 + 1) ** 3 <= E:
        c3 += 1
    p0 = c3 + 1
    while not is_prime_td(p0):
        p0 += 1
    P2 = p0 * p0
    sq = isqrt(E)
    head = primes_between(2, c3 + 1)
    late = primes_between(c3 + 1, sq + 1)
    S = [x for x in range(7, P2) if E - x >= 2 and rough(x, head) and rough(E - x, head)]
    s = len(S)
    Q = [q for q in late if E % q != 0]
    qdiv = [q for q in late if E % q == 0]
    hits = {q: [x for x in S if (E - x) % q == 0] for q in Q}
    tick("direct_q_scans", len(Q))
    U = sum(1 for x in S if any((E - x) % q == 0 for q in late))
    Udiv = sum(1 for x in S if any((E - x) % q == 0 for q in qdiv))
    H = sum((Fraction(1, q) for q in Q), Fraction(0))
    e169 = sum((q * (Fraction(len(hits[q]), s) - Fraction(1, q)) ** 2 for q in Q), Fraction(0))
    diag = sum((q * (len(hits[q]) * (1 - Fraction(1, q)) ** 2 + Fraction(s - len(hits[q]), q * q))
                for q in Q), Fraction(0)) / (s * s)
    M = 1 - H - Fraction(Udiv, s)
    D = Fraction(sum(len(v) for v in hits.values()), s) - H
    budget = s * (s - 1) * (H + 2 * D) + s * s * (M * M / H - diag)
    pair_mass = 0
    kb = [0, 0, 0]
    nb = 0
    while p0 * 2 ** (nb + 1) <= sq:
        nb += 1
    qb = [0] * (nb + 1)
    for q in Q:
        xs = hits[q]
        band = 0
        while p0 * 2 ** (band + 1) <= q:
            band += 1
        for i, x in enumerate(xs):
            for x2 in xs[i + 1:]:
                k = (x2 - x) // q
                w = 2 * q
                pair_mass += w
                kb[0 if k <= 10 else (1 if k <= 60 else 2)] += w
                qb[band] += w
    P = primes_between(c3 + 1, P2)
    ceil_avg = Fraction(0)
    ceil_max = 0
    A = Fraction(0)
    B = Fraction(0)
    c_bt = Fraction(0)
    for q in Q:
        counts = {}
        for x in P:
            counts[x % q] = counts.get(x % q, 0) + 1
        vals = [counts.get(r, 0) for r in range(1, q)]
        ceil_avg += Fraction(q * sum(c * (c - 1) for c in vals), len(vals))
        ceil_max += q * max(c * (c - 1) for c in vals)
        Lq = ln3(Fraction(P2, q))[0]
        base = Fraction(P2) / (q * Lq)
        A += q * base * base
        B += q * base
        if Fraction(len(hits[q])) / base > c_bt:
            c_bt = Fraction(len(hits[q])) / base
    tick("residue_tables", len(Q))
    shapes = {"bt_p0sq_over_qL": bool(c_bt * c_bt * A - c_bt * B < budget)}
    for sh, fn in (("s_over_q", lambda q: Fraction(s, q)), ("flat", lambda q: Fraction(1))):
        a2 = Fraction(0)
        b2 = Fraction(0)
        cm = Fraction(0)
        for q in Q:
            v = fn(q)
            a2 += q * v * v
            b2 += q * v
            if len(hits[q]) / v > cm:
                cm = len(hits[q]) / v
        shapes[sh] = bool(cm * cm * a2 - cm * b2 < budget)
    u = Fraction(Udiv, s)
    br = {}
    for name, ruler in rulers.items():
        br[name] = rung(Q, ruler)
    for tag, ratio in (("geo_2", Fraction(2)), ("geo_3/2", Fraction(3, 2)), ("geo_5/4", Fraction(5, 4))):
        br[tag] = geo(Q, c3 + 1, ratio)
    la = ln3(Fraction(sq))
    lb = ln3(Fraction(c3))
    L_lo = ln3(la[0] / lb[1])[0]
    L_hi = ln3(la[1] / lb[0])[1]
    H_full = sum((Fraction(1, q) for q in late), Fraction(0))
    br["mertens_eps0"] = (L_lo, L_hi)
    return {"E": E, "S": s, "P_card": len(P), "pair_mass": pair_mass, "budget": budget,
            "kb": kb, "qb": qb, "ceil_avg": ceil_avg, "ceil_max": ceil_max, "A": A, "B": B,
            "H": H, "H_full": H_full, "L_lo": L_lo, "L_hi": L_hi, "br": br, "u": u, "e169": e169,
            "shapes": shapes}


def main():
    probe = json.loads(PROBE.read_text(encoding="utf-8"))
    rulers = anchors(max(isqrt(row["E"]) for row in probe["headline"]))
    core_E = [r["E"] for r in probe["core37"]]
    rows = {}
    for row in probe["headline"]:
        if row["E"] not in rows:
            rows[row["E"]] = check(row["E"], rulers)
    eps_hat = max(rows[E]["H_full"] - rows[E]["L_hi"] for E in core_E)
    eps_lo = max(rows[E]["L_lo"] - rows[E]["H_full"] for E in core_E)
    mine = []
    cstar_ok = True
    for row in probe["headline"]:
        r = rows[row["E"]]
        r["br"]["mertens_eps_hat"] = (r["L_lo"] - eps_lo, r["L_hi"] + eps_hat)
        passes = {}
        for k, (lo, hu) in r["br"].items():
            mu = 1 - hu - r["u"]
            passes[k] = bool(hu + r["u"] < 1 and mu > 0 and hu * r["e169"] < mu * mu)
        num, frac_part = row["c_star"].split(".")
        c = Fraction(int(num) * 10 ** 6 + int(frac_part), 10 ** 6)
        c2 = c + Fraction(2, 10 ** 6)
        if not (c * c * r["A"] - c * r["B"] < r["budget"] and c2 * c2 * r["A"] - c2 * r["B"] >= r["budget"]):
            cstar_ok = False
        mine.append({
            "E": r["E"], "S": r["S"], "P_card": r["P_card"], "pair_mass": r["pair_mass"],
            "budget": dec(r["budget"]), "kbin_mass": r["kb"], "qband_mass": r["qb"],
            "ceil_avg_over_budget": dec(r["ceil_avg"] / r["budget"]),
            "ceil_max_over_budget": dec(Fraction(r["ceil_max"]) / r["budget"]),
            "c_star": row["c_star"] if cstar_ok else "MISMATCH",
            "ap_shape_clears": r["shapes"],
            "brackets_over_H": {k: [dec(v[0] / r["H"]), dec(v[1] / r["H"])] for k, v in r["br"].items()},
            "curve_pass": passes,
        })
    a = json.dumps(probe["headline"], sort_keys=True, separators=(",", ":")).encode()
    b = json.dumps(mine, sort_keys=True, separators=(",", ":")).encode()
    mism = [m["E"] for m, p in zip(mine, probe["headline"]) if m != p]
    checks = {
        "headline_byte_identical": a == b,
        "headline_sha256_match": hashlib.sha256(b).hexdigest() == probe["headline_sha256"],
        "c_star_defining_inequality_ok": cstar_ok,
        "zero_mismatched_targets": not mism,
    }
    out = {
        "suite": "P3-GB-PAIR-BUDGET-AND-BRACKET independent checker",
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "mismatched_E": mism[:20],
        "targets_checked": len(mine),
        "native_operator_receipts": dict(sorted(OPS.items())),
        "headline_sha256": hashlib.sha256(b).hexdigest(),
    }
    OUT.write_text(json.dumps(out, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(checks), "targets", len(mine))
    return 0 if out["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
