#!/usr/bin/env python3
"""Independent exact-integer checker for P3-GB-6SUB-PROBE.

Different code path from the probe: per-number trial division (no bank
promotion, no owner-phase strides), the literal Lean definition of
weightedGramEnergyRat summed term by term in Fraction, literal Diag, and an
independent rung reader.  Rebuilds the headline block and compares it byte for
byte with the probe receipt.
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

LAB = Path(__file__).resolve().parent
PROBE = LAB / "receipt_gb_6sub_extremis.json"
OUT = LAB / "receipt_gb_6sub_checker.json"
OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def dec(fr, digits=6):
    fr = Fraction(fr)
    sign = "-" if fr < 0 else ""
    n = abs(fr.numerator)
    d = fr.denominator
    scale = 10 ** digits
    whole, _ = divmod(n * scale, d)
    ip, fp = divmod(whole, scale)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def frac_digest(fr):
    fr = Fraction(fr)
    return hashlib.sha256(f"{fr.numerator}/{fr.denominator}".encode()).hexdigest()[:16]


def is_prime_td(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def rough(n, head):
    for p in head:
        if n % p == 0:
            return False
    return True


def check_E(E):
    c3 = 0
    while (c3 + 1) * (c3 + 1) * (c3 + 1) <= E:
        c3 += 1
    p0 = c3 + 1
    while not is_prime_td(p0):
        p0 += 1
    sq = isqrt(E)
    head = [p for p in range(2, c3 + 1) if is_prime_td(p)]
    late = [q for q in range(c3 + 1, sq + 1) if is_prime_td(q)]
    S = [x for x in range(7, p0 * p0) if E - x >= 2 and rough(x, head) and rough(E - x, head)]
    tick("carrier_trial_division")
    lcd_zero = all(is_prime_td(x) for x in S)
    s = len(S)
    Q = [q for q in late if E % q != 0]
    qset = set(Q)
    late_of = {}
    for x in S:
        y = E - x
        fs = [q for q in late if y % q == 0]
        if fs:
            late_of[x] = fs
    NR = {q: 0 for q in Q}
    for fs in late_of.values():
        for q in fs:
            if q in qset:
                NR[q] += 1
    U = len(late_of)
    Udiv = sum(1 for fs in late_of.values() if any(q not in qset for q in fs))
    gpf_dbl = sum(1 for fs in late_of.values() if len(fs) >= 2)
    xcred = Udiv + sum(NR.values()) - U
    sqa = sum(1 for q in late if (E - q * q) in set(S))

    H = Fraction(0)
    E169 = Fraction(0)
    diag = Fraction(0)
    for q in Q:
        H += Fraction(1, q)
        E169 += q * (Fraction(NR[q], s) - Fraction(1, q)) ** 2
        diag += q * (NR[q] * (1 - Fraction(1, q)) ** 2 + Fraction(s - NR[q], q * q))
        tick("lean_literal_gram_terms")
    diag /= s * s
    off = E169 - diag
    tco = Fraction(sum(q * NR[q] * (NR[q] - 1) for q in Q), s * s)
    pair_mass = sum(q * NR[q] * (NR[q] - 1) for q in Q)

    primes_small = [p for p in range(2, 60) if is_prime_td(p)]
    HU = Fraction(0)
    for q in Q:
        k = 1
        f = 1
        while f * (k + 1) <= q:
            k += 1
            f = f * k
        P = 1
        for p in primes_small:
            if P * p > q:
                break
            P = P * p
        HU += min(Fraction(1, f), Fraction(1, P))
        tick("rung_reads")

    pairs = {}
    for x, fs in late_of.items():
        for q in fs:
            if q in qset:
                pairs.setdefault(q, []).append(x)
    seen = {}
    for q, xs in pairs.items():
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                a, b = min(xs[i], xs[j]), max(xs[i], xs[j])
                seen[(a, b)] = seen.get((a, b), 0) + 1
    dbl = sum(1 for v in seen.values() if v >= 2)

    R_U = 0
    U_raw = 0
    for x in range(7, p0 * p0):
        y = E - x
        if y % 6 not in (1, 5) or x % 6 not in (1, 5):
            continue
        if not rough(y, head):
            continue
        R_U += 1
        for q in late:
            if q * q > y:
                break
            if y % q == 0:
                U_raw += 1
                break
    tick("kappa_rail_window")

    return lcd_zero, {
        "E": E, "S": s, "U_cd": U, "W_ext": s - U, "U_div": Udiv,
        "gpf_dbl": gpf_dbl, "x_credit": xcred, "SQA": sqa,
        "R_U_rail": R_U, "U_raw_rail": U_raw,
        "H_late": dec(H), "harmonicUpper": dec(HU),
        "E169": dec(E169), "OffDiag": dec(off), "T_coinc": dec(tco),
        "exact_digest": frac_digest(E169) + frac_digest(H) + frac_digest(HU),
        "pair_mass": pair_mass, "double_coincidences": dbl,
    }


def main():
    probe = json.loads(PROBE.read_text(encoding="utf-8"))
    mine = []
    lcd_all = True
    for row in probe["headline"]:
        ok, h = check_E(row["E"])
        lcd_all = lcd_all and ok
        mine.append(h)
    a = json.dumps(probe["headline"], sort_keys=True, separators=(",", ":")).encode()
    b = json.dumps(mine, sort_keys=True, separators=(",", ":")).encode()
    mism = [m["E"] for m, p in zip(mine, probe["headline"]) if m != p]
    checks = {
        "headline_byte_identical": a == b,
        "headline_sha256_match": hashlib.sha256(b).hexdigest() == probe["headline_sha256"],
        "L_cd_ext_zero_all_carrier_prime": lcd_all,
        "zero_mismatched_targets": not mism,
    }
    out = {
        "suite": "P3-GB-6SUB-PROBE independent checker",
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "mismatched_E": mism,
        "targets_checked": len(mine),
        "native_operator_receipts": dict(sorted(OPS.items())),
        "headline_sha256": hashlib.sha256(b).hexdigest(),
    }
    OUT.write_text(json.dumps(out, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(checks), "targets", len(mine))
    return 0 if out["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
