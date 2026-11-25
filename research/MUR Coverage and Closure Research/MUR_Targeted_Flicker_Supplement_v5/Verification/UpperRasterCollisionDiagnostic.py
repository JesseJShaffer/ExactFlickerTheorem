#!/usr/bin/env python3
"""Finite efficacy diagnostic for the upper-raster collision cap, not a Lean proof.

Reproduce with Python 3 (standard library only):
  python Verification/UpperRasterCollisionDiagnostic.py
The JSON is written next to this script. No project sources are changed.
"""

from bisect import bisect_left, bisect_right
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


UNITS = (1, 5, 7, 11)
SCAN = range(6, 2001)
CHECKPOINTS = [base + offset for base in (10_000, 100_000) for offset in range(6)]


def sieve(limit):
    least = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if least[p] == 0:
            least[p] = p
            if p * p <= limit:
                for n in range(p * p, limit + 1, p):
                    if least[n] == 0:
                        least[n] = p
    return least, [n for n in range(2, limit + 1) if least[n] == n]


def measure(M, least, primes):
    E, upper = 2 * M, M - 1
    donors = set(primes[bisect_left(primes, M + 1):bisect_right(primes, E - 3)])
    sources = [p for p in primes[:bisect_right(primes, isqrt(upper))] if E % p]
    rows, witnesses = [], []
    for p in sources:
        hi = upper // p
        all_slots = range(p, hi + 1)
        owned = [k for k in all_slots if least[p * k] == p]
        aligned = [k for k in owned if E - p * k in donors]
        A, O, N = len(aligned), len(owned), len(all_slots)
        assert A <= O <= N
        if p == 3:
            residues, clock, joint, cap = [], None, A, A
        else:
            assert p >= 5
            residues = [r for r in UNITS if (E - p * r) % 12 in UNITS]
            # Check the native addition definition too; Python subtraction is signed.
            assert residues == [r for r in UNITS if any(
                (s + (p % 12) * r) % 12 == E % 12 for s in UNITS)]
            assert len(residues) == (4 if E % 3 == 0 else 2)
            clock = sum((hi - r) // 12 - (p - 1 - r) // 12 for r in residues)
            assert clock == sum(k % 12 in residues for k in all_slots)
            joint_slots = [k for k in owned if k % 12 in residues]
            joint, cap = len(joint_slots), min(O, clock)
            assert A <= joint <= cap <= N and A <= clock <= N
            for k in joint_slots:
                donor = E - p * k
                if donor not in donors and len(witnesses) < 3:
                    witnesses.append({"p": p, "k": k, "reflection": p * k,
                                      "candidate_donor": donor,
                                      "candidate_donor_min_fac": least[donor]})
        rows.append({"p": p, "actual_A": A, "ambient_O": O,
                     "clock_C": clock, "cap_b": cap, "owned_clock_intersection": joint,
                     "unrestricted_slots": N, "residues": residues})
    winners = sum(least[E - g] == E - g for g in donors)
    actual = sum(row["actual_A"] for row in rows)
    cap = sum(row["cap_b"] for row in rows)
    joint = sum(row["owned_clock_intersection"] for row in rows)
    ambient = sum(row["ambient_O"] for row in rows)
    unrestricted = sum(row["unrestricted_slots"] for row in rows)
    assert winners + actual == len(donors)
    assert actual <= joint <= cap <= ambient <= unrestricted
    return {"M": M, "E": E, "even_family_mod12": E % 12, "supply": len(donors),
            "winners": winners, "actual_losses": actual, "cap_B": cap,
            "strict_margin_supply_minus_B": len(donors) - cap,
            "owned_clock_intersection_cap": joint, "ambient_owner_cap": ambient,
            "unrestricted_cap": unrestricted,
            "separate_min_slack": cap - joint, "donor_primality_slack": joint - actual,
            "source_count": len(rows), "rows": rows,
            "surviving_composite_donor_witnesses": witnesses}


def compact(result):
    return {k: v for k, v in result.items()
            if k not in ("rows", "surviving_composite_donor_witnesses")}


def main():
    least, primes = sieve(2 * max(CHECKPOINTS) - 3)
    records = {M: measure(M, least, primes) for M in list(SCAN) + CHECKPOINTS}
    scan = [records[M] for M in SCAN]
    failures = [r for r in scan if r["cap_B"] >= r["supply"]]
    strict_failures = [r for r in scan if r["cap_B"] > r["supply"]]
    summaries = []
    for family in range(0, 12, 2):
        family_rows = [r for r in scan if r["even_family_mod12"] == family]
        failed = [r for r in family_rows if r["strict_margin_supply_minus_B"] <= 0]
        summaries.append({"even_family_mod12": family, "tested": len(family_rows),
                          "strict_margin_failed": len(failed),
                          "first_failure": compact(failed[0]) if failed else None,
                          "largest_cap_excess": max(
                              -r["strict_margin_supply_minus_B"] for r in family_rows)})
    example_M = sorted(set([r["first_failure"]["M"] for r in summaries if r["first_failure"]]
                          + [failures[0]["M"]] if failures else []))
    if strict_failures:
        example_M = sorted(set(example_M + [strict_failures[0]["M"]]))
    root = Path(__file__).resolve().parent.parent
    sources = [root / "MURClosure" / (name + ".lean")
               for name in ("SixFamilyCollision", "UpperRasterMUR")]
    document = {
        "status": "Finite deterministic efficacy diagnostic; not a formal proof or a universal claim.",
        "definitions": {
            "donors": "D = primes in [M+1, 2M-3]",
            "sources": "P = primes p <= floor(sqrt(M-1)) with p not dividing 2M",
            "actual_A_p": "#{k in [p, floor((M-1)/p)]: minFac(p*k)=p and 2M-p*k in D}",
            "ambient_O_p": "#{k in [p, floor((M-1)/p)]: minFac(p*k)=p}",
            "collision_residues": "{r in {1,5,7,11}: (2M-p*r) mod 12 in {1,5,7,11}}",
            "clock_C_p": "Exact count of those residues in [p, floor((M-1)/p)], retaining both tails",
            "row_cap": "b3=A3 if 3 in P; b_p=min(O_p,C_p) for p>=5",
            "strict_margin": "supply - B, B=sum(b_p); positive is sufficient, zero/negative is inconclusive",
            "joint_diagnostic": "J=A3+sum_{p>=5}#(owned slots intersect collision slots); J is measured only",
        },
        "range": {"consecutive_M": [6, 2000], "consecutive_count": len(scan),
                  "larger_checkpoints": CHECKPOINTS, "total_tested": len(records)},
        "source_sha256": {str(p.relative_to(root)): sha256(p.read_bytes()).hexdigest()
                          for p in sources},
        "checks": {"exact_ledger_checks": len(records), "row_checks": sum(
                       r["source_count"] for r in records.values()),
                   "clock_formula_matches_enumeration": True, "ledger_mismatches": 0,
                   "upper_bound_violations": 0, "ownership_or_slot_bound_violations": 0},
        "consecutive_summary": {
            "strict_margin_positive": sum(r["strict_margin_supply_minus_B"] > 0 for r in scan),
            "strict_margin_zero": sum(r["strict_margin_supply_minus_B"] == 0 for r in scan),
            "strict_margin_negative": sum(r["strict_margin_supply_minus_B"] < 0 for r in scan),
            "first_nonpositive_margin": compact(failures[0]) if failures else None,
            "first_negative_margin": compact(strict_failures[0]) if strict_failures else None,
            "worst_absolute_margin": compact(min(scan, key=lambda r: r["strict_margin_supply_minus_B"])),
        },
        "six_family_summary": summaries,
        "near_1000_six_family_samples": [compact(records[M]) for M in range(996, 1002)],
        "larger_samples": [compact(records[M]) for M in CHECKPOINTS],
        "first_failure_examples": [records[M] for M in example_M],
        "limits": [
            "The p=3 contribution remains the exact actual row count, not an independent closed upper formula.",
            "A failed strict cap margin does not contradict the valid upper bound or imply no winner.",
            "Minima of separate cardinal bounds can exceed the cardinality of the intersection.",
            "Even the owned/residue intersection can retain candidate donors with prime factors above 3.",
            "Only this specified finite diagnostic set was computed; no universal or exhaustive empirical Goldbach claim is made.",
        ],
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(document, indent=2) + "\n")
    print(json.dumps({"output": str(output), "checks": document["checks"],
                      "consecutive_summary": document["consecutive_summary"],
                      "six_family_summary": summaries,
                      "near_1000_six_family_samples": document["near_1000_six_family_samples"],
                      "larger_samples": document["larger_samples"]}, indent=2))


if __name__ == "__main__":
    main()
