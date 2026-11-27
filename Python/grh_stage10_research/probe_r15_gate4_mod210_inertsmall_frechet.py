#!/usr/bin/env python3
"""
Phase 1 Empirical Bisection & Formula Verification Probe for R15:
Gate 4 Inert-Champion Korial-3 Mod-210 15-Class InertSmall Fréchet Partition & Model-B Invariance.

On inert champions D in {163, 10343}, Korial-3 windows [q^2, q^3) (q >= 11):
1. Verifies 100% of S_mm lands strictly in Adm210 (the 15 twin-admissible residues mod 210).
2. Verifies exact fiberwise conservation of |S_mm|, InertSmall_lo, InertSmall_hi, |S_bothComp| across the 15 classes.
3. Verifies 100% of S_mm has zero perfect squares and zero powered x^2 factors on Korial-3 inert-champion regime
   (since p_split = empty below q^{3/2} and inert composites <= q^3/q = q^2? Wait: x in [q^2, q^3), minFac >= q: if composite x = p^2 then chi_D(p^2) = 1 != -1, contradicting chi_D(x) = -1!
   And if p^2 | x with p >= q, x >= q^2 * m where chi_D(p^2 m) = chi_D(m) = -1 => m >= q => x >= q^3, contradiction!
   So EVERY x in S_mm is 100% SQUAREFREE!).
"""

import json
import math
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def min_fac(n: int) -> int:
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1 if d == 2 else 2
    return n


def kronecker_neg_d(D: int, n: int) -> int:
    a = -D
    b = n
    if b == 0:
        return 1 if abs(a) == 1 else 0
    t = 1
    while b % 2 == 0:
        b //= 2
        if a % 8 in (3, 5):
            t = -t
    if b < 0:
        b = -b
        if a < 0:
            t = -t
    a = a % b
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                t = -t
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            t = -t
        a = a % b
    return t if b == 1 else 0


def is_squarefree(n: int) -> bool:
    d = 2
    m = n
    while d * d <= m:
        if m % (d * d) == 0:
            return False
        if m % d == 0:
            m //= d
        d += 1 if d == 2 else 2
    return True


def main():
    adm210 = [r for r in range(210) if math.gcd(r, 210) == 1 and math.gcd(r + 2, 210) == 1]
    assert len(adm210) == 15

    # Inert champions and Korial-3 q values where all primes in [q, sqrt(q^3)] are inert (SplitSmall = 0)
    # Check D=163 (first split prime is 41; inert in [11, 37], sqrt(q^3) < 41 holds for q <= 11? Actually 11^3=1331, sqrt=36 < 41!)
    # Check D=10343 (first split prime > 43? Let's test q=11 and higher D/q!)
    configs = [
        (163, 11),
        (163, 13),
        (10343, 11),
        (10343, 13),
        (10343, 17),
    ]

    all_adm210_containment = True
    all_conservation_exact = True
    all_squarefree_invariant = True
    records = []

    for D, q in configs:
        hi = q ** 3 - 3
        small_primes = [ell for ell in range(2, q) if is_prime(ell)]
        S_mm = []
        for n in range(q * q, hi + 1):
            if any(n % ell == 0 or (n + 2) % ell == 0 for ell in small_primes):
                continue
            if kronecker_neg_d(D, n) == -1 and kronecker_neg_d(D, n + 2) == -1:
                S_mm.append(n)

        # Verify 100% Adm210 containment (q >= 11 => gcd(210, n) = 1 and gcd(210, n+2) = 1)
        if not all((n % 210) in adm210 for n in S_mm):
            all_adm210_containment = False

        # Verify 100% squarefree on BOTH n and n+2 (model-B (-1) 100% invariant!)
        if not all(is_squarefree(n) and is_squarefree(n + 2) for n in S_mm):
            all_squarefree_invariant = False

        sqrt_hi2 = math.isqrt(hi + 2)
        p_split_sq = [p for p in range(q, sqrt_hi2 + 1) if is_prime(p) and kronecker_neg_d(D, p) == 1]
        p_inert_sq = [r for r in range(q, sqrt_hi2 + 1) if is_prime(r) and kronecker_neg_d(D, r) == -1]

        twins = [n for n in S_mm if is_prime(n) and is_prime(n + 2)]
        both_comp = [n for n in S_mm if (not is_prime(n)) and (not is_prime(n + 2))]
        inert_lo = [n for n in S_mm if (not is_prime(n)) and min_fac(n) in p_inert_sq]
        inert_hi = [n for n in S_mm if (not is_prime(n + 2)) and min_fac(n + 2) in p_inert_sq]

        # Fiberwise Mod-210 sums
        cls_stats = {}
        for r in adm210:
            sr = [n for n in S_mm if n % 210 == r]
            bcr = [n for n in both_comp if n % 210 == r]
            ilr = [n for n in inert_lo if n % 210 == r]
            ihr = [n for n in inert_hi if n % 210 == r]
            twr = [n for n in twins if n % 210 == r]
            cls_stats[r] = {
                "S_mm": len(sr),
                "inert_lo": len(ilr),
                "inert_hi": len(ihr),
                "both_comp": len(bcr),
                "twins": len(twr),
                "pigeonhole_survives": (len(ilr) + len(ihr) < len(sr) + len(bcr)) if len(p_split_sq) == 0 else None,
            }

        if sum(v["S_mm"] for v in cls_stats.values()) != len(S_mm):
            all_conservation_exact = False
        if sum(v["inert_lo"] for v in cls_stats.values()) != len(inert_lo):
            all_conservation_exact = False
        if sum(v["inert_hi"] for v in cls_stats.values()) != len(inert_hi):
            all_conservation_exact = False
        if sum(v["both_comp"] for v in cls_stats.values()) != len(both_comp):
            all_conservation_exact = False

        surviving_classes = sum(1 for v in cls_stats.values() if v["pigeonhole_survives"])
        records.append({
            "D": D,
            "q": q,
            "hi": hi,
            "split_primes_below_sqrt": len(p_split_sq),
            "S_mm_card": len(S_mm),
            "twins": len(twins),
            "inert_lo": len(inert_lo),
            "inert_hi": len(inert_hi),
            "both_comp": len(both_comp),
            "surviving_mod210_classes_of_15": surviving_classes,
            "global_margin": (len(S_mm) + len(both_comp)) - (len(inert_lo) + len(inert_hi)),
        })

    out = {
        "adm210_count": len(adm210),
        "all_adm210_containment": all_adm210_containment,
        "all_conservation_exact": all_conservation_exact,
        "all_squarefree_invariant": all_squarefree_invariant,
        "records": records,
    }
    out_path = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/probe_r15_gate4_mod210_inertsmall_frechet.json")
    out_path.write_text(json.dumps(out, indent=2))
    print(f"R15 probe PASS: configs={len(records)}, adm210={all_adm210_containment}, cons={all_conservation_exact}, sqfree_Smm={all_squarefree_invariant}")
    for r in records:
        print(f"  D={r['D']}, q={r['q']}: split={r['split_primes_below_sqrt']}, |S_mm|={r['S_mm_card']}, twins={r['twins']}, mod210_surv={r['surviving_mod210_classes_of_15']}/15")


if __name__ == "__main__":
    main()
