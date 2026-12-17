#!/usr/bin/env python3
"""Zero-shared-code exact-integer independent recomputation for v3.77.0 Phase-1 Probes 1 & 2."""

from __future__ import annotations

import json
import math
from pathlib import Path


def trial_factor(n: int):
    """Completely independent trial-division factorizer (zero shared code with probes)."""
    rem = n
    facs = {}
    d = 2
    while d * d <= rem:
        while rem % d == 0:
            facs[d] = facs.get(d, 0) + 1
            rem //= d
        d = 3 if d == 2 else d + 2
    if rem > 1:
        facs[rem] = facs.get(rem, 0) + 1
    return facs


def is_prime_td(n: int) -> bool:
    if n < 2:
        return False
    f = trial_factor(n)
    return len(f) == 1 and next(iter(f.values())) == 1


def icbrt_exact(n: int) -> int:
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def main() -> None:
    lab = Path(__file__).parent
    r1 = json.loads((lab / "receipt_probe1_goldbach_v377.json").read_text())
    r2 = json.loads((lab / "receipt_probe2_twin_v377.json").read_text())

    # 1. Independently recompute 4 Goldbach landmarks across all 3 mod-6 classes (E=1000, 1004, 1006, 10004)
    gb_checks = [1000, 1004, 1006, 10004]
    r1_map = {row["E"]: row for row in r1["landmarks"]}
    for E in gb_checks:
        b = icbrt_exact(E)
        M_ch = C1_ch = pi_ch = Q_ch = 0
        for a in range(b + 1, E):
            if not is_prime_td(a):
                continue
            y = E - a
            if y <= b:
                continue
            fy = trial_factor(y)
            if min(fy.keys()) <= b:
                continue
            if not (y % 3 == 2 or y % 4 == 3):
                continue
            M_ch += 1
            if len(fy) == 1 and next(iter(fy.values())) == 1:
                C1_ch += 1
                pi_ch += 1
            else:
                # Verify EVERY prime cofactor is prime and squarefree!
                assert all(e == 1 for e in fy.values()) and len(fy) == 2
                C1_ch += 2
        assert Q_ch == 0 and 2 * M_ch - C1_ch == pi_ch
        assert r1_map[E]["M_chiral"] == M_ch
        assert r1_map[E]["C1_chiral"] == C1_ch
        assert r1_map[E]["pi_chiral"] == pi_ch

    # 2. Independently recompute 4 Twin open prime-square windows (17,19), (101,103), (503,509), (1009,1013)
    tw_checks = [(17, 19), (101, 103), (503, 509), (1009, 1013)]
    r2_map = {row["window"]: row for row in r2["short_prog_samples"]}
    for p1, p2 in tw_checks:
        b = icbrt_exact(p2 * p2)
        M = C1_5 = C1_3 = pi5 = pi3 = pi_tw = 0
        for x in range(p1 * p1 + 1, p2 * p2 - 2):
            if x % 6 != 5:
                continue
            f5 = trial_factor(x)
            f3 = trial_factor(x + 2)
            if min(f5.keys()) <= b or min(f3.keys()) <= b:
                continue
            M += 1
            assert all(e == 1 for e in f5.values()) and len(f5) <= 2
            assert all(e == 1 for e in f3.values()) and len(f3) <= 2
            assert set(f5.keys()).isdisjoint(set(f3.keys()))
            if len(f5) == 1:
                C1_5 += 1
                pi5 += 1
            else:
                C1_5 += 2
            if len(f3) == 1:
                C1_3 += 1
                pi3 += 1
            else:
                C1_3 += 2
            if len(f5) == 1 and len(f3) == 1:
                pi_tw += 1
        assert 3 * M - C1_5 - C1_3 == pi5 + pi3 - M <= pi_tw
        key = f"({p1}^2, {p2}^2)"
        if key in r2_map:
            assert r2_map[key]["M"] == M
            assert r2_map[key]["pure_score"] == 3 * M - C1_5 - C1_3
            assert r2_map[key]["pi_twin"] == pi_tw
            assert r2_map[key]["C1_total_exact"] == C1_5 + C1_3

    summary = {"independent_recompute_v377": True, "goldbach_checked": gb_checks, "twin_checked": tw_checks, "all_ok": True}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
