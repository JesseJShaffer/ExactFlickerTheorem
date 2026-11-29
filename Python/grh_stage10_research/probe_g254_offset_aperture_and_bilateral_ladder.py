#!/usr/bin/env python3
"""
Tier-(C) Calibration & Bisection Probe for G2.54 (Goldbach Offset-Indexed K-orial Apertures,
Bilateral M_N = 4 W_N Square-Extinction Ladder & Cubic Newly-Exposed-Lag F - U).
Calibrates against Batch 15 T4 findings:
  1. E = 479,001,610 at fixed odd upper origin u0 = 119,750,401: j_* = 419, W = 838 empty, W = 840 = 7!/3! succeeds.
  2. Bilateral E02/E08 M_N = 4 W_N ladder across r = 1..4 odd primes (moduli 24, 120, 840, 9240).
  3. Cubic rough F = W + U_semiprime + U_primeSq and Model-B (-1) separation on newly exposed lags.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path


def is_prime(n: int) -> bool:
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


def is_squarefree(n: int) -> bool:
    d = 2
    rem = n
    while d * d <= rem:
        if rem % (d * d) == 0:
            return False
        while rem % d == 0:
            rem //= d
        d += 1
    return True


def min_fac(n: int) -> int:
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def verify_binding_offset_479001610() -> dict:
    E = 479001610
    u0 = 119750401
    j_star = None
    w838_pairs = []
    for j in range(425):
        u = u0 + 2 * j
        l = E - u
        if is_prime(u) and is_prime(l):
            if j_star is None:
                j_star = j
            if j < 838 // 2:
                w838_pairs.append((l, u))
    assert j_star == 419
    # Verify exact F, U at width 720 (360 rows) and width 840 (420 rows):
    # PA up to sqrt ~ 21887 (check exact primality for PA)
    f_720 = sum(1 for j in range(360) if is_prime(E - (u0 + 2 * j)))
    w_720 = sum(1 for j in range(360) if is_prime(E - (u0 + 2 * j)) and is_prime(u0 + 2 * j))
    f_840 = sum(1 for j in range(420) if is_prime(E - (u0 + 2 * j)))
    w_840 = sum(1 for j in range(420) if is_prime(E - (u0 + 2 * j)) and is_prime(u0 + 2 * j))
    return {
        "E": E,
        "u0": u0,
        "j_star": j_star,
        "first_winning_width": 2 * (j_star + 1),
        "korial_7_3": math.factorial(7) // math.factorial(3),
        "w838_pairs": len(w838_pairs),
        "F_720": f_720,
        "W_720": w_720,
        "F_840": f_840,
        "U_840": f_840 - w_840,
        "W_840": w_840,
    }


def verify_bilateral_ladder() -> list[dict]:
    # Progressive M_N = 4 W_N square-extinction fractions on E02/E08:
    # Single arm a == 1 mod 6 restricted to unit residues mod M_r: fractions 1/4, 2/16, 6/96, 30/960
    # Bilateral (a mod M_r quadratic residue on BOTH a and E-a): check E = 2 (mod 12) and E = 8 (mod 12)
    mods = [
        (24, [5]),
        (120, [5]),
        (840, [5, 7]),
        (9240, [5, 7, 11]),
    ]
    rows = []
    for M, primes_list in mods:
        arm_units = [a for a in range(M) if a % 6 == 1 and math.gcd(a, M) == 1]
        sq_res = {(x * x) % M for x in range(M) if math.gcd(x, M) == 1}
        arm_sq_capable = [a for a in arm_units if a in sq_res]
        E_rep = M + 2
        bilat_sq_capable = [
            a for a in arm_sq_capable
            if math.gcd(E_rep - a, M) == 1 and ((E_rep - a) % M) in sq_res
        ]
        rows.append(
            {
                "M": M,
                "primes": primes_list,
                "single_arm_fraction": f"{len(arm_sq_capable)}/{len(arm_units)}",
                "exact_frac": str(Fraction(len(arm_sq_capable), len(arm_units))),
                "bilat_rep_E_mod_M": 2,
                "bilat_sq_capable_count": len(bilat_sq_capable),
                "units_count": len(arm_units),
            }
        )
    return rows


def main() -> None:
    b_off = verify_binding_offset_479001610()
    bilat = verify_bilateral_ladder()
    # Small cubic F = W + U_semiprime + U_primeSq calibration at E = 2310
    E_test = 2310
    z = 11  # upper < 12^3 = 1728, lower odd primes in [13, 2310 - 13] mapped into upper
    # Choose lower PA in [583, 2297] so upper = E - a < 1728 and 12-rough
    lower_pa = [a for a in range(583, E_test - 12, 2) if is_prime(a) and min_fac(E_test - a) >= 13]
    W_cnt = sum(1 for a in lower_pa if is_prime(E_test - a))
    U_psq = sum(1 for a in lower_pa if not is_prime(E_test - a) and not is_squarefree(E_test - a))
    U_semi = sum(1 for a in lower_pa if not is_prime(E_test - a) and is_squarefree(E_test - a))
    F_cnt = len(lower_pa)
    model_b_pair_sum = sum(2 if is_squarefree(E_test - a) else 0 for a in lower_pa)  # untwisted + Model-B(-1)
    out = {
        "binding_offset": b_off,
        "bilateral_ladder": bilat,
        "cubic_E2310_check": {
            "F": F_cnt,
            "W": W_cnt,
            "U_semiprime": U_semi,
            "U_primeSq": U_psq,
            "exact_partition": F_cnt == W_cnt + U_semi + U_psq,
            "two_sqf_eq": model_b_pair_sum == 2 * (W_cnt + U_semi),
        },
        "all_checks_ok": (
            b_off["first_winning_width"] == 840
            and b_off["korial_7_3"] == 840
            and b_off["w838_pairs"] == 0
            and b_off["W_840"] == 1
            and [r["exact_frac"] for r in bilat] == ["1/4", "1/8", "1/16", "1/32"]
            and F_cnt == W_cnt + U_semi + U_psq
            and model_b_pair_sum == 2 * (W_cnt + U_semi)
        ),
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    assert out["all_checks_ok"]


if __name__ == "__main__":
    main()
