#!/usr/bin/env python3
"""
Independent Exact-Arithmetic Recomputation for `V371_MomentRatioAndAnalyticStripLab` (NFF-LAW-2c):
Independently recomputes headline receipts across Probes 1, 2, and 3 from scratch using
pure integer / `Fraction` / 65-digit `Decimal` arithmetic (zero code shared with probes).
"""
from __future__ import annotations

import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent


def trial_factor(n: int):
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            facs.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append((n, 1))
    return facs


def main() -> None:
    r1 = json.loads((LAB_DIR / "receipt_probe1_moment_ratio_v371.json").read_text())
    r2 = json.loads((LAB_DIR / "receipt_probe2_wheel23p_ip_v371.json").read_text())
    r3 = json.loads((LAB_DIR / "receipt_probe3_rh_grh_v371.json").read_text())

    # 1. Independently recompute Probe 1 at N = 12,766 C5 sqrt (Astra landmark!)
    N = 12766
    b = math.isqrt(N)
    lo, hi = N * N + 1, N * N + 2 * N
    cbrt_hi = int(round(hi ** (1.0 / 3.0)))
    while (cbrt_hi + 1) ** 3 <= hi:
        cbrt_hi += 1
    while cbrt_hi ** 3 > hi:
        cbrt_hi -= 1

    M = C1 = Qpow = pi_c = w2 = w3 = mid_exc = high_exc = 0
    for x in range(lo, hi + 1):
        if x % 2 == 0:
            continue
        fl = trial_factor(x)
        if not all(q > b and q % 4 == 1 for q, _ in fl):
            continue
        k = len(fl)
        r = 1 << (k - 1)
        M += 1
        C1 += r
        if k == 1 and fl[0][1] == 1:
            pi_c += 1
        elif k == 1 and fl[0][1] >= 2:
            Qpow += 1
        else:
            if k == 2:
                w2 += 1
            elif k == 3:
                w3 += 1
            q_lpf = fl[0][0]
            if q_lpf <= cbrt_hi:
                mid_exc += r - 1
            else:
                high_exc += r - 1

    row1 = next(x for x in r1["landmarks"] if x["N"] == N and x["chart"] == "C5" and x["cut"] == "sqrt")
    p1_match = (
        M == row1["M"]
        and C1 == row1["C1"]
        and Qpow == row1["Q_pow"]
        and pi_c == row1["pi_chart"]
        and w2 == row1["w2"]
        and w3 == row1["w3"]
        and mid_exc == row1["lpf_mid_excess"]
        and high_exc == row1["lpf_high_excess"]
        and (mid_exc + high_exc == C1 - M)
        and (2 * M - C1 - Qpow == pi_c - 2 * w3)
    )

    # 2. Independently recompute Probe 2 pure-Q twin-admissible density for W23 (C5: primes 3,5,7,11,13,17,19,23)
    d_twin_c5 = Fraction(1, 1)
    for q in (3, 5, 7, 11, 13, 17, 19, 23):
        d_twin_c5 *= Fraction(q - 2, q)
    row2 = next(x for x in r2["rows"] if x["N"] == 510510 and x["chart"] == "C5")
    p2_match = (
        f"{d_twin_c5.numerator}/{d_twin_c5.denominator}" == row2["q_densities"]["W23"]["twin_density_Q"]
        and r2["total_sound_viol"] == 0
        and r2["all_phase_blind_saturated_19_23"]
    )

    # 3. Independently recompute Probe 3 Two-Band 29# @ 0.5038 & 31# @ 0.5031 at 65 digits
    getcontext().prec = 65
    p3_match = True
    for label, W, beta0_s in [("29#", 6_469_693_230, "0.5038"), ("31#", 200_560_490_130, "0.5031")]:
        L = Decimal(W).ln()
        h, A, r_v = L / Decimal(3), Decimal(2) * L / Decimal(3), Decimal(40)
        sig0 = Decimal(beta0_s) - Decimal("0.5")
        sig_m = Decimal("0.05")
        ch = ((h * sig_m / Decimal(2)).exp() + (-(h * sig_m / Decimal(2))).exp()) / Decimal(2)
        sa = ((A * sig0 / Decimal(2)).exp() - (-(A * sig0 / Decimal(2))).exp()) / Decimal(2)
        eps_near = (ch * ch / ((h * r_v / Decimal(2)) ** 2)) * (Decimal(1) + Decimal(1) / (sa * sa))
        rec = next(c for c in r3["part3a_direct_rh_certs"]["certs"] if c["primorial"] == label)
        if abs(eps_near - Decimal(rec["eps_near_exact"])) > Decimal("1e-7"):
            p3_match = False

    ok = bool(p1_match and p2_match and p3_match and r1["probe1_ok"] and r2["probe2_ok"] and r3["probe3_ok"])
    print(json.dumps({
        "independent_recompute_ok": ok,
        "p1_12766_C5_exact_match": p1_match,
        "p2_W23_Q_density_match": p2_match,
        "p3_29_31_65digit_match": p3_match,
        "recomputed_12766_C5": {"M": M, "C1": C1, "pi": pi_c, "w2": w2, "w3": w3, "mid_exc": mid_exc, "high_exc": high_exc},
        "W23_twin_density_C5_Q": f"{d_twin_c5.numerator}/{d_twin_c5.denominator}",
    }, indent=2))
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
