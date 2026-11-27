#!/usr/bin/env python3
"""
GRH45 Empirical Verification & Bisection Probe (`completePrimeExMDTower` & `RH-GUARD-28` Collar)

Verifies purely with Python stdlib `math`:
1. Exact iterated `E_k(y) = iterErfcR k y` series vs. numerical suffix quadrature for
   `M_D^{PX,(k+1)}(e^{-x})` across `D ∈ {3, 4, 7, 19, 43, 67, 163, 10343, 77683, 85507}`.
2. Clearance ladder across `D`: `M_D^{PX,(2)}` clears `D = 163` and `D = 10,343`
   while `D = 77,683` (`M2_min ≈ -0.445`) & `D = 85,507` (`M2_min ≈ -2.279`) clear at `M_D^{PX,(3)}`.
3. Exact all-`k` `n = 1` Tier-(B) dip threshold `L1_crit^{PX}(k, y) = (π²/6)(√π/2)(y * E_k(y) / 2^k)`.
4. `RH-GUARD-28` exact One-Sided PrimeEX Mellin Collar Identity:
   `∫_0^∞ e^{α x} M_D^{PX}(e^{-x}) dx = ζ(2σ)^{-1} ∫_0^∞ e^{α t} M_D(e^{-t}) dt - ∑_{d ≥ 1} (μ(d)/d^{2σ}) ∫_0^{2 log d} e^{α t} M_D(e^{-t}) dt`
   showing why naive `I_px_naive != I_raw / ζ(2σ)`.
"""

import json
import math
from pathlib import Path

OUT_JSON = Path(__file__).with_suffix(".json")


def kron(D: int, n: int) -> int:
    a = -D
    if n == 0:
        return 0
    if n == 1:
        return 1
    res = 1
    while n % 2 == 0:
        n //= 2
        r = a % 8
        if r in (3, 5):
            res = -res
        elif r % 2 == 0:
            return 0
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            r = n % 8
            if r in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def mobius_upto(N: int):
    mu = [1] * (N + 1)
    is_p = [True] * (N + 1)
    for i in range(2, N + 1):
        if is_p[i]:
            for j in range(i, N + 1, i):
                is_p[j] = False
                mu[j] = -mu[j]
            i2 = i * i
            for j in range(i2, N + 1, i2):
                mu[j] = 0
    return mu


def compute_r_and_rPX(D: int, N: int, mu):
    r = [0] * (N + 1)
    for d in range(1, N + 1):
        c = kron(D, d)
        if c:
            for m in range(d, N + 1, d):
                r[m] += c
    rPX = [0] * (N + 1)
    for d in range(1, int(math.isqrt(N)) + 1):
        md = mu[d]
        if md:
            d2 = d * d
            for q in range(1, N // d2 + 1):
                rPX[d2 * q] += md * r[q]
    return r, rPX


def L1_val(D: int) -> float:
    if D == 3:
        return math.pi / (3.0 * math.sqrt(3.0))
    if D == 4:
        return math.pi / 4.0
    s = sum(a * kron(D, a) for a in range(1, D))
    h = -s / D
    return 2.0 * math.pi * h / (2.0 * math.sqrt(D))


def iter_erfc(k: int, y: float) -> float:
    if k == 0:
        return math.erfc(y)
    dt = 0.005
    fact = math.factorial(k - 1)
    s = 0.0
    for i in range(6001):
        t = i * dt
        arg = y * math.exp(0.5 * t)
        if arg > 12.0:
            break
        w = 0.5 if i == 0 else 1.0
        s += w * (t ** (k - 1)) * math.erfc(arg)
    return s * dt / fact


def suffix_trapz(arr, dx: float):
    out = [0.0] * len(arr)
    for i in range(len(arr) - 2, -1, -1):
        out[i] = out[i + 1] + 0.5 * dx * (arr[i] + arr[i + 1])
    return out


def trapz(vals, dx: float) -> float:
    if len(vals) < 2:
        return 0.0
    return dx * (0.5 * vals[0] + sum(vals[1:-1]) + 0.5 * vals[-1])


def main():
    mu = mobius_upto(2000)
    inv_z2 = 6.0 / (math.pi ** 2)
    z2 = (math.pi ** 2) / 6.0

    # 1. All-k n=1 Tier-(B) critical thresholds
    thresholds = []
    for k in range(0, 6):
        best_y, best_raw, best_px = 0.0, 0.0, 0.0
        for j in range(1, 300):
            y = 0.01 * j
            raw_c = (math.sqrt(math.pi) / 2.0) * y * iter_erfc(k, y) / (2 ** k)
            px_c = z2 * raw_c
            if px_c > best_px:
                best_px = px_c
                best_raw = raw_c
                best_y = y
        thresholds.append({
            "k": k,
            "order": k + 1,
            "peak_y": round(best_y, 2),
            "peak_lam": round(1.0 / (best_y ** 2), 4),
            "L1_crit_raw": round(best_raw, 6),
            "L1_crit_px": round(best_px, 6),
        })

    # 2. Tower sweep across D in {3, 4, 7, 19, 43, 67, 163, 10343, 77683, 85507}
    disc_rows = []
    for D in [3, 4, 7, 19, 43, 67, 163, 10343, 77683, 85507]:
        wD = 6 if D == 3 else (4 if D == 4 else 2)
        L1 = L1_val(D)
        h = wD * math.sqrt(D) * L1 / (2.0 * math.pi)
        N = 1500 if D > 10000 else 600
        r, rPX = compute_r_and_rPX(D, N, mu)
        cD = wD * (D ** 0.25) / math.sqrt(2.0)

        def md_px(x):
            v = math.exp(-x)
            pref = 2.0 * math.pi / (v * math.sqrt(D))
            tail = 0.0
            for n in range(1, N + 1):
                cn = rPX[n]
                if cn:
                    arg = math.sqrt(pref * n)
                    if arg < 10.0:
                        tail += (cn / math.sqrt(n)) * math.erfc(arg)
            return 2.0 * h * inv_z2 * math.sqrt(v) - cD * tail

        dx = 0.02
        xs = [dx * j for j in range(1001)]
        M1 = [md_px(x) for x in xs]
        M2 = suffix_trapz(M1, dx)
        M3 = suffix_trapz(M2, dx)
        M4 = suffix_trapz(M3, dx)
        cut = int(12.0 / dx)
        m2_series_1 = 4.0 * h * inv_z2 - cD * sum(
            (rPX[n] / math.sqrt(n)) * iter_erfc(1, math.sqrt(2.0 * math.pi * n / math.sqrt(D)))
            for n in range(1, N + 1)
            if rPX[n]
        )
        disc_rows.append({
            "D": D,
            "L1": round(L1, 6),
            "M1_at_1": round(M1[0], 6),
            "M1_min": round(min(M1[:cut]), 6),
            "M2_at_1": round(M2[0], 6),
            "M2_series_at_1": round(m2_series_1, 6),
            "M2_min": round(min(M2[:cut]), 6),
            "M3_at_1": round(M3[0], 6),
            "M3_min": round(min(M3[:cut]), 6),
            "M4_at_1": round(M4[0], 6),
            "M4_min": round(min(M4[:cut]), 6),
        })

    # 3. RH-GUARD-28 One-Sided Mellin Collar Identity at D=163, sigma=0.75
    D = 163
    wD = 2
    L1 = L1_val(D)
    h = wD * math.sqrt(D) * L1 / (2.0 * math.pi)
    N = 800
    r, rPX = compute_r_and_rPX(D, N, mu)
    cD = wD * (D ** 0.25) / math.sqrt(2.0)

    def md_raw(x):
        v = math.exp(-x)
        pref = 2.0 * math.pi / (v * math.sqrt(D))
        return 2.0 * h * math.sqrt(v) - cD * sum(
            (r[n] / math.sqrt(n)) * math.erfc(math.sqrt(pref * n))
            for n in range(1, N + 1)
            if r[n] and pref * n < 100.0
        )

    def md_px(x):
        v = math.exp(-x)
        pref = 2.0 * math.pi / (v * math.sqrt(D))
        return 2.0 * h * inv_z2 * math.sqrt(v) - cD * sum(
            (rPX[n] / math.sqrt(n)) * math.erfc(math.sqrt(pref * n))
            for n in range(1, N + 1)
            if rPX[n] and pref * n < 100.0
        )

    sigma = 0.75
    alpha = sigma - 0.5
    dx = 0.01
    xs = [dx * j for j in range(2501)]
    I_raw_one = trapz([math.exp(alpha * x) * md_raw(x) for x in xs], dx)
    I_px_one = trapz([math.exp(alpha * x) * md_px(x) for x in xs], dx)
    I_px_naive = 2.0 * md_px(0.0) + 2.0 * alpha * trapz([math.sinh(alpha * x) * md_px(x) for x in xs], dx)
    I_raw_mellin = 2.0 * md_raw(0.0) + 2.0 * alpha * trapz([math.sinh(alpha * x) * md_raw(x) for x in xs], dx)
    zeta15 = sum(n ** (-1.5) for n in range(1, 50000)) + (50000 ** (-0.5)) / 0.5
    collar = 0.0
    for d in range(2, 150):
        if mu[d] == 0:
            continue
        T = 2.0 * math.log(d)
        Mstep = max(20, int(T / 0.01))
        hs = T / Mstep
        col_d = trapz([math.exp(alpha * (i * hs)) * md_raw(i * hs) for i in range(Mstep + 1)], hs)
        collar += (mu[d] / (d ** (2.0 * sigma))) * col_d
    rhs_collar = I_raw_one / zeta15 - collar

    summary = {
        "probe": "GRH45 Complete PrimeEX Iterated Tower & RH-GUARD-28 Collar",
        "disc_count": len(disc_rows),
        "all_M3_pos": all(row["M3_min"] > 0.0 for row in disc_rows),
        "all_M4_pos": all(row["M4_min"] > 0.0 for row in disc_rows),
        "max_M2_series_quad_err": max(abs(r["M2_at_1"] - r["M2_series_at_1"]) for r in disc_rows),
        "collar_err_D163_sigma075": abs(I_px_one - rhs_collar),
        "naive_mellin_D163_sigma075": I_px_naive,
        "exact_scaled_mellin_D163_sigma075": I_raw_mellin / zeta15,
        "thresholds": thresholds,
        "discriminants": disc_rows,
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "discriminants"}, indent=2))


if __name__ == "__main__":
    main()
