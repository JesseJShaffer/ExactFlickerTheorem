#!/usr/bin/env python3
"""Tier-(C) Phase 1 Probe (GRH47a / GRH48a):
Native-EFT vs. Classical Strength Benchmark for Uniform Continuum Depth & Finite-Point Siegel Reduction.
"""
import json, math, pathlib
import mpmath as mp

mp.mp.dps = 30
OUT_JSON = pathlib.Path(__file__).with_suffix(".json")


def kronecker_neg_d(D: int, n: int) -> int:
    if n == 0:
        return 0
    res, m, e2 = 1, n, 0
    while m % 2 == 0:
        m //= 2
        e2 += 1
    if e2 > 0:
        d8 = (-D) % 8
        if d8 % 2 == 0:
            return 0
        if d8 in (3, 5) and (e2 % 2 == 1):
            res = -res
    a, b = (-D) % m, m
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def first_split_prime(D: int) -> int:
    p = 2
    while True:
        if all(p % q != 0 for q in range(2, int(p**0.5) + 1)) and kronecker_neg_d(D, p) == 1:
            return p
        p += 1


def class_number_neg(D: int) -> int:
    s = 0
    for a in range(1, D):
        k = kronecker_neg_d(D, a)
        if k:
            s += a * k
    return -s // D


def r_D(D: int, n: int) -> int:
    s, d = 0, 1
    while d * d <= n:
        if n % d == 0:
            s += kronecker_neg_d(D, d)
            if d * d != n:
                s += kronecker_neg_d(D, n // d)
        d += 1
    return s


def mu_mobius(n: int) -> int:
    m, cnt, p = n, 0, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            cnt += 1
            if m % p == 0:
                return 0
        p += 1
    if m > 1:
        cnt += 1
    return -1 if (cnt % 2) else 1


def r_PX(D: int, n: int) -> int:
    s, d = 0, 1
    while d * d <= n:
        if n % (d * d) == 0:
            s += mu_mobius(d) * r_D(D, n // (d * d))
        d += 1
    return s


def iter_erfc_fast(k: int, y: float) -> float:
    if y > 8.5:
        return 0.0
    if k == 0:
        return math.erfc(y)
    T = max(0.0, 2.0 * math.log(9.0 / y))
    if T == 0.0:
        return 0.0
    N = 72
    dt = T / N
    fact = math.factorial(k - 1)
    s = 0.0
    for i in range(N + 1):
        t = i * dt
        w = 1.0 if (i == 0 or i == N) else (4.0 if (i % 2 == 1) else 2.0)
        s += w * (t ** (k - 1) / fact) * math.erfc(y * math.exp(0.5 * t))
    return s * dt / 3.0


def main() -> None:
    z2 = math.pi**2 / 6.0
    c_ord = math.sqrt(math.pi) / 2.0
    c_px = z2 * c_ord

    cases = [
        {"D": 163, "h": class_number_neg(163), "L1": None},
        {"D": 10343, "h": class_number_neg(10343), "L1": None},
        {"D": 77683, "h": class_number_neg(77683), "L1": None},
        {"D": 85507, "h": class_number_neg(85507), "L1": None},
        # Batch 15/16 tight champion D = 462883 (L1 = 0.2124086 verified in B15/GRH46)
        {"D": 462883, "h": 146, "L1": 0.2124086},
    ]

    rows = []
    for item in cases:
        D = item["D"]
        h = item["h"]
        L1 = item["L1"] if item["L1"] is not None else math.pi * h / math.sqrt(D)
        xD = 2.0 * math.pi / math.sqrt(D)
        ps = first_split_prime(D)

        # Sufficient k bounds:
        # 1) Classical Batch 16 PrimeEX (delta=1, zeta(3/2)^2 < 9, contraction 2^{-k}):
        rhs_px_cl = 9.0 * c_px / (math.e * L1 * math.sqrt(xD))
        k_px_cl = math.ceil(math.log2(rhs_px_cl))

        # 2) Native-EFT Split-Desert PrimeEX (delta=2, eta=1, Dirichlet factor 1 + 9/P_split, contraction 4^{-k}):
        sd_fac_d2 = 1.0 + 9.0 / ps
        rhs_px_sd_d2 = c_px * ((2.0 / math.e) ** 2) * sd_fac_d2 / (L1 * (xD ** 1.5))
        k_px_sd_d2 = math.ceil(math.log(rhs_px_sd_d2) / math.log(4.0))

        # 3) Ordinary Epstein Tower (delta=1 and delta=2; 0 <= r_D(n) <= tau(n), no zeta(2) penalty!):
        rhs_ord_d1 = 9.0 * c_ord / (math.e * L1 * math.sqrt(xD))
        k_ord_d1 = math.ceil(math.log2(rhs_ord_d1))
        rhs_ord_d2 = 9.0 * c_ord * ((2.0 / math.e) ** 2) / (L1 * (xD ** 1.5))
        k_ord_d2 = math.ceil(math.log(rhs_ord_d2) / math.log(4.0))

        # Boundary points M_D^{(2j+1)}(1) > 0 check for D <= 85507 (where r_D is fast):
        ord_boundary_pts = None
        if D <= 85507:
            Nmax = int(50.0 / xD) + 5
            r_vals = [r_D(D, n) for n in range(Nmax + 1)]
            ord_boundary_pts = []
            # Check k = 0, 2, 4, 6 (corresponding to M_D^{(2j+1)}(1) for j = 0..3!)
            for k in [0, 2, 4, 6]:
                s_ord = 0.0
                for n in range(1, Nmax + 1):
                    if r_vals[n]:
                        s_ord += (r_vals[n] / math.sqrt(n)) * iter_erfc_fast(k, math.sqrt(n * xD))
                T_ord = (math.sqrt(math.pi * xD) / (2 ** (k + 1))) * s_ord
                ord_boundary_pts.append({"k": k, "normalized_M_at_1": L1 - T_ord, "pos": (L1 - T_ord) > 0})

        rows.append({
            "D": D,
            "h": h,
            "L1": L1,
            "xD": xD,
            "P_split": ps,
            "k_PX_classical_d1": k_px_cl,
            "k_PX_splitDesert_d2": k_px_sd_d2,
            "k_Ord_d1": k_ord_d1,
            "k_Ord_d2": k_ord_d2,
            "split_desert_dirichlet_factor": sd_fac_d2,
            "split_desert_gain_vs_9": 9.0 / sd_fac_d2,
            "ord_boundary_pts_j0_to_3": ord_boundary_pts,
        })

    # RH-GUARD-28 half-line collar-to-integral ratios at D=163, sigma=0.75, k=0..4
    # Exact Mellin relation on Ioi 0:
    # I_PX(k) = (1/zeta(2*sigma)) * I_ord(k) - Collar(k)
    # where I_ord(k) = int_0^inf e^{alpha*t} M_D^{(k+1)}(e^{-t}) dt
    # and Collar(k) = sum_{d>=1} (mu(d)/d^{2*sigma}) int_0^{2 log d} e^{alpha*t} M_D^{(k+1)}(e^{-t}) dt
    # Using exact GRH45 series on M_D^{(k+1)}(e^{-t}) at D=163, alpha = 0.25 (sigma = 0.75):
    D_col, sigma_col, alpha_col = 163, 0.75, 0.25
    h_col = 1
    x0_col = 2.0 * math.pi / math.sqrt(D_col)
    z2s = float(mp.zeta(2 * sigma_col))
    inv_z2s = 1.0 / z2s
    r163 = [r_D(163, n) for n in range(1, 200)]

    def md_ord_val(k: int, t: float) -> float:
        # M_D^{(k+1)}(e^{-t}) = (2^k * 2*h) * e^{-t/2} - (2 / sqrt(2) * D^{1/4}) * sum r(n)/sqrt(n) E_k(sqrt(n * x0 * e^t))
        v = math.exp(-t)
        lead = (2 ** k) * 2.0 * h_col * math.sqrt(v)
        pref = (2.0 * (D_col ** 0.25)) / math.sqrt(2.0)
        x = x0_col * math.exp(t)
        s = 0.0
        for idx, rn in enumerate(r163, 1):
            if rn == 0:
                continue
            y = math.sqrt(idx * x)
            if y > 8.5:
                break
            s += (rn / math.sqrt(idx)) * iter_erfc_fast(k, y)
        return lead - pref * s

    # Precompute mobius for d=1..80
    mu_arr = [mu_mobius(d) for d in range(1, 81)]
    collar_rows = []
    for k in range(5):
        # Simpson on [0, T_max=16] for I_ord and [0, 2 log d] for collar terms
        M_pts = 160
        Tmax = 16.0
        dt = Tmax / M_pts
        grid = [i * dt for i in range(M_pts + 1)]
        vals = [math.exp(alpha_col * t) * md_ord_val(k, t) for t in grid]
        I_ord = (dt / 3.0) * sum(vals[i] * (1.0 if i in (0, M_pts) else (4.0 if i % 2 else 2.0)) for i in range(M_pts + 1))

        collar = 0.0
        for d in range(2, 81):
            md = mu_arr[d - 1]
            if md == 0:
                continue
            b = 2.0 * math.log(d)
            ns = 32
            hstep = b / ns
            sub = 0.0
            for i in range(ns + 1):
                tt = i * hstep
                ww = 1.0 if i in (0, ns) else (4.0 if i % 2 else 2.0)
                sub += ww * math.exp(alpha_col * tt) * md_ord_val(k, tt)
            collar += (md / (d ** (2 * sigma_col))) * (sub * hstep / 3.0)
        I_px = inv_z2s * I_ord - collar
        collar_rows.append({
            "k": k,
            "I_ord": I_ord,
            "inv_zeta_2sigma_mul_I_ord": inv_z2s * I_ord,
            "collar": collar,
            "I_px": I_px,
            "abs_collar_over_I_px": abs(collar) / abs(I_px),
        })

    strength_table = [
        {
            "metric": "Continuum Dirichlet Factor & Decay Rate",
            "classical_baseline": "Batch 16: delta=1, tau(n) => C=9, contraction 2^{-k}",
            "native_eft": "Split-Desert (GRH43a/44/45a): r_PX(2..P_split-1)=0, delta=2 => C=1+9/P_split, contraction 4^{-k}",
            "gain_example": f"D=85,507 (P_split=61): 7.84x factor drop (9 -> 1.148), k drops 8 -> 6",
        },
        {
            "metric": "Ordinary vs PrimeEX Leading Coefficient",
            "classical_baseline": "PrimeEX has 1/zeta(2) factor and requires RH-GUARD-28 half-line collar",
            "native_eft": "Ordinary Epstein M_D^{(k+1)} eliminates zeta(2) penalty (1.645x stronger) & has ZERO Mellin collar",
            "gain_example": f"Universal finite-point Siegel reduction: k_ord<=k_PX + K+1 point checks M_D^{{(2j+1)}}(1)>0",
        },
    ]

    all_ok = all(
        r["k_PX_splitDesert_d2"] <= r["k_PX_classical_d1"]
        and (r["ord_boundary_pts_j0_to_3"] is None or all(pt["pos"] for pt in r["ord_boundary_pts_j0_to_3"]))
        for r in rows
    ) and all(c["I_px"] > 0 and c["collar"] < 0 for c in collar_rows)

    payload = {
        "all_checks_ok": all_ok,
        "cases": rows,
        "collar_D163_sigma075": collar_rows,
        "native_eft_vs_classical_table": strength_table,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print("=== PILLAR 1 (SIEGEL): NATIVE-EFT VS CLASSICAL BENCHMARK ===")
    for r in rows:
        print(
            f"D={r['D']:6d} P_split={r['P_split']:2d} | k_PX(cl,d=1)={r['k_PX_classical_d1']} -> "
            f"k_PX(SplitDesert,d=2)={r['k_PX_splitDesert_d2']} ({r['split_desert_gain_vs_9']:.2f}x fac gain) | "
            f"k_Ord(d=1)={r['k_Ord_d1']}, k_Ord(d=2)={r['k_Ord_d2']}"
        )
    for c in collar_rows:
        print(
            f"Collar k={c['k']}: I_px={c['I_px']:.5f}, collar={c['collar']:.5f}, |collar|/I_px={c['abs_collar_over_I_px']:.4f}"
        )
    print(f"all_checks_ok={all_ok} -> wrote {OUT_JSON}")


if __name__ == "__main__":
    main()
