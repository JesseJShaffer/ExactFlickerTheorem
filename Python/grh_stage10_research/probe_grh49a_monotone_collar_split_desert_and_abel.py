#!/usr/bin/env python3
"""Tier-(C) Step 1 Probe (GRH49a):
Monotone Tonelli Collar Continuation, Native-EFT Split-Desert k_0^(SD) vs Classical k_0^(cl),
Abel Character-Sum Real-Axis Gate, and RH-GUARD-28 Denominator Crossing Verification.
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


def iter_erfc(k: int, y: float) -> float:
    if y > 9.0:
        return 0.0
    if k == 0:
        return math.erfc(y)
    umax = max(0.5, 2.0 * math.log(9.5 / max(y, 1e-12)))
    steps = 48
    du = umax / steps
    inv_fact = 1.0 / math.factorial(k - 1)
    tot = 0.0
    for i in range(steps):
        u = (i + 0.5) * du
        arg = y * math.exp(0.5 * u)
        if arg <= 9.5:
            tot += (u ** (k - 1)) * inv_fact * math.erfc(arg)
    return tot * du


def normalized_debit_PX(D: int, L1: float, k: int, t: float, r_vals: list[int]) -> float:
    xD = 2.0 * math.pi / math.sqrt(D)
    x = xD * math.exp(t)
    cp = (math.pi**2 / 6.0) * (math.sqrt(math.pi) / 2.0)
    pref = cp * math.sqrt(x) / (L1 * (2.0**k))
    s = 0.0
    nmax = max(25, int(90.0 / max(x, 1e-12)) + 1)
    nmax = min(nmax, len(r_vals) - 1)
    for n in range(1, nmax + 1):
        rn = r_vals[n]
        if rn == 0:
            continue
        arg = math.sqrt(n * x)
        if arg > 9.0:
            break
        s += (rn / math.sqrt(n)) * iter_erfc(k, arg)
    return pref * s


def abel_lower_bound(D: int, sigma: float, periods: int = 2) -> dict:
    # A(t) has exact period D with mean h = class_number_neg(D)
    chi = [kronecker_neg_d(D, n % D) for n in range(D)]
    h = -sum(a * chi[a] for a in range(1, D)) // D
    A_per = [0] * (D + 1)
    for n in range(1, D + 1):
        A_per[n] = A_per[n - 1] + chi[n % D]
    assert A_per[D] == 0
    mean_A = sum(A_per[r] for r in range(D)) / D
    assert abs(mean_A - h) < 1e-12
    # Bounded centered primitive: C(t) = ∫_0^t (A(u) - h) du is D-periodic with max |C(t)| <= B_prim
    B_prim = 0.0
    run_int = 0.0
    for r in range(D):
        # on [r, r+1), A(u) - h = A_per[r] - h (constant!)
        B_prim = max(B_prim, abs(run_int))
        run_int += (A_per[r] - h)
        B_prim = max(B_prim, abs(run_int))
    assert abs(run_int) < 1e-9
    T = periods * D
    I_fin = 0.0
    for j in range(1, T):
        a_val = A_per[j % D]
        I_fin += a_val * (j**(-sigma) - (j + 1)**(-sigma)) / sigma
    mean_tail = h * (T**(-sigma)) / sigma
    ibp_err = B_prim * (T**(-sigma - 1.0))
    return {
        "h": h,
        "B_prim": B_prim,
        "T": T,
        "L_div_sigma_lb": I_fin + mean_tail - ibp_err,
        "sigma": sigma,
    }


def main():
    zeta2 = math.pi**2 / 6.0
    mu_star = sum((math.log(n) / (n * n)) for n in range(1, 2049)) / zeta2
    jensen_rhs = 2.0 * (1.0 - math.exp(-mu_star))

    conductors = [163, 10343, 77683, 85507, 462883]
    tonelli_rows = []
    threshold_rows = []

    for D in conductors:
        h = class_number_neg(D)
        L1 = math.pi * h / math.sqrt(D)
        ps = first_split_prime(D)
        xD = 2.0 * math.pi / math.sqrt(D)
        cp = zeta2 * math.sqrt(math.pi) / 2.0
        z52 = float(mp.zeta(2.5))
        tau_52_sq = z52 * z52  # <= 9 in Lean, exact zeta(5/2)^2 ~ 1.7997

        # Classical delta=2 vs Split-Desert delta=2 mass threshold: ∫_0^∞ B_{p,k}(t) dt <= (2/3) * U_{p,k}(2)
        pref_mass = (2.0 / 3.0) * (cp / L1) * ((2.0 / math.e) ** 2) * (xD ** (-1.5))
        k0_cl_tau = 0
        while pref_mass * 9.0 / (4.0 ** k0_cl_tau) >= jensen_rhs:
            k0_cl_tau += 1
        k0_sd = 0
        while pref_mass * (1.0 + 9.0 / ps) / (4.0 ** k0_sd) >= jensen_rhs:
            k0_sd += 1

        # Exact numerical debit masses ∫_0^∞ B_{p,k}(t) dt for k=0..4 on D=163,10343 (fast) & 77683..
        N_r = 2500
        r_vals = [0] + [r_PX(D, n) for n in range(1, N_r + 1)]
        # Quadrature over t in [0, 10] with dt = 0.25
        dt = 0.25
        ts = [(i + 0.5) * dt for i in range(40)]
        masses = []
        tonelli_rhs = []
        for k in range(5):
            vals = [normalized_debit_PX(D, L1, k, t, r_vals) for t in ts]
            m = sum(vals) * dt
            masses.append(m)
            if k < 4:
                tr = sum((1.0 - math.exp(-0.5 * t)) * v for t, v in zip(ts, vals)) * dt
                tonelli_rhs.append(tr)
        monotone_ok = all(masses[k + 1] <= masses[k] + 1e-10 for k in range(4))
        tonelli_rel_errs = [abs(masses[k + 1] - tonelli_rhs[k]) / max(masses[k + 1], 1e-12) for k in range(4)]
        first_emp_k0 = next(k for k, m in enumerate(masses) if m < jensen_rhs)

        tonelli_rows.append({
            "D": D,
            "h": h,
            "L1": round(L1, 8),
            "P_split": ps,
            "masses_k0_to_4": [round(m, 6) for m in masses],
            "tonelli_max_rel_err": round(max(tonelli_rel_errs), 5),
            "monotone_ok": monotone_ok,
            "first_empirical_k0": first_emp_k0,
        })
        threshold_rows.append({
            "D": D,
            "P_split": ps,
            "jensen_rhs": round(jensen_rhs, 6),
            "k0_classical_tau9": k0_cl_tau,
            "k0_split_desert": k0_sd,
            "k0_empirical": first_emp_k0,
            "factor_gain": round(9.0 / (1.0 + 9.0 / ps), 3),
        })

    # Abel character-sum check at D=163 and D=462883 (sigma = 0.5 and sigma = 0.75)
    abel_checks = [
        {"D": 163, "sigma": 0.5, **abel_lower_bound(163, 0.5, periods=8)},
        {"D": 163, "sigma": 0.75, **abel_lower_bound(163, 0.75, periods=8)},
        {"D": 462883, "sigma": 0.5, **abel_lower_bound(462883, 0.5, periods=4)},
        {"D": 462883, "sigma": 0.75, **abel_lower_bound(462883, 0.75, periods=4)},
    ]
    all_ok = (
        all(r["monotone_ok"] and r["tonelli_max_rel_err"] < 0.03 for r in tonelli_rows)
        and all(t["k0_split_desert"] <= t["k0_classical_tau9"] for t in threshold_rows)
        and all(a["L_div_sigma_lb"] > 0 for a in abel_checks)
    )
    payload = {
        "mu_star": round(mu_star, 8),
        "jensen_rhs": round(jensen_rhs, 8),
        "tonelli_rows": tonelli_rows,
        "native_eft_vs_classical_k0": threshold_rows,
        "abel_checks": abel_checks,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"probe_grh49a: all_checks_ok={all_ok}, jensen_rhs={jensen_rhs:.6f}")
    for row in threshold_rows:
        print(f"  D={row['D']:>6} (P_split={row['P_split']:>2}): k0_cl={row['k0_classical_tau9']} -> k0_SD={row['k0_split_desert']} (emp={row['k0_empirical']}, gain={row['factor_gain']}x)")
    for a in abel_checks:
        print(f"  Abel D={a['D']:>6}, sigma={a['sigma']}: L/s >= {a['L_div_sigma_lb']:.6f} (B_prim={a['B_prim']:.1f})")


if __name__ == "__main__":
    main()
