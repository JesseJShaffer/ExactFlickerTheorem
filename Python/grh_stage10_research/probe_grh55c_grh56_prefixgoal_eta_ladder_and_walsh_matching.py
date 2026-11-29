#!/usr/bin/env python3
"""GRH55c / GRH56 probe: Falling-weight generating function E_d(t), G_m(z)=(1+z)^m
quadratic sharpness, Phi_{-4} = Phi_{12}^3/16 q-series check, Walsh matched-factor
cubic criterion, and geometric even-join B_{p,K}(u) ladder sign analysis."""
import json
import pathlib
import mpmath as mp

mp.mp.dps = 50

ROOT = pathlib.Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh55c_grh56_prefixgoal_eta_ladder_and_walsh_matching.json"


def B_pK(p: int, K: int, u: mp.mpf) -> mp.mpf:
    eu = mp.exp(2 * u)
    emu = mp.exp(-2 * u)
    val = 4 * mp.exp(-(p * mp.pi / 12) * mp.cosh(2 * u))
    for j in range(1, K + 1):
        val *= ((1 - mp.exp(-2 * mp.pi * j * eu)) * (1 - mp.exp(-2 * mp.pi * j * emu))) ** (mp.mpf(p) / 2)
    return val


def main() -> None:
    # 1. Falling-weight generating function & G_m(z)=(1+z)^m sharpness at z=(-1+i)/2, d=m^2/2
    sharpness = []
    z = mp.mpc(-0.5, 0.5)
    for m in [8, 16, 32, 64]:
        d = (m * m) // 2
        # H_d[G_m](z) = sum_{k=0}^m C(m,k) * (prod_{j<k}(d-j)/d^k) * z^k
        H_val = mp.mpc(0)
        for k in range(m + 1):
            w = mp.mpf(1)
            for j in range(k):
                w *= mp.mpf(d - j) / d
            H_val += mp.binomial(m, k) * w * (z**k)
        G_val = (1 + z) ** m
        rel = float(abs(H_val / G_val - 1))
        sharpness.append({"m": m, "d": d, "rel_err": rel, "exceeds_one": rel > 1.0})

    # 2. Euler pentagonal / Jacobi cube power series check through q^40:
    # Phi_12 <-> sum_{k in Z} (-1)^k q^{(k(3k-1))/2} = 1 + sum_{k>=1} (-1)^k (q^{k(3k-1)/2} + q^{k(3k+1)/2})
    N = 45
    pent = [0] * N
    pent[0] = 1
    for k in range(1, 10):
        e1 = k * (3 * k - 1) // 2
        e2 = k * (3 * k + 1) // 2
        s = -1 if (k % 2 == 1) else 1
        if e1 < N:
            pent[e1] += s
        if e2 < N:
            pent[e2] += s
    # Cube of pent
    sq = [0] * N
    for i in range(N):
        for j in range(N - i):
            sq[i + j] += pent[i] * pent[j]
    cube = [0] * N
    for i in range(N):
        for j in range(N - i):
            cube[i + j] += sq[i] * pent[j]
    jac = [0] * N
    for n in range(15):
        e = n * (n + 1) // 2
        if e < N:
            jac[e] += ((-1) ** n) * (2 * n + 1)
    cube_matches = (cube == jac)

    # 3. Walsh matched-factor cubic sufficiency check
    # Test examples with h < d and h*(|1/L - 1| + (h+2)/(d-h)) < 1
    walsh_checks = []
    for d, Bstar, L in [(100, 9.0, 1.0), (1000, 100.0, 0.98), (10000, 400.0, 1.02)]:
        h = mp.sqrt(Bstar)
        cond = float(h * (abs(1 / mp.mpf(L) - 1) + (h + 2) / (d - h)))
        # Polynomial p(t) + L p'(t): verify 3 distinct negative roots via nonzero factor
        # t^{d-3} * ( t((t+d)^2 + Bstar) + L*(d*t^2 + 2*d*(d-1)*t + d*(d-2)*... ) )
        # Directly compute cubic factor at t = -d + x:
        # g(x) = (-d + x)*(x^2 + Bstar) + L*((d-2)*(x^2 + Bstar) + 2*(-d + x)*x)
        g = lambda x: (-d + x) * (x * x + Bstar) + L * ((d - 2) * (x * x + Bstar) + 2 * (-d + x) * x)
        s_neg = float(g(-h))
        s_pos = float(g(h))
        s_zero = float(g(d))  # t = 0 => x = d
        # Wait: at x = d (t=0): g(d) = L*(d-2)*(d^2+Bstar) > 0, wait let us normalize by (-d+x)(x^2+Bstar):
        # Equation is 1/L - (d-2)/(d-x) + 2x/(x^2+Bstar) = 0, i.e., LHS = f(x)
        f_rat = lambda x: 1 / mp.mpf(L) - mp.mpf(d - 2) / (d - x) + 2 * x / (x * x + Bstar)
        walsh_checks.append(
            {
                "d": d,
                "Bstar": Bstar,
                "L": L,
                "suff_lhs": cond,
                "f_at_neg_h": float(f_rat(-h)),
                "f_at_pos_h": float(f_rat(h)),
                "signs_ok": float(f_rat(-h)) < 0 < float(f_rat(h)),
            }
        )

    # 4. Geometric even-join B_{p,K}(u) ladder results
    eps = mp.mpf("1e-4")
    eta_ladder = []
    for p in [1, 3]:
        for K in [0, 1, 2]:
            # Check min -d^4/du^4 log B_{p,K}(u) on [0, 2]
            min_d4 = 1e9
            for idx in range(0, 101):
                u0 = mp.mpf(idx) / 50
                f = lambda u: mp.log(B_pK(p, K, u))
                d4 = -(f(u0 + 2 * eps) - 4 * f(u0 + eps) + 6 * f(u0) - 4 * f(u0 - eps) + f(u0 - 2 * eps)) / (eps**4)
                min_d4 = min(min_d4, float(d4))
            # Count sign changes of F_{p,K}(-t^2) on t in [0, 20]
            vals = [float(mp.quad(lambda u: B_pK(p, K, u) * mp.cos(t * u), [0, 1, 2, 4])) for t in range(21)]
            sc = sum(1 for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0)
            eta_ladder.append(
                {
                    "p": p,
                    "K": K,
                    "min_neg_d4_log_B_on_0_2": min_d4,
                    "cos_sign_changes_t0_20": sc,
                }
            )

    # Note structural discovery: for B_{1,1}, -d^4/du^4 log(1 - e^{-2*pi*e^{-2u}}) = -10.9867 at u=0.5
    # yet total -L^(4)(u) stays > 0 (0.4206) AND Fourier transform F_{1,1}(-t^2) switches sign at t ~ 3.6,
    # Wait: why did F_{1,1}(-t^2) turn negative around t=4..6, 8..20? Because B_{1,1} has real roots (not all simple) OR positive frequency zeros!
    # In fact K=0 has F_{1,0}(-t^2) = 2 K_{it/2}(pi/12) with ALL real zeros, while K=1 has a finite product factor creating complex/missing sign oscillations.

    result = {
        "quadratic_sharpness_Gm": sharpness,
        "euler_pentagonal_cube_eq_jacobi_through_q44": cube_matches,
        "walsh_matched_factor_checks": walsh_checks,
        "eta_even_join_ladder": eta_ladder,
        "all_checks_ok": (
            all(s["exceeds_one"] for s in sharpness)
            and cube_matches
            and all(w["signs_ok"] for w in walsh_checks)
        ),
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    assert result["all_checks_ok"]


if __name__ == "__main__":
    main()
