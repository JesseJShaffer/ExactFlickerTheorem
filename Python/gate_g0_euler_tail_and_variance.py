#!/usr/bin/env python3
"""Stage U0 Python Gate G0 Oracle:
1. Group 1: G2.67 Exact Fraction oracle for nuAdmWheel / nuAdmEvenWheel modular variance stabilization.
2. Group 2: RH-GUARD-41 real-axis disproof witness at s = 3/4 (out to B = 200,000).
3. Group 3: RH-GUARD-41 off-axis pole rebound probe at s = 0.75 + 2i and 0.75 + 14.134725...i.
4. Group 4: GRH62b non-principal L(s, chi_{-4}) stabilization control & GRH62a/b #11b sigma > 1 tail bound.
"""

from __future__ import annotations

import cmath
import json
import math
import pathlib
import time
from fractions import Fraction


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i in range(2, limit + 1) if is_prime[i]]


def factorize(n: int) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if rem > 1:
        out.append((rem, 1))
    return out


def nu_adm_wheel(W: int, E: int) -> int:
    cnt = 0
    for a in range(W):
        if math.gcd(a, W) == 1 and math.gcd((E + W - a) % W, W) == 1:
            cnt += 1
    return cnt


def nu_adm_wheel_crt(W: int, E: int) -> int:
    if W == 0:
        return 0
    acc = 1
    for p, e in factorize(W):
        acc *= (p ** (e - 1)) * (p - 1 if E % p == 0 else p - 2)
    return acc


def prime_var_factor_q(p: int) -> Fraction:
    return Fraction(1) + Fraction(1, (p - 1) ** 3)


def mod_variance_factor_q(W: int) -> Fraction:
    if W == 0:
        return Fraction(1)
    acc = Fraction(1)
    for p, _ in factorize(W):
        if p % 2 == 1:
            acc *= prime_var_factor_q(p)
    return acc


def telescope_barrier_q(j: int) -> Fraction:
    return Fraction(1) + Fraction(1, 16 * j * (j - 1))


def even_target_second_moment_q(W: int) -> Fraction:
    vals = [nu_adm_wheel_crt(W, 2 * m) for m in range(W)]
    s1 = Fraction(sum(vals))
    s2 = Fraction(sum(v * v for v in vals))
    return Fraction(W) * s2 / (s1 * s1)


# Exact Bernoulli numbers B_0..B_16 via Akiyama-Tanigawa
def bernoulli_even_fracs(max_k: int) -> list[tuple[int, Fraction]]:
    # B_{2k} for k = 1..max_k
    n_max = 2 * max_k
    A = [Fraction(1, m + 1) for m in range(n_max + 1)]
    B = [Fraction(0)] * (n_max + 1)
    B[0] = A[0]
    for m in range(1, n_max + 1):
        for j in range(m, 0, -1):
            # Recompute table properly
            pass
    table = []
    out: list[tuple[int, Fraction]] = []
    for m in range(n_max + 1):
        table.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            table[j - 1] = j * (table[j - 1] - table[j])
        if m >= 2 and m % 2 == 0:
            out.append((m, table[0]))
    return out


BERNOULLI_2K = bernoulli_even_fracs(8)  # B_2 .. B_16


def hurwitz_zeta(s: complex, a: float, N: int = 80) -> complex:
    if abs(s - 1.0) < 1e-15:
        raise ValueError("Pole at s = 1")
    total = complex(0.0, 0.0)
    for k in range(N):
        total += (k + a) ** (-s)
    na = complex(N + a)
    total += (na ** (1.0 - s)) / (s - 1.0) + 0.5 * (na ** (-s))
    # Euler-Maclaurin correction: sum_{k=1}^8 (B_{2k} / (2k)!) * (s)_{2k-1} * (N+a)^{-(s+2k-1)}
    poch = s
    fact = 2.0
    inv_na_sq = na ** (-2.0)
    na_pow = na ** (-(s + 1.0))
    for two_k, b_val in BERNOULLI_2K:
        coeff = float(b_val) / fact
        total += coeff * poch * na_pow
        next_m = two_k
        poch *= (s + (next_m - 1)) * (s + next_m)
        fact *= (next_m + 1) * (next_m + 2)
        na_pow *= inv_na_sq
    return total


def zeta_complex(s: complex, N: int = 80) -> complex:
    return hurwitz_zeta(s, 1.0, N=N)


def chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def L_chi4_complex(s: complex, N: int = 80) -> complex:
    if abs(s - 1.0) < 1e-12:
        # Exact limit of 4^{-s} (zeta(s, 1/4) - zeta(s, 3/4)) as s -> 1
        total = 0.0 + 0j
        for k in range(N):
            total += 1.0 / (k + 0.25) - 1.0 / (k + 0.75)
        n1 = N + 0.25
        n2 = N + 0.75
        total += math.log(n2 / n1) + 0.5 * (1.0 / n1 - 1.0 / n2)
        for two_k, b_val in BERNOULLI_2K:
            total += (float(b_val) / two_k) * (n1 ** (-two_k) - n2 ** (-two_k))
        return 0.25 * total
    return (4.0 ** (-s)) * (hurwitz_zeta(s, 0.25, N=N) - hurwitz_zeta(s, 0.75, N=N))


def main() -> None:
    t0 = time.perf_counter()
    primes = sieve_primes(200_000)

    # ------------------------------------------------------------------
    # Group 1: G2.67 Exact Fraction Oracle
    # ------------------------------------------------------------------
    g1_checks = 0
    for W in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 30, 60, 120, 210]:
        for E in range(W):
            assert nu_adm_wheel(W, E) == nu_adm_wheel_crt(W, E), f"CRT mismatch W={W}, E={E}"
            g1_checks += 1

    moment_wheels = list(range(1, 31)) + [60, 120, 210, 720, 2310, 5040]
    for W in moment_wheels:
        lhs = even_target_second_moment_q(W)
        rhs = mod_variance_factor_q(W)
        assert lhs == rhs, f"Second moment mismatch W={W}: {lhs} != {rhs}"
        g1_checks += 1

    # Radical invariance: 5# = 30, 5! = 120, 6! = 720; 7# = 210, 7! = 5040
    m30 = mod_variance_factor_q(30)
    m120 = mod_variance_factor_q(120)
    m720 = mod_variance_factor_q(720)
    assert m30 == m120 == m720
    m210 = mod_variance_factor_q(210)
    m5040 = mod_variance_factor_q(5040)
    assert m210 == m5040
    g1_checks += 4

    step_wheels = [6, 30, 120, 210, 720, 2310, 5040, 30030, 510510]
    small_primes = [p for p in primes if p <= 100 and p % 2 == 1]
    for W in step_wheels:
        mw = mod_variance_factor_q(W)
        for p in small_primes:
            if W % p != 0:
                mwp = mod_variance_factor_q(W * p)
                assert mwp / mw == prime_var_factor_q(p)
                g1_checks += 1

    odd_primes_2000 = [p for p in primes if 3 <= p <= 2000]
    for J in [2, 3, 5, 10, 25, 50]:
        prod = Fraction(1)
        tail_primes = [p for p in odd_primes_2000 if p >= 2 * J + 1]
        for p in tail_primes:
            j = (p - 1) // 2
            step_rhs = telescope_barrier_q(j) / telescope_barrier_q(j + 1)
            assert prime_var_factor_q(p) <= step_rhs
            prod *= prime_var_factor_q(p)
            g1_checks += 1
        assert prod < telescope_barrier_q(J)
        g1_checks += 1

    # ------------------------------------------------------------------
    # Self-checks for Euler-Maclaurin complex evaluators
    # ------------------------------------------------------------------
    err_z2 = abs(zeta_complex(2.0 + 0j) - (math.pi ** 2) / 6.0)
    err_z4 = abs(zeta_complex(4.0 + 0j) - (math.pi ** 4) / 90.0)
    err_zero1 = abs(zeta_complex(0.5 + 14.134725141734693j))
    err_L1 = abs(L_chi4_complex(1.0 + 0j) - math.pi / 4.0)
    # Catalan constant ~ 0.9159655941772190150546
    err_L2 = abs(L_chi4_complex(2.0 + 0j) - 0.915965594177219015)
    assert max(err_z2, err_z4, err_zero1, err_L1, err_L2) < 1e-12, (
        err_z2, err_z4, err_zero1, err_L1, err_L2
    )

    # ------------------------------------------------------------------
    # Group 2: RH-GUARD-41 Real-Axis Disproof Witness (s = 3/4)
    # ------------------------------------------------------------------
    z_075 = zeta_complex(0.75 + 0j)
    assert z_075.real < -3.0 and abs(z_075.imag) < 1e-14
    checkpoints_g2 = [10, 100, 1000, 10_000, 100_000, 200_000]
    g2_rows = []
    f_075 = 1.0
    p_idx = 0
    for B in checkpoints_g2:
        while p_idx < len(primes) and primes[p_idx] <= B:
            p = primes[p_idx]
            f_075 *= (1.0 - p ** (-0.75))
            p_idx += 1
        tail_075 = f_075 * z_075.real
        assert f_075 > 0.0
        assert tail_075 < 0.0
        g2_rows.append({"B": B, "F_B_075": f_075, "zeta_tail_075": tail_075})
    assert all(
        abs(g2_rows[i + 1]["zeta_tail_075"]) < abs(g2_rows[i]["zeta_tail_075"])
        for i in range(len(g2_rows) - 1)
    )

    # ------------------------------------------------------------------
    # Group 3: RH-GUARD-41 Off-Axis Pole Rebound Probe
    # ------------------------------------------------------------------
    off_axis_points = {
        "s_075_plus_2i": 0.75 + 2.0j,
        "s_075_plus_gamma1i": 0.75 + 14.134725141734693j,
    }
    sample_Bs = [10, 50, 100, 251, 500, 1000, 5000, 10_000, 50_000, 100_000, 200_000]
    g3_results = {}
    for label, s_val in off_axis_points.items():
        z_s = zeta_complex(s_val)
        filt = 1.0 + 0j
        idx = 0
        min_dist = float("inf")
        min_B = 0
        trace = []
        for B in range(2, 200_001):
            if idx < len(primes) and primes[idx] == B:
                filt *= (1.0 - (B ** (-s_val)))
                idx += 1
            tail = filt * z_s
            dist = abs(tail - 1.0)
            if dist < min_dist:
                min_dist = dist
                min_B = B
            if B in sample_Bs:
                trace.append({"B": B, "dist_to_1": dist, "abs_tail": abs(tail)})
        end_dist = trace[-1]["dist_to_1"]
        assert min_B < 200_000 and end_dist > min_dist, f"Expected rebound for {label}"
        g3_results[label] = {
            "s": f"{s_val.real}+{s_val.imag}i",
            "min_dist_to_1": min_dist,
            "min_B": min_B,
            "dist_at_200k": end_dist,
            "trace": trace,
        }

    # ------------------------------------------------------------------
    # Group 4: GRH62b Non-Principal Control L(s, chi4) & #11b Bound
    # ------------------------------------------------------------------
    l_pts = {
        "s_075": 0.75 + 0j,
        "s_075_plus_2i": 0.75 + 2.0j,
        "s_075_plus_6.0209489i": 0.75 + 6.0209489j,
        "s_1.5_plus_2i": 1.5 + 2.0j,
    }
    g4_lchi4 = {}
    for label, s_val in l_pts.items():
        l_s = L_chi4_complex(s_val)
        filt = 1.0 + 0j
        idx = 0
        trace = []
        for B in [10, 100, 1000, 10_000, 100_000, 200_000]:
            while idx < len(primes) and primes[idx] <= B:
                p = primes[idx]
                c = chi4(p)
                if c != 0:
                    filt *= (1.0 - c * (p ** (-s_val)))
                idx += 1
            tail = filt * l_s
            trace.append({"B": B, "dist_to_1": abs(tail - 1.0), "tail_re": tail.real, "tail_im": tail.imag})
        assert trace[-1]["dist_to_1"] < trace[1]["dist_to_1"]
        assert trace[-1]["dist_to_1"] < 0.05
        g4_lchi4[label] = trace

    # #11b Quantitative tail bound on sigma > 1 for BOTH zeta and L(s, chi4)
    bound_checks = 0
    max_ratio_11b = 0.0
    for sigma in [1.1, 1.5, 2.0, 3.0]:
        for t in [0.0, 2.0, 14.134725]:
            s_val = complex(sigma, t)
            z_s = zeta_complex(s_val)
            l_s = L_chi4_complex(s_val)
            fz = 1.0 + 0j
            fl = 1.0 + 0j
            idx = 0
            for B in [10, 100, 1000, 10_000]:
                while idx < len(primes) and primes[idx] <= B:
                    p = primes[idx]
                    pz = p ** (-s_val)
                    fz *= (1.0 - pz)
                    c = chi4(p)
                    if c != 0:
                        fl *= (1.0 - c * pz)
                    idx += 1
                rhs = (B + 1) ** (-sigma) + ((B + 1) ** (1.0 - sigma)) / (sigma - 1.0)
                err_z = abs(fz * z_s - 1.0)
                err_l = abs(fl * l_s - 1.0)
                assert err_z <= rhs, f"zeta #11b failed: {err_z} > {rhs}"
                assert err_l <= rhs, f"L(chi4) #11b failed: {err_l} > {rhs}"
                max_ratio_11b = max(max_ratio_11b, err_z / rhs, err_l / rhs)
                bound_checks += 2

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    receipt = {
        "gate": "U0_Gate_G0_Euler_Tail_And_Variance",
        "all_checks_ok": True,
        "elapsed_ms": elapsed_ms,
        "group1_g267_fraction": {
            "checks": g1_checks,
            "m_30_120_720": str(m30),
            "m_210_5040": str(m210),
        },
        "euler_maclaurin_self_checks": {
            "max_err": max(err_z2, err_z4, err_zero1, err_L1, err_L2),
        },
        "group2_rh_guard_41_real_axis": {
            "zeta_075": z_075.real,
            "rows": g2_rows,
        },
        "group3_rh_guard_41_off_axis_rebound": g3_results,
        "group4_grh62b_chi4_and_11b": {
            "chi4_traces": g4_lchi4,
            "bound_11b_checks": bound_checks,
            "max_err_to_rhs_ratio": max_ratio_11b,
        },
    }
    out_path = pathlib.Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"Gate G0 Euler-Tail & Variance: all_checks_ok=True | g1_checks={g1_checks} | "
        f"g2_end_tail={g2_rows[-1]['zeta_tail_075']:.6f} | "
        f"g3_2i_min={g3_results['s_075_plus_2i']['min_dist_to_1']:.5f}@B={g3_results['s_075_plus_2i']['min_B']}->"
        f"{g3_results['s_075_plus_2i']['dist_at_200k']:.5f} | "
        f"g4_chi4_075_2i_200k={g4_lchi4['s_075_plus_2i'][-1]['dist_to_1']:.6f} | "
        f"11b_checks={bound_checks} | elapsed_ms={elapsed_ms}"
    )
    print(f"Receipt saved to: {out_path}")


if __name__ == "__main__":
    main()
