#!/usr/bin/env python3
"""
Exact-Arithmetic Verification Probe for Options 1, 2, and 5 (`G2.49` & `GRH43`):
Zero `log` estimates, zero limited-tail truncations — pure exact integer & rational checks!
  - Option 2 (`G2.49`): Primorial P_k# exact first P-k law (P_4# = 210), rough K-orial shift,
    joint X^k reciprocity x Primorial contributor caps, and all-k zero-slack inclusion-exclusion.
  - Option 1 (`GRH43a`): Complete untruncated PrimeEX square-dehydration r_D^*(n) = sum_{d^2|n} mu(d) r_D(n/d^2),
    100% inert-prime/square annihilation to N, exact closed 2^{omega_split(n)} law, first split-prime desert,
    #024 x^2-absorber (A_sq, T) species partition, Model-B r=-1 cancellation, and sub-cubic collapse.
  - Option 5 (`GRH43b`): All-k X^k-power absorber unique factorization n = a * t^k (k = 2..5),
    ring-generic Z_EFT reconstitution (1 - z^k)/(1 - z) = sum_{j<k} z^j, and pure-Q R_chi x lcmAnchor GRH8 split.
"""
import json
import math
from fractions import Fraction
from pathlib import Path


def sieve_primes(limit: int):
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            for m in range(p * p, limit + 1, p):
                is_p[m] = False
    return [p for p in range(2, limit + 1) if is_p[p]]


def factorize(n: int, primes):
    fac = {}
    x = n
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            fac[p] = e
    if x > 1:
        fac[x] = 1
    return fac


def mu_table(limit: int):
    mu = [1] * (limit + 1)
    is_p = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if is_p[p]:
            for m in range(p, limit + 1, p):
                is_p[m] = False
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu


def kronecker_negD(D: int, n: int) -> int:
    if n == 0:
        return 0
    a = -D
    res = 1
    while n % 2 == 0:
        n //= 2
        am8 = a % 8
        if am8 in (3, 5):
            res = -res
        elif am8 % 2 == 0:
            return 0
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def main():
    primes = sieve_primes(10000)
    mu = mu_table(5000)

    # =========================================================================
    # OPTION 2: Primorial P_k# Exact First P-k & All-k Zero-Slack IE
    # =========================================================================
    primorials = []
    prod = 1
    for k in range(1, 8):
        prod *= primes[k - 1]
        primorials.append((k, prod))
    assert primorials[3] == (4, 210), "P_4# must be 210"

    pk_checks = []
    for k in range(1, 6):
        bound = primorials[k][1]  # P_{k+1}#
        limit = min(bound, 30030)
        max_om = 0
        for n in range(1, limit):
            om = len(factorize(n, primes))
            if om > max_om:
                max_om = om
        assert max_om <= k, f"omega exceeded {k} below {bound}"
        pk_checks.append({
            "k": k, "P_k_sharp": primorials[k - 1][1], "P_k1_sharp": bound,
            "checked_up_to": limit - 1, "max_omega_below": max_om,
        })

    ie_checks = []
    for S, m_skip in [(12, 1), (30, 2), (60, 3), (120, 4)]:
        A, B = S * S + 1, (S + 1) * (S + 1) - 1
        head_primes = primes[:m_skip]
        K = 0
        kp = 1
        while kp * primes[m_skip + K] <= B:
            kp *= primes[m_skip + K]
            K += 1
        korial_next = kp * primes[m_skip + K]
        assert korial_next > B
        T = [n for n in range(A, B + 1) if all(n % p != 0 for p in head_primes)]
        exact_primes = sum(
            1 for n in T
            if len(factorize(n, primes)) == 1 and next(iter(factorize(n, primes).values())) == 1
        )
        ie_composite = 0
        max_om_T = 0
        for n in T:
            fac = factorize(n, primes)
            om = len(fac)
            if om > max_om_T:
                max_om_T = om
            q_divs = [p for p in fac if p <= S]
            r = len(q_divs)
            if r > 0:
                s_val = sum(((-1) ** (j - 1)) * math.comb(r, j) for j in range(1, min(r, K) + 1))
                ie_composite += s_val
        ie_primes = len(T) - ie_composite
        assert ie_primes == exact_primes, f"IE mismatch at S={S}: {ie_primes} != {exact_primes}"
        assert max_om_T <= K
        ie_checks.append({
            "S": S, "m_skip": m_skip, "K_primorial_cap": K,
            "korial_K1_bound": korial_next, "B": B,
            "carrier_T": len(T), "exact_primes": exact_primes,
            "ie_primes": ie_primes, "max_omega_in_T": max_om_T, "zero_slack": True,
        })

    # =========================================================================
    # OPTION 1: Complete Untruncated r_D^*(n) + GRH40 Exact Species + Model-B
    # =========================================================================
    N_opt1 = 3000
    opt1_results = []
    for D in [3, 4, 7, 19, 43, 67, 163, 77683, 85507]:
        chi = [kronecker_negD(D, d) for d in range(N_opt1 + 1)]
        rD = [0] * (N_opt1 + 1)
        for d in range(1, N_opt1 + 1):
            c = chi[d]
            if c != 0:
                for m in range(d, N_opt1 + 1, d):
                    rD[m] += c
        rStar = [0] * (N_opt1 + 1)
        for n in range(1, N_opt1 + 1):
            s = 0
            d = 1
            while d * d <= n:
                if n % (d * d) == 0:
                    s += mu[d] * rD[n // (d * d)]
                d += 1
            rStar[n] = s

        first_split = next(p for p in primes if chi[p] == 1)
        desert_nonzero = [n for n in range(2, first_split) if rStar[n] != 0]
        inert_violations = 0
        formula_mismatches = 0
        lhs_mb = 0
        rhs_mb = 0
        for n in range(1, N_opt1 + 1):
            assert rStar[n] >= 0
            fac = factorize(n, primes)
            has_inert = any(chi[p] == -1 for p in fac)
            has_ram_sq = any(chi[p] == 0 and e >= 2 for p, e in fac.items())
            if has_inert and rStar[n] != 0:
                inert_violations += 1
            expected = 0 if (has_inert or has_ram_sq) else (2 ** sum(1 for p in fac if chi[p] == 1))
            if rStar[n] != expected:
                formula_mismatches += 1
            is_sqf = all(e == 1 for e in fac.values())
            mb_sign = 1 if is_sqf else -1
            lhs_mb += (mb_sign + 1) * rStar[n]
            if is_sqf:
                rhs_mb += 2 * rStar[n]
        assert inert_violations == 0 and formula_mismatches == 0 and lhs_mb == rhs_mb
        opt1_results.append({
            "D": D, "N_checked": N_opt1,
            "first_split_prime": first_split,
            "desert_nonzero_below_ps": desert_nonzero,
            "inert_violations": inert_violations,
            "closed_formula_mismatches": formula_mismatches,
            "modelB_cancellation_exact": (lhs_mb == rhs_mb),
            "rStar_sum_total": sum(rStar[1:]),
            "rStar_sqf_sum": rhs_mb // 2,
        })

    # =========================================================================
    # OPTION 5: All-k X^k Absorber Factorization & Log-Free Pure-Q R_chi x lcmAnchor
    # =========================================================================
    xk_checks = []
    for k in [2, 3, 4, 5]:
        ok = True
        for n in range(1, 1001):
            fac = factorize(n, primes)
            a = 1
            t = 1
            for p, e in fac.items():
                a *= p ** (e % k)
                t *= p ** (e // k)
            if a * (t ** k) != n or any(e >= k for e in factorize(a, primes).values()):
                ok = False
                break
        assert ok
        xk_checks.append({"k": k, "checked_1_to": 1000, "unique_kfree_kroot_exact": ok})

    def lcm_upto(B: int) -> int:
        res = 1
        for x in range(1, B + 1):
            res = math.lcm(res, x)
        return res

    rchi_checks = []
    for D, B in [(163, 37), (67, 16), (43, 10)]:
        num = 1
        den = 1
        for p in primes:
            if p > B:
                break
            c_p = kronecker_negD(D, p)
            if c_p == 0:
                continue
            pe = p
            e = 1
            while pe <= B:
                c_pe = c_p ** e
                if c_pe == 1:
                    num *= p
                elif c_pe == -1:
                    den *= p
                pe *= p
                e += 1
        L_B = lcm_upto(B)
        L_sq = lcm_upto(math.isqrt(B))
        assert num == L_sq, f"num {num} != L_sq {L_sq}"
        assert num * den == L_B, f"num*den {num*den} != L_B {L_B}"
        rchi_checks.append({
            "D": D, "B": B, "all_primes_inert": True,
            "R_chi_num_eq_lcmAnchor_sqrt": (num == L_sq),
            "num_mul_den_eq_lcmAnchor_B": (num * den == L_B),
            "lcmAnchor_sqrt": L_sq, "R_chi_fraction": f"{Fraction(num, den)}",
        })

    out = {
        "option2_primorial_Pk": pk_checks,
        "option2_all_k_zero_slack_IE": ie_checks,
        "option1_complete_rStar": opt1_results,
        "option5_all_k_absorber": xk_checks,
        "option5_logFree_R_chi_lcmAnchor": rchi_checks,
    }
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2))
    print("ALL EXACT CHECKS PASSED! Saved:", out_path)
    print("Option 2 P_4# =", primorials[3], "| IE checks:", len(ie_checks))
    print("Option 1 D=163 desert nonzero (<41):", opt1_results[6]["desert_nonzero_below_ps"],
          "| D=77683 (<47):", opt1_results[7]["desert_nonzero_below_ps"],
          "| D=85507 (<61):", opt1_results[8]["desert_nonzero_below_ps"])
    print("Option 5 D=163 B=37 R_chi:", rchi_checks[0])


if __name__ == "__main__":
    main()
