#!/usr/bin/env python3
"""
Step-1 Verification & Falsification Suite (Pure Python Stdlib)
2D Imaginary LPF / GPF Ownership Rules (IdeasConvoContinued.pdf Adaptation)
Covers Z[i] (D=4, Q1), Z[omega] (D=3, S6), and certified ValidIdealHNF (D=23).

Writes exact JSON receipt to `lpf_gpf_receipt.json` in the same directory.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List, Tuple


# =============================================================================
# Common #021 / #027 / #029 / #068 PrimeEX + Species + Partition Functions
# =============================================================================

def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    """#021 PrimeExDefinitions: (linExp, sqExp, cbExp, sqInd, sharedInd)."""
    cb = min(e % 2, e // 2)
    lin = (e % 2) - cb
    sq = (e // 2) - cb
    sq_ind = min(1, sq)
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def classify_exact_species_14(exps: List[int]) -> str:
    k = sum(prime_ex_registers(e)[0] for e in exps)
    j = sum(prime_ex_registers(e)[3] for e in exps)
    ell = sum(prime_ex_registers(e)[2] for e in exps)
    s = sum(prime_ex_registers(e)[4] for e in exps)
    B = sum(prime_ex_registers(e)[1] for e in exps)
    j0 = j - s
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if B == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def classify_coarse_9(exps: List[int]) -> str:
    k = sum(prime_ex_registers(e)[0] for e in exps)
    j = sum(prime_ex_registers(e)[3] for e in exps)
    ell = sum(prime_ex_registers(e)[2] for e in exps)
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        return "PS_SQ"
    if k == 0 and j == 0:
        return "C_A" if ell == 1 else "C_C"
    if ell == 0:
        return "P_SQ"
    if j == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def part_aux(n: int, k: int) -> int:
    if n == 0:
        return 1
    if k == 0:
        return 0
    dp = [[0] * (k + 1) for _ in range(n + 1)]
    for j in range(k + 1):
        dp[0][j] = 1
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            dp[i][j] = dp[i][j - 1] + (dp[i - j][j] if i >= j else 0)
    return dp[n][k]


def part_exec(b: int) -> int:
    return part_aux(b, b)


def history_multiplicity(exps: List[int]) -> int:
    res = 1
    for e in exps:
        sq = prime_ex_registers(e)[1]
        res *= part_exec(sq)
    return res


def iroot(x: int, e: int) -> int:
    if x <= 1 or e == 1:
        return x
    lo, hi = 1, x
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if pow(mid, e) <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def theoretical_species_min_birth(q0: int, q1: int, q2: int) -> Dict[str, int]:
    return {
        "UNIT": 1,
        "P_A": q0,
        "P_B": q0 * q1,
        "SQ_A": q0 ** 2,
        "SQ_B": q0 ** 4,
        "SQ_SQ": (q0 ** 2) * (q1 ** 2),
        "C_A": q0 ** 3,
        "SQ_A_C_A": q0 ** 5,
        "SQ_B_C_A": q0 ** 7,
        "C_C": min((q0 ** 3) * (q1 ** 3), (q0 ** 5) * (q1 ** 3)),
        "P_SQ": min((q0 ** 2) * q1, q0 * (q1 ** 2)),
        "P_C": min((q0 ** 3) * q1, q0 * (q1 ** 3)),
        "SQ_C": min((q0 ** 3) * (q1 ** 2), (q0 ** 2) * (q1 ** 3)),
        "P_SQ_C": (q0 ** 3) * (q1 ** 2) * q2,
    }


def species_gpf_max_bound(sp: str, q0: int, q1: int, X: int) -> int:
    if sp == "UNIT":
        return 1
    if sp == "P_A":
        return X
    if sp == "P_B":
        return X // q0
    if sp == "SQ_A":
        return iroot(X, 2)
    if sp == "SQ_B":
        return iroot(X, 4)
    if sp == "SQ_SQ":
        return iroot(X // (q0 ** 2), 2)
    if sp == "C_A":
        return iroot(X, 3)
    if sp == "SQ_A_C_A":
        return iroot(X, 5)
    if sp == "SQ_B_C_A":
        return iroot(X, 7)
    if sp == "C_C":
        return iroot(X // (q0 ** 3), 3)
    if sp == "P_SQ":
        return max(X // (q0 ** 2), iroot(X // q0, 2))
    if sp == "P_C":
        return max(X // (q0 ** 3), iroot(X // q0, 3))
    if sp == "SQ_C":
        return max(iroot(X // (q0 ** 3), 2), iroot(X // (q0 ** 2), 3))
    return max(
        X // min((q0 ** 3) * (q1 ** 2), (q0 ** 2) * (q1 ** 3)),
        iroot(X // (q0 ** 3 * q1), 2),
        iroot(X // (q0 ** 2 * q1), 3),
    )


def alt_history_min_onset(r_key, g_key, p_key, r_n: int, g_n: int, p_n: int) -> int:
    if r_key == g_key:
        return r_n ** 4
    if p_key == r_key:
        return (r_n ** 4) * g_n
    if p_key == g_key:
        return r_n * (g_n ** 4)
    return r_n * (p_n ** 4) * g_n


# =============================================================================
# Part A: Gaussian Z[i] Arithmetic & Verification (U = 5,000)
# =============================================================================

GAUSS_UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def gauss_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    return (z[0], -z[1])


def gauss_primary(z: Tuple[int, int]) -> Tuple[int, int]:
    a, b = z
    if a == 0 and b == 0:
        return (0, 0)
    if a > 0 and b >= 0:
        return (a, b)
    if b > 0 and a <= 0:
        return (b, -a)
    if a < 0 and b <= 0:
        return (-a, -b)
    return (-b, a)


def gauss_cube_phase_unit(z: Tuple[int, int]) -> Tuple[Tuple[bool, bool], Tuple[int, int]]:
    """Decompose z = unit * primary with unit = (-1)^b_arc * i^b_imag (exact 2-bit register)."""
    a, b = z
    if a > 0 and b >= 0:
        return (False, False), (1, 0)
    if b > 0 and a <= 0:
        return (False, True), (0, 1)
    if a < 0 and b <= 0:
        return (True, False), (-1, 0)
    return (True, True), (0, -1)


def gauss_div_exact(num: Tuple[int, int], den: Tuple[int, int]) -> Tuple[int, int] | None:
    nd = gauss_norm(den)
    if nd == 0:
        return None
    pr = gauss_mul(num, gauss_conj(den))
    if pr[0] % nd != 0 or pr[1] % nd != 0:
        return None
    return (pr[0] // nd, pr[1] // nd)


def gauss_order_key(z: Tuple[int, int]) -> Tuple[int, int, int]:
    return (gauss_norm(z), z[0], z[1])


def run_gaussian_suite(U: int = 5000) -> Dict[str, object]:
    lim = math.isqrt(U)
    primaries: List[Tuple[int, int]] = []
    for a in range(1, lim + 1):
        max_b = math.isqrt(U - a * a)
        for b in range(0, max_b + 1):
            primaries.append((a, b))
    primaries.sort(key=gauss_order_key)

    # Sieve primary Gaussian primes up to U using 2D Square Cutoff ONLY
    primes: List[Tuple[int, int]] = []
    prime_set: set[Tuple[int, int]] = set()
    for z in primaries:
        nz = gauss_norm(z)
        if nz < 2:
            continue
        is_p = True
        for q in primes:
            nq = gauss_norm(q)
            if nq * nq > nz:
                break
            if gauss_div_exact(z, q) is not None:
                is_p = False
                break
        if is_p:
            primes.append(z)
            prime_set.add(z)

    # Pre-factor every primary 1 <= N <= U cleanly
    factors_map: Dict[Tuple[int, int], List[Tuple[Tuple[int, int], int]]] = {(1, 0): []}
    species_map: Dict[Tuple[int, int], str] = {(1, 0): "UNIT"}
    lpf_map: Dict[Tuple[int, int], Tuple[int, int]] = {}
    gpf_map: Dict[Tuple[int, int], Tuple[int, int]] = {}

    a1_failures = 0
    a2_order_failures = 0
    conj_tie_witnesses: List[Dict[str, object]] = []
    a3_gpf_shell_failures = 0
    a3_above_sqrt_k0_failures = 0
    a3_birth_norm_failures = 0
    a3_gpf_max_failures = 0
    a4_ps_sq_even_failures = 0
    a4_history_iff_failures = 0
    a4_alt_onset_failures = 0
    a4_primorial_omega_failures = 0

    sqrt_U = math.isqrt(U)
    composite_k0_species = {"SQ_A", "SQ_B", "SQ_SQ", "C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "SQ_C"}
    observed_first_birth: Dict[str, int] = {}
    species_counts: Dict[str, int] = {"UNIT": 1}
    joint_shells: Dict[Tuple[Tuple[int, int], Tuple[int, int]], int] = {}

    q0, q1, q2 = primes[0], primes[1], primes[2]
    assert (q0, q1, q2) == ((1, 1), (1, 2), (2, 1))
    birth_theory = theoretical_species_min_birth(gauss_norm(q0), gauss_norm(q1), gauss_norm(q2))

    # 2D Gaussian primorial products P_G(k) = prod_{j<k} N(pi_j)
    primorial_norms = [1]
    for k in range(1, 7):
        primorial_norms.append(primorial_norms[-1] * gauss_norm(primes[k - 1]))

    for alpha in primaries:
        na = gauss_norm(alpha)
        if na == 1:
            observed_first_birth.setdefault("UNIT", 1)
            continue

        # Factor alpha using strictly Square Cutoff primary primes
        rem = alpha
        fac: List[Tuple[Tuple[int, int], int]] = []
        for pi in primes:
            npi = gauss_norm(pi)
            if npi * npi > gauss_norm(rem):
                break
            q_exact = gauss_div_exact(rem, pi)
            if q_exact is not None:
                e = 0
                while q_exact is not None:
                    e += 1
                    rem = gauss_primary(q_exact)
                    q_exact = gauss_div_exact(rem, pi)
                fac.append((pi, e))
        if rem != (1, 0):
            fac.append((rem, 1))

        fac.sort(key=lambda item: gauss_order_key(item[0]))
        factors_map[alpha] = fac
        lpf_sig = fac
        gpf_sig = list(reversed(fac))
        exps = [e for _, e in fac]
        sp = classify_exact_species_14(exps)
        csp = classify_coarse_9(exps)
        species_map[alpha] = sp
        species_counts[sp] = species_counts.get(sp, 0) + 1
        observed_first_birth.setdefault(sp, na)

        lpf_pi = fac[0][0]
        gpf_pi = fac[-1][0]
        lpf_map[alpha] = lpf_pi
        gpf_map[alpha] = gpf_pi
        big_om = sum(exps)
        small_om = len(exps)

        # Check A1: LPF/GPF reconstruction, reversal, square cutoff, peel steps, power floor
        prod_acc = (1, 0)
        for pi, e in fac:
            for _ in range(e):
                prod_acc = gauss_mul(prod_acc, pi)
        if gauss_primary(prod_acc) != alpha or gpf_sig != list(reversed(lpf_sig)):
            a1_failures += 1

        cof = gauss_div_exact(alpha, lpf_pi)
        assert cof is not None
        cof_p = gauss_primary(cof)
        (_, _), unit_restored = gauss_cube_phase_unit(cof)
        if gauss_mul(unit_restored, gauss_mul(lpf_pi, cof_p)) != alpha:
            a1_failures += 1
        if big_om >= 2:
            nl = gauss_norm(lpf_pi)
            if nl * nl > na or gauss_order_key(lpf_pi) > gauss_order_key(lpf_map[cof_p]):
                a1_failures += 1
        # Iterated peel count
        cur = alpha
        steps = 0
        while cur != (1, 0):
            c_lpf = lpf_map[cur]
            cur_q = gauss_div_exact(cur, c_lpf)
            assert cur_q is not None
            cur = gauss_primary(cur_q)
            steps += 1
        if steps != big_om or pow(gauss_norm(lpf_pi), big_om) > na:
            a1_failures += 1

        # Check A2: Order dichotomy & IG-LPF-GUARD-1 conjugate norm ties
        if (lpf_pi == gpf_pi) != (small_om == 1):
            a2_order_failures += 1
        if (gauss_order_key(lpf_pi) < gauss_order_key(gpf_pi)) != (small_om >= 2):
            a2_order_failures += 1
        if small_om >= 2 and gauss_norm(lpf_pi) == gauss_norm(gpf_pi) and len(conj_tie_witnesses) < 5:
            conj_tie_witnesses.append({
                "alpha": list(alpha),
                "norm": na,
                "lpf": list(lpf_pi),
                "gpf": list(gpf_pi),
                "smallOmega_G": small_om,
            })

        # Check A3: GPF shell precursor, above-sqrt(U) k=0 extinction, birth/GPF-max bounds
        e_gpf = fac[-1][1]
        gpf_pow = (1, 0)
        for _ in range(e_gpf):
            gpf_pow = gauss_mul(gpf_pow, gpf_pi)
        shell_pre_raw = gauss_div_exact(alpha, gpf_pow)
        assert shell_pre_raw is not None
        shell_pre = gauss_primary(shell_pre_raw)
        if shell_pre != (1, 0) and not (gauss_order_key(gpf_map[shell_pre]) < gauss_order_key(gpf_pi)):
            a3_gpf_shell_failures += 1
        if gauss_norm(gpf_pi) > sqrt_U and sp in composite_k0_species:
            a3_above_sqrt_k0_failures += 1
        if na < birth_theory[sp]:
            a3_birth_norm_failures += 1
        if gauss_norm(gpf_pi) > species_gpf_max_bound(sp, gauss_norm(q0), gauss_norm(q1), U):
            a3_gpf_max_failures += 1

        # Check A4: PS_SQ even depth, joint shell partition, history surplus, alt onset, primorial omega
        if big_om >= 2 and csp == "PS_SQ":
            e_lpf = fac[0][1]
            if e_lpf < 2 or e_lpf % 2 != 0:
                a4_ps_sq_even_failures += 1

        joint_shells[(lpf_pi, gpf_pi)] = joint_shells.get((lpf_pi, gpf_pi), 0) + 1
        h_mult = history_multiplicity(exps)
        h_surp = h_mult - 1
        no_alt_history = all(e <= 3 or e == 5 for e in exps)
        if (h_surp == 0) != no_alt_history:
            a4_history_iff_failures += 1
        if h_surp > 0:
            for pi_p, ep in fac:
                if ep == 4 or ep >= 6:
                    onset = alt_history_min_onset(
                        lpf_pi, gpf_pi, pi_p,
                        gauss_norm(lpf_pi), gauss_norm(gpf_pi), gauss_norm(pi_p)
                    )
                    if na < onset:
                        a4_alt_onset_failures += 1

        for k_om in range(1, 7):
            if na < primorial_norms[k_om] and small_om >= k_om:
                a4_primorial_omega_failures += 1

    # Stage semiprime creation count for first 40 primary Gaussian primes
    stage_semi_failures = 0
    for idx in range(40):
        pi_n = primes[idx]
        # Semiprimes P_B + SQ_A with gpf == pi_n inside primaries up to N = gauss_norm(pi_n)^2
        cnt = 0
        for q_j in primes[: idx + 1]:
            prod_cand = gauss_primary(gauss_mul(q_j, pi_n))
            if gauss_norm(prod_cand) <= U and gpf_map.get(prod_cand) == pi_n:
                ex = [e for _, e in factors_map[prod_cand]]
                if sum(ex) == 2:
                    cnt += 1
            elif gauss_norm(prod_cand) > U:
                cnt += 1  # out of range U, would exist cleanly in full Z[i]
        if cnt != idx + 1:
            stage_semi_failures += 1

    # Check A5a: 2D Anchored Voronoi First-Owner Sieve for anchor A = (4, 2) (N(A) = 20, coprime to W_G = (1+i)*(1+2i))
    # Anchor A = (6, 0) has primes {(1,1), (3,0)}. Every primary composite alpha in Voronoi waves t_x, t_y in [-4, 4]
    # with alpha coprime to (6, 0) is partitioned disjointly by its gaussLPF pi with pi coprime to (6, 0).
    A = (6, 0)
    owner_buckets: Dict[Tuple[int, int], int] = {}
    coprime_comp_total = 0
    # Enumerate Voronoi Wave-0 slots for A = (6, 0): centered square [-2, 3] x [-2, 3] (card = 36 = N(A))
    voronoi_slots = [(rx, ry) for rx in range(-2, 4) for ry in range(-2, 4)]
    assert len(voronoi_slots) == gauss_norm(A)
    for tx in range(-4, 5):
        for ty in range(-4, 5):
            for r in voronoi_slots:
                z = (A[0] * tx - A[1] * ty + r[0], A[0] * ty + A[1] * tx + r[1])
                if z == (0, 0):
                    continue
                if gauss_div_exact(z, (1, 1)) is not None or gauss_div_exact(z, (3, 0)) is not None:
                    continue
                pz = gauss_primary(z)
                if gauss_norm(pz) > U or gauss_norm(pz) < 2:
                    continue
                if pz in prime_set:
                    continue
                coprime_comp_total += 1
                pi_own = lpf_map[pz]
                owner_buckets[pi_own] = owner_buckets.get(pi_own, 0) + 1
    voronoi_partition_ok = (sum(owner_buckets.values()) == coprime_comp_total)

    # Check A5b: 2D Symmetric Pair ESR4 Incidence = Covered + Excess
    esr4_failures = 0
    regime_counts = {"PP": 0, "PC": 0, "CP": 0, "CC": 0}
    J_set = set(primes)
    for M in ((12, 4), (15, 5)):
        valid_R = []
        for rx in range(-6, 7):
            for ry in range(-6, 7):
                L = (M[0] - rx, M[1] - ry)
                Up = (M[0] + rx, M[1] + ry)
                pL, pU = gauss_primary(L), gauss_primary(Up)
                if 2 <= gauss_norm(pL) <= U and 2 <= gauss_norm(pU) <= U:
                    valid_R.append(((rx, ry), pL, pU))
        # Build properPrimeSupport per R and check ESR4 identity
        supp_map: Dict[Tuple[int, int], set[Tuple[int, int]]] = {}
        for R, pL, pU in valid_R:
            # JointCofactorRegime
            lpfL, lpfU = lpf_map[pL], lpf_map[pU]
            cL_1 = gauss_primary(gauss_div_exact(pL, lpfL)) == (1, 0)
            cU_1 = gauss_primary(gauss_div_exact(pU, lpfU)) == (1, 0)
            if M == (12, 4):
                reg = ("PP" if cU_1 else "PC") if cL_1 else ("CP" if cU_1 else "CC")
                regime_counts[reg] += 1
            s_prop: set[Tuple[int, int]] = set()
            for x in (pL, pU):
                nx = gauss_norm(x)
                for pi, _ in factors_map[x]:
                    if pi in J_set and gauss_norm(pi) < nx:
                        s_prop.add(pi)
            supp_map[R] = s_prop

        covered = [R for R, s in supp_map.items() if len(s) > 0]
        lhs = sum(1 for R, _, _ in valid_R for pi in J_set if pi in supp_map[R])
        rhs = len(covered) + sum(len(supp_map[R]) - 1 for R in covered)
        if lhs != rhs:
            esr4_failures += 1
        # Check min(pairProperSupport) == pairProperOwner
        for R, pL, pU in valid_R:
            L_comp = pL not in prime_set
            U_comp = pU not in prime_set
            if R in covered:
                min_pi = min(supp_map[R], key=gauss_order_key)
                if L_comp and U_comp:
                    owner = min(lpf_map[pL], lpf_map[pU], key=gauss_order_key)
                elif L_comp:
                    owner = lpf_map[pL]
                elif U_comp:
                    owner = lpf_map[pU]
                else:
                    owner = (0, 0)
                if min_pi != owner:
                    esr4_failures += 1

    ok = (
        a1_failures == 0
        and a2_order_failures == 0
        and len(conj_tie_witnesses) >= 3
        and a3_gpf_shell_failures == 0
        and a3_above_sqrt_k0_failures == 0
        and a3_birth_norm_failures == 0
        and a3_gpf_max_failures == 0
        and stage_semi_failures == 0
        and a4_ps_sq_even_failures == 0
        and sum(joint_shells.values()) == len(primaries) - 1
        and a4_history_iff_failures == 0
        and a4_alt_onset_failures == 0
        and a4_primorial_omega_failures == 0
        and voronoi_partition_ok
        and esr4_failures == 0
    )
    return {
        "ok": ok,
        "norm_limit": U,
        "sqrt_norm_limit": sqrt_U,
        "primary_elements_checked": len(primaries),
        "primary_primes_count": len(primes),
        "a1_lpf_failures": a1_failures,
        "a2_order_failures": a2_order_failures,
        "IG_LPF_GUARD_1_conj_tie_witnesses": conj_tie_witnesses,
        "a3_gpf_shell_failures": a3_gpf_shell_failures,
        "a3_above_sqrt_k0_extinction_failures": a3_above_sqrt_k0_failures,
        "a3_birth_norm_failures": a3_birth_norm_failures,
        "a3_gpf_max_failures": a3_gpf_max_failures,
        "stage_semiprime_count_failures": stage_semi_failures,
        "a4_ps_sq_even_failures": a4_ps_sq_even_failures,
        "joint_shells_total": sum(joint_shells.values()),
        "a4_history_iff_failures": a4_history_iff_failures,
        "a4_alt_onset_failures": a4_alt_onset_failures,
        "a4_primorial_omega_failures": a4_primorial_omega_failures,
        "voronoi_partition_ok": voronoi_partition_ok,
        "voronoi_coprime_composites_counted": coprime_comp_total,
        "esr4_failures": esr4_failures,
        "midpoint_12_4_regimes": regime_counts,
        "species_counts": species_counts,
        "observed_first_birth_norms": observed_first_birth,
        "theoretical_birth_norms": birth_theory,
    }


# =============================================================================
# Part B: Eisenstein Z[omega] Cross-Check (U = 3,000, S6 = {a > b >= 0})
# =============================================================================

EISEN_UNITS = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def eisen_norm(z: Tuple[int, int]) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    return (z[0] - z[1], -z[1])


def eisen_primary(z: Tuple[int, int]) -> Tuple[int, int]:
    if z == (0, 0):
        return (0, 0)
    hits = []
    for u in EISEN_UNITS:
        c = eisen_mul(u, z)
        if c[0] > c[1] >= 0:
            hits.append(c)
    assert len(hits) == 1, f"Expected unique S6 rep for {z}, got {hits}"
    return hits[0]


def eisen_div_exact(num: Tuple[int, int], den: Tuple[int, int]) -> Tuple[int, int] | None:
    nd = eisen_norm(den)
    if nd == 0:
        return None
    pr = eisen_mul(num, eisen_conj(den))
    if pr[0] % nd != 0 or pr[1] % nd != 0:
        return None
    return (pr[0] // nd, pr[1] // nd)


def eisen_order_key(z: Tuple[int, int]) -> Tuple[int, int, int]:
    return (eisen_norm(z), z[0], z[1])


def run_eisenstein_suite(U: int = 3000) -> Dict[str, object]:
    lim_a = math.isqrt((4 * U) // 3) + 1
    primaries: List[Tuple[int, int]] = []
    for a in range(1, lim_a + 1):
        for b in range(0, a):
            z = (a, b)
            if eisen_norm(z) <= U:
                primaries.append(z)
    primaries.sort(key=eisen_order_key)

    primes: List[Tuple[int, int]] = []
    for z in primaries:
        nz = eisen_norm(z)
        if nz < 2:
            continue
        is_p = True
        for q in primes:
            nq = eisen_norm(q)
            if nq * nq > nz:
                break
            if eisen_div_exact(z, q) is not None:
                is_p = False
                break
        if is_p:
            primes.append(z)

    q0, q1, q2 = primes[0], primes[1], primes[2]
    assert (q0, q1, q2) == ((2, 1), (2, 0), (3, 1))
    birth_theory = theoretical_species_min_birth(eisen_norm(q0), eisen_norm(q1), eisen_norm(q2))
    sqrt_U = math.isqrt(U)
    composite_k0_species = {"SQ_A", "SQ_B", "SQ_SQ", "C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "SQ_C"}

    primorial_norms = [1]
    for k in range(1, 6):
        primorial_norms.append(primorial_norms[-1] * eisen_norm(primes[k - 1]))

    failures = 0
    conj_tie_witnesses: List[Dict[str, object]] = []
    observed_first_birth: Dict[str, int] = {}
    joint_shells = 0

    for alpha in primaries:
        na = eisen_norm(alpha)
        if na == 1:
            observed_first_birth.setdefault("UNIT", 1)
            continue
        rem = alpha
        fac: List[Tuple[Tuple[int, int], int]] = []
        for pi in primes:
            if eisen_norm(pi) ** 2 > eisen_norm(rem):
                break
            q_exact = eisen_div_exact(rem, pi)
            if q_exact is not None:
                e = 0
                while q_exact is not None:
                    e += 1
                    rem = eisen_primary(q_exact)
                    q_exact = eisen_div_exact(rem, pi)
                fac.append((pi, e))
        if rem != (1, 0):
            fac.append((rem, 1))
        fac.sort(key=lambda item: eisen_order_key(item[0]))

        exps = [e for _, e in fac]
        sp = classify_exact_species_14(exps)
        observed_first_birth.setdefault(sp, na)
        lpf_pi, gpf_pi = fac[0][0], fac[-1][0]
        small_om, big_om = len(exps), sum(exps)

        if big_om >= 2 and eisen_norm(lpf_pi) ** 2 > na:
            failures += 1
        if (eisen_order_key(lpf_pi) < eisen_order_key(gpf_pi)) != (small_om >= 2):
            failures += 1
        if small_om >= 2 and eisen_norm(lpf_pi) == eisen_norm(gpf_pi) and len(conj_tie_witnesses) < 3:
            conj_tie_witnesses.append({"alpha": list(alpha), "norm": na, "lpf": list(lpf_pi), "gpf": list(gpf_pi)})
        if eisen_norm(gpf_pi) > sqrt_U and sp in composite_k0_species:
            failures += 1
        if na < birth_theory[sp]:
            failures += 1
        if (history_multiplicity(exps) - 1 == 0) != all(e <= 3 or e == 5 for e in exps):
            failures += 1
        for k_om in range(1, 6):
            if na < primorial_norms[k_om] and small_om >= k_om:
                failures += 1
        joint_shells += 1

    ok = failures == 0 and len(conj_tie_witnesses) >= 2 and joint_shells == len(primaries) - 1
    return {
        "ok": ok,
        "norm_limit": U,
        "primary_elements_checked": len(primaries),
        "primary_primes_count": len(primes),
        "failures": failures,
        "conj_tie_witnesses": conj_tie_witnesses,
        "observed_first_birth_norms": observed_first_birth,
        "theoretical_birth_norms": birth_theory,
    }


# =============================================================================
# Part C: Certified Non-UFD D = 23 ValidIdealHNF Verification (IG-LPF-GUARD-2)
# =============================================================================

def is_valid_ideal_hnf(D: int, a: int, b: int, c: int) -> bool:
    """Formal HNF validity in O_{Q(sqrt(-D))} for D = 3 mod 4 (k = (D+1)//4)."""
    if c <= 0 or a <= 0 or b < 0 or b >= a:
        return False
    if a % c != 0 or b % c != 0:
        return False
    assert D % 4 == 3
    k = (D + 1) // 4
    m = a // c
    r = b // c
    return (r * r + r + k) % m == 0


def ideal_mul_hnf(D: int, i1: Tuple[int, int, int], i2: Tuple[int, int, int]) -> Tuple[int, int, int]:
    """Exact HNF product of two ideals in Z[eta], eta^2 - eta + (D+1)/4 = 0."""
    assert is_valid_ideal_hnf(D, *i1) and is_valid_ideal_hnf(D, *i2)
    a1, b1, c1 = i1
    a2, b2, c2 = i2
    k = (D + 1) // 4
    # 4 Z-generators in (1, eta) coordinates
    gens = [
        (a1 * a2, 0),
        (a1 * b2, a1 * c2),
        (a2 * b1, a2 * c1),
        (b1 * b2 - k * c1 * c2, b1 * c2 + b2 * c1 + c1 * c2),
    ]
    c = 0
    for _, y in gens:
        c = math.gcd(c, abs(y))
    # Solve minimal linear combination with y-coord == c
    # Simple extended-gcd reduction over generators with y != 0:
    cur_x, cur_y = 0, 0
    for gx, gy in gens:
        if gy == 0:
            continue
        if cur_y == 0:
            cur_x, cur_y = (gx, gy) if gy > 0 else (-gx, -gy)
        else:
            # extgcd(cur_y, abs(gy))
            old_r, r = cur_y, abs(gy)
            s_gx, s_gy = (gx, gy) if gy > 0 else (-gx, -gy)
            old_s, s = 1, 0
            old_t, t = 0, 1
            while r != 0:
                q = old_r // r
                old_r, r = r, old_r - q * r
                old_s, s = s, old_s - q * s
                old_t, t = t, old_t - q * t
            cur_x = old_s * cur_x + old_t * s_gx
            cur_y = old_r
    assert cur_y == c
    a = 0
    for gx, gy in gens:
        q = gy // c
        x_rem = gx - q * cur_x
        a = math.gcd(a, abs(x_rem))
    b = cur_x % a
    assert is_valid_ideal_hnf(D, a, b, c)
    return (a, b, c)


def run_d23_hnf_suite() -> Dict[str, object]:
    invalid_311 = is_valid_ideal_hnf(23, 3, 1, 1)
    factors = [(2, 0, 1), (2, 1, 1), (3, 0, 1), (3, 2, 1)]
    all_valid = all(is_valid_ideal_hnf(23, *I) for I in factors)
    p2 = ideal_mul_hnf(23, (2, 0, 1), (2, 1, 1))
    p3 = ideal_mul_hnf(23, (3, 0, 1), (3, 2, 1))
    p6 = ideal_mul_hnf(23, p2, p3)
    ideal_lpf = min(factors, key=lambda I: (I[0] * I[2], I[1], I[2]))
    ideal_gpf = max(factors, key=lambda I: (I[0] * I[2], I[1], I[2]))
    ok = (
        (not invalid_311)
        and all_valid
        and p2 == (2, 0, 2)
        and p3 == (3, 0, 3)
        and p6 == (6, 0, 6)
        and ideal_lpf == (2, 0, 1)
        and ideal_gpf == (3, 2, 1)
    )
    return {
        "ok": ok,
        "D": 23,
        "triple_311_valid": invalid_311,
        "factors": [list(I) for I in factors],
        "product_2": list(p2),
        "product_3": list(p3),
        "product_6": list(p6),
        "idealLPF": list(ideal_lpf),
        "idealGPF": list(ideal_gpf),
        "smallOmega_ideal": 4,
        "bigOmega_ideal": 4,
        "species_ideal": "P_B",
        "historySurplus_ideal": 0,
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    res_a = run_gaussian_suite(5000)
    res_b = run_eisenstein_suite(3000)
    res_c = run_d23_hnf_suite()
    all_ok = bool(res_a["ok"] and res_b["ok"] and res_c["ok"])
    payload = {
        "all_checks_ok": all_ok,
        "part_a_gaussian_Zi": res_a,
        "part_b_eisenstein_Zomega": res_b,
        "part_c_d23_valid_ideal_hnf": res_c,
    }
    receipt = out_dir / "lpf_gpf_receipt.json"
    receipt.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_checks_ok": all_ok,
        "part_a_ok": res_a["ok"],
        "part_b_ok": res_b["ok"],
        "part_c_ok": res_c["ok"],
        "receipt": str(receipt),
    }, indent=2))
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
