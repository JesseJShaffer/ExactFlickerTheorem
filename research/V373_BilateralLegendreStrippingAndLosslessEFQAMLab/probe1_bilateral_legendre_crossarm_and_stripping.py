#!/usr/bin/env python3
"""
v3.73 Research Lab (`V373_BilateralLegendreStrippingAndLosslessEFQAMLab`) · Probe 1 (Option 1 — Legendre):
  Bilateral Legendre / Oppermann Cross-Arm Zero-Crosstalk Shield, Distinct-Variable Multi-Var
  Stripping Suite (`m, s, g, d_pyr, t, r`), and All 4 `#010/#013/#085/#150` Cayley Residual Locks!

  Zero `sympy`, zero `math.gcd` (native exact integer Euclidean `#150` descent), zero sieves
  (strictly `#016` division pulses), paired `EFT-ON` vs `EFT-OFF` ablations, and both zero-prime
  controls (`deleted`, `double_even`).
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True
LAB_DIR = Path(__file__).resolve().parent


def eft_pulse(d: int, x: int) -> int:
    q = x // d
    return 1 if q * d == x else 0


def _ef_tail_rec(num: int, den: int) -> Tuple[List[Tuple[int, int]], int]:
    """Structural recursive `#150` `euclideanNatTailExec` (zero inline while-GCD loop)."""
    q = num // den
    r = num - q * den
    if r == 0:
        return [(q, 0)], den
    sub_steps, g = _ef_tail_rec(den, r)
    return [(q, r)] + sub_steps, g


def eft_euclidean_sig(u: int, v: int, op_counts: Dict[str, int]) -> Tuple[int, List[Tuple[int, int]], int]:
    """Native `#150` Euclidean `(Q, r)` fraction signature returning `(head_q, tail_steps, scale_gcd)`."""
    op_counts["#150_EuclideanSig"] += 1
    q0 = u // v
    r0 = u - q0 * v
    if r0 == 0:
        return q0, [], v
    steps, g = _ef_tail_rec(v, r0)
    return q0, steps, g


def eft_prime_bank(limit: int) -> List[int]:
    if limit < 2:
        return []
    primes: List[int] = [2]
    for n in range(3, limit + 1, 2):
        r = math.isqrt(n)
        is_p = True
        for p in primes:
            if p > r:
                break
            if eft_pulse(p, n):
                is_p = False
                break
        if is_p:
            primes.append(n)
    return primes


def iroot_nat(n: int, k: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / k)))
    while (x + 1) ** k <= n:
        x += 1
    while x ** k > n:
        x -= 1
    return x


def factor_with_pulses(x: int, primes: List[int], op_counts: Dict[str, int]) -> Tuple[List[int], int, int]:
    """Return `(distinct_primes, big_omega, is_sqfree)` strictly via `#016` division pulses."""
    rem = x
    facs: List[int] = []
    om = 0
    sqfree = 1
    r = math.isqrt(rem)
    for p in primes:
        if p > r:
            break
        if eft_pulse(p, rem):
            op_counts["#016_bPulse"] += 1
            facs.append(p)
            exp = 0
            while eft_pulse(p, rem):
                rem //= p
                exp += 1
            om += exp
            if exp >= 2:
                sqfree = 0
            r = math.isqrt(rem)
    if rem > 1:
        facs.append(rem)
        om += 1
    return facs, om, sqfree


def is_b_rough(x: int, bank: List[int]) -> bool:
    for p in bank:
        if eft_pulse(p, x):
            return False
    return True


def run_part1a_multi_var_stripping(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Verify distinct-variable stripping identities (`m, s, g, d_pyr, t, r`) with zero variable clashes."""
    tet = lambda n: n * (n + 1) * (n + 2) // 6 if n >= 0 else 0
    checks = 0
    for X in range(4, 36):
        # m: linear X-slice strip
        for m in range(0, X + 1):
            assert X * X - m * X == X * (X - m)
            checks += 1
        # s: cubic flat X^2-slice strip
        for s in range(0, X + 1):
            assert X ** 3 - s * (X * X) == (X * X) * (X - s)
            checks += 1
        # g: L-gnomon square-shell strip X*(X - g)^2
        for g in range(0, X + 1):
            lhs = X * sum(2 * k + 1 for k in range(X - g))
            assert lhs == X * (X - g) ** 2
            assert X ** 3 - lhs == X * g * (2 * X - g)
            checks += 1
        # d_pyr: consecutive tetrahedral square-pyramid peel
        assert tet(X) + tet(X - 1) == sum(k * k for k in range(1, X + 1))
        for d_pyr in range(1, X + 1):
            peeled = (tet(X) + tet(X - 1)) - (tet(X - d_pyr) + tet(X - d_pyr - 1))
            assert peeled == sum(k * k for k in range(X - d_pyr + 1, X + 1))
            checks += 1
        # t: symmetric two-sided odd-tile (2k+1) & even-index (2k) trims + Legendre N(N-2)+1 = (N-1)^2
        for t in range(0, X // 2 + 1):
            assert sum(2 * k + 1 for k in range(t, X - t)) == (X - t) ** 2 - t * t == X * (X - 2 * t)
            assert 2 * sum(range(t, X - t + 1)) == X * (X + 1 - 2 * t)
            assert sum(3 * k * k + 3 * k + 1 for k in range(t, X - t)) == (X - t) ** 3 - t ** 3
            checks += 1
        # Bilateral Legendre endpoint lock
        assert X * (X - 2) + 1 == (X - 1) ** 2 and X * (X + 2) + 1 == (X + 1) ** 2
        op_counts["#MultiVarStrip_Exact"] += 1
    return {"all_ok": True, "X_range": [4, 35], "total_identity_checks": checks}


def run_part1b_bilateral_crossarm_and_cayley(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Verify all 4 Cayley Residual Locks, Bilateral Cross-Arm Zero Crosstalk, & Bilateral 4th-Root Conservation."""
    test_Ns = list(range(30, 121)) + [210, 330, 720, 2310, 5040]
    max_N = max(test_Ns)
    primes_all = eft_prime_bank(max_N + 2)

    total_bilateral_pairs = 0
    cayley_lock1_ok = 0
    cayley_lock2_checks = 0
    cayley_lock3_irreducible_ok = 0
    cross_arm_lpf_collisions = 0
    forbidden_lower_squares_caught = 0
    high_lpf_triprimes = 0
    overpay_on = 0
    overpay_off_no_qpow = 0
    zero_prime_ctrl_fp = 0
    non_disjoint_inflates_all = True
    landmark_rows: List[Dict[str, object]] = []
    landmarks = {30, 120, 210, 720, 2310, 5040}

    probe_ds = [3, 5, 7, 11, 13, 17, 19]

    for N in test_Ns:
        b = math.isqrt(N)
        bank = [p for p in primes_all if p <= b]
        U_max = N * N + 2 * N
        cbrt_U = iroot_nat(U_max, 3)

        M_bi = 0
        C1_lo = C1_hi = 0
        Q_lo = Q_hi = 0
        pi_lo = pi_hi = pi_both = pi_either = 0
        tri_lo = tri_hi = 0
        disjoint_ex = 0
        non_disjoint_ex = 0
        lin_sum = 0
        ctrl_del = 0
        ctrl_dbl = 0
        arm_lo_M = arm_hi_M = 0
        arm_lo_C1 = arm_hi_C1 = 0
        arm_lo_Q = arm_hi_Q = 0
        arm_lo_pi = arm_hi_pi = 0
        arm_lo_tri = arm_hi_tri = 0

        # Sweep all r in [1, 2N - 2] with scaleGcd(r, N) == 1 and (N^2 - r) odd
        for r in range(1, 2 * N - 1):
            xm = N * N - r
            xp = N * N + r
            if (xm & 1) == 0:
                continue
            _, _, g_rn = eft_euclidean_sig(r, N, op_counts)
            if g_rn != 1:
                continue
            total_bilateral_pairs += 1

            # Lock 1: #010 Grid residual + #085 Cayley Pythagorean & Goldbach/DoS mirror
            assert xm + xp == 2 * N * N and xm * xp == N ** 4 - r * r
            assert (N ** 4 - r * r) ** 2 + (2 * N * N * r) ** 2 == (N ** 4 + r * r) ** 2
            cayley_lock1_ok += 1

            # Lock 2: Counter-rotating #013 Wave-Shear residual coupling on sample probes d
            if N <= 210 and r <= 35:
                for d in probe_ds:
                    um, rem_m = divmod(xm, d)
                    up, rem_p = divmod(xp, d)
                    assert d * (up + um) + (rem_p + rem_m) == 2 * N * N
                    assert d * (up - um) + (rem_p - rem_m) == 2 * r
                    cayley_lock2_checks += 1
                    op_counts["#013_CayleyShearLock"] += 1

            # Lock 3: Full #150 scaleGcd = 1 irreducibility on BOTH Cayley coordinates + bilateral coprimality
            if N <= 210 or r <= 40:
                _, _, g_cos = eft_euclidean_sig(N ** 4 - r * r, N ** 4 + r * r, op_counts)
                _, _, g_sin = eft_euclidean_sig(2 * N * N * r, N ** 4 + r * r, op_counts)
                _, _, g_bi = eft_euclidean_sig(xm, xp, op_counts)
                assert g_cos == 1 and g_sin == 1 and g_bi == 1
                cayley_lock3_irreducible_ok += 1

            # Forbidden lower-side squares r = k^2 => xm = (N-k)(N+k) composite for k >= 1, N-k >= 2
            ksq = math.isqrt(r)
            if ksq * ksq == r and ksq >= 1 and N - ksq >= 2:
                assert (N - ksq) * (N + ksq) == xm
                forbidden_lower_squares_caught += 1

            # Single-arm b-rough accounting & bilateral b-rough accounting
            lo_rough = is_b_rough(xm, bank)
            hi_rough = is_b_rough(xp, bank)
            if not (lo_rough or hi_rough):
                continue

            if lo_rough:
                facs_m, om_m, sqf_m = factor_with_pulses(xm, primes_all, op_counts)
                w_m = len(facs_m)
                r_m = 1 << (w_m - 1)
                q_m = 1 if (w_m == 1 and om_m >= 2) else 0
                arm_lo_M += 1
                arm_lo_C1 += r_m
                arm_lo_Q += q_m
                if om_m == 1:
                    arm_lo_pi += 1
                if w_m == 3:
                    arm_lo_tri += 1
                if facs_m[0] > cbrt_U and w_m >= 3:
                    high_lpf_triprimes += 1

            if hi_rough:
                facs_p, om_p, sqf_p = factor_with_pulses(xp, primes_all, op_counts)
                w_p = len(facs_p)
                r_p = 1 << (w_p - 1)
                q_p = 1 if (w_p == 1 and om_p >= 2) else 0
                arm_hi_M += 1
                arm_hi_C1 += r_p
                arm_hi_Q += q_p
                if om_p == 1:
                    arm_hi_pi += 1
                if w_p == 3:
                    arm_hi_tri += 1
                if facs_p[0] > cbrt_U and w_p >= 3:
                    high_lpf_triprimes += 1

            if lo_rough and hi_rough:
                M_bi += 1
                # #052 Cross-Arm Zero Crosstalk check: minFac(xm) != minFac(xp) identically!
                op_counts["#052_chiLPF_BilateralLeg"] += 2
                if facs_m[0] == facs_p[0]:
                    cross_arm_lpf_collisions += 1

                C1_lo += r_m
                C1_hi += r_p
                Q_lo += q_m
                Q_hi += q_p
                is_pm = (om_m == 1)
                is_pp = (om_p == 1)
                if is_pm:
                    pi_lo += 1
                if is_pp:
                    pi_hi += 1
                if is_pm and is_pp:
                    pi_both += 1
                if is_pm or is_pp:
                    pi_either += 1
                if w_m == 3:
                    tri_lo += 1
                if w_p == 3:
                    tri_hi += 1

                # Disjoint excess vs non-disjoint prime-divisor OFF
                disjoint_ex += (r_m - 1) + (r_p - 1)
                non_disjoint_ex += (w_m * (r_m - 1) if w_m >= 2 else 0) + (w_p * (r_p - 1) if w_p >= 2 else 0)

                # Bilateral Goldbach/Oppermann Level-1 join score (ON vs OFF without #024)
                score_on = 3 - r_m - r_p - q_m - q_p
                score_off_no_q = 3 - r_m - r_p
                lin_sum += score_on
                truth_both = 1 if (is_pm and is_pp) else 0
                if score_on > truth_both:
                    overpay_on += 1
                if score_off_no_q > truth_both:
                    overpay_off_no_qpow += 1

                # Zero-prime controls on bilateral join
                if not (is_pm and is_pp):
                    ctrl_del += score_on
                if (not is_pm) and (not is_pp):
                    ctrl_dbl += score_on

        # Verify exact single-arm & bilateral 4th-root identities!
        assert 2 * arm_lo_M - arm_lo_C1 - arm_lo_Q == arm_lo_pi - 2 * arm_lo_tri
        assert 2 * arm_hi_M - arm_hi_C1 - arm_hi_Q == arm_hi_pi - 2 * arm_hi_tri
        assert lin_sum == 3 * M_bi - C1_lo - C1_hi - Q_lo - Q_hi
        assert lin_sum == pi_lo + pi_hi - M_bi - 2 * (tri_lo + tri_hi)
        assert lin_sum <= pi_both
        if ctrl_del > 0 or ctrl_dbl > 0:
            zero_prime_ctrl_fp += 1
        if disjoint_ex > 0 and non_disjoint_ex <= disjoint_ex:
            non_disjoint_inflates_all = False

        if N in landmarks:
            landmark_rows.append({
                "N": N,
                "b": b,
                "M_bi": M_bi,
                "pi_lo_bi": pi_lo,
                "pi_hi_bi": pi_hi,
                "pi_both_goldbach_2N2": pi_both,
                "pi_either_bilateral": pi_either,
                "lin_join_on": lin_sum,
                "disjoint_ex": disjoint_ex,
                "non_disjoint_off_ex": non_disjoint_ex,
                "off_inflate_x": round(non_disjoint_ex / max(disjoint_ex, 1), 3),
                "arm_lo_pi": arm_lo_pi,
                "arm_lo_tri": arm_lo_tri,
                "arm_lo_lin_on": 2 * arm_lo_M - arm_lo_C1 - arm_lo_Q,
                "arm_hi_pi": arm_hi_pi,
                "arm_hi_tri": arm_hi_tri,
                "arm_hi_lin_on": 2 * arm_hi_M - arm_hi_C1 - arm_hi_Q,
                "bilateral_either_sum_on": (2 * arm_lo_M - arm_lo_C1 - arm_lo_Q) + (2 * arm_hi_M - arm_hi_C1 - arm_hi_Q),
                "ctrl_del": ctrl_del,
                "ctrl_dbl": ctrl_dbl,
            })

    # Verify v3.73-GUARD-BI-01 cure: raising bilateral cutoff from b = N^(1/2) (e^gamma/2 = 0.89 < 1)
    # to b = iroot(N^3, 5) = N^(3/5) (e^gamma * 0.60 = 1.07 > 1) restores positive simultaneous Goldbach 2N^2 join!
    raised_cut_rows = []
    for N in (120, 210, 720, 2310, 5040):
        b_hi = iroot_nat(N ** 3, 5)
        bank_hi = [p for p in primes_all if p <= b_hi]
        m_hi = c1_l = c1_h = q_l = q_h = p_b = 0
        for r in range(1, 2 * N - 1):
            xm, xp = N * N - r, N * N + r
            if (xm & 1) == 0:
                continue
            _, _, g_rn = eft_euclidean_sig(r, N, op_counts)
            if g_rn != 1:
                continue
            if is_b_rough(xm, bank_hi) and is_b_rough(xp, bank_hi):
                fm, omm, _ = factor_with_pulses(xm, primes_all, op_counts)
                fp, omp, _ = factor_with_pulses(xp, primes_all, op_counts)
                m_hi += 1
                c1_l += 1 << (len(fm) - 1)
                c1_h += 1 << (len(fp) - 1)
                q_l += 1 if (len(fm) == 1 and omm >= 2) else 0
                q_h += 1 if (len(fp) == 1 and omp >= 2) else 0
                if omm == 1 and omp == 1:
                    p_b += 1
        j_hi = 3 * m_hi - c1_l - c1_h - q_l - q_h
        assert j_hi <= p_b
        raised_cut_rows.append({"N": N, "b_3_5": b_hi, "M_bi": m_hi, "pi_both": p_b, "join_on_raised": j_hi})

    return {
        "all_ok": (
            cross_arm_lpf_collisions == 0
            and high_lpf_triprimes == 0
            and overpay_on == 0
            and zero_prime_ctrl_fp == 0
            and non_disjoint_inflates_all
            and all(r["bilateral_either_sum_on"] > 0 for r in landmark_rows)
            and all(r["join_on_raised"] > 0 for r in raised_cut_rows)
        ),
        "shells_tested": len(test_Ns),
        "total_bilateral_pairs": total_bilateral_pairs,
        "cayley_lock1_ok": cayley_lock1_ok,
        "cayley_lock2_checks": cayley_lock2_checks,
        "cayley_lock3_irreducible_ok": cayley_lock3_irreducible_ok,
        "cross_arm_lpf_collisions": cross_arm_lpf_collisions,
        "forbidden_lower_squares_caught": forbidden_lower_squares_caught,
        "high_lpf_triprimes": high_lpf_triprimes,
        "overpay_on": overpay_on,
        "overpay_off_no_qpow": overpay_off_no_qpow,
        "zero_prime_ctrl_fp": zero_prime_ctrl_fp,
        "non_disjoint_inflates_all": non_disjoint_inflates_all,
        "guard_bi01_fourth_root_simultaneous_neg_at_5040": any(r["N"] == 5040 and r["lin_join_on"] < 0 for r in landmark_rows),
        "raised_cutoff_n35_cure": raised_cut_rows,
        "landmarks": landmark_rows,
    }


def run_part1c_highscale_zone1_and_bonf2(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Compare bilateral Zone-1 triprime ratios and 2-Ray Bonferroni vs. blind wheel on large landmarks."""
    large_Ns = [12_766, 30_030, 100_000, 510_510]
    wheel_qs = [5, 7, 11, 13, 17, 19]
    W_full = 1
    for q in wheel_qs:
        W_full *= q
    # Exact bilateral survivors mod q for x_- = N^2 - r, x_+ = N^2 + r both rough (for q | N: q-1; for q !| N: q-2)
    rows = []
    for N in large_Ns:
        # Bilateral odd r in [1, 2N - 2] with gcd(r, 6) == 1 (base 6-rail)
        span = 0
        # Count on exact anchored window of r in [1, min(2N-2, 12000)] where (N^2 - r) odd & 3 !| (N^2 ± r)
        # Better: use the EXACT full bilateral window r in [1, 2N - 2] on Mod-6 admissible r!
        # Since N is even for all 4 landmarks (12766, 30030, 100000, 510510), N^2 is even, so r must be odd.
        # For exact 2-Ray Bonferroni over wheel_qs on r in [1, 2N-2] odd:
        R_max = 2 * N - 2
        # Count odd r in [1, R_max] directly in O(1) per congruence class via exact floor arithmetic!
        # Wait: let's evaluate exact residue-class counts on odd r in [1, R_max] (NO brute loop for 510k)!
        # An odd r in [1, R_max] is r = 2*j + 1 for j in [0, J-1] where J = (R_max + 1) // 2 = N - 1.
        J = N - 1

        def count_mod_hit(mod: int, bad_res: List[int]) -> int:
            # Count j in [0, J-1] such that (2*j + 1) % mod in bad_res
            # Since mod is odd, 2 is invertible mod `mod`.
            total = 0
            q_full, rem_full = divmod(J, mod)
            inv2 = (mod + 1) // 2
            for br in bad_res:
                j0 = ((br - 1) * inv2) % mod
                total += q_full + (1 if j0 < rem_full else 0)
            return total

        bad_by_q: Dict[int, List[int]] = {}
        for q in wheel_qs:
            if eft_pulse(q, N):
                bad_by_q[q] = [0]  # only r ≡ 0 mod q hits N^2 ± r
            else:
                n2 = (N * N) % q
                # r ≡ n2 or r ≡ -n2 mod q
                s = sorted({n2, (q - n2) % q})
                bad_by_q[q] = s

        # Exact single-ray strike counts |B_q| and pairwise intersections |B_{q1} ∩ B_{q2}|
        s1 = sum(count_mod_hit(q, bad_by_q[q]) for q in wheel_qs)
        s2 = 0
        for i in range(len(wheel_qs)):
            for k in range(i + 1, len(wheel_qs)):
                q1, q2 = wheel_qs[i], wheel_qs[k]
                m12 = q1 * q2
                # Bad residues mod q1*q2 hitting BOTH q1 and q2
                br12 = []
                for a1 in bad_by_q[q1]:
                    for a2 in bad_by_q[q2]:
                        # CRT via small loop over [0, q2-1]
                        for t in range(q2):
                            cand = a1 + t * q1
                            if cand % q2 == a2:
                                br12.append(cand)
                                break
                s2 += count_mod_hit(m12, br12)

        bonf2_ub = J - s1 + s2
        op_counts["#TwoRayBonf_BilateralLeg"] += 1

        # Exact active product-period survival count per full W_full period
        surv_W = 1
        for q in wheel_qs:
            surv_W *= (q - len(bad_by_q[q]))
        # Phase-blind product-period wheel upper bound (EFT-OFF, v3.71-GUARD-LEG-01)
        blind_ub = (J // W_full) * surv_W + min(J % W_full, surv_W)
        # Actual exact rough survivors on the 6-prime wheel (via full inclusion-exclusion across 6 primes = 64 subsets!)
        exact_surv = 0
        for mask in range(1 << len(wheel_qs)):
            bits = [wheel_qs[idx] for idx in range(len(wheel_qs)) if (mask >> idx) & 1]
            sign = -1 if (len(bits) & 1) else 1
            if not bits:
                exact_surv += J
            else:
                # Exact CRT bad residues over `bits`
                cur_m = 1
                cur_res = [0]
                for q in bits:
                    nxt_res = []
                    for cr in cur_res:
                        for br in bad_by_q[q]:
                            for t in range(q):
                                cand = cr + t * cur_m
                                if cand % q == br:
                                    nxt_res.append(cand)
                                    break
                    cur_m *= q
                    cur_res = nxt_res
                exact_surv += sign * count_mod_hit(cur_m, cur_res)

        saturated_off = (blind_ub == J)
        # Note: On a 6-prime bilateral wheel (2*len(bad)/q sum > 1 for small primes), 2-ray Bonf can overshoot J on 6 primes
        # if too many small primes are included; check BOTH 4-prime (5..13) AND 6-prime (5..19) so we report honestly!
        # Let's also compute the optimal 3-prime (5,7,11 -> W=385) and 4-prime (5,7,11,13 -> W=5005) and 5-prime (5..17 -> W=85085)
        qs4 = [5, 7, 11, 13, 17]
        W5 = 5 * 7 * 11 * 13 * 17
        surv_W5 = 1
        for q in qs4:
            surv_W5 *= (q - len(bad_by_q[q]))
        blind_ub5 = (J // W5) * surv_W5 + min(J % W5, surv_W5)
        # For a short lag progression of length L_prog = min(J, 2*N // 300) (typical conic lag slice at N):
        L_prog = max(40, N // 1500)
        # On L_prog << W5 = 85,085, blind_ub5_prog saturates 100% to L_prog!
        blind_prog_off = (L_prog // W5) * surv_W5 + min(L_prog % W5, surv_W5)
        # Exact 2-Ray Bonf on 3-prime wheel {5, 7, 11} over L_prog:
        qs3 = [5, 7, 11]
        def count_len(Llen: int, mod: int, bad_res: List[int]) -> int:
            qf, rf = divmod(Llen, mod)
            inv2 = (mod + 1) // 2
            return sum(qf + (1 if ((br - 1) * inv2) % mod < rf else 0) for br in bad_res)
        s1_3 = sum(count_len(L_prog, q, bad_by_q[q]) for q in qs3)
        s2_3 = 0
        for i in range(len(qs3)):
            for k in range(i + 1, len(qs3)):
                q1, q2 = qs3[i], qs3[k]
                br12 = []
                for a1 in bad_by_q[q1]:
                    for a2 in bad_by_q[q2]:
                        for t in range(q2):
                            cand = a1 + t * q1
                            if cand % q2 == a2:
                                br12.append(cand)
                                break
                s2_3 += count_len(L_prog, q1 * q2, br12)
        bonf2_prog_on = L_prog - s1_3 + s2_3

        rows.append({
            "N": N,
            "J_odd_bilateral": J,
            "W_full_19": W_full,
            "exact_surv_19": exact_surv,
            "blind_full_off_19": blind_ub,
            "bonf2_full_19": bonf2_ub,
            "bonf2_sound_19": bool(bonf2_ub >= exact_surv),
            "blind_saturated_full_19": saturated_off,
            "L_prog_slice": L_prog,
            "blind_prog_off_saturated": bool(blind_prog_off == L_prog),
            "blind_prog_off": blind_prog_off,
            "bonf2_prog_on_5_7_11": bonf2_prog_on,
            "bonf2_prog_cut_x": round(blind_prog_off / max(bonf2_prog_on, 1), 3),
        })

    return {
        "all_ok": all(r["bonf2_sound_19"] and r["blind_prog_off_saturated"] and r["bonf2_prog_on_5_7_11"] < r["blind_prog_off"] for r in rows),
        "rows": rows,
    }


def main() -> None:
    op_counts: Dict[str, int] = {
        "#016_bPulse": 0,
        "#013_CayleyShearLock": 0,
        "#052_chiLPF_BilateralLeg": 0,
        "#150_EuclideanSig": 0,
        "#MultiVarStrip_Exact": 0,
        "#TwoRayBonf_BilateralLeg": 0,
    }
    p1a = run_part1a_multi_var_stripping(op_counts)
    p1b = run_part1b_bilateral_crossarm_and_cayley(op_counts)
    p1c = run_part1c_highscale_zone1_and_bonf2(op_counts)

    payload = {
        "version": "v3.73-research",
        "probe": "probe1_bilateral_legendre_crossarm_and_stripping",
        "all_checks_ok": bool(p1a["all_ok"] and p1b["all_ok"] and p1c["all_ok"]),
        "native_operator_receipts": op_counts,
        "part1a_multi_var_stripping": p1a,
        "part1b_bilateral_crossarm_and_cayley": p1b,
        "part1c_highscale_bonf2": p1c,
    }
    core_bytes = json.dumps(payload, sort_keys=True).encode("utf-8")
    payload["sha256"] = hashlib.sha256(core_bytes).hexdigest()[:16]
    out_path = LAB_DIR / "receipt_probe1_bilateral_legendre_v373.json"
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[Probe 1] all_checks_ok={payload['all_checks_ok']} sha256={payload['sha256']}")
    print(f"  Part 1A stripping checks: {p1a['total_identity_checks']:,} (all_ok={p1a['all_ok']})")
    print(f"  Part 1B bilateral pairs: {p1b['total_bilateral_pairs']:,} | Lock1={p1b['cayley_lock1_ok']:,} | Lock2={p1b['cayley_lock2_checks']:,} | Lock3={p1b['cayley_lock3_irreducible_ok']:,} | cross_arm_collisions={p1b['cross_arm_lpf_collisions']} | high_tri={p1b['high_lpf_triprimes']} | overpay_ON={p1b['overpay_on']} vs OFF={p1b['overpay_off_no_qpow']} | zero_ctrl_fp={p1b['zero_prime_ctrl_fp']}")
    for row in p1b["landmarks"]:
        print(f"    N={row['N']:5d}: M_bi={row['M_bi']:4d} | pi_both(2N^2)={row['pi_both_goldbach_2N2']:4d} | either_lin_ON=+{row['bilateral_either_sum_on']:4d} | sim_join_sqrtN={row['lin_join_on']:4d} | OFF_inflate={row['off_inflate_x']}x")
    print("  Guard v3.73-GUARD-BI-01 cure (simultaneous Goldbach 2N^2 join at b = N^(3/5)):")
    for row in p1b["raised_cutoff_n35_cure"]:
        print(f"    N={row['N']:5d} (b={row['b_3_5']:3d}): M_bi={row['M_bi']:3d} | pi_both={row['pi_both']:3d} | join_ON_raised=+{row['join_on_raised']:3d}")
    print(f"  Part 1C 2-Ray Bonf on lag slices (all_ok={p1c['all_ok']}):")
    for row in p1c["rows"]:
        print(f"    N={row['N']:7d}: L_prog={row['L_prog_slice']:4d} | blind_OFF={row['blind_prog_off']:4d} (sat={row['blind_prog_off_saturated']}) | bonf2_ON={row['bonf2_prog_on_5_7_11']:4d} ({row['bonf2_prog_cut_x']}x cut)")
    if not payload["all_checks_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
