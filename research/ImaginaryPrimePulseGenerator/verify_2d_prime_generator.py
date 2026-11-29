#!/usr/bin/env python3
"""
Stage-2 2D Prime Pulse Generator Verification & Falsification Probe (Stdlib Only)
================================================================================

Verifies the `#016`-`#020` imaginary/complex prime-generator lift cleanly in pure
Python stdlib without touching any Lean files or disturbing the running `/teamwork`
build:

  Check 1: Zero-`mod`, zero-`gcd`, zero-`abs` 2D dual-channel arithmetic divisibility
           pulse `b_pulse_gauss` in Z[i] and `b_pulse_eisen` in Z[w].
  Check 2: Exact 5-way single-carrier lock (`LAW-1`) in Z[i] up to norm U = 2,000:
             S1_arith_pulse == S2_first_owner == S3_prefix_wave_sq_cutoff
             == S4_tdm_endpoint_pulse == S5_rational_split_lift.
  Check 3: 2D Gaussian primorial W_G(M), rational factorial divisibility
           W_G(M) | (M!, 0), and 2D one-hot lexicographic next-prime gap selector
           across the first 50 primary Gaussian primes.
  Check 4: 2D Voronoi Prefix-Wave Generator:
             reduce_{pi*W}(P_W * R_{W,pi} - Z_{W,pi}) == P_{pi*W},
           exact bijection V_W x V_pi -> V_{pi*W}, unique struck tile
           t_pi(W, a) in V_pi, exact totient identity phi_G(pi*W) = (N(pi)-1)*phi_G(W),
           and explicit Minkowski-sum Voronoi corner overhang logging (`IG-GEN-GUARD-1`).
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List, Tuple

Int2 = Tuple[int, int]
Poly2D = Dict[Int2, int]


# ---------------------------------------------------------------------------
# Pure-Z Floor-Difference Divisibility Pulse (ZERO `%`, `gcd`, `abs` inside!)
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse in Z: returns 1 iff v | m (for v >= 1), else 0."""
    return (m // v) - ((m - 1) // v)


def gauss_norm(z: Int2) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_conj(z: Int2) -> Int2:
    return (z[0], -z[1])


def gauss_add(a: Int2, b: Int2) -> Int2:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: Int2, b: Int2) -> Int2:
    return (a[0] - b[0], a[1] - b[1])


def b_pulse_gauss(pi: Int2, alpha: Int2) -> int:
    """
    Zero-mod, zero-gcd, zero-abs dual-channel 2D divisibility pulse in Z[i]:
      b_pulse_gauss(pi, alpha) = 1  <=>  pi | alpha in Z[i].
    """
    n_pi = gauss_norm(pi)
    prod = gauss_mul(alpha, gauss_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def eisen_norm(z: Int2) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Int2, b: Int2) -> Int2:
    return (
        a[0] * b[0] - a[1] * b[1],
        a[0] * b[1] + a[1] * b[0] - a[1] * b[1],
    )


def eisen_conj(z: Int2) -> Int2:
    return (z[0] - z[1], -z[1])


def b_pulse_eisen(pi: Int2, alpha: Int2) -> int:
    """
    Zero-mod, zero-gcd, zero-abs dual-channel 2D divisibility pulse in Z[w]:
      b_pulse_eisen(pi, alpha) = 1  <=>  pi | alpha in Z[w].
    """
    n_pi = eisen_norm(pi)
    prod = eisen_mul(alpha, eisen_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


# ---------------------------------------------------------------------------
# Z[i] Primary Q1 Domain, Voronoi Reduction, and GCD Helper (for independent cross-check)
# ---------------------------------------------------------------------------


def gauss_in_q1(z: Int2) -> bool:
    """Canonical unique associate representative per nonzero orbit: a > 0 and b >= 0."""
    return z[0] > 0 and z[1] >= 0


def gauss_order_key(z: Int2) -> Tuple[int, int, int]:
    return (gauss_norm(z), z[0], z[1])


def gauss_qr(a: Int2, w: Int2) -> Tuple[Int2, Int2]:
    """
    Symmetric Voronoi quotient/remainder of `a` modulo `w` in Z[i]:
      a = q * w + rem
    yielding a unique canonical centered representative `rem` per coset mod w.
    """
    d = gauss_norm(w)
    pr = gauss_mul(a, gauss_conj(w))
    q0 = (2 * pr[0] + d) // (2 * d)
    q1 = (2 * pr[1] + d) // (2 * d)
    q = (q0, q1)
    rem = gauss_sub(a, gauss_mul(q, w))
    return q, rem


def gauss_gcd_q1(a: Int2, b: Int2) -> Int2:
    """Euclidean gcd in Z[i], normalized to Q1 (or (0,0) if both zero)."""
    x, y = a, b
    while y != (0, 0):
        _, rem = gauss_qr(x, y)
        x, y = y, rem
    if x == (0, 0):
        return (0, 0)
    # Rotate by powers of i into Q1
    cur = x
    for _ in range(4):
        if gauss_in_q1(cur):
            return cur
        cur = (-cur[1], cur[0])
    raise RuntimeError(f"Failed to normalize {x} to Q1")


def voronoi_tile(w: Int2) -> List[Int2]:
    """
    Exact Voronoi fundamental domain V_W of size N(W).
    Every coset representative `rem = gauss_qr(z, W)[1]` has 2 * |pr_j| <= N(W),
    so searching integers inside the bounding box of radius ceil(sqrt(N(W))) is complete.
    """
    d = gauss_norm(w)
    rad = math.isqrt(d) + 2
    seen: Dict[Int2, bool] = {}
    for u in range(-rad, rad + 1):
        for v in range(-rad, rad + 1):
            _, rem = gauss_qr((u, v), w)
            seen[rem] = True
    pts = sorted(seen.keys(), key=lambda z: (gauss_norm(z), z[0], z[1]))
    assert len(pts) == d, f"Expected |V_W|={d}, got {len(pts)}"
    return pts


def q1_elements_up_to_norm(u_bound: int) -> List[Int2]:
    """All Q1 lattice points alpha with 1 < N(alpha) <= u_bound, sorted by gauss_order_key."""
    rad = math.isqrt(u_bound)
    elems: List[Int2] = []
    for a in range(1, rad + 1):
        max_b = math.isqrt(u_bound - a * a)
        for b in range(0, max_b + 1):
            if a * a + b * b > 1:
                elems.append((a, b))
    elems.sort(key=gauss_order_key)
    return elems


# ---------------------------------------------------------------------------
# Check 1: Dual-Channel Zero-Mod/GCD/Abs Divisibility Pulse Verification
# ---------------------------------------------------------------------------


def run_check_1() -> Dict[str, object]:
    gauss_cases = 0
    for c in range(-5, 6):
        for d in range(-5, 6):
            pi = (c, d)
            if pi == (0, 0):
                continue
            n_pi = gauss_norm(pi)
            for a in range(-8, 9):
                for b in range(-8, 9):
                    alpha = (a, b)
                    pulse = b_pulse_gauss(pi, alpha)
                    assert pulse in (0, 1)
                    prod = gauss_mul(alpha, gauss_conj(pi))
                    classical = int((prod[0] % n_pi == 0) and (prod[1] % n_pi == 0))
                    assert pulse == classical, f"Z[i] mismatch at pi={pi}, alpha={alpha}"
                    gauss_cases += 1

    eisen_cases = 0
    for c in range(-5, 6):
        for d in range(-5, 6):
            pi = (c, d)
            if pi == (0, 0):
                continue
            n_pi = eisen_norm(pi)
            for a in range(-8, 9):
                for b in range(-8, 9):
                    alpha = (a, b)
                    pulse = b_pulse_eisen(pi, alpha)
                    assert pulse in (0, 1)
                    prod = eisen_mul(alpha, eisen_conj(pi))
                    classical = int((prod[0] % n_pi == 0) and (prod[1] % n_pi == 0))
                    assert pulse == classical, f"Z[w] mismatch at pi={pi}, alpha={alpha}"
                    eisen_cases += 1

    return {
        "ok": True,
        "gauss_cases_verified": gauss_cases,
        "eisen_cases_verified": eisen_cases,
        "total_cases_verified": gauss_cases + eisen_cases,
    }


# ---------------------------------------------------------------------------
# Check 2: 5-Way Single-Carrier Lock (LAW-1) in Z[i] up to U = 2,000
# ---------------------------------------------------------------------------


def rational_primes_up_to(limit: int) -> List[int]:
    """Generated purely via 1D b_pulse_z (zero mod/gcd)."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        sq = math.isqrt(n)
        divisible = False
        for p in primes:
            if p > sq:
                break
            if b_pulse_z(p, n) == 1:
                divisible = True
                break
        if not divisible:
            primes.append(n)
    return primes


def split_prime_q1_of_1mod4(p: int) -> Tuple[Int2, Int2]:
    """Find the unique Q1 pair (a, b), (b, a) with a > b > 0 and a^2 + b^2 = p."""
    rad = math.isqrt(p)
    for a in range(1, rad + 1):
        rem = p - a * a
        b = math.isqrt(rem)
        if b * b == rem and a > b > 0:
            return ((a, b), (b, a))
    raise ValueError(f"Expected p ≡ 1 (4) prime sum of two squares, failed for {p}")


def run_check_2(u_bound: int = 2000) -> Dict[str, object]:
    candidates = q1_elements_up_to_norm(u_bound)

    # S1: Pure Dual-Channel Arithmetic Pulse with Square Cutoff N(pi)^2 <= N(alpha)
    # Also verify equivalence to full N(pi) < N(alpha) divisor scan on a sub-band.
    s1_primes: List[Int2] = []
    for alpha in candidates:
        n_a = gauss_norm(alpha)
        struck = False
        for pi in candidates:
            n_p = gauss_norm(pi)
            if n_p * n_p > n_a:
                break
            if b_pulse_gauss(pi, alpha) == 1:
                struck = True
                break
        if not struck:
            s1_primes.append(alpha)

    # S2: Relational First-Owner Generator (LPF_G(alpha) == alpha)
    lpf_map: Dict[Int2, Int2] = {}
    s2_primes: List[Int2] = []
    for alpha in candidates:
        owner = alpha
        for pi in candidates:
            if gauss_order_key(pi) >= gauss_order_key(alpha):
                break
            if b_pulse_gauss(pi, alpha) == 1:
                owner = pi
                break
        lpf_map[alpha] = owner
        if owner == alpha:
            s2_primes.append(alpha)

    # S3: 2D Prefix-Wave + Square-Cutoff Prime Filter
    # Base wheel W = (1+i)*(2+i)*(1+2i) = (5, 5), N(W) = 50.
    wheel_primes: List[Int2] = [(1, 1), (2, 1), (1, 2)]
    w_base = (1, 0)
    for wp in wheel_primes:
        w_base = gauss_mul(w_base, wp)
    assert w_base == (-5, 5) and gauss_norm(w_base) == 50
    v_w = voronoi_tile(w_base)
    u_w = {
        r
        for r in v_w
        if all(b_pulse_gauss(wp, r) == 0 for wp in wheel_primes)
    }
    assert len(u_w) == (2 - 1) * (5 - 1) * (5 - 1)  # 1 * 4 * 4 = 16

    s3_primes: List[Int2] = []
    for alpha in candidates:
        n_a = gauss_norm(alpha)
        if alpha in wheel_primes:
            s3_primes.append(alpha)
            continue
        _, rem = gauss_qr(alpha, w_base)
        if rem not in u_w:
            # Divisible by one of the wheel primes in W_base and distinct from them -> composite
            continue
        # Otherwise coprime to W_base; check only non-wheel primes up to sqrt(N(alpha))
        struck = False
        for pi in s3_primes:
            if pi in wheel_primes:
                continue
            n_p = gauss_norm(pi)
            if n_p * n_p > n_a:
                break
            if b_pulse_gauss(pi, alpha) == 1:
                struck = True
                break
        if not struck:
            s3_primes.append(alpha)

    # S4: FTDM 2D Square-Onset / Endpoint Pulse (`tdmGaussEndpointPulse`)
    # Tracks exact square-onset primes (`N(pi)^2 <= N(alpha)`) via cumulative endpoint pulse,
    # separating boundary comparisons (`N(pi)^2 == N(alpha)`) from true strikes (`pi | alpha`),
    # and verifying physical GaussWaveShearQuotientWitness invariants on every test.
    s4_primes: List[Int2] = []
    square_onset_boundary_comparisons = 0
    square_onset_true_strikes = 0
    s4_witness_checks = 0
    for alpha in candidates:
        n_a = gauss_norm(alpha)
        t_wave, r_slot = gauss_qr(alpha, w_base)
        assert gauss_add(gauss_mul(w_base, t_wave), r_slot) == alpha

        struck = False
        for pi in s4_primes:
            n_p = gauss_norm(pi)
            if n_p * n_p > n_a:
                break
            u_cof, rem = gauss_qr(alpha, pi)
            assert gauss_add(gauss_mul(pi, u_cof), rem) == alpha
            hit = b_pulse_gauss(pi, alpha)
            assert (rem == (0, 0)) == (hit == 1)
            s4_witness_checks += 1

            if n_p * n_p == n_a:
                square_onset_boundary_comparisons += 1
            if hit == 1:
                assert gauss_mul(pi, u_cof) == alpha
                if n_p * n_p == n_a:
                    square_onset_true_strikes += 1
                struck = True
                break
        if not struck:
            s4_primes.append(alpha)

    # Explicit conjugate non-strike witness: N(1+2i)^2 == N(3+4i) == 25, yet (1+2i) does not divide (3+4i)
    assert gauss_norm((1, 2)) ** 2 == gauss_norm((3, 4)) == 25
    assert b_pulse_gauss((1, 2), (3, 4)) == 0
    assert b_pulse_gauss((2, 1), (3, 4)) == 1

    # S5: Rational Prime Split Lift (`2 -> 1+i`, `p=3(4) -> (p,0)`, `p=1(4) -> a+bi, b+ai`)
    s5_primes: List[Int2] = []
    rat_primes = rational_primes_up_to(u_bound)
    for p in rat_primes:
        if p == 2:
            s5_primes.append((1, 1))
        elif p % 4 == 3:
            if p * p <= u_bound:
                s5_primes.append((p, 0))
        else:
            pi1, pi2 = split_prime_q1_of_1mod4(p)
            s5_primes.append(pi1)
            s5_primes.append(pi2)
    s5_primes.sort(key=gauss_order_key)

    assert s1_primes == s2_primes, "S1 != S2"
    assert s2_primes == s3_primes, "S2 != S3"
    assert s3_primes == s4_primes, "S3 != S4"
    assert s4_primes == s5_primes, "S4 != S5"

    # Also cross-check full-<N(alpha) arithmetic screen vs square-cutoff S1 on all candidates <= 2000
    for alpha in candidates:
        if alpha in s1_primes:
            for pi in candidates:
                if gauss_norm(pi) >= gauss_norm(alpha):
                    break
                assert b_pulse_gauss(pi, alpha) == 0

    return {
        "ok": True,
        "u_bound": u_bound,
        "q1_candidates_checked": len(candidates),
        "primary_gauss_primes_count": len(s1_primes),
        "five_way_lock_equal": True,
        "base_wheel_norm": gauss_norm(w_base),
        "base_wheel_totient": len(u_w),
        "square_onset_boundary_comparisons": square_onset_boundary_comparisons,
        "square_onset_true_strikes": square_onset_true_strikes,
        "s4_wave_shear_witness_checks": s4_witness_checks,
        "conjugate_nonstrike_witness": {"pi": [1, 2], "alpha": [3, 4], "divides": False},
        "first_10_primes": [list(p) for p in s1_primes[:10]],
        "last_3_primes": [list(p) for p in s1_primes[-3:]],
    }


# ---------------------------------------------------------------------------
# Check 3: Dual 2D Primorials, Prefix-Only 301-Transition Selector & B = 1 +- W
# ---------------------------------------------------------------------------


def normalize_q1(z: Int2) -> Int2:
    assert z != (0, 0)
    cur = z
    for _ in range(4):
        if gauss_in_q1(cur):
            return cur
        cur = (-cur[1], cur[0])
    raise RuntimeError(f"Failed Q1 normalization for {z}")


def run_check_3() -> Dict[str, object]:
    candidates_2000 = q1_elements_up_to_norm(2000)
    primes_2000: List[Int2] = []
    for alpha in candidates_2000:
        n_a = gauss_norm(alpha)
        if all(b_pulse_gauss(pi, alpha) == 0 for pi in primes_2000 if gauss_norm(pi) ** 2 <= n_a):
            primes_2000.append(alpha)
    assert len(primes_2000) == 302

    # Part A1: Norm-threshold primorial W_G^norm(M) = prod_{N(pi) <= M} pi divides (M!, 0)
    norm_primorial_checks: List[Dict[str, object]] = []
    for m in range(2, 19):
        w_g_norm = (1, 0)
        factor_count = 0
        for pi in primes_2000:
            if gauss_norm(pi) <= m:
                w_g_norm = gauss_mul(w_g_norm, pi)
                factor_count += 1
        f_m = (math.factorial(m), 0)
        assert b_pulse_gauss(w_g_norm, f_m) == 1, f"W_G^norm({m}) failed to divide ({m}!, 0)"
        norm_primorial_checks.append(
            {
                "M": m,
                "num_prime_factors": factor_count,
                "W_G_norm_bit_length": gauss_norm(w_g_norm).bit_length(),
                "divides_M_factorial": True,
            }
        )

    # Explicit M = 3 non-equivalence witness: W_G^norm(3) = (1, 1) clears (3, 0), whereas (3!, 0) = (6, 0) strikes it
    assert gauss_gcd_q1((3, 0), (1, 1)) == (1, 0)
    assert gauss_gcd_q1((3, 0), (6, 0)) == (3, 0)

    # Part A2: Factorial-divisor primorial W_G^fac(M) = prod_{pi | (M!, 0)} pi preserves exact unit-coset equivalence
    fac_primorial_checks = 0
    for m in range(2, 11):
        f_m = (math.factorial(m), 0)
        w_g_fac = (1, 0)
        fac_factors = 0
        for pi in primes_2000:
            if b_pulse_gauss(pi, f_m) == 1:
                w_g_fac = gauss_mul(w_g_fac, pi)
                fac_factors += 1
        assert fac_factors >= 1
        for alpha in candidates_2000:
            cop_fac = gauss_gcd_q1(alpha, f_m) == (1, 0)
            cop_wfac = gauss_gcd_q1(alpha, w_g_fac) == (1, 0)
            assert cop_fac == cop_wfac, f"Coset mismatch at M={m}, alpha={alpha}"
            fac_primorial_checks += 1

    # Part B1: Prefix-only 2D One-Hot Lexicographic Next-Prime Selector across all 301 transitions (N <= 2000)
    admitted: List[Int2] = [candidates_2000[0]]
    assert admitted[0] == (1, 1)
    cur_pos = 0
    gap_records: List[Dict[str, object]] = []

    while cur_pos + 1 < len(candidates_2000):
        p_cur = admitted[-1]
        # Prefix-only forward scan: NO lookahead to next_pos!
        found_offset = None
        for offset, c in enumerate(candidates_2000[cur_pos + 1 :]):
            n_c = gauss_norm(c)
            surv_bit = (
                1
                if all(
                    b_pulse_gauss(pi, c) == 0
                    for pi in admitted
                    if gauss_norm(pi) ** 2 <= n_c
                )
                else 0
            )
            if surv_bit == 1:
                found_offset = offset
                break
        if found_offset is None:
            break

        # On the first 50 transitions, also verify full one-hot over the remaining candidate tail
        if len(gap_records) < 50:
            fail_prefix = 1
            one_hot_sum = 0
            one_hot_idx = -1
            for offset, c in enumerate(candidates_2000[cur_pos + 1 :]):
                n_c = gauss_norm(c)
                sb = (
                    1
                    if all(
                        b_pulse_gauss(pi, c) == 0
                        for pi in admitted
                        if gauss_norm(pi) ** 2 <= n_c
                    )
                    else 0
                )
                bit = sb * fail_prefix
                fail_prefix *= 1 - sb
                if bit == 1:
                    one_hot_sum += 1
                    one_hot_idx = offset
            assert one_hot_sum == 1 and one_hot_idx == found_offset

        p_next = candidates_2000[cur_pos + 1 + found_offset]
        gap_records.append(
            {
                "index": len(gap_records),
                "p_cur": list(p_cur),
                "p_next": list(p_next),
                "q1_step_gap": found_offset + 1,
                "norm_gap": gauss_norm(p_next) - gauss_norm(p_cur),
            }
        )
        admitted.append(p_next)
        cur_pos = cur_pos + 1 + found_offset

    assert admitted == primes_2000
    assert len(gap_records) == 301

    # Part B2: Unconditional 2D Euclid Stopping Rule B = 1 +- W (with sign guard against unit 1 - (1 + i) = -i)
    assert gauss_norm(gauss_sub((1, 0), (1, 1))) == 1
    euclid_horizons: List[Dict[str, object]] = []
    w_pref = (1, 0)
    for k in range(1, 11):
        w_pref = gauss_mul(w_pref, primes_2000[k - 1])
        b_horizon = (
            gauss_add((1, 0), w_pref) if w_pref[0] >= 0 else gauss_sub((1, 0), w_pref)
        )
        assert gauss_norm(b_horizon) >= 1 + gauss_norm(w_pref) > 1
        assert gauss_gcd_q1(b_horizon, w_pref) == (1, 0)
        assert gauss_norm(primes_2000[k]) <= gauss_norm(b_horizon)
        euclid_horizons.append(
            {
                "prefix_len": k,
                "W": list(w_pref),
                "B": list(b_horizon),
                "norm_B": gauss_norm(b_horizon),
                "next_prime_norm": gauss_norm(primes_2000[k]),
            }
        )

    return {
        "ok": True,
        "primorial_norm_M_range": [2, 18],
        "primorial_norm_all_divide_factorial": True,
        "primorial_fac_M_range": [2, 10],
        "primorial_fac_coset_equivalence_checks": fac_primorial_checks,
        "m3_unit_coset_counterexample": {"M": 3, "W_G_norm": [1, 1], "inert_prime": [3, 0]},
        "prefix_only_transitions_verified": len(gap_records),
        "max_q1_step_gap": max(r["q1_step_gap"] for r in gap_records),
        "max_norm_gap": max(r["norm_gap"] for r in gap_records),
        "euclid_horizon_unit_trap": {"expr": "1 - (1+i)", "norm": 1},
        "euclid_horizons_verified": len(euclid_horizons),
        "euclid_horizon_sample": euclid_horizons[:3],
        "sample_gaps": gap_records[:5],
    }


# ---------------------------------------------------------------------------
# Check 4: 2D Voronoi Prefix-Wave Generator & Minkowski Corner Overhang Guardrail
# ---------------------------------------------------------------------------


def poly_mul(p: Poly2D, q: Poly2D) -> Poly2D:
    out: Poly2D = {}
    for (x1, y1), c1 in p.items():
        for (x2, y2), c2 in q.items():
            key = (x1 + x2, y1 + y2)
            val = out.get(key, 0) + c1 * c2
            if val == 0:
                out.pop(key, None)
            else:
                out[key] = val
    return out


def poly_sub(p: Poly2D, q: Poly2D) -> Poly2D:
    out: Poly2D = dict(p)
    for k, v in q.items():
        val = out.get(k, 0) - v
        if val == 0:
            out.pop(k, None)
        else:
            out[k] = val
    return out


def poly_reduce_voronoi(p: Poly2D, mod_w: Int2) -> Poly2D:
    out: Poly2D = {}
    for coord, coeff in p.items():
        _, rem = gauss_qr(coord, mod_w)
        val = out.get(rem, 0) + coeff
        if val == 0:
            out.pop(rem, None)
        else:
            out[rem] = val
    return out


def run_check_4() -> Dict[str, object]:
    # Progressive Prefix-Wave wheel expansion in CANONICAL LPF ORDER `(N(pi), re, im)`:
    # Step 1: W0 = (1, 0) -> W1 = (1, 1) [N=2]
    # Step 2: W1 = (1, 1) -> W2 = (1, 1)*(1, 2) = (-1, 3) [N=10]
    # Step 3: W2 = (-1, 3) -> W3 = (-1, 3)*(2, 1) = (-5, 5) [N=50]
    # Step 4: W3 = (-5, 5) -> W4 = (-5, 5)*(3, 0) = (-15, 15) [N=450]
    step_primes: List[Int2] = [(1, 1), (1, 2), (2, 1), (3, 0)]
    w_cur: Int2 = (1, 0)
    steps_log: List[Dict[str, object]] = []
    outer_waves: List[Int2] = [(-1, 0), (0, 0), (1, 0), (0, 1), (2, -1)]

    for pi in step_primes:
        assert b_pulse_gauss(pi, w_cur) == 0, f"Prime {pi} must not divide W={w_cur}"
        v_w = voronoi_tile(w_cur)
        v_pi = voronoi_tile(pi)
        u_w = [a for a in v_w if gauss_gcd_q1(a, w_cur) == (1, 0)]

        w_next = gauss_mul(w_cur, pi)
        v_next = voronoi_tile(w_next)
        v_next_set = set(v_next)
        u_next = [a for a in v_next if gauss_gcd_q1(a, w_next) == (1, 0)]

        # 1. Exact bijection V_W x V_pi -> V_{pi*W} under Voronoi reduction,
        #    full wave-carry transport `(h, a + W*t) -> (h + c, r)`,
        #    and Minkowski corner overhang log (`IG-GEN-GUARD-1`).
        mapped_v: set[Int2] = set()
        total_overhang_all = 0
        wave_carry_checks = 0
        for a in v_w:
            for t in v_pi:
                cand = gauss_add(a, gauss_mul(t, w_cur))
                q_chk, rem = gauss_qr(cand, w_next)
                mapped_v.add(rem)
                if q_chk != (0, 0):
                    assert cand not in v_next_set
                    total_overhang_all += 1
                for h in outer_waves:
                    shifted = gauss_add(gauss_mul(w_next, h), cand)
                    assert gauss_qr(shifted, w_next) == (gauss_add(h, q_chk), rem)
                    wave_carry_checks += 1
        assert len(mapped_v) == len(v_w) * len(v_pi) == len(v_next)
        assert mapped_v == v_next_set

        # 2. Construct P_W, R_{W,pi}, Z_{W,pi} and check unique struck tile t_pi(W, a) in V_pi
        p_w: Poly2D = {a: 1 for a in u_w}
        r_wpi: Poly2D = {gauss_mul(t, w_cur): 1 for t in v_pi}
        z_wpi: Poly2D = {}
        overhang_units = 0

        for a in u_w:
            struck_ts = [t for t in v_pi if b_pulse_gauss(pi, gauss_add(a, gauss_mul(t, w_cur))) == 1]
            assert len(struck_ts) == 1, f"Expected unique struck tile for a={a}, got {struck_ts}"
            t_hit = struck_ts[0]
            z_wpi[gauss_add(a, gauss_mul(t_hit, w_cur))] = 1
            for t in v_pi:
                if t == t_hit:
                    continue
                cand = gauss_add(a, gauss_mul(t, w_cur))
                if cand not in v_next_set:
                    overhang_units += 1

        # Exact polynomial subtraction before reduction has strictly {0, 1} coefficients
        diff_poly = poly_sub(poly_mul(p_w, r_wpi), z_wpi)
        assert all(coeff == 1 for coeff in diff_poly.values()), "Negative or duplicate monomial in P*R - Z"
        assert len(diff_poly) == len(u_w) * (gauss_norm(pi) - 1)

        # Reduced Voronoi form matches P_{pi*W} identically
        reduced = poly_reduce_voronoi(diff_poly, w_next)
        p_next_expected: Poly2D = {a: 1 for a in u_next}
        assert reduced == p_next_expected, f"P_{{pi*W}} mismatch at W={w_cur}, pi={pi}"

        # Exact multiplicative Gaussian totient identity
        assert len(u_next) == (gauss_norm(pi) - 1) * len(u_w)

        steps_log.append(
            {
                "W_prev": list(w_cur),
                "pi": list(pi),
                "W_next": list(w_next),
                "N_W_next": gauss_norm(w_next),
                "phi_G_prev": len(u_w),
                "phi_G_next": len(u_next),
                "totient_identity_exact": True,
                "bijection_VW_x_Vpi_to_Vnext_exact": True,
                "poly_PR_minus_Z_exact_match": True,
                "wave_carry_transport_checks": wave_carry_checks,
                "ig_gen_guard_1_all_corner_overhangs": total_overhang_all,
                "ig_gen_guard_1_unit_corner_overhangs": overhang_units,
            }
        )
        w_cur = w_next

    return {
        "ok": True,
        "lpf_step_order": [list(p) for p in step_primes],
        "wheel_steps_verified": len(steps_log),
        "IG_GEN_GUARD_1_triggered": any(s["ig_gen_guard_1_all_corner_overhangs"] > 0 for s in steps_log),
        "steps": steps_log,
    }


# ---------------------------------------------------------------------------
# Check 5: Pure-Discrete Gaussian Prime-Step Local-Order Law (LAW-4 Safe)
# ---------------------------------------------------------------------------


def _local_step_weight(v: int, exp: int) -> int:
    if exp == 0:
        return 1
    if exp == 1:
        return v - 1
    if exp == 2:
        return -v
    raise ValueError(f"Unsupported divisor exponent {exp}")


def _gauss_val(pi: Int2, alpha: Int2) -> int:
    val = 0
    pow_pi = pi
    while b_pulse_gauss(pow_pi, alpha) == 1:
        val += 1
        pow_pi = gauss_mul(pow_pi, pi)
    return val


def run_check_5() -> Dict[str, object]:
    ps: List[Int2] = [(1, 1), (1, 2), (2, 1), (3, 0)]

    # Precompute all 3^4 = 81 square-extension divisors d | W^2 and 2^4 = 16 squarefree d | W
    divisors_w2_by_v: Dict[int, List[Tuple[Int2, int]]] = {}
    for v in (-1, 0, 1):
        entries: List[Tuple[Int2, int]] = []
        for idx in range(3 ** len(ps)):
            tmp = idx
            d_val: Int2 = (1, 0)
            w_val = 1
            for pi in ps:
                e = tmp % 3
                tmp //= 3
                for _ in range(e):
                    d_val = gauss_mul(d_val, pi)
                w_val *= _local_step_weight(v, e)
            entries.append((normalize_q1(d_val), w_val))
        divisors_w2_by_v[v] = entries

    divisors_w1_2term: List[Tuple[Int2, int]] = []
    for mask in range(1 << len(ps)):
        d_val = (1, 0)
        w_val = 1
        for bit_idx, pi in enumerate(ps):
            if (mask >> bit_idx) & 1:
                d_val = gauss_mul(d_val, pi)
                w_val *= -1
        divisors_w1_2term.append((normalize_q1(d_val), w_val))

    test_points: List[Int2] = [(1, 0)] + q1_elements_up_to_norm(500)
    law_checks = 0
    v0_survivors = 0

    for alpha in test_points:
        vals = [_gauss_val(pi, alpha) for pi in ps]
        is_sf = all(v_i < 2 for v_i in vals)
        distinct_hits = sum(1 for v_i in vals if v_i == 1)

        for v in (-1, 0, 1):
            lhs = sum(w * b_pulse_gauss(d, alpha) for d, w in divisors_w2_by_v[v])
            rhs = (v ** distinct_hits) if is_sf else 0
            assert lhs == rhs, f"Local-order mismatch at alpha={alpha}, v={v}: {lhs} != {rhs}"
            law_checks += 1

        # Exact v = 0 collapse to 2-term d | W formula (zero pi^2 terms needed)
        v0_sum = sum(w * b_pulse_gauss(d, alpha) for d, w in divisors_w1_2term)
        assert v0_sum == (1 if all(v_i == 0 for v_i in vals) else 0)
        if v0_sum == 1:
            v0_survivors += 1

    # Codex acceptance test: distinguish (1, 2) from (2, 1) (both norm 5) under source prefix [(1, 2)]
    single_prefix_w2 = [((1, 0), 1), ((1, 2), -1), (normalize_q1(gauss_mul((1, 2), (1, 2))), 0)]
    single_prefix_w2_mob = [((1, 0), 1), ((1, 2), -2), (normalize_q1(gauss_mul((1, 2), (1, 2))), 1)]
    acc_12_v0 = sum(w * b_pulse_gauss(d, (1, 2)) for d, w in single_prefix_w2)
    acc_12_vm1 = sum(w * b_pulse_gauss(d, (1, 2)) for d, w in single_prefix_w2_mob)
    acc_21_v0 = sum(w * b_pulse_gauss(d, (2, 1)) for d, w in single_prefix_w2)
    acc_21_vm1 = sum(w * b_pulse_gauss(d, (2, 1)) for d, w in single_prefix_w2_mob)
    assert (acc_12_v0, acc_12_vm1) == (0, -1)
    assert (acc_21_v0, acc_21_vm1) == (1, 1)

    return {
        "ok": True,
        "prefix_primes": [list(p) for p in ps],
        "q1_points_tested": len(test_points),
        "parametric_v_checks": law_checks,
        "v0_coprime_survivors": v0_survivors,
        "acceptance_test_1p2i_vs_2pi": {
            "source_prefix": [[1, 2]],
            "at_1p2i": {"v0": acc_12_v0, "vm1": acc_12_vm1},
            "at_2pi": {"v0": acc_21_v0, "vm1": acc_21_vm1},
        },
    }


def main() -> None:
    receipt = {
        "check_1_dual_channel_pulse": run_check_1(),
        "check_2_five_way_carrier_lock": run_check_2(u_bound=2000),
        "check_3_dual_primorial_and_prefix_selector": run_check_3(),
        "check_4_lpf_voronoi_wave_carry": run_check_4(),
        "check_5_gaussian_prime_step_local_order": run_check_5(),
    }
    receipt["all_checks_ok"] = all(section["ok"] for section in receipt.values())

    out_path = Path(__file__).resolve().parent / "prime_gen_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_checks_ok": receipt["all_checks_ok"], "receipt_path": str(out_path)}, indent=2))
    assert receipt["all_checks_ok"] is True


if __name__ == "__main__":
    main()
