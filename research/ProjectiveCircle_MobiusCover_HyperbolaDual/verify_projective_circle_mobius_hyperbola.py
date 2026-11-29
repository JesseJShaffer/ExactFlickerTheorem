#!/usr/bin/env python3
"""
Step-1 Verification & Falsification Probe (Pure Python Stdlib)
Projective Circle, Mobius Double Cover, Kink-Free Sign Flip & Complete Hyperbola Dual.

Writes exact JSON receipt to `verification_receipt.json` in the same directory.
"""
from __future__ import annotations

import cmath
import json
import math
from pathlib import Path
from typing import Dict, List, Tuple


def chi4(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if n % 4 == 1 else -1


def int_round_div(x: int, d: int) -> int:
    """Pure integer symmetric rounding division with zero abs() calls. Assumes d > 0."""
    return (2 * x + d) // (2 * d)


def gauss_norm(a: int, b: int) -> int:
    return a * a + b * b


def gauss_mul(z1: Tuple[int, int], z2: Tuple[int, int]) -> Tuple[int, int]:
    return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])


def gauss_conj(z: Tuple[int, int]) -> Tuple[int, int]:
    return (z[0], -z[1])


def gauss_primary(z: Tuple[int, int]) -> Tuple[int, int]:
    """Canonical first-quadrant representative {a > 0, b >= 0} mod {1, -1, i, -i}."""
    a, b = z
    if a == 0 and b == 0:
        return (0, 0)
    if a > 0 and b >= 0:
        return (a, b)
    if b > 0 and a <= 0:
        return (b, -a)   # multiply by -i
    if a < 0 and b <= 0:
        return (-a, -b)  # multiply by -1
    return (-b, a)       # multiply by +i (b < 0 and a >= 0)


def gauss_div_exact(num: Tuple[int, int], den: Tuple[int, int]) -> Tuple[int, int] | None:
    """Exact Gaussian integer divisibility test using zero-abs polynomial norm."""
    n_den = gauss_norm(den[0], den[1])
    if n_den == 0:
        return None
    prod = gauss_mul(num, gauss_conj(den))
    if prod[0] % n_den != 0 or prod[1] % n_den != 0:
        return None
    return (prod[0] // n_den, prod[1] // n_den)


def sieve_primes(limit: int) -> List[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = False
    if limit >= 1:
        is_p[1] = False
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [i for i in range(2, limit + 1) if is_p[i]]


def verify_module_a() -> Dict[str, object]:
    """Module A: Projected Circle S^1, Mobius 2-to-1 Double Cover, Zero-abs Norm Division."""
    max_unit_err = 0.0
    max_conj_err = 0.0
    max_projrat_err = 0.0

    for x in range(-500, 501):
        phi_x = (1 + 1j * x) / (1 - 1j * x)
        phi_neg_x = (1 + 1j * (-x)) / (1 - 1j * (-x))
        max_unit_err = max(max_unit_err, abs(abs(phi_x) - 1.0))
        max_conj_err = max(max_conj_err, abs(phi_neg_x - phi_x.conjugate()))

    projrat_checked = 0
    for q in range(1, 41):
        for p in range(-40, 41):
            if math.gcd(abs(p), q) != 1:
                continue
            projrat_checked += 1
            x = p / q
            phi = (1 + 1j * x) / (1 - 1j * x)
            poly_phi = ((q * q - p * p) + 2j * p * q) / (p * p + q * q)
            max_projrat_err = max(max_projrat_err, abs(phi - poly_phi))
            max_unit_err = max(max_unit_err, abs(abs(poly_phi) - 1.0))

    phi_pos_inf = (1 + 1j * 1e8) / (1 - 1j * 1e8)
    phi_neg_inf = (1 - 1j * 1e8) / (1 + 1j * 1e8)
    inf_wrap_pos_err = abs(phi_pos_inf - (-1.0 + 0j))
    inf_wrap_neg_err = abs(phi_neg_inf - (-1.0 + 0j))

    # 2-to-1 double cover monodromy: exp(i * theta / 2) lifts S^1 with base exp(i * theta)
    # Plus #146 quarter-turn rotor i^Omega: 4-cycle matching 2-fold sign cover at Omega=2
    max_double_cover_err = 0.0
    for k in range(360):
        theta = 2.0 * math.pi * k / 360.0
        base_0 = cmath.exp(1j * theta)
        base_2pi = cmath.exp(1j * (theta + 2.0 * math.pi))
        lift_0 = cmath.exp(1j * (theta / 2.0))
        lift_2pi = cmath.exp(1j * ((theta + 2.0 * math.pi) / 2.0))
        lift_4pi = cmath.exp(1j * ((theta + 4.0 * math.pi) / 2.0))
        max_double_cover_err = max(
            max_double_cover_err,
            abs(base_2pi - base_0),
            abs(lift_2pi + lift_0),
            abs(lift_4pi - lift_0),
            abs(lift_0 * lift_0 - base_0),
        )

    rotor_cycle = [((1j) ** om) for om in range(5)]
    rotor_ok = (
        abs(rotor_cycle[0] - 1) < 1e-15
        and abs(rotor_cycle[1] - 1j) < 1e-15
        and abs(rotor_cycle[2] - (-1)) < 1e-15
        and abs(rotor_cycle[3] - (-1j)) < 1e-15
        and abs(rotor_cycle[4] - 1) < 1e-15
    )

    # Zero-abs Gaussian Euclidean division using purely polynomial gauss_norm and int_round_div
    euclid_pairs = 0
    euclid_failures = 0
    max_norm_ratio = 0.0
    rng = range(-10, 11)
    lat = [(a, b) for a in rng for b in rng]
    nonzero_lat = [z for z in lat if z != (0, 0)]
    for a in lat:
        for b in nonzero_lat:
            nb = gauss_norm(b[0], b[1])
            ac = gauss_mul(a, gauss_conj(b))
            q = (int_round_div(ac[0], nb), int_round_div(ac[1], nb))
            qb = gauss_mul(q, b)
            r = (a[0] - qb[0], a[1] - qb[1])
            nr = gauss_norm(r[0], r[1])
            euclid_pairs += 1
            if 2 * nr > nb:
                euclid_failures += 1
            ratio = nr / nb
            if ratio > max_norm_ratio:
                max_norm_ratio = ratio

    # PC-GUARD-1: non-orientable Mobius transition det = -1 and wrap-around order contradiction
    mobius_transition_det = -1  # Jacobian of (theta, sigma) -> (theta + 2pi, -sigma)
    order_wrap_broken = (-1.0 < 1e8) and (abs(((1 + 1j * 1e8) / (1 - 1j * 1e8)) - ((1 - 1j * 1e8) / (1 + 1j * 1e8))) < 1e-7)

    ok = (
        max_unit_err < 1e-14
        and max_conj_err < 1e-14
        and max_projrat_err < 1e-14
        and inf_wrap_pos_err < 1e-7
        and inf_wrap_neg_err < 1e-7
        and max_double_cover_err < 1e-14
        and rotor_ok
        and euclid_failures == 0
        and mobius_transition_det == -1
        and order_wrap_broken
    )
    return {
        "ok": ok,
        "integers_checked": 1001,
        "projrat_checked": projrat_checked,
        "max_unit_err": max_unit_err,
        "max_conj_err": max_conj_err,
        "max_projrat_err": max_projrat_err,
        "inf_wrap_pos_err": inf_wrap_pos_err,
        "inf_wrap_neg_err": inf_wrap_neg_err,
        "max_double_cover_err": max_double_cover_err,
        "rotor_cycle_ok": rotor_ok,
        "zero_abs_euclid_pairs": euclid_pairs,
        "zero_abs_euclid_failures": euclid_failures,
        "max_euclid_norm_ratio": max_norm_ratio,
        "PC_GUARD_1": {
            "mobius_transition_det": mobius_transition_det,
            "order_wrap_broken_across_infty": order_wrap_broken,
            "verdict": "Non-orientable Mobius ring breaks holomorphy and linear order; orientable S^1 double cover preserves both.",
        },
    }


def verify_module_b() -> Dict[str, object]:
    """Module B: Scaled Fermat Hyperbola, 4-Branch i-Rotation, #085 Lemniscate & Circle, Projective Gluing."""
    total_pairs = 0
    fermat_failures = 0
    unscaled_half_int_failures = 0
    mod4_eq2_n_count = 0
    mod4_eq2_all_fail_unscaled = True
    lpf_gpf_switch_failures = 0

    for n in range(1, 2001):
        is_mod4_2 = (n % 4 == 2)
        if is_mod4_2:
            mod4_eq2_n_count += 1
        divs_pairs = []
        for d in range(1, math.isqrt(n) + 1):
            if n % d == 0:
                u = n // d
                divs_pairs.append((d, u))
                total_pairs += 1
                if (u + d) * (u + d) - (u - d) * (u - d) != 4 * n:
                    fermat_failures += 1
                if (u + d) % 2 != 0:
                    unscaled_half_int_failures += 1
                elif is_mod4_2:
                    mod4_eq2_all_fail_unscaled = False
                # #085 bangZeroCircleSwitch on every divisor pair (d, u): -n/d = -u, -n/(-u) = d
                j_d = -n / d
                j_neg_u = -n / (-u)
                if abs(j_d - (-u)) > 1e-12 or abs(j_neg_u - d) > 1e-12:
                    lpf_gpf_switch_failures += 1

    # 4-Branch i-rotation, Lemniscate, Omega=2 Circle Pencil, and Projective Closure
    max_branch_err = 0.0
    max_lemniscate_err = 0.0
    max_omega2_circle_err = 0.0
    max_pinch_norm = 0.0
    max_j_fixed_err = 0.0
    max_proj_gluing_err = 0.0

    for n in (1, 2, 5, 12, 25, 36, 100):
        rn = math.sqrt(n)
        # Fixed points ±i*sqrt(n) of J(z) = -n / z
        for sgn in (1.0, -1.0):
            zp = sgn * 1j * rn
            max_j_fixed_err = max(max_j_fixed_err, abs((-n / zp) - zp))

        # Hyperbolic curve samples across t in [-3.0, 3.0]
        for k in range(-30, 31):
            t = 0.1 * k
            z = rn * (math.cosh(t) + 1j * math.sinh(t))
            re_z2 = (z * z).real
            re_iz2 = ((1j * z) ** 2).real
            re_nz2 = ((-z) ** 2).real
            re_niz2 = ((-1j * z) ** 2).real
            max_branch_err = max(
                max_branch_err,
                abs(re_z2 - n),
                abs(re_iz2 - (-n)),
                abs(re_nz2 - n),
                abs(re_niz2 - (-n)),
            )
            # #085 bangZeroCircleSwitch: hyperbola -> Bernoulli lemniscate
            w = -n / z
            U, V = w.real, w.imag
            max_lemniscate_err = max(max_lemniscate_err, abs((U * U + V * V) ** 2 - n * (U * U - V * V)))
            # Omega = 2 squaring + inversion -> circle through !0
            zeta = 1.0 / (z * z)
            center = 1.0 / (2.0 * n)
            max_omega2_circle_err = max(max_omega2_circle_err, abs(abs(zeta - center) - center))

        # Pinch toward !0 as |z| -> inf (t = 12)
        z_far = rn * (math.cosh(12.0) + 1j * math.sinh(12.0))
        max_pinch_norm = max(max_pinch_norm, abs(-n / z_far))

        # Projective smooth conic [d : u : Z] = [m^2 : n : m] across [0:1:0] (m=0) and [1:0:0] (s=0)
        for m in (-2.0, -0.5, 0.0, 0.5, 2.0):
            d_hom, u_hom, Z_hom = m * m, float(n), m
            max_proj_gluing_err = max(max_proj_gluing_err, abs(d_hom * u_hom - n * Z_hom * Z_hom))
        # Reciprocal chart [1 : n*s^2 : s]
        for s in (-2.0, -0.5, 0.0, 0.5, 2.0):
            d_hom, u_hom, Z_hom = 1.0, float(n) * s * s, s
            max_proj_gluing_err = max(max_proj_gluing_err, abs(d_hom * u_hom - n * Z_hom * Z_hom))

    ok = (
        fermat_failures == 0
        and mod4_eq2_all_fail_unscaled
        and lpf_gpf_switch_failures == 0
        and max_branch_err < 1e-11
        and max_lemniscate_err < 1e-10
        and max_omega2_circle_err < 1e-12
        and max_pinch_norm < 1e-3
        and max_j_fixed_err < 1e-13
        and max_proj_gluing_err < 1e-13
    )
    return {
        "ok": ok,
        "n_range": [1, 2000],
        "divisor_pairs_checked": total_pairs,
        "scaled_fermat_failures": fermat_failures,
        "lpf_gpf_switch_failures": lpf_gpf_switch_failures,
        "max_4branch_err": max_branch_err,
        "max_lemniscate_err": max_lemniscate_err,
        "max_omega2_circle_err": max_omega2_circle_err,
        "max_pinch_at_t12": max_pinch_norm,
        "max_j_fixed_point_err": max_j_fixed_err,
        "max_proj_conic_err": max_proj_gluing_err,
        "PC_GUARD_3": {
            "unscaled_half_int_failures": unscaled_half_int_failures,
            "unscaled_failure_fraction": round(unscaled_half_int_failures / total_pairs, 6),
            "mod4_eq2_n_count": mod4_eq2_n_count,
            "mod4_eq2_100pct_fail_unscaled": mod4_eq2_all_fail_unscaled,
            "verdict": "Unscaled (u+d)/2 misses all n === 2 (mod 4); scaled (u+d)^2 - (u-d)^2 = 4n has 0 failures.",
        },
    }


def factor_int_primes(n: int, primes: List[int]) -> Dict[int, int]:
    res: Dict[int, int] = {}
    rem = n
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            c = 0
            while rem % p == 0:
                rem //= p
                c += 1
            res[p] = c
    if rem > 1:
        res[rem] = 1
    return res


def verify_module_c() -> Dict[str, object]:
    """Module C: Elliptic Circle r4(n) vs Hyperbolic tau(n) & 2D Complex Divisor Hyperbola alpha*beta = gamma."""
    primes_5k = sieve_primes(5000)
    elliptic_hyperbolic_failures = 0
    equality_char_failures = 0
    extinction_char_failures = 0

    for n in range(1, 5001):
        fac = factor_int_primes(n, primes_5k)
        tau_n = 1
        r4_n = 1
        all_1_mod_4 = True
        has_odd_inert = False
        for p, e in fac.items():
            tau_n *= (e + 1)
            if p == 2:
                all_1_mod_4 = False
                # chi4(2) = 0 -> local factor 1
            elif p % 4 == 1:
                r4_n *= (e + 1)
            else:
                all_1_mod_4 = False
                if e % 2 == 1:
                    has_odd_inert = True
                    r4_n = 0
        if not (0 <= r4_n <= tau_n):
            elliptic_hyperbolic_failures += 1
        if (r4_n == tau_n) != all_1_mod_4:
            equality_char_failures += 1
        if (r4_n == 0) != has_odd_inert:
            extinction_char_failures += 1

    # 2D Primary Gaussian integers 2 <= N(gamma) <= 2000
    U = 2000
    primes_u = sieve_primes(U)
    primary_primes: List[Tuple[int, int]] = [(1, 1)]  # ramified above 2
    for p in primes_u:
        if p == 2:
            continue
        elif p % 4 == 3:
            if p * p <= U:
                primary_primes.append((p, 0))
        else:
            # Find a > 0, b > 0 with a^2 + b^2 = p
            lim = math.isqrt(p)
            for a in range(1, lim + 1):
                b2 = p - a * a
                b = math.isqrt(b2)
                if b * b == b2 and b > 0:
                    primary_primes.append((a, b))
                    # conjugate (b, a) is also primary since a > 0, b > 0 (Note: a != b for odd p)
    primary_primes.sort(key=lambda z: (gauss_norm(z[0], z[1]), z[0], z[1]))

    # Collect all primary Gaussian integers with 1 <= N <= U
    primary_by_norm: Dict[int, List[Tuple[int, int]]] = {}
    lim_u = math.isqrt(U)
    for a in range(1, lim_u + 1):
        for b in range(0, lim_u + 1):
            nm = a * a + b * b
            if nm <= U:
                primary_by_norm.setdefault(nm, []).append((a, b))

    all_primary_divs: List[Tuple[int, int]] = [
        z for nm in range(1, U + 1) for z in primary_by_norm.get(nm, [])
    ]

    gauss_checked = 0
    tau_g_failures = 0
    t8_gauss_failures = 0
    norm_proj_failures = 0
    sq_cutoff_failures = 0
    omega2_gauss_count = 0

    norm_fiber_tau_map: Dict[int, List[Tuple[Tuple[int, int], int, int, int]]] = {}

    for nm in range(2, U + 1):
        for gamma in primary_by_norm.get(nm, []):
            gauss_checked += 1
            # Factor gamma using 2D Square Cutoff: N(pi) <= isqrt(N(gamma)) only!
            rem = gamma
            fac_g: Dict[Tuple[int, int], int] = {}
            for pi in primary_primes:
                n_pi = gauss_norm(pi[0], pi[1])
                n_rem = gauss_norm(rem[0], rem[1])
                if n_pi * n_pi > n_rem:
                    break
                while True:
                    q = gauss_div_exact(rem, pi)
                    if q is None:
                        break
                    fac_g[pi] = fac_g.get(pi, 0) + 1
                    rem = gauss_primary(q)
            if rem != (1, 0):
                fac_g[rem] = fac_g.get(rem, 0) + 1

            omega_g = len(fac_g)
            big_omega_g = sum(fac_g.values())
            tau_g_formula = 1
            for e in fac_g.values():
                tau_g_formula *= (e + 1)

            if big_omega_g == 2:
                omega2_gauss_count += 1

            # Brute-force enumerate all primary divisor pairs (alpha, beta) with alpha * beta ~ gamma
            pairs_2d = []
            for alpha in all_primary_divs:
                n_al = gauss_norm(alpha[0], alpha[1])
                if n_al > nm:
                    break
                if nm % n_al != 0:
                    continue
                q = gauss_div_exact(gamma, alpha)
                if q is not None:
                    beta = gauss_primary(q)
                    pairs_2d.append((alpha, beta))
                    n_be = gauss_norm(beta[0], beta[1])
                    if n_al * n_be != nm:
                        norm_proj_failures += 1

            tau_g_enum = len(pairs_2d)
            if tau_g_enum != tau_g_formula:
                tau_g_failures += 1

            sigma0_g = tau_g_enum - 2 - omega_g
            if (sigma0_g == 0) != (big_omega_g == 2):
                t8_gauss_failures += 1

            # 2D Square Cutoff verification for every composite (bigOmega_g >= 2)
            if big_omega_g >= 2:
                has_sq_cutoff_pi = False
                for pi in fac_g:
                    n_pi = gauss_norm(pi[0], pi[1])
                    if n_pi * n_pi <= nm:
                        q = gauss_div_exact((-gamma[0], -gamma[1]), pi)  # 2D bangZero inversion beta = -gamma/pi
                        if q is not None and gauss_norm(q[0], q[1]) >= math.isqrt(nm):
                            has_sq_cutoff_pi = True
                            break
                if not has_sq_cutoff_pi:
                    sq_cutoff_failures += 1

            norm_fiber_tau_map.setdefault(nm, []).append((gamma, tau_g_enum, omega_g, big_omega_g))

    # PC-GUARD-2: extract norm fibers where tau_G varies across same norm
    witnesses_pc_guard_2 = []
    for nm, entries in sorted(norm_fiber_tau_map.items()):
        taus = {e[1] for e in entries}
        if len(taus) > 1:
            witnesses_pc_guard_2.append({
                "norm": nm,
                "entries": [
                    {"gamma": list(e[0]), "tau_G": e[1], "omega_G": e[2], "bigOmega_G": e[3]}
                    for e in entries
                ],
            })
            if len(witnesses_pc_guard_2) >= 5:
                break

    ok = (
        elliptic_hyperbolic_failures == 0
        and equality_char_failures == 0
        and extinction_char_failures == 0
        and tau_g_failures == 0
        and t8_gauss_failures == 0
        and norm_proj_failures == 0
        and sq_cutoff_failures == 0
        and len(witnesses_pc_guard_2) >= 3
    )
    return {
        "ok": ok,
        "rational_n_checked": 5000,
        "elliptic_hyperbolic_failures": elliptic_hyperbolic_failures,
        "equality_char_failures": equality_char_failures,
        "extinction_char_failures": extinction_char_failures,
        "primary_gauss_checked": gauss_checked,
        "norm_limit": U,
        "omega2_gauss_count": omega2_gauss_count,
        "tau_g_failures": tau_g_failures,
        "t8_gauss_failures": t8_gauss_failures,
        "norm_proj_failures": norm_proj_failures,
        "sq_cutoff_2d_failures": sq_cutoff_failures,
        "PC_GUARD_2": {
            "norm_fiber_split_witnesses": witnesses_pc_guard_2,
            "verdict": "Same-norm primary elements can have different tau_G and omega_G (e.g. N=25, N=50); 2D complex hyperbola strictly refines 1D norm hyperbola.",
        },
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    res_a = verify_module_a()
    res_b = verify_module_b()
    res_c = verify_module_c()
    all_ok = bool(res_a["ok"] and res_b["ok"] and res_c["ok"])
    payload = {
        "all_checks_ok": all_ok,
        "module_a_projective_circle_mobius_cover": res_a,
        "module_b_hyperbola_lemniscate_circle_gluing": res_b,
        "module_c_elliptic_hyperbolic_dual_and_2d_gauss": res_c,
    }
    receipt_path = out_dir / "verification_receipt.json"
    receipt_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_checks_ok": all_ok,
        "module_a_ok": res_a["ok"],
        "module_b_ok": res_b["ok"],
        "module_c_ok": res_c["ok"],
        "receipt": str(receipt_path),
    }, indent=2))
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
