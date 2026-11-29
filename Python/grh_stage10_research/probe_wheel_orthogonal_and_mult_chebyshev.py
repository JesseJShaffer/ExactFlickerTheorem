#!/usr/bin/env python3
"""Gate G0 exact integer/rational oracle for:
1. G2.65 WheelOrthogonalSplitEngine (nuAdmWheel, orthogonal split, wheelProjZ mul formula)
2. G2.66 MultiplicativeChebyshevLogFreeEngine (P_m#, L_m, Q_m, 5-species split, W-rough/smooth, Euler pincer)
"""

import json
import math
from fractions import Fraction
from pathlib import Path

OUT_JSON = Path(__file__).with_suffix(".json")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def primes_up_to(m: int) -> list[int]:
    return [p for p in range(2, m + 1) if is_prime(p)]


def nat_log(p: int, m: int) -> int:
    if p < 2 or m < p:
        return 0
    k = 0
    val = 1
    while val * p <= m:
        val *= p
        k += 1
    return k


def primorial_up_to(m: int) -> int:
    res = 1
    for p in primes_up_to(m):
        res *= p
    return res


def lcm_anchor_up_to(m: int) -> int:
    res = 1
    for n in range(1, m + 1):
        res = math.lcm(res, n)
    return res


def lcm_anchor_rough(w: int, m: int) -> int:
    res = 1
    for n in range(1, m + 1):
        if math.gcd(n, w) == 1:
            res = math.lcm(res, n)
    return res


def lcm_anchor_smooth(w: int, m: int) -> int:
    res = 1
    for p in primes_up_to(m):
        if w % p == 0:
            res *= p ** nat_log(p, m)
    return res


def primorial_rough(w: int, m: int) -> int:
    res = 1
    for p in primes_up_to(m):
        if w % p != 0:
            res *= p
    return res


def five_species_split(m: int) -> dict[str, int]:
    sqa = ca = sqb = sqaca = sqbca = 1
    for p in primes_up_to(m):
        e = nat_log(p, m)
        if p * p <= m:
            sqa *= p
        if p ** 3 <= m:
            ca *= p
        if p ** 5 <= m:
            sqaca *= p
        sqb_exp = max(0, (e // 2) - 1)
        sqbca_exp = max(0, ((e - 1) // 2) - 2)
        sqb *= p ** sqb_exp
        sqbca *= p ** sqbca_exp
    return {
        "SQA": sqa,
        "CA": ca,
        "SQB": sqb,
        "SQACA": sqaca,
        "SQBCA": sqbca,
        "prod": sqa * ca * sqb * sqaca * sqbca,
    }


def euler_pincer_num(d: int) -> int:
    fd = math.factorial(d)
    return sum(fd // math.factorial(j) for j in range(d + 1))


def euler_lo_den(d: int) -> int:
    return math.factorial(d)


def euler_hi_num(d: int) -> int:
    return d * euler_pincer_num(d) + 1


def euler_hi_den(d: int) -> int:
    return d * math.factorial(d)


def log_free_lower(d: int, a: int, b: int, x: int) -> bool:
    return (euler_hi_num(d) ** a) < (x ** b) * (euler_hi_den(d) ** a)


def log_free_upper(d: int, a: int, b: int, x: int) -> bool:
    return (x ** b) * (euler_lo_den(d) ** a) < (euler_pincer_num(d) ** a)


def nu_adm_wheel(w: int, e: int) -> int:
    return sum(
        1
        for a in range(w)
        if math.gcd(a, w) == 1 and math.gcd((e + w - a) % w, w) == 1
    )


def finite_conv(g: list[int | Fraction], h: list[int | Fraction], e: int):
    return sum(g[n] * h[e - n] for n in range(e + 1))


def check_wheel_orthogonal() -> dict:
    nu_prime_pow_checks = 0
    for p in (2, 3, 5, 7):
        for e in (1, 2, 3):
            pe = p ** e
            for target in range(pe + 5):
                expected = (p ** (e - 1)) * ((p - 1) if target % p == 0 else (p - 2))
                got = nu_adm_wheel(pe, target)
                assert got == expected, f"nuAdmWheel({pe}, {target})={got} != {expected}"
                nu_prime_pow_checks += 1

    crt_checks = 0
    for w1, w2 in ((6, 5), (24, 5), (30, 7), (8, 15), (1, 30), (0, 5)):
        for target in range(max(1, w1 * w2) + 5):
            assert nu_adm_wheel(w1 * w2, target) == nu_adm_wheel(w1, target) * nu_adm_wheel(w2, target)
            crt_checks += 1

    split_checks = 0
    mul_checks = 0
    for w, t_blocks in ((6, 20), (24, 8), (30, 10), (120, 4)):
        length = t_blocks * w
        # Deterministic w-rough prime indicator plus general integer test function
        f_rough = [1 if (is_prime(n) and math.gcd(n, w) == 1) else 0 for n in range(length)]
        f_gen = [((n * n + 3 * n + 1) % 7) - 3 for n in range(length)]
        for f, is_rough in ((f_rough, True), (f_gen, False)):
            class_sum = [sum(f[k * w + a] for k in range(t_blocks)) for a in range(w)]
            proj_z = [class_sum[n % w] for n in range(length)]
            resid_z = [t_blocks * f[n] - proj_z[n] for n in range(length)]
            proj_q = [Fraction(proj_z[n], t_blocks) for n in range(length)]
            resid_q = [Fraction(f[n]) - proj_q[n] for n in range(length)]

            # Periodic orthogonality & support lock
            assert sum(proj_z[n] * resid_z[n] for n in range(length)) == 0
            for a in range(w):
                assert sum(resid_z[k * w + a] for k in range(t_blocks)) == 0
            if is_rough:
                for n in range(length):
                    if math.gcd(n, w) != 1:
                        assert proj_z[n] == 0 and resid_z[n] == 0

            # Orthogonal split for sample targets E < length
            sample_targets = list(range(0, min(length, 2 * w + 5))) + [length - 1]
            for e in sample_targets:
                lhs_z = (t_blocks ** 2) * finite_conv(f, f, e)
                rhs_z = (
                    finite_conv(proj_z, proj_z, e)
                    + 2 * finite_conv(proj_z, resid_z, e)
                    + finite_conv(resid_z, resid_z, e)
                )
                assert lhs_z == rhs_z
                lhs_q = finite_conv([Fraction(x) for x in f], [Fraction(x) for x in f], e)
                rhs_q = (
                    finite_conv(proj_q, proj_q, e)
                    + 2 * finite_conv(proj_q, resid_q, e)
                    + finite_conv(resid_q, resid_q, e)
                )
                assert lhs_q == rhs_q
                split_checks += 1

            # Exact wheel-multiple closed form E = K * W
            max_k = (length - 1) // w
            for k in range(max_k + 1):
                lhs_mul = finite_conv(proj_z, proj_z, k * w)
                rhs_mul = (k + 1) * (class_sum[0] ** 2) + k * sum(
                    class_sum[a] * class_sum[w - a] for a in range(1, w)
                )
                assert lhs_mul == rhs_mul
                mul_checks += 1

    return {
        "nu_prime_pow_checks": nu_prime_pow_checks,
        "crt_checks": crt_checks,
        "split_checks": split_checks,
        "mul_checks": mul_checks,
    }


def check_mult_chebyshev() -> dict:
    species_checks = 0
    rough_checks = 0
    invariance_checks = 0
    checkpoints = {}

    for m in range(0, 201):
        p_m = primorial_up_to(m)
        l_m = lcm_anchor_up_to(m)
        assert l_m % p_m == 0
        q_m = l_m // p_m
        sp = five_species_split(m)
        assert q_m == sp["prod"], f"m={m}: Q_m={q_m} != {sp['prod']}"
        species_checks += 1

        for w in (0, 1, 2, 6, 30, 120, 210, 720, 5040):
            lr = lcm_anchor_rough(w, m)
            ls = lcm_anchor_smooth(w, m)
            pr = primorial_rough(w, m)
            assert math.gcd(lr, ls) == 1
            assert l_m == lr * ls, f"m={m}, w={w}: {l_m} != {lr} * {ls}"
            assert lr % pr == 0
            rough_checks += 1

        assert lcm_anchor_rough(30, m) == lcm_anchor_rough(120, m) == lcm_anchor_rough(720, m)
        assert lcm_anchor_smooth(30, m) == lcm_anchor_smooth(120, m) == lcm_anchor_smooth(720, m)
        assert lcm_anchor_rough(210, m) == lcm_anchor_rough(5040, m)
        assert lcm_anchor_smooth(210, m) == lcm_anchor_smooth(5040, m)
        invariance_checks += 1

        if m in (10, 30, 100, 120):
            # Integer floor/ceil bracket around psi(m) = log(L_m) at depth 10
            a_lo = int(math.floor(math.log(l_m)))
            a_hi = a_lo + 1
            assert log_free_lower(10, a_lo, 1, l_m)
            assert log_free_upper(10, a_hi, 1, l_m)
            checkpoints[str(m)] = {
                "Q_m": q_m,
                "species": [sp["SQA"], sp["CA"], sp["SQB"], sp["SQACA"], sp["SQBCA"]],
                "depth10_bracket": [a_lo, a_hi],
                "psi_float": round(math.log(l_m), 6),
            }

    pincer_checks = 0
    for d in range(1, 21):
        n_d, ld = euler_pincer_num(d), euler_lo_den(d)
        hn_d, hd_d = euler_hi_num(d), euler_hi_den(d)
        n_n, ln_n = euler_pincer_num(d + 1), euler_lo_den(d + 1)
        hn_n, hd_n = euler_hi_num(d + 1), euler_hi_den(d + 1)
        assert n_d * hd_d < hn_d * ld
        assert n_d * ln_n < n_n * ld
        assert hn_n * hd_d < hn_d * hd_n
        assert Fraction(hn_d, hd_d) - Fraction(hn_n, hd_n) == Fraction(1, d * (d + 1) * math.factorial(d + 1))
        pincer_checks += 1

    # Check multiplicative-to-additive bracket transport for L_m = P_m# * Q_m and L_m^(rough) * L_m^(smooth)
    mul_transport_checks = 0
    for m in (30, 60, 100):
        l_m = lcm_anchor_up_to(m)
        p_m = primorial_up_to(m)
        q_m = l_m // p_m
        a1 = int(math.floor(10 * math.log(p_m)))
        a2 = int(math.floor(10 * math.log(q_m)))
        b1 = int(math.ceil(10 * math.log(p_m)))
        b2 = int(math.ceil(10 * math.log(q_m)))
        assert log_free_lower(10, a1, 10, p_m)
        assert log_free_lower(10, a2, 10, q_m)
        assert log_free_lower(10, a1 + a2, 10, l_m)
        assert log_free_upper(10, b1, 10, p_m)
        assert log_free_upper(10, b2, 10, q_m)
        assert log_free_upper(10, b1 + b2, 10, l_m)
        mul_transport_checks += 1

    return {
        "species_checks": species_checks,
        "rough_checks": rough_checks,
        "invariance_checks": invariance_checks,
        "pincer_checks": pincer_checks,
        "mul_transport_checks": mul_transport_checks,
        "checkpoints": checkpoints,
    }


def main() -> None:
    wheel_res = check_wheel_orthogonal()
    cheb_res = check_mult_chebyshev()
    payload = {
        "all_checks_ok": True,
        "wheel_orthogonal": wheel_res,
        "mult_chebyshev": cheb_res,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
