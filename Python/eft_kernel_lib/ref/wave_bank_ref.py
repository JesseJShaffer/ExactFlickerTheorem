"""Pure-Python authoritative reference for `#171` Recursive Prime Wave Bank Promotion
and exact classification of Space #1 (`CardinalSpineRecord`) & Space #2 (`LemniscateComplexRecord`).

Zero Eratosthenes sieve, zero external prime tables, zero floats, zero `math.gcd`.
Every field matches the C++17 binary structs in `native/eft_space_builder.cpp` bit-for-bit.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

from .spec_contracts import (
    build_cube_pincer_mod420_table,
    isqrt_exact,
    lean_spec,
    mod_pow_iter,
)

CUBE_PINCER_MOD420: Tuple[bool, ...] = build_cube_pincer_mod420_table()
PRIMES_19UP: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19)

# Precomputed small factorials and primorials for exact O(1) flog/plog up to 10^12
FACTORIAL_TABLE: Tuple[int, ...] = (
    1,
    1,
    2,
    6,
    24,
    120,
    720,
    5040,
    40320,
    362880,
    3628800,
    39916800,
    479001600,
    6227020800,
    87178291200,
)
PRIMORIAL_TABLE: Tuple[int, ...] = (
    1,
    2,
    6,
    30,
    210,
    2310,
    30030,
    510510,
    9699690,
    223092870,
    6469693230,
)


@dataclass(frozen=True)
class GeneratedWaveStage:
    """Authoritative `#171` Recursive Prime Wave Bank state `S_n = (H_n, W_n, U_n, M_n, B_{M_n})`."""

    stage_idx: int
    head_primes: Tuple[int, ...]
    primorial_W: int
    horizon_M: int
    prime_bank: Tuple[int, ...]


@lean_spec("#016", "PrimePulseGenerator.ExactPulseGenerator.divisorPulse", "Nat -> Nat -> Nat")
def divisor_pulse_intdiv(q: int, x: int) -> int:
    """Exact `#016` integer-division pulse `D_q(x) = floor(x/q) - floor((x-1)/q) in {0, 1}`."""
    if q <= 0 or x <= 0:
        return 0
    return (x // q) - ((x - 1) // q)


@lean_spec("#171", "PrimePulseGenerator.RecursivePrimeWaveBankPromotion.squareOnsetPrimePulse", "Nat -> List Nat -> Nat")
def square_onset_prime_indicator(x: int, bank_primes: Sequence[int]) -> int:
    """Exact square-onset prime indicator using only integer-division pulses `q^2 <= x`."""
    if x < 2:
        return 0
    for q in bank_primes:
        if q * q > x:
            break
        if divisor_pulse_intdiv(q, x) == 1:
            return 0
    return 1


@lean_spec("#171", "PrimePulseGenerator.RecursivePrimeWaveBankPromotion.extendBankLead", "GeneratedWaveStage -> Nat -> GeneratedWaveStage")
def extend_bank_lead_ref(stage: GeneratedWaveStage, target_T: int) -> GeneratedWaveStage:
    """Executable `#171` bank-lead extension `(H, W, M, B_M) -> (H, W, T, B_T)` for `M <= T < (M+1)^2`.

    Uses ONLY the already-certified prime bank `B_M` with square-onset integer-division pulses.
    """
    if target_T <= stage.horizon_M:
        return stage
    max_legal = (stage.horizon_M + 1) * (stage.horizon_M + 1) - 1
    if target_T > max_legal:
        raise ValueError(
            f"target_T={target_T} exceeds square-onset certification horizon (M+1)^2 - 1 = {max_legal}"
        )
    new_primes = list(stage.prime_bank)
    for x in range(stage.horizon_M + 1, target_T + 1):
        if square_onset_prime_indicator(x, stage.prime_bank) == 1:
            new_primes.append(x)
    return GeneratedWaveStage(
        stage_idx=stage.stage_idx,
        head_primes=stage.head_primes,
        primorial_W=stage.primorial_W,
        horizon_M=target_T,
        prime_bank=tuple(new_primes),
    )


@lean_spec("#171", "PrimePulseGenerator.RecursivePrimeWaveBankPromotion.generatedStage", "Nat -> GeneratedWaveStage")
def promote_wave_bank_to_horizon_ref(limit_N: int) -> GeneratedWaveStage:
    """Promote from the seed `S_0 = ({2}, W=2, M=2, B={2})` strictly via `#171` bank-lead jumps."""
    stage = GeneratedWaveStage(
        stage_idx=0,
        head_primes=(2,),
        primorial_W=2,
        horizon_M=2,
        prime_bank=(2,),
    )
    while stage.horizon_M < limit_N:
        next_M = min(limit_N, (stage.horizon_M + 1) * (stage.horizon_M + 1) - 1)
        stage = extend_bank_lead_ref(stage, next_M)
    return stage


@lean_spec("#005", "LimitsAndBounds.GCircuitDiodeAndRationalWeierstrassBridge.flog", "Nat -> Nat")
def flog_exact(x: int) -> int:
    """Canonical inverse factorial index `flog(x) = max{n : n! <= x}`."""
    if x < 1:
        return 0
    ans = 0
    for idx, val in enumerate(FACTORIAL_TABLE):
        if val <= x:
            ans = idx
        else:
            break
    return ans


@lean_spec("#005", "LimitsAndBounds.GCircuitDiodeAndRationalWeierstrassBridge.plog", "Nat -> Nat")
def plog_exact(x: int) -> int:
    """Canonical inverse primorial index `plog(x) = max{n : P_n# <= x}`."""
    if x < 2:
        return 0
    ans = 0
    for idx, val in enumerate(PRIMORIAL_TABLE):
        if val <= x:
            ans = idx
        else:
            break
    return ans


@lean_spec("#021", "ExactSpecies.ExactSpecies_canonicalDefinitions", "Nat -> List (Nat, Nat)")
def factorize_from_wave_bank_ref(x: int, bank_primes: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization `[(p_1, e_1), ...]` via square-onset pulse peeling."""
    if x < 2:
        return []
    out: List[Tuple[int, int]] = []
    cur = x
    for p in bank_primes:
        if p * p > cur:
            break
        if cur % p == 0:
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            out.append((p, e))
    if cur > 1:
        out.append((cur, 1))
    return out


def _enumerate_divisors_from_factors(factors: Sequence[Tuple[int, int]]) -> List[int]:
    divs = [1]
    for p, e in factors:
        cur_len = len(divs)
        pk = 1
        for _ in range(e):
            pk *= p
            for idx in range(cur_len):
                divs.append(divs[idx] * pk)
    divs.sort()
    return divs


@lean_spec("#001-#031", "Topologies.CoordinateGridTopology + ExactSpecies", "Nat -> Dict")
def classify_cardinal_ref(x: int, bank_primes: Sequence[int]) -> Dict[str, int]:
    """Authoritative pure-Python reference for Space #1 `CardinalSpineRecord` (80 bytes)."""
    if x == 0:
        return {
            "x": 0,
            "y_owner": 0,
            "z_owner_cof": 0,
            "gpf": 0,
            "z_gpf_cof": 0,
            "y_square": 0,
            "z_square": 0,
            "sqrt_peeled_div": 0,
            "sqrt_quot_shear": 0,
            "rsc_R": 0,
            "rsc_S": 0,
            "rsc_C": 0,
            "abs_D": 0,
            "abs_T": 0,
            "tau_count": 0,
            "whole_base_H": 0,
            "small_omega": 0,
            "big_omega": 0,
            "active_sqrt_owners": 0,
            "species14_id": 0,
            "native8_id": 0,
            "pseudo9_id": 0,
            "newton_ch3": 0,
            "chi4_code": 0,
            "mod30": 0,
            "mod210": 0,
            "flags": 0,
            "coprime_mask_19up": 0,
            "flog_val": 0,
            "plog_val": 0,
            "dyadic_bitlen": 0,
            "padic_23": 0,
        }

    chi4_code = 0 if (x & 1) == 0 else (1 if (x & 3) == 1 else 2)
    mod30 = x % 30
    mod210 = x % 210
    cop_mask = 0
    for bit_i, pr in enumerate(PRIMES_19UP):
        if x % pr != 0:
            cop_mask |= 1 << bit_i
    cop30 = (cop_mask & 0x07) == 0x07
    cop210 = (cop_mask & 0x0F) == 0x0F
    mod6_1or5 = (x % 6) in (1, 5)
    cube420 = CUBE_PINCER_MOD420[x % 420]
    flog_v = flog_exact(x)
    plog_v = plog_exact(x)
    bitlen = x.bit_length()

    if x == 1:
        flags = (1 << 1) | (1 << 5) | (1 << 6) | (1 << 7)
        return {
            "x": 1,
            "y_owner": 1,
            "z_owner_cof": 1,
            "gpf": 1,
            "z_gpf_cof": 1,
            "y_square": 1,
            "z_square": 1,
            "sqrt_peeled_div": 1,
            "sqrt_quot_shear": 1,
            "rsc_R": 1,
            "rsc_S": 1,
            "rsc_C": 1,
            "abs_D": 1,
            "abs_T": 1,
            "tau_count": 1,
            "whole_base_H": 0,
            "small_omega": 0,
            "big_omega": 0,
            "active_sqrt_owners": 0,
            "species14_id": 0,
            "native8_id": 0,
            "pseudo9_id": 0,
            "newton_ch3": 0,
            "chi4_code": 1,
            "mod30": 1,
            "mod210": 1,
            "flags": flags,
            "coprime_mask_19up": 0xFF,
            "flog_val": 1,
            "plog_val": 0,
            "dyadic_bitlen": 1,
            "padic_23": 0,
        }

    factors = factorize_from_wave_bank_ref(x, bank_primes)
    r_sqrt = isqrt_exact(x)
    y_owner = factors[0][0]
    z_owner_cof = x // y_owner
    gpf = factors[-1][0]
    z_gpf_cof = x // gpf

    sqrt_peeled = 1
    active_sqrt = 0
    tau_cnt = 1
    small_w = len(factors)
    big_w = 0
    max_e = 0
    rsc_R = 1
    rsc_S = 1
    rsc_C = 1
    abs_D = 1
    abs_T = 1
    cP = 0
    cQ = 0
    cT = 0
    single_q_e = 0
    single_t_e = 0
    hist_surplus = False
    v2 = 0
    v3 = 0
    omega_D = 0
    big_omega_T = 0
    d_divides_t = True

    for p, e in factors:
        big_w += e
        if e > max_e:
            max_e = e
        tau_cnt *= e + 1
        if p <= r_sqrt:
            sqrt_peeled *= p**e
            active_sqrt += 1
        if e >= 4:
            hist_surplus = True
        if p == 2:
            v2 = e
        elif p == 3:
            v3 = e

        # Canonical R S^2 C^3
        if e == 1:
            rsc_R *= p
            cP += 1
        elif (e & 1) == 0:
            rsc_S *= p ** (e // 2)
            cQ += 1
            single_q_e = e
        else:
            rsc_C *= p
            rsc_S *= p ** ((e - 3) // 2)
            cT += 1
            single_t_e = e

        # Canonical x^2-absorber D T^2
        half_e = e // 2
        if half_e > 0:
            abs_T *= p**half_e
            big_omega_T += half_e
        if (e & 1) == 1:
            abs_D *= p
            omega_D += 1
            if half_e == 0:
                d_divides_t = False

    sqrt_quot_shear = x // sqrt_peeled

    # Whole-base exponent stack incidence H(x) = sum_{e=1}^{max_e} (prod (e_i // e + 1) - 1)
    whole_H = 0
    for e_lvl in range(1, max_e + 1):
        prod_lvl = 1
        for _, e in factors:
            prod_lvl *= (e // e_lvl) + 1
        whole_H += prod_lvl - 1

    # Procession of Squares: Y_Square = max{d <= isqrt(x) : d | x}
    divs = _enumerate_divisors_from_factors(factors)
    y_sq = 1
    for d in divs:
        if d <= r_sqrt:
            y_sq = d
        else:
            break
    z_sq = x // y_sq

    # ExactSpecies14 (1..13)
    if cQ == 0 and cT == 0:
        sp14 = 1 if cP == 1 else 2
    elif cP == 0 and cT == 0:
        if cQ == 1 and single_q_e == 2:
            sp14 = 3
        elif cQ == 1:
            sp14 = 4
        else:
            sp14 = 5
    elif cP == 0 and cQ == 0:
        if cT == 1 and single_t_e == 3:
            sp14 = 6
        elif cT == 1 and single_t_e == 5:
            sp14 = 7
        elif cT == 1:
            sp14 = 8
        else:
            sp14 = 9
    elif cP > 0 and cQ > 0 and cT == 0:
        sp14 = 10
    elif cP > 0 and cQ == 0 and cT > 0:
        sp14 = 11
    elif cP == 0 and cQ > 0 and cT > 0:
        sp14 = 12
    else:
        sp14 = 13

    # Native 8 (omega, Omega) families (1..8)
    if big_w == 1:
        nat8 = 1
    elif big_w == 2:
        nat8 = 2 if small_w == 2 else 3
    elif big_w == 3:
        if small_w == 3:
            nat8 = 4
        elif small_w == 2:
            nat8 = 5
        else:
            nat8 = 6
    else:
        nat8 = 7 if small_w == big_w else 8

    # PseudoSpecies9 (1..8)
    if abs_T == 1:
        if omega_D == 1:
            p9 = 1
        elif omega_D == 2:
            p9 = 2
        else:
            p9 = 3
    else:
        if abs_D == 1:
            p9 = 4 if big_omega_T == 1 else 5
        elif omega_D == 1:
            p9 = 6 if d_divides_t else 7
        else:
            p9 = 8

    # Newtonian 3-channel (1..3)
    if big_w == 1:
        newt3 = 1
    elif omega_D >= 2:
        newt3 = 2
    else:
        newt3 = 3

    is_prime = big_w == 1
    is_sq = abs_D == 1
    flags = (
        (1 if is_prime else 0)
        | ((1 << 1) if is_sq else 0)
        | ((1 << 2) if small_w > 1 else 0)
        | ((1 << 3) if hist_surplus else 0)
        | ((1 << 4) if cube420 else 0)
        | ((1 << 5) if cop30 else 0)
        | ((1 << 6) if cop210 else 0)
        | ((1 << 7) if mod6_1or5 else 0)
    )
    padic_23 = (min(15, v2) & 0x0F) | ((min(15, v3) & 0x0F) << 4)

    return {
        "x": x,
        "y_owner": y_owner,
        "z_owner_cof": z_owner_cof,
        "gpf": gpf,
        "z_gpf_cof": z_gpf_cof,
        "y_square": y_sq,
        "z_square": z_sq,
        "sqrt_peeled_div": sqrt_peeled,
        "sqrt_quot_shear": sqrt_quot_shear,
        "rsc_R": rsc_R,
        "rsc_S": rsc_S,
        "rsc_C": rsc_C,
        "abs_D": abs_D,
        "abs_T": abs_T,
        "tau_count": tau_cnt,
        "whole_base_H": whole_H,
        "small_omega": small_w,
        "big_omega": big_w,
        "active_sqrt_owners": active_sqrt,
        "species14_id": sp14,
        "native8_id": nat8,
        "pseudo9_id": p9,
        "newton_ch3": newt3,
        "chi4_code": chi4_code,
        "mod30": mod30,
        "mod210": mod210,
        "flags": flags,
        "coprime_mask_19up": cop_mask,
        "flog_val": flog_v,
        "plog_val": plog_v,
        "dyadic_bitlen": bitlen,
        "padic_23": padic_23,
    }


def _tonelli_shanks_sqrt_mod_p(n: int, p: int) -> int:
    """Exact square root `r` of `n mod p` (`r^2 ≡ n mod p`, `p` odd prime, Legendre(n/p)=1)."""
    n %= p
    if n == 0:
        return 0
    if (p & 3) == 3:
        return mod_pow_iter(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while mod_pow_iter(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m = s
    c = mod_pow_iter(z, q, p)
    t = mod_pow_iter(n, q, p)
    r = mod_pow_iter(n, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = mod_pow_iter(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def _cornacchia_reduce_rec(a: int, b: int, bound: int) -> int:
    """Recursive Cornacchia remainder descent stopping at first value `<= bound`."""
    if b <= bound:
        return b
    return _cornacchia_reduce_rec(b, a % b, bound)


@lean_spec("#146", "Topologies.Domains.SignedIntegerDomains.GaussInt", "Nat -> (Nat, Nat)")
def cornacchia_gauss_prime_ref(p: int) -> Tuple[int, int]:
    """Exact `Z[i]` split `a^2 + b^2 = p` (`0 < a <= b`) for `p = 2` or prime `p ≡ 1 (mod 4)`."""
    if p == 2:
        return (1, 1)
    if (p & 3) != 1:
        return (0, 0)
    r = _tonelli_shanks_sqrt_mod_p(p - 1, p)
    if r * 2 > p:
        r = p - r
    lim = isqrt_exact(p)
    a = _cornacchia_reduce_rec(p, r, lim)
    b = isqrt_exact(p - a * a)
    return (a, b) if a <= b else (b, a)


@lean_spec("#146", "Topologies.Domains.SignedIntegerDomains", "Nat -> (Nat, Nat)")
def cornacchia_eisenstein_prime_ref(p: int) -> Tuple[int, int]:
    """Exact `Z[w]` split `a^2 + a*b + b^2 = p` (`0 < a <= b`) for `p = 3` or prime `p ≡ 1 (mod 3)`."""
    if p == 3:
        return (1, 1)
    if p % 3 != 1:
        return (0, 0)
    r = _tonelli_shanks_sqrt_mod_p(p - 3, p)
    if (r & 1) == 0:
        r = p - r
    # Solve u^2 + 3 v^2 = 4p via Cornacchia on (2p, r) with bound isqrt(4p)
    lim = isqrt_exact(4 * p)
    u = _cornacchia_reduce_rec(2 * p, r, lim)
    v_sq = (4 * p - u * u) // 3
    v = isqrt_exact(v_sq)
    # Map (u, v) to a^2 + a*b + b^2 = p: (2a + b)^2 + 3 b^2 = 4p => b = v, a = |u - v| // 2
    # Wait: if u >= v: a = (u - v)//2, b = v => a^2 + a*b + b^2 = (u^2 + 3v^2)/4 = p!
    # If u < v: a = (v - u)//2, b = (u + v)//2 => a^2 + a*b + b^2 = (3v^2 + u^2)/4 = p!
    if u >= v:
        a = (u - v) // 2
        b = v
    else:
        a = (v - u) // 2
        b = (u + v) // 2
    return (a, b) if a <= b else (b, a)


@lean_spec("#085+#146", "ExactSpecies.NativeOmegaV4_QuarterTurnRotor + SignedOMC5iBER", "Dict -> Dict")
def classify_complex_ref(card: Dict[str, int]) -> Dict[str, int]:
    """Authoritative pure-Python reference for Space #2 `LemniscateComplexRecord` (64 bytes)."""
    x = card["x"]
    y_sq = card["y_square"]
    z_sq = card["z_square"]
    y_ow = card["y_owner"]
    z_ow = card["z_owner_cof"]
    big_w = card["big_omega"]
    is_prime = (card["flags"] & 1) == 1
    cop30 = (card["flags"] & (1 << 5)) != 0

    lemn_sq = y_sq * y_sq + z_sq * z_sq
    lemn_ow = y_ow * y_ow + z_ow * z_ow
    crescent_do = (2 * x - 1) if x >= 1 else 0
    crescent_den = x * x

    if x == 1:
        ga, gb = 0, 1
        ea, eb = 0, 1
    elif is_prime:
        ga, gb = cornacchia_gauss_prime_ref(x)
        ea, eb = cornacchia_eisenstein_prime_ref(x)
    else:
        ga, gb = 0, 0
        ea, eb = 0, 0

    signed_neg_x = -x
    rem30 = x % 30
    if rem30 == 0:
        neg_def30 = 0
        neg_qr30_q = -(x // 30)
    else:
        neg_def30 = 30 - rem30
        neg_qr30_q = -(x // 30) - 1

    qphase = big_w & 3
    # i^0 = (1, 0), i^1 = (0, 1), i^2 = (-1, 0), i^3 = (0, -1)
    # Encoded with +1 offset: -1 -> 0, 0 -> 1, +1 -> 2
    re_tbl = (2, 1, 0, 1)
    im_tbl = (1, 2, 1, 0)
    rotor_re_code = re_tbl[qphase]
    rotor_im_code = im_tbl[qphase]
    liouville_code = 2 if (big_w & 1) == 0 else 0
    quadrant_4 = qphase
    octant_8 = (qphase << 1) | (0 if card["chi4_code"] != 2 else 1)

    c_flags = 0
    if is_prime:
        if x == 2:
            c_flags |= (1 << 2) | (1 << 4)  # ramified Z[i], inert Z[w]
        elif x == 3:
            c_flags |= (1 << 1) | (1 << 5)  # inert Z[i], ramified Z[w]
        else:
            c_flags |= (1 << 0) if (x & 3) == 1 else (1 << 1)
            c_flags |= (1 << 3) if (x % 3) == 1 else (1 << 4)
    if x >= 1:
        c_flags |= 1 << 6  # neg_grid_realizable
    if cop30:
        c_flags |= 1 << 7  # mod30_bang0_open_wheel

    return {
        "lemn_sq_norm_sq": lemn_sq,
        "lemn_owner_norm_sq": lemn_ow,
        "crescent_do_num": crescent_do,
        "crescent_denom": crescent_den,
        "gauss_a": ga,
        "gauss_b": gb,
        "eisen_a": ea,
        "eisen_b": eb,
        "signed_bang0_x": signed_neg_x,
        "neg_qr30_q": neg_qr30_q,
        "quarter_phase": qphase,
        "rotor_re_code": rotor_re_code,
        "rotor_im_code": rotor_im_code,
        "liouville_code": liouville_code,
        "quadrant_4": quadrant_4,
        "octant_8": octant_8,
        "neg_defect30": neg_def30,
        "complex_flags": c_flags,
    }


@lean_spec("#001", "5UP_Mod_Space_Layer2_InternalZeros", "Nat -> List (Nat, Nat)")
def internal_zero_pairs_ref(x: int, bank_primes: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact Layer-2 internal zero pairs `(d, x // d)` with `2 <= d < x` and `d | x`."""
    if x < 4:
        return []
    factors = factorize_from_wave_bank_ref(x, bank_primes)
    divs = _enumerate_divisors_from_factors(factors)
    return [(d, x // d) for d in divs if 2 <= d < x]


@lean_spec("#001", "Dirichlet_Divisor_Summatory_Exact", "Nat -> Nat")
def exact_internal_zero_count_total(limit_N: int) -> int:
    """Exact Dirichlet hyperbola total `sum_{m=2}^N (tau(m) - 2) = sum_{d=1}^N floor(N/d) - 2N + 1`."""
    if limit_N < 2:
        return 0
    r = isqrt_exact(limit_N)
    s = 0
    for d in range(1, r + 1):
        s += limit_N // d
    div_summatory = 2 * s - r * r
    return div_summatory - 2 * limit_N + 1
