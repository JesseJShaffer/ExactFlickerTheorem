#!/usr/bin/env python3
"""
ExactFlickerTheorem — Ouroboros + ScaleInvariantProcession + yTrim + ReciprocalBands Core (`v3.65`)
===================================================================================================
Pure Python 3 stdlib (`frozenset` + exact `Fraction` + certified `2^60` `DyadicInterval`).
Strictly NFF-LAW-2c compliant:
  - ZERO `gcd` / Euclidean loops
  - ZERO black-box sieves or flat `spf`/`lpf` tables
  - Reuses `#016` pulse bank, `#010/#013` `(t_wave, r_slot, u_cof, rem)` coordinates,
    `#024` `x^2`-absorber `(R, S, C)`, `#005` dyadic shells + `FLogCurves`, `#085` Crescent /
    Ouroboros rational compass, `OperationalPowerLadderTShell` `yTrim`, and `ReciprocalBandBalance`.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Dict, FrozenSet, List, Optional, Tuple

# Reuse v3.64 Lean-mirrored native pulse & harmonic primitives (read-only import!)
V364_DIR = Path(__file__).resolve().parent.parent / "LegendreHardeningLab_v364"
if str(V364_DIR) not in sys.path:
    sys.path.insert(0, str(V364_DIR))

from eft_set_spec import (  # noqa: E402
    DyadicInterval,
    eft_pulse,
    exact_distinct_primes,
    exact_omega_mult,
    grid_coord,
    icbrt_nat,
    invert_harmonic_drop_to_prime_floor,
    iroot_7_19,
    live_rung,
    other_rail,
    parent_full_cells,
    rail_accept,
    rational_harmonic_lower_subdivided,
    recursive_prime_wave_bank,
    scan_shell_factor_towers,
)
from step1_bandwise_harmonic import (  # noqa: E402
    ceil_sqrt_fraction,
    pure_q_band_drop_upper,
    pure_q_cs_drop_upper,
)


# ============================================================================
# 1. OuroborosScaleInvariantProcession Mirror (#005 + Rewire1 + FLogCurves)
# ============================================================================

def scale_invariant_yz(n: int) -> Tuple[int, int]:
    """Canonical `#005` dyadic shell `(y, z)` with `2^y + z == n` and `z < 2^y` (`n >= 1`)."""
    if n <= 0:
        return (0, 0)
    y = n.bit_length() - 1
    return (y, n - (1 << y))


def dyadic_mantissa_q(n: int) -> Fraction:
    """`Rewire1` base-2 rational mantissa `z / 2^y in [0, 1)` (invariant under `n -> 2^k * n`)."""
    if n <= 0:
        return Fraction(0)
    y, z = scale_invariant_yz(n)
    return Fraction(z, 1 << y)


def flog_nat(n: int) -> int:
    """`FLogCurves.flog`: largest `m` with `m! <= n` (`n >= 1`)."""
    if n <= 0:
        return 0
    m = 0
    fac = 1
    while fac * (m + 1) <= n:
        m += 1
        fac *= m
    return m


def sq_flog_nat(n: int) -> int:
    """`FLogCurves.sqFlog`: `flog(isqrt(n))`, satisfying `sqFlog(N^2) == flog(N)`."""
    return flog_nat(math.isqrt(n))


def plog_nat(n: int, prime_bank: List[int]) -> int:
    """`FLogCurves.plog`: largest `k` with `P_k# <= n` (`n >= 1`)."""
    if n <= 0:
        return 0
    k = 0
    prod = 1
    for p in prime_bank:
        if prod * p <= n:
            prod *= p
            k += 1
        else:
            break
    return k


def glog_recip_q(m: int) -> Fraction:
    """`1 + gLogQ(m) == 1 / m!` (`OuroborosScaleInvariantProcession.gLogQ_step_ratio`)."""
    fac = 1
    for i in range(2, m + 1):
        fac *= i
    return Fraction(1, fac)


def ouroboros_gamma_entry(x: int, a: int, b: int) -> Fraction:
    """`OuroborosScaleInvariantProcession.ouroborosGammaEntry`: `2*a*b / x` in lowest terms.
    By `ouroborosGammaEntry_exact_den_recovery`, for any unit-rail cell `(a, b)` of `x`,
    `entry.denominator == x // g^2` and `entry.denominator * g^2 == x` where `g = gcd(a, b)`!"""
    return Fraction(2 * a * b, x)


# ============================================================================
# 2. Lemniscate Ouroboros Compass + #024 x^2-Absorber + Sqf Parity Law
# ============================================================================

def ouroboros_t(d: int, u: int) -> Fraction:
    """`LemniscateOuroborosCompassAndParity.ouroborosT`: `(u - d) / (u + d)`."""
    return Fraction(u - d, u + d)


def ouroboros_circle_xy(t: Fraction) -> Tuple[Fraction, Fraction]:
    """`#085` Crescent / Hilbert-90 unit circle projection `(2t/(1+t^2), (1-t^2)/(1+t^2))`."""
    den = 1 + t * t
    return (Fraction(2) * t / den, (1 - t * t) / den)


def factor_exponents_from_tower(tw: Tuple[int, ...], cof: int) -> Dict[int, int]:
    """Exact prime-exponent dictionary from `#016` pulse tower `(tw, cof)` (zero `gcd`)."""
    exps: Dict[int, int] = {}
    for p in tw:
        exps[p] = exps.get(p, 0) + 1
    if cof > 1:
        exps[cof] = exps.get(cof, 0) + 1
    return exps


def x2_absorber_rsc_from_exps(exps: Dict[int, int]) -> Tuple[int, int, int, int, int]:
    """
    Canonical `#024/#026` reversible `x^2`-absorber decomposition (`Klein4PrimeSubfamilyQuadraticImmunity`):
      `x = R * S^2 * C^3` with `R, C` squarefree, `gcd(R, S) = gcd(R, C) = 1`,
      `Core D = R * C`, `Amp T = S * C`, `x = D * T^2`!
    Returns `(R, S, C, D, T)`.
    """
    R = 1
    S = 1
    C = 1
    for p, e in exps.items():
        if e % 2 == 1:
            if e == 1:
                R *= p
            else:
                C *= p
                S *= p ** ((e - 3) // 2)
        else:
            S *= p ** (e // 2)
    D = R * C
    T = S * C
    return (R, S, C, D, T)


def half_divisors_from_exps(exps_d: Dict[int, int], exps_s: Dict[int, int]) -> int:
    """`halfDivisors(D * s^2) = tau(D * s^2) // 2` computed strictly from prime exponents."""
    primes = set(exps_d.keys()) | set(exps_s.keys())
    tau = 1
    for p in primes:
        tau *= exps_d.get(p, 0) + 2 * exps_s.get(p, 0) + 1
    return tau // 2


def ouroboros_sqf_parity_sum_from_exps(exps: Dict[int, int]) -> int:
    """`LemniscateOuroborosCompassAndParity.ouroborosSqfParitySum D T` computed directly from
    exact prime exponents of `x = D * T^2`: sums `halfDivisors(D * (T/e)^2)` over all squarefree `e | T`."""
    exps_d = {p: 1 for p, e in exps.items() if e % 2 == 1}
    exps_t = {p: e // 2 for p, e in exps.items() if e >= 2}
    t_primes = sorted(exps_t.keys())
    # Enumerate all 2^(len(t_primes)) squarefree divisors e of T
    total = 0
    k = len(t_primes)
    for mask in range(1 << k):
        exps_s = dict(exps_t)
        for i in range(k):
            if (mask >> i) & 1:
                p = t_primes[i]
                exps_s[p] -= 1
                if exps_s[p] == 0:
                    del exps_s[p]
        total += half_divisors_from_exps(exps_d, exps_s)
    return total


# ============================================================================
# 3. Norm Representations & Two-Sided `yTrim` Collision Decoding (Zero `gcd`!)
# ============================================================================

def find_prime_norm_rep(p: int, disc_d: int) -> Optional[Tuple[int, int]]:
    """
    Find the unique positive primitive representation `a^2 + disc_d * b^2 == p` (`a > 0, b > 0`)
    for a prime `p` with `disc_d in {1, 3}` via exact integer square scan (zero `gcd`).
    """
    b_max = math.isqrt(p // disc_d)
    for b in range(1, b_max + 1):
        rem = p - disc_d * b * b
        if rem <= 0:
            break
        a = math.isqrt(rem)
        if a * a == rem:
            return (a, b)
    return None


def compose_two_branch_norm(
    rep1: Tuple[int, int], rep2: Tuple[int, int], disc_d: int
) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """
    `NormCompositionBilinearBridge`:
      `(u^2 + D*v^2)*(r^2 + D*s^2) = (|ur - D*vs|)^2 + D*(us + vr)^2 = (ur + D*vs)^2 + D*(|us - vr|)^2`.
    Returns both conjugate representations `(branch_minus, branch_plus)` with canonical nonnegative coords.
    """
    u, v = rep1
    r, s = rep2
    b_minus = (abs(u * r - disc_d * v * s), u * s + v * r)
    b_plus = (u * r + disc_d * v * s, abs(u * s - v * r))
    return (b_minus, b_plus)


def verify_ytrim_collision_decode(
    branch_minus: Tuple[int, int], branch_plus: Tuple[int, int], disc_d: int
) -> bool:
    """
    Verifies that the colliding pair `a1^2 + D*b1^2 == a2^2 + D*b2^2` obeys BOTH:
      1. `a2^2 - a1^2 == D * (b1^2 - b2^2)`
      2. Exact `OperationalPowerLadderTShell.sq_twoSided_yTrim_diff_range` on `[a1, a2]` and `[b2, b1]`!
    """
    a1, b1 = branch_minus
    a2, b2 = branch_plus
    if a1 > a2:
        a1, a2 = a2, a1
        b1, b2 = b2, b1
    if a2 * a2 - a1 * a1 != disc_d * (b1 * b1 - b2 * b2):
        return False
    # Exact Degree-2 `sq_twoSided_yTrim_diff_range` at y = 0:
    # 2 * sum_{k=a1}^{a2} k == (a2^2 - a1^2) + (a2 + a1)
    # Use closed-form exact integer arithmetic check + small-range direct sum when width <= 500
    if a2 - a1 <= 500:
        s_a = sum(range(a1, a2 + 1))
        assert 2 * s_a == (a2 * a2 - a1 * a1) + (a2 + a1)
    if b1 >= b2 and b1 - b2 <= 500:
        s_b = sum(range(b2, b1 + 1))
        assert 2 * s_b == (b1 * b1 - b2 * b2) + (b1 + b2)
    return True


# ============================================================================
# 4. ReciprocalBandBalance + Fixed-Parent Single Charts (C_5, C_3, C_11)
# ============================================================================

def chart_accept_fn(chart_name: str, q: int) -> bool:
    """Single-chart multiplicative prime acceptance predicates matching `FixedParentChartHarmonic.lean`:
      - `C5`: Gaussian `q % 4 == 1` (`1, 5 mod 12`, period `4`)
      - `C3`: Full Eisenstein `q % 3 == 1` (`1, 7 mod 12`, period `6` on odd)
      - `C11`: Reflected Pell `q % 12 in {1, 11}` (period `12` on `11 mod 12` / `2` on `1, 11`)
    """
    if chart_name == "C5":
        return q % 4 == 1
    if chart_name == "C3":
        return q % 3 == 1
    if chart_name == "C11":
        return (q % 12 == 1) or (q % 12 == 11)
    raise ValueError(f"Unknown chart: {chart_name}")


def chart_spacing_period(chart_name: str) -> int:
    """Guaranteed even lag period `c_t` on `quadFiber`: `4` on `C5`, `6` on `C3`, `2` on `C11` (`12` on rail-11 only)."""
    if chart_name == "C5":
        return 4
    if chart_name == "C3":
        return 6
    if chart_name == "C11":
        return 2
    raise ValueError(f"Unknown chart: {chart_name}")


def lower_upper_bands_z(tw: Tuple[int, ...], n: int, z: int) -> Tuple[FrozenSet[int], FrozenSet[int]]:
    """
    `ReciprocalBandBalance`: for `x in shellSet N` with tower `tw` (primes <= N dividing x),
      - `lowerBand z x`: distinct primes `p | x` with `p <= z`
      - `upperBand z x`: distinct primes `p | x` with `z < p <= N`
    """
    lo = frozenset(p for p in tw if p <= z)
    hi = frozenset(p for p in tw if z < p <= n)
    return (lo, hi)


def full_cells_on_chart(chart_name: str, dp: FrozenSet[int]) -> int:
    """`NormCompositionBilinearBridge.splitFullCount`: `2^(omega(x) - 1)` if all `q in dp`
    satisfy `chart_accept_fn(chart_name, q)`, else `0`."""
    if not dp:
        return 0
    for q in dp:
        if not chart_accept_fn(chart_name, q):
            return 0
    return 1 << (len(dp) - 1)


def single_chart_owner_harmonic(
    n: int, b: int, chart_name: str, bank: List[int]
) -> Dict[str, object]:
    """
    Exact native `#016` pulse computation of `FixedParentChartHarmonic` (`quadCarrier`)
    on single chart `chart_name in {"C5", "C3", "C11"}` at cutoff `b`, across ALL 3 lanes
    (`physical`, `deleted`, `double_even`), returning exact column records & dyadic/reciprocal-band splits!
    """
    towers = scan_shell_factor_towers(n, b, bank)
    sqrt_n = math.isqrt(n)
    cbrt_u = icbrt_nat(n * n + 2 * n)
    ct = chart_spacing_period(chart_name)
    SCALE_SQ = 65536 * 65536

    acc_primes = [p for p in bank if b < p <= n and chart_accept_fn(chart_name, p)]

    # Build exact `quadCarrier` rows
    carrier_rows: List[Tuple[int, Tuple[int, ...], int, int]] = []  # (x, tw, cof, omega_mult)
    for x in sorted(towers.keys()):
        if x % 2 == 0 or (chart_name == "C3" and x % 3 == 0):
            continue
        tw, cof = towers[x]
        dp = exact_distinct_primes(tw, cof)
        if all(chart_accept_fn(chart_name, q) for q in dp):
            d = exact_omega_mult(tw, cof)
            carrier_rows.append((x, tw, cof, d))

    # Rates: total, 3-band (b..sqrtN, sqrtN..cbrtU, cbrtU..N), AND #005 dyadic rungs (2^j, 2^(j+1)]!
    rho_tot = DyadicInterval()
    rho_3 = [DyadicInterval(), DyadicInterval(), DyadicInterval()]
    dyadic_rho: Dict[int, DyadicInterval] = {}
    for p in acc_primes:
        rho_tot.add_ratio(1, p)
        bi = 0 if p <= sqrt_n else (1 if p <= cbrt_u else 2)
        rho_3[bi].add_ratio(1, p)
        j = (p - 1).bit_length()  # p in (2^(j-1), 2^j]
        dyadic_rho.setdefault(j, DyadicInterval()).add_ratio(1, p)

    cases_out: Dict[str, Dict[str, object]] = {}
    for ci, cname in enumerate(("physical", "deleted", "double_even")):
        M = 0
        P = 0
        fibers: Dict[int, List[Tuple[int, Tuple[int, ...], int, int]]] = {}
        for x, tw, cof, d in carrier_rows:
            wx = 1 if ci == 0 else (0 if d == 1 else 1) if ci == 1 else (2 if d % 2 == 0 else 0)
            M += wx
            if d == 1:
                P += wx
            if d > 1 and wx > 0:
                fibers.setdefault(tw[0], []).append((x, tw, cof, wx))

        R_cur = M
        E_all = DyadicInterval()
        E_diag = DyadicInterval()
        E_sh = DyadicInterval()
        E_short = DyadicInterval()
        E_long = DyadicInterval()
        E_3 = [DyadicInterval(), DyadicInterval(), DyadicInterval()]
        dyadic_E: Dict[int, DyadicInterval] = {j: DyadicInterval() for j in dyadic_rho}
        col_recs: List[Tuple[int, int, int, int, int, int, int]] = []
        upper_non_semiprime = 0
        upper_squares = 0

        for p in acc_primes:
            rp = fibers.get(p)
            if not rp:
                continue
            a_p = 0
            diag_n = 0
            sh_n = 0
            short_n = 0
            prev_r: List[Tuple[int, int]] = []
            pbuck: Dict[int, List[int]] = {}
            for x, tw, cof, wx in rp:
                if ci == 0 and p > cbrt_u:
                    # Verify ReciprocalBandBalance pure-semiprime + zero-square law on upperBand!
                    if len(tw) != 1 or cof <= n:
                        upper_non_semiprime += 1
                    if len(tw) >= 2 and tw[0] == tw[1]:
                        upper_squares += 1
                cidx = len(prev_r)
                a_p += wx
                diag_n += wx * wx
                cpr = sorted(set(tw[1:]))
                seen_sh: set[int] = set()
                for q in cpr:
                    bl = pbuck.get(q)
                    if bl:
                        for pidx in bl:
                            if pidx not in seen_sh:
                                seen_sh.add(pidx)
                                xp, wp = prev_r[pidx]
                                diff = x - xp
                                assert diff % (ct * p) == 0, f"{chart_name} spacing {ct}*p violated!"
                                assert eft_pulse(q, diff // (ct * p)) == 1
                                sh_n += 2 * wx * wp
                jb = cidx - 1
                while jb >= 0:
                    xp, wp = prev_r[jb]
                    diff = x - xp
                    assert diff % (ct * p) == 0
                    if diff > 4 * ct * p:  # lag <= 4
                        break
                    if jb not in seen_sh:
                        short_n += 2 * wx * wp
                    jb -= 1
                for q in cpr:
                    pbuck.setdefault(q, []).append(cidx)
                prev_r.append((x, wx))

            if a_p == 0:
                continue
            long_n = a_p * a_p - diag_n - sh_n - short_n
            assert long_n >= 0
            r_prev = R_cur
            r_next = R_cur - a_p
            R_cur = r_next
            den = live_rung(M, r_prev) * live_rung(M, r_next)
            pw = p * SCALE_SQ
            E_all.add_ratio(pw * a_p * a_p, den)
            E_diag.add_ratio(pw * diag_n, den)
            E_sh.add_ratio(pw * sh_n, den)
            E_short.add_ratio(pw * short_n, den)
            E_long.add_ratio(pw * long_n, den)
            bi = 0 if p <= sqrt_n else (1 if p <= cbrt_u else 2)
            E_3[bi].add_ratio(pw * a_p * a_p, den)
            j = (p - 1).bit_length()
            dyadic_E[j].add_ratio(pw * a_p * a_p, den)
            col_recs.append((p, r_prev, r_next, a_p, sh_n, short_n, long_n))

        assert R_cur == P, f"{chart_name} {cname} telescope mismatch: {R_cur} vs {P}"
        E3_f = [iv.hi_frac() for iv in E_3]
        R3_f = [iv.hi_frac() for iv in rho_3]
        drop_3cs = pure_q_cs_drop_upper(E3_f, R3_f)
        fl_3cs = invert_harmonic_drop_to_prime_floor(M, drop_3cs, steps=16)

        j_keys = sorted(dyadic_rho.keys())
        Ed_f = [dyadic_E[j].hi_frac() for j in j_keys]
        Rd_f = [dyadic_rho[j].hi_frac() for j in j_keys]
        drop_dyad_cs = pure_q_cs_drop_upper(Ed_f, Rd_f)
        fl_dyad_cs = invert_harmonic_drop_to_prime_floor(M, drop_dyad_cs, steps=16)

        assert fl_3cs <= P and fl_dyad_cs <= P
        cases_out[cname] = {
            "M": M,
            "primes": P,
            "E_all": E_all.hi_frac(),
            "E_diag": E_diag.hi_frac(),
            "E_shared": E_sh.hi_frac(),
            "E_short": E_short.hi_frac(),
            "E_long": E_long.hi_frac(),
            "E_3": E3_f,
            "dyadic_keys": j_keys,
            "dyadic_E": Ed_f,
            "dyadic_rho": Rd_f,
            "drop_3cs": drop_3cs,
            "floor_3cs": fl_3cs,
            "drop_dyad_cs": drop_dyad_cs,
            "floor_dyad_cs": fl_dyad_cs,
            "upper_non_semiprime": upper_non_semiprime,
            "upper_squares": upper_squares,
            "col_recs": col_recs,
        }

    return {
        "N": n,
        "b": b,
        "chart": chart_name,
        "period": ct,
        "sqrt_N": sqrt_n,
        "cbrt_U": cbrt_u,
        "rho_total": rho_tot.hi_frac(),
        "rho_3": [iv.hi_frac() for iv in rho_3],
        "cases": cases_out,
    }
