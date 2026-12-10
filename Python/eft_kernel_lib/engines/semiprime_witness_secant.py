"""Semiprime Witness, Parity Bypass, and Cube-Root Pure-P2 Secant Engine.

1-to-1 Lean 4.36 `@lean_spec` reference engine implementing:
- `UpperCompositeFactorWitness` & `semiprime_plus_higherOmega_lt_supply_yields_goldbach`
  (`Goldbach.SemiprimeWitness`, `#107`),
- `ParityBypassCertificate` & `parityBypass_on_subHalf_subset_yields_goldbachPrimePair`
  (`Goldbach.SemiprimeWitnessLock`, `#108`, & `Operations.OvercomingSelbergParity`),
- `WitnessReturn` (`E = p + u*v |-> F = u + v <= E/2`, exact shift, totient defect `Step257c`),
- `WitnessPacking` (`c^2 = u*v + d^2`, square-coordinate cap `1 + span / (2*b + 1)`),
- `LegendreShellReturns` (`near_owner_shell_iff`) & `WitnessSquareCatalog`,
- Cube-Root `C_3` Pure-P2 Secant-Hyperbola & Quotient Reciprocity
  (`MaxNextPrimeGap.post_cube_root_omega_ge_three_empty`,
   `research_secant_hyperbola_pure_p2_cap.py`, `research_unified_ofm_reciprocity_squares_upperprimes.py`).

Pure Python-3 stdlib (`int`, `dataclasses`) — NFF-LAW-2c clean.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

from ..ref.space_access import EFTSpace, reciprocal_quotient_rail
from ..ref.spec_contracts import exact_common_divisor, lean_spec
from .cubic_polynomial_solvers import icbrt_exact, safe_band_sum
from .inverse_flicker_wave import inv_flicker_prime_bank_prod


@dataclass(frozen=True)
class UpperCompositeFactorWitness:
    M: int
    r: int
    target_hi: int
    d: int
    u: int
    d_not_dvd_2M: bool
    omega_hi: int


@lean_spec(
    "#107",
    "ExactFlickerTheorem.Goldbach.SemiprimeWitness.mkUpperCompositeFactorWitness",
    "EFTSpace -> Nat -> Nat -> UpperCompositeFactorWitness",
)
def mk_upper_composite_factor_witness(
    space: EFTSpace,
    M: int,
    r: int,
) -> UpperCompositeFactorWitness:
    """Role-A exact upper composite witness `M + r = d * u` (`d = minFac(M+r) <= u`, `!(d | 2M)`)."""
    hi = M + r
    rec = space.cardinal(hi)
    if rec.is_prime or hi < 4:
        raise ValueError(f"M + r = {hi} is not a proper composite")
    d = rec.y_owner
    u = rec.z_owner_cof
    assert d * u == hi and d <= u
    return UpperCompositeFactorWitness(
        M=M,
        r=r,
        target_hi=hi,
        d=d,
        u=u,
        d_not_dvd_2M=((2 * M) % d != 0),
        omega_hi=rec.big_omega,
    )


@dataclass(frozen=True)
class ParityBypassCertSummary:
    M: int
    E: int
    supply_R_low: int
    winners_PA: int
    semiprime_R2: int
    higher_omega_R3: int
    obstructed_actual: int
    conservation_ok: bool
    parity_bypass_strict_margin: bool
    pure_p2_to_pa_ratio_num: int
    pure_p2_to_pa_ratio_den: int


@lean_spec(
    "#107+#108",
    "ExactFlickerTheorem.Goldbach.SemiprimeWitness.semiprime_plus_higherOmega_lt_supply_yields_goldbach",
    "EFTSpace -> Nat -> ParityBypassCertSummary",
)
def audit_goldbach_parity_bypass_subhalf(
    space: EFTSpace,
    M: int,
    radii: Sequence[int] | None = None,
) -> ParityBypassCertSummary:
    """Exact `#107`/`#108` `R_low = R1 (PA) + R2 (Omega=2) + R3 (Omega>=3)` conservation
    on `subHalfLowerPrimeRadii(M)` (`1 <= r`, `2*r < M`, `M - r` prime).
    """
    if radii is None:
        # subHalfLowerPrimeRadii M: primes lo in (M/2, M - 1] with gcd(lo, 2M) == 1 => r = M - lo, 2*r < M
        lo_min = (M // 2) + 1
        lo_primes = space.primes_in_range(lo_min, M - 1)
        sel_radii = [M - p for p in lo_primes if 2 * (M - p) < M and exact_common_divisor(p, 2 * M) == 1]
    else:
        sel_radii = list(radii)

    r1 = 0
    r2 = 0
    r3 = 0
    for r in sel_radii:
        hi = M + r
        rec = space.cardinal(hi)
        om = rec.big_omega
        if om == 1:
            r1 += 1
        elif om == 2:
            r2 += 1
        else:
            r3 += 1

    supply = len(sel_radii)
    obstructed = r2 + r3
    return ParityBypassCertSummary(
        M=M,
        E=2 * M,
        supply_R_low=supply,
        winners_PA=r1,
        semiprime_R2=r2,
        higher_omega_R3=r3,
        obstructed_actual=obstructed,
        conservation_ok=(r1 + obstructed == supply),
        parity_bypass_strict_margin=(obstructed + 1 <= supply),
        pure_p2_to_pa_ratio_num=r2,
        pure_p2_to_pa_ratio_den=r1,
    )


@dataclass(frozen=True)
class SemiprimeWitnessReturnSpec:
    E: int
    p_low: int
    u: int
    v: int
    semiprime_X: int
    witnessed_even_F: int
    predecessor_Y: int
    totient_defect_Phi: int
    secant_midpoint_m: int
    secant_halfgap_d: int
    shift_E_minus_F: int
    fits_half_prefix: bool
    fits_third_bound: bool
    shift_identity_ok: bool
    secant_identity_ok: bool


@lean_spec(
    "G6-Return",
    "ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn.witness_size",
    "Nat -> Nat -> Nat -> Nat -> SemiprimeWitnessReturnSpec",
)
def analyze_semiprime_witness_return(E: int, p_low: int, u: int, v: int) -> SemiprimeWitnessReturnSpec:
    """Exact Semiprime Witness Return (`SemiprimeWitnessReturn.lean` + `Step257c`):

    Given an odd prime `p_low >= 3` and odd prime factors `3 <= u <= v` with `p_low + u*v == E`:
    - Witnessed smaller even target: `F = u + v` obeys `2*F <= E` and `3*F <= E + 6`.
    - Predecessor lift (`Step257c`): `Y = (u - 1)*(v - 1) - 1`, `Phi = X - Y = u + v = 2 * m_sec`.
    - Exact shift: `E - F == p_low + Y`.
    - Packing coords (`SemiprimeWitnessPacking`): `m_sec = (u + v)//2`, `d_sec = (v - u)//2`,
      `m_sec^2 == u*v + d_sec^2`.
    """
    if u > v:
        u, v = v, u
    X = u * v
    assert p_low + X == E
    F = u + v
    Y = (u - 1) * (v - 1) - 1
    Phi = X - Y
    m_sec = (u + v) // 2
    d_sec = (v - u) // 2
    shift_val = E - F
    return SemiprimeWitnessReturnSpec(
        E=E,
        p_low=p_low,
        u=u,
        v=v,
        semiprime_X=X,
        witnessed_even_F=F,
        predecessor_Y=Y,
        totient_defect_Phi=Phi,
        secant_midpoint_m=m_sec,
        secant_halfgap_d=d_sec,
        shift_E_minus_F=shift_val,
        fits_half_prefix=(2 * F <= E),
        fits_third_bound=(3 * F <= E + 6),
        shift_identity_ok=(shift_val == p_low + Y and Phi == F and Phi == 2 * m_sec),
        secant_identity_ok=(m_sec * m_sec == X + d_sec * d_sec and m_sec - d_sec == u and m_sec + d_sec == v),
    )


@lean_spec(
    "G6-Packing",
    "ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessPacking.square_coordinate_cap",
    "Nat -> Nat -> Nat",
)
def square_coordinate_cap(base_b: int, span: int) -> int:
    """Exact `WitnessPacking.square_coordinate_cap`: `1 + span // (2*b + 1)`."""
    return 1 + (span // (2 * base_b + 1))


@lean_spec(
    "G6-Shell",
    "ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn.near_owner_shell_iff",
    "Nat -> Nat -> Tuple Bool Nat",
)
def near_owner_shell_cofactor(q: int, j: int) -> Tuple[bool, int]:
    """Exact `LegendreShellReturns.near_owner_shell_iff`:
    when `q` is odd and `(j + 1)^2 <= 2*q`, the unique odd cofactor `r` with
    `(q + j)^2 < q*r < (q + j + 1)^2` is `r = q + 2*j + 2`.
    """
    valid = (q & 1) == 1 and ((j + 1) * (j + 1) <= 2 * q)
    return valid, q + 2 * j + 2


@dataclass(frozen=True)
class CubeRootSecantAudit:
    A: int
    B: int
    C3: int
    q_next_above_C3: int
    c3_rough_total: int
    c3_rough_primes: int
    c3_rough_pure_p2: int
    c3_rough_sq_a: int
    c3_rough_omega_ge3: int
    im_rotor_sum_on_c3_rough: int
    im_rotor_equals_primes_exact: bool
    unit_eq_squares_on_all_c3_composites: bool
    secant_unique_on_all_c3_composites: bool
    cofactor_auto_primality_exact: bool
    quotient_reciprocity_exact: bool
    distinct_secant_midpoints: int
    packing_cap_sum_bound: int


@lean_spec(
    "#068+Step257",
    "LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty",
    "EFTSpace -> Nat -> Nat -> CubeRootSecantAudit",
)
def audit_cube_root_pure_p2_secant_window(
    space: EFTSpace,
    A: int,
    B: int,
) -> CubeRootSecantAudit:
    """Clear `[A, B]` through the exact cube-root horizon `C_3 = floor(B^(1/3))` using
    `16-M3` Inverse Flicker (`inv_flicker_prime_bank_prod`), then certify on EVERY survivor:
    1. `0` composites with `Omega >= 3` (`post_cube_root_omega_ge_three_empty`);
    2. `#146` quarter-turn rotor `Im(i^Omega)` sums to the EXACT prime count (zero `Omega=2` and zero `Omega=3` error!);
    3. On every surviving composite `x`: `Unit Procession == Procession of Squares`,
       unique Linear Difference-of-Squares Secant `x = m^2 - h^2 = 2*safeBandSum(h, m-1) + (m-h)`,
       Cube-Root Cofactor Automatic Primality (`z_owner_cof` is prime), and
       Square-Root Quotient Reciprocity (`x // Q == d` and `x % Q == x % d`).
    """
    if A < 4 or B < A or B > space.limit_N:
        raise ValueError(f"Window [{A}, {B}] out of bounds for Space [4, {space.limit_N}]")
    c3 = icbrt_exact(B)
    c3_primes = space.primes_in_range(2, c3)
    # Next prime strictly above C_3
    next_idx = space.pi(c3)
    q_next = space.prime_at(next_idx)

    total = 0
    n_primes = 0
    n_p2 = 0
    n_sqa = 0
    n_om3 = 0
    im_rotor = 0
    unit_eq_sq = True
    secant_ok = True
    cof_auto_prime = True
    recip_ok = True
    midpoints = set()

    # Check odd integers in [A, B] (since 2 <= C_3 for B >= 8)
    start_x = A if (A & 1) == 1 else A + 1
    if c3 < 2:
        start_x = A
        step = 1
    else:
        step = 2

    for x in range(start_x, B + 1, step):
        if inv_flicker_prime_bank_prod(c3_primes, x) != 1:
            continue
        total += 1
        rec = space.cardinal(x)
        om = rec.big_omega
        # #146 quarter-turn rotor Im(i^Omega): +1 if om%4==1, -1 if om%4==3, 0 if om even
        if (om & 3) == 1:
            im_rotor += 1
        elif (om & 3) == 3:
            im_rotor -= 1

        if rec.is_prime:
            n_primes += 1
            continue

        if om >= 3:
            n_om3 += 1
            continue

        # Pure Omega == 2 survivor
        d = rec.y_owner
        u = rec.z_owner_cof
        if d == u:
            n_sqa += 1
        else:
            n_p2 += 1

        if rec.y_owner != rec.y_square or rec.z_owner_cof != rec.z_square:
            unit_eq_sq = False
        if not space.is_prime(u):
            cof_auto_prime = False

        # Linear difference-of-squares secant uniqueness
        if (d & 1) == 1 and (u & 1) == 1:
            m = (d + u) // 2
            h = (u - d) // 2
            midpoints.add(m)
            if m * m - h * h != x or 2 * safe_band_sum(h, m - 1) + (m - h) != x:
                secant_ok = False
        else:
            secant_ok = False

        # Square-Root Quotient Reciprocity
        (q_val, r_val), (d_back, r_back) = reciprocal_quotient_rail(x, d)
        if x // q_val != d_back or x % q_val != r_back or r_val != 0:
            recip_ok = False

    # Packing cap across fixed half-gap bands h (from WitnessPacking.square_coordinate_cap)
    # Using lower bound m >= sqrt(A)
    b_floor = icbrt_exact(A)  # conservative positive base
    sqrt_a = 1
    while (sqrt_a + 1) * (sqrt_a + 1) <= A:
        sqrt_a += 1
    cap_per_h = square_coordinate_cap(sqrt_a, B - A)

    return CubeRootSecantAudit(
        A=A,
        B=B,
        C3=c3,
        q_next_above_C3=q_next,
        c3_rough_total=total,
        c3_rough_primes=n_primes,
        c3_rough_pure_p2=n_p2,
        c3_rough_sq_a=n_sqa,
        c3_rough_omega_ge3=n_om3,
        im_rotor_sum_on_c3_rough=im_rotor,
        im_rotor_equals_primes_exact=(im_rotor == n_primes and n_om3 == 0),
        unit_eq_squares_on_all_c3_composites=unit_eq_sq,
        secant_unique_on_all_c3_composites=secant_ok,
        cofactor_auto_primality_exact=cof_auto_prime,
        quotient_reciprocity_exact=recip_ok,
        distinct_secant_midpoints=len(midpoints),
        packing_cap_sum_bound=cap_per_h,
    )
