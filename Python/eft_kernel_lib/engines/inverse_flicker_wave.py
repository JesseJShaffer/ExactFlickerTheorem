"""Exact Flicker + Inverse Flicker Full Obstruction Wave (`16-M3` & `24-M1`).

1-to-1 Lean 4.36 `@lean_spec` reference engine implementing:
- `b_pulse_z` (`ZeroOracleShadowWeaveAndKorialCalculusBridge`),
- `inv_flicker_z`, `inv_flicker_prod`, `w_orth`, zero-DC full-wave tile orthogonality,
  and off-line 4-zero quartet squared-segment energy excess `4 * (2*beta - 1)^2`
  (`WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge`, `16-M3`),
- `clipped_first_owner_pullback`, sharp `w_orth` Abel prefix norm `W * (d - 1) / 2`,
  and exact `Fraction` discrete Abel summation by parts
  (`SmoothInverseFlickerWeilDCACBridge`, `24-M1`).

Pure Python-3 stdlib (`int`, `Fraction`, `dataclasses`) — NFF-LAW-2c clean.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

from ..ref.spec_contracts import exact_common_divisor, lean_spec


@lean_spec(
    "15-M1",
    "Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge.b_pulse_z",
    "Nat -> Nat -> Int",
)
def b_pulse_z(n: int, d: int) -> int:
    """Exact integer-division Flicker pulse: `1` iff `d | n`, else `0` (for `n >= 1, d >= 1`)."""
    if n < 1 or d < 1:
        raise ValueError("b_pulse_z requires n >= 1 and d >= 1")
    return (n // d) - ((n - 1) // d)


@lean_spec(
    "15-M1",
    "Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge.invFlickerZ",
    "Nat -> Nat -> Int",
)
def inv_flicker_z(n: int, d: int) -> int:
    """Exact Inverse-Flicker pulse: `1` iff `d` does NOT divide `n`, else `0`."""
    return 1 - b_pulse_z(n, d)


@lean_spec(
    "#056",
    "FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor.wOrth",
    "Nat -> Nat -> Nat -> Int",
)
def w_orth(d: int, n: int, r: int = 0) -> int:
    """Orthogonal FTDM pulse `wOrth d n r`: `d - 1` if `n == r (mod d)` else `-1`.

    Obeys exact complement law `w_orth(d, n, 0) + d * inv_flicker_z(n, d) == d - 1`
    and zero-DC sum `sum_{n in [q*W, (q+1)*W)} w_orth(d, n, 0) == 0` for every `d | W`.
    """
    if d < 1:
        raise ValueError("w_orth requires d >= 1")
    return (d - 1) if (n % d == r % d) else -1


@lean_spec(
    "16-M3",
    "RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge.invFlickerProd",
    "Nat -> Nat -> Int",
)
def inv_flicker_prod(W: int, n: int) -> int:
    """Exact Inverse-Flicker full-wave detector `prod_{2 <= d < min(W, n)} invFlickerZ n d`.

    For every `2 <= n < W^2`: `inv_flicker_prod(W, n) == 1 <-> Nat.Prime n` and `== 0 <-> composite`.
    """
    if n < 2:
        return 0
    upper = W if W < n else n
    for d in range(2, upper):
        if inv_flicker_z(n, d) == 0:
            return 0
    return 1


@lean_spec(
    "16-M3",
    "RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge.obstruction_inverseFlicker_exact_complement_on_fullWaveTile",
    "Sequence Nat -> Nat -> Int",
)
def inv_flicker_prime_bank_prod(prime_bank: Sequence[int], n: int) -> int:
    """Prime-bank Inverse-Flicker product `prod_{p in bank, p < n} invFlickerZ n p`.

    - When `prime_bank` contains all primes `<= floor(sqrt(n))`, equals `1 <-> Nat.Prime n`.
    - When `prime_bank` contains all primes `<= C_3 = floor(B^(1/3))` on `[A, B]`, equals `1`
      iff `n` is `C_3`-rough (eliminating 100% of `Omega >= 3`, leaving strictly `{Prime, Pure P-2}`).
    """
    if n < 2:
        return 0
    for p in prime_bank:
        if p >= n:
            break
        if inv_flicker_z(n, p) == 0:
            return 0
    return 1


@dataclass(frozen=True)
class FullWaveTileAudit:
    W: int
    q: int
    tile_lo: int
    tile_hi: int
    prime_count: int
    nonprime_count: int
    inv_flicker_sum: int
    complement_identity_ok: bool
    zero_dc_divisors_ok: bool
    sharp_abel_ok: bool


@lean_spec(
    "16-M3",
    "RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge.obstruction_inverseFlicker_exact_complement_on_fullWaveTile",
    "Nat -> Nat -> FullWaveTileAudit",
)
def audit_full_wave_tile(W: int, q: int, divisors: Sequence[int] | None = None) -> FullWaveTileAudit:
    """Verify `16-M3` full-wave complement, zero-DC `wOrth`, and `24-M1` sharp Abel bound on `[qW, (q+1)W)`."""
    if W < 2 or q < 1 or q + 1 > W:
        raise ValueError("Requires 2 <= W, 1 <= q, q + 1 <= W so 2 <= n < W^2")
    lo = q * W
    hi = (q + 1) * W
    inv_sum = 0
    for n in range(lo, hi):
        inv_sum += inv_flicker_prod(W, n)

    check_divs = list(divisors) if divisors is not None else [d for d in range(1, W + 1) if W % d == 0]
    comp_ok = True
    dc_ok = True
    abel_ok = True
    for d in check_divs:
        if d < 1:
            continue
        tile_sum = 0
        running = 0
        max_prefix = 0
        for n in range(lo, hi):
            wo = w_orth(d, n, 0)
            bp = b_pulse_z(n, d)
            iv = inv_flicker_z(n, d)
            if wo != d * bp - 1 or wo + d * iv != d - 1:
                comp_ok = False
            tile_sum += wo
            running += wo
            abs_r = -running if running < 0 else running
            if abs_r > max_prefix:
                max_prefix = abs_r
        if W % d == 0 and tile_sum != 0:
            dc_ok = False
        # 24-M1 sharp full-tile wOrth prefix bound: max |prefix| <= d - 1 <= W*(d-1)/2
        # and sum_{j=0}^{W-1} |prefix_j| <= W*(d-1)/2 on a complete period W when d | W
        if W % d == 0:
            pref_abs_sum = 0
            run2 = 0
            for n in range(lo, hi):
                run2 += w_orth(d, n, 0)
                pref_abs_sum += -run2 if run2 < 0 else run2
            # Sharp L1 bound on [0, d): sum_{j=0}^{d-1} |prefix_j| <= d*(d-1)/2; over W/d blocks: W*(d-1)/2
            if 2 * pref_abs_sum > W * (d - 1):
                abel_ok = False

    return FullWaveTileAudit(
        W=W,
        q=q,
        tile_lo=lo,
        tile_hi=hi,
        prime_count=inv_sum,
        nonprime_count=W - inv_sum,
        inv_flicker_sum=inv_sum,
        complement_identity_ok=comp_ok,
        zero_dc_divisors_ok=dc_ok,
        sharp_abel_ok=abel_ok,
    )


@lean_spec(
    "24-M1",
    "RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge.clipped_firstOwner_pullback_iff",
    "Nat -> Nat -> Nat -> Nat -> Sequence Nat -> List Nat",
)
def clipped_first_owner_pullback(
    A: int,
    B: int,
    W: int,
    d: int,
    primes_lt_d: Sequence[int],
) -> List[int]:
    """Exact `24-M1` bijection: return all `P`-clear cofactors `u` whose product `d * u` is a
    `W`-clear composite in `[A, B)` with least prime factor `d` (`gcd(d, W) == 1`).
    """
    if d < 2 or exact_common_divisor(d, W) != 1:
        return []
    u_lo = max(d, (A + d - 1) // d)
    u_hi = (B + d - 1) // d
    if u_lo >= u_hi:
        return []
    out: List[int] = []
    for u in range(u_lo, u_hi):
        if exact_common_divisor(u, W) != 1:
            continue
        ok = True
        for p in primes_lt_d:
            if p >= d:
                break
            if u % p == 0:
                ok = False
                break
        if ok:
            out.append(u)
    return out


@lean_spec(
    "24-M1",
    "RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge.discrete_abel_summation_by_parts",
    "Sequence Fraction -> Sequence Fraction -> Tuple Fraction Fraction",
)
def discrete_abel_summation_by_parts(
    a_seq: Sequence[Fraction],
    b_seq: Sequence[Fraction],
) -> Tuple[Fraction, Fraction]:
    """Verify exact `24-M1` discrete Abel summation by parts in pure `Fraction` arithmetic."""
    n = len(a_seq)
    if n == 0 or len(b_seq) != n:
        raise ValueError("a_seq and b_seq must have identical positive length")
    lhs = sum((a_seq[j] * b_seq[j] for j in range(n)), Fraction(0))
    prefix = Fraction(0)
    prefixes: List[Fraction] = []
    for a in a_seq:
        prefix += a
        prefixes.append(prefix)
    rhs = prefixes[-1] * b_seq[-1] + sum(
        (prefixes[j] * (b_seq[j] - b_seq[j + 1]) for j in range(n - 1)),
        Fraction(0),
    )
    return lhs, rhs


@lean_spec(
    "16-M3",
    "RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge.offline_quartet_six_squared_segments_collapse_and_energy",
    "Fraction -> Fraction -> Dict str Fraction",
)
def offline_quartet_six_segment_energy(beta: Fraction, gamma: Fraction) -> Dict[str, Fraction]:
    """Exact `16-M3` 6-segment squared-distance energy of an off-line zero quartet
    `{beta +/- i*gamma, (1 - beta) +/- i*gamma}` in pure `Fraction` arithmetic.

    Proves: `E(beta, gamma) - E(1/2, gamma) == 4 * (2*beta - 1)^2`, strictly `> 0` iff `beta != 1/2`.
    """
    pts = [
        (beta, gamma),
        (beta, -gamma),
        (1 - beta, gamma),
        (1 - beta, -gamma),
    ]
    seg_sum = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            dx = pts[i][0] - pts[j][0]
            dy = pts[i][1] - pts[j][1]
            seg_sum += dx * dx + dy * dy

    half = Fraction(1, 2)
    crit_pts = [(half, gamma), (half, -gamma), (half, gamma), (half, -gamma)]
    crit_sum = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            dx = crit_pts[i][0] - crit_pts[j][0]
            dy = crit_pts[i][1] - crit_pts[j][1]
            crit_sum += dx * dx + dy * dy

    excess = seg_sum - crit_sum
    closed_form = 4 * (2 * beta - 1) ** 2
    return {
        "quartet_energy": seg_sum,
        "critical_line_energy": crit_sum,
        "energy_excess": excess,
        "closed_form_4_2beta_minus_1_sq": closed_form,
        "identity_exact": Fraction(1) if excess == closed_form else Fraction(0),
    }
