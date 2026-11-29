#!/usr/bin/env python3
"""
Shared 100% pure-pulse 1D / 2D Gaussian / 2D Eisenstein / D=23 ValidIdealHNF primitives,
FTDM `wOrth` & pure-pulse `FPSK` (Frequency-Phase-Shift Keying) row-clock carriers,
trig-free `fpsk_decode_shell` + composite `180-deg` species hemisphere, ExactSpecies14 +
SingleSourceFlicker + canonical 9-way PseudoSpecies9, physical address reconstruction gate,
GaussGridCoord dual-Voronoi helpers, Eisenstein 4-corner hexagonal division, LPF/GPF history
counts, and exact integer cutoffs for C4-Gamorial-LowFreq-v4.

Hard fidelity locks:
  - ZERO `%`-sieve prime/Mobius generators (strictly `b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`)
  - ZERO `math.gcd` and ZERO `pow(..., -1, ...)` shortcuts
  - ZERO `gaussian_prime_norms_up_to` norm-only shortcuts
  - Square Cutoff ONLY (`p^2 <= n`, `N(pi)^2 <= N(alpha)`)
  - Mandatory per-row physical factor-product address reconstruction (`verify_gauss_physical_reconstruction`)
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from mpmath import mp

Int2 = Tuple[int, int]
HNF3 = Tuple[int, int, int]
FactorList1D = List[Tuple[int, int]]
FactorList2D = List[Tuple[Int2, int]]

GAUSS_UNITS: Tuple[Int2, ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))
EISEN_UNITS: Tuple[Int2, ...] = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))

SINGLE_SOURCE_SPECIES14 = frozenset({"P_A", "SQ_A", "SQ_B", "C_A", "SQ_A_C_A", "SQ_B_C_A"})
CANONICAL_COARSE_9 = (
    "PS_UNIT",
    "PS_PA",
    "PS_PB",
    "PS_SQ",
    "PS_C",
    "PS_P_SQ",
    "PS_P_C",
    "PS_SQ_C",
    "PS_P_SQ_C",
)


# ---------------------------------------------------------------------------
# Exact Integer Arithmetic, FTDM `wOrth` & 1D Pure-Pulse Prime Source
# ---------------------------------------------------------------------------


def b_pulse_z(v: int, m: int) -> int:
    """Exact divisibility pulse on Z for v >= 1: 1 iff v | m else 0 (`bPulseZ`)."""
    return (m // v) - ((m - 1) // v)


def w_orth(q: int, r: int, r0: int) -> int:
    """
    Exact integer-scaled FTDM comb orthogonality weight matching
    `OrthogonalFrequencyTDMmultiplexor.wOrth` (`q - 1` on-slot, `-1` off-slot),
    implemented via `b_pulse_z` with zero `%`.
    """
    return (q - 1) if b_pulse_z(q, r - r0) == 1 else -1


def coprime_z_by_primes(ps: List[int], m: int) -> bool:
    """Pure-pulse coprimality check (zero `gcd`): True iff no prime in `ps` pulses `m`."""
    return all(b_pulse_z(q, m) == 0 for q in ps)


def iceil_cuberoot(n: int) -> int:
    """Exact integer ceil(n^(1/3)): smallest integer P >= 0 with P^3 >= n (zero float rounding)."""
    if n <= 0:
        return 0
    lo, hi = 0, 1
    while hi * hi * hi < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid < n:
            lo = mid + 1
        else:
            hi = mid
    assert lo * lo * lo >= n and (lo == 0 or (lo - 1) ** 3 < n)
    return lo


def rational_primes_and_factorizations(u_bound: int) -> Dict[str, object]:
    """Pure-pulse Square-Cutoff 1D prime source & PrimeEX factorizer (`b_pulse_z` only)."""
    primes: List[int] = []
    small_primes: List[int] = []
    sqrt_u = math.isqrt(u_bound)
    factors_map: Dict[int, FactorList1D] = {1: []}
    mobius_map: List[int] = [0] * (u_bound + 1)
    mobius_map[1] = 1
    big_omega_map: List[int] = [0] * (u_bound + 1)
    species14_map: Dict[int, str] = {1: "UNIT"}
    single_source_flicker: List[bool] = [False] * (u_bound + 1)
    single_source_base: List[int] = [0] * (u_bound + 1)

    for n in range(2, u_bound + 1):
        rem = n
        fac: FactorList1D = []
        for p in small_primes:
            if p * p > rem:
                break
            if b_pulse_z(p, rem) == 1:
                e = 0
                while b_pulse_z(p, rem) == 1:
                    e += 1
                    rem //= p
                fac.append((p, e))
        if rem > 1:
            fac.append((rem, 1))
            if len(fac) == 1 and fac[0][1] == 1:
                primes.append(n)
                if n <= sqrt_u:
                    small_primes.append(n)

        prod_check = 1
        for p, e in fac:
            prod_check *= p ** e
        assert prod_check == n

        factors_map[n] = fac
        exps = [e for _, e in fac]
        sp14 = classify_exact_species_14(exps)
        species14_map[n] = sp14
        is_ss = sp14 in SINGLE_SOURCE_SPECIES14
        single_source_flicker[n] = is_ss
        if is_ss:
            assert len(fac) == 1
            single_source_base[n] = fac[0][0]
        big_omega_map[n] = sum(exps)
        mobius_map[n] = (1 if len(fac) % 2 == 0 else -1) if all(e == 1 for e in exps) else 0

    return {
        "u_bound": u_bound,
        "primes": primes,
        "prime_set": set(primes),
        "factors_map": factors_map,
        "mobius_map": mobius_map,
        "big_omega_map": big_omega_map,
        "species14_map": species14_map,
        "single_source_flicker": single_source_flicker,
        "single_source_base": single_source_base,
    }


def chi4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi23(n: int) -> int:
    r = n % 23
    if r == 0:
        return 0
    return 1 if pow(r, 11, 23) == 1 else -1


# ---------------------------------------------------------------------------
# Gaussian Z[i] (Q1 = {a > 0, b >= 0}) Pure-Pulse Primitives & Voronoi Grid
# ---------------------------------------------------------------------------


def gauss_norm(z: Int2) -> int:
    return z[0] * z[0] + z[1] * z[1]


def gauss_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gauss_pow(z: Int2, e: int) -> Int2:
    res: Int2 = (1, 0)
    base = z
    k = e
    while k > 0:
        if k & 1:
            res = gauss_mul(res, base)
        base = gauss_mul(base, base)
        k >>= 1
    return res


def gauss_conj(z: Int2) -> Int2:
    return (z[0], -z[1])


def gauss_add(a: Int2, b: Int2) -> Int2:
    return (a[0] + b[0], a[1] + b[1])


def gauss_sub(a: Int2, b: Int2) -> Int2:
    return (a[0] - b[0], a[1] - b[1])


def b_pulse_gauss(pi: Int2, alpha: Int2) -> int:
    """Exact 2D Gaussian divisibility pulse (`bPulseGauss`)."""
    n_pi = gauss_norm(pi)
    prod = gauss_mul(alpha, gauss_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def coprime_gauss_by_primes(ps: List[Int2], z: Int2) -> bool:
    """Matches `BilateralBurauMUREnergyBridge.coprimeByPrimes` (zero `gcd`)."""
    return all(b_pulse_gauss(pi, z) == 0 for pi in ps)


def gauss_order_key(z: Int2) -> Tuple[int, int, int]:
    return (gauss_norm(z), z[0], z[1])


def gauss_rotor(m: int) -> Int2:
    return GAUSS_UNITS[m % 4]


def gauss_flat(alpha: Int2, om_g: int) -> Int2:
    return gauss_mul(gauss_rotor(om_g), alpha)


def gauss_primary_decompose(z: Int2) -> Tuple[Int2, Int2]:
    if z == (0, 0):
        raise ValueError("Cannot primary-decompose 0 in Z[i]")
    a, b = z
    if a > 0 and b >= 0:
        return ((1, 0), (a, b))
    if a <= 0 and b > 0:
        return ((0, 1), (b, -a))
    if a < 0 and b <= 0:
        return ((-1, 0), (-a, -b))
    return ((0, -1), (-b, a))


def gauss_quadrant(z: Int2) -> int:
    if z == (0, 0):
        raise ValueError("0 has no quadrant")
    a, b = z
    if a > 0 and b >= 0:
        return 0
    if a <= 0 and b > 0:
        return 1
    if a < 0 and b <= 0:
        return 2
    return 3


def gauss_div_exact(alpha: Int2, beta: Int2) -> Optional[Int2]:
    nb = gauss_norm(beta)
    if nb == 0:
        return None
    pr = gauss_mul(alpha, gauss_conj(beta))
    if b_pulse_z(nb, pr[0]) == 0 or b_pulse_z(nb, pr[1]) == 0:
        return None
    return (pr[0] // nb, pr[1] // nb)


def gauss_reconstruct_primary(fac: FactorList2D) -> Tuple[Int2, Int2]:
    """Multiply physical source factors `prod pi^e` and return `(unit_carry, primary_address)`."""
    raw: Int2 = (1, 0)
    for pi, e in fac:
        raw = gauss_mul(raw, gauss_pow(pi, e))
    return gauss_primary_decompose(raw)


def verify_gauss_physical_reconstruction(gauss_data: Dict[str, object]) -> List[Dict[str, object]]:
    """
    Mandatory acceptance gate: reconstruct EVERY primary Gaussian address from its physical
    source factors `factors_map[alpha]` AND verify `gauss_flat` round-trip.
    Returns list of mismatched rows (empty list == 100% pass).
    """
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    factors_map: Dict[Int2, FactorList2D] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    failures: List[Dict[str, object]] = []
    for alpha in primaries:
        fac = factors_map[alpha]
        _, rebuilt = gauss_reconstruct_primary(fac)
        if rebuilt != alpha:
            failures.append({"address": list(alpha), "reconstructed": list(rebuilt)})
            continue
        _, flat_dec = gauss_primary_decompose(gauss_flat(alpha, big_om[alpha]))
        if flat_dec != alpha:
            failures.append({"address": list(alpha), "flat_decoded": list(flat_dec)})
    return failures


def gauss_qr(a: Int2, w: Int2) -> Tuple[Int2, Int2]:
    """Exact centered Voronoi Euclidean division (`gaussQRSignature`)."""
    d = gauss_norm(w)
    pr = gauss_mul(a, gauss_conj(w))
    q0 = (2 * pr[0] + d) // (2 * d)
    q1 = (2 * pr[1] + d) // (2 * d)
    q = (q0, q1)
    rem = gauss_sub(a, gauss_mul(q, w))
    return q, rem


def voronoi_tile_gauss(w: Int2) -> List[Int2]:
    """Exact centered Voronoi fundamental tile (`voronoiTileFinset`), size = N(w)."""
    rad = math.isqrt(gauss_norm(w)) + 1
    seen: set[Int2] = set()
    for u in range(-rad, rad + 1):
        for v in range(-rad, rad + 1):
            _, rem = gauss_qr((u, v), w)
            seen.add(rem)
    assert len(seen) == gauss_norm(w)
    return sorted(seen, key=lambda z: (z[0], z[1]))


def gauss_step_list(v: int, ps: List[Int2]) -> List[Tuple[Int2, int]]:
    """Matches `ImaginaryPrimePulseGeneratorBridge.gaussStepList`."""
    cur: List[Tuple[Int2, int]] = [((1, 0), 1)]
    for pi in ps:
        pi2 = gauss_mul(pi, pi)
        nxt: List[Tuple[Int2, int]] = []
        for d, w in cur:
            nxt.append((d, w))
            nxt.append((gauss_mul(d, pi), w * (v - 1)))
            nxt.append((gauss_mul(d, pi2), w * (-v)))
        cur = nxt
    return cur


def gauss_local_order_sum(v: int, ps: List[Int2], alpha: Int2) -> int:
    """Matches `ImaginaryPrimePulseGeneratorBridge.gaussLocalOrderSum`."""
    return sum(w * b_pulse_gauss(d, alpha) for d, w in gauss_step_list(v, ps))


# ---------------------------------------------------------------------------
# FPSK (Frequency-Phase-Shift Keying) Per-Channel Carrier & Hemisphere Layers
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FPSKRowClock:
    """
    2D FTDM Frequency-Phase-Shift Keying (`FPSK`) row-clock carrier for a nonzero
    Gaussian divisor `d = (a, b)`:
      - Active iff `row_step | y`
      - Horizontal period `period = N(d) / row_step`
      - Inter-row phase slope `slope`: fires on row `y` at `x == slope * y (mod period)`
      - Directly lifts `OrthogonalFrequencyTDMmultiplexor.wOrth` to 2D via
        `w_orth(period, x, slope * y) == period * b_pulse_gauss(d, (x, y)) - 1`.
    """

    row_step: int
    period: int
    slope: int

    @classmethod
    def from_pulse_scan(cls, divisor: Int2) -> "FPSKRowClock":
        """
        100% pure-pulse measurement (ZERO `gcd`, ZERO Bezout, ZERO modular inverse!):
          1) `period` = smallest `x >= 1` on real axis `y = 0` with `b_pulse_gauss(d, (x, 0)) == 1`.
          2) `row_step = N(d) // period` (exact, since `N(g*(u+vi)) = g^2*q` and `period = g*q`).
          3) `x_hit` = unique `x in [0, period - 1]` on row `y = row_step` where `b_pulse_gauss` fires.
          4) `slope = x_hit // row_step`.
        """
        n_d = gauss_norm(divisor)
        if n_d == 0:
            raise ValueError("FPSKRowClock requires nonzero Gaussian divisor")
        period = 0
        for x in range(1, n_d + 1):
            if b_pulse_gauss(divisor, (x, 0)) == 1:
                period = x
                break
        assert period >= 1 and b_pulse_z(period, n_d) == 1
        row_step = n_d // period
        hits = [x for x in range(period) if b_pulse_gauss(divisor, (x, row_step)) == 1]
        assert len(hits) == 1 and b_pulse_z(row_step, hits[0]) == 1
        slope = hits[0] // row_step
        return cls(row_step, period, slope)

    @classmethod
    def from_divisor(cls, divisor: Int2) -> "FPSKRowClock":
        """
        Fast exact integer construction via Lean-matching Bezout row-reduction (ZERO `math.gcd`,
        ZERO `pow(..., -1, ...)`), with mandatory `b_pulse_gauss` verification on every clock!
        """
        a, b = divisor
        if a == 0 and b == 0:
            raise ValueError("FPSKRowClock requires nonzero Gaussian divisor")
        if a == 0:
            g = abs(b)
        elif b == 0:
            g = abs(a)
        else:
            g, _, _ = _bezout_pos(a, b)
        u, v = a // g, b // g
        q = u * u + v * v
        period = g * q
        if q == 1:
            slope = 0
        else:
            g_vq, s_inv, _ = _bezout_pos(v, q)
            assert g_vq == 1
            slope = (u * s_inv) % q
        x_row = (slope * g) % period
        assert b_pulse_gauss(divisor, (x_row, g)) == 1
        assert b_pulse_gauss(divisor, (x_row + period, g)) == 1
        return cls(g, period, slope)

    def strikes(self, y: int, lo: int, hi: int) -> range:
        if b_pulse_z(self.row_step, y) == 0:
            return range(0)
        first = lo + (self.slope * y - lo) % self.period
        return range(first, hi + 1, self.period)

    def w_orth_at(self, x: int, y: int) -> int:
        """Exact `OrthogonalFrequencyTDMmultiplexor.wOrth` evaluated on row `y` with phase `slope * y`."""
        if b_pulse_z(self.row_step, y) == 0:
            return -1
        return w_orth(self.period, x, self.slope * y)


def fpsk_decode_shell(direction: Tuple[int, int, int], squared_radius: int) -> Tuple[Int2, int]:
    """
    Trig-free integer per-channel `FPSK` upper-hemisphere shell decoder:
    maps homogeneous ray `(depth * a, depth * b, depth)` and squared radius `depth^2`
    back to `((a, b), depth)` losslessly.
    """
    x, y, z = direction
    depth = math.isqrt(squared_radius)
    assert z > 0 and b_pulse_z(z, x) == 1 and b_pulse_z(z, y) == 1
    assert depth > 0 and depth * depth == squared_radius
    return (x // z, y // z), depth


def fpsk_species_hemisphere_coords(exps: List[int]) -> Tuple[float, float, float]:
    """
    Jesse's composite `FPSK` unit-hemisphere & `180-deg` shared-cube arc coordinates
    using `#026` conservation `k + 2*B + 3*ell = Omega` and sign `sigma_s = -1 if s > 0 else +1`.
    """
    k, _j, ell, s, B, _j0 = indexed_rsc_counts(exps)
    om = k + 2 * B + 3 * ell
    assert om == sum(exps) and om >= 1
    sigma_s = -1.0 if s > 0 else 1.0
    return (math.sqrt(k / om), sigma_s * math.sqrt((2 * B) / om), math.sqrt((3 * ell) / om))


def lpf_gpf_history_count(exps: List[int]) -> int:
    """
    Exact product of integer-partition counts over PrimeEX square counts `sq(e)` matching
    `ImaginaryLPFGPFOwnershipRulesBridge.lean:454,496`.
    """
    total = 1
    for e in exps:
        sq = prime_ex_registers(e)[1]
        ways = [1] + [0] * sq
        for part in range(1, sq + 1):
            for k in range(part, sq + 1):
                ways[k] += ways[k - part]
        total *= ways[sq]
    return total


def gauss_primes_and_factorizations(u_bound: int) -> Dict[str, object]:
    """Pure-pulse Square-Cutoff 2D Gaussian prime source (`GaussArithPulsePrimeSet`)."""
    rad = math.isqrt(u_bound)
    primaries: List[Int2] = []
    for a in range(1, rad + 1):
        max_b = math.isqrt(u_bound - a * a)
        for b in range(0, max_b + 1):
            primaries.append((a, b))
    primaries.sort(key=gauss_order_key)

    primes: List[Int2] = []
    small_primes: List[Int2] = []
    sqrt_u = math.isqrt(u_bound)
    factors_map: Dict[Int2, FactorList2D] = {}
    small_omega_map: Dict[Int2, int] = {}
    big_omega_map: Dict[Int2, int] = {}
    mobius_map: Dict[Int2, int] = {}
    species14_map: Dict[Int2, str] = {}
    coarse9_map: Dict[Int2, str] = {}
    single_source_primaries: List[Tuple[Int2, Int2, int]] = []

    for alpha in primaries:
        na = gauss_norm(alpha)
        if na == 1:
            factors_map[alpha] = []
            small_omega_map[alpha] = 0
            big_omega_map[alpha] = 0
            mobius_map[alpha] = 1
            species14_map[alpha] = "UNIT"
            coarse9_map[alpha] = "PS_UNIT"
            continue

        rem = alpha
        fac: FactorList2D = []
        for pi in small_primes:
            if gauss_norm(pi) ** 2 > gauss_norm(rem):
                break
            if b_pulse_gauss(pi, rem) == 1:
                e = 0
                while b_pulse_gauss(pi, rem) == 1:
                    e += 1
                    quot = gauss_div_exact(rem, pi)
                    assert quot is not None
                    _, rem = gauss_primary_decompose(quot)
                fac.append((pi, e))

        if rem != (1, 0):
            fac.append((rem, 1))
            if len(fac) == 1 and fac[0][1] == 1:
                primes.append(alpha)
                if na <= sqrt_u:
                    small_primes.append(alpha)

        fac.sort(key=lambda item: gauss_order_key(item[0]))
        _, rebuilt = gauss_reconstruct_primary(fac)
        assert rebuilt == alpha

        factors_map[alpha] = fac
        exps = [e for _, e in fac]
        sm = len(fac)
        bg = sum(exps)
        sp14 = classify_exact_species_14(exps)
        c9 = classify_coarse_9(exps)
        small_omega_map[alpha] = sm
        big_omega_map[alpha] = bg
        mobius_map[alpha] = (1 if sm % 2 == 0 else -1) if all(e == 1 for e in exps) else 0
        species14_map[alpha] = sp14
        coarse9_map[alpha] = c9
        if sp14 in SINGLE_SOURCE_SPECIES14:
            assert sm == 1
            single_source_primaries.append((alpha, fac[0][0], fac[0][1]))

    return {
        "u_bound": u_bound,
        "primaries": primaries,
        "primes": primes,
        "prime_set": set(primes),
        "factors_map": factors_map,
        "small_omega_map": small_omega_map,
        "big_omega_map": big_omega_map,
        "mobius_map": mobius_map,
        "species14_map": species14_map,
        "coarse9_map": coarse9_map,
        "single_source_primaries": single_source_primaries,
    }


# ---------------------------------------------------------------------------
# Eisenstein Z[omega] (S6 = {a > b >= 0}) Pure-Pulse Primitives & Hex Division
# ---------------------------------------------------------------------------


def eisen_norm(z: Int2) -> int:
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def eisen_mul(a: Int2, b: Int2) -> Int2:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def eisen_pow(z: Int2, e: int) -> Int2:
    res: Int2 = (1, 0)
    base = z
    k = e
    while k > 0:
        if k & 1:
            res = eisen_mul(res, base)
        base = eisen_mul(base, base)
        k >>= 1
    return res


def eisen_conj(z: Int2) -> Int2:
    return (z[0] - z[1], -z[1])


def b_pulse_eisen(pi: Int2, alpha: Int2) -> int:
    n_pi = eisen_norm(pi)
    prod = eisen_mul(alpha, eisen_conj(pi))
    return b_pulse_z(n_pi, prod[0]) * b_pulse_z(n_pi, prod[1])


def eisen_order_key(z: Int2) -> Tuple[int, int, int]:
    return (eisen_norm(z), z[0], z[1])


def eisen_rotor(m: int) -> Int2:
    return EISEN_UNITS[m % 6]


def eisen_primary_decompose(z: Int2) -> Tuple[int, Int2, Int2]:
    if z == (0, 0):
        raise ValueError("Cannot primary-decompose 0 in Z[w]")
    for sec, u in enumerate(EISEN_UNITS):
        u_inv = EISEN_UNITS[(6 - sec) % 6]
        cand = eisen_mul(u_inv, z)
        if cand[0] > cand[1] >= 0:
            return (sec, u, cand)
    raise RuntimeError(f"Failed S6 decomposition for {z}")


def eisen_div_exact(alpha: Int2, beta: Int2) -> Optional[Int2]:
    nb = eisen_norm(beta)
    if nb == 0:
        return None
    pr = eisen_mul(alpha, eisen_conj(beta))
    if b_pulse_z(nb, pr[0]) == 0 or b_pulse_z(nb, pr[1]) == 0:
        return None
    return (pr[0] // nb, pr[1] // nb)


def eisen_hex_qr(z: Int2, beta: Int2) -> Tuple[Int2, Int2]:
    """
    Exact 4-corner Eisenstein hexagonal division matching
    `ImaginaryModularSignatureAndSpeciesBridge.lean:446` (`3 * N(r) <= N(beta)`).
    """
    n_b = eisen_norm(beta)
    if n_b == 0:
        raise ZeroDivisionError("eisen_hex_qr requires nonzero divisor")
    p, q = eisen_mul(z, eisen_conj(beta))
    corners = [(p // n_b + di, q // n_b + dj) for di, dj in ((0, 0), (1, 0), (0, 1), (1, 1))]
    best_q = min(corners, key=lambda cand: eisen_norm(gauss_sub(z, eisen_mul(cand, beta))))
    rem = gauss_sub(z, eisen_mul(best_q, beta))
    assert 3 * eisen_norm(rem) <= n_b and gauss_add(eisen_mul(best_q, beta), rem) == z
    return best_q, rem


def eisen_primes_and_factorizations(u_bound: int) -> Dict[str, object]:
    lim_a = math.isqrt((4 * u_bound) // 3) + 1
    primaries: List[Int2] = []
    for a in range(1, lim_a + 1):
        for b in range(0, a):
            z = (a, b)
            if eisen_norm(z) <= u_bound:
                primaries.append(z)
    primaries.sort(key=eisen_order_key)

    primes: List[Int2] = []
    small_primes: List[Int2] = []
    sqrt_u = math.isqrt(u_bound)
    factors_map: Dict[Int2, FactorList2D] = {}
    big_omega_map: Dict[Int2, int] = {}
    single_source_primaries: List[Tuple[Int2, Int2, int]] = []

    for alpha in primaries:
        na = eisen_norm(alpha)
        if na == 1:
            factors_map[alpha] = []
            big_omega_map[alpha] = 0
            continue
        rem = alpha
        fac: FactorList2D = []
        for pi in small_primes:
            if eisen_norm(pi) ** 2 > eisen_norm(rem):
                break
            if b_pulse_eisen(pi, rem) == 1:
                e = 0
                while b_pulse_eisen(pi, rem) == 1:
                    e += 1
                    quot = eisen_div_exact(rem, pi)
                    assert quot is not None
                    _, _, rem = eisen_primary_decompose(quot)
                fac.append((pi, e))
        if rem != (1, 0):
            fac.append((rem, 1))
            if len(fac) == 1 and fac[0][1] == 1:
                primes.append(alpha)
                if na <= sqrt_u:
                    small_primes.append(alpha)
        fac.sort(key=lambda item: eisen_order_key(item[0]))
        raw_e: Int2 = (1, 0)
        for pi, e in fac:
            raw_e = eisen_mul(raw_e, eisen_pow(pi, e))
        _, _, rebuilt_e = eisen_primary_decompose(raw_e)
        assert rebuilt_e == alpha

        factors_map[alpha] = fac
        exps = [e for _, e in fac]
        big_omega_map[alpha] = sum(exps)
        if classify_exact_species_14(exps) in SINGLE_SOURCE_SPECIES14:
            assert len(fac) == 1
            single_source_primaries.append((alpha, fac[0][0], fac[0][1]))

    return {
        "u_bound": u_bound,
        "primaries": primaries,
        "primes": primes,
        "prime_set": set(primes),
        "factors_map": factors_map,
        "big_omega_map": big_omega_map,
        "single_source_primaries": single_source_primaries,
    }


# ---------------------------------------------------------------------------
# Canonical PrimeEX, 14-Species & 9-Way PseudoSpecies9 Classifiers
# ---------------------------------------------------------------------------


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    cb = min(e % 2, e // 2)
    lin = (e % 2) - cb
    sq = (e // 2) - cb
    sq_ind = min(1, sq)
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def indexed_rsc_counts(exps: List[int]) -> Tuple[int, int, int, int, int, int]:
    k = j = ell = s = B = 0
    for e in exps:
        lin, sq, cb, sq_ind, shared = prime_ex_registers(e)
        k += lin
        j += sq_ind
        ell += cb
        s += shared
        B += sq
    return k, j, ell, s, B, j - s


def classify_exact_species_14(exps: List[int]) -> str:
    k, j, ell, s, B, j0 = indexed_rsc_counts(exps)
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
    """Canonical 9-constructor classifier matching `PseudoExactSpeciesDefinitions.presenceCoarse9Of`."""
    k, j, ell, _, _, _ = indexed_rsc_counts(exps)
    if k == 0 and j == 0 and ell == 0:
        return "PS_UNIT"
    if j == 0 and ell == 0:
        return "PS_PA" if k == 1 else "PS_PB"
    if k == 0 and ell == 0:
        return "PS_SQ"
    if k == 0 and j == 0:
        return "PS_C"
    if ell == 0:
        return "PS_P_SQ"
    if j == 0:
        return "PS_P_C"
    if k == 0:
        return "PS_SQ_C"
    return "PS_P_SQ_C"


# ---------------------------------------------------------------------------
# D = 23 ValidIdealHNF Primitives (Matches GaussianSpeciesRSCAndHNFBridge.lean)
# ---------------------------------------------------------------------------


def ideal_norm(i_hnf: HNF3) -> int:
    return i_hnf[0] * i_hnf[2]


def is_valid_ideal_hnf(D: int, a: int, b: int, c: int) -> bool:
    if c <= 0 or a <= 0 or b < 0 or b >= a:
        return False
    if b_pulse_z(c, a) == 0 or (b != 0 and b_pulse_z(c, b) == 0):
        return False
    assert D % 4 == 3
    k = (D + 1) // 4
    m = a // c
    r = b // c
    val = r * r + r + k
    return val == 0 or b_pulse_z(m, val) == 1


def _bezout_pos(x: int, y: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm matching Lean `Int.gcdA`/`Int.gcdB` for HNF & FPSK."""
    old_r, r = abs(x), abs(y)
    old_s, s = (1 if x >= 0 else -1), 0
    old_t, t = 0, (1 if y >= 0 else -1)
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def ideal_mul_hnf(D: int, i1: HNF3, i2: HNF3) -> HNF3:
    assert is_valid_ideal_hnf(D, *i1) and is_valid_ideal_hnf(D, *i2)
    a1, b1, c1 = i1
    a2, b2, c2 = i2
    k = (D + 1) // 4
    gens = [
        (a1 * a2, 0),
        (a1 * b2, a1 * c2),
        (a2 * b1, a2 * c1),
        (b1 * b2 - k * c1 * c2, b1 * c2 + b2 * c1 + c1 * c2),
    ]
    cur_x, cur_y = 0, 0
    for gx, gy in gens:
        if gy == 0:
            continue
        if cur_y == 0:
            cur_x, cur_y = (gx, gy) if gy > 0 else (-gx, -gy)
        else:
            g, s_c, t_c = _bezout_pos(cur_y, gy)
            cur_x = s_c * cur_x + t_c * gx
            cur_y = g
    c = cur_y
    a = 0
    for gx, gy in gens:
        q = gy // c
        x_rem = gx - q * cur_x
        if x_rem != 0:
            a, _, _ = _bezout_pos(a, x_rem) if a != 0 else (abs(x_rem), 0, 0)
    b = cur_x % a
    assert is_valid_ideal_hnf(D, a, b, c)
    return (a, b, c)


def d23_prime_ideals_of_p(p: int) -> List[HNF3]:
    """Exact `ValidIdealHNF 23` prime ideals above rational prime `p` (zero `chi23` table)."""
    if p == 23:
        res = [(23, 11, 1), (23, 11, 1)]
        assert all(is_valid_ideal_hnf(23, *i) for i in res)
        return res
    roots = [r for r in range(p) if b_pulse_z(p, r * r + r + 6) == 1]
    if len(roots) == 0:
        res = [(p, 0, p)]
    elif len(roots) == 2:
        res = [(p, roots[0], 1), (p, roots[1], 1)]
    else:
        raise RuntimeError(f"Unexpected root count for p={p}: {roots}")
    assert all(is_valid_ideal_hnf(23, *i) for i in res)
    return res


def d23_prime_ideals_up_to(norm_limit: int, rat_primes: List[int]) -> List[HNF3]:
    """All distinct `ValidIdealHNF 23` prime ideals with ideal norm `a * c <= norm_limit`."""
    ideals: List[HNF3] = []
    for p in rat_primes:
        if p > norm_limit:
            break
        raw = d23_prime_ideals_of_p(p)
        unique_above = [raw[0]] if (p == 23) else raw
        for pid in unique_above:
            if ideal_norm(pid) <= norm_limit:
                ideals.append(pid)
    ideals.sort(key=lambda h: (ideal_norm(h), h[0], h[1], h[2]))
    return ideals


# ---------------------------------------------------------------------------
# Analytic Helpers (Spine, 1D SVJ & Fast Euler-Maclaurin Dirichlet L)
# ---------------------------------------------------------------------------


def r_spine(m: int):
    return (mp.gamma(mp.mpf(m) + mp.mpf("0.5")) / mp.gamma(mp.mpf(m))) ** 4


def svj_trace_1d(
    coeffs: List[int],
    v_cap: int,
    j_max: int,
    r,
    z_even_vals: Dict[int, object],
    dps: int = 120,
):
    with mp.workdps(dps):
        r_hp = +r
        r2 = r_hp * r_hp
        phys = mp.fsum(
            coeffs[n] * (r2 / (mp.mpf(n * n) + r2))
            for n in range(1, v_cap + 1)
            if coeffs[n] != 0
        )
        tail_corr = mp.mpf(0)
        r_pow = r2
        sign = mp.mpf(1)
        inv_nsq = [mp.mpf(0)] + [mp.mpf(1) / (n * n) for n in range(1, v_cap + 1)]
        cur_pow = [mp.mpf(1) for _ in range(v_cap + 1)]
        for j in range(1, j_max + 1):
            for n in range(1, v_cap + 1):
                if coeffs[n] != 0:
                    cur_pow[n] *= inv_nsq[n]
            pref_sum = mp.fsum(
                coeffs[n] * cur_pow[n]
                for n in range(1, v_cap + 1)
                if coeffs[n] != 0
            )
            tail_corr += sign * r_pow * ((+z_even_vals[j]) - pref_sum)
            r_pow *= r2
            sign = -sign
        return phys + tail_corr


with mp.workdps(30):
    _BERN_OVER_FACT: List[float] = [
        float(mp.bernoulli(2 * m) / mp.factorial(2 * m)) for m in range(1, 9)
    ]


def fast_dirichlet_L(s: complex, chi: List[int], k_blocks: int = 22) -> complex:
    q = len(chi)
    n_cap = k_blocks * q
    total = 0j
    for n in range(1, n_cap):
        c = chi[n % q]
        if c:
            total += c * (n ** (-s))

    coefs: List[complex] = []
    poch: complex = s
    qpow = q
    q2 = q * q
    for m, bm in enumerate(_BERN_OVER_FACT, 1):
        coefs.append(bm * qpow * poch)
        poch *= (s + 2 * m - 1) * (s + 2 * m)
        qpow *= q2

    inv_q_sm1 = 1.0 / (q * (s - 1.0))
    for r in range(1, q):
        c = chi[r]
        if not c:
            continue
        x = n_cap + r
        inv_x = 1.0 / x
        inv_x2 = inv_x * inv_x
        x_ms = x ** (-s)
        term = x_ms * (x * inv_q_sm1 + 0.5)
        p = x_ms * inv_x
        for coef in coefs:
            term += coef * p
            p *= inv_x2
        total += c * term
    return total
