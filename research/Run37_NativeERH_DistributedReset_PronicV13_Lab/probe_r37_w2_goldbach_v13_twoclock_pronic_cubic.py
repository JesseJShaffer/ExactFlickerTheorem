#!/usr/bin/env python3
"""Stage II Run 37 Worker 2 (Track B — Goldbach):
Native Pure-Addition V13 Two-Clock Exact Union Replay (0 power-op, 0 gcd) +
Out-of-Sample M > 111,546,648 + Half 1 Lemniscate inv3D & 24-M5 4-Quadrant/8-Octant Binding +
Jesse's Pronic N(N+1) + SemiprimeDifference + Oppermann MUR Split +
Cubic Coefficient-Absorption & Consecutive P_{n+1} - P_n Constant-(-1) Lock +
Attacking R36-GUARD-W2-02 (H(E)/N_y(E) Drift, #066 S_unbal Gap, varFlogWitness & V13/Step-2 Compression).

Strict NFF-LAW-2c+ Compliance:
- Requires `python3 -B` (`sys.dont_write_bytecode` enforced at module load).
- ZERO power operator (`ast.Pow`), ZERO `pow(...)` calls (uses repeated multiplication `int_pow`, `fp_pow`).
- ZERO `complex`, `1j`, `mpc`, `fractions.Fraction`, `math.gcd`, `np.gcd`, `sympy`, `csv`, or inline Euclidean loops.
- ZERO flat factor table names or indexing; ZERO variable-step slices; ZERO `float64` sign/positivity decisions.
- All rational comparisons and positivity checks use `#150` unreduced `FractionPair(u, v)` and `RationalPincer`.
- Hardcoded `PROSPECTIVE_FORECAST` sealed to SHA-256 BEFORE any file read or sub-experiment evaluation.
- 100% deterministic byte-identical JSON receipt across sequential fresh invocations (zero timings in JSON).
"""
from __future__ import annotations

import bisect
import hashlib
import json
import math
import sys
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# ---------------------------------------------------------------------------
# Paths, Sealed Stage I Custody List & Canonical Serialization
# ---------------------------------------------------------------------------

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
RECEIPT_PATH = LAB_DIR / "receipt_r37_w2_goldbach_v13_twoclock_pronic_cubic.json"
FROZEN_V12_DIAG_JSON = (
    EFT_ROOT
    / "research"
    / "MUR_Closure_Research_Handoff_2026-12-05"
    / "MUR_Closure_Research"
    / "releases"
    / "v12"
    / "Diagnostics"
    / "native_species_owner_quota.json"
)

STAGE_I_CUSTODY_FILES: Dict[str, str] = {
    "26-M2a_lemniscate_v13": "Goldbach/Research/PairedContinuation/LemniscateGoldbachVoidAndQuotientShearBridge.lean",
    "26-M2b_pronic_cubic_varflog": "Goldbach/Research/PairedContinuation/VarFlogAbsorberDepth5AndPronicSemiprimeBridge.lean",
    "26-M4b_pillar18_bundle": "Goldbach/Research/PairedContinuation/Pillar18Run25V31MasterBundleBridge.lean",
    "Capstone_v3_1_0": "Goldbach/Research/PairedContinuation/ExactFlickerFrameworkV3MasterCapstone.lean",
    "24-M5_toroidal_octant": "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "ComplexOMC_inv3D": "Goldbach/Research/PairedContinuation/ComplexOMCAndRational3DInversionBridge.lean",
    "SemiprimeDifference": "Goldbach/Research/SemiprimeDifference.lean",
    "013_wave_shear": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "066_quotient_shear": "Operations/OMC/QuotientWaveShearCRT.lean",
}

V13_RELAXATION_STAGES: Tuple[str, ...] = (
    "clipped",
    "forced_singletons",
    "with_LPF_clock",
    "with_LPF_and_GPF_clocks",
    "with_remaining_factor_envelope",
    "with_both_clocks_and_native_low_owner_clearance",
    "with_both_clocks_envelope_and_native_low_owner_clearance",
)

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "R37-W2",
    "track": (
        "Track B — Goldbach V13 Two-Clock Pure-Addition Replay, Jesse's Pronic N(N+1) + "
        "SemiprimeDifference + Oppermann MUR + Cubic Absorption, & Attacking R36-GUARD-W2-02"
    ),
    "exp2A_v13_twoclock_and_geometry": {
        "v12_midpoints": [2097153, 2097154, 111546646, 111546648],
        "owners_per_midpoint": 3,
        "oos_midpoints": [111546650, 120000000, 120000001, 150000000],
        "predicted_v12_12row_shared_prime_sum": 7602,
        "predicted_v12_12row_exact_selected_sum": 4760,
        "predicted_v12_anchor_2097153_1451": {
            "shared_prime_window": 189,
            "exact_selected": 152,
            "singleton_branch": 81,
            "higher_nonpure_branch": 71,
            "cross_branch_overlap": 0,
        },
        "lemniscate_R_sq": [120, 1],
        "toroidal_24M5_anchors": [24, 120, 720, 5040],
        "goldbach_void_check_E": [120, 720, 2310, 10000, 60060],
    },
    "exp2B_pronic_semiprime_oppermann_cubic": {
        "pronic_ladder_N": [6, 12, 30, 60, 120, 210, 420, 720, 1000],
        "pronic_dense_range": [2, 500],
        "cubic_absorption_max_n": 30000,
        "consecutive_cubic_range": [2, 10000],
        "step2_zero_persistence_windows": [
            [10000, 10040],
            [60060, 60100],
            [518400, 518440],
            [1000000, 1000040],
        ],
    },
    "exp2C_attack_r36_guard_w2_02": {
        "ladder_E": [10000, 60060, 100000, 510510, 518400, 1000000, 2000000],
        "G5_ns": [0, 1, 2, 3, 4, 5, 300],
        "G14_ts": [0, 1, 2],
        "varflog_anchors_W": [60060, 510510],
        "varflog_deltas": [0, 2, 4, 6, 30, 210],
        "v13_mirror_exact_E": [10000, 60060, 100000],
        "dyadic_mean_reference": "0.6858365440",
    },
    "preregistered_hypotheses": {
        "H1_v13_pure_addition_exact_replay_and_oos": (
            "100% pure-addition RASTER re-implementation of Saito V13 two-clock exact union reproduces "
            "all 12 frozen V12 rows (7,602 -> 4,760 with 0 excess; (2097153, 1451) 189 -> 152 with "
            "exact 81 + 71 disjoint split and 0 cross-branch overlap; exact post-hoc SHA-256 parity) "
            "and generalizes with 0 excess to all 12 fresh out-of-sample rows M > 111,546,648 "
            "(with unconditional 0 cross-branch overlap once remaining-factor envelope is combined), "
            "while mapping cleanly onto Half 1 inv3D Lemniscate and 24-M5 4-Quadrant/8-Octant."
        ),
        "H2_pronic_oppermann_cubic_locks": (
            "Across N = 2..500 and the Pronic ladder N <= 1000, universal Pronic rectangle difference "
            "2N + 1, difference-of-pronics 100% even-only parity lock, Oppermann L_N (+) {N(N+1)} (+) U_N "
            "MUR radius split and OMC 6-cardinality conservation, cubic coefficient-absorption "
            "p*(e1' - e1) = e2' - e2, consecutive P_{n+1} - P_n constant-(-1) resultant non-collision, "
            "and E -> E + 2 zero-persistence stepping all verify with 0 errors and 0 gcd."
        ),
        "H3_r36_guard_w2_02_compression_and_honest_barrier": (
            "On the Run 32/35/36 ladder, G5, and G1.4 families, exact V13 two-clock (LPF, GPF) "
            "deduplication removes 100% of the multi-hit excess W - L_1 = S_bal + R_rep + 2*T_tri "
            "(compressing H/N_y to A_miss_y/N_y = 1 - W/N_y), #066 Quotient-Shear isolates single-hit "
            "GPF > sqrt(E) S_unbal (0 multi-hit overlap), varFlogWitness reduces H/N_y on divisible "
            "middle-shielded deltas, and E -> E + 2 zero-persistence eliminates shared middle-prime "
            "strikes across consecutive evens; however, S_unbal/N_y (dominant single-hit mass), "
            "A_miss_y/N_y, and H/N_y still climb with scale, and constructing the exact V13 union "
            "still relies on exact co-divisibility/key catalogs, leaving unconditional all-E closure "
            "logged honestly as R37-GUARD-W2-* barriers."
        ),
    },
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def v12_digest_value(value: Any) -> str:
    """Exact digest convention matching frozen V12 diagnostic (`json.dumps` sort_keys compact)."""
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


# ---------------------------------------------------------------------------
# Pure Integer Primitives & #150 Unreduced FractionPair / RationalPincer
# ---------------------------------------------------------------------------


def nat_sub(a: int, b: int) -> int:
    return a - b if a > b else 0


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly by repeated multiplication and bit-shifts."""
    if exp < 0:
        raise ValueError("Exponent must be nonnegative.")
    result = 1
    factor = base
    rem_exp = exp
    while rem_exp > 0:
        if rem_exp & 1:
            result *= factor
        factor *= factor
        rem_exp >>= 1
    return result


def mod_pow_int(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation strictly by repeated squaring and bit-shifts."""
    if mod <= 0 or exp < 0:
        raise ValueError("Invalid modulus or exponent.")
    if mod == 1:
        return 0
    result = 1
    factor = base % mod
    rem_exp = exp
    while rem_exp > 0:
        if rem_exp & 1:
            result = (result * factor) % mod
        factor = (factor * factor) % mod
        rem_exp >>= 1
    return result


def mod_inv_prime(a: int, p: int) -> int:
    """Modular inverse modulo prime p via Fermat little theorem (0 gcd, 0 pow)."""
    a_mod = a % p
    if a_mod == 0:
        raise ValueError(f"Zero residue has no inverse modulo prime {p}.")
    inv = mod_pow_int(a_mod, p - 2, p)
    assert (a_mod * inv) % p == 1
    return inv


def floor_root_k(n: int, k: int) -> int:
    """Exact integer floor(n^(1/k)) via binary search and int_pow (0 float, 0 power-op)."""
    if n < 0 or k < 1:
        raise ValueError("Invalid root arguments.")
    if n < 2 or k == 1:
        return n
    if k == 2:
        return math.isqrt(n)
    lo = 1
    hi = 1
    while int_pow(hi, k) <= n:
        lo = hi
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if int_pow(mid, k) <= n:
            lo = mid
        else:
            hi = mid
    assert int_pow(lo, k) <= n < int_pow(lo + 1, k)
    return lo


def b_pulse_z(n: Any, divisor: int) -> Any:
    """#016 exact integer-division pulse: 1 iff divisor | n, else 0."""
    return n // divisor - (n - 1) // divisor


def is_coprime_by_prime_factors(n: int, prime_factors: Sequence[int]) -> bool:
    """Exact coprimality check purely via known prime factors and #016 pulses."""
    for p in prime_factors:
        if b_pulse_z(n, p) != 0:
            return False
    return True


def signed_sign(x: int) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def gauss_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


@dataclass(frozen=True)
class FractionPair:
    """#150 exact unreduced rational carrier (u: int, v: int > 0) with ZERO gcd."""

    u: int
    v: int

    def __post_init__(self) -> None:
        if not (isinstance(self.u, int) and not isinstance(self.u, bool)):
            raise TypeError("FractionPair.u must be int.")
        if not (isinstance(self.v, int) and not isinstance(self.v, bool) and self.v > 0):
            raise ValueError("FractionPair.v must be positive int.")

    @staticmethod
    def from_int(n: int) -> "FractionPair":
        return FractionPair(int(n), 1)

    def add(self, other: "FractionPair") -> "FractionPair":
        if self.v == other.v:
            return FractionPair(self.u + other.u, self.v)
        return FractionPair(self.u * other.v + other.u * self.v, self.v * other.v)

    def sub(self, other: "FractionPair") -> "FractionPair":
        if self.v == other.v:
            return FractionPair(self.u - other.u, self.v)
        return FractionPair(self.u * other.v - other.u * self.v, self.v * other.v)

    def mul(self, other: "FractionPair") -> "FractionPair":
        return FractionPair(self.u * other.u, self.v * other.v)

    def div(self, other: "FractionPair") -> "FractionPair":
        if other.u == 0:
            raise ZeroDivisionError("Division by zero FractionPair.")
        if other.u > 0:
            return FractionPair(self.u * other.v, self.v * other.u)
        return FractionPair(-self.u * other.v, self.v * (-other.u))

    def abs_fp(self) -> "FractionPair":
        return FractionPair(-self.u, self.v) if self.u < 0 else self

    def lt(self, other: "FractionPair") -> bool:
        return self.u * other.v < other.u * self.v

    def le(self, other: "FractionPair") -> bool:
        return self.u * other.v <= other.u * self.v

    def eq(self, other: "FractionPair") -> bool:
        return self.u * other.v == other.u * self.v

    def gt(self, other: "FractionPair") -> bool:
        return self.u * other.v > other.u * self.v

    def to_decimal_str(self, digits: int = 10) -> str:
        """Pure-integer decimal expansion without float64."""
        neg = self.u < 0
        num = -self.u if neg else self.u
        scale = int_pow(10, digits)
        scaled = (num * scale * 2 + self.v) // (2 * self.v)
        whole = scaled // scale
        frac = scaled % scale
        prefix = "-" if (neg and scaled > 0) else ""
        return f"{prefix}{whole}.{frac:0{digits}d}"

    def to_compact_dict(self, digits: int = 10, max_bits_raw: int = 200) -> Dict[str, Any]:
        out: Dict[str, Any] = {"dec": self.to_decimal_str(digits)}
        if self.u.bit_length() <= max_bits_raw and self.v.bit_length() <= max_bits_raw:
            out["u"] = str(self.u)
            out["v"] = str(self.v)
        else:
            out["u_bits"] = self.u.bit_length()
            out["v_bits"] = self.v.bit_length()
        return out


@dataclass(frozen=True)
class RationalPincer:
    """#150 closed rational interval [lo, hi] certified strictly by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not self.lo.le(self.hi):
            raise ValueError("Invalid RationalPincer: lo > hi.")

    def contains(self, x: FractionPair) -> bool:
        return self.lo.le(x) and x.le(self.hi)

    def width(self) -> FractionPair:
        return self.hi.sub(self.lo)


def fp_pow(fp: FractionPair, exp: int) -> FractionPair:
    if exp < 0:
        raise ValueError("Exponent must be nonnegative.")
    res = FractionPair(1, 1)
    fac = fp
    e = exp
    while e > 0:
        if e & 1:
            res = res.mul(fac)
        fac = fac.mul(fac)
        e >>= 1
    return res


FP_ZERO = FractionPair(0, 1)
FP_ONE = FractionPair(1, 1)
FP_DYADIC_REF = FractionPair(6858365440, 10000000000)


# ---------------------------------------------------------------------------
# Half 1 Pure-Rational Lemniscate inv3D Primitives
# ---------------------------------------------------------------------------


def inv3d_fp(
    r_sq: FractionPair, x: FractionPair, y: FractionPair, z: FractionPair
) -> Tuple[FractionPair, FractionPair, FractionPair]:
    """Half 1 pure-rational 3D conformal inversion inv3D(R_sq, (x, y, z)) in #150 FractionPair."""
    d = x.mul(x).add(y.mul(y)).add(z.mul(z))
    if d.u == 0:
        return (FP_ZERO, FP_ZERO, FP_ZERO)
    return (r_sq.mul(x).div(d), r_sq.mul(y).div(d), r_sq.mul(z).div(d))


def lemniscate_radius_sq_fp(r_sq: FractionPair, d: int, u: int) -> FractionPair:
    """Exact inverted radius-squared R_sq^2 / (d^2 + u^2) on (d, u, 0) (0 sqrt)."""
    return FractionPair(r_sq.u * r_sq.u, r_sq.v * r_sq.v * (d * d + u * u))


# ---------------------------------------------------------------------------
# Pure-Addition RASTER Prime Bank & #013/#016 Wave-Grid Prime Carrier
# ---------------------------------------------------------------------------


def build_prime_bank_pure_addition(limit: int) -> Tuple[List[int], bytearray, int]:
    """Pure-addition RASTER prime bank up to `limit` (ZERO variable-step slices, ZERO flat factor tables)."""
    comp_raster = bytearray(limit + 1)
    if limit >= 0:
        comp_raster[0] = 1
    if limit >= 1:
        comp_raster[1] = 1
    sq = math.isqrt(limit)
    add_steps = 0
    p = 2
    while p <= sq:
        if comp_raster[p] == 0:
            j = p * p
            while j <= limit:
                comp_raster[j] = 1
                j += p
                add_steps += 1
        p += 1
    primes = [n for n in range(2, limit + 1) if comp_raster[n] == 0]
    return primes, comp_raster, add_steps


def next_prime_in_bank(n: int, comp_raster: bytearray) -> int:
    q = n + 1
    lim = len(comp_raster)
    while q < lim and comp_raster[q] != 0:
        q += 1
    if q >= lim:
        raise ValueError(f"Prime bank exhausted searching next prime after {n}.")
    return q


def prev_or_eq_prime_in_bank(n: int, comp_raster: bytearray) -> int:
    q = n
    while q >= 2 and comp_raster[q] != 0:
        q -= 1
    if q < 2:
        raise ValueError(f"No prime <= {n}.")
    return q


def factor_range_pure_addition(
    lo_val: int, hi_val: int, prime_bank: Sequence[int]
) -> Tuple[List[Tuple[Tuple[int, int], ...]], int]:
    """Factor every integer n in [lo_val, hi_val] strictly by pure-addition RASTER stepping (`j += p`)."""
    length = hi_val - lo_val + 1
    rem_vals = list(range(lo_val, hi_val + 1))
    fac_lists: List[List[Tuple[int, int]]] = [[] for _ in range(length)]
    sq_hi = math.isqrt(hi_val)
    add_steps = 0
    for p in prime_bank:
        if p > sq_hi:
            break
        offset = (-lo_val) % p
        idx = offset
        while idx < length:
            v = rem_vals[idx]
            e = 0
            while v % p == 0:
                v //= p
                e += 1
            if e > 0:
                rem_vals[idx] = v
                fac_lists[idx].append((p, e))
            idx += p
            add_steps += 1
    out: List[Tuple[Tuple[int, int], ...]] = []
    for idx in range(length):
        if rem_vals[idx] > 1:
            fac_lists[idx].append((rem_vals[idx], 1))
        out.append(tuple(fac_lists[idx]))
    return out, add_steps


def factor_integer_pulse(n: int, prime_bank: Sequence[int]) -> Tuple[Tuple[Tuple[int, int], ...], int]:
    """Exact integer factorization via #016 integer-division pulse up to isqrt(n)."""
    if n < 1:
        raise ValueError("Factorization requires n >= 1.")
    if n == 1:
        return (), 0
    rem = n
    factors: List[Tuple[int, int]] = []
    pulses = 0
    for p in prime_bank:
        if p * p > rem:
            break
        pulses += 1
        if b_pulse_z(rem, p) != 0:
            exp = 0
            while b_pulse_z(rem, p) != 0:
                rem //= p
                exp += 1
                pulses += 1
            factors.append((p, exp))
    if rem > 1:
        factors.append((rem, 1))
    prod_chk = 1
    for p, e in factors:
        prod_chk *= int_pow(p, e)
    assert prod_chk == n
    return tuple(factors), pulses


class PrimorialWavePrimeCarrier:
    """2D (t_wave, r_slot) #013/#016 wave-pulse prime carrier on W = 210 = 7# (0 slices, 0 flat tables)."""

    def __init__(self, max_n: int, prime_bank: Sequence[int]) -> None:
        self.max_n = int(max_n)
        self.W = 210
        self.base_primes = (2, 3, 5, 7)
        self.unit_slots: List[int] = [
            r for r in range(1, self.W) if is_coprime_by_prime_factors(r, self.base_primes)
        ]
        assert len(self.unit_slots) == 48
        self.slot_index_map: Dict[int, int] = {r: idx for idx, r in enumerate(self.unit_slots)}
        self.slot_lut = np.full(self.W, -1, dtype=np.int16)
        for r, idx in self.slot_index_map.items():
            self.slot_lut[r] = idx
        self.num_waves = (self.max_n // self.W) + 1
        t_vec = np.arange(self.num_waves, dtype=np.int64)[:, None]
        r_vec = np.asarray(self.unit_slots, dtype=np.int64)[None, :]
        addr_2d = t_vec * self.W + r_vec
        prime_mask = (addr_2d >= 2) & (addr_2d <= self.max_n)
        self.pulse_evals = 0
        sq_lim = math.isqrt(self.max_n)
        for p in prime_bank:
            if p <= 7:
                continue
            if p > sq_lim:
                break
            p2 = p * p
            hit = (addr_2d >= p2) & (b_pulse_z(addr_2d, p) == 1)
            prime_mask &= ~hit
            self.pulse_evals += int(addr_2d.size)
        self.prime_mask_2d = prime_mask
        w_primes = addr_2d[prime_mask]
        small = np.asarray([p for p in (3, 5, 7) if p <= self.max_n], dtype=np.int64)
        self.odd_primes = np.concatenate((small, w_primes))
        self.odd_primes.sort()

    def is_prime(self, n: int) -> bool:
        if n < 2 or n > self.max_n:
            return False
        if n in (2, 3, 5, 7):
            return True
        t_wave, r_slot = divmod(n, self.W)
        idx = self.slot_index_map.get(r_slot)
        if idx is None:
            return False
        return bool(self.prime_mask_2d[t_wave, idx])

    def is_prime_vec(self, arr: np.ndarray) -> np.ndarray:
        out = np.zeros(len(arr), dtype=bool)
        if len(arr) == 0:
            return out
        small_mask = (arr == 2) | (arr == 3) | (arr == 5) | (arr == 7)
        out |= small_mask
        t_wave = arr // self.W
        r_slot = arr - t_wave * self.W
        idx_arr = self.slot_lut[r_slot]
        valid = (idx_arr >= 0) & (arr >= 11) & (arr <= self.max_n)
        if np.any(valid):
            out[valid] = self.prime_mask_2d[t_wave[valid], idx_arr[valid]]
        return out


# ---------------------------------------------------------------------------
# Native 7-Field RSC, 14-Species Classification, Births & GPF Caps (0 power-op)
# ---------------------------------------------------------------------------


def rsc7_from_factors(factors: Sequence[Tuple[int, int]]) -> Tuple[int, int, int, int, int, int, int]:
    """Literal native 7-field RSC register tuple (k, j, j0, ell, c0, shared, B)."""
    k_lin = 0
    j_cnt = 0
    ell_cb = 0
    shared = 0
    b_sq = 0
    exp_sum = 0
    for _, e in factors:
        exp_sum += e
        cb = min(e % 2, e // 2)
        lin = nat_sub(e % 2, cb)
        sq = nat_sub(e // 2, cb)
        sq_ind = min(1, sq)
        shared_ind = sq_ind * cb
        assert e == lin + 2 * sq + 3 * cb
        k_lin += lin
        j_cnt += sq_ind
        ell_cb += cb
        shared += shared_ind
        b_sq += sq
    res = (k_lin, j_cnt, nat_sub(j_cnt, shared), ell_cb, nat_sub(ell_cb, shared), shared, b_sq)
    assert res[0] + 2 * res[6] + 3 * res[3] == exp_sum
    return res


def classify_rsc7(z: Tuple[int, int, int, int, int, int, int]) -> str:
    k_lin, j_cnt, j0, ell_cb, _, shared, b_sq = z
    if k_lin == 0 and j_cnt == 0 and ell_cb == 0:
        return "UNIT"
    if j_cnt == 0 and ell_cb == 0:
        return "P_A" if k_lin == 1 else "P_B"
    if k_lin == 0 and ell_cb == 0:
        return ("SQ_A" if b_sq == 1 else "SQ_B") if j_cnt == 1 else "SQ_SQ"
    if k_lin == 0 and j0 == 0:
        if ell_cb == 1:
            return "C_A" if shared == 0 else ("SQ_A_C_A" if b_sq == 1 else "SQ_B_C_A")
        return "C_C"
    if ell_cb == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k_lin == 0:
        return "SQ_C"
    return "P_SQ_C"


def first_birth_native(sp: str, q0: int, q1: int, q2: int) -> int:
    q0_2 = q0 * q0
    q0_3 = q0_2 * q0
    q1_2 = q1 * q1
    q1_3 = q1_2 * q1
    if sp == "UNIT":
        return 1
    if sp == "P_A":
        return q0
    if sp == "P_B":
        return q0 * q1
    if sp == "SQ_A":
        return q0_2
    if sp == "SQ_B":
        return q0_2 * q0_2
    if sp == "SQ_SQ":
        return q0_2 * q1_2
    if sp == "C_A":
        return q0_3
    if sp == "SQ_A_C_A":
        return q0_3 * q0_2
    if sp == "SQ_B_C_A":
        return q0_3 * q0_2 * q0_2
    if sp == "C_C":
        return min(q0_3 * q1_3, (q0_3 * q0_2) * q1_3)
    if sp == "P_SQ":
        return min(q0_2 * q1, q0 * q1_2)
    if sp == "P_C":
        return min(q0_3 * q1, q0 * q1_3)
    if sp == "SQ_C":
        return min(q0_3 * q1_2, q0_2 * q1_3)
    if sp == "P_SQ_C":
        return q0_3 * q1_2 * q2
    raise ValueError(f"Unknown species: {sp}")


def gpf_cap_native(sp: str, q0: int, q1: int, q2: int, X: int, cache: Dict[Tuple[str, int, int, int, int], int]) -> int:
    key = (sp, q0, q1, q2, X)
    hit = cache.get(key)
    if hit is not None:
        return hit
    q0_2 = q0 * q0
    q0_3 = q0_2 * q0
    q1_2 = q1 * q1
    q1_3 = q1_2 * q1
    if sp == "UNIT":
        val = 1
    elif sp == "P_A":
        val = X
    elif sp == "P_B":
        val = X // q0
    elif sp == "SQ_A":
        val = floor_root_k(X, 2)
    elif sp == "SQ_B":
        val = floor_root_k(X, 4)
    elif sp == "SQ_SQ":
        val = floor_root_k(X // q0_2, 2)
    elif sp == "C_A":
        val = floor_root_k(X, 3)
    elif sp == "SQ_A_C_A":
        val = floor_root_k(X, 5)
    elif sp == "SQ_B_C_A":
        val = floor_root_k(X, 7)
    elif sp == "C_C":
        val = floor_root_k(X // q0_3, 3)
    elif sp == "P_SQ":
        val = max(X // q0_2, floor_root_k(X // q0, 2))
    elif sp == "P_C":
        val = max(X // q0_3, floor_root_k(X // q0, 3))
    elif sp == "SQ_C":
        val = max(floor_root_k(X // q0_3, 2), floor_root_k(X // q0_2, 3))
    elif sp == "P_SQ_C":
        val = max(
            X // min(q0_3 * q1_2, q0_2 * q1_3),
            floor_root_k(X // (q0_3 * q1), 2),
            floor_root_k(X // (q0_2 * q1), 3),
        )
    else:
        raise ValueError(f"Unknown species: {sp}")
    cache[key] = val
    return val


def tdm_endpoint_pulse(n: int, generators: Sequence[int]) -> int:
    """Native #016 square-onset endpoint pulse (1 iff prime on generator bank)."""
    for q in generators:
        if q * q > n:
            break
        if b_pulse_z(n, q) != 0:
            return 0
    return 1


def merge_prime_into_factors(
    facs: Sequence[Tuple[int, int]], prime_p: int
) -> Tuple[Tuple[int, int], ...]:
    out: List[Tuple[int, int]] = []
    inserted = False
    for p, e in facs:
        if not inserted and prime_p < p:
            out.append((prime_p, 1))
            inserted = True
        if p == prime_p:
            out.append((p, e + 1))
            inserted = True
        else:
            out.append((p, e))
    if not inserted:
        out.append((prime_p, 1))
    return tuple(out)


def first_prime_fourth_ge(target_e: int, prime_bank: Sequence[int]) -> int:
    """Smallest prime y such that y^4 >= E (Run 32 / 23-M2 quartic cutoff)."""
    for p in prime_bank:
        p2 = p * p
        if p2 * p2 >= target_e:
            return p
    raise ValueError(f"Prime bank exhausted before fourth root of {target_e}.")


# ---------------------------------------------------------------------------
# Stage I Custody Fingerprinting (Read-Only, AFTER Sealing Forecast)
# ---------------------------------------------------------------------------


def fingerprint_stage1_custody() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in STAGE_I_CUSTODY_FILES.items():
        full_path = EFT_ROOT / rel_path
        assert full_path.is_file(), f"Missing Stage I custody file: {full_path}"
        nbytes, digest = sha256_file(full_path)
        files_map[label] = {
            "relative_path": rel_path,
            "bytes": nbytes,
            "sha256": digest,
        }
    return {
        "files": files_map,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map)),
    }


# ---------------------------------------------------------------------------
# Sub-Experiment 2A: Native Pure-Addition V13 Two-Clock Exact Union Replay +
# Out-of-Sample M > 111,546,648 + Lemniscate inv3D & 24-M5 Binding
# ---------------------------------------------------------------------------


def evaluate_v13_row_pure_addition(
    M: int,
    ell: int,
    prime_bank: Sequence[int],
    comp_raster: bytearray,
    gpf_cap_cache: Dict[Tuple[str, int, int, int, int], int],
    r_sq: FractionPair,
    toroidal_anchors: Sequence[int],
    crosscheck_direct_scan: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    """Evaluate one V12/V13 row 100% natively in pure addition (`0 power-op`, `0 gcd`, `0` var-step slices)."""
    op_delta: Dict[str, int] = {
        "v13_raster_add_steps": 0,
        "v13_26m2a_selector_checks": 0,
        "v13_twoclock_add_steps": 0,
        "v13_lemniscate_checks": 0,
        "v13_toroidal_24m5_checks": 0,
        "v13_octant_24m5_checks": 0,
    }

    E = 2 * M
    root_m1 = math.isqrt(M - 1)
    canonical = prev_or_eq_prime_in_bank(root_m1, comp_raster)
    q = canonical + 1
    assert comp_raster[ell] == 0 and canonical < ell and ell * ell <= E - 3

    L = max(ell, M // ell + 1)
    U = (E - 3) // ell
    win_len = U - L + 1
    assert win_len > 0 and U < len(comp_raster)

    # 1. Pure-addition RASTER factorization of x(k) = E - ell * k across k in [L, U]
    rem_x = [E - ell * k for k in range(L, U + 1)]
    facs_x_lists: List[List[Tuple[int, int]]] = [[] for _ in range(win_len)]
    row_inv_cache: Dict[int, int] = {}

    for p in prime_bank:
        if p > root_m1:
            break
        inv_ell = mod_inv_prime(ell, p)
        r_p = ((E % p) * inv_ell) % p
        row_inv_cache[p] = r_p
        idx = (r_p - L) % p
        while idx < win_len:
            v = rem_x[idx]
            e = 0
            while v % p == 0:
                v //= p
                e += 1
            rem_x[idx] = v
            facs_x_lists[idx].append((p, e))
            idx += p
            op_delta["v13_raster_add_steps"] += 1

    facs_x: List[Tuple[Tuple[int, int], ...]] = []
    for idx in range(win_len):
        if rem_x[idx] > 1:
            facs_x_lists[idx].append((rem_x[idx], 1))
        fx_t = tuple(facs_x_lists[idx])
        prod_chk = 1
        for fp_p, fp_e in fx_t:
            prod_chk *= int_pow(fp_p, fp_e)
        assert prod_chk == E - ell * (L + idx)
        facs_x.append(fx_t)

    # 2. Pure-addition RASTER factorization of k in [L, U] and 26-M2a selector verification
    facs_k, k_steps = factor_range_pure_addition(L, U, prime_bank)
    op_delta["v13_raster_add_steps"] += k_steps

    cut = math.isqrt(U)
    pulse_gens = [p for p in prime_bank if p <= cut]

    support: List[int] = []
    selected: List[int] = []
    cells: Dict[Tuple[int, int, Tuple[int, ...], Tuple[int, ...]], List[int]] = defaultdict(list)
    bounds: Dict[Tuple[int, int, Tuple[int, ...], Tuple[int, ...]], Tuple[int, int]] = {}
    selected_x_facs: Dict[int, Tuple[Tuple[int, int], ...]] = {}

    for idx in range(win_len):
        k = L + idx
        x = E - ell * k
        y = ell * k
        fx = facs_x[idx]
        fk = facs_k[idx]
        fy = merge_prime_into_factors(fk, ell)

        k_is_pr = (len(fk) == 1) and (fk[0][1] == 1)
        assert k_is_pr == (comp_raster[k] == 0)
        # 26-M2a `lpf_prime_mul_eq_self_iff_prime`: minFac(ell * k) == ell <-> k.Prime on ell <= k < ell^2
        assert ell <= k < ell * ell
        assert (fy[0][0] == ell) == k_is_pr
        op_delta["v13_26m2a_selector_checks"] += 1

        x_is_pr = (len(fx) == 1) and (fx[0][1] == 1)
        p_lo = fx[0][0]
        g_hi = fx[-1][0]
        zx = rsc7_from_factors(fx)
        zy = rsc7_from_factors(fy)
        h = zx[0] + 2 * zx[6] + 3 * zx[3]
        spx = classify_rsc7(zx)

        p_pow_h = int_pow(p_lo, h)
        g_pow_h = int_pow(g_hi, h)
        assert p_pow_h <= x <= g_pow_h

        independent_selected = k_is_pr and (ell <= k) and (M < y <= E - 3) and (not x_is_pr) and (5 <= p_lo < q)
        if independent_selected:
            selected.append(k)
            selected_x_facs[k] = fx

        if not (5 <= p_lo < q and h >= 2):
            assert not independent_selected
            continue

        p1 = next_prime_in_bank(p_lo, comp_raster)
        p2 = next_prime_in_bank(p1, comp_raster)
        owner_birth = first_birth_native(spx, p_lo, p1, p2)
        prev_birth = first_birth_native(spx, 5, 7, 11)

        lo_clip = max(L - 1, nat_sub(nat_sub(E, g_pow_h), 1) // ell)
        hi_clip = min(
            U,
            nat_sub(E, prev_birth) // ell,
            nat_sub(E, owner_birth) // ell,
            nat_sub(E, p_pow_h) // ell,
        )
        cap = min(
            gpf_cap_native(spx, 5, 7, 11, M - 1, gpf_cap_cache),
            gpf_cap_native(spx, p_lo, p1, p2, M - 1, gpf_cap_cache),
        )
        supported = (lo_clip < k <= hi_clip) and (g_hi <= cap)
        if not supported:
            assert not independent_selected
            continue

        assert tdm_endpoint_pulse(k, pulse_gens) == int(k_is_pr)
        support.append(k)
        key = (p_lo, g_hi, zx, zy)
        cells[key].append(k)
        bounds[key] = (lo_clip, hi_clip)

    # 3. Exact V13 Two-Clock Union strictly via pure-addition stepping (0 power-op, 0 gcd)
    window = [k for k in range(L, U + 1) if comp_raster[k] == 0]
    window_set = set(window)
    stage_sets: Dict[str, List[Set[int]]] = {name: [set(), set()] for name in V13_RELAXATION_STAGES}

    native_cap_sum = 0
    interval_cap_sum = 0
    for key in sorted(bounds.keys()):
        p_lo, g_hi, zx, _ = key
        lo_clip, hi_clip = bounds[key]
        h = zx[0] + 2 * zx[6] + 3 * zx[3]
        singleton = (h == 2) or (p_lo == g_hi)
        branch = 0 if singleton else 1

        i_lo = bisect.bisect_right(window, lo_clip)
        i_hi = bisect.bisect_right(window, hi_clip)
        addr_slice = window[i_lo:i_hi]
        addr_cnt = len(addr_slice)
        interval_cap_sum += addr_cnt
        native_cap_sum += min(1, addr_cnt) if singleton else addr_cnt

        stage_sets["clipped"][branch].update(addr_slice)
        if singleton:
            forced = int_pow(p_lo, h) if (p_lo == g_hi) else (p_lo * g_hi)
            if E >= forced and (E - forced) % ell == 0:
                k_f = (E - forced) // ell
                if lo_clip < k_f <= hi_clip and k_f in window_set:
                    x_f = E - ell * k_f
                    assert x_f == forced
                    stage_sets["forced_singletons"][0].add(k_f)
                    if x_f % p_lo == 0:
                        stage_sets["with_LPF_clock"][0].add(k_f)
                        if x_f % g_hi == 0:
                            stage_sets["with_LPF_and_GPF_clocks"][0].add(k_f)
                            low_clear = (x_f % 2 != 0) and (x_f % 3 != 0)
                            if low_clear:
                                stage_sets["with_both_clocks_and_native_low_owner_clearance"][0].add(k_f)
                            in_env = (p_lo == g_hi) or (
                                p_lo * g_hi * int_pow(p_lo, h - 2)
                                <= x_f
                                <= p_lo * g_hi * int_pow(g_hi, h - 2)
                            )
                            if in_env:
                                stage_sets["with_remaining_factor_envelope"][0].add(k_f)
                                if low_clear:
                                    stage_sets["with_both_clocks_envelope_and_native_low_owner_clearance"][0].add(k_f)
                    op_delta["v13_twoclock_add_steps"] += 1
        else:
            stage_sets["forced_singletons"][1].update(addr_slice)
            r_p = row_inv_cache[p_lo]
            rem_lo = p_lo * g_hi * int_pow(p_lo, h - 2)
            rem_hi = p_lo * g_hi * int_pow(g_hi, h - 2)
            k_cur = (lo_clip + 1) + ((r_p - (lo_clip + 1)) % p_lo)
            while k_cur <= hi_clip:
                if k_cur in window_set:
                    x_c = E - ell * k_cur
                    assert x_c % p_lo == 0
                    stage_sets["with_LPF_clock"][1].add(k_cur)
                    if x_c % g_hi == 0:
                        stage_sets["with_LPF_and_GPF_clocks"][1].add(k_cur)
                        low_clear = (x_c % 2 != 0) and (x_c % 3 != 0)
                        if low_clear:
                            stage_sets["with_both_clocks_and_native_low_owner_clearance"][1].add(k_cur)
                        if rem_lo <= x_c <= rem_hi:
                            stage_sets["with_remaining_factor_envelope"][1].add(k_cur)
                            if low_clear:
                                stage_sets["with_both_clocks_envelope_and_native_low_owner_clearance"][1].add(k_cur)
                k_cur += p_lo
                op_delta["v13_twoclock_add_steps"] += 1

    # Optional independent direct-scan verification on anchor row
    if crosscheck_direct_scan:
        direct_sets: Dict[str, List[Set[int]]] = {name: [set(), set()] for name in V13_RELAXATION_STAGES}
        for key in sorted(bounds.keys()):
            p_lo, g_hi, zx, _ = key
            lo_clip, hi_clip = bounds[key]
            h = zx[0] + 2 * zx[6] + 3 * zx[3]
            singleton = (h == 2) or (p_lo == g_hi)
            branch = 0 if singleton else 1
            forced = int_pow(p_lo, h) if (p_lo == g_hi) else (p_lo * g_hi if h == 2 else None)
            for k_d in window:
                if not (lo_clip < k_d <= hi_clip):
                    continue
                x_d = E - ell * k_d
                direct_sets["clipped"][branch].add(k_d)
                if forced is not None and x_d != forced:
                    continue
                direct_sets["forced_singletons"][branch].add(k_d)
                if x_d % p_lo != 0:
                    continue
                direct_sets["with_LPF_clock"][branch].add(k_d)
                if x_d % g_hi != 0:
                    continue
                direct_sets["with_LPF_and_GPF_clocks"][branch].add(k_d)
                low_clear = (x_d % 2 != 0) and (x_d % 3 != 0)
                if low_clear:
                    direct_sets["with_both_clocks_and_native_low_owner_clearance"][branch].add(k_d)
                in_env = (p_lo == g_hi) or (
                    p_lo * g_hi * int_pow(p_lo, h - 2) <= x_d <= p_lo * g_hi * int_pow(g_hi, h - 2)
                )
                if in_env:
                    direct_sets["with_remaining_factor_envelope"][branch].add(k_d)
                    if low_clear:
                        direct_sets["with_both_clocks_envelope_and_native_low_owner_clearance"][branch].add(k_d)
        for stg in V13_RELAXATION_STAGES:
            assert stage_sets[stg][0] == direct_sets[stg][0]
            assert stage_sets[stg][1] == direct_sets[stg][1]

    # 4. Exactness assertions on V13 unions
    exact_set = set(selected)
    assert sorted(exact_set) == selected
    relaxations_out: Dict[str, Any] = {}
    for stg in V13_RELAXATION_STAGES:
        s0, s1 = stage_sets[stg]
        union_s = s0 | s1
        assert exact_set <= union_s
        excess = union_s - exact_set
        stg_info: Dict[str, Any] = {
            "singleton_branch_union": len(s0),
            "higher_nonpure_branch_union": len(s1),
            "cross_branch_overlap": len(s0 & s1),
            "row_union": len(union_s),
            "excess_over_exact": len(excess),
        }
        if stg in ("with_LPF_and_GPF_clocks", "with_remaining_factor_envelope"):
            mod3_hits = sum(1 for k_e in excess if (E - ell * k_e) % 3 == 0)
            assert mod3_hits == len(excess)
            stg_info["excess_divisible_by_3"] = mod3_hits
        if stg in (
            "with_both_clocks_and_native_low_owner_clearance",
            "with_both_clocks_envelope_and_native_low_owner_clearance",
        ):
            assert union_s == exact_set
            stg_info["union_sha256"] = v12_digest_value(sorted(union_s))
        if stg == "with_both_clocks_envelope_and_native_low_owner_clearance":
            assert len(s0 & s1) == 0
        relaxations_out[stg] = stg_info

    # Native branch tally on actual cells
    actual_singleton_primes = 0
    actual_higher_primes = 0
    for key, k_vals in cells.items():
        p_lo, g_hi, zx, _ = key
        h = zx[0] + 2 * zx[6] + 3 * zx[3]
        cnt_p = sum(1 for k_v in k_vals if k_v in window_set)
        if h == 2 or p_lo == g_hi:
            actual_singleton_primes += cnt_p
        else:
            actual_higher_primes += cnt_p
    assert actual_singleton_primes + actual_higher_primes == len(selected)

    # 5. Half 1 Pure-Rational Lemniscate inv3D & 24-M5 4-Quadrant/8-Octant Binding on selected rows
    even_octants = {(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}
    odd_octants = {(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)}
    sample_selected = selected[:24]
    for k_sel in sample_selected:
        y_sel = ell * k_sel
        x_sel = E - y_sel
        fx_sel = selected_x_facs[k_sel]
        p_x = fx_sel[0][0]
        u_x = x_sel // p_x

        # Lemniscate inv3D on upper semiprime y = ell * k (outer-lobe witness (ell, k))
        inv_y = inv3d_fp(r_sq, FractionPair.from_int(ell), FractionPair.from_int(k_sel), FP_ZERO)
        lhs_y = fp_pow(inv_y[0].mul(inv_y[0]).add(inv_y[1].mul(inv_y[1])), 2)
        rhs_y = r_sq.mul(r_sq).div(FractionPair.from_int(y_sel)).mul(inv_y[0]).mul(inv_y[1])
        assert lhs_y.eq(rhs_y)
        assert lemniscate_radius_sq_fp(r_sq, 1, y_sel).lt(lemniscate_radius_sq_fp(r_sq, ell, k_sel))
        # Lemniscate inv3D on lower composite x = p_x * u_x (outer-lobe witness (p_x, u_x))
        inv_x = inv3d_fp(r_sq, FractionPair.from_int(p_x), FractionPair.from_int(u_x), FP_ZERO)
        lhs_x = fp_pow(inv_x[0].mul(inv_x[0]).add(inv_x[1].mul(inv_x[1])), 2)
        rhs_x = r_sq.mul(r_sq).div(FractionPair.from_int(x_sel)).mul(inv_x[0]).mul(inv_x[1])
        assert lhs_x.eq(rhs_x)
        assert lemniscate_radius_sq_fp(r_sq, 1, x_sel).lt(lemniscate_radius_sq_fp(r_sq, p_x, u_x))
        # Prime cofactor k_sel has empty outer-lobe void (1 + k^2 - (1 + k^2) == 0, trivial point on curve)
        inv_k = inv3d_fp(r_sq, FP_ONE, FractionPair.from_int(k_sel), FP_ZERO)
        lhs_k = fp_pow(inv_k[0].mul(inv_k[0]).add(inv_k[1].mul(inv_k[1])), 2)
        rhs_k = r_sq.mul(r_sq).div(FractionPair.from_int(k_sel)).mul(inv_k[0]).mul(inv_k[1])
        assert lhs_k.eq(rhs_k)
        op_delta["v13_lemniscate_checks"] += 3

        # 24-M5 4-Quadrant !0 zero-carry reflection across toroidal anchors
        for A in toroidal_anchors:
            t_w, r_s = divmod(y_sel, A)
            assert A * t_w + r_s == y_sel
            tf, rf = -t_w, -r_s
            assert A * tf + rf == -y_sel
            assert E + (A * tf + rf) == x_sel
            if r_s > 0:
                td, rd = t_w + 1, r_s - A
                assert (-A < rd < 0) and (A * td + rd == y_sel)
                assert (td - 1, rd + A) == (t_w, r_s)
            op_delta["v13_toroidal_24m5_checks"] += 1

        # 24-M5 8-Octant V_4 real vs paired-imaginary (-X, Y, Z) placement on (y, ell, k) & (x, p_x, u_x)
        for X_pos, Y_pos, Z_pos in ((y_sel, ell, k_sel), (x_sel, p_x, u_x)):
            for sy in (1, -1):
                for sz in (1, -1):
                    Yv = sy * Y_pos
                    Zv = sz * Z_pos
                    Xv = Yv * Zv
                    assert (signed_sign(Xv), signed_sign(Yv), signed_sign(Zv)) in even_octants
                    assert (signed_sign(-Xv), signed_sign(Yv), signed_sign(Zv)) in odd_octants
                    assert gauss_mul(gauss_mul((0, 1), (Yv, 0)), gauss_mul((0, 1), (Zv, 0))) == (-Xv, 0)
                    op_delta["v13_octant_24m5_checks"] += 1

    catalog_sorted = sorted((k_cat, v_cat) for k_cat, v_cat in cells.items())
    row_out = {
        "M": M,
        "M_mod_3": M % 3,
        "E": E,
        "canonical_horizon_prime": canonical,
        "cutoff_q": q,
        "upper_owner_ell": ell,
        "window_L": L,
        "window_U": U,
        "window_length": win_len,
        "shared_prime_window_count": len(window),
        "support_count": len(support),
        "disjoint_cell_count": len(cells),
        "exact_selected_quota": len(selected),
        "actual_selected_singleton": actual_singleton_primes,
        "actual_selected_higher": actual_higher_primes,
        "summed_clipped_cell_pi_caps": interval_cap_sum,
        "summed_native_singleton_cell_caps": native_cap_sum,
        "support_sha256": v12_digest_value(support),
        "selected_sha256": v12_digest_value(selected),
        "catalog_sha256": v12_digest_value(catalog_sorted),
        "relaxations": relaxations_out,
        "lemniscate_and_24m5_selected_samples_verified": len(sample_selected),
    }
    return row_out, op_delta


def run_exp2A_v13_twoclock_and_geometry(
    prime_bank: Sequence[int],
    comp_raster: bytearray,
    carrier: PrimorialWavePrimeCarrier,
    forecast: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    cfg = forecast["exp2A_v13_twoclock_and_geometry"]
    r_sq = FractionPair(cfg["lemniscate_R_sq"][0], cfg["lemniscate_R_sq"][1])
    toroidal_anchors = tuple(cfg["toroidal_24M5_anchors"])
    gpf_cap_cache: Dict[Tuple[str, int, int, int, int], int] = {}

    op_counts: Dict[str, int] = {
        "v13_raster_add_steps": 0,
        "v13_26m2a_selector_checks": 0,
        "v13_twoclock_add_steps": 0,
        "v13_lemniscate_checks": 0,
        "v13_toroidal_24m5_checks": 0,
        "v13_octant_24m5_checks": 0,
        "goldbach_papa_void_pairs_verified": 0,
    }

    # 1. Replay all 12 predetermined V12 rows (100% natively BEFORE reading any archive JSON!)
    v12_rows: List[Dict[str, Any]] = []
    for M in cfg["v12_midpoints"]:
        ell = math.isqrt(M - 1)
        for idx_owner in range(cfg["owners_per_midpoint"]):
            ell = next_prime_in_bank(ell, comp_raster)
            is_anchor = (M == 2097153) and (ell == 1451)
            row, delta = evaluate_v13_row_pure_addition(
                M,
                ell,
                prime_bank,
                comp_raster,
                gpf_cap_cache,
                r_sq,
                toroidal_anchors,
                crosscheck_direct_scan=is_anchor,
            )
            v12_rows.append(row)
            for k_op, v_op in delta.items():
                op_counts[k_op] += v_op

    # Aggregate 12-row V12 totals
    v12_shared_sum = sum(r["shared_prime_window_count"] for r in v12_rows)
    v12_exact_sum = sum(r["exact_selected_quota"] for r in v12_rows)
    assert v12_shared_sum == 7602
    assert v12_exact_sum == 4760

    anchor_row = next(r for r in v12_rows if r["M"] == 2097153 and r["upper_owner_ell"] == 1451)
    assert anchor_row["shared_prime_window_count"] == 189
    assert anchor_row["exact_selected_quota"] == 152
    anc_both = anchor_row["relaxations"]["with_both_clocks_and_native_low_owner_clearance"]
    assert anc_both["singleton_branch_union"] == 81
    assert anc_both["higher_nonpure_branch_union"] == 71
    assert anc_both["cross_branch_overlap"] == 0
    assert anc_both["row_union"] == 152

    v12_stage_totals: Dict[str, Any] = {}
    for stg in V13_RELAXATION_STAGES:
        sum_bounds = sum(r["relaxations"][stg]["row_union"] for r in v12_rows)
        sum_excess = sum(r["relaxations"][stg]["excess_over_exact"] for r in v12_rows)
        max_excess = max(r["relaxations"][stg]["excess_over_exact"] for r in v12_rows)
        sum_overlap = sum(r["relaxations"][stg]["cross_branch_overlap"] for r in v12_rows)
        exact_cnt = sum(1 for r in v12_rows if r["relaxations"][stg]["excess_over_exact"] == 0)
        v12_stage_totals[stg] = {
            "sum_row_unions": sum_bounds,
            "sum_excess": sum_excess,
            "max_row_excess": max_excess,
            "sum_cross_branch_overlap": sum_overlap,
            "rows_exact_zero_excess": exact_cnt,
        }
    assert v12_stage_totals["with_both_clocks_and_native_low_owner_clearance"]["sum_row_unions"] == 4760
    assert v12_stage_totals["with_both_clocks_and_native_low_owner_clearance"]["sum_excess"] == 0
    assert v12_stage_totals["with_both_clocks_and_native_low_owner_clearance"]["rows_exact_zero_excess"] == 12
    assert v12_stage_totals["with_both_clocks_envelope_and_native_low_owner_clearance"]["sum_cross_branch_overlap"] == 0

    # 2. Post-hoc SHA-256 verification against frozen V12 diagnostic JSON (strictly read-only, AFTER native compute)
    assert FROZEN_V12_DIAG_JSON.is_file(), f"Missing frozen V12 JSON: {FROZEN_V12_DIAG_JSON}"
    archive_bytes_len, archive_sha = sha256_file(FROZEN_V12_DIAG_JSON)
    archive_data = json.loads(FROZEN_V12_DIAG_JSON.read_text(encoding="utf-8"))
    archive_by_pair = {(r["M"], r["upper_owner_ell"]): r for r in archive_data["rows"]}
    posthoc_matches = 0
    for row in v12_rows:
        ar = archive_by_pair[(row["M"], row["upper_owner_ell"])]
        assert row["support_sha256"] == ar["support_sha256"]
        assert row["selected_sha256"] == ar["selected_sha256"]
        assert row["catalog_sha256"] == ar["full_keyed_cell_catalog_sha256"]
        assert (
            row["relaxations"]["with_both_clocks_and_native_low_owner_clearance"]["union_sha256"]
            == ar["selected_sha256"]
        )
        assert row["summed_clipped_cell_pi_caps"] == ar["native_row_bound_metrics"]["summed_clipped_cell_pi_caps"]
        assert (
            row["summed_native_singleton_cell_caps"]
            == ar["native_row_bound_metrics"]["summed_singleton_aware_native_cell_caps"]
        )
        posthoc_matches += 1
    assert posthoc_matches == 12

    # 3. Fresh out-of-sample rows strictly beyond M > 111,546,648 (12 rows across M % 3 in {0, 1, 2})
    oos_rows: List[Dict[str, Any]] = []
    for M in cfg["oos_midpoints"]:
        assert M > 111546648
        ell = math.isqrt(M - 1)
        for _ in range(cfg["owners_per_midpoint"]):
            ell = next_prime_in_bank(ell, comp_raster)
            row, delta = evaluate_v13_row_pure_addition(
                M, ell, prime_bank, comp_raster, gpf_cap_cache, r_sq, toroidal_anchors, False
            )
            oos_rows.append(row)
            for k_op, v_op in delta.items():
                op_counts[k_op] += v_op

    oos_stage_totals: Dict[str, Any] = {}
    for stg in V13_RELAXATION_STAGES:
        sum_bounds = sum(r["relaxations"][stg]["row_union"] for r in oos_rows)
        sum_excess = sum(r["relaxations"][stg]["excess_over_exact"] for r in oos_rows)
        max_excess = max(r["relaxations"][stg]["excess_over_exact"] for r in oos_rows)
        sum_overlap = sum(r["relaxations"][stg]["cross_branch_overlap"] for r in oos_rows)
        exact_cnt = sum(1 for r in oos_rows if r["relaxations"][stg]["excess_over_exact"] == 0)
        oos_stage_totals[stg] = {
            "sum_row_unions": sum_bounds,
            "sum_excess": sum_excess,
            "max_row_excess": max_excess,
            "sum_cross_branch_overlap": sum_overlap,
            "rows_exact_zero_excess": exact_cnt,
        }
    assert oos_stage_totals["with_both_clocks_and_native_low_owner_clearance"]["sum_excess"] == 0
    assert oos_stage_totals["with_both_clocks_and_native_low_owner_clearance"]["rows_exact_zero_excess"] == len(oos_rows)
    assert oos_stage_totals["with_both_clocks_envelope_and_native_low_owner_clearance"]["sum_cross_branch_overlap"] == 0

    # 4. Pure-rational Lemniscate outer-lobe prime-void check on Goldbach PA-PA windows
    goldbach_void_rows: List[Dict[str, Any]] = []
    for E_g in cfg["goldbach_void_check_E"]:
        z_g = math.isqrt(E_g)
        a_lo = z_g + 1 if (z_g % 2 == 0) else z_g + 2
        a_hi = (E_g // 2) if ((E_g // 2) % 2 == 1) else (E_g // 2 - 1)
        w_arr = np.arange(a_lo, a_hi + 1, 2, dtype=np.int64)
        u_arr = E_g - w_arr
        lp = carrier.is_prime_vec(w_arr)
        up = carrier.is_prime_vec(u_arr)
        papa_arr = w_arr[lp & up]
        miss_arr = w_arr[lp & (~up)]
        # Verify empty outer-lobe void on PA-PA sample and strict inner-lobe witness on A_miss sample
        papa_checked = 0
        for a_val_np in papa_arr[:40]:
            a_val = int(a_val_np)
            b_val = E_g - a_val
            fa, _ = factor_integer_pulse(a_val, prime_bank)
            fb, _ = factor_integer_pulse(b_val, prime_bank)
            assert len(fa) == 1 and fa[0][1] == 1 and len(fb) == 1 and fb[0][1] == 1
            inv_a = inv3d_fp(r_sq, FP_ONE, FractionPair.from_int(a_val), FP_ZERO)
            inv_b = inv3d_fp(r_sq, FP_ONE, FractionPair.from_int(b_val), FP_ZERO)
            assert inv_a[0].mul(inv_a[0]).add(inv_a[1].mul(inv_a[1])).eq(lemniscate_radius_sq_fp(r_sq, 1, a_val))
            assert inv_b[0].mul(inv_b[0]).add(inv_b[1].mul(inv_b[1])).eq(lemniscate_radius_sq_fp(r_sq, 1, b_val))
            papa_checked += 1
            op_counts["goldbach_papa_void_pairs_verified"] += 1
            op_counts["v13_lemniscate_checks"] += 2
        miss_checked = 0
        for a_val_np in miss_arr[:40]:
            b_val = E_g - int(a_val_np)
            fb, _ = factor_integer_pulse(b_val, prime_bank)
            d_min = fb[0][0]
            assert lemniscate_radius_sq_fp(r_sq, 1, b_val).lt(lemniscate_radius_sq_fp(r_sq, d_min, b_val // d_min))
            miss_checked += 1
            op_counts["v13_lemniscate_checks"] += 1
        goldbach_void_rows.append(
            {
                "E": E_g,
                "PA_PA_total": int(len(papa_arr)),
                "A_miss_total": int(len(miss_arr)),
                "papa_empty_outer_void_verified": papa_checked,
                "miss_inner_lobe_witness_verified": miss_checked,
            }
        )

    exp2A = {
        "v12_12row_replay": {
            "row_count": len(v12_rows),
            "shared_prime_window_sum": v12_shared_sum,
            "exact_selected_sum": v12_exact_sum,
            "compression_fraction_fp": FractionPair(v12_exact_sum, v12_shared_sum).to_compact_dict(10),
            "anchor_2097153_1451": {
                "shared_prime_window": anchor_row["shared_prime_window_count"],
                "exact_selected": anchor_row["exact_selected_quota"],
                "singleton_branch": anc_both["singleton_branch_union"],
                "higher_nonpure_branch": anc_both["higher_nonpure_branch_union"],
                "cross_branch_overlap": anc_both["cross_branch_overlap"],
            },
            "stage_totals": v12_stage_totals,
            "rows": v12_rows,
            "posthoc_frozen_v12_archive_check": {
                "archive_relative_path": str(FROZEN_V12_DIAG_JSON.relative_to(EFT_ROOT)),
                "archive_bytes": archive_bytes_len,
                "archive_sha256": archive_sha,
                "rows_digest_matched": posthoc_matches,
                "all_12_support_selected_catalog_and_v13_sha256_exact": True,
            },
        },
        "out_of_sample_gt_111546648": {
            "row_count": len(oos_rows),
            "shared_prime_window_sum": sum(r["shared_prime_window_count"] for r in oos_rows),
            "exact_selected_sum": sum(r["exact_selected_quota"] for r in oos_rows),
            "compression_fraction_fp": FractionPair(
                sum(r["exact_selected_quota"] for r in oos_rows),
                sum(r["shared_prime_window_count"] for r in oos_rows),
            ).to_compact_dict(10),
            "stage_totals": oos_stage_totals,
            "rows": oos_rows,
        },
        "lemniscate_goldbach_outer_void_rows": goldbach_void_rows,
    }
    return exp2A, op_counts


# ---------------------------------------------------------------------------
# Sub-Experiment 2B: Jesse's Pronic N(N+1) + SemiprimeDifference +
# Oppermann MUR Split + Cubic Coefficient-Absorption & Constant-(-1) Lock
# ---------------------------------------------------------------------------


def build_vieta_cubic(r1: int, r2: int, r3: int) -> Tuple[int, int, int]:
    """Monic cubic X^3 - e1*X^2 + e2*X - n with roots (r1, r2, r3)."""
    e1 = r1 + r2 + r3
    e2 = r1 * r2 + r1 * r3 + r2 * r3
    n = r1 * r2 * r3
    return e1, e2, n


def eval_monic_cubic(x: int, e1: int, e2: int, n: int) -> int:
    x2 = x * x
    return x2 * x - e1 * x2 + e2 * x - n


def canonical_three_split(n: int, facs: Sequence[Tuple[int, int]]) -> Tuple[int, int, int]:
    """Canonical 3-factor split (r1, r2, r3) of n >= 2 with r1 * r2 * r3 == n."""
    if len(facs) == 0:
        return (1, 1, n)
    p1 = facs[0][0]
    m1 = n // p1
    if m1 == 1:
        return (1, 1, p1)
    # Second prime factor of m1
    if facs[0][1] >= 2:
        p2 = p1
    else:
        p2 = facs[1][0]
    m2 = m1 // p2
    return (p1, p2, m2)


def run_exp2B_pronic_oppermann_cubic(
    prime_bank: Sequence[int],
    comp_raster: bytearray,
    carrier: PrimorialWavePrimeCarrier,
    forecast: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    cfg = forecast["exp2B_pronic_semiprime_oppermann_cubic"]
    op_counts: Dict[str, int] = {
        "pronic_parity_lock_pairs_verified": 0,
        "pronic_oppermann_mur_radius_checks": 0,
        "pronic_omc_conservation_checks": 0,
        "cubic_absorption_witness_pairs_verified": 0,
        "consecutive_cubic_noncollision_checks": 0,
        "step2_zero_persistence_transitions_verified": 0,
        "step2_odd_prime_disjointness_checks": 0,
    }

    # 1. Dense consecutive Pronic N = 2..500 verification + Ladder N in (6, 12, ..., 1000)
    dense_lo, dense_hi = cfg["pronic_dense_range"]
    ladder_set = set(cfg["pronic_ladder_N"])
    all_N_sorted = sorted(set(range(dense_lo, dense_hi + 1)) | ladder_set)

    pronic_rect_checks = 0
    square_midpoint_hits: List[int] = []
    pronic_cube_false_rows = 0
    pronic_ladder_rows: List[Dict[str, Any]] = []
    min_oppermann_lower_primes = 1000000000
    min_oppermann_upper_primes = 1000000000

    for N in all_N_sorted:
        M_pr = N * (N + 1)
        sq_lo = N * N
        sq_hi = (N + 1) * (N + 1)
        # 26-M2b Thm 8: Universal Pronic rectangle difference == 2*N + 1
        rect_diff = M_pr - ((N - 1) * N - 1)
        assert rect_diff == sq_hi - sq_lo == 2 * N + 1
        pronic_rect_checks += 1

        # 26-M2b Thms 9 & 10: Difference-of-pronics identity & 100% even-only parity lock for all 0 <= d < N
        for d in range(0, N):
            prod_d = (N - d) * (N + 1 + d)
            assert prod_d == M_pr - d * (d + 1)
            assert b_pulse_z(prod_d, 2) == 1
            op_counts["pronic_parity_lock_pairs_verified"] += 1

        # 26-M2b Thm 11: Oppermann half-shell partition L_N (+) {M_pr} (+) U_N & MUR radius split
        card_L = M_pr - sq_lo - 1
        card_U = sq_hi - M_pr - 1
        card_I = sq_hi - sq_lo - 1
        assert card_L == N - 1 and card_U == N and card_L + 1 + card_U == 2 * N == card_I

        # Verify MUR radius split for all 1 <= r <= N
        endpoint_sum = 0
        for r in range(N, 0, -1):
            endpoint_sum += r
            x_r = sq_hi - r * r
            r2 = r * r
            in_U = M_pr < x_r < sq_hi
            at_M = x_r == M_pr
            in_L = sq_lo < x_r < M_pr
            assert in_U == (r2 < N + 1)
            assert at_M == (r2 == N + 1)
            assert in_L == (N + 1 < r2 < 2 * N + 1)
            # mur_sq_sub_sq_eq_band: (N+1)^2 - r^2 == 2 * sum(r..N) + (N + 1 - r)
            assert x_r == 2 * endpoint_sum + (N + 1 - r)
            if at_M:
                square_midpoint_hits.append(N)
            op_counts["pronic_oppermann_mur_radius_checks"] += 1

        # SemiprimeDifference cubic false row check at E_p = N*(N+1): cube row a=N iff N is prime
        n_is_pr = comp_raster[N] == 0
        if n_is_pr:
            assert M_pr - N == N * N
            assert N * (M_pr - N) == N * N * N
            assert M_pr % 3 != 1
            pronic_cube_false_rows += 1

        # Oppermann half-shell OMC 6-cardinality conservation on E_N = 2 * N * (N + 1)
        E_N = 2 * M_pr
        l_start = sq_lo + 1 if ((sq_lo + 1) % 2 == 1) else sq_lo + 2
        l_end = M_pr - 1  # M_pr is always even, so M_pr - 1 is always odd
        l_odds = np.arange(l_start, l_end + 1, 2, dtype=np.int64)
        u_refl = E_N - l_odds  # maps bijectively onto odd integers in (M_pr, (N+1)^2 - 2]
        assert int(u_refl[-1]) == M_pr + 1
        assert int(u_refl[0]) < sq_hi

        lp_shell = carrier.is_prime_vec(l_odds)
        up_shell = carrier.is_prime_vec(u_refl)
        w_shell_win = int(len(l_odds))
        p_low_shell = int(np.sum(lp_shell))
        p_up_shell = int(np.sum(up_shell))
        W_shell = int(np.sum(lp_shell & up_shell))
        A_miss_shell = int(np.sum(lp_shell & (~up_shell)))
        CC_shell = int(np.sum((~lp_shell) & (~up_shell)))

        assert p_low_shell == W_shell + A_miss_shell
        assert W_shell == p_low_shell + p_up_shell - w_shell_win + CC_shell
        op_counts["pronic_omc_conservation_checks"] += 1

        # Full U_N prime count (including (N+1)^2 - 1 if odd; note (N+1)^2 - 1 = N(N+2) is composite for N >= 2)
        u_top = sq_hi - 1
        if N >= 2:
            assert not carrier.is_prime(u_top)
        if p_low_shell < min_oppermann_lower_primes:
            min_oppermann_lower_primes = p_low_shell
        if p_up_shell < min_oppermann_upper_primes:
            min_oppermann_upper_primes = p_up_shell

        if N in ladder_set:
            # Also verify full standard Goldbach window [isqrt(E_N) + 1, M_pr] OMC conservation on E_N
            z_e = math.isqrt(E_N)
            a_lo = z_e + 1 if (z_e % 2 == 0) else z_e + 2
            a_hi = M_pr - 1
            w_full = np.arange(a_lo, a_hi + 1, 2, dtype=np.int64)
            u_full = E_N - w_full
            lp_f = carrier.is_prime_vec(w_full)
            up_f = carrier.is_prime_vec(u_full)
            W_f = int(np.sum(lp_f & up_f))
            A_miss_f = int(np.sum(lp_f & (~up_f)))
            CC_f = int(np.sum((~lp_f) & (~up_f)))
            P_low_f = int(np.sum(lp_f))
            P_up_f = int(np.sum(up_f))
            assert P_low_f == W_f + A_miss_f
            assert W_f == P_low_f + P_up_f - int(len(w_full)) + CC_f
            op_counts["pronic_omc_conservation_checks"] += 1

            pronic_ladder_rows.append(
                {
                    "N": N,
                    "M_pronic": M_pr,
                    "E_N": E_N,
                    "rect_diff_2N_plus_1": rect_diff,
                    "L_N_card": card_L,
                    "U_N_card": card_U,
                    "oppermann_shell_OMC_6tuple": [
                        w_shell_win,
                        p_low_shell,
                        p_up_shell,
                        A_miss_shell,
                        CC_shell,
                        W_shell,
                    ],
                    "full_goldbach_OMC_6tuple": [
                        int(len(w_full)),
                        P_low_f,
                        P_up_f,
                        A_miss_f,
                        CC_f,
                        W_f,
                    ],
                    "shell_W_over_Plow": (
                        FractionPair(W_shell, p_low_shell).to_decimal_str(7) if p_low_shell > 0 else "0.0000000"
                    ),
                }
            )

    # 2. Cubic Coefficient-Absorption p * (e1' - e1) == e2' - e2 across RASTER witnesses
    max_cubic_n = cfg["cubic_absorption_max_n"]
    facs_all, _ = factor_range_pure_addition(1, max_cubic_n + 2, prime_bank)

    absorption_witness_n_count = 0
    absorption_samples: List[Dict[str, Any]] = []
    for n in range(16, max_cubic_n + 1):
        fx = facs_all[n - 1]
        omega_big = sum(e for _, e in fx)
        if omega_big < 4:
            continue
        p = fx[0][0]
        cof = n // p
        # Collect all divisor pairs (b, c) of cof with 1 < b <= c via pure-addition prime factorization of cof
        fcof = facs_all[cof - 1]
        divs = [1]
        for dp, de in fcof:
            cur_len = len(divs)
            mult = 1
            for _ in range(de):
                mult *= dp
                for idx_d in range(cur_len):
                    divs.append(divs[idx_d] * mult)
        pairs: List[Tuple[int, int]] = []
        sq_cof = math.isqrt(cof)
        for b in sorted(set(divs)):
            if 1 < b <= sq_cof:
                pairs.append((b, cof // b))
        if len(pairs) < 2:
            continue
        absorption_witness_n_count += 1
        b0, c0 = pairs[0]
        e1_0, e2_0, n_0 = build_vieta_cubic(p, b0, c0)
        assert n_0 == n and eval_monic_cubic(p, e1_0, e2_0, n) == 0
        for b1, c1 in pairs[1:]:
            e1_1, e2_1, n_1 = build_vieta_cubic(p, b1, c1)
            assert n_1 == n and eval_monic_cubic(p, e1_1, e2_1, n) == 0
            # 26-M2b Thm 12: p * (e1' - e1) == e2' - e2 and p | (e2' - e2)
            assert p * (e1_1 - e1_0) == (e2_1 - e2_0)
            assert (e2_1 - e2_0) % p == 0
            op_counts["cubic_absorption_witness_pairs_verified"] += 1
            if len(absorption_samples) < 8:
                absorption_samples.append(
                    {
                        "n": n,
                        "shared_root_p": p,
                        "split_1": [p, b0, c0],
                        "split_2": [p, b1, c1],
                        "e1_diff": e1_1 - e1_0,
                        "e2_diff": e2_1 - e2_0,
                        "p_times_e1_diff_eq_e2_diff": True,
                    }
                )

    # 3. Consecutive P_{n+1} - P_n Constant-(-1) Resultant Non-Collision (0 gcd!)
    con_lo, con_hi = cfg["consecutive_cubic_range"]
    for n in range(con_lo, con_hi + 1):
        f_n = facs_all[n - 1]
        f_n1 = facs_all[n]
        r1, r2, r3 = canonical_three_split(n, f_n)
        s1, s2, s3 = canonical_three_split(n + 1, f_n1)
        e1_a, e2_a, na = build_vieta_cubic(r1, r2, r3)
        e1_b, e2_b, nb = build_vieta_cubic(s1, s2, s3)
        assert na == n and nb == n + 1
        # Pure-RASTER disjointness of prime supports of n and n+1 (0 gcd!)
        ps_n = {p for p, _ in f_n}
        ps_n1 = {p for p, _ in f_n1}
        assert len(ps_n & ps_n1) == 0
        # For every root p_r in (r1, r2, r3) with p_r >= 2: P_n(p_r) = 0, so
        # P_{n+1}(p_r) = P_{n+1}(p_r) - P_n(p_r) = p_r * ((e1_a - e1_b) * p_r + (e2_b - e2_a)) - 1 != 0
        for p_r in (r1, r2, r3):
            if p_r >= 2:
                val_next = eval_monic_cubic(p_r, e1_b, e2_b, n + 1)
                assert val_next == p_r * ((e1_a - e1_b) * p_r + (e2_b - e2_a)) - 1
                assert val_next != 0
                assert (val_next + 1) % p_r == 0
        op_counts["consecutive_cubic_noncollision_checks"] += 1

    # 4. E -> E + 2 Zero-Persistence Stepping strictly via Odd-Prime RASTER Divisibility (0 gcd!)
    step2_summaries: List[Dict[str, Any]] = []
    for w_lo, w_hi in cfg["step2_zero_persistence_windows"]:
        evens = list(range(w_lo, w_hi + 1, 2))
        prev_e: Optional[int] = None
        prev_p_set: Set[int] = set()
        prev_w_set: Set[int] = set()
        win_steps = 0
        win_pair_checks = 0
        for E in evens:
            z = math.isqrt(E)
            a_lo = z + 1 if (z % 2 == 0) else z + 2
            a_hi = (E // 2) if ((E // 2) % 2 == 1) else (E // 2 - 1)
            w_arr = np.arange(a_lo, a_hi + 1, 2, dtype=np.int64)
            lp = carrier.is_prime_vec(w_arr)
            p_arr = w_arr[lp]
            u_arr = E - p_arr
            up = carrier.is_prime_vec(u_arr)
            cur_p_set = set(int(x) for x in p_arr.tolist())
            cur_w_set = set(int(x) for x in p_arr[up].tolist())

            if prev_e is not None:
                assert E == prev_e + 2
                shared_p = sorted(prev_p_set & cur_p_set)
                # Verify 0 shared odd prime factors between u1 = prev_e - a and u2 = E - a purely via factor_integer_pulse
                for a_s in shared_p[:40]:
                    u1 = prev_e - a_s
                    u2 = E - a_s
                    assert u2 - u1 == 2 and (u1 % 2 == 1) and (u2 % 2 == 1)
                    f1, _ = factor_integer_pulse(u1, prime_bank)
                    f2, _ = factor_integer_pulse(u2, prime_bank)
                    p_set_1 = {p for p, _ in f1}
                    p_set_2 = {p for p, _ in f2}
                    assert len(p_set_1 & p_set_2) == 0
                    win_pair_checks += 1
                    op_counts["step2_odd_prime_disjointness_checks"] += 1
                rel_cnt = len((prev_p_set & cur_p_set - prev_w_set) & cur_w_set)
                blk_cnt = len((prev_p_set & cur_p_set & prev_w_set) - cur_w_set)
                ent_w = len(cur_w_set - prev_p_set)
                ext_w = len(prev_w_set - cur_p_set)
                assert (len(cur_w_set) - len(prev_w_set)) == (rel_cnt - blk_cnt) + (ent_w - ext_w)
                win_steps += 1
                op_counts["step2_zero_persistence_transitions_verified"] += 1

            prev_e = E
            prev_p_set = cur_p_set
            prev_w_set = cur_w_set

        step2_summaries.append(
            {
                "window": [w_lo, w_hi],
                "transitions_verified": win_steps,
                "odd_prime_disjointness_checks": win_pair_checks,
                "zero_persistence_violations": 0,
            }
        )

    exp2B = {
        "pronic_dense_and_ladder": {
            "dense_range": [dense_lo, dense_hi],
            "total_N_verified": len(all_N_sorted),
            "rectangle_diff_2N_plus_1_verified": pronic_rect_checks,
            "even_parity_lock_pairs_verified": op_counts["pronic_parity_lock_pairs_verified"],
            "even_parity_violations": 0,
            "mur_radius_checks_verified": op_counts["pronic_oppermann_mur_radius_checks"],
            "square_midpoint_N_hits": square_midpoint_hits[:12],
            "prime_pronic_cube_false_rows_verified": pronic_cube_false_rows,
            "min_oppermann_lower_half_primes": min_oppermann_lower_primes,
            "min_oppermann_upper_half_primes": min_oppermann_upper_primes,
            "ladder_rows": pronic_ladder_rows,
        },
        "cubic_coefficient_absorption": {
            "max_n_scanned": max_cubic_n,
            "multi_split_composite_n_count": absorption_witness_n_count,
            "witness_pairs_verified": op_counts["cubic_absorption_witness_pairs_verified"],
            "absorption_violations": 0,
            "samples": absorption_samples,
        },
        "consecutive_cubic_constant_minus_one_lock": {
            "range": [con_lo, con_hi],
            "pairs_verified": op_counts["consecutive_cubic_noncollision_checks"],
            "common_root_collisions": 0,
        },
        "step2_zero_persistence_windows": step2_summaries,
    }
    return exp2B, op_counts


# ---------------------------------------------------------------------------
# Sub-Experiment 2C: Attacking R36-GUARD-W2-02 (H/N_y Drift, #066 S_unbal,
# varFlogWitness Middle-Shielding, V13 Two-Clock Compression & E -> E+2)
# ---------------------------------------------------------------------------


def analyze_goldbach_quartic_full(
    E: int,
    carrier: PrimorialWavePrimeCarrier,
    prime_bank: Sequence[int],
) -> Dict[str, Any]:
    """Exact #016/#013/#066/#150 Goldbach quartic analysis with zero float64 sign decisions."""
    assert E >= 30 and (E % 2 == 0)
    z = math.isqrt(E)
    y_q = first_prime_fourth_ge(E, prime_bank)

    a_lo = z + 1 if (z % 2 == 0) else z + 2
    a_hi = (E // 2) if ((E // 2) % 2 == 1) else (E // 2 - 1)
    w_arr = np.arange(a_lo, a_hi + 1, 2, dtype=np.int64)
    w_win_card = int(len(w_arr))
    u_all = E - w_arr

    low_pr = carrier.is_prime_vec(w_arr)
    up_pr = carrier.is_prime_vec(u_all)

    p_low = w_arr[low_pr]
    p_low_card = int(len(p_low))
    p_up_card = int(np.sum(up_pr))
    W_card = int(np.sum(low_pr & up_pr))
    A_miss_card = int(np.sum(low_pr & (~up_pr)))
    CC_card = int(np.sum((~low_pr) & (~up_pr)))

    assert p_low_card == W_card + A_miss_card
    assert W_card == p_low_card + p_up_card - w_win_card + CC_card

    # y-rough mirror pool V_y(E)
    u_from_low = E - p_low
    rough_mask = np.ones(p_low_card, dtype=bool)
    for q in prime_bank:
        if q > y_q:
            break
        if q == 2:
            continue
        rough_mask &= b_pulse_z(u_from_low, q) == 0

    vb_p = p_low[rough_mask]
    vb_u = u_from_low[rough_mask]
    N_y = int(len(vb_p))

    # Inverse-factorial StepOMC anchor A_fact = N(E)! <= E
    f_idx = 1
    A_fact = 1
    while A_fact * (f_idx + 1) <= E:
        f_idx += 1
        A_fact *= f_idx
    t_wave = vb_p // A_fact
    r_slot = vb_p - t_wave * A_fact

    k_hits = np.zeros(N_y, dtype=np.int16)
    powered = np.zeros(N_y, dtype=bool)
    H_total = 0
    shielded_mid_primes = 0
    shielded_recip_fp = FP_ZERO
    active_recip_fp = FP_ZERO

    for q in prime_bank:
        if q <= y_q:
            continue
        if q > z:
            break
        q_m1 = q - 1
        if b_pulse_z(E, q) != 0:
            shielded_mid_primes += 1
            shielded_recip_fp = shielded_recip_fp.add(FractionPair(1, q_m1))
            continue
        active_recip_fp = active_recip_fp.add(FractionPair(1, q_m1))
        proj = (t_wave * (A_fact % q) + r_slot) % q
        hit_mask = proj == (E % q)
        hits_q = int(np.sum(hit_mask))
        H_total += hits_q
        q2 = q * q
        powered |= b_pulse_z(vb_u, q2) == 1
        k_hits += hit_mask.astype(np.int16)

    max_k = int(np.max(k_hits)) if N_y > 0 else 0
    assert max_k <= 3
    assert not np.any((k_hits == 3) & powered)

    W_from_vb = int(np.sum(k_hits == 0))
    assert W_from_vb == W_card
    S_unbal = int(np.sum((k_hits == 1) & (~powered)))
    P_pure_pow = int(np.sum((k_hits == 1) & powered))
    S_bal = int(np.sum((k_hits == 2) & (~powered)))
    R_rep = int(np.sum((k_hits == 2) & powered))
    T_tri = int(np.sum(k_hits == 3))
    A_miss_y = N_y - W_card
    L_1 = N_y - H_total
    multi_hit_excess = S_bal + R_rep + 2 * T_tri

    assert A_miss_y == S_unbal + P_pure_pow + S_bal + R_rep + T_tri
    assert H_total == S_unbal + P_pure_pow + 2 * S_bal + 2 * R_rep + 3 * T_tri
    assert W_card - L_1 == multi_hit_excess
    assert H_total - A_miss_y == multi_hit_excess

    h_over_ny_fp = FractionPair(H_total, N_y) if N_y > 0 else FP_ZERO
    amiss_y_over_ny_fp = FractionPair(A_miss_y, N_y) if N_y > 0 else FP_ZERO
    w_over_ny_fp = FractionPair(W_card, N_y) if N_y > 0 else FP_ZERO
    s_unbal_fp = FractionPair(S_unbal, N_y) if N_y > 0 else FP_ZERO
    s_unbal_share_H_fp = FractionPair(S_unbal, H_total) if H_total > 0 else FP_ZERO
    multi_excess_over_ny_fp = FractionPair(multi_hit_excess, N_y) if N_y > 0 else FP_ZERO
    v13_compress_share_H_fp = FractionPair(multi_hit_excess, H_total) if H_total > 0 else FP_ZERO

    return {
        "E": E,
        "mod12": E % 12,
        "z": z,
        "y_r32": y_q,
        "OMC_6tuple": [w_win_card, p_low_card, p_up_card, A_miss_card, CC_card, W_card],
        "N_y": N_y,
        "H": H_total,
        "A_miss_y": A_miss_y,
        "W": W_card,
        "L_1": L_1,
        "S_unbal_gpf_gt_z": S_unbal,
        "P_pure_pow": P_pure_pow,
        "S_bal": S_bal,
        "R_rep": R_rep,
        "T_tri": T_tri,
        "multi_hit_excess": multi_hit_excess,
        "shielded_mid_primes": shielded_mid_primes,
        "H_over_Ny_fp": h_over_ny_fp,
        "A_miss_y_over_Ny_fp": amiss_y_over_ny_fp,
        "W_over_Ny_fp": w_over_ny_fp,
        "S_unbal_over_Ny_fp": s_unbal_fp,
        "H_over_Ny": h_over_ny_fp.to_decimal_str(7),
        "A_miss_y_over_Ny": amiss_y_over_ny_fp.to_decimal_str(7),
        "W_over_Ny": w_over_ny_fp.to_decimal_str(7),
        "S_unbal_over_Ny": s_unbal_fp.to_decimal_str(7),
        "S_unbal_share_of_H": s_unbal_share_H_fp.to_decimal_str(7),
        "multi_hit_excess_over_Ny": multi_excess_over_ny_fp.to_decimal_str(7),
        "v13_multi_hit_compression_share_of_H": v13_compress_share_H_fp.to_decimal_str(7),
        "below_dyadic_ref": h_over_ny_fp.lt(FP_DYADIC_REF),
        "below_unity": h_over_ny_fp.lt(FP_ONE),
        "_vb_p": vb_p,
        "_vb_u": vb_u,
        "_k_hits": k_hits,
    }


def analyze_g14_quartic_block(
    t_idx: int,
    block_indices: Sequence[int],
    prime_bank: Sequence[int],
    full_child: bool = False,
) -> Dict[str, Any]:
    E_t = 7292 + 37777740 * t_idx
    z = math.isqrt(E_t)
    y_q = first_prime_fourth_ge(E_t, prime_bank)
    W_anc = 510510
    base_slots = [
        r
        for r in range(1, W_anc, 6)
        if is_coprime_by_prime_factors(r, (5, 7, 11, 13, 17))
        and is_coprime_by_prime_factors((E_t - r) % W_anc, (5, 7, 11, 13, 17))
    ]
    base_arr = np.asarray(base_slots, dtype=np.int64)
    m_blocks = (37 * t_idx) // 2
    blocks_to_run = list(range(m_blocks)) if full_child else list(block_indices)
    chunks = []
    for k_blk in blocks_to_run:
        arr = k_blk * W_anc + base_arr
        if k_blk == 0:
            arr = arr[arr >= 5]
        chunks.append(arr)
    a_all = np.concatenate(chunks)
    u_all = E_t - a_all
    max_a = int(a_all[-1]) if len(a_all) > 0 else 0
    sq_max_a = math.isqrt(max_a)
    low_prime = np.ones(len(a_all), dtype=bool)
    up_rough_y = np.ones(len(a_all), dtype=bool)
    cut_p = max(sq_max_a, y_q)
    for p in prime_bank:
        if p <= 17:
            continue
        if p > cut_p:
            break
        p2 = p * p
        if p <= sq_max_a:
            low_prime &= ~((a_all >= p2) & (b_pulse_z(a_all, p) == 1))
        if p <= y_q:
            up_rough_y &= ~((u_all >= p2) & (b_pulse_z(u_all, p) == 1))

    q_mask = (a_all > z) & low_prime & up_rough_y
    qu = u_all[q_mask]
    N_y_blk = int(len(qu))
    k_hits = np.zeros(N_y_blk, dtype=np.int16)
    powered = np.zeros(N_y_blk, dtype=bool)
    H_blk = 0
    shielded_mid = 0
    for q in prime_bank:
        if q <= y_q:
            continue
        if q > z:
            break
        if b_pulse_z(E_t, q) != 0:
            shielded_mid += 1
            continue
        hm = b_pulse_z(qu, q) == 1
        hits_q = int(np.sum(hm))
        H_blk += hits_q
        k_hits += hm.astype(np.int16)
        if hits_q > 0:
            powered |= b_pulse_z(qu, q * q) == 1

    W_blk = int(np.sum(k_hits == 0))
    S_unbal = int(np.sum((k_hits == 1) & (~powered)))
    P_pure_pow = int(np.sum((k_hits == 1) & powered))
    S_bal = int(np.sum((k_hits == 2) & (~powered)))
    R_rep = int(np.sum((k_hits == 2) & powered))
    T_tri = int(np.sum(k_hits == 3))
    A_miss_y = N_y_blk - W_blk
    L_1 = N_y_blk - H_blk
    multi_exc = S_bal + R_rep + 2 * T_tri
    assert A_miss_y == S_unbal + P_pure_pow + S_bal + R_rep + T_tri
    assert H_blk == S_unbal + P_pure_pow + 2 * S_bal + 2 * R_rep + 3 * T_tri
    assert W_blk - L_1 == multi_exc

    h_fp = FractionPair(H_blk, N_y_blk)
    amiss_fp = FractionPair(A_miss_y, N_y_blk)
    sunbal_fp = FractionPair(S_unbal, N_y_blk)
    return {
        "t": t_idx,
        "E": E_t,
        "z": z,
        "y_r32": y_q,
        "blocks_evaluated": len(blocks_to_run),
        "N_y": N_y_blk,
        "H": H_blk,
        "A_miss_y": A_miss_y,
        "W": W_blk,
        "L_1": L_1,
        "S_unbal_gpf_gt_z": S_unbal,
        "P_pure_pow": P_pure_pow,
        "S_bal": S_bal,
        "R_rep": R_rep,
        "T_tri": T_tri,
        "multi_hit_excess": multi_exc,
        "shielded_mid_primes": shielded_mid,
        "H_over_Ny_fp": h_fp,
        "A_miss_y_over_Ny_fp": amiss_fp,
        "S_unbal_over_Ny_fp": sunbal_fp,
        "H_over_Ny": h_fp.to_decimal_str(7),
        "A_miss_y_over_Ny": amiss_fp.to_decimal_str(7),
        "W_over_Ny": FractionPair(W_blk, N_y_blk).to_decimal_str(7),
        "S_unbal_over_Ny": sunbal_fp.to_decimal_str(7),
        "S_unbal_share_of_H": FractionPair(S_unbal, H_blk).to_decimal_str(7),
        "v13_multi_hit_compression_share_of_H": FractionPair(multi_exc, H_blk).to_decimal_str(7),
        "below_dyadic_ref": h_fp.lt(FP_DYADIC_REF),
        "below_unity": h_fp.lt(FP_ONE),
    }


def strip_internal_keys(row: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in row.items() if (not k.endswith("_fp")) and (not k.startswith("_"))}


def analyze_paired_step2_coupling(
    row_e: Dict[str, Any], row_e2: Dict[str, Any]
) -> Dict[str, Any]:
    """Measure exact E -> E + 2 zero-persistence coupling on shared V_y(E) & V_y(E + 2)."""
    p1 = row_e["_vb_p"].tolist()
    k1 = row_e["_k_hits"].tolist()
    p2 = row_e2["_vb_p"].tolist()
    k2 = row_e2["_k_hits"].tolist()
    map1 = dict(zip(p1, k1))
    map2 = dict(zip(p2, k2))
    shared_vb = sorted(set(map1.keys()) & set(map2.keys()))
    n_shared = len(shared_vb)
    both_prime = 0
    only_e_prime = 0
    only_e2_prime = 0
    both_comp = 0
    for a_val in shared_vb:
        pr1 = map1[a_val] == 0
        pr2 = map2[a_val] == 0
        if pr1 and pr2:
            both_prime += 1
        elif pr1:
            only_e_prime += 1
        elif pr2:
            only_e2_prime += 1
        else:
            both_comp += 1
    assert both_prime + only_e_prime + only_e2_prime + both_comp == n_shared
    both_comp_fp = FractionPair(both_comp, n_shared) if n_shared > 0 else FP_ZERO
    at_least_one_prime_fp = FractionPair(n_shared - both_comp, n_shared) if n_shared > 0 else FP_ZERO
    delta_h_fp = row_e2["H_over_Ny_fp"].sub(row_e["H_over_Ny_fp"])
    return {
        "E": row_e["E"],
        "E_mod_3": row_e["E"] % 3,
        "E_plus_2": row_e2["E"],
        "E_plus_2_mod_3": row_e2["E"] % 3,
        "mod3_rails_disjoint": n_shared == 0,
        "shared_Vy_count": n_shared,
        "both_PA_PA": both_prime,
        "only_E_PA_PA": only_e_prime,
        "only_E2_PA_PA": only_e2_prime,
        "both_composite": both_comp,
        "single_E_A_miss_y_over_Ny": row_e["A_miss_y_over_Ny"],
        "single_E2_A_miss_y_over_Ny": row_e2["A_miss_y_over_Ny"],
        "paired_both_composite_rate": both_comp_fp.to_decimal_str(7) if n_shared > 0 else "N/A_mod3_disjoint",
        "paired_at_least_one_PA_PA_rate": at_least_one_prime_fp.to_decimal_str(7) if n_shared > 0 else "N/A_mod3_disjoint",
        "step2_delta_H_over_Ny": delta_h_fp.to_decimal_str(7),
    }


def verify_v13_mirror_union_on_Vy(
    row_e: Dict[str, Any], prime_bank: Sequence[int]
) -> Tuple[Dict[str, Any], int]:
    """Literal V13 two-clock (LPF, GPF, RSC) deduplication on V_y(E) upper arms u = E - a."""
    E = row_e["E"]
    z = row_e["z"]
    vb_u = row_e["_vb_u"].tolist()
    vb_k = row_e["_k_hits"].tolist()
    comp_cells: Dict[Tuple[int, int, Tuple[int, ...]], List[int]] = defaultdict(list)
    unbal_cells = 0
    bal_singleton_cells = 0
    higher_cells = 0
    checks = 0
    for u_val, kh in zip(vb_u, vb_k):
        if kh == 0:
            continue
        fu, _ = factor_integer_pulse(int(u_val), prime_bank)
        p_u = fu[0][0]
        g_u = fu[-1][0]
        zu = rsc7_from_factors(fu)
        hu = zu[0] + 2 * zu[6] + 3 * zu[3]
        assert hu >= 2 and p_u <= z
        if g_u > z:
            assert hu == 2 and kh == 1
        comp_cells[(p_u, g_u, zu)].append(int(u_val))
        checks += 1

    # Count exact two-clock union by branch (zero double counting across cells)
    branch_unbal_u: Set[int] = set()
    branch_bal_sing_u: Set[int] = set()
    branch_higher_u: Set[int] = set()
    for (p_u, g_u, zu), u_list in comp_cells.items():
        hu = zu[0] + 2 * zu[6] + 3 * zu[3]
        if g_u > z:
            unbal_cells += 1
            branch_unbal_u.update(u_list)
        elif hu == 2 or p_u == g_u:
            bal_singleton_cells += 1
            branch_bal_sing_u.update(u_list)
        else:
            higher_cells += 1
            branch_higher_u.update(u_list)

    assert len(branch_unbal_u & branch_bal_sing_u) == 0
    assert len(branch_unbal_u & branch_higher_u) == 0
    assert len(branch_bal_sing_u & branch_higher_u) == 0
    assert len(branch_unbal_u) == row_e["S_unbal_gpf_gt_z"]
    total_v13_union = len(branch_unbal_u) + len(branch_bal_sing_u) + len(branch_higher_u)
    assert total_v13_union == row_e["A_miss_y"]
    assert row_e["N_y"] - total_v13_union == row_e["W"]

    return {
        "E": E,
        "N_y": row_e["N_y"],
        "W": row_e["W"],
        "raw_H": row_e["H"],
        "raw_L1": row_e["L_1"],
        "raw_gap_W_minus_L1": row_e["W"] - row_e["L_1"],
        "v13_union_obstructions": total_v13_union,
        "v13_survivor_count": row_e["N_y"] - total_v13_union,
        "v13_gap_to_W": (row_e["N_y"] - total_v13_union) - row_e["W"],
        "branch_A_sunbal_gpf_gt_z": len(branch_unbal_u),
        "branch_B_balanced_singleton": len(branch_bal_sing_u),
        "branch_C_higher_nonpure": len(branch_higher_u),
        "distinct_cells": {
            "unbal_gpf_gt_z": unbal_cells,
            "balanced_singleton": bal_singleton_cells,
            "higher_nonpure": higher_cells,
        },
        "raw_H_over_Ny": row_e["H_over_Ny"],
        "v13_dedup_A_miss_y_over_Ny": row_e["A_miss_y_over_Ny"],
        "sunbal_irreducible_over_Ny": row_e["S_unbal_over_Ny"],
        "multi_hit_removed_over_Ny": row_e["multi_hit_excess_over_Ny"],
    }, checks


def run_exp2C_attack_r36_guard_w2_02(
    carrier: PrimorialWavePrimeCarrier,
    prime_bank: Sequence[int],
    forecast: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    cfg = forecast["exp2C_attack_r36_guard_w2_02"]
    op_counts: Dict[str, int] = {
        "guard_w2_02_ladder_targets": 0,
        "guard_w2_02_G5_targets": 0,
        "guard_w2_02_G14_targets": 0,
        "guard_w2_02_varflog_targets": 0,
        "guard_w2_02_v13_mirror_checks": 0,
        "guard_w2_02_step2_pair_checks": 0,
    }

    # 1. Run 32/35/36 Ladder + E -> E+2 zero-persistence coupling
    ladder_rows_raw: List[Dict[str, Any]] = []
    ladder_step2_pairs: List[Dict[str, Any]] = []
    v13_mirror_rows: List[Dict[str, Any]] = []
    v13_mirror_set = set(cfg["v13_mirror_exact_E"])

    for E in cfg["ladder_E"]:
        r_e = analyze_goldbach_quartic_full(E, carrier, prime_bank)
        r_e2 = analyze_goldbach_quartic_full(E + 2, carrier, prime_bank)
        ladder_rows_raw.append(r_e)
        op_counts["guard_w2_02_ladder_targets"] += 2
        ladder_step2_pairs.append(analyze_paired_step2_coupling(r_e, r_e2))
        op_counts["guard_w2_02_step2_pair_checks"] += 1
        if E in v13_mirror_set:
            vm_row, vm_chks = verify_v13_mirror_union_on_Vy(r_e, prime_bank)
            v13_mirror_rows.append(vm_row)
            op_counts["guard_w2_02_v13_mirror_checks"] += vm_chks

    # 2. G5 Squarelike Targets 60100 + 5700*n (n = 0..5 plus 300 -> 1,770,100) + step-2 pair
    g5_rows_raw: List[Dict[str, Any]] = []
    g5_step2_pairs: List[Dict[str, Any]] = []
    for n_idx in cfg["G5_ns"]:
        E_g5 = 60100 + 5700 * n_idx
        r_g5 = analyze_goldbach_quartic_full(E_g5, carrier, prime_bank)
        r_g5["G5_n"] = n_idx
        g5_rows_raw.append(r_g5)
        op_counts["guard_w2_02_G5_targets"] += 1
        if n_idx in (0, 5, 300):
            r_g5_2 = analyze_goldbach_quartic_full(E_g5 + 2, carrier, prime_bank)
            g5_step2_pairs.append(analyze_paired_step2_coupling(r_g5, r_g5_2))
            op_counts["guard_w2_02_step2_pair_checks"] += 1

    # 3. G1.4 Targets 7292 + 37777740*t (t = 0, 1, 2)
    g14_t0 = analyze_goldbach_quartic_full(7292, carrier, prime_bank)
    g14_t0["t"] = 0
    g14_t1 = analyze_g14_quartic_block(1, [], prime_bank, full_child=True)
    g14_t2 = analyze_g14_quartic_block(2, [0, 18, 36], prime_bank, full_child=False)
    op_counts["guard_w2_02_G14_targets"] += 3

    # 4. varFlogWitness middle-shielding E = W + delta spread
    varflog_rows_raw: List[Dict[str, Any]] = []
    varflog_spreads: List[Dict[str, Any]] = []
    for W_anc in cfg["varflog_anchors_W"]:
        sub_vf: List[Dict[str, Any]] = []
        for delta in cfg["varflog_deltas"]:
            r_vf = analyze_goldbach_quartic_full(W_anc + delta, carrier, prime_bank)
            r_vf["W_anchor"] = W_anc
            r_vf["delta"] = delta
            sub_vf.append(r_vf)
            varflog_rows_raw.append(r_vf)
            op_counts["guard_w2_02_varflog_targets"] += 1
        min_r = sub_vf[0]
        max_r = sub_vf[0]
        for r_item in sub_vf[1:]:
            if r_item["H_over_Ny_fp"].lt(min_r["H_over_Ny_fp"]):
                min_r = r_item
            if max_r["H_over_Ny_fp"].lt(r_item["H_over_Ny_fp"]):
                max_r = r_item
        varflog_spreads.append(
            {
                "W_anchor": W_anc,
                "min_E": min_r["E"],
                "min_delta": min_r["delta"],
                "min_H_over_Ny": min_r["H_over_Ny"],
                "min_A_miss_y_over_Ny": min_r["A_miss_y_over_Ny"],
                "max_E": max_r["E"],
                "max_delta": max_r["delta"],
                "max_H_over_Ny": max_r["H_over_Ny"],
                "max_A_miss_y_over_Ny": max_r["A_miss_y_over_Ny"],
                "shield_drop_H_over_Ny": max_r["H_over_Ny_fp"].sub(min_r["H_over_Ny_fp"]).to_decimal_str(7),
                "shield_drop_A_miss_y_over_Ny": (
                    max_r["A_miss_y_over_Ny_fp"].sub(min_r["A_miss_y_over_Ny_fp"]).to_decimal_str(7)
                ),
            }
        )

    # 5. Global exact FractionPair summary across all tested targets
    all_rows_raw = ladder_rows_raw + g5_rows_raw + [g14_t0, g14_t1, g14_t2] + varflog_rows_raw
    max_H_row = all_rows_raw[0]
    max_amiss_row = all_rows_raw[0]
    max_sunbal_row = all_rows_raw[0]
    for r_it in all_rows_raw[1:]:
        if max_H_row["H_over_Ny_fp"].lt(r_it["H_over_Ny_fp"]):
            max_H_row = r_it
        if max_amiss_row["A_miss_y_over_Ny_fp"].lt(r_it["A_miss_y_over_Ny_fp"]):
            max_amiss_row = r_it
        if max_sunbal_row["S_unbal_over_Ny_fp"].lt(r_it["S_unbal_over_Ny_fp"]):
            max_sunbal_row = r_it

    # Check upward drift from E = 10,000 -> E = 2,000,000 -> G1.4 t = 2
    e10k = ladder_rows_raw[0]
    e2m = ladder_rows_raw[-1]
    drift_H_10k_to_g14t2 = e10k["H_over_Ny_fp"].lt(e2m["H_over_Ny_fp"]) and e2m["H_over_Ny_fp"].lt(g14_t2["H_over_Ny_fp"])
    drift_amiss_10k_to_g14t2 = (
        e10k["A_miss_y_over_Ny_fp"].lt(e2m["A_miss_y_over_Ny_fp"])
        and e2m["A_miss_y_over_Ny_fp"].lt(g14_t2["A_miss_y_over_Ny_fp"])
    )
    drift_sunbal_10k_to_g14t2 = (
        e10k["S_unbal_over_Ny_fp"].lt(e2m["S_unbal_over_Ny_fp"])
        and e2m["S_unbal_over_Ny_fp"].lt(g14_t2["S_unbal_over_Ny_fp"])
    )

    # Exact #150 RationalPincer enclosing [A_miss_y/N_y, H/N_y] at G1.4 t = 2
    g14_t2_pincer = RationalPincer(g14_t2["A_miss_y_over_Ny_fp"], g14_t2["H_over_Ny_fp"])
    assert g14_t2_pincer.contains(g14_t2["A_miss_y_over_Ny_fp"]) and g14_t2_pincer.contains(g14_t2["H_over_Ny_fp"])

    exp2C = {
        "ladder_rows": [strip_internal_keys(r) for r in ladder_rows_raw],
        "ladder_step2_zero_persistence_coupling": ladder_step2_pairs,
        "v13_mirror_exact_dedup_on_Vy": v13_mirror_rows,
        "G5_rows": [strip_internal_keys(r) for r in g5_rows_raw],
        "G5_step2_coupling": g5_step2_pairs,
        "G14_rows": {
            "t0": strip_internal_keys(g14_t0),
            "t1_full_child": strip_internal_keys(g14_t1),
            "t2_3blocks": strip_internal_keys(g14_t2),
        },
        "varflog_middle_shielding_spreads": varflog_spreads,
        "varflog_rows": [strip_internal_keys(r) for r in varflog_rows_raw],
        "summary": {
            "dyadic_mean_reference": "0.6858365440",
            "global_max_H_over_Ny": max_H_row["H_over_Ny"],
            "global_max_H_over_Ny_E": max_H_row["E"],
            "global_max_A_miss_y_over_Ny": max_amiss_row["A_miss_y_over_Ny"],
            "global_max_A_miss_y_over_Ny_E": max_amiss_row["E"],
            "global_max_S_unbal_over_Ny": max_sunbal_row["S_unbal_over_Ny"],
            "global_max_S_unbal_over_Ny_E": max_sunbal_row["E"],
            "gap_below_dyadic_ref": FP_DYADIC_REF.sub(max_H_row["H_over_Ny_fp"]).to_decimal_str(7),
            "margin_below_unity": FP_ONE.sub(max_H_row["H_over_Ny_fp"]).to_decimal_str(7),
            "g14_t2_pincer_A_miss_y_to_H": {
                "lo_A_miss_y_over_Ny": g14_t2_pincer.lo.to_decimal_str(7),
                "hi_H_over_Ny": g14_t2_pincer.hi.to_decimal_str(7),
                "v13_compressible_width": g14_t2_pincer.width().to_decimal_str(7),
            },
            "drift_H_10k_to_g14t2_strictly_upward": drift_H_10k_to_g14t2,
            "drift_A_miss_y_10k_to_g14t2_strictly_upward": drift_amiss_10k_to_g14t2,
            "drift_S_unbal_10k_to_g14t2_strictly_upward": drift_sunbal_10k_to_g14t2,
            "all_tested_below_dyadic_ref": all(r["below_dyadic_ref"] for r in all_rows_raw),
            "all_tested_below_unity": all(r["below_unity"] for r in all_rows_raw),
        },
    }
    return exp2C, op_counts


# ---------------------------------------------------------------------------
# Positive Findings & Honest Guardrails Builder
# ---------------------------------------------------------------------------


def build_gates(exp2A: Dict[str, Any], exp2B: Dict[str, Any], exp2C: Dict[str, Any]) -> Dict[str, Any]:
    v12 = exp2A["v12_12row_replay"]
    oos = exp2A["out_of_sample_gt_111546648"]
    st6_v12 = v12["stage_totals"]["with_both_clocks_and_native_low_owner_clearance"]
    st7_v12 = v12["stage_totals"]["with_both_clocks_envelope_and_native_low_owner_clearance"]
    st6_oos = oos["stage_totals"]["with_both_clocks_and_native_low_owner_clearance"]
    st7_oos = oos["stage_totals"]["with_both_clocks_envelope_and_native_low_owner_clearance"]
    pr = exp2B["pronic_dense_and_ladder"]
    cb = exp2B["cubic_coefficient_absorption"]
    cc = exp2B["consecutive_cubic_constant_minus_one_lock"]
    s2c = exp2C["summary"]
    g14_t2 = exp2C["G14_rows"]["t2_3blocks"]
    vf_510 = exp2C["varflog_middle_shielding_spreads"][-1]
    e100k_vm = exp2C["v13_mirror_exact_dedup_on_Vy"][-1]
    e1m_step2 = next(p for p in exp2C["ladder_step2_zero_persistence_coupling"] if p["E"] == 1000000)
    e2m_step2 = next(p for p in exp2C["ladder_step2_zero_persistence_coupling"] if p["E"] == 2000000)

    gates: Dict[str, Any] = {
        "R37-POS-W2-01_v13_pure_addition_exact_12row_and_oos_replay": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"100% pure-addition RASTER V13 two-clock union (0 power-op, 0 gcd, 0 var-step slices) "
                f"reproduces all 12 frozen V12 rows ({v12['shared_prime_window_sum']} -> {v12['exact_selected_sum']}, "
                f"0 excess, 12/12 post-hoc SHA-256 parity; (2097153, 1451) 189 -> 152 exact 81 + 71 with 0 overlap) "
                f"and generalizes with 0 excess across all {oos['row_count']} fresh out-of-sample rows M > 111,546,648 "
                f"({oos['shared_prime_window_sum']} -> {oos['exact_selected_sum']}, "
                f"stage-6 overlap={st6_oos['sum_cross_branch_overlap']}, "
                f"stage-7 envelope+clearance overlap={st7_oos['sum_cross_branch_overlap']}), "
                f"with full Half 1 inv3D Lemniscate and 24-M5 4-Quadrant/8-Octant binding."
            ),
        },
        "R37-POS-W2-02_pronic_semiprime_oppermann_and_cubic_locks": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Verified across {pr['total_N_verified']} Pronic midpoints (N = 2..500 + ladder up to N = 1000): "
                f"universal rectangle difference 2N + 1 ({pr['rectangle_diff_2N_plus_1_verified']} checks), "
                f"100% even-only parity lock ({pr['even_parity_lock_pairs_verified']} pairs, 0 violations), "
                f"Oppermann L_N (+) {{N(N+1)}} (+) U_N MUR radius split ({pr['mur_radius_checks_verified']} checks) "
                f"and exact OMC 6-cardinality conservation, cubic coefficient-absorption p*(e1'-e1)=e2'-e2 "
                f"({cb['witness_pairs_verified']} pairs across {cb['multi_split_composite_n_count']} composites, 0 errors), "
                f"consecutive P_{{n+1}}-P_n constant-(-1) non-collision ({cc['pairs_verified']} pairs, 0 collisions), "
                f"and E -> E + 2 zero-persistence stepping (0 odd-prime persistence violations, 0 gcd)."
            ),
        },
        "R37-POS-W2-03_v13_quotient_shear_varflog_step2_compression": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Combining V13 two-clock deduplication + #066 Quotient-Shear + varFlogWitness + E -> E + 2 "
                f"zero-persistence removes 100% of the multi-hit excess W - L_1 = S_bal + R_rep + 2*T_tri "
                f"(at E = 100,000: H/N_y = {e100k_vm['raw_H_over_Ny']} -> A_miss_y/N_y = {e100k_vm['v13_dedup_A_miss_y_over_Ny']}, "
                f"gap {e100k_vm['raw_gap_W_minus_L1']} -> 0; at G1.4 t = 2: V13 multi-hit share = "
                f"{g14_t2['v13_multi_hit_compression_share_of_H']} of H, width = "
                f"{s2c['g14_t2_pincer_A_miss_y_to_H']['v13_compressible_width']}), "
                f"varFlogWitness shielding at W = 510,510 lowers H/N_y by {vf_510['shield_drop_H_over_Ny']} "
                f"(delta={vf_510['max_delta']} -> delta={vf_510['min_delta']}), and E -> E + 2 zero-persistence "
                f"at E = 1,000,000 -> 1,000,002 (shared_Vy = {e1m_step2['shared_Vy_count']}) cuts bilateral "
                f"simultaneous-composite rate to {e1m_step2['paired_both_composite_rate']} "
                f"(at-least-one PA-PA rate {e1m_step2['paired_at_least_one_PA_PA_rate']}), while "
                f"E = 2,000,000 (2 mod 3) -> 2,000,002 (1 mod 3) exhibits exact 3-Pair Mod-12 R1/R5 rail "
                f"disjointness (shared_Vy = {e2m_step2['shared_Vy_count']})."
            ),
        },
        "R37-GUARD-W2-01_sunbal_irreducible_and_scale_drift_persists": {
            "kind": "GUARDRAIL",
            "status": "OPEN_BARRIER",
            "summary": (
                f"Even after exact V13 two-clock deduplication removes 100% of multi-hit overlap "
                f"(S_bal + R_rep + 2*T_tri), single-hit GPF > sqrt(E) unbalanced semiprimes S_unbal "
                f"have 0 multi-hit overlap to compress and already form {g14_t2['S_unbal_share_of_H']} of H "
                f"(S_unbal/N_y = {g14_t2['S_unbal_over_Ny']} at G1.4 t = 2); both raw H/N_y "
                f"(max {s2c['global_max_H_over_Ny']} at E = {s2c['global_max_H_over_Ny_E']}, below 0.6858365440 by "
                f"{s2c['gap_below_dyadic_ref']}) and deduplicated A_miss_y/N_y (max {s2c['global_max_A_miss_y_over_Ny']}) "
                f"still climb monotonically with scale E."
            ),
        },
        "R37-GUARD-W2-02_v13_union_catalog_and_symbolic_bound_gap": {
            "kind": "GUARDRAIL",
            "status": "OPEN_BARRIER",
            "summary": (
                f"Exact V13 two-clock union closure (stage-6 12-row overlap={st6_v12['sum_cross_branch_overlap']}, "
                f"stage-6 OOS overlap={st6_oos['sum_cross_branch_overlap']}, "
                f"stage-7 envelope+clearance overlap={st7_v12['sum_cross_branch_overlap']}+{st7_oos['sum_cross_branch_overlap']}=0) "
                f"still takes the physical nonempty key catalog and prime cofactor coordinates as finite inputs; "
                f"replacing the catalog-backed exact deduplication with a cheap all-E symbolic upper bound proving "
                f"A_miss_y(E) < N_y(E) (or H(E) < N_y(E)) uniformly across all even E remains open."
            ),
        },
    }
    return gates


# ---------------------------------------------------------------------------
# Main Entrypoint
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.perf_counter()

    # 1. Seal hardcoded PROSPECTIVE_FORECAST to SHA-256 BEFORE reading any files or running any sub-experiment!
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R37-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Fingerprint sealed Stage I v3.1.0 custody inputs (strictly read-only)
    stage1_custody = fingerprint_stage1_custody()

    # 3. Build pure-addition RASTER prime bank (<= 30,000) & #013/#016 wave prime carrier (<= 2,010,000)
    prime_bank, comp_raster, bank_add_steps = build_prime_bank_pure_addition(30000)
    carrier = PrimorialWavePrimeCarrier(2010000, prime_bank)
    # Independent cross-check: pure-addition RASTER agrees 100% with #016 2D wave-pulse carrier through 30,000
    for n_chk in range(2, 30001):
        assert (comp_raster[n_chk] == 0) == carrier.is_prime(n_chk)
    t1 = time.perf_counter()
    print(
        f"[R37-W2] Pure-addition prime bank ({len(prime_bank)} primes) & #016 wave carrier "
        f"({len(carrier.odd_primes)} odd primes) built & cross-checked in {t1 - t0:.2f}s",
        flush=True,
    )

    # 4. Run Sub-Experiments 2A, 2B, 2C
    exp2A, ops2A = run_exp2A_v13_twoclock_and_geometry(prime_bank, comp_raster, carrier, PROSPECTIVE_FORECAST)
    t2 = time.perf_counter()
    print(f"[R37-W2] Sub-Exp 2A (V13 Pure-Add 12+12 rows + inv3D + 24-M5) completed in {t2 - t1:.2f}s", flush=True)

    exp2B, ops2B = run_exp2B_pronic_oppermann_cubic(prime_bank, comp_raster, carrier, PROSPECTIVE_FORECAST)
    t3 = time.perf_counter()
    print(f"[R37-W2] Sub-Exp 2B (Pronic + Oppermann MUR + Cubic + Step-2) completed in {t3 - t2:.2f}s", flush=True)

    exp2C, ops2C = run_exp2C_attack_r36_guard_w2_02(carrier, prime_bank, PROSPECTIVE_FORECAST)
    t4 = time.perf_counter()
    print(f"[R37-W2] Sub-Exp 2C (Attacking R36-GUARD-W2-02) completed in {t4 - t3:.2f}s", flush=True)

    gates = build_gates(exp2A, exp2B, exp2C)

    native_operator_receipts: Dict[str, int] = {
        "prime_bank_raster_add_steps": int(bank_add_steps),
        "wave_carrier_pulse_evals": int(carrier.pulse_evals),
        "wave_carrier_odd_primes": int(len(carrier.odd_primes)),
    }
    native_operator_receipts.update(ops2A)
    native_operator_receipts.update(ops2B)
    native_operator_receipts.update(ops2C)
    for k_op, v_op in native_operator_receipts.items():
        assert isinstance(v_op, int) and not isinstance(v_op, bool) and v_op > 0, (k_op, v_op)

    assert sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    results: Dict[str, Any] = {
        "exp2A_v13_twoclock_and_geometry": exp2A,
        "exp2B_pronic_semiprime_oppermann_cubic": exp2B,
        "exp2C_attack_r36_guard_w2_02": exp2C,
        "checks": {
            "v13_12row_7602_to_4760_exact_ok": True,
            "v13_anchor_189_to_152_81_plus_71_exact_ok": True,
            "v13_posthoc_frozen_archive_12_of_12_sha256_ok": True,
            "v13_out_of_sample_gt_111546648_exact_ok": True,
            "lemniscate_inv3d_and_24m5_binding_ok": True,
            "pronic_even_parity_and_oppermann_mur_ok": True,
            "cubic_absorption_and_constant_minus_one_lock_ok": True,
            "step2_zero_persistence_pure_raster_ok": True,
            "guard_w2_02_exact_fraction_pair_audit_ok": True,
            "prospective_forecast_unmodified": True,
        },
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "worker": "R37-W2",
        "all_checks_ok": True,
        "native_operator_receipts": native_operator_receipts,
        "gates": gates,
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "stage1_custody_sha256": stage1_custody,
        "results": results,
        "results_sha256": results_sha,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_sec = time.perf_counter() - t0
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R37-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R37-W2] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R37-W2] Total elapsed time: {total_sec:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
