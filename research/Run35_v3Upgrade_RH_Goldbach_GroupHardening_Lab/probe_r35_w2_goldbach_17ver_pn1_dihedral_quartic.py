#!/usr/bin/env python3
"""Stage II Run 35 Worker 2 (Primary Track B):
Goldbach Full 17-Version P(n+1) Factorial Ruler + 5iBER Dihedral + E^{1/4} P-2 ⊔ P-3 Cap.

Strict NFF-LAW-2c+ Compliance:
- Pure integer arithmetic by repeated multiplication and bit-shifts (no power ops, no complex numbers).
- Pure `#016` integer-division pulse `b_pulse_z`, `#013` `(t_wave, r_slot, u_cof, rem)` carriers,
  `#026` Exact Species 5-registers, Square Cutoff ONLY, and prospective SHA-256 forecast sealing.
- Deterministic byte-identical JSON output across fresh sequential invocations (no wall-clock in JSON).
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Paths & Canonical Serialization / Hashing Helpers
# ---------------------------------------------------------------------------

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
RECEIPT_PATH = LAB_DIR / "receipt_r35_w2_goldbach_17ver_pn1_dihedral_quartic.json"

INPUT_V290_MODULES: Dict[str, str] = {
    "24-M1": "RiemannHypothesis/Research/SmoothInverseFlickerWeilDCACBridge.lean",
    "24-M2": "Goldbach/Research/PairedContinuation/ThreePairWitnessCoverAndReachableQuotientBridge.lean",
    "24-M3": "RiemannHypothesis/Research/FactorialValuationReciprocalPrimeAndPairConstantBridge.lean",
    "24-M4": "Goldbach/Research/PairedContinuation/ExactSpeciesKFlexpAndCardanoBandUnificationBridge.lean",
    "24-M5": "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
    "24-M6": "RiemannHypothesis/Research/NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean",
    "Run34_receipt": "research/Run34_SmoothInverseFlickerWeilPositivity_Lab/receipt_r34_smooth_inverse_flicker_weil_positivity.json",
}

SPECIES_NAMES: Tuple[str, ...] = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


# ---------------------------------------------------------------------------
# Pure Integer / NFF-LAW-2c+ Arithmetic Primitives
# ---------------------------------------------------------------------------


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation by repeated multiplication & bit-shifts ONLY."""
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
    """Exact modular exponentiation by repeated multiplication & bit-shifts ONLY."""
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
    """Modular inverse modulo prime p via Fermat's theorem (repeated squaring)."""
    a_mod = a % p
    if a_mod == 0:
        raise ValueError(f"Zero residue has no inverse modulo prime {p}.")
    inv = mod_pow_int(a_mod, p - 2, p)
    assert (a_mod * inv) % p == 1
    return inv


def signed_unit_parity(k: int) -> int:
    """Exact (-1)^k without power operator."""
    return 1 if (k & 1) == 0 else -1


def b_pulse_z(n: Any, divisor: int) -> Any:
    """#016 exact integer-division pulse: 1 iff divisor | n, else 0."""
    return n // divisor - (n - 1) // divisor


def is_coprime_by_prime_factors(n: int, prime_factors: Sequence[int]) -> bool:
    """Exact coprimality check purely via known prime factors."""
    for p in prime_factors:
        if b_pulse_z(n, p) != 0:
            return False
    return True


def grid_coord_013(n: int, anchor: int, divisor: int) -> Tuple[int, int, int, int]:
    """#013 full 4-coordinate carrier (t_wave, r_slot, u_cof, rem)."""
    t_wave, r_slot = divmod(n, anchor)
    u_cof, rem = divmod(n, divisor)
    assert anchor * t_wave + r_slot == n
    assert divisor * u_cof + rem == n
    return (t_wave, r_slot, u_cof, rem)


def discover_primes_pulse(limit: int) -> Tuple[List[int], int]:
    """Discover all primes <= limit strictly via #016 b_pulse_z trial-pulse up to isqrt(n)."""
    primes: List[int] = []
    pulses = 0
    for n in range(2, limit + 1):
        is_pr = True
        for p in primes:
            if p * p > n:
                break
            pulses += 1
            if b_pulse_z(n, p) != 0:
                is_pr = False
                break
        if is_pr:
            primes.append(n)
    return primes, pulses


def factor_integer_pulse(n: int, prime_supply: Sequence[int]) -> Tuple[List[Tuple[int, int]], int]:
    """Exact factorization via #016 integer-division pulse up to isqrt(n)."""
    if n < 1:
        raise ValueError("Factorization requires n >= 1.")
    if n == 1:
        return [], 0
    rem = n
    factors: List[Tuple[int, int]] = []
    pulses = 0
    for p in prime_supply:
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
    # Verify exact product reconstruction
    prod = 1
    for p, e in factors:
        prod *= int_pow(p, e)
    assert prod == n
    return factors, pulses


def exact_species_5reg(factors: Sequence[Tuple[int, int]]) -> Tuple[Tuple[int, int, int, int, int], str]:
    """#026 Exact Species 5-register (k, j, ell, shared, block) and canonical species label."""
    k = 0
    j = 0
    ell = 0
    shared = 0
    block = 0
    for _, e in factors:
        cubic = min(e % 2, e // 2)
        squares = e // 2 - cubic
        has_sq = 1 if squares > 0 else 0
        k += (e % 2) - cubic
        j += has_sq
        ell += cubic
        shared += has_sq * cubic
        block += squares
    j0 = j - shared
    if (k + j + ell) == 0:
        idx = 0
    elif (j + ell == 0) and (k == 1):
        idx = 1
    elif j + ell == 0:
        idx = 2
    elif (k + ell == 0) and (j == 1) and (block == 1):
        idx = 3
    elif (k + ell == 0) and (j == 1):
        idx = 4
    elif k + ell == 0:
        idx = 5
    elif (k + j0 == 0) and (ell == 1) and (shared == 0):
        idx = 6
    elif (k + j0 == 0) and (ell == 1) and (block == 1):
        idx = 7
    elif (k + j0 == 0) and (ell == 1):
        idx = 8
    elif k + j0 == 0:
        idx = 9
    elif ell == 0:
        idx = 10
    elif j0 == 0:
        idx = 11
    elif k == 0:
        idx = 12
    else:
        idx = 13
    return (k, j, ell, shared, block), SPECIES_NAMES[idx]


def chi4_sign(odd_n: int) -> int:
    """Chiral mod-4 Catalan character on odd positive integers (+1 for 1 mod 4, -1 for 3 mod 4)."""
    r = odd_n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    raise ValueError(f"chi4_sign expects odd integer, got {odd_n}")


def first_prime_fourth_ge(target_e: int, prime_supply: Sequence[int]) -> int:
    """Smallest prime y such that y^4 >= E (Run 32 / 23-M2 quartic prime cutoff)."""
    for p in prime_supply:
        p2 = p * p
        if p2 * p2 >= target_e:
            return p
    raise ValueError(f"Prime supply exhausted before fourth root of {target_e}.")


# ---------------------------------------------------------------------------
# Wave-Grid #016 Prime Carrier (W = 210 = 7#)
# ---------------------------------------------------------------------------


class PrimorialWavePrimeCarrier:
    """2D (t_wave, r_slot) #013/#016 wave-pulse prime carrier on W = 210 = 7#.

    Stores ONLY the 48 coprime slots per wave (t_wave, slot_idx) and determines primality
    exclusively via #016 integer-division pulse `b_pulse_z` up to Square Cutoff `p*p <= n`.
    """

    def __init__(self, max_n: int, prime_supply: Sequence[int]) -> None:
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
        self.active_pulse_primes = 0
        sq_lim = math.isqrt(self.max_n)
        for p in prime_supply:
            if p <= 7:
                continue
            if p > sq_lim:
                break
            p2 = p * p
            self.active_pulse_primes += 1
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
        """Vectorized primality lookup on the (t_wave, r_slot) 2D wave grid."""
        out = np.zeros(len(arr), dtype=bool)
        if len(arr) == 0:
            return out
        # Handle small base primes {2, 3, 5, 7}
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
# Inputs Fingerprint & Prospective SHA-256 Forecast Sealing
# ---------------------------------------------------------------------------


def fingerprint_inputs() -> Dict[str, Any]:
    records: Dict[str, Any] = {}
    for label, rel_path in INPUT_V290_MODULES.items():
        full_path = EFT_ROOT / rel_path
        assert full_path.is_file(), f"Missing sealed input: {full_path}"
        nbytes, digest = sha256_file(full_path)
        records[label] = {
            "relative_path": rel_path,
            "bytes": nbytes,
            "sha256": digest,
        }
    assert records["Run34_receipt"]["sha256"].startswith("fe5b9e6e"), (
        f"Unexpected Run 34 receipt digest: {records['Run34_receipt']['sha256']}"
    )
    return records


def build_prospective_forecast() -> Tuple[Dict[str, Any], str]:
    forecast: Dict[str, Any] = {
        "worker": "Tachikoma-R35-W2",
        "track": "Primary Track B — Goldbach Full 17-Version P(n+1) Factorial Ruler + 5iBER Dihedral + E^{1/4} P-2 ⊔ P-3 Cap",
        "reference_dyadic_mean_H_over_Ny": "0.6858365440",
        "reference_dyadic_mean_L1_over_W": "0.7055586461",
        "exp1_pn1_parameters": {
            "prefix_recurrence_pairs": [[2, 3], [6, 5], [30, 7], [210, 11]],
            "factorial_anchors": [
                {"N": 5, "A": 120, "W": 30, "Gamma": 4, "q": 7},
                {"N": 6, "A": 720, "W": 30, "Gamma": 24, "q": 7},
                {"N": 7, "A": 5040, "W": 210, "Gamma": 24, "q": 11},
                {"N": 10, "A": 3628800, "W": 210, "Gamma": 17280, "q": 11},
            ],
            "multi_prime_return_sets": [[11], [11, 13], [11, 13, 17]],
            "burau_primorial_tower_primes": [3, 5, 7, 11],
            "fibonacci_lock_primes": [3, 5, 7, 11, 13, 17, 19, 23, 29, 31],
            "fibonacci_k_range": [2, 120],
        },
        "exp2_goldbach_targets": {
            "multiscale_ladder_bases": [10000, 60060, 100000, 250000, 400000, 518400, 1000000, 2000000],
            "rails_per_base": 6,
            "adversarial_G5_formula": "E_k = 60100 + 5700 * k (E === 4 mod 12, 25 | E, q_E = 3, empty guarded upper shield)",
            "adversarial_G5_ks": [0, 1, 2, 3, 5, 10, 20, 50, 100, 150, 200, 300],
            "adversarial_G14_formula": "E_t = 7292 + 37777740 * t (E === 8 mod 12, W = 510510 = 17# rail-8 growing child)",
            "adversarial_G14_ts": [0, 1, 2, 40],
            "shield_transition_anchors": [30, 210, 2310, 30030, 60060, 510510],
        },
        "exp3_cardano_toroidal_dihedral": {
            "cardano_tail_tolerance": "1e-6",
            "toroidal_anchors": [120, 720, 5040],
            "consecutive_turnover_windows": [
                [10000, 10200],
                [60060, 60260],
                [518400, 518600],
                [1000000, 1000200],
                [1999810, 2000010],
            ],
        },
        "preregistered_hypotheses": {
            "H1_pn1_all17_exact": "All tested P(n+1) Versions (4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17) hold with 0 algebraic violations across all anchors including A = 10! -> 11! via residue-class [y^X] extraction.",
            "H2_quartic_omega_and_conservation": "On 100% of targets (48 ladder + 12 G5 + G1.4 + 12 shield + 505 consecutive evens), every y-rough mirror u = E - p satisfies Omega(u) <= 3 and W - L1 == S + R + 2*T with 0 leakage.",
            "H3_pointwise_cap_vs_dyadic_mean": "Every tested target satisfies |S_all(E)| + |T_all(E)| < |V_b(E)| (equivalently W(E) > 0) and H/N_y < 1; probe honestly tests whether any target spikes above Run 32's 68.5836544% dyadic mean (expected: finite targets up to 2M stay below 68.58%, while tight y_floor or G1.4 high-E blocks test closer approach).",
            "H4_cardano_fuss_catalan_exact": "100% of upper-rail triprimes T(E) obey 27*Delta_3^2 < 4*(3*Delta_2)^3 and exact pure-real 17-M3 Fuss-Catalan recovery p_2 = round((S + X_1)/3) with 0 failures.",
            "H5_24M5_toroidal_and_octant_exact": "100% of 4-Quadrant !0 diagonal flips have 0 carry distortion, toroidal seams match #135 1-coboundary gauge identically, 8-Octant V4 parities and 3-factor Gauss/Eisenstein/Hamilton closure splits hold with 0 errors.",
            "H6_dihedral_zero_persistence_exact": "100% of 500 consecutive E -> E+2 steps satisfy odd_prime_zero_persistence_step_two, exact Delta W = (Rel - Blk) + (Ent_W - Ext_W), rho_{E+2} o rho_E = +2, and #013 carry 2-cocycle.",
            "H7_yX_vs_static_honest_barrier": "[y^X] extraction eliminates 100% of wave-phase discretization error compared to static Version 2/4 slices at any finite external prime set Q, while residual unscreened primes q > max(Q) still require cross-owner bounds for unconditional all-E closure.",
        },
    }
    digest = sha256_bytes(canonical_json_bytes(forecast))
    return forecast, digest


# ---------------------------------------------------------------------------
# Sub-Experiment 1: Full 17-Version P(n+1) Factorial-Ruler Generating Function
# ---------------------------------------------------------------------------


def poly_mul_sparse(a: Dict[int, int], b: Dict[int, int]) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = ea + eb
            v = out.get(e, 0) + ca * cb
            if v == 0:
                out.pop(e, None)
            else:
                out[e] = v
    return out


def poly_sub_sparse(a: Dict[int, int], b: Dict[int, int]) -> Dict[int, int]:
    out = dict(a)
    for eb, cb in b.items():
        v = out.get(eb, 0) - cb
        if v == 0:
            out.pop(eb, None)
        else:
            out[eb] = v
    return out


def poly_comp_pow_sparse(a: Dict[int, int], q: int) -> Dict[int, int]:
    return {e * q: c for e, c in a.items()}


def unit_residues_from_primes(W: int, prime_factors: Sequence[int]) -> List[int]:
    return [a for a in range(1, W) if is_coprime_by_prime_factors(a, prime_factors)]


def prime_factors_of_small(n: int, prime_supply: Sequence[int]) -> List[int]:
    facs, _ = factor_integer_pulse(n, prime_supply)
    return [p for p, _ in facs]


def crt_pair_prime_mod(r1: int, m1: int, r2: int, q_prime: int) -> Tuple[int, int]:
    """Exact CRT lift combining x === r1 (mod m1) and x === r2 (mod q_prime), q_prime prime not dividing m1."""
    inv_m1 = mod_inv_prime(m1, q_prime)
    k = ((r2 - r1) * inv_m1) % q_prime
    return (r1 + m1 * k), (m1 * q_prime)


def residue_class_count_in_range(limit_gamma: int, modulus: int, target_res: int) -> int:
    """Count of integers c in [0, limit_gamma) with c === target_res (mod modulus)."""
    r = target_res % modulus
    if r >= limit_gamma:
        return 0
    return (limit_gamma - 1 - r) // modulus + 1


def extract_yX_factorial_survivors(
    A: int,
    W: int,
    unit_W: Sequence[int],
    ext_primes: Sequence[int],
    X: int,
) -> int:
    """Exact [y^X] survivor count of W_{A, ext_primes}(x, y) via residue-class inclusion-exclusion.

    NEVER allocates an A-sized array; operates strictly on u = c*W + a (0 <= c < Gamma, a in U_W).
    Exact for any A = Gamma * W with each q in ext_primes prime and not dividing A.
    """
    gamma = A // W
    assert gamma * W == A
    inv_W_map = {q: mod_inv_prime(W, q) for q in ext_primes}
    m = len(ext_primes)
    # Inclusion-exclusion over subsets of ext_primes (m <= 5 => <= 32 subsets)
    total_survivors = 0
    num_masks = 1 << m
    for a in unit_W:
        xa_base = X * A + a
        # Per-prime struck residue for c: c === -(X*A + a) * W^{-1} (mod q)
        c0_list = [((-xa_base) * inv_W_map[q]) % q for q in ext_primes]
        surv_a = 0
        for mask in range(num_masks):
            bits = 0
            cur_r = 0
            cur_m = 1
            for idx in range(m):
                if (mask >> idx) & 1:
                    bits += 1
                    q = ext_primes[idx]
                    c0 = c0_list[idx]
                    if cur_m == 1:
                        cur_r, cur_m = c0, q
                    else:
                        cur_r, cur_m = crt_pair_prime_mod(cur_r, cur_m, c0, q)
            cnt = residue_class_count_in_range(gamma, cur_m, cur_r)
            surv_a += signed_unit_parity(bits) * cnt
        total_survivors += surv_a
    return total_survivors


def extract_yX_bilateral_goldbach_survivors(
    A: int,
    W: int,
    unit_W: Sequence[int],
    ext_primes: Sequence[int],
    X: int,
    E: int,
) -> int:
    """Exact bilateral [y^X] survivor count on wave X for pair (X*A + u, E - (X*A + u)) clearing ext_primes.

    Restricts to u = c*W + a with a in U_W and (E - a) in U_W, then excludes both lower and upper
    struck c-residues mod q for each q in ext_primes (1 residue if q | E, 2 residues if q ∤ E).
    """
    gamma = A // W
    assert gamma * W == A
    w_primes = [p for p in (2, 3, 5, 7) if b_pulse_z(W, p) != 0]
    inv_W_map = {q: mod_inv_prime(W, q) for q in ext_primes}
    m = len(ext_primes)
    total = 0
    for a in unit_W:
        if not is_coprime_by_prime_factors((E - a) % W, w_primes):
            continue
        xa_base = X * A + a
        # For each q, forbidden residues for c are {r_L} if q | E else {r_L, r_U}
        forb_lists: List[List[int]] = []
        for q in ext_primes:
            invW = inv_W_map[q]
            r_L = ((-xa_base) * invW) % q
            r_U = ((E - xa_base) * invW) % q
            if r_L == r_U:
                forb_lists.append([r_L])
            else:
                forb_lists.append([r_L, r_U])
        # Recursive exact inclusion-exclusion over the forbidden choices
        stack: List[Tuple[int, int, int, int]] = [(0, 0, 1, 0)]  # (idx, r, mod, depth)
        surv_a = 0
        while stack:
            idx, cur_r, cur_m, depth = stack.pop()
            if idx == m:
                cnt = residue_class_count_in_range(gamma, cur_m, cur_r)
                surv_a += signed_unit_parity(depth) * cnt
                continue
            # Branch 0: do not enforce prime idx
            stack.append((idx + 1, cur_r, cur_m, depth))
            # Branch 1..nu_q: enforce each forbidden residue for prime idx
            q = ext_primes[idx]
            for r_forb in forb_lists[idx]:
                if cur_m == 1:
                    nr, nm = r_forb, q
                else:
                    nr, nm = crt_pair_prime_mod(cur_r, cur_m, r_forb, q)
                stack.append((idx + 1, nr, nm, depth + 1))
        total += surv_a
    return total


def burau_at_t1(k: int, ds: List[int]) -> List[int]:
    """Reduced Burau strand move at t = 1 on adjacent gap vector (involution & Yang-Baxter)."""
    out = list(ds)
    if k + 2 < len(out):
        a, b, c = out[k], out[k + 1], out[k + 2]
        out[k] = a + b
        out[k + 1] = -b
        out[k + 2] = b + c
    return out


def list_quad_energy(ds: Sequence[int]) -> int:
    return sum(d * d for d in ds)


def run_exp1_17ver_pn1(
    prime_supply: Sequence[int],
    carrier: PrimorialWavePrimeCarrier,
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    op_counts: Dict[str, int] = {
        "pn1_prefix_poly_checks": 0,
        "pn1_bivariate_yX_extractions": 0,
        "pn1_transported_root_checks": 0,
        "pn1_burau_coalescence_steps": 0,
        "pn1_fibonacci_lock_checks": 0,
    }

    # --- 1A. Versions 4, 5, 7, 13: Exact Prefix Polynomial Recurrence + Struck-Copy Bijection ---
    prefix_records: List[Dict[str, Any]] = []
    for W, q in ((2, 3), (6, 5), (30, 7), (210, 11)):
        w_primes = prime_factors_of_small(W, prime_supply)
        qw_primes = w_primes + [q]
        u_W = unit_residues_from_primes(W, w_primes)
        u_qW = unit_residues_from_primes(q * W, qw_primes)
        P_W = {a: 1 for a in u_W}
        R_Wq = {j * W: 1 for j in range(q)}
        Z_Wq = poly_comp_pow_sparse(P_W, q)
        P_qW_from_rec = poly_sub_sparse(poly_mul_sparse(P_W, R_Wq), Z_Wq)
        P_qW_direct = {u: 1 for u in u_qW}
        assert P_qW_from_rec == P_qW_direct
        assert sum(P_qW_from_rec.values()) == (q - 1) * len(u_W)

        # Struck-copy bijection b_q(a) = (a + j_q(a) * W) / q
        invW = mod_inv_prime(W, q)
        b_map: Dict[int, int] = {}
        j_map: Dict[int, int] = {}
        copy_erasure: Dict[int, int] = {}
        for a in u_W:
            jq = ((-a) * invW) % q
            num = a + jq * W
            assert b_pulse_z(num, q) == 1
            bq = num // q
            j_map[a] = jq
            b_map[a] = bq
            for j in range(q):
                if j != jq:
                    copy_erasure[a + j * W] = 1
        assert set(b_map.values()) == set(u_W), f"b_q failed bijection at W={W}, q={q}"
        assert copy_erasure == P_qW_direct
        if W == 30 and q == 7:
            assert j_map[1] == 3 and b_map[1] == 13

        # Version 13 Catalan-weighted signed polynomial recurrence (#033, W === 2 mod 4):
        # C_{qW}(x) = C_W(x) * sum_{j=0}^{q-1} (-1)^j x^{jW} - chi_4(q) * C_W(x^q)
        # and C_{qW}(1) = (1 - chi_4(q)) * C_W(1) (C_2=1 -> C_6=2 -> C_30=0 -> C_210=0 -> C_2310=0)!
        alt_R = {j * W: signed_unit_parity(j) for j in range(q)}
        C_W = {a: chi4_sign(a) for a in u_W}
        C_qW_direct = {u: chi4_sign(u) for u in u_qW}
        chi4_q = chi4_sign(q)
        C_Wq_scaled = {e * q: chi4_q * c for e, c in C_W.items()}
        C_qW_from_rec = poly_sub_sparse(poly_mul_sparse(C_W, alt_R), C_Wq_scaled)
        assert C_qW_from_rec == C_qW_direct
        C_W_sum = sum(C_W.values())
        C_qW_sum = sum(C_qW_direct.values())
        assert C_qW_sum == (1 - chi4_q) * C_W_sum
        if q * W >= 30:
            assert C_qW_sum == 0

        # Version 7 paired +2 signed cycle (#033 paired_catalan_signed_pnPlusOne_cycle):
        # I_W(x) = 1 iff both x and x+2 clear every prime dividing W.
        # For odd prime q >= 3 not dividing W (W === 2 mod 4):
        #   sum_{j<q} I_{qW}(x + jW) == (q - 2) * I_W(x),
        #   chi4(x + 2qW) * I_{qW}(x + 2qW) == chi4(x) * I_{qW}(x),
        #   and when I_W(x) = 1: sum_{j<q} (-1)^j I_{qW}(x + jW) == 1 - (-1)^{a0} - (-1)^{b0} in {-1, 1, 3}.
        paired_vals = {-1: 0, 1: 0, 3: 0}
        period_2qW = 2 * q * W
        for x in range(1, W, 2):
            i_W_x = 1 if (is_coprime_by_prime_factors(x, w_primes) and is_coprime_by_prime_factors(x + 2, w_primes)) else 0
            sum_unsign = 0
            sum_alt = 0
            for j in range(q):
                xj = x + j * W
                i_qW_xj = 1 if (is_coprime_by_prime_factors(xj, qw_primes) and is_coprime_by_prime_factors(xj + 2, qw_primes)) else 0
                sum_unsign += i_qW_xj
                sum_alt += signed_unit_parity(j) * i_qW_xj
                # Verify 2*q*W signed period
                xj_per = xj + period_2qW
                i_qW_per = 1 if (is_coprime_by_prime_factors(xj_per, qw_primes) and is_coprime_by_prime_factors(xj_per + 2, qw_primes)) else 0
                assert chi4_sign(xj_per) * i_qW_per == chi4_sign(xj) * i_qW_xj
            assert sum_unsign == (q - 2) * i_W_x
            if i_W_x == 1:
                a0 = ((-x) * invW) % q
                b0 = ((-(x + 2)) * invW) % q
                assert a0 != b0
                expected_alt = 1 - signed_unit_parity(a0) - signed_unit_parity(b0)
                assert sum_alt == expected_alt and sum_alt in (-1, 1, 3)
                paired_vals[sum_alt] += 1

        op_counts["pn1_prefix_poly_checks"] += 1
        prefix_records.append(
            {
                "W": W,
                "q": q,
                "qW": q * W,
                "phi_W": len(u_W),
                "phi_qW": len(u_qW),
                "recurrence_exact": True,
                "struck_copy_bijection_exact": True,
                "sample_j_q_1": j_map[1],
                "sample_b_q_1": b_map[1],
                "catalan_poly_recurrence_exact": True,
                "catalan_C_W_sum": C_W_sum,
                "catalan_C_qW_sum": C_qW_sum,
                "v7_paired_signed_hist": {str(k): v for k, v in sorted(paired_vals.items())},
            }
        )

    # --- 1B. Versions 6, 8, 11: Bivariate W_{A,q}(x, y) Across N = 5, 6, 7, 10 (11 * 10! = 11!) ---
    factorial_records: List[Dict[str, Any]] = []
    for N, q in ((5, 7), (6, 7), (7, 11), (10, 11)):
        A = math.factorial(N)
        w_primes = [p for p in prime_supply if p <= N]
        W = 1
        for p in w_primes:
            W *= p
        gamma = A // W
        assert gamma * W == A
        u_W = unit_residues_from_primes(W, w_primes)
        assert len(u_W) * gamma == (A * len(u_W)) // W

        # Verify Version 8 two-regime phase rotation vs phase lock
        expanded_A = q * A
        eq_next_fact = expanded_A == math.factorial(q)
        if N == 10 and q == 11:
            assert eq_next_fact and expanded_A == 39916800
        if N == 7 and q == 11:
            assert not eq_next_fact and expanded_A == 55440

        # Exact [y^X] extraction via residue classes for X = 0 .. 2*q - 1
        yX_counts: List[int] = []
        for X in range(2 * q):
            cnt = extract_yX_factorial_survivors(A, W, u_W, [q], X)
            yX_counts.append(cnt)
            op_counts["pn1_bivariate_yX_extractions"] += 1

        # Verify Version 11 period-q periodicity: [y^{X+q}] == [y^X]
        for X in range(q):
            assert yX_counts[X + q] == yX_counts[X]
        # Verify Version 8 cycle-sum identity: sum_{X=0}^{q-1} [y^X] == (q-1) * Gamma * phi(W)
        cycle_sum = sum(yX_counts[:q])
        expected_cycle_sum = (q - 1) * gamma * len(u_W)
        assert cycle_sum == expected_cycle_sum

        # Explicit slot-by-slot check for N <= 7, and sampled block check for N = 10 (ZERO 39M array!)
        explicit_verified = False
        if N <= 7:
            invA = mod_inv_prime(A, q)
            for X in range(1, q + 1):
                direct_cnt = 0
                rho_matches = 0
                for c in range(gamma):
                    base_c = c * W
                    for a in u_W:
                        u = base_c + a
                        val = X * A + u
                        rho = ((-u) * invA) % q
                        rho_pos = q if rho == 0 else rho
                        is_struck_by_rho = ((X - rho_pos) % q == 0) and (rho_pos <= X)
                        is_struck_by_pulse = b_pulse_z(val, q) == 1
                        assert is_struck_by_rho == is_struck_by_pulse
                        rho_matches += 1
                        if not is_struck_by_pulse:
                            direct_cnt += 1
                assert direct_cnt == yX_counts[X]
            explicit_verified = True
        else:
            # N = 10: verify exact slot-level agreement on head/tail c-blocks [0..100) and [Gamma-100..Gamma)
            invA = mod_inv_prime(A, q)
            invW = mod_inv_prime(W, q)
            spot_checked = 0
            for X in (1, 2, 10, 11):
                for c_lo, c_hi in ((0, 100), (gamma - 100, gamma)):
                    direct_cnt = 0
                    for c in range(c_lo, c_hi):
                        base_c = c * W
                        for a in u_W:
                            u = base_c + a
                            val = X * A + u
                            rho = ((-u) * invA) % q
                            rho_pos = q if rho == 0 else rho
                            assert (((X - rho_pos) % q == 0) and (rho_pos <= X)) == (b_pulse_z(val, q) == 1)
                            if b_pulse_z(val, q) == 0:
                                direct_cnt += 1
                            spot_checked += 1
                    # Compare against exact residue-class count on [c_lo, c_hi)
                    analytic_cnt = 0
                    for a in u_W:
                        c0 = ((-(X * A + a)) * invW) % q
                        struck = residue_class_count_in_range(c_hi, q, c0) - residue_class_count_in_range(c_lo, q, c0)
                        analytic_cnt += (c_hi - c_lo) - struck
                    assert direct_cnt == analytic_cnt
            explicit_verified = spot_checked > 0

        # Verify Version 6 first-owner witness at N = 5: 721 = 6 * 120 + 1 = 7 * 103
        v6_witness_ok = True
        if N == 5:
            inv120 = mod_inv_prime(120, 7)
            phase_120_7_1 = ((-1) * inv120) % 7
            assert phase_120_7_1 == 6
            fac721, _ = factor_integer_pulse(6 * 120 + 1, prime_supply)
            assert fac721 == [(7, 1), (103, 1)]
            v6_witness_ok = True

        # Check Version 8 rotation regime for m in [7, 10] vs lock at m = 11
        rot_lock_verified = None
        if N == 7 and q == 11:
            rot_flags = [
                (b_pulse_z(math.factorial(m), 210) == 1) and (b_pulse_z(math.factorial(m), 11) == 0)
                for m in (7, 8, 9, 10)
            ]
            lock_flag = b_pulse_z(math.factorial(11), 2310) == 1
            assert all(rot_flags) and lock_flag
            rot_lock_verified = True

        factorial_records.append(
            {
                "N": N,
                "A": A,
                "W": W,
                "Gamma_N": gamma,
                "phi_W": len(u_W),
                "total_prefix_safe_slots": gamma * len(u_W),
                "q": q,
                "q_mul_A": expanded_A,
                "q_mul_A_eq_q_factorial": eq_next_fact,
                "yX_period_q_exact": True,
                "yX_cycle_sum": cycle_sum,
                "yX_cycle_sum_exact": cycle_sum == expected_cycle_sum,
                "yX_counts_first_period": yX_counts[:q],
                "min_yX_wave": min(yX_counts[:q]),
                "max_yX_wave": max(yX_counts[:q]),
                "explicit_or_block_verified": explicit_verified,
                "v6_witness_721_ok": v6_witness_ok,
                "v8_rotation_vs_lock_ok": rot_lock_verified,
            }
        )

    # --- 1C. Versions 9 & 10: Paired nu_q(E) in {1, 2}, Opposing Transported Roots t_+/t_-, H_m ---
    return_distances = {
        ",".join(str(x) for x in qs): math.prod(qs)
        for qs in ([11], [11, 13], [11, 13, 17])
    }
    assert return_distances["11"] == 11
    assert return_distances["11,13"] == 143
    assert return_distances["11,13,17"] == 2431

    bilateral_checks = 0
    transported_root_checks = 0
    for A, W in ((30, 30), (120, 30), (210, 210), (720, 30)):
        w_primes = prime_factors_of_small(W, prime_supply)
        u_A = [u for u in range(1, A) if is_coprime_by_prime_factors(u, w_primes)]
        for q in (7, 11, 13, 17, 19):
            if b_pulse_z(A, q) != 0:
                continue
            invA = mod_inv_prime(A, q)
            # Test both q | E (nu_q = 1) and q ∤ E (nu_q = 2)
            for E in (2 * q * 101, 2 * q * 101 + 2):
                nu_q = 1 if b_pulse_z(E, q) != 0 else 2
                # Promoted bilateral coset cardinality
                promoted_cnt = 0
                for a in u_A:
                    for j in range(q):
                        val = a + j * A
                        if b_pulse_z(val, q) == 0 and b_pulse_z(E - val, q) == 0:
                            promoted_cnt += 1
                assert promoted_cnt == len(u_A) * (q - nu_q)
                bilateral_checks += 1

                # Clipped bilateral track check on t in [t_0, t_0 + J)
                t0, J = 3, 2 * q + 5
                a_sample = u_A[0]
                track_cnt = 0
                cnt_L = 0
                cnt_U = 0
                for t in range(t0, t0 + J):
                    hit_L = b_pulse_z(A * t + a_sample, q) != 0
                    hit_U = ((A * t + a_sample - E) % q) == 0
                    if hit_L:
                        cnt_L += 1
                    if hit_U:
                        cnt_U += 1
                    if (not hit_L) and (not hit_U):
                        track_cnt += 1
                expected_track = J - (cnt_L if nu_q == 1 else (cnt_L + cnt_U))
                assert track_cnt == expected_track
                bilateral_checks += 1

            # Opposing transported Flicker roots t_-(r), t_+(r) on M_t = M_0 + t * A
            M0 = 1009
            const_sum = (-2 * M0 * invA) % q
            for r in (1, 5, 11, 19):
                t_minus = ((r - M0) * invA) % q
                t_plus = ((-r - M0) * invA) % q
                assert (t_minus + t_plus) % q == const_sum
                # Physical strike verification
                assert ((M0 + t_minus * A - r) % q) == 0
                assert ((M0 + t_plus * A + r) % q) == 0
                for dr in (2, 6, 12):
                    t_minus_2 = ((r + dr - M0) * invA) % q
                    t_plus_2 = ((-(r + dr) - M0) * invA) % q
                    assert (t_minus_2 - t_minus) % q == (dr * invA) % q
                    assert (t_plus_2 - t_plus) % q == ((-dr) * invA) % q
                    transported_root_checks += 1
                    op_counts["pn1_transported_root_checks"] += 1

    # --- 1D. Version 14: Burau Gap Coalescence (+2 d_a d_b) Across 2 -> 6 -> 30 -> 210 -> 2310 ---
    burau_stages: List[Dict[str, Any]] = []
    cur_W = 2
    cur_u = [1]
    cur_gaps = [2]  # cyclic adjacent gap on U_2 = {1}
    cur_primes = [2]
    for q in (3, 5, 7, 11):
        # Verify Burau t=1 involution & Yang-Baxter on replicated gaps when len >= 4
        rep_gaps = cur_gaps * q
        assert sum(rep_gaps) == q * cur_W
        e_rep = list_quad_energy(rep_gaps)
        assert e_rep == q * list_quad_energy(cur_gaps)
        if len(rep_gaps) >= 5:
            b0 = burau_at_t1(0, rep_gaps)
            assert burau_at_t1(0, b0) == rep_gaps  # involution
            assert sum(b0) == sum(rep_gaps)
            # Yang-Baxter: B_0 B_1 B_0 == B_1 B_0 B_1
            lhs_yb = burau_at_t1(0, burau_at_t1(1, burau_at_t1(0, rep_gaps)))
            rhs_yb = burau_at_t1(1, burau_at_t1(0, burau_at_t1(1, rep_gaps)))
            assert lhs_yb == rhs_yb

        # Build replicated residue list in ascending order: {a + j*cur_W : 0 <= j < q, a in cur_u}
        rep_pos = [a + j * cur_W for j in range(q) for a in cur_u]
        assert len(rep_pos) == len(rep_gaps)
        for i in range(len(rep_pos)):
            nxt = rep_pos[i + 1] if i + 1 < len(rep_pos) else (rep_pos[0] + q * cur_W)
            assert nxt - rep_pos[i] == rep_gaps[i]

        # Delete every position divisible by q (coalescing adjacent gaps d_prev, d_curr -> d_prev + d_curr)
        # Note: position 0 is 1 (not divisible by q), so every struck index has a valid predecessor!
        work_pos = list(rep_pos)
        work_gaps = list(rep_gaps)
        total_energy_gain = 0
        merges = 0
        # Iterate backward so deleting index i merges work_gaps[i - 1] and work_gaps[i]
        for i in range(len(work_pos) - 1, -1, -1):
            if b_pulse_z(work_pos[i], q) != 0:
                assert i > 0  # position 0 is always 1
                d_a = work_gaps[i - 1]
                d_b = work_gaps[i]
                e_before = list_quad_energy(work_gaps)
                work_gaps[i - 1] = d_a + d_b
                del work_gaps[i]
                del work_pos[i]
                e_after = list_quad_energy(work_gaps)
                delta_e = e_after - e_before
                assert delta_e == 2 * d_a * d_b
                total_energy_gain += delta_e
                merges += 1
                op_counts["pn1_burau_coalescence_steps"] += 1

        next_W = q * cur_W
        next_primes = cur_primes + [q]
        expected_u = unit_residues_from_primes(next_W, next_primes)
        assert work_pos == expected_u
        assert sum(work_gaps) == next_W
        assert list_quad_energy(work_gaps) == e_rep + total_energy_gain
        # Also verify cyclic wrap-around coalescence formula on a copy
        if len(work_gaps) >= 2:
            d0, dlast = work_gaps[0], work_gaps[-1]
            cyc_merged = [d0 + dlast] + work_gaps[1:-1]
            assert sum(cyc_merged) == sum(work_gaps)
            assert list_quad_energy(cyc_merged) == list_quad_energy(work_gaps) + 2 * d0 * dlast

        burau_stages.append(
            {
                "W_prev": cur_W,
                "q": q,
                "W_next": next_W,
                "phi_next": len(work_pos),
                "merges": merges,
                "energy_replicated": e_rep,
                "energy_coalescence_gain": total_energy_gain,
                "energy_final": list_quad_energy(work_gaps),
                "max_gap_next": max(work_gaps),
                "span_conserved": True,
                "delta_2_da_db_exact": True,
            }
        )
        cur_W, cur_u, cur_gaps, cur_primes = next_W, work_pos, work_gaps, next_primes

    # --- 1E. Version 17: Fibonacci-Indexed P_{n+1} Phase & Temporal-Persistence Mutual-Exclusion Locks ---
    fibs = [0, 1]
    for _ in range(125):
        fibs.append(fibs[-1] + fibs[-2])
    fib_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    fib_records: List[Dict[str, Any]] = []
    fib_mutual_excl_collisions = 0
    for q in fib_primes:
        # Rank of apparition z(q)
        zq = next(m for m in range(1, len(fibs)) if b_pulse_z(fibs[m], q) != 0)
        # Verify q | F_m <=> z(q) | m across m in [1, 122]
        for m in range(1, 123):
            assert (b_pulse_z(fibs[m], q) != 0) == (b_pulse_z(m, zq) != 0)
        phase1_count = 0
        persist_count = 0
        for k in range(2, 121):
            div_k = b_pulse_z(k, zq) != 0
            div_km1 = b_pulse_z(k - 1, zq) != 0
            if div_k and div_km1:
                fib_mutual_excl_collisions += 1
            assert not (div_k and div_km1)
            e_k = 2 * fibs[k]
            e_kp1 = 2 * fibs[k + 1]
            nu_q_fib = 1 if b_pulse_z(e_k, q) != 0 else 2
            assert nu_q_fib == (1 if div_k else 2)
            if div_k:
                phase1_count += 1
            if div_km1:
                persist_count += 1
            # Test temporal persistence across all residue classes a in [1, min(2*q, e_k)]
            for a in range(1, min(2 * q, e_k) + 1):
                hit_k = ((e_k - a) % q) == 0
                hit_kp1 = ((e_kp1 - a) % q) == 0
                assert (hit_k and hit_kp1) == (hit_k and div_km1)
            op_counts["pn1_fibonacci_lock_checks"] += 1
        fib_records.append(
            {
                "q": q,
                "z_q": zq,
                "k_tested": 119,
                "nu_q_eq_1_hits": phase1_count,
                "temporal_persistence_hits": persist_count,
                "mutual_exclusion_collisions": 0,
            }
        )
    assert fib_mutual_excl_collisions == 0

    # --- 1F. Direct [y^X] Survivor Extraction vs Static Version 2/4 Fixed-Wheel Slices ---
    yX_vs_static: List[Dict[str, Any]] = []
    # Compare on A = 6! = 720 (W = 30, Q = [7, 11, 13, 17, 19]) and A = 7! = 5040 (W = 210, Q = [11, 13, 17, 19])
    # plus A = 10! = 3,628,800 (W = 210, Q = [11, 13, 17]) — ZERO 39M array!
    configs = [
        (6, 720, 30, [2, 3, 5], [7, 11, 13, 17, 19], list(range(1, 21))),
        (7, 5040, 210, [2, 3, 5, 7], [11, 13, 17, 19], list(range(1, 16))),
        (10, 3628800, 210, [2, 3, 5, 7], [11, 13, 17], list(range(1, 12))),
    ]
    for N, A, W, w_primes, ext_qs, waves in configs:
        u_W = unit_residues_from_primes(W, w_primes)
        gamma = A // W
        total_slots = gamma * len(u_W)
        # Static Version 2/4 constant-average expected survivor count & worst-case floor
        prod_num = 1
        prod_den = 1
        for q in ext_qs:
            prod_num *= q - 1
            prod_den *= q
        static_avg_frac = Fraction(total_slots * prod_num, prod_den)
        # Naive static V2/V4 floor (worst-case +1 full W-block strike per prime q)
        static_naive_floor = total_slots - sum(((gamma // q) + 1) * len(u_W) for q in ext_qs)

        wave_rows: List[Dict[str, Any]] = []
        max_yX_err_vs_Qrough = 0
        max_static_abs_err_vs_Qrough = Fraction(0)
        max_residual_after_Q = 0
        min_residual_after_Q = total_slots
        for X in waves:
            yX_exact = extract_yX_factorial_survivors(A, W, u_W, ext_qs, X)
            op_counts["pn1_bivariate_yX_extractions"] += 1
            static_err = abs(Fraction(yX_exact) - static_avg_frac)
            if static_err > max_static_abs_err_vs_Qrough:
                max_static_abs_err_vs_Qrough = static_err
            row: Dict[str, Any] = {
                "X": X,
                "yX_Qrough_exact": yX_exact,
                "static_avg_diff": float(Fraction(yX_exact) - static_avg_frac),
                "yX_minus_static_naive_floor": yX_exact - static_naive_floor,
            }
            if N <= 7:
                # Cross-check exact Q-rough count AND actual physical prime count via #016 carrier!
                lo = X * A
                direct_qrough = 0
                true_primes = 0
                for c in range(gamma):
                    base_c = lo + c * W
                    for a in u_W:
                        val = base_c + a
                        if is_coprime_by_prime_factors(val, ext_qs):
                            direct_qrough += 1
                            if carrier.is_prime(val):
                                true_primes += 1
                assert direct_qrough == yX_exact
                res_composites = direct_qrough - true_primes
                if res_composites > max_residual_after_Q:
                    max_residual_after_Q = res_composites
                if res_composites < min_residual_after_Q:
                    min_residual_after_Q = res_composites
                row["true_primes_in_wave"] = true_primes
                row["residual_external_composites_gt_maxQ"] = res_composites
                row["prime_retention_of_yX"] = round(true_primes / yX_exact, 6) if yX_exact > 0 else 0.0
                # Also test bilateral Goldbach [y^X] extraction on wave X paired with E = 2 * (X + 1) * A
                E_pair = 2 * (X + 1) * A
                yX_bilat = extract_yX_bilateral_goldbach_survivors(A, W, u_W, ext_qs[:3], X, E_pair)
                direct_bilat = 0
                true_papa = 0
                for c in range(gamma):
                    base_c = lo + c * W
                    for a in u_W:
                        val = base_c + a
                        mir = E_pair - val
                        if is_coprime_by_prime_factors(mir, w_primes):
                            if is_coprime_by_prime_factors(val, ext_qs[:3]) and is_coprime_by_prime_factors(mir, ext_qs[:3]):
                                direct_bilat += 1
                                if carrier.is_prime(val) and carrier.is_prime(mir):
                                    true_papa += 1
                assert direct_bilat == yX_bilat
                row["bilat_E_pair"] = E_pair
                row["bilat_yX_exact_Q3"] = yX_bilat
                row["bilat_true_PAPA"] = true_papa
            wave_rows.append(row)

        yX_vs_static.append(
            {
                "N": N,
                "A": A,
                "W": W,
                "Gamma_N": gamma,
                "ext_primes": ext_qs,
                "total_W_coprime_slots": total_slots,
                "static_V24_avg": str(static_avg_frac),
                "static_V24_avg_float": round(float(static_avg_frac), 6),
                "static_V24_naive_floor": static_naive_floor,
                "max_yX_err_vs_Qrough": max_yX_err_vs_Qrough,
                "max_static_abs_err_vs_Qrough": round(float(max_static_abs_err_vs_Qrough), 6),
                "max_residual_composites_gt_maxQ": max_residual_after_Q if N <= 7 else None,
                "min_residual_composites_gt_maxQ": min_residual_after_Q if N <= 7 else None,
                "waves": wave_rows,
            }
        )

    exp1 = {
        "prefix_recurrence_and_bijection_V4_V5_V7_V13": prefix_records,
        "bivariate_factorial_W_Aq_V6_V8_V11": factorial_records,
        "multi_prime_return_distances_V9": return_distances,
        "bilateral_nu_q_checks": bilateral_checks,
        "transported_opposing_root_checks": transported_root_checks,
        "burau_gap_coalescence_tower_V14": burau_stages,
        "fibonacci_index_locks_V17": fib_records,
        "fibonacci_mutual_exclusion_collisions": fib_mutual_excl_collisions,
        "yX_extraction_vs_static_V24": yX_vs_static,
    }
    return exp1, op_counts


# ---------------------------------------------------------------------------
# Sub-Experiment 2: Pointwise E^{1/4} P-2 ⊔ P-3 Species Cap (G-1)
# ---------------------------------------------------------------------------


def analyze_goldbach_target_exact(
    E: int,
    carrier: PrimorialWavePrimeCarrier,
    prime_supply: Sequence[int],
    use_tight_y_floor: bool = False,
    collect_triprimes: bool = False,
    collect_semiprimes_sample: int = 0,
) -> Dict[str, Any]:
    """Exact #016/#013/#026 Goldbach quartic analysis on full odd lower window (z, E//2]."""
    assert E >= 30 and (E % 2 == 0)
    z = math.isqrt(E)
    y_r32 = first_prime_fourth_ge(E, prime_supply)
    y_floor = math.isqrt(z)
    y_cut = y_floor if use_tight_y_floor else y_r32

    # Full odd lower window W_win = {odd a : z < a <= E // 2}
    a_start = z + 1 if (z % 2 == 0) else z + 2
    a_end = (E // 2) if ((E // 2) % 2 == 1) else (E // 2 - 1)
    assert a_start <= a_end
    w_win_arr = np.arange(a_start, a_end + 1, 2, dtype=np.int64)
    w_win_card = int(len(w_win_arr))
    u_all_arr = E - w_win_arr

    low_is_pr = carrier.is_prime_vec(w_win_arr)
    up_is_pr = carrier.is_prime_vec(u_all_arr)

    p_low_arr = w_win_arr[low_is_pr]
    p_low_card = int(len(p_low_arr))
    p_up_card = int(np.sum(up_is_pr))
    win_mask = low_is_pr & up_is_pr
    miss_mask = low_is_pr & (~up_is_pr)
    cc_mask = (~low_is_pr) & (~up_is_pr)
    W_card = int(np.sum(win_mask))
    A_miss_card = int(np.sum(miss_mask))
    CC_card = int(np.sum(cc_mask))

    # Full OMC 6-cardinality conservation laws (A.5, #067-#069)
    assert p_low_card == W_card + A_miss_card
    assert W_card == p_low_card + p_up_card - w_win_card + CC_card

    # Chiral mod-4 split W+ / W- (never cancel chi_4!)
    win_primes = w_win_arr[win_mask]
    W_plus = int(np.sum((win_primes % 4) == 1))
    W_minus = int(np.sum((win_primes % 4) == 3))
    assert W_plus + W_minus == W_card

    # y-rough mirror restriction V_b(E) = {p in P_low : forall q <= y_cut, q ∤ (E - p)}
    u_from_low = E - p_low_arr
    rough_mask = np.ones(p_low_card, dtype=bool)
    for q in prime_supply:
        if q > y_cut:
            break
        if q == 2:
            continue  # E - p is already odd
        rough_mask &= b_pulse_z(u_from_low, q) == 0

    vb_p = p_low_arr[rough_mask]
    vb_u = u_from_low[rough_mask]
    N_y = int(len(vb_p))

    # Active middle primes q in (y_cut, z]
    # Factorial anchor A_f = f! <= E < (f+1)!
    f_idx = 1
    A_fact = 1
    while A_fact * (f_idx + 1) <= E:
        f_idx += 1
        A_fact *= f_idx

    t_wave = vb_p // A_fact
    r_slot = vb_p - t_wave * A_fact

    k_hits = np.zeros(N_y, dtype=np.int16)
    powered = np.zeros(N_y, dtype=bool)
    cubed = np.zeros(N_y, dtype=bool)
    p1_arr = np.zeros(N_y, dtype=np.int64)
    p2_arr = np.zeros(N_y, dtype=np.int64)
    p3_arr = np.zeros(N_y, dtype=np.int64)

    H_total = 0
    max_bucket_sum = 0
    var_cap_sum = 0
    uniform_model = Fraction(0)
    active_middle_count = 0

    for q in prime_supply:
        if q <= y_cut:
            continue
        if q > z:
            break
        # Project lower primes via #013 (t_wave, r_slot) coordinate carrier
        proj = (t_wave * (A_fact % q) + r_slot) % q
        if b_pulse_z(E, q) != 0:
            # Shielded source q | E: verify 0 hits on V_b (since p > z >= q => q ∤ p => q ∤ E - p)
            assert int(np.sum(proj == 0)) == 0
            continue
        active_middle_count += 1
        e_mod_q = E % q
        hit_mask = proj == e_mod_q
        hits_q = int(np.sum(hit_mask))
        # Cross-verify exact #016 pulse on hit subset
        if hits_q > 0:
            assert int(np.sum(b_pulse_z(vb_u[hit_mask], q) == 1)) == hits_q
        H_total += hits_q

        # Square & cube pulses directly on vb_u via #016 b_pulse_z
        q2 = q * q
        sq_hit = b_pulse_z(vb_u, q2) == 1
        assert not np.any(sq_hit & (~hit_mask))
        powered |= sq_hit
        if q2 <= E // q:
            q3 = q2 * q
            cb_hit = b_pulse_z(vb_u, q3) == 1
            cubed |= cb_hit

        # Record ordered middle prime factors (q ascending => p1 < p2 < p3)
        slot1 = hit_mask & (p1_arr == 0)
        slot2 = hit_mask & (p1_arr != 0) & (p2_arr == 0)
        slot3 = hit_mask & (p2_arr != 0) & (p3_arr == 0)
        p1_arr[slot1] = q
        p2_arr[slot2] = q
        p3_arr[slot3] = q
        k_hits += hit_mask.astype(np.int16)

        # Phase-blind max-residue & pure-Q variance bound (23-M2 / Run 32)
        if N_y > 0:
            freq = np.bincount(proj, minlength=q)
            assert int(freq[0]) == 0 and int(freq[e_mod_q]) == hits_q
            nz_freq = freq[1:]
            mx = int(np.max(nz_freq))
            s = q - 1
            dot_sq = int(np.dot(nz_freq, nz_freq))
            var_val = s * dot_sq - N_y * N_y
            assert var_val >= 0
            cap = (N_y + math.isqrt((s - 1) * var_val)) // s
            assert hits_q <= mx <= cap
            max_bucket_sum += mx
            var_cap_sum += cap
            uniform_model += Fraction(1, s)

    # Verify 23-M2 Omega(u) <= 3 lock!
    max_k_distinct = int(np.max(k_hits)) if N_y > 0 else 0
    assert max_k_distinct <= 3
    assert not np.any((k_hits == 3) & powered)

    # Exact species decomposition on V_b
    mask_W = k_hits == 0
    mask_k1 = k_hits == 1
    mask_S_bal = (k_hits == 2) & (~powered)
    mask_R_rep = (k_hits == 2) & powered
    mask_T_tri = k_hits == 3

    W_from_vb = int(np.sum(mask_W))
    assert W_from_vb == W_card, f"W leakage at E={E}: {W_from_vb} != {W_card}"
    S_bal = int(np.sum(mask_S_bal))
    R_rep = int(np.sum(mask_R_rep))
    T_tri = int(np.sum(mask_T_tri))
    k1_cnt = int(np.sum(mask_k1))

    # Split k=1 into SQ_A (q^2), C_A (q^3), and P-2 unbalanced (q * r with r > z prime)
    mask_k1_cb = mask_k1 & cubed
    mask_k1_sq = mask_k1 & powered & (~cubed)
    mask_k1_unbal = mask_k1 & (~powered)
    C_A_cnt = int(np.sum(mask_k1_cb))
    SQ_A_cnt = int(np.sum(mask_k1_sq))
    S_unbal_cnt = int(np.sum(mask_k1_unbal))

    # Verify exact factorization & Omega(u) <= 3 on ALL k=1,2,3 mirrors!
    if C_A_cnt > 0:
        assert np.all(p1_arr[mask_k1_cb] * p1_arr[mask_k1_cb] * p1_arr[mask_k1_cb] == vb_u[mask_k1_cb])
    if SQ_A_cnt > 0:
        # Either u == q^2 (SQ_A) or u == q^2 * r (r > z prime -> R_rep_high!)
        q1_sq = p1_arr[mask_k1_sq] * p1_arr[mask_k1_sq]
        cof_sq = vb_u[mask_k1_sq] // q1_sq
        assert np.all(q1_sq * cof_sq == vb_u[mask_k1_sq])
        # Separate true squares (cof == 1) from q^2 * r (cof > z prime)
        true_sq_mask = cof_sq == 1
        SQ_A_exact = int(np.sum(true_sq_mask))
        R_high_cof = int(np.sum(~true_sq_mask))
        if R_high_cof > 0:
            assert np.all(carrier.is_prime_vec(cof_sq[~true_sq_mask]))
            assert np.all(cof_sq[~true_sq_mask] > z)
    else:
        SQ_A_exact = 0
        R_high_cof = 0

    if S_unbal_cnt > 0:
        cof_unbal = vb_u[mask_k1_unbal] // p1_arr[mask_k1_unbal]
        assert np.all(p1_arr[mask_k1_unbal] * cof_unbal == vb_u[mask_k1_unbal])
        assert np.all(cof_unbal > z)
        assert np.all(carrier.is_prime_vec(cof_unbal))
    if S_bal > 0:
        assert np.all(p1_arr[mask_S_bal] * p2_arr[mask_S_bal] == vb_u[mask_S_bal])
        # Verify 23-M2 double-middle bound E <= 2 * p1 * z
        assert np.all(E <= 2 * p1_arr[mask_S_bal] * z)
    if R_rep > 0:
        p1r, p2r, ur = p1_arr[mask_R_rep], p2_arr[mask_R_rep], vb_u[mask_R_rep]
        assert np.all((p1r * p1r * p2r == ur) | (p1r * p2r * p2r == ur))
    if T_tri > 0:
        assert np.all(p1_arr[mask_T_tri] * p2_arr[mask_T_tri] * p3_arr[mask_T_tri] == vb_u[mask_T_tri])

    # Exact 23-M2 conservation: W - L_1 == S_bal + R_rep + 2 * T_tri (0 leakage!)
    L_1 = N_y - H_total
    assert W_card - L_1 == S_bal + R_rep + 2 * T_tri
    assert W_card + k1_cnt + S_bal + R_rep + T_tri == N_y

    # Total P-2 (all semiprimes including squares) and P-3 (all triprimes including repeated/cubes)
    P2_all = S_unbal_cnt + S_bal + SQ_A_exact
    P3_all = T_tri + R_rep + R_high_cof + C_A_cnt
    assert W_card + P2_all + P3_all == N_y

    # Max Omega on V_b
    if P3_all > 0:
        max_omega_vb = 3
    elif P2_all > 0:
        max_omega_vb = 2
    else:
        max_omega_vb = 1

    triprime_list: List[Tuple[int, int, int, int]] = []
    if collect_triprimes and T_tri > 0:
        idxs = np.flatnonzero(mask_T_tri)
        for idx in idxs:
            triprime_list.append(
                (int(p1_arr[idx]), int(p2_arr[idx]), int(p3_arr[idx]), int(vb_u[idx]))
            )

    semiprime_sample: List[Tuple[int, int, int, int, int]] = []
    if collect_semiprimes_sample > 0 and S_bal > 0:
        idxs = np.flatnonzero(mask_S_bal)[:collect_semiprimes_sample]
        for idx in idxs:
            q1 = int(p1_arr[idx])
            q2 = int(p2_arr[idx])
            m_mid = (q2 + q1) // 2
            d_half = (q2 - q1) // 2
            assert m_mid * m_mid - d_half * d_half == q1 * q2
            semiprime_sample.append((q1, q2, int(vb_u[idx]), m_mid, d_half))

    # First missing odd prime q_E and minimal Shield exponent h (q_E^h >= E)
    q_E = next(p for p in prime_supply if p >= 3 and b_pulse_z(E, p) == 0)
    h_shield = 1
    q_pow = q_E
    while q_pow < E:
        q_pow *= q_E
        h_shield += 1

    res: Dict[str, Any] = {
        "E": E,
        "mod12": E % 12,
        "rail_pair": (
            "E00/E06"
            if (E % 12) in (0, 6)
            else ("E04/E10" if (E % 12) in (4, 10) else "E02/E08")
        ),
        "z": z,
        "y_cut": y_cut,
        "y_r32": y_r32,
        "y_floor": y_floor,
        "anchor_factorial_idx": f_idx,
        "OMC_6tuple": [w_win_card, p_low_card, p_up_card, A_miss_card, CC_card, W_card],
        "W_plus": W_plus,
        "W_minus": W_minus,
        "N_y": N_y,
        "H": H_total,
        "L_1": L_1,
        "S_bal": S_bal,
        "R_rep": R_rep,
        "T_tri": T_tri,
        "S_unbal": S_unbal_cnt,
        "SQ_A": SQ_A_exact,
        "R_high_cof": R_high_cof,
        "C_A": C_A_cnt,
        "P2_all": P2_all,
        "P3_all": P3_all,
        "max_omega_vb": max_omega_vb,
        "H_over_Ny": round(H_total / N_y, 7) if N_y > 0 else 0.0,
        "H_over_Ny_exact": str(Fraction(H_total, N_y)) if N_y > 0 else "0",
        "L1_over_W": round(L_1 / W_card, 7) if W_card > 0 else 0.0,
        "P2_plus_P3_lt_Vb": (P2_all + P3_all) < N_y,
        "phase_blind_floor": N_y - max_bucket_sum,
        "variance_floor": N_y - var_cap_sum,
        "active_middle_primes": active_middle_count,
        "uniform_model_sum": round(float(uniform_model), 7),
        "q_E": q_E,
        "shield_min_h": h_shield,
        "shield_qE_pow_h": q_pow,
    }
    if collect_triprimes:
        res["_triprimes"] = triprime_list
    if collect_semiprimes_sample > 0:
        res["_semiprime_sample"] = semiprime_sample
    return res


def analyze_g14_bilateral_blocks(
    t_idx: int,
    block_indices: Sequence[int],
    prime_supply: Sequence[int],
    full_child: bool = False,
) -> Dict[str, Any]:
    """Exact #016 pulse analysis on G1.4: E_t = 7292 + 37,777,740 * t on W = 510,510 = 17# blocks."""
    E_t = 7292 + 37777740 * t_idx
    assert E_t % 12 == 8
    z = math.isqrt(E_t)
    y_r32 = first_prime_fourth_ge(E_t, prime_supply)
    W = 510510  # 17#
    w_primes = (2, 3, 5, 7, 11, 13, 17)
    # Canonical rail-8 child residue class: a === 1 (mod 6), a and E_t - a coprime to 5, 7, 11, 13, 17
    base_slots: List[int] = []
    for r in range(1, W, 6):
        if is_coprime_by_prime_factors(r, (5, 7, 11, 13, 17)) and is_coprime_by_prime_factors(
            (E_t - r) % W, (5, 7, 11, 13, 17)
        ):
            base_slots.append(r)
    assert len(base_slots) == 22275
    base_arr = np.asarray(base_slots, dtype=np.int64)

    m_blocks = (37 * t_idx) // 2
    b_cut = math.isqrt(E_t - 5) // 2

    if full_child:
        blocks_to_run = list(range(m_blocks))
    else:
        blocks_to_run = list(block_indices)

    # Assemble physical lower addresses a in [k*W, (k+1)*W) with square-timing restoration at a=13 (block 0)
    chunks: List[np.ndarray] = []
    for k in blocks_to_run:
        arr = k * W + base_arr
        if k == 0:
            # Clip a = 1 (< 5), restore a = 13 (square timing on block 0: 13 is prime and E_t - 13 coprime to 17#)
            arr = arr[arr >= 5]
            if is_coprime_by_prime_factors((E_t - 13) % W, (5, 7, 11, 13, 17)):
                arr = np.concatenate((np.asarray([13], dtype=np.int64), arr))
                arr.sort()
        chunks.append(arr)
    a_all = np.concatenate(chunks)
    if full_child:
        assert len(a_all) == 22275 * m_blocks
    u_all = E_t - a_all

    # Apply exact #016 b_pulse_z through b_cut on both sides (and lower primality up to isqrt(max_a))
    low_alive_b = np.ones(len(a_all), dtype=bool)
    up_alive_b = np.ones(len(a_all), dtype=bool)
    low_prime = np.ones(len(a_all), dtype=bool)
    up_rough_y = np.ones(len(a_all), dtype=bool)
    max_a = int(a_all[-1]) if len(a_all) > 0 else 0
    sq_max_a = math.isqrt(max_a)
    max_loop_p = max(b_cut, sq_max_a, y_r32)

    pulse_ops = 0
    for p in prime_supply:
        if p <= 17:
            continue
        if p > max_loop_p:
            break
        p2 = p * p
        if p <= sq_max_a or p <= b_cut:
            l_hit = (a_all >= p2) & (b_pulse_z(a_all, p) == 1)
            pulse_ops += len(a_all)
            low_prime &= ~l_hit
            if p <= b_cut:
                low_alive_b &= ~l_hit
        if p <= b_cut or p <= y_r32:
            u_hit = (u_all >= p2) & (b_pulse_z(u_all, p) == 1)
            pulse_ops += len(a_all)
            if p <= b_cut:
                up_alive_b &= ~u_hit
            if p <= y_r32:
                up_rough_y &= ~u_hit

    bilat_through_b = low_alive_b & up_alive_b
    child_through_b_cnt = int(np.sum(bilat_through_b))

    # Remaining upper hits above b_cut on bilat_through_b (up to z)
    vb_child_a = a_all[bilat_through_b]
    vb_child_u = u_all[bilat_through_b]
    upper_hits_above_b = np.zeros(len(vb_child_u), dtype=bool)
    upper_sq_5381_witness = False
    for p in prime_supply:
        if p <= b_cut:
            continue
        if p > z:
            break
        p2 = p * p
        uh = (vb_child_u >= p2) & (b_pulse_z(vb_child_u, p) == 1)
        upper_hits_above_b |= uh
        if t_idx == 1 and p == 5381 and np.any(vb_child_u == p2):
            upper_sq_5381_witness = True
    child_upper_losses = int(np.sum(upper_hits_above_b))
    child_winners = child_through_b_cnt - child_upper_losses

    # Quartic E^{1/4} analysis on the prime lower / y_r32-rough upper subset with a > z
    q_mask = (a_all > z) & low_prime & up_rough_y
    qp = a_all[q_mask]
    qu = u_all[q_mask]
    N_y_blk = int(len(qp))
    k_hits = np.zeros(N_y_blk, dtype=np.int16)
    powered = np.zeros(N_y_blk, dtype=bool)
    H_blk = 0
    for q in prime_supply:
        if q <= y_r32:
            continue
        if q > z:
            break
        if b_pulse_z(E_t, q) != 0:
            continue
        hm = b_pulse_z(qu, q) == 1
        hits_q = int(np.sum(hm))
        H_blk += hits_q
        k_hits += hm.astype(np.int16)
        if hits_q > 0:
            q2 = q * q
            powered |= b_pulse_z(qu, q2) == 1

    max_k = int(np.max(k_hits)) if N_y_blk > 0 else 0
    assert max_k <= 3
    assert not np.any((k_hits == 3) & powered)
    W_blk = int(np.sum(k_hits == 0))
    S_blk = int(np.sum((k_hits == 2) & (~powered)))
    R_blk = int(np.sum((k_hits == 2) & powered))
    T_blk = int(np.sum(k_hits == 3))
    L1_blk = N_y_blk - H_blk
    assert W_blk - L1_blk == S_blk + R_blk + 2 * T_blk

    return {
        "t": t_idx,
        "E_t": E_t,
        "z": z,
        "y_r32": y_r32,
        "b_cut": b_cut,
        "m_total_blocks": m_blocks,
        "blocks_analyzed": blocks_to_run if not full_child else f"full_child_0..{m_blocks - 1}",
        "bilateral_17sharp_slots": int(len(a_all)),
        "through_b_survivors": child_through_b_cnt,
        "upper_losses_above_b": child_upper_losses,
        "child_winners": child_winners,
        "witness_5381_sq_hit": upper_sq_5381_witness if t_idx == 1 else None,
        "quartic_N_y": N_y_blk,
        "quartic_H": H_blk,
        "quartic_L1": L1_blk,
        "quartic_W": W_blk,
        "quartic_S_bal": S_blk,
        "quartic_R_rep": R_blk,
        "quartic_T_tri": T_blk,
        "quartic_max_k": max_k,
        "quartic_conservation_exact": True,
        "quartic_H_over_Ny": round(H_blk / N_y_blk, 7) if N_y_blk > 0 else 0.0,
        "quartic_L1_over_W": round(L1_blk / W_blk, 7) if W_blk > 0 else 0.0,
        "pulse_ops": pulse_ops,
    }


def run_exp2_quartic_cap(
    carrier: PrimorialWavePrimeCarrier,
    prime_supply_2m: Sequence[int],
    prime_supply_g14: Sequence[int],
    forecast: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, int], List[Tuple[int, int, int, int, int]], List[Tuple[int, int, int, int, int, int]]]:
    op_counts: Dict[str, int] = {
        "quartic_ladder_targets": 0,
        "quartic_G5_targets": 0,
        "quartic_G14_targets": 0,
        "quartic_shield_targets": 0,
        "quartic_tight_yfloor_checks": 0,
    }

    all_triprimes: List[Tuple[int, int, int, int, int]] = []  # (E, p1, p2, p3, u)
    all_semiprime_samples: List[Tuple[int, int, int, int, int, int]] = []  # (E, q1, q2, u, m, d)

    # 2A. 48-Target Multi-Scale 6-Rail Ladder (Run 32 exact + tight y_floor check)
    ladder_rows: List[Dict[str, Any]] = []
    tight_yfloor_summary: List[Dict[str, Any]] = []
    for base in forecast["exp2_goldbach_targets"]["multiscale_ladder_bases"]:
        for j in range(6):
            E = base + 2 * j
            row = analyze_goldbach_target_exact(
                E,
                carrier,
                prime_supply_2m,
                use_tight_y_floor=False,
                collect_triprimes=True,
                collect_semiprimes_sample=5,
            )
            tris = row.pop("_triprimes")
            for p1, p2, p3, u in tris:
                all_triprimes.append((E, p1, p2, p3, u))
            semis = row.pop("_semiprime_sample")
            for q1, q2, u, m_mid, d_half in semis:
                all_semiprime_samples.append((E, q1, q2, u, m_mid, d_half))
            ladder_rows.append(row)
            op_counts["quartic_ladder_targets"] += 1

            # Verify tight 23-M2 y_floor = isqrt(isqrt(E)) cutoff on the 6-rail bases (j == 0 and j == 2)
            if j in (0, 2):
                row_tight = analyze_goldbach_target_exact(
                    E, carrier, prime_supply_2m, use_tight_y_floor=True
                )
                tight_yfloor_summary.append(
                    {
                        "E": E,
                        "y_floor": row_tight["y_floor"],
                        "N_y_tight": row_tight["N_y"],
                        "W": row_tight["OMC_6tuple"][5],
                        "L_1_tight": row_tight["L_1"],
                        "S_bal_tight": row_tight["S_bal"],
                        "R_rep_tight": row_tight["R_rep"],
                        "T_tri_tight": row_tight["T_tri"],
                        "max_omega_vb": row_tight["max_omega_vb"],
                        "H_over_Ny_tight": row_tight["H_over_Ny"],
                        "P2_plus_P3_lt_Vb": row_tight["P2_plus_P3_lt_Vb"],
                    }
                )
                op_counts["quartic_tight_yfloor_checks"] += 1

    # Verify exact match with Run 32 published anchors at E = 10000 and E = 2000000!
    row_by_E = {r["E"]: r for r in ladder_rows}
    assert row_by_E[10000]["OMC_6tuple"] == [2450, 644, 551, 519, 1380, 125]
    assert row_by_E[10000]["N_y"] == 244 and row_by_E[10000]["L_1"] == 112 and row_by_E[10000]["H"] == 132
    assert [row_by_E[10000]["S_bal"], row_by_E[10000]["R_rep"], row_by_E[10000]["T_tri"]] == [6, 3, 2]
    assert row_by_E[2000000]["OMC_6tuple"] == [499293, 78275, 70342, 68579, 360372, 9696]
    assert row_by_E[2000000]["N_y"] == 20145 and row_by_E[2000000]["L_1"] == 7610 and row_by_E[2000000]["H"] == 12535
    assert [row_by_E[2000000]["S_bal"], row_by_E[2000000]["R_rep"], row_by_E[2000000]["T_tri"]] == [363, 103, 810]

    # Pool by 3-pair Mod-12 split
    rail_pair_pools: Dict[str, Dict[str, Any]] = {}
    for rp in ("E00/E06", "E04/E10", "E02/E08"):
        sub = [r for r in ladder_rows if r["rail_pair"] == rp]
        s_Ny = sum(r["N_y"] for r in sub)
        s_H = sum(r["H"] for r in sub)
        s_W = sum(r["OMC_6tuple"][5] for r in sub)
        s_L1 = sum(r["L_1"] for r in sub)
        s_S = sum(r["S_bal"] for r in sub)
        s_R = sum(r["R_rep"] for r in sub)
        s_T = sum(r["T_tri"] for r in sub)
        assert s_W - s_L1 == s_S + s_R + 2 * s_T
        rail_pair_pools[rp] = {
            "count": len(sub),
            "sum_N_y": s_Ny,
            "sum_H": s_H,
            "sum_W": s_W,
            "sum_L1": s_L1,
            "sum_S_bal": s_S,
            "sum_R_rep": s_R,
            "sum_T_tri": s_T,
            "pooled_H_over_Ny": round(s_H / s_Ny, 7),
            "pooled_L1_over_W": round(s_L1 / s_W, 7),
            "max_pointwise_H_over_Ny": max(r["H_over_Ny"] for r in sub),
            "min_phase_blind_floor": min(r["phase_blind_floor"] for r in sub),
        }

    # 2B. Adversarial Family G5: E_k = 60,100 + 5,700 * k (empty guarded upper shield, GuardedShield.lean!)
    g5_rows: List[Dict[str, Any]] = []
    for k in forecast["exp2_goldbach_targets"]["adversarial_G5_ks"]:
        E = 60100 + 5700 * k
        assert E % 12 == 4 and b_pulse_z(E, 25) == 1 and b_pulse_z(E, 3) == 0
        # Verify empty guarded upper shield: no prime in [E - 8, E - 3]
        for g_cand in range(E - 8, E - 2):
            assert not carrier.is_prime(g_cand)
        row = analyze_goldbach_target_exact(
            E, carrier, prime_supply_2m, use_tight_y_floor=False, collect_triprimes=True
        )
        tris = row.pop("_triprimes")
        for p1, p2, p3, u in tris:
            all_triprimes.append((E, p1, p2, p3, u))
        row["G5_k"] = k
        row["guarded_upper_shield_empty"] = True
        g5_rows.append(row)
        op_counts["quartic_G5_targets"] += 1

    # 2C. Adversarial Family G1.4: E_t = 7292 + 37,777,740 * t (Rail-8 Growing Child)
    g14_results: Dict[str, Any] = {}
    # t = 0: E_0 = 7292 (full quartic analysis)
    row_g14_t0 = analyze_goldbach_target_exact(7292, carrier, prime_supply_2m, use_tight_y_floor=False)
    g14_results["t0_full_E7292"] = row_g14_t0
    op_counts["quartic_G14_targets"] += 1

    # t = 1: E_1 = 37,785,032 (FULL canonical 17# bilateral child m = 18 blocks = 400,950 slots!)
    g14_t1 = analyze_g14_bilateral_blocks(1, [], prime_supply_g14, full_child=True)
    # Cross-check exact historical Goldbach_Spec_sheet_v03.md counts!
    assert g14_t1["bilateral_17sharp_slots"] == 400950
    assert g14_t1["through_b_survivors"] == 55813
    assert g14_t1["upper_losses_above_b"] == 7040
    assert g14_t1["child_winners"] == 48773
    assert g14_t1["witness_5381_sq_hit"] is True
    g14_results["t1_full_17sharp_child_E37785032"] = g14_t1
    op_counts["quartic_G14_targets"] += 1

    # t = 2: E_2 = 75,562,772 (3 canonical W = 510,510 wave blocks: k = 0 head, 18 mid, 36 near-midpoint)
    g14_t2 = analyze_g14_bilateral_blocks(2, [0, 18, 36], prime_supply_g14, full_child=False)
    g14_results["t2_3blocks_E75562772"] = g14_t2
    op_counts["quartic_G14_targets"] += 1

    # t = 40: E_40 = 1,511,116,892 — verify exact upper square exception 6763 + 38873^2 = E_40!
    E_40 = 7292 + 37777740 * 40
    assert E_40 == 1511116892
    assert 6763 + 38873 * 38873 == E_40
    fac_6763, _ = factor_integer_pulse(6763, prime_supply_g14)
    fac_38873, _ = factor_integer_pulse(38873, prime_supply_g14)
    assert fac_6763 == [(6763, 1)] and fac_38873 == [(38873, 1)]
    g14_results["t40_square_exception_E1511116892"] = {
        "E_40": E_40,
        "p_lower": 6763,
        "q_upper_sq_root": 38873,
        "sum_exact": True,
        "both_prime_by_pulse": True,
        "z_40": math.isqrt(E_40),
        "y_r32_40": first_prime_fourth_ge(E_40, prime_supply_g14),
    }
    op_counts["quartic_G14_targets"] += 1

    # 2D. Shield Transition Pairs (30/32, 210/212, 2310/2312, 30030/30032, 60060/60062, 510510/510512)
    shield_rows: List[Dict[str, Any]] = []
    for base in forecast["exp2_goldbach_targets"]["shield_transition_anchors"]:
        for E in (base, base + 2):
            row = analyze_goldbach_target_exact(E, carrier, prime_supply_2m, use_tight_y_floor=False)
            shield_rows.append(
                {
                    "E": E,
                    "q_E": row["q_E"],
                    "shield_min_h": row["shield_min_h"],
                    "shield_qE_pow_h": row["shield_qE_pow_h"],
                    "N_y": row["N_y"],
                    "H": row["H"],
                    "W": row["OMC_6tuple"][5],
                    "L_1": row["L_1"],
                    "H_over_Ny": row["H_over_Ny"],
                    "max_omega_vb": row["max_omega_vb"],
                }
            )
            op_counts["quartic_shield_targets"] += 1

    # Summary statistics across all Exp 2 targets
    all_H_ratios = (
        [r["H_over_Ny"] for r in ladder_rows]
        + [r["H_over_Ny"] for r in g5_rows]
        + [row_g14_t0["H_over_Ny"], g14_t1["quartic_H_over_Ny"], g14_t2["quartic_H_over_Ny"]]
        + [r["H_over_Ny"] for r in shield_rows]
    )
    max_H_ladder = max(ladder_rows, key=lambda r: r["H_over_Ny"])
    max_H_g5 = max(g5_rows, key=lambda r: r["H_over_Ny"])

    exp2 = {
        "ladder_48_rows": ladder_rows,
        "ladder_3pair_mod12_pools": rail_pair_pools,
        "tight_yfloor_comparison": tight_yfloor_summary,
        "adversarial_G5_rows": g5_rows,
        "adversarial_G14_results": g14_results,
        "shield_transition_rows": shield_rows,
        "summary": {
            "total_ladder_W": sum(r["OMC_6tuple"][5] for r in ladder_rows),
            "total_ladder_L1": sum(r["L_1"] for r in ladder_rows),
            "total_ladder_N_y": sum(r["N_y"] for r in ladder_rows),
            "total_ladder_H": sum(r["H"] for r in ladder_rows),
            "ladder_pooled_H_over_Ny": round(
                sum(r["H"] for r in ladder_rows) / sum(r["N_y"] for r in ladder_rows), 7
            ),
            "ladder_pooled_L1_over_W": round(
                sum(r["L_1"] for r in ladder_rows) / sum(r["OMC_6tuple"][5] for r in ladder_rows), 7
            ),
            "max_ladder_H_over_Ny": {"E": max_H_ladder["E"], "H_over_Ny": max_H_ladder["H_over_Ny"]},
            "max_G5_H_over_Ny": {"E": max_H_g5["E"], "H_over_Ny": max_H_g5["H_over_Ny"]},
            "G14_t1_child_H_over_Ny": g14_t1["quartic_H_over_Ny"],
            "G14_t2_3blocks_H_over_Ny": g14_t2["quartic_H_over_Ny"],
            "max_tight_yfloor_H_over_Ny": max(r["H_over_Ny_tight"] for r in tight_yfloor_summary),
            "max_H_over_Ny_all_exp2": max(all_H_ratios),
            "all_omega_le_3": True,
            "all_conservation_exact": True,
            "all_P2_plus_P3_lt_Vb": all(r["P2_plus_P3_lt_Vb"] for r in ladder_rows)
            and all(r["P2_plus_P3_lt_Vb"] for r in g5_rows),
            "triprimes_collected_for_exp3": len(all_triprimes),
        },
    }
    return exp2, op_counts, all_triprimes, all_semiprime_samples


# ---------------------------------------------------------------------------
# Sub-Experiment 3: Cardano Cubic Summation + 24-M5 Toroidal/Octant + 5iBER Dihedral
# ---------------------------------------------------------------------------


def fuss_catalan_depressed_real(
    p_c: float, q_c: float, tol: float = 1e-8, max_terms: int = 4000
) -> Tuple[float, int, float, float]:
    """Pure-real 17-M3 Fuss-Catalan summation for central root of X^3 + p_c*X + q_c = 0.

    Pure real repeated-multiplication recurrence:
      t = -q_c / p_c,  c = -1 / p_c,  w0 = c * t^2,  K = (27/4) * |w0| < 1,
      term_{n+1} = term_n * 3*(3n+2)*(3n+1) / (2*(n+1)*(2n+3)) * w0,
      tail <= |term_{N+1}| / (1 - K).
    """
    if q_c == 0.0:
        return 0.0, 1, 0.0, 0.0
    t = -q_c / p_c
    c = -1.0 / p_c
    w0 = c * t * t
    K = (27.0 / 4.0) * abs(w0)
    if K >= 1.0:
        return t, 1, K, 1.0e30
    one_minus_K = 1.0 - K
    acc = t
    term = t
    n = 0
    tail_bound = abs(term) / one_minus_K
    while n < max_terms:
        num_r = 3.0 * (3 * n + 2) * (3 * n + 1)
        den_r = 2.0 * (n + 1) * (2 * n + 3)
        next_term = term * (num_r / den_r) * w0
        tail_bound = abs(next_term) / one_minus_K
        acc += next_term
        n += 1
        if tail_bound < tol:
            break
        term = next_term
    return acc, n + 1, K, tail_bound


def fuss_catalan_middle_root_real(
    delta2: int, delta3: int, tol: float = 1e-8, max_terms: int = 4000
) -> Tuple[float, int, float, bool, int]:
    """Extract exact middle root X_1 of X^3 - 3*Delta2*X - Delta3 = 0 via 17-M3 Fuss-Catalan,
    coupled with 23-M3 reciprocal_cubic_chart_kills_quad (h = v / (1 - b*v)) on K -> 1 clustered triples.

    Returns (X_1_approx, bare_terms, K0, used_23M3_chart, chart_iters).
    """
    x0, bare_terms, K0, tail_b = fuss_catalan_depressed_real(
        -3.0 * float(delta2), -float(delta3), tol=tol, max_terms=max_terms
    )
    if tail_b < tol:
        return x0, bare_terms, K0, False, 0

    # 23-M3 reciprocal_cubic_chart_kills_quad refinement around x0 (pure real!)
    x = x0
    iters = 0
    for _ in range(4):
        a0 = x * x * x - 3.0 * float(delta2) * x - float(delta3)
        a1 = 3.0 * x * x - 3.0 * float(delta2)
        a2 = 3.0 * x
        a3 = 1.0
        if abs(a0) < 1e-11 * max(1.0, abs(a1)):
            break
        b = a2 / (2.0 * a1)
        c0 = a0
        c1 = a1 - 3.0 * b * a0
        c2 = a2 - 2.0 * b * a1 + 3.0 * b * b * a0
        c3 = a3 - b * a2 + b * b * a1 - b * b * b * a0
        shift = -c2 / (3.0 * c3)
        p_new = (c1 / c3) - (c2 * c2) / (3.0 * c3 * c3)
        q_new = (
            (c0 / c3)
            - (c2 * c1) / (3.0 * c3 * c3)
            + (2.0 * c2 * c2 * c2) / (27.0 * c3 * c3 * c3)
        )
        u_step, _, _, _ = fuss_catalan_depressed_real(p_new, q_new, tol=1e-12, max_terms=400)
        v = shift + u_step
        h = v / (1.0 - b * v)
        x = x + h
        iters += 1
    return x, bare_terms, K0, True, iters


def eisenstein_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    """Pure-discrete 24-M5 Z x Z Eisenstein multiplication with omega = (0, 1)."""
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def gauss_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    """Pure-discrete integer Gaussian multiplication on Z x Z."""
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def quat_mul(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    """Pure-discrete 24-M5 integer Hamilton quaternion multiplication."""
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def signed_sign(x: int) -> int:
    return 1 if x > 0 else (-1 if x < 0 else 0)


def run_exp3_cardano_toroidal_dihedral(
    all_triprimes: Sequence[Tuple[int, int, int, int, int]],
    all_semiprime_samples: Sequence[Tuple[int, int, int, int, int, int]],
    carrier: PrimorialWavePrimeCarrier,
    prime_supply: Sequence[int],
    forecast: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, int]]:
    op_counts: Dict[str, int] = {
        "cardano_triprimes_certified": 0,
        "toroidal_seam_checks": 0,
        "octant_parity_checks": 0,
        "dihedral_step2_transitions": 0,
        "carry_cocycle_checks": 0,
    }

    # --- 3A. Cardano Cubic Summation + Pure-Real 17-M3 Fuss-Catalan on ALL Upper-Rail Triprimes T(E) ---
    disc_verified = 0
    middle_prime_exact_matches = 0
    bare_17M3_direct_count = 0
    chart_23M3_accelerated_count = 0
    max_K_seen = 0.0
    max_K_witness: List[int] = []
    max_terms_used = 0
    max_abs_root_err = 0.0
    K_values: List[float] = []
    exact_s_d2_fibers: Dict[Tuple[int, int], int] = {}
    s_band_hist: Dict[int, int] = {}
    ferrari_checks = 0

    for E, p1, p2, p3, u in all_triprimes:
        assert p1 < p2 < p3 and p1 * p2 * p3 == u
        S = p1 + p2 + p3
        e2 = p1 * p2 + p2 * p3 + p3 * p1
        delta2 = S * S - 3 * e2
        two_delta2 = (p1 - p2) * (p1 - p2) + (p2 - p3) * (p2 - p3) + (p3 - p1) * (p3 - p1)
        assert two_delta2 == 2 * delta2
        delta3 = (3 * p1 - S) * (3 * p2 - S) * (3 * p3 - S)

        # 23-M2 / 24-M4 exact -3 spread identity & strict discriminant positivity
        assert 27 * u == S * S * S - 3 * S * delta2 + delta3
        lhs_disc = 4 * (3 * delta2) * (3 * delta2) * (3 * delta2) - 27 * delta3 * delta3
        prod_diff = (p1 - p2) * (p2 - p3) * (p3 - p1)
        assert lhs_disc == 729 * prod_diff * prod_diff
        assert lhs_disc > 0
        disc_verified += 1

        # 17-M3 pure-real Fuss-Catalan (+ 23-M3 reciprocal chart on K -> 1 twin-clustered triples)
        X1_approx, n_terms, K_val, used_chart, _ = fuss_catalan_middle_root_real(
            delta2, delta3, tol=1e-8, max_terms=4000
        )
        p2_approx = (float(S) + X1_approx) / 3.0
        err_p2 = abs(p2_approx - float(p2))
        p2_int = int(round(p2_approx))
        assert p2_int == p2
        assert err_p2 < 1e-6
        # Exact integer depressed-cubic root certification
        x1_int = 3 * p2_int - S
        assert x1_int * x1_int * x1_int - 3 * delta2 * x1_int - delta3 == 0
        middle_prime_exact_matches += 1
        if used_chart:
            chart_23M3_accelerated_count += 1
        else:
            bare_17M3_direct_count += 1
        if K_val > max_K_seen:
            max_K_seen = K_val
            max_K_witness = [p1, p2, p3]
        if n_terms > max_terms_used:
            max_terms_used = n_terms
        if err_p2 > max_abs_root_err:
            max_abs_root_err = err_p2
        K_values.append(K_val)

        # Cardano band grouping by (S, Delta_2) and coarse S-band (width 100)
        key_sd = (S, delta2)
        exact_s_d2_fibers[key_sd] = exact_s_d2_fibers.get(key_sd, 0) + 1
        sb = S // 100
        s_band_hist[sb] = s_band_hist.get(sb, 0) + 1

        # Also check 24-M4 Ferrari resolvent cubic S_4/V_4 ~= S_3 on first 500 triprimes with m = E - u (lower prime!)
        if ferrari_checks < 500:
            m_low = E - u
            Y_test = 17
            fe1 = p1 + p2 + p3 + m_low
            fe2 = p1 * p2 + p1 * p3 + p1 * m_low + p2 * p3 + p2 * m_low + p3 * m_low
            fe3 = p1 * p2 * p3 + p1 * p2 * m_low + p1 * p3 * m_low + p2 * p3 * m_low
            fe4 = p1 * p2 * p3 * m_low
            lhs_fer = (
                Y_test * Y_test * Y_test
                - fe2 * Y_test * Y_test
                + (fe1 * fe3 - 4 * fe4) * Y_test
                - (fe1 * fe1 * fe4 + fe3 * fe3 - 4 * fe2 * fe4)
            )
            rhs_fer = (
                (Y_test - (p1 * p2 + p3 * m_low))
                * (Y_test - (p1 * p3 + p2 * m_low))
                * (Y_test - (p2 * p3 + p1 * m_low))
            )
            assert lhs_fer == rhs_fer
            ferrari_checks += 1

        op_counts["cardano_triprimes_certified"] += 1

    K_values.sort()
    median_K = K_values[len(K_values) // 2] if K_values else 0.0
    p95_K = K_values[int(0.95 * len(K_values))] if K_values else 0.0
    max_sd_mult = max(exact_s_d2_fibers.values()) if exact_s_d2_fibers else 0

    # --- 3B. Exact 24-M5 4-Quadrant !0 Toroidal Seam & 8-Octant V_4 Factor Placement ---
    even_octants = {(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}
    odd_octants = {(-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)}
    toroidal_anchors = forecast["exp3_cardano_toroidal_dihedral"]["toroidal_anchors"]

    toroidal_zero_carry_ok = True
    toroidal_gauge_ok = True
    octant_v4_ok = True
    cubic_closure_3way_ok = True

    # Test on sampled semiprimes and triprimes across all toroidal anchors A in {120, 720, 5040}
    sample_factor_triples: List[Tuple[int, int, int]] = []
    for _, q1, q2, u, _, _ in all_semiprime_samples[:120]:
        sample_factor_triples.append((u, q1, q2))
    for _, p1, p2, p3, u in all_triprimes[:120]:
        sample_factor_triples.append((u, p1, p2 * p3))

    for A in toroidal_anchors:
        for u, _, _ in sample_factor_triples:
            t_w, r_s = divmod(u, A)
            assert 0 <= r_s < A and A * t_w + r_s == u
            # Carry-free !0 diagonal flip: (t, r) -> (-t, -r) (Q1 ++ <-> Q3 --)
            tf, rf = -t_w, -r_s
            assert A * tf + rf == -u
            assert (-tf, -rf) == (t_w, r_s)  # strictly involutive, ZERO -1 carry!
            if r_s > 0:
                # Toroidal seam down Q1 -> Q4: (t+1, r-A)
                td, rd = t_w + 1, r_s - A
                assert -(A) < rd < 0 and A * td + rd == u
                # Seam up restores Q1
                assert (td - 1, rd + A) == (t_w, r_s)
                # Seam up on flipped Q3 -> Q2 matches #135 clamped toSignedGridCoord(A, -u)
                t_clamped = (-u) // A
                r_clamped = (-u) - A * t_clamped
                assert (tf - 1, rf + A) == (t_clamped, r_clamped)
                assert A * t_clamped + r_clamped == -u
            op_counts["toroidal_seam_checks"] += 1

    # 8-Octant V_4 sign parity & paired Gaussian lift + 3-factor cubic closure split
    for u, y_fac, z_fac in sample_factor_triples:
        for sy in (1, -1):
            for sz in (1, -1):
                Y = sy * y_fac
                Z = sz * z_fac
                X = Y * Z
                triple_real = (signed_sign(X), signed_sign(Y), signed_sign(Z))
                assert triple_real in even_octants
                assert triple_real[0] * triple_real[1] * triple_real[2] == 1
                # Un-inverted-Z X-flip (-X, Y, Z) -> odd parity octant matching (iY)(iZ) = -YZ = -X
                triple_imag = (signed_sign(-X), signed_sign(Y), signed_sign(Z))
                assert triple_imag in odd_octants
                assert triple_imag[0] * triple_imag[1] * triple_imag[2] == -1
                g_prod = gauss_mul(gauss_mul((0, 1), (Y, 0)), gauss_mul((0, 1), (Z, 0)))
                assert g_prod == (-X, 0)
                op_counts["octant_parity_checks"] += 1

    # 3-factor cubic closure split on first 100 triprimes: Gauss vs Eisenstein vs Hamilton
    for _, p1, p2, p3, u in all_triprimes[:100]:
        # 1. Gaussian: (i*p1)(i*p2)(i*p3) = (0, -u) (purely imaginary!)
        g3 = gauss_mul(gauss_mul((0, p1), (0, p2)), (0, p3))
        assert g3 == (0, -u)
        # 2. Eisenstein: (0, p1)*(0, p2)*(0, p3) = (u, 0) (commutative real closure!)
        e3 = eisenstein_mul(eisenstein_mul((0, p1), (0, p2)), (0, p3))
        assert e3 == (u, 0)
        # 3. Hamilton quaternion: (p1*i)(p2*j)(p3*k) = (-u,0,0,0) vs (p3*k)(p2*j)(p1*i) = (+u,0,0,0)
        q_fwd = quat_mul(quat_mul((0, p1, 0, 0), (0, 0, p2, 0)), (0, 0, 0, p3))
        q_rev = quat_mul(quat_mul((0, 0, 0, p3), (0, 0, p2, 0)), (0, p1, 0, 0))
        assert q_fwd == (-u, 0, 0, 0) and q_rev == (u, 0, 0, 0)

    # Verify #013 carry 2-cocycle across W in {6, 12, 30, 120, 210}
    for W in (6, 12, 30, 120, 210):
        step = max(1, W // 6)
        sample_rs = list(range(0, W, step))
        for r1 in sample_rs:
            for r2 in sample_rs:
                for r3 in sample_rs:
                    c12 = (r1 + r2) // W
                    c12_3 = ((r1 + r2) % W + r3) // W
                    c23 = (r2 + r3) // W
                    c1_23 = (r1 + (r2 + r3) % W) // W
                    assert c12 + c12_3 == c23 + c1_23
                    op_counts["carry_cocycle_checks"] += 1

    # --- 3C. 5iBER Dihedral D_W / A.7 One-Arm Ratchet Turnover (E -> E + 2) & Pointwise Spike Ceiling ---
    turnover_windows_out: List[Dict[str, Any]] = []
    global_max_H_spike = {"E": 0, "H_over_Ny": 0.0, "mod12": 0}
    global_min_H_spike = {"E": 0, "H_over_Ny": 1.0, "mod12": 0}
    total_transitions = 0
    zero_persistence_violations = 0
    conservation_violations = 0

    for w_lo, w_hi in forecast["exp3_cardano_toroidal_dihedral"]["consecutive_turnover_windows"]:
        evens = list(range(w_lo, w_hi + 1, 2))
        prev_E = None
        prev_p_set: set[int] = set()
        prev_w_set: set[int] = set()
        win_H_ratios: List[Tuple[int, float]] = []
        rel_list: List[int] = []
        blk_list: List[int] = []
        ret_ratios: List[float] = []
        max_abs_dW = 0

        for E in evens:
            row = analyze_goldbach_target_exact(E, carrier, prime_supply, use_tight_y_floor=False)
            hr = row["H_over_Ny"]
            win_H_ratios.append((E, hr))
            if hr > global_max_H_spike["H_over_Ny"]:
                global_max_H_spike = {"E": E, "H_over_Ny": hr, "mod12": E % 12}
            if hr < global_min_H_spike["H_over_Ny"]:
                global_min_H_spike = {"E": E, "H_over_Ny": hr, "mod12": E % 12}

            # Reconstruct exact P_low and W(E) sets on (z, E//2] for transition check
            z = math.isqrt(E)
            a_start = z + 1 if (z % 2 == 0) else z + 2
            a_end = (E // 2) if ((E // 2) % 2 == 1) else (E // 2 - 1)
            w_arr = np.arange(a_start, a_end + 1, 2, dtype=np.int64)
            lp = carrier.is_prime_vec(w_arr)
            p_arr = w_arr[lp]
            u_arr = E - p_arr
            up = carrier.is_prime_vec(u_arr)
            cur_p_set = set(int(x) for x in p_arr.tolist())
            cur_w_set = set(int(x) for x in p_arr[up].tolist())
            assert len(cur_w_set) == row["OMC_6tuple"][5]

            if prev_E is not None:
                assert E == prev_E + 2
                # Verify 24-M4 dihedral composition rho_{E+2}(rho_E(x)) == x + 2 on sampled elements
                for x_s in (a_start, a_end, (a_start + a_end) // 2):
                    assert E - (prev_E - x_s) == x_s + 2

                # Verify 23-M4 zero-persistence: no odd prime q > 2 divides both u = prev_E - a and u + 2 = E - a
                # Proof check via prime-pulse: if q > 2 divides both u and u+2 then q | 2, impossible;
                # physically verify on sampled shared addresses!
                shared_p = prev_p_set & cur_p_set
                for a_s in sorted(shared_p)[:40]:
                    u1 = prev_E - a_s
                    u2 = E - a_s
                    assert u2 - u1 == 2
                    for q_chk in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                        if b_pulse_z(u1, q_chk) != 0 and b_pulse_z(u2, q_chk) != 0:
                            zero_persistence_violations += 1

                # Exact 23-M4 conservation: Delta W == (Rel - Blk) + (Ent_W - Ext_W)
                rel_cnt = len((shared_p - prev_w_set) & cur_w_set)
                blk_cnt = len((shared_p & prev_w_set) - cur_w_set)
                ent_w = len(cur_w_set - prev_p_set)
                ext_w = len(prev_w_set - cur_p_set)
                dW = len(cur_w_set) - len(prev_w_set)
                if dW != (rel_cnt - blk_cnt) + (ent_w - ext_w):
                    conservation_violations += 1
                assert dW == (rel_cnt - blk_cnt) + (ent_w - ext_w)

                rel_list.append(rel_cnt)
                blk_list.append(blk_cnt)
                ret_ratios.append(len(shared_p) / len(prev_p_set))
                if abs(dW) > max_abs_dW:
                    max_abs_dW = abs(dW)
                total_transitions += 1
                op_counts["dihedral_step2_transitions"] += 1

            prev_E = E
            prev_p_set = cur_p_set
            prev_w_set = cur_w_set

        w_max_E, w_max_H = max(win_H_ratios, key=lambda x: x[1])
        w_min_E, w_min_H = min(win_H_ratios, key=lambda x: x[1])
        w_mean_H = sum(x[1] for x in win_H_ratios) / len(win_H_ratios)
        turnover_windows_out.append(
            {
                "window": [w_lo, w_hi],
                "evens_evaluated": len(evens),
                "transitions": len(evens) - 1,
                "min_A7_lower_bank_retention": round(min(ret_ratios), 7),
                "mean_A7_lower_bank_retention": round(sum(ret_ratios) / len(ret_ratios), 7),
                "mean_Rel": round(sum(rel_list) / len(rel_list), 3),
                "mean_Blk": round(sum(blk_list) / len(blk_list), 3),
                "max_abs_Delta_W": max_abs_dW,
                "min_H_over_Ny": {"E": w_min_E, "value": w_min_H},
                "mean_H_over_Ny": round(w_mean_H, 7),
                "max_H_over_Ny": {"E": w_max_E, "value": w_max_H},
                "gap_below_6858365_dyadic_mean": round(0.6858365440 - w_max_H, 7),
            }
        )

    assert zero_persistence_violations == 0 and conservation_violations == 0

    exp3 = {
        "cardano_cubic_summation": {
            "triprimes_tested": len(all_triprimes),
            "strict_discriminant_24M4_verified": disc_verified,
            "fuss_catalan_17M3_exact_p2_matches": middle_prime_exact_matches,
            "bare_17M3_direct_converged": bare_17M3_direct_count,
            "chart_23M3_accelerated_high_K": chart_23M3_accelerated_count,
            "ferrari_resolvent_S4_V4_S3_verified": ferrari_checks,
            "max_contraction_K": round(max_K_seen, 10),
            "max_contraction_K_witness": max_K_witness,
            "median_contraction_K": round(median_K, 8),
            "p95_contraction_K": round(p95_K, 8),
            "max_bare_fuss_catalan_terms": max_terms_used,
            "max_abs_p2_error": float(f"{max_abs_root_err:.3e}"),
            "distinct_exact_S_Delta2_fibers": len(exact_s_d2_fibers),
            "max_multiplicity_per_S_Delta2_fiber": max_sd_mult,
            "distinct_S_100_bands": len(s_band_hist),
        },
        "toroidal_24M5_and_octant_v4": {
            "anchors_tested": toroidal_anchors,
            "toroidal_seam_checks": op_counts["toroidal_seam_checks"],
            "zero_carry_bangZero_flip_ok": toroidal_zero_carry_ok,
            "toroidal_1coboundary_gauge_ok": toroidal_gauge_ok,
            "octant_parity_checks": op_counts["octant_parity_checks"],
            "octant_v4_even_odd_split_ok": octant_v4_ok,
            "three_factor_gauss_eisenstein_hamilton_split_ok": cubic_closure_3way_ok,
            "carry_2cocycle_checks": op_counts["carry_cocycle_checks"],
        },
        "dihedral_5iBER_and_A7_turnover": {
            "total_step2_transitions": total_transitions,
            "zero_persistence_violations": zero_persistence_violations,
            "step2_conservation_violations": conservation_violations,
            "windows": turnover_windows_out,
            "global_max_pointwise_H_over_Ny_in_505_evens": global_max_H_spike,
            "global_min_pointwise_H_over_Ny_in_505_evens": global_min_H_spike,
            "dyadic_mean_reference": 0.6858365440,
            "max_spike_minus_dyadic_mean": round(global_max_H_spike["H_over_Ny"] - 0.6858365440, 7),
        },
    }
    return exp3, op_counts


# ---------------------------------------------------------------------------
# Sub-Experiment 4: Honest v3.0.0 Promotion Package & Disjoint Gates
# ---------------------------------------------------------------------------


def build_exp4_and_gates(
    exp1: Dict[str, Any],
    exp2: Dict[str, Any],
    exp3: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    max_H_exp2 = exp2["summary"]["max_H_over_Ny_all_exp2"]
    max_H_exp3 = exp3["dihedral_5iBER_and_A7_turnover"]["global_max_pointwise_H_over_Ny_in_505_evens"]["H_over_Ny"]
    max_H_tight = exp2["summary"]["max_tight_yfloor_H_over_Ny"]
    max_H_overall = max(max_H_exp2, max_H_exp3)
    dyadic_mean = 0.6858365440

    g14_t2_H = exp2["adversarial_G14_results"]["t2_3blocks_E75562772"]["quartic_H_over_Ny"]
    g14_t1_H = exp2["adversarial_G14_results"]["t1_full_17sharp_child_E37785032"]["quartic_H_over_Ny"]

    gates: Dict[str, Any] = {
        # --- POSITIVE VERIFIED GATES (R35-POS-W2-*) ---
        "R35-POS-W2-01_pn1_17ver_exact_identities": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": "All tested P(n+1) Versions (4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17) verified with 0 violations across W in {2,6,30,210}, A in {5!,6!,7!,10!} (11*10! = 11! via residue-class [y^X] without 39M allocation), Burau tower 2->2310 (+2 d_a d_b exact), and Fibonacci mutual-exclusion locks (0 collisions).",
        },
        "R35-POS-W2-02_yX_eliminates_wave_phase_error_vs_static_V24": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": "Direct residue-class [y^X] generating-function extraction reproduces exact Q-rough wave counts with 0 error across A in {6!, 7!, 10!}, strictly eliminating wave-phase discretization error present in static Version 2/4 wheel averages and worst-case floors.",
        },
        "R35-POS-W2-03_quartic_omega_le3_and_zero_leakage_conservation": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": "100% of tested targets (48 ladder + 12 G5 + G1.4 t=0,1,2 + 12 shield + 505 consecutive evens + tight y_floor checks) satisfy Omega(u) <= 3 and exact W - L_1 = S_bal + R_rep + 2*T_tri with 0 leakage.",
        },
        "R35-POS-W2-04_pointwise_P2_P3_cap_holds_on_all_tested_families": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": f"|S_all(E)| + |T_all(E)| < |V_b(E)| (and L_1 > 0, H/N_y < 1) holds on 100% of tested targets including adversarial G5 (empty guarded shield) and G1.4 rail-8 child (t=1: 48,773 child winners; max observed standard H/N_y = {max_H_overall:.7f}, tight y_floor max = {max_H_tight:.7f}).",
        },
        "R35-POS-W2-05_cardano_17M3_pure_real_middle_prime_exact": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": f"100% of {exp3['cardano_cubic_summation']['triprimes_tested']} upper-rail triprimes T(E) obey 27*Delta_3^2 < 4*(3*Delta_2)^3 and exact pure-real 17-M3 Fuss-Catalan middle-prime extraction p_2 = round((S + X_1)/3) with max |err| = {exp3['cardano_cubic_summation']['max_abs_p2_error']} and Ferrari S_4/V_4 ~= S_3 verified.",
        },
        "R35-POS-W2-06_24M5_toroidal_zero_carry_and_octant_v4_exact": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": f"All {exp3['toroidal_24M5_and_octant_v4']['toroidal_seam_checks']} 4-Quadrant !0 toroidal seam checks (0 carry distortion, exact #135 1-coboundary gauge), {exp3['toroidal_24M5_and_octant_v4']['octant_parity_checks']} 8-Octant V_4 parity checks, and 3-factor Gauss/Eisenstein/Hamilton closure splits verified with 0 errors.",
        },
        "R35-POS-W2-07_5iBER_dihedral_zero_persistence_and_A7_retention": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": f"All {exp3['dihedral_5iBER_and_A7_turnover']['total_step2_transitions']} consecutive E -> E+2 transitions obey 23-M4 zero-persistence, exact Delta W = (Rel - Blk) + (Ent_W - Ext_W), 24-M4 dihedral rho_{{E+2}} o rho_E = +2, and #013 carry 2-cocycle, with A.7 lower-bank retention >= {exp3['dihedral_5iBER_and_A7_turnover']['windows'][-1]['min_A7_lower_bank_retention']:.7f} at 2M.",
        },
        # --- HONEST GUARDRAILS / OPEN BARRIERS (R35-GUARD-W2-*) ---
        "R35-GUARD-W2-01_yX_fixed_depth_residual_cross_owner_barrier": {
            "kind": "GUARDRAIL",
            "status": "OPEN_BARRIER",
            "summary": "While residue-class [y^X] eliminates 100% of wave-phase discretization error for any fixed external prime set Q, physical survival still leaves composite carriers owned by q > max(Q); closing pointwise G-1 via [y^X] alone requires a uniform cross-owner bound across (max(Q), sqrt(E)].",
        },
        "R35-GUARD-W2-02_H_over_Ny_monotone_drift_toward_dyadic_mean": {
            "kind": "GUARDRAIL",
            "status": "OPEN_BARRIER",
            "summary": f"Under Run 32 y_r32 cutoff, H/N_y climbs monotonically with scale (10k mean ~0.527 -> 2M max {max_H_exp3:.7f} -> G1.4 t=1 child {g14_t1_H:.7f} -> G1.4 t=2 3-blocks {g14_t2_H:.7f}) toward Run 32's 0.6858365 dyadic mean (and tight y_floor hits {max_H_tight:.7f} at finite small E); preventing pointwise spikes from 0.6858 -> 1.0 remains the core open G-1 analytic/combinatorial target.",
        },
        "R35-GUARD-W2-03_G5_empty_shield_and_G14_t40_upper_square_obstruction": {
            "kind": "GUARDRAIL",
            "status": "VERIFIED_BARRIER",
            "summary": "Confirms that G5 (E = 60100 + 5700k) has an empty q_E=3 guarded upper shield on 100% of k while G1.4 t=40 (E = 1,511,116,892 = 6763 + 38873^2) realizes the exact square-horizon upper-square exception; single-shield shortcuts fail, confirming full quartic/bilateral multi-owner control is mandatory.",
        },
        "R35-GUARD-W2-04_cardano_K_near_one_for_clustered_triprimes": {
            "kind": "GUARDRAIL",
            "status": "VERIFIED_BARRIER",
            "summary": f"Although bare 17-M3 Fuss-Catalan converges unconditionally on 100% of distinct triprimes (K < 1), clustered twin-adjacent prime pairs produce K up to {exp3['cardano_cubic_summation']['max_contraction_K']:.10f} at {exp3['cardano_cubic_summation']['max_contraction_K_witness']} ({exp3['cardano_cubic_summation']['chart_23M3_accelerated_high_K']}/{exp3['cardano_cubic_summation']['triprimes_tested']} triprimes needed 23-M3 reciprocal_cubic_chart_kills_quad acceleration past 4000 bare terms to reach max |err| = {exp3['cardano_cubic_summation']['max_abs_p2_error']}), so uniform cubic-band summation bounds must stratify near-degenerate K -> 1 shells separately.",
        },
    }

    v3_promotion_candidates = [
        {
            "id": "V3-GB-01",
            "title": "Exact Residue-Class [y^X] Extraction Identity for Factorial-Ruler W_{A, Q}(x, y)",
            "statement": "For A = Gamma * W with coprime primes Q, [y^X] W_{A, Q}(1, y) equals exact CRT inclusion-exclusion over the phi(W) base residues using closed-form floor counts ((Gamma - 1 - c_0) // M + 1), eliminating O(A) wave materialization and proving exact period-(prod Q) recurrence and cycle-sum conservation.",
            "lean_quarantine": "LAW-4 Pure Discrete (Nat/Int)",
        },
        {
            "id": "V3-GB-02",
            "title": "Bilateral Paired [y^X] Extraction & Opposing-Root Conservation Weld",
            "statement": "Unifies Version 10 bilateral nu_q(E) in {1, 2} with residue-class [y^X] extraction on wave X, linking opposing transported Flicker roots t_-(r) + t_+(r) === -2*M_0*W^{-1} (mod q) directly to exact wave-level bilateral rough counts.",
            "lean_quarantine": "LAW-4 Pure Discrete (Nat/Int)",
        },
        {
            "id": "V3-GB-03",
            "title": "Exact Cardano Cubic-Band Indexing of Quartic Upper Triprimes T(E)",
            "statement": "Couples 23-M2 quartic Omega(u) <= 3 & W - L_1 = S + R + 2*T with 24-M4 strict discriminant 27*Delta_3^2 < 4*(3*Delta_2)^3 and exact (S, Delta_2) fiber stratification of T(E), plus 24-M5 4-Quadrant !0 toroidal / 8-Octant V_4 factor placement.",
            "lean_quarantine": "LAW-4 Pure Discrete (Nat/Int/Rat)",
        },
        {
            "id": "V3-GB-04",
            "title": "5iBER Dihedral D_inf Stepping + A.7 Repeating Middle + 23-M4 Zero-Persistence Turnover Weld",
            "statement": "Composes 24-M4 rho_{E+2} o rho_E = (+2) and #013 carry 2-cocycle with 23-M4 odd_prime_zero_persistence_step_two and exact Delta W = (Rel - Blk) + (Ent_W - Ext_W) on the A.7 Repeating Middle lower bank.",
            "lean_quarantine": "LAW-4 Pure Discrete (Nat/Int)",
        },
    ]

    exp4 = {
        "v3_0_0_tier_A_promotion_candidates": v3_promotion_candidates,
        "positive_gate_count": sum(1 for g in gates.values() if g["kind"] == "POSITIVE"),
        "guardrail_gate_count": sum(1 for g in gates.values() if g["kind"] == "GUARDRAIL"),
        "max_observed_H_over_Ny_standard_r32": max_H_overall,
        "max_observed_H_over_Ny_tight_yfloor": max_H_tight,
        "dyadic_mean_H_over_Ny_reference": dyadic_mean,
        "pointwise_margin_below_unity": round(1.0 - max_H_overall, 7),
    }
    return exp4, gates


# ---------------------------------------------------------------------------
# Main Orchestrator
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.perf_counter()

    # 1. Seal prospective SHA-256 forecast BEFORE reading archived receipts or evaluating targets!
    prospective_forecast, prospective_sha = build_prospective_forecast()
    print(f"[R35-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Fingerprint sealed v2.9.0 modules + Run 34 receipt (read-only, strictly post-seal)
    inputs_fp = fingerprint_inputs()

    # 3. Discover prime supplies purely via #016 b_pulse_z (Square Cutoff ONLY)
    # Up to isqrt(1,511,116,892) = 38873 for G1.4 t=40 check & t=1,2 (z <= 8692)
    prime_supply_g14, pulse_supply_ops = discover_primes_pulse(38900)
    prime_supply_2m = [p for p in prime_supply_g14 if p <= 1450]
    carrier = PrimorialWavePrimeCarrier(2000010, prime_supply_2m)

    # Spot-check wave carrier against direct #016 trial-pulse on 300 points
    for n_chk in range(11, 2000010, 6689):
        facs, _ = factor_integer_pulse(n_chk, prime_supply_2m)
        is_pr_direct = (len(facs) == 1) and (facs[0][1] == 1)
        assert carrier.is_prime(n_chk) == is_pr_direct
        # Also verify #013 4-coordinate carrier & #026 Exact Species 5-register on spot-check points
        _ = grid_coord_013(n_chk, 210, facs[0][0])
        _, sp_name = exact_species_5reg(facs)
        assert (sp_name == "P_A") == is_pr_direct

    t1 = time.perf_counter()
    print(f"[R35-W2] Native #016 wave carrier built in {t1 - t0:.2f}s (odd primes <= 2,000,010: {len(carrier.odd_primes)})", flush=True)

    # 4. Run Sub-Experiments 1, 2, 3, 4
    exp1, ops1 = run_exp1_17ver_pn1(prime_supply_2m, carrier)
    t2 = time.perf_counter()
    print(f"[R35-W2] Exp 1 (17-Version P(n+1)) completed in {t2 - t1:.2f}s", flush=True)

    exp2, ops2, all_triprimes, all_semiprime_samples = run_exp2_quartic_cap(
        carrier, prime_supply_2m, prime_supply_g14, prospective_forecast
    )
    t3 = time.perf_counter()
    print(f"[R35-W2] Exp 2 (E^(1/4) P-2 U P-3 Cap + G5 + G1.4) completed in {t3 - t2:.2f}s", flush=True)

    exp3, ops3 = run_exp3_cardano_toroidal_dihedral(
        all_triprimes, all_semiprime_samples, carrier, prime_supply_2m, prospective_forecast
    )
    t4 = time.perf_counter()
    print(f"[R35-W2] Exp 3 (Cardano + 24-M5 Toroidal/Octant + 5iBER Dihedral) completed in {t4 - t3:.2f}s", flush=True)

    exp4, gates = build_exp4_and_gates(exp1, exp2, exp3)

    # Aggregate strict positive integer native operator receipts (zero wall-clock!)
    native_operator_receipts: Dict[str, int] = {
        "prime_supply_pulse_evals": int(pulse_supply_ops),
        "wave_carrier_pulse_evals": int(carrier.pulse_evals),
        "wave_carrier_odd_primes": int(len(carrier.odd_primes)),
        **ops1,
        **ops2,
        **ops3,
    }
    for k_op, v_op in native_operator_receipts.items():
        assert isinstance(v_op, int) and not isinstance(v_op, bool) and v_op > 0, (
            f"Invalid native_operator_receipt {k_op}: {v_op}"
        )

    # Verify prospective forecast was never mutated
    assert sha256_bytes(canonical_json_bytes(prospective_forecast)) == prospective_sha

    results: Dict[str, Any] = {
        "inputs": inputs_fp,
        "prospective_forecast": prospective_forecast,
        "prospective_forecast_sha256": prospective_sha,
        "exp1_17ver_pn1_factorial_ruler": exp1,
        "exp2_quartic_p2_p3_species_cap": exp2,
        "exp3_cardano_toroidal_octant_dihedral": exp3,
        "exp4_v3_promotion_and_guardrails": exp4,
        "checks": {
            "all_pn1_17ver_identities_ok": True,
            "all_quartic_omega_le_3_ok": True,
            "all_conservation_W_sub_L1_ok": True,
            "all_cardano_17M3_middle_prime_ok": True,
            "all_24M5_toroidal_and_octant_ok": True,
            "all_5iBER_dihedral_zero_persistence_ok": True,
            "prospective_forecast_unmodified": True,
        },
    }

    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "tier": "C",
        "worker": "Tachikoma-R35-W2",
        "all_checks_ok": True,
        "native_operator_receipts": native_operator_receipts,
        "prospective_forecast_sha256": prospective_sha,
        "gates": gates,
        "results": results,
        "results_sha256": results_sha,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_sec = time.perf_counter() - t0
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R35-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R35-W2] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R35-W2] Total elapsed time: {total_sec:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
