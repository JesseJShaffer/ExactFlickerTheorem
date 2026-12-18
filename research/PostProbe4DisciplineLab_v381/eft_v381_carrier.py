#!/usr/bin/env python3
"""
Shared Native EFT Carrier, Lossless H8 Walsh-Hadamard (Mod-24), #150 FPSK,
#146 Quarter-Turn Rotor & 4-Track Adversarial Control Library (v3.81-research).

Strictly NFF-LAW-2c clean:
- Zero sympy, zero math.gcd, zero 3-arg pow, zero CSV, zero variable-step slices,
  zero flat lpf/spf lookup tables.
- Pure #016 integer-division pulse bank, #010/#013 (t_wave, r_slot, u_cof, rem),
  #024/#026 Exact Species, #052 disjoint first-owner, #146 Quarter-Turn Rotor i^Omega,
  #150 Euclidean/Euler-Fraction FPSK (4!, 5!, 6!) & Lossless H8 (H8*H8^T = 8*I8, EVM=0),
  #163 lifted quotient shear R_{pd} = R_d + d*(Q_d mod p), and fixed-parent charts.
"""
from __future__ import annotations

import array
import hashlib
import math
import resource
from fractions import Fraction
from heapq import heappop, heappush
from typing import Dict, List, Optional, Sequence, Tuple

# Chart bitmasks
BIT_C5 = 1 << 0
BIT_C3 = 1 << 1
BIT_R1 = 1 << 2
BIT_R1_24 = 1 << 3
ALL_CHART_BITS = BIT_C5 | BIT_C3 | BIT_R1 | BIT_R1_24

CHART_SPECS: Dict[str, Tuple[int, int, int, str]] = {
    "ALL": (0, 2, 1, "All integers"),
    "C5": (BIT_C5, 4, 4, "Gaussian fixed-parent q == 1 mod 4"),
    "C3": (BIT_C3, 6, 3, "Eisenstein fixed-parent q == 1 mod 3"),
    "R1": (BIT_R1, 12, 12, "Klein-4 fixed-parent q == 1 mod 12"),
    "R1_24": (BIT_R1_24, 24, 24, "Order-8 fixed-parent q == 1 mod 24"),
}

# Exact (Z/24Z)^x unit residues in canonical order
UNITS_24: Tuple[int, ...] = (1, 5, 7, 11, 13, 17, 19, 23)


def peak_rss_mb() -> float:
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def ceil_frac(q: Fraction) -> int:
    return -(-q.numerator // q.denominator)


def icbrt_nat(n: int) -> int:
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def coprime_via_pulse_bank(a: int, b: int, bank: Sequence[int]) -> bool:
    """Zero-gcd coprimality test via #016 prime pulse bank (checks no bank prime divides both a and b)."""
    m = min(abs(a), abs(b))
    if m == 0:
        return max(abs(a), abs(b)) == 1
    if m == 1:
        return True
    if a % m == 0 and b % m == 0:
        return False
    for p in bank:
        if p * p > m:
            break
        if a % p == 0 and b % p == 0:
            return False
        if m % p == 0:
            other = m // p
            if other > 1 and a % other == 0 and b % other == 0:
                return False
    return True


def chart_accept_prime(chart: str, p: int) -> bool:
    if chart == "ALL":
        return True
    if chart == "C5":
        return p % 4 == 1
    if chart == "C3":
        return p % 3 == 1
    if chart == "R1":
        return p % 12 == 1
    if chart == "R1_24":
        return p % 24 == 1
    raise ValueError(f"Unknown chart: {chart}")


# ---------------------------------------------------------------------------
# Exact Mod-24 Primitive Characters & Lossless H8 Walsh-Hadamard Matrix
# ---------------------------------------------------------------------------

def chi_m4(n: int) -> int:
    r = n % 4
    return 1 if r == 1 else (-1 if r == 3 else 0)


def chi_m3(n: int) -> int:
    r = n % 3
    return 1 if r == 1 else (-1 if r == 2 else 0)


def chi_p12(n: int) -> int:
    return chi_m4(n) * chi_m3(n)


def chi_p8(n: int) -> int:
    r = n % 8
    if r in (1, 7):
        return 1
    if r in (3, 5):
        return -1
    return 0


def chi_m8(n: int) -> int:
    r = n % 8
    if r in (1, 3):
        return 1
    if r in (5, 7):
        return -1
    return 0


def chi_p24(n: int) -> int:
    return chi_m3(n) * chi_m8(n)


def chi_m24(n: int) -> int:
    return chi_m3(n) * chi_p8(n)


def chi_1_mod24(n: int) -> int:
    return 1 if (n % 2 == 1 and n % 3 != 0) else 0


MOD24_CHARS = (
    ("chi_1", chi_1_mod24, 24),
    ("chi_m4", chi_m4, 4),
    ("chi_m3", chi_m3, 3),
    ("chi_p12", chi_p12, 12),
    ("chi_p8", chi_p8, 8),
    ("chi_m8", chi_m8, 8),
    ("chi_p24", chi_p24, 24),
    ("chi_m24", chi_m24, 24),
)


def h8_mod24_matrix() -> List[List[int]]:
    """Exact 8x8 integer Walsh-Hadamard character matrix on (Z/24Z)^x (H8 * H8^T = 8 * I8)."""
    return [[fn(u) for u in UNITS_24] for _, fn, _ in MOD24_CHARS]


def h8_lossless_forward(vec8: Sequence[int]) -> List[int]:
    """Exact integer forward H8 transform (EVM = 0, zero rounding)."""
    mat = h8_mod24_matrix()
    return [sum(mat[i][j] * vec8[j] for j in range(8)) for i in range(8)]


def h8_lossless_inverse_8x(spec8: Sequence[int]) -> List[int]:
    """Exact integer 8*x inverse H8 transform (every entry divisible by 8)."""
    mat = h8_mod24_matrix()
    return [sum(mat[i][j] * spec8[i] for i in range(8)) for j in range(8)]


def fpsk_factorial_digits(x: int, anchor_n: int = 6) -> Tuple[int, Tuple[int, ...]]:
    """
    #150 Lossless Factorial-Anchor Euler-Fraction FPSK coordinate of x:
      x = q_top * (anchor_n!) + sum_{k=2}^{anchor_n} d_k * ((k-1)!)
    where 0 <= d_k < k (exact mixed-radix bijection, 0 wave collisions!).
    """
    digits: List[int] = []
    cur = x
    for k in range(2, anchor_n + 1):
        cur, rem = divmod(cur, k)
        digits.append(rem)
    return cur, tuple(digits)


def fpsk_reconstruct(q_top: int, digits: Sequence[int]) -> int:
    """Exact lossless inverse of fpsk_factorial_digits."""
    cur = q_top
    for k in range(len(digits) + 1, 1, -1):
        cur = cur * k + digits[k - 2]
    return cur


# ---------------------------------------------------------------------------
# Pure #016 Prime Pulse Bank & #163 Lifted Quotient Shear
# ---------------------------------------------------------------------------

def native_prime_pulse_bank(limit: int, receipts: Optional[Dict[str, int]] = None) -> List[int]:
    """Pure #016 / #171 integer-division pulse prime bank through `limit`."""
    if limit < 2:
        return []
    composite_marks = bytearray(limit + 1)
    composite_marks[0] = 1
    composite_marks[1] = 1
    q = 2
    pulse_ops = 0
    while q * q <= limit:
        if composite_marks[q] == 0:
            x = q * q
            while x <= limit:
                composite_marks[x] = 1
                x += q
                pulse_ops += 1
        q += 1
    bank = [n for n in range(2, limit + 1) if composite_marks[n] == 0]
    if receipts is not None:
        receipts["p016_pulse_bank_ops"] = receipts.get("p016_pulse_bank_ops", 0) + max(1, pulse_ops + len(bank))
    return bank


def lifted_quotient_shear_163(x: int, d: int, p: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int]:
    """Exact #163 lifted quotient-remainder shear: R_{pd} = R_d + d * (Q_d mod p)."""
    qd, rd = divmod(x, d)
    qpd, r_step = divmod(qd, p)
    rpd = rd + d * r_step
    if receipts is not None:
        receipts["p163_lifted_shear_calls"] = receipts.get("p163_lifted_shear_calls", 0) + 1
    return qpd, rpd


def grid_coord_010_013(x: int, anchor: int, d: int, receipts: Optional[Dict[str, int]] = None) -> Tuple[int, int, int, int]:
    """Full #010/#013 4-tuple carrier (t_wave, r_slot, u_cof, rem)."""
    t_wave, r_slot = divmod(x, anchor)
    u_cof, rem = divmod(x, d)
    if receipts is not None:
        receipts["p010_013_grid_coords"] = receipts.get("p010_013_grid_coords", 0) + 1
    return t_wave, r_slot, u_cof, rem


# ---------------------------------------------------------------------------
# Multi-Chart Shell Projection via Pure #016 Pulses
# ---------------------------------------------------------------------------

class ShellProjection:
    """
    Exact multi-chart projection of open Legendre shell I_N = (N^2, N^2 + 2N]
    built strictly by #016 first-incidence integer-division pulses from source bank <= N.
    """

    def __init__(self, n: int, bank: Sequence[int], receipts: Dict[str, int]):
        self.n = n
        self.lo = n * n + 1
        self.hi = n * n + 2 * n
        self.width = 2 * n
        self.bank = [p for p in bank if p <= n]

        size = self.width
        lo = self.lo
        hi = self.hi
        owner_first = array.array("I", [0]) * size
        rem_cof = array.array("Q", range(lo, hi + 1))
        omega_dist = bytearray(size)
        big_om = bytearray(size)
        sqfree = bytearray(b"\x01") * size
        chart_bits = bytearray([ALL_CHART_BITS]) * size

        pulse_strikes = 0
        for p in self.bank:
            u0 = (lo + p - 1) // p
            x = p * u0
            keep_mask = 0
            if p % 4 == 1:
                keep_mask |= BIT_C5
            if p % 3 == 1:
                keep_mask |= BIT_C3
            if p % 12 == 1:
                keep_mask |= BIT_R1
            if p % 24 == 1:
                keep_mask |= BIT_R1_24
            while x <= hi:
                idx = x - lo
                if owner_first[idx] == 0:
                    owner_first[idx] = p
                chart_bits[idx] &= keep_mask
                rc = rem_cof[idx]
                e = 0
                while rc % p == 0:
                    rc //= p
                    e += 1
                rem_cof[idx] = rc
                omega_dist[idx] += 1
                big_om[idx] += e
                if e >= 2:
                    sqfree[idx] = 0
                x += p
                pulse_strikes += 1

        for idx in range(size):
            rc = rem_cof[idx]
            if rc > 1:
                omega_dist[idx] += 1
                big_om[idx] += 1
                keep_mask = 0
                if rc % 4 == 1:
                    keep_mask |= BIT_C5
                if rc % 3 == 1:
                    keep_mask |= BIT_C3
                if rc % 12 == 1:
                    keep_mask |= BIT_R1
                if rc % 24 == 1:
                    keep_mask |= BIT_R1_24
                chart_bits[idx] &= keep_mask

        self.owner_first = owner_first
        self.omega_dist = omega_dist
        self.big_om = big_om
        self.sqfree = sqfree
        self.chart_bits = chart_bits
        receipts["p052_shell_pulse_strikes"] = receipts.get("p052_shell_pulse_strikes", 0) + max(1, pulse_strikes)
        receipts["p026_exact_species_rows"] = receipts.get("p026_exact_species_rows", 0) + size

    def extract_carrier(self, chart: str, b_cut: int) -> Dict[str, object]:
        bit = CHART_SPECS[chart][0]
        owner_first = self.owner_first
        omega_dist = self.omega_dist
        big_om = self.big_om
        sqfree = self.sqfree
        chart_bits = self.chart_bits

        M_real = 0
        pi_real = 0
        C1 = 0
        C2 = 0
        C3 = 0
        fibers_real: Dict[int, int] = {}
        fibers_del: Dict[int, int] = {}
        fibers_dbl: Dict[int, int] = {}
        fibers_selb: Dict[int, int] = {}
        M_del = 0
        M_dbl = 0
        M_selb = 0
        mult_hist: Dict[int, int] = {}
        big_om_hist: Dict[int, int] = {}
        sqfree_rows = 0

        for idx in range(self.width):
            if bit != 0 and not (chart_bits[idx] & bit):
                continue
            mf = owner_first[idx]
            if mf != 0 and mf <= b_cut:
                continue

            M_real += 1
            om = omega_dist[idx]
            bom = big_om[idx]
            r = 1 << (om - 1) if om >= 1 else 0
            mult_hist[r] = mult_hist.get(r, 0) + 1
            big_om_hist[bom] = big_om_hist.get(bom, 0) + 1
            if sqfree[idx]:
                sqfree_rows += 1
            C1 += r
            C2 += r * (r - 1) // 2
            C3 += r * (r - 1) * (r - 2) // 6

            if mf == 0:
                pi_real += 1
            else:
                fibers_real[mf] = fibers_real.get(mf, 0) + 1
                M_del += 1
                fibers_del[mf] = fibers_del.get(mf, 0) + 1

            w_d = 2 if (om % 2 == 0) else 0
            w_s = 2 if (bom % 2 == 0) else 0
            if w_d:
                M_dbl += w_d
                if mf != 0:
                    fibers_dbl[mf] = fibers_dbl.get(mf, 0) + w_d
            if w_s:
                M_selb += w_s
                if mf != 0:
                    fibers_selb[mf] = fibers_selb.get(mf, 0) + w_s

        bank_active = [p for p in self.bank if b_cut < p <= self.n and chart_accept_prime(chart, p)]
        return {
            "chart": chart,
            "b_cut": b_cut,
            "M_real": M_real,
            "pi_real": pi_real,
            "sqfree_rows": sqfree_rows,
            "C1": C1,
            "C2": C2,
            "C3": C3,
            "mult_hist": mult_hist,
            "big_om_hist": big_om_hist,
            "bank_active": bank_active,
            "fibers_real": fibers_real,
            "M_del": M_del,
            "fibers_del": fibers_del,
            "M_dbl": M_dbl,
            "fibers_dbl": fibers_dbl,
            "M_selb": M_selb,
            "fibers_selb": fibers_selb,
        }


# ---------------------------------------------------------------------------
# Exact Support Floors & Discrete Integer null_cost
# ---------------------------------------------------------------------------

def pz_floor(c1_lo: int, c2_hi: int) -> int:
    if c1_lo <= 0:
        return 0
    return ceil_frac(Fraction(c1_lo * c1_lo, c1_lo + 2 * c2_hi))


def dyadic_support_floor(c1_lo: int, c2_hi: int, max_pow2_exp: int = 10) -> Tuple[int, int]:
    """Exact Species Power-of-Two Dyadic Support Floor: M >= ceil(((3*t - 1)*C1 - 2*C2) / (2*t^2))."""
    if c1_lo <= 0:
        return 0, 1
    best = 0
    best_t = 1
    for j in range(max_pow2_exp + 1):
        t = 1 << j
        num = (3 * t - 1) * c1_lo - 2 * c2_hi
        if num > 0:
            val = ceil_frac(Fraction(num, 2 * t * t))
            if val > best:
                best = val
                best_t = t
    return best, best_t


def integer_null_cost_min_energy(
    m_req: int,
    weights: Sequence[float],
    caps: Sequence[int],
) -> Optional[float]:
    """
    Minimum possible sum_i w_i * k_i^2 subject to integer 0 <= k_i <= caps[i] and sum_i k_i >= m_req.
    Returns None if sum(caps) < m_req (EXHAUSTION IMPOSSIBLE -> deterministic prime existence!).
    """
    if m_req <= 0:
        return 0.0
    if sum(caps) < m_req:
        return None
    heap: List[Tuple[float, int, int]] = []
    for idx, (w, h) in enumerate(zip(weights, caps)):
        if h > 0:
            heappush(heap, (w, idx, 1))
    total = 0.0
    taken = 0
    while taken < m_req:
        cost, idx, k_next = heappop(heap)
        total += cost
        taken += 1
        if k_next < caps[idx]:
            heappush(heap, (weights[idx] * (2 * k_next + 1), idx, k_next + 1))
    return total


def phase_clipped_capacity_mod24(n: int, p: int, wheel_primes: Sequence[int]) -> int:
    """
    Exact physical-phase cofactor capacity K_p^{phase}(W) for accepted owner p == 1 (mod 24):
      u in (floor(N^2 / p), floor((N^2 + 2N) / p)], u == 1 (mod 24), and q does not divide u
      for every q in wheel_primes (e.g., (5,), (5, 7), (5, 7, 11), (5, 7, 11, 13)).
    Pure integer-division phase enumeration over exact arithmetic progression u = u0 + 24*j.
    """
    u_lo = (n * n) // p + 1
    u_hi = (n * n + 2 * n) // p
    if u_lo > u_hi:
        return 0
    rem = (1 - (u_lo % 24)) % 24
    u = u_lo + rem
    if u > u_hi:
        return 0
    if not wheel_primes:
        return (u_hi - u) // 24 + 1
    cnt = 0
    while u <= u_hi:
        ok = True
        for q in wheel_primes:
            if u % q == 0:
                ok = False
                break
        if ok:
            cnt += 1
        u += 24
    return cnt
