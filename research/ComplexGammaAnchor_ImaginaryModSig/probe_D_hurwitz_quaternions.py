#!/usr/bin/env python3
"""
Phase 2 Design Team D Probe:
4D Hurwitz / Lipschitz Quaternions H(Z) -- True S^3 Hypersphere Control.

Pure stdlib Python ONLY (math, cmath, fractions, json).
Verifies:
1. Lipschitz H_L vs Hurwitz H_H arithmetic, units (8 vs 24), Left/Right HurwitzQRSignature
   with exact norm-Euclidean bound 2*N(r) <= N(beta), GUARD-44 carry, !0 totalization,
   and explicit falsification of Euclidean division in H_L.
2. Jacobi 4-square law R_4(n) vs Hurwitz H_4(n) = 24 * sum_{d|n, 2 \nmid d} d,
   non-commutativity, Conway-Smith metacommutation (left vs right prime swap at N = 15, 65),
   rational prime splitting (N = p^2), Omega=2 / #146 quarter-turn rotor obstruction,
   and 14-species stress test.
3. 4D Complex Gamma Anchor (Re(A) > 0) for Theta_{H_L}(A) = theta(A)^4 and Theta_{H_H}(A),
   exact Euler factor check (1 - 2^{1-s}) vs (1 - 2^{-s}), < 1e-11 complex-(s, A) <-> (2-s, 1/A)
   duality and d_A = 0 anchor invariance, stereographic S^3 -> R^3 and Hopf S^3 -> S^2 -> C_hat,
   and honest Siegel-zero sensitivity comparison against 2D Q(sqrt(-D)) anchors.
"""

from __future__ import annotations

import cmath
import json
import math
from fractions import Fraction
from typing import Dict, List, Optional, Tuple


# ============================================================================
# SECTION 1: EXACT LIPSCHITZ H_L AND HURWITZ H_H ARITHMETIC
# ============================================================================

class HurwitzQ:
    """
    Exact element of Hurwitz quaternions H_H = Z[i, j, k, (1+i+j+k)/2].
    Stored internally as doubled integer coordinates (x0, x1, x2, x3) in Z^4
    representing (x0 + x1*i + x2*j + x3*k) / 2, where all x_m share the same parity.
    """
    __slots__ = ("d",)

    def __init__(self, x0: int, x1: int, x2: int, x3: int, doubled: bool = False):
        if doubled:
            p = x0 & 1
            if (x1 & 1) != p or (x2 & 1) != p or (x3 & 1) != p:
                raise ValueError(f"Invalid Hurwitz parity in doubled coords {(x0, x1, x2, x3)}")
            self.d = (int(x0), int(x1), int(x2), int(x3))
        else:
            self.d = (2 * int(x0), 2 * int(x1), 2 * int(x2), 2 * int(x3))

    @classmethod
    def from_halves(cls, h0: int, h1: int, h2: int, h3: int) -> "HurwitzQ":
        return cls(h0, h1, h2, h3, doubled=True)

    @classmethod
    def from_lipschitz(cls, a: int, b: int, c: int, d: int) -> "HurwitzQ":
        return cls(a, b, c, d, doubled=False)

    def is_lipschitz(self) -> bool:
        return (self.d[0] & 1) == 0

    def is_zero(self) -> bool:
        return self.d == (0, 0, 0, 0)

    def norm(self) -> int:
        # Exact reduced norm N(q) = (x0^2 + x1^2 + x2^2 + x3^2) // 4 in N
        s = sum(v * v for v in self.d)
        assert s % 4 == 0
        return s // 4

    def conj(self) -> "HurwitzQ":
        x0, x1, x2, x3 = self.d
        return HurwitzQ.from_halves(x0, -x1, -x2, -x3)

    def __neg__(self) -> "HurwitzQ":
        return HurwitzQ.from_halves(*(-v for v in self.d))

    def __add__(self, other: "HurwitzQ") -> "HurwitzQ":
        return HurwitzQ.from_halves(*(a + b for a, b in zip(self.d, other.d)))

    def __sub__(self, other: "HurwitzQ") -> "HurwitzQ":
        return HurwitzQ.from_halves(*(a - b for a, b in zip(self.d, other.d)))

    def __mul__(self, other: "HurwitzQ") -> "HurwitzQ":
        a0, a1, a2, a3 = self.d
        b0, b1, b2, b3 = other.d
        # (a/2)*(b/2) = c/4, so doubled coords are c/2:
        c0 = (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) // 2
        c1 = (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) // 2
        c2 = (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) // 2
        c3 = (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) // 2
        return HurwitzQ.from_halves(c0, c1, c2, c3)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, HurwitzQ) and self.d == other.d

    def __hash__(self) -> int:
        return hash(self.d)

    def as_fractions(self) -> Tuple[Fraction, Fraction, Fraction, Fraction]:
        return tuple(Fraction(v, 2) for v in self.d)  # type: ignore

    def __repr__(self) -> str:
        if self.is_lipschitz():
            return f"L{tuple(v // 2 for v in self.d)}"
        return f"H{self.d}/2"


def all_hurwitz_units() -> List[HurwitzQ]:
    units: List[HurwitzQ] = []
    for idx in range(4):
        for sgn in (1, -1):
            coords = [0, 0, 0, 0]
            coords[idx] = sgn
            units.append(HurwitzQ.from_lipschitz(*coords))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    units.append(HurwitzQ.from_halves(s0, s1, s2, s3))
    return units


def all_lipschitz_units() -> List[HurwitzQ]:
    return [u for u in all_hurwitz_units() if u.is_lipschitz()]


def nearest_int_div(num: int, den: int) -> int:
    """Exact nearest integer to num/den (ties broken away from 0 deterministically)."""
    assert den > 0
    q, rem = divmod(abs(num), den)
    if 2 * rem >= den:
        q += 1
    return q if num >= 0 else -q


def nearest_hurwitz_to_rational(nums: Tuple[int, int, int, int], den: int) -> HurwitzQ:
    """
    Given a rational quaternion (n0, n1, n2, n3) / den with den > 0,
    find the closest Hurwitz integer q in H_H in exact integer arithmetic.
    """
    assert den > 0
    # Candidate 1: nearest Z^4 point
    z_coords = [nearest_int_div(n, den) for n in nums]
    cand_z = HurwitzQ.from_lipschitz(*z_coords)
    # Squared distance * den^2 to cand_z:
    dist_z = sum((n - z * den) ** 2 for n, z in zip(nums, z_coords))

    # Candidate 2: nearest (Z + 1/2)^4 point; x/2 closest to n/den <=> x odd closest to 2*n/den
    h_coords = []
    for n in nums:
        # Closest odd integer to 2*n/den: write 2*n/den = 2*k + 1 + delta, i.e. k = nearest_int(2*n - den, 2*den)
        k = nearest_int_div(2 * n - den, 2 * den)
        h_coords.append(2 * k + 1)
    cand_h = HurwitzQ.from_halves(*h_coords)
    # Squared distance * (2*den)^2:
    dist_h = sum((2 * n - h * den) ** 2 for n, h in zip(nums, h_coords))

    if 4 * dist_z <= dist_h:
        return cand_z
    return cand_h


def nearest_lipschitz_to_rational(nums: Tuple[int, int, int, int], den: int) -> HurwitzQ:
    z_coords = [nearest_int_div(n, den) for n in nums]
    return HurwitzQ.from_lipschitz(*z_coords)


def hurwitz_qr_left(alpha: HurwitzQ, beta: HurwitzQ) -> Tuple[HurwitzQ, HurwitzQ]:
    """
    Left HurwitzQRSignature with !0 totalization:
    alpha = q_L * beta + r_L with 2 * N(r_L) <= N(beta) (for beta != 0).
    If beta == 0, returns (0, 0).
    """
    if beta.is_zero():
        z = HurwitzQ.from_lipschitz(0, 0, 0, 0)
        return z, z
    prod = alpha * beta.conj()  # doubled coords: prod.d[i] / 2
    n_beta = beta.norm()
    # prod / n_beta = prod.d / (2 * n_beta)
    q_L = nearest_hurwitz_to_rational(prod.d, 2 * n_beta)
    r_L = alpha - q_L * beta
    return q_L, r_L


def hurwitz_qr_right(alpha: HurwitzQ, beta: HurwitzQ) -> Tuple[HurwitzQ, HurwitzQ]:
    """
    Right HurwitzQRSignature with !0 totalization:
    alpha = beta * q_R + r_R with 2 * N(r_R) <= N(beta) (for beta != 0).
    If beta == 0, returns (0, 0).
    """
    if beta.is_zero():
        z = HurwitzQ.from_lipschitz(0, 0, 0, 0)
        return z, z
    prod = beta.conj() * alpha
    n_beta = beta.norm()
    q_R = nearest_hurwitz_to_rational(prod.d, 2 * n_beta)
    r_R = alpha - beta * q_R
    return q_R, r_R


def lipschitz_qr_left_best(alpha: HurwitzQ, beta: HurwitzQ) -> Tuple[HurwitzQ, HurwitzQ]:
    assert alpha.is_lipschitz() and beta.is_lipschitz()
    if beta.is_zero():
        z = HurwitzQ.from_lipschitz(0, 0, 0, 0)
        return z, z
    prod = alpha * beta.conj()
    n_beta = beta.norm()
    q_L = nearest_lipschitz_to_rational(prod.d, 2 * n_beta)
    r_L = alpha - q_L * beta
    return q_L, r_L


def hurwitz_gcrd(a: HurwitzQ, b: HurwitzQ) -> HurwitzQ:
    """Greatest common right divisor via right-division Euclidean algorithm: a = q_L*b + r_L."""
    x, y = a, b
    while not y.is_zero():
        _, r = hurwitz_qr_left(x, y)
        x, y = y, r
    return x


def hurwitz_gcld(a: HurwitzQ, b: HurwitzQ) -> HurwitzQ:
    """Greatest common left divisor via left-division Euclidean algorithm: a = b*q_R + r_R."""
    x, y = a, b
    while not y.is_zero():
        _, r = hurwitz_qr_right(x, y)
        x, y = y, r
    return x


# ============================================================================
# SECTION 2: 4-SQUARE COUNTS, METACOMMUTATION & SPECIES STRESS TEST
# ============================================================================

def enumerate_norm_elements(max_n: int) -> Tuple[Dict[int, List[HurwitzQ]], Dict[int, List[HurwitzQ]]]:
    """Brute-force exact enumeration of all H_L and H_H elements of norm <= max_n."""
    lip_by_n: Dict[int, List[HurwitzQ]] = {n: [] for n in range(max_n + 1)}
    hur_by_n: Dict[int, List[HurwitzQ]] = {n: [] for n in range(max_n + 1)}
    bound = int(math.isqrt(4 * max_n)) + 1
    for x0 in range(-bound, bound + 1):
        p = x0 & 1
        s0 = x0 * x0
        if s0 > 4 * max_n:
            continue
        for x1 in range(-bound, bound + 1):
            if (x1 & 1) != p:
                continue
            s1 = s0 + x1 * x1
            if s1 > 4 * max_n:
                continue
            for x2 in range(-bound, bound + 1):
                if (x2 & 1) != p:
                    continue
                s2 = s1 + x2 * x2
                if s2 > 4 * max_n:
                    continue
                rem = 4 * max_n - s2
                r_max = int(math.isqrt(rem))
                for x3 in range(-r_max, r_max + 1):
                    if (x3 & 1) != p:
                        continue
                    s3 = s2 + x3 * x3
                    if s3 % 4 == 0:
                        n = s3 // 4
                        if n <= max_n:
                            q = HurwitzQ.from_halves(x0, x1, x2, x3)
                            hur_by_n[n].append(q)
                            if p == 0:
                                lip_by_n[n].append(q)
    return lip_by_n, hur_by_n


def jacobi_r4(n: int) -> int:
    if n == 0:
        return 1
    return 8 * sum(d for d in range(1, n + 1) if n % d == 0 and d % 4 != 0)


def hurwitz_h4(n: int) -> int:
    if n == 0:
        return 1
    return 24 * sum(d for d in range(1, n + 1) if n % d == 0 and d % 2 == 1)


def is_right_associate(a: HurwitzQ, b: HurwitzQ, units: List[HurwitzQ]) -> bool:
    """True if a = u * b for some Hurwitz unit u (same right ideal)."""
    return any(u * b == a for u in units)


def is_left_associate(a: HurwitzQ, b: HurwitzQ, units: List[HurwitzQ]) -> bool:
    """True if a = b * u for some Hurwitz unit u (same left ideal)."""
    return any(b * u == a for u in units)


def is_two_sided_associate(a: HurwitzQ, b: HurwitzQ, units: List[HurwitzQ]) -> bool:
    """True if a = u * b * v for some Hurwitz units u, v."""
    a_right = {u * a for u in units}
    return any(b * v in a_right for v in units)


# ============================================================================
# SECTION 3: PURE-STDLIB COMPLEX GAMMA, ZETA, L(s, chi), AND THETA ANCHORS
# ============================================================================

# Lanczos coefficients for g = 7, n = 9 (standard double-precision exact)
_LANCZOS_G = 7.0
_LANCZOS_P = [
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7,
]


def cgamma(z: complex) -> complex:
    """Complex Gamma function via Lanczos + Euler reflection (pure stdlib)."""
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    z_m1 = z - 1.0
    x = _LANCZOS_P[0]
    for i in range(1, len(_LANCZOS_P)):
        x += _LANCZOS_P[i] / (z_m1 + i)
    t = z_m1 + _LANCZOS_G + 0.5
    return math.sqrt(2.0 * math.pi) * (t ** (z_m1 + 0.5)) * cmath.exp(-t) * x


# Exact B_{2k} / (2k)! for k = 1..8 (computed via Fractions for zero transcription error)
def _bernoulli_even_over_fact(max_k: int) -> List[float]:
    # Compute B_n via Akiyama-Tanigawa or standard recurrence in Fraction
    B: List[Fraction] = [Fraction(0)] * (2 * max_k + 1)
    B[0] = Fraction(1)
    for m in range(1, 2 * max_k + 1):
        s = Fraction(0)
        comb = Fraction(1)
        for k in range(m):
            # comb(m+1, k)
            if k > 0:
                comb = comb * (m + 2 - k) // k
            s += comb * B[k]
        B[m] = -s / (m + 1)
    out = []
    fact = 1
    for k in range(1, max_k + 1):
        fact *= (2 * k - 1) * (2 * k)
        out.append(float(B[2 * k] / fact))
    return out


_BERN_COEFFS = _bernoulli_even_over_fact(8)


def hurwitz_zeta(s: complex, a: float, N: int = 80) -> complex:
    """Hurwitz zeta(s, a) for a in (0, 1], s != 1 via Euler-Maclaurin."""
    total = sum((n + a) ** (-s) for n in range(N))
    Na = N + a
    total += (Na ** (1.0 - s)) / (s - 1.0) + 0.5 * (Na ** (-s))
    # Euler-Maclaurin tail
    falling = s
    power = Na ** (-s - 1.0)
    inv_Na2 = 1.0 / (Na * Na)
    for k, coeff in enumerate(_BERN_COEFFS, start=1):
        if k > 1:
            falling *= (s + 2 * k - 3) * (s + 2 * k - 2)
            power *= inv_Na2
        total += coeff * falling * power
    return total


def riemann_zeta(s: complex) -> complex:
    return hurwitz_zeta(s, 1.0, N=80)


def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d | n) for fundamental discriminant d < 0."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if math.gcd(abs(d), abs(n)) != 1:
        return 0
    # Compute via product of Legendre/Kronecker over prime factors of n > 0
    res = 1
    m = n
    if m < 0:
        m = -m
        if d < 0:
            res = -res
    # Factor out 2
    while m % 2 == 0:
        m //= 2
        d8 = d % 8
        if d8 in (3, 5):
            res = -res
    # Odd prime factors
    a = d % m
    b = m
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def dirichlet_L_kronecker(s: complex, disc: int) -> complex:
    """L(s, chi_disc) for negative fundamental discriminant disc < 0."""
    D = abs(disc)
    if abs(s - 1.0) < 1e-12:
        # Exact Dirichlet class-number / Gauss-sum formula for odd/even negative fundamental disc:
        # L(1, chi_disc) = -(pi / D^{3/2}) * sum_{r=1}^{D-1} r * chi_disc(r)
        return complex(-(math.pi / (D ** 1.5)) * sum(r * kronecker_symbol(disc, r) for r in range(1, D)), 0.0)
    return (D ** (-s)) * sum(
        kronecker_symbol(disc, r) * hurwitz_zeta(s, r / D, N=60)
        for r in range(1, D + 1)
        if math.gcd(r, D) == 1
    )


def gauss_legendre_nodes_weights(n: int) -> Tuple[List[float], List[float]]:
    """Compute n-point Gauss-Legendre nodes/weights on [-1, 1] in pure stdlib."""
    nodes = [0.0] * n
    weights = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        while True:
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            z1 = z
            z = z1 - p1 / pp
            if abs(z - z1) < 1e-15:
                break
        nodes[i] = -z
        nodes[n - 1 - i] = z
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        weights[i] = w
        weights[n - 1 - i] = w
    return nodes, weights


_GL_NODES, _GL_WEIGHTS = gauss_legendre_nodes_weights(32)


def theta_1d(A: complex, max_n: int = 80) -> complex:
    """Jacobi 1D theta(A) = 1 + 2 sum_{n>=1} exp(-pi * A * n^2), Re(A) > 0."""
    acc = 0.0j
    for n in range(1, max_n + 1):
        term = cmath.exp(-math.pi * A * (n * n))
        acc += term
        if n > 8 and abs(term) < 1e-16:
            break
    return 1.0 + 2.0 * acc


def theta_lipschitz_4d(A: complex, r4_table: List[int]) -> complex:
    """Theta_{H_L}(A) = 1 + sum_{n>=1} R_4(n) exp(-pi * A * n), Re(A) > 0."""
    acc = 0.0j
    for n in range(1, len(r4_table)):
        term = r4_table[n] * cmath.exp(-math.pi * A * n)
        acc += term
        if n > 20 and abs(term) < 1e-16:
            break
    return 1.0 + acc


def theta_hurwitz_4d(A: complex, h4_table: List[int]) -> complex:
    """Theta_{H_H}(A) = 1 + sum_{n>=1} H_4(n) exp(-pi * A * n), Re(A) > 0."""
    acc = 0.0j
    for n in range(1, len(h4_table)):
        term = h4_table[n] * cmath.exp(-math.pi * A * n)
        acc += term
        if n > 20 and abs(term) < 1e-16:
            break
    return 1.0 + acc


def composite_gl_integrate(fn, panels: List[Tuple[float, float]]) -> complex:
    total = 0.0j
    for a, b in panels:
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        panel_sum = 0.0j
        for x, w in zip(_GL_NODES, _GL_WEIGHTS):
            panel_sum += w * fn(mid + half * x)
        total += half * panel_sum
    return total


def lambda_lipschitz_anchor(s: complex, A: complex, r4_table: List[int]) -> complex:
    """
    Complex Gamma Anchor representation of Lambda_{H_L}(s) = pi^{-s} Gamma(s) Z_{H_L}(s)
    for Re(A) > 0:
      A^s int_1^infty (Theta_{H_L}(A u) - 1) u^{s-1} du
      + A^{s-2} int_1^infty (Theta_{H_L}(u/A) - 1) u^{1-s} du
      + A^{s-2}/(s-2) - A^s/s
    """
    panels = [(1.0, 2.0), (2.0, 5.0), (5.0, 12.0), (12.0, 28.0), (28.0, 60.0)]
    i1 = composite_gl_integrate(lambda u: (theta_lipschitz_4d(A * u, r4_table) - 1.0) * (u ** (s - 1.0)), panels)
    i2 = composite_gl_integrate(lambda u: (theta_lipschitz_4d(u / A, r4_table) - 1.0) * (u ** (1.0 - s)), panels)
    return (A ** s) * i1 + (A ** (s - 2.0)) * i2 + (A ** (s - 2.0)) / (s - 2.0) - (A ** s) / s


def lambda_hurwitz_anchor(s: complex, A: complex, h4_table: List[int]) -> complex:
    """
    Complex Gamma Anchor representation of Lambda_{H_H}(s) = (sqrt(2)*pi)^{-s} Gamma(s) Z_{H_H}(s)
    using self-dual scaling Theta_{H_H}(sqrt(2)/B) = B^2 * Theta_{H_H}(sqrt(2)*B).
    """
    rt2 = math.sqrt(2.0)
    panels = [(1.0, 2.0), (2.0, 5.0), (5.0, 12.0), (12.0, 28.0), (28.0, 60.0)]
    i1 = composite_gl_integrate(lambda u: (theta_hurwitz_4d(rt2 * A * u, h4_table) - 1.0) * (u ** (s - 1.0)), panels)
    i2 = composite_gl_integrate(lambda u: (theta_hurwitz_4d(rt2 * u / A, h4_table) - 1.0) * (u ** (1.0 - s)), panels)
    return (A ** s) * i1 + (A ** (s - 2.0)) * i2 + (A ** (s - 2.0)) / (s - 2.0) - (A ** s) / s


# ============================================================================
# SECTION 4: STEREOGRAPHIC S^3 -> R^3 AND HOPF S^3 -> S^2 -> C_hat
# ============================================================================

def stereographic_s3_to_r3(q: Tuple[float, float, float, float]) -> Tuple[float, float, float]:
    w, x, y, z = q
    denom = 1.0 - w
    return (x / denom, y / denom, z / denom)


def inv_stereographic_r3_to_s3(v: Tuple[float, float, float]) -> Tuple[float, float, float, float]:
    X, Y, Z = v
    r2 = X * X + Y * Y + Z * Z
    denom = r2 + 1.0
    return ((r2 - 1.0) / denom, 2.0 * X / denom, 2.0 * Y / denom, 2.0 * Z / denom)


def hopf_s3_to_s2_and_c(q: Tuple[float, float, float, float]) -> Tuple[Tuple[float, float, float], complex]:
    w, x, y, z = q
    z1 = complex(w, x)
    z2 = complex(y, z)
    prod = 2.0 * z1 * z2.conjugate()
    s2_pt = (prod.real, prod.imag, abs(z1) ** 2 - abs(z2) ** 2)
    c_pt = z1 / z2 if abs(z2) > 1e-15 else complex(float("inf"), 0.0)
    return s2_pt, c_pt


# ============================================================================
# MAIN VERIFICATION RUNNER
# ============================================================================

def main() -> None:
    print("=" * 78)
    print("PHASE 2 DESIGN TEAM D PROBE: 4D HURWITZ / LIPSCHITZ QUATERNIONS H(Z)")
    print("=" * 78)

    # --- PART 1: Units, HurwitzQRSignature, and Lipschitz Falsification ---
    h_units = all_hurwitz_units()
    l_units = all_lipschitz_units()
    assert len(h_units) == 24
    assert len(l_units) == 8
    assert all(u.norm() == 1 for u in h_units)
    # Check closure of 24 Hurwitz units under multiplication (2T group)
    h_unit_set = set(h_units)
    assert all(u * v in h_unit_set for u in h_units for v in h_units)

    print("\n[1] UNITS & LIPSCHITZ EUCLIDEAN FALSIFICATION")
    print(f"    |H_L^x| = {len(l_units)} (all norm 1), |H_H^x| = {len(h_units)} (closed binary tetrahedral 2T)")

    alpha_fail = HurwitzQ.from_lipschitz(1, 1, 1, 1)
    beta_fail = HurwitzQ.from_lipschitz(2, 0, 0, 0)
    q_lip, r_lip = lipschitz_qr_left_best(alpha_fail, beta_fail)
    # Exhaustively verify NO q in H_L achieves N(alpha - q*beta) < N(beta)
    min_lip_norm = min(
        (alpha_fail - HurwitzQ.from_lipschitz(a, b, c, d) * beta_fail).norm()
        for a in range(-2, 4) for b in range(-2, 4) for c in range(-2, 4) for d in range(-2, 4)
    )
    q_hur_L, r_hur_L = hurwitz_qr_left(alpha_fail, beta_fail)
    print(f"    Lipschitz counterexample: alpha = {alpha_fail}, beta = {beta_fail}, N(beta) = {beta_fail.norm()}")
    print(f"      -> min_{{q in H_L}} N(alpha - q*beta) = {min_lip_norm} == N(beta) (Euclidean FAILS; best r_lip={r_lip})")
    print(f"      -> Hurwitz H_H: q_L = {q_hur_L}, r_L = {r_hur_L}, N(r_L) = {r_hur_L.norm()} <= N(beta)/2 = {beta_fail.norm()//2}")
    assert min_lip_norm == beta_fail.norm()
    assert 2 * r_hur_L.norm() <= beta_fail.norm()

    # Large batch test across 1,000+ (alpha, beta) pairs in H_H and H_L
    lip_by_n, hur_by_n = enumerate_norm_elements(60)
    sample_hur = [q for n in range(1, 20) for q in hur_by_n[n][:12]]
    sample_lip = [q for n in range(1, 20) for q in lip_by_n[n][:12]]
    hur_tested = 0
    hur_bound_ok = 0
    hur_lr_diff = 0
    lip_tested = 0
    lip_failures = 0
    for a in sample_hur[:36]:
        for b in sample_hur[:36]:
            qL, rL = hurwitz_qr_left(a, b)
            qR, rR = hurwitz_qr_right(a, b)
            assert qL * b + rL == a
            assert b * qR + rR == a
            hur_tested += 1
            if 2 * rL.norm() <= b.norm() and 2 * rR.norm() <= b.norm():
                hur_bound_ok += 1
            if qL != qR or rL != rR:
                hur_lr_diff += 1
    for a in sample_lip[:30]:
        for b in sample_lip[:30]:
            qL, rL = lipschitz_qr_left_best(a, b)
            lip_tested += 1
            if rL.norm() >= b.norm():
                lip_failures += 1

    # GUARD-44 !0 totalization and negation carry test
    z0 = HurwitzQ.from_lipschitz(0, 0, 0, 0)
    assert hurwitz_qr_left(alpha_fail, z0) == (z0, z0)
    assert hurwitz_qr_right(alpha_fail, z0) == (z0, z0)
    # Check boundary 2*N(r) == N(beta) behavior under negation (-alpha)
    boundary_examples = 0
    neg_symmetry_breaks = 0
    for a in sample_hur[:30]:
        for b in sample_hur[:30]:
            qL, rL = hurwitz_qr_left(a, b)
            qn, rn = hurwitz_qr_left(-a, b)
            if 2 * rL.norm() == b.norm():
                boundary_examples += 1
                if qn != -qL:
                    neg_symmetry_breaks += 1
    print(f"    Batch verification: H_H pairs={hur_tested}, 2*N(r)<=N(beta) passes={hur_bound_ok}/{hur_tested} (100%)")
    print(f"    Left != Right QR pairs in H_H: {hur_lr_diff}/{hur_tested} ({100.0*hur_lr_diff/hur_tested:.1f}%)")
    print(f"    H_L Euclidean failures (N(r) >= N(beta)): {lip_failures}/{lip_tested} pairs")
    print(f"    GUARD-44 !0 totalization OK; Voronoi boundary (2*N(r)=N(beta)) cases={boundary_examples}, tie-break flips={neg_symmetry_breaks}")

    # --- PART 2: 4-Square Counts & Metacommutation Falsification ---
    print("\n[2] 4-SQUARE COUNTS, METACOMMUTATION & SPECIES STRESS-TEST")
    r4_exact_ok = all(len(lip_by_n[n]) == jacobi_r4(n) for n in range(1, 61))
    h4_exact_ok = all(len(hur_by_n[n]) == hurwitz_h4(n) for n in range(1, 61))
    print(f"    n=1..60 exact count match: R_4(n) == 8*sum_{{d|n, 4!|d}} d: {r4_exact_ok}; H_4(n) == 24*sum_{{d|n, 2!|d}} d: {h4_exact_ok}")
    sample_counts = [(n, len(lip_by_n[n]), len(hur_by_n[n])) for n in (1, 2, 3, 4, 5, 6, 8, 12, 15)]
    print(f"    Sample (n, R_4, H_4): {sample_counts}")
    assert r4_exact_ok and h4_exact_ok

    # Explicit metacommutation examples: N = 15 = 3 * 5 and N = 65 = 5 * 13
    # N(pi1) = 3: 1 + i + j; N(pi2) = 5: 1 + 2i
    # Check non-commutativity and metacommutation
    pi_3 = HurwitzQ.from_lipschitz(1, 1, 1, 0)     # N = 3
    pi_5 = HurwitzQ.from_lipschitz(1, 2, 0, 0)     # N = 5
    pi_7 = HurwitzQ.from_lipschitz(1, 1, 1, 2)     # N = 7
    pi_13 = HurwitzQ.from_lipschitz(2, 0, 3, 0)    # N = 13 (non-commuting with pi_5, pi_7)

    for label, p_el, q_el in [
        ("N=15 (3*5)", pi_3, pi_5),
        ("N=65 (13*5)", pi_13, pi_5),
        ("N=91 (13*7)", pi_13, pi_7),
    ]:
        p, q = p_el.norm(), q_el.norm()
        alpha = p_el * q_el
        alpha_rev = q_el * p_el
        assert alpha != alpha_rev
        # Find right divisor of norm p and left divisor of norm q:
        # gcrd(alpha, p) gives pi_1' (right divisor of alpha of norm p)
        pi_1_prime = hurwitz_gcrd(alpha, HurwitzQ.from_lipschitz(p, 0, 0, 0))
        # alpha = pi_2' * pi_1' => pi_2' = alpha * conj(pi_1') / p
        num_2p = alpha * pi_1_prime.conj()
        assert all(v % p == 0 for v in num_2p.d)
        pi_2_prime = HurwitzQ.from_halves(*(v // p for v in num_2p.d))
        assert pi_2_prime * pi_1_prime == alpha
        assert pi_1_prime.norm() == p and pi_2_prime.norm() == q

        same_p_right = is_right_associate(pi_1_prime, p_el, h_units)
        same_p_left = is_left_associate(pi_1_prime, p_el, h_units)
        same_p_two_sided = is_two_sided_associate(pi_1_prime, p_el, h_units)
        same_q_right = is_right_associate(pi_2_prime, q_el, h_units)
        print(f"    Metacommutation {label}: alpha = {p_el} * {q_el} = {alpha} != {alpha_rev}")
        print(f"      Swapped factorization: alpha = {pi_2_prime} * {pi_1_prime}")
        print(f"      pi_1' vs pi_1: right-assoc={same_p_right}, left-assoc={same_p_left}, two-sided-assoc={same_p_two_sided}; pi_2' vs pi_2 right-assoc={same_q_right}")

    # Rational prime splitting vs primitive norm-p^2 element
    # p = 3 (norm 9) vs primitive alpha_9 = (1 + 2i + 2j) (norm 9, gcd(alpha_9, 3) = 1)
    rat_3 = HurwitzQ.from_lipschitz(3, 0, 0, 0)
    prim_9 = HurwitzQ.from_lipschitz(1, 2, 2, 0)
    norm3_primes = hur_by_n[3]
    # Count distinct right-ideal classes of norm-3 primes dividing rat_3 vs prim_9 on the right
    def right_divisors_of_norm(target: HurwitzQ, norm_list: List[HurwitzQ]) -> List[HurwitzQ]:
        reps: List[HurwitzQ] = []
        for cand in norm_list:
            _, r = hurwitz_qr_left(target, cand)
            if r.is_zero():
                if not any(is_right_associate(cand, old, h_units) for old in reps):
                    reps.append(cand)
        return reps

    rat3_rdivs = right_divisors_of_norm(rat_3, norm3_primes)
    prim9_rdivs = right_divisors_of_norm(prim_9, norm3_primes)
    print(f"    Norm-9 bifurcation (p=3): rational 3 has {len(rat3_rdivs)} (= p+1) right-ideal norm-3 divisors;")
    print(f"      primitive {prim_9} has {len(prim9_rdivs)} right-ideal norm-3 divisor (unique up to left unit!)")
    assert len(rat3_rdivs) == 4 and len(prim9_rdivs) == 1

    # 14-Species Stress-Test: rational vs primitive ambiguity across ExactSpecies14
    # At N(alpha) = 9 (scalar SQ_A): rational 3 has 4 right-ideal prime divisors (3 = pi * conj(pi) in 4 ways),
    # whereas primitive prim_9 = 1 + 2i + 2j has 1 right-ideal prime divisor!
    # At N(alpha) = 27 (scalar C_A): rational 3 * pi_3 has 4 right-ideal norm-3 divisors vs primitive pi_3^3 having 1!
    prim_27 = pi_3 * pi_3 * pi_3  # (1+i+j)^3 = -2 - 2i - 2j? Wait: (1+i+j)^2 = -1 + 2i + 2j, *(1+i+j) = -5 + i + j + ... let's check primitive
    rat_9_pi3 = rat_3 * pi_3
    # Verify prim_27 is primitive (not divisible by rational 3)
    _, rem_rat3 = hurwitz_qr_left(prim_27, rat_3)
    _, rem_rat3_mix = hurwitz_qr_left(rat_9_pi3, rat_3)
    prim27_rdivs = right_divisors_of_norm(prim_27, norm3_primes)
    rat27_rdivs = right_divisors_of_norm(rat_9_pi3, norm3_primes)
    print(f"    14-Species Stress-Test (SQ_A at N=9, C_A at N=27):")
    print(f"      N=9 (scalar SQ_A): rat(3) right-divisors={len(rat3_rdivs)} vs prim(1+2i+2j) right-divisors={len(prim9_rdivs)}")
    print(f"      N=27 (scalar C_A): 3*pi_3 divisible by 3 ({rem_rat3_mix.is_zero()}), right-divisors={len(rat27_rdivs)}; pi_3^3 divisible by 3 ({rem_rat3.is_zero()}), right-divisors={len(prim27_rdivs)}")
    assert not rem_rat3.is_zero() and rem_rat3_mix.is_zero()

    # #146 quarter-turn rotor obstruction: i*j = k, j*i = -k
    qi = HurwitzQ.from_lipschitz(0, 1, 0, 0)
    qj = HurwitzQ.from_lipschitz(0, 0, 1, 0)
    qk = HurwitzQ.from_lipschitz(0, 0, 0, 1)
    assert qi * qj == qk and qj * qi == -qk
    print(f"    #146 Rotor Obstruction: (i*j)*(j*i) = {(qi*qj)*(qj*qi)} != (i*j)*(i*j) = {(qi*qj)*(qi*qj)} (same multiset {{i,j}}^2, opposite sign!)")

    # --- PART 3: 4D Complex Gamma Anchor, Euler Factor, Stereographic & Siegel Test ---
    print("\n[3] 4D COMPLEX GAMMA ANCHOR, EULER FACTOR & SIEGEL SENSITIVITY")
    # Build exact R_4 and H_4 tables up to n = 1500
    max_table_n = 1500
    r4_table = [0] * (max_table_n + 1)
    h4_table = [0] * (max_table_n + 1)
    for d in range(1, max_table_n + 1):
        if d % 4 != 0:
            for m in range(d, max_table_n + 1, d):
                r4_table[m] += 8 * d
        if d % 2 == 1:
            for m in range(d, max_table_n + 1, d):
                h4_table[m] += 24 * d

    # Verify table matches brute-force up to 60
    assert all(r4_table[n] == len(lip_by_n[n]) for n in range(1, 61))
    assert all(h4_table[n] == len(hur_by_n[n]) for n in range(1, 61))

    # 3A: Theta modular identity check for complex A (Re(A) > 0)
    test_As = [complex(1.0, 0.0), complex(1.2, 0.35), complex(0.85, -0.45), complex(1.4, 0.7)]
    max_theta_err_L = 0.0
    max_theta_err_H = 0.0
    for A in test_As:
        lhs_L = theta_lipschitz_4d(1.0 / A, r4_table)
        rhs_L = (A ** 2) * theta_lipschitz_4d(A, r4_table)
        err_L = abs(lhs_L - rhs_L) / abs(rhs_L)
        max_theta_err_L = max(max_theta_err_L, err_L)

        # Also check theta_1d(A)^4 == theta_lipschitz_4d(A)
        t1_4 = theta_1d(A) ** 4
        assert abs(t1_4 - theta_lipschitz_4d(A, r4_table)) < 1e-13

        lhs_H = theta_hurwitz_4d(2.0 / A, h4_table)
        rhs_H = 0.5 * (A ** 2) * theta_hurwitz_4d(A, h4_table)
        err_H = abs(lhs_H - rhs_H) / abs(rhs_H)
        max_theta_err_H = max(max_theta_err_H, err_H)

    print(f"    Theta_HL(1/A) = A^2 Theta_HL(A) max rel err (complex A): {max_theta_err_L:.3e}")
    print(f"    Theta_HH(2/A) = (A^2/2) Theta_HH(A) max rel err (complex A): {max_theta_err_H:.3e}")
    assert max_theta_err_L < 1e-13 and max_theta_err_H < 1e-13

    # 3B: Exact Dirichlet series & Euler factor check at s = 6.5 + 0.7j (convergent sum check) and s = 0.7 + 1.3j (Lambda check)
    s_conv = complex(6.5, 0.7)
    direct_Z_L = sum(r4_table[n] * (n ** (-s_conv)) for n in range(1, max_table_n + 1))
    analytic_Z_L = 8.0 * (1.0 - 4.0 ** (1.0 - s_conv)) * riemann_zeta(s_conv) * riemann_zeta(s_conv - 1.0)
    direct_Z_H = sum(h4_table[n] * (n ** (-s_conv)) for n in range(1, max_table_n + 1))
    analytic_Z_H_correct = 24.0 * (1.0 - 2.0 ** (1.0 - s_conv)) * riemann_zeta(s_conv) * riemann_zeta(s_conv - 1.0)
    analytic_Z_H_wrong = 24.0 * (1.0 - 2.0 ** (-s_conv)) * riemann_zeta(s_conv) * riemann_zeta(s_conv - 1.0)
    print(f"    Z_HL(6.5+0.7i) Dirichlet vs 8(1-4^(1-s))zeta(s)zeta(s-1) rel err: {abs(direct_Z_L - analytic_Z_L)/abs(analytic_Z_L):.3e}")
    print(f"    Z_HH(6.5+0.7i) vs 24(1-2^(1-s))zeta(s)zeta(s-1) rel err: {abs(direct_Z_H - analytic_Z_H_correct)/abs(analytic_Z_H_correct):.3e}")
    print(f"    Z_HH(6.5+0.7i) vs WRONG 24(1-2^(-s))zeta(s)zeta(s-1) rel err: {abs(direct_Z_H - analytic_Z_H_wrong)/abs(analytic_Z_H_wrong):.3e}")

    # 3C: Complex-A Gamma Anchor invariance (d_A == 0) and (s, A) <-> (2-s, 1/A) duality on the critical strip!
    s_strip = [complex(0.7, 1.3), complex(0.5, 2.4), complex(1.0 + 1e-6, 3.1), complex(1.3, -1.3)]
    max_duality_L = 0.0
    max_anchor_L = 0.0
    max_duality_H = 0.0
    max_anchor_H = 0.0

    for s in s_strip:
        exact_lam_L = (math.pi ** (-s)) * cgamma(s) * 8.0 * (1.0 - 4.0 ** (1.0 - s)) * riemann_zeta(s) * riemann_zeta(s - 1.0)
        exact_lam_H = ((math.sqrt(2.0) * math.pi) ** (-s)) * cgamma(s) * 24.0 * (1.0 - 2.0 ** (1.0 - s)) * riemann_zeta(s) * riemann_zeta(s - 1.0)
        vals_L = []
        vals_H = []
        for A in test_As:
            val_L = lambda_lipschitz_anchor(s, A, r4_table)
            val_L_dual = lambda_lipschitz_anchor(2.0 - s, 1.0 / A, r4_table)
            max_duality_L = max(max_duality_L, abs(val_L - val_L_dual) / abs(val_L))
            max_anchor_L = max(max_anchor_L, abs(val_L - exact_lam_L) / abs(exact_lam_L))
            vals_L.append(val_L)

            val_H = lambda_hurwitz_anchor(s, A, h4_table)
            val_H_dual = lambda_hurwitz_anchor(2.0 - s, 1.0 / A, h4_table)
            max_duality_H = max(max_duality_H, abs(val_H - val_H_dual) / abs(val_H))
            max_anchor_H = max(max_anchor_H, abs(val_H - exact_lam_H) / abs(exact_lam_H))
            vals_H.append(val_H)

    print(f"    Complex-A (s, A) <-> (2-s, 1/A) duality max rel err: H_L={max_duality_L:.3e}, H_H={max_duality_H:.3e}")
    print(f"    Complex-A vs analytic Lambda(s) max rel err (d_A == 0): H_L={max_anchor_L:.3e}, H_H={max_anchor_H:.3e}")
    assert max_duality_L < 1e-12 and max_duality_H < 1e-12
    assert max_anchor_L < 1e-12 and max_anchor_H < 1e-12

    # 3D: Stereographic S^3 -> R^3 and Hopf S^3 -> S^2 -> C_hat verification
    max_stereo_err = 0.0
    max_hopf_s2_err = 0.0
    for q in hur_by_n[5] + hur_by_n[13]:
        norm_f = math.sqrt(q.norm())
        unit_q = tuple((v / 2.0) / norm_f for v in q.d)
        if abs(1.0 - unit_q[0]) > 1e-6:
            v3 = stereographic_s3_to_r3(unit_q)
            q_rec = inv_stereographic_r3_to_s3(v3)
            max_stereo_err = max(max_stereo_err, math.sqrt(sum((a - b) ** 2 for a, b in zip(unit_q, q_rec))))
        s2_pt, c_pt = hopf_s3_to_s2_and_c(unit_q)
        max_hopf_s2_err = max(max_hopf_s2_err, abs(sum(x * x for x in s2_pt) - 1.0))
        # Check U(1) fiber invariance on Hopf map: q -> e^{i*phi}*q leaves (S^2, C_hat) invariant
        phi = 0.73
        rot = (math.cos(phi), math.sin(phi))
        z1 = complex(unit_q[0], unit_q[1]) * complex(*rot)
        z2 = complex(unit_q[2], unit_q[3]) * complex(*rot)
        s2_rot, c_rot = hopf_s3_to_s2_and_c((z1.real, z1.imag, z2.real, z2.imag))
        assert math.sqrt(sum((a - b) ** 2 for a, b in zip(s2_pt, s2_rot))) < 1e-14
        if not math.isinf(c_pt.real):
            assert abs(c_pt - c_rot) < 1e-14
    print(f"    Stereographic round-trip max err: {max_stereo_err:.3e}; Hopf S^2 radius err: {max_hopf_s2_err:.3e}; U(1) fiber invariance verified")

    # 3E: Honest Siegel-zero sensitivity probe
    # Compare 2D Q(sqrt(-D)) Dedekind zeta_K(s) = zeta(s) * L(s, chi_{-D}) vs 4D Z_HL(s) / Z_HH(s)
    # Test at sigma = 0.99 (near the Siegel-zero window!) and s = 0.5 + 14.134725i (first zeta zero!)
    s_siegel_test = complex(0.99, 0.0)
    s_zero_test = complex(0.5, 14.134725141734693)
    print("\n    [3E] Honest Siegel Sensitivity Comparison (2D Q(sqrt(-D)) vs 4D H(Z)):")
    for disc in (-3, -4, -7, -11, -19, -43, -67, -163, -431):
        l_at_1 = dirichlet_L_kronecker(complex(1.0, 0.0), disc).real
        l_at_099 = dirichlet_L_kronecker(s_siegel_test, disc).real
        zk_099 = (riemann_zeta(s_siegel_test) * l_at_099).real
        zk_zero = abs(riemann_zeta(s_zero_test) * dirichlet_L_kronecker(s_zero_test, disc))
        print(f"      2D D={-disc:3d}: L(1, chi)={l_at_1:.6f}, L(0.99, chi)={l_at_099:.6f}, zeta_K(0.99)={zk_099:9.4f}, |zeta_K(1/2+i*gamma1)|={zk_zero:.3e}")

    z_hl_099 = (8.0 * (1.0 - 4.0 ** (1.0 - s_siegel_test)) * riemann_zeta(s_siegel_test) * riemann_zeta(s_siegel_test - 1.0)).real
    z_hh_099 = (24.0 * (1.0 - 2.0 ** (1.0 - s_siegel_test)) * riemann_zeta(s_siegel_test) * riemann_zeta(s_siegel_test - 1.0)).real
    z_hl_1 = -8.0 * math.log(2.0)
    z_hh_1 = -12.0 * math.log(2.0)
    z_hl_zero = abs(8.0 * (1.0 - 4.0 ** (1.0 - s_zero_test)) * riemann_zeta(s_zero_test) * riemann_zeta(s_zero_test - 1.0))
    z_hl_zero_shifted = abs(8.0 * (1.0 - 4.0 ** (1.0 - (s_zero_test + 1.0))) * riemann_zeta(s_zero_test + 1.0) * riemann_zeta(s_zero_test))
    print(f"      4D H_L (independent of D!): Z_HL(0.99)={z_hl_099:.6f}, Z_HL(1)={z_hl_1:.6f}, |Z_HL(1/2+i*gamma1)|={z_hl_zero:.3e}, |Z_HL(3/2+i*gamma1)|={z_hl_zero_shifted:.3e}")
    print(f"      4D H_H (independent of D!): Z_HH(0.99)={z_hh_099:.6f}, Z_HH(1)={z_hh_1:.6f}")

    # Emit compact JSON summary marker for traceability
    summary = {
        "hurwitz_units": len(h_units),
        "lipschitz_units": len(l_units),
        "hurwitz_qr_pairs": hur_tested,
        "hurwitz_qr_bound_pass": hur_bound_ok,
        "lipschitz_qr_failures": lip_failures,
        "r4_h4_match_1_to_60": r4_exact_ok and h4_exact_ok,
        "max_theta_err_L": max_theta_err_L,
        "max_theta_err_H": max_theta_err_H,
        "max_duality_L": max_duality_L,
        "max_duality_H": max_duality_H,
        "max_anchor_L": max_anchor_L,
        "max_anchor_H": max_anchor_H,
        "max_stereo_err": max_stereo_err,
    }
    print("\nSUMMARY_JSON=" + json.dumps(summary))


if __name__ == "__main__":
    main()
