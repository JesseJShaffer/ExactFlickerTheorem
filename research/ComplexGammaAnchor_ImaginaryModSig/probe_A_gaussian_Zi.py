#!/usr/bin/env python3
"""
Design Team A Verification & Falsification Probe:
2D Gaussian Z[i] (D = 4, 4-Unit Quarter-Turn Disk), Complex Gamma Anchor (Re(A) > 0),
#130 GaussQRSignature, #012 T6-T8 Omega_G = 2 Hinge, 14 Gaussian Exact Species, and Catalan G.

Pure-stdlib Python ONLY (math, cmath, decimal, fractions, json).
"""

from __future__ import annotations

import cmath
import decimal
import math
from dataclasses import dataclass
from typing import Dict, List, Tuple


# =============================================================================
# 1. Pure-Discrete Gaussian Integers Z[i] (#129) & GaussQRSignature (#130 lift)
# =============================================================================

@dataclass(frozen=True)
class GaussInt:
    re: int
    im: int

    def __add__(self, other: "GaussInt") -> "GaussInt":
        return GaussInt(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "GaussInt") -> "GaussInt":
        return GaussInt(self.re - other.re, self.im - other.im)

    def __neg__(self) -> "GaussInt":
        return GaussInt(-self.re, -self.im)

    def __mul__(self, other: "GaussInt") -> "GaussInt":
        return GaussInt(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> "GaussInt":
        return GaussInt(self.re, -self.im)

    def norm_sq(self) -> int:
        return self.re * self.re + self.im * self.im

    def __str__(self) -> str:
        if self.im == 0:
            return f"{self.re}"
        if self.re == 0:
            return f"{self.im}i"
        sign = "+" if self.im > 0 else "-"
        return f"({self.re}{sign}{abs(self.im)}i)"


G_ZERO = GaussInt(0, 0)
G_ONE = GaussInt(1, 0)
G_I = GaussInt(0, 1)
GAUSS_UNITS = [GaussInt(1, 0), GaussInt(0, 1), GaussInt(-1, 0), GaussInt(0, -1)]


def quarter_turn_rotor(m: int) -> GaussInt:
    """#146 omegaQuarterTurnRotor: i^m in Z[i]."""
    return GAUSS_UNITS[m % 4]


def chi4_int(x: int) -> int:
    """#129 bilateral chi4Int."""
    if x % 2 == 0:
        return 0
    return 1 if (x % 4 == 1) else -1


def round_half_open_z(num: int, den: int) -> int:
    """
    Unique integer q such that -den <= 2 * (num - q * den) < den (half-open [-1/2, 1/2)).
    Pure integer arithmetic, den > 0.
    """
    assert den > 0
    return (2 * num + den) // (2 * den)


def gauss_qr_signature(alpha: GaussInt, beta: GaussInt) -> Tuple[GaussInt, GaussInt]:
    """
    Gaussian lift of #130 SignedQRSignature with !0 totalization and GUARD-44 carry:
      - beta == 0 -> (0, 0)
      - beta != 0 -> alpha = q * beta + r, 2 * N(r) <= N(beta),
        and (r * conj(beta)) lies in [-N(beta), N(beta))^2 under 2x scaling.
    """
    d = beta.norm_sq()
    if d == 0:
        return G_ZERO, G_ZERO
    prod = alpha * beta.conj()
    q_re = round_half_open_z(prod.re, d)
    q_im = round_half_open_z(prod.im, d)
    q = GaussInt(q_re, q_im)
    r = alpha - q * beta
    return q, r


def gauss_primary_decompose(alpha: GaussInt) -> Tuple[GaussInt, GaussInt]:
    """
    Unique decomposition alpha = unit * primary, where unit in {1, i, -1, -i}
    and primary in Q1 = {re > 0, im >= 0} (with (0, 0) -> (1, (0, 0))).
    """
    if alpha == G_ZERO:
        return G_ONE, G_ZERO
    for m, u in enumerate(GAUSS_UNITS):
        cand = u * alpha
        if cand.re > 0 and cand.im >= 0:
            # alpha = u^{-1} * cand
            return u.conj(), cand
    raise AssertionError(f"Failed primary decomposition for {alpha}")


def is_primary_q1(alpha: GaussInt) -> bool:
    return alpha.re > 0 and alpha.im >= 0


def gauss_divides(delta: GaussInt, alpha: GaussInt) -> bool:
    if delta == G_ZERO:
        return alpha == G_ZERO
    _, r = gauss_qr_signature(alpha, delta)
    return r == G_ZERO


# =============================================================================
# 2. Primary Gaussian Catalogue, Square-Cutoff Primality, #012 T6-T8 Lift
# =============================================================================

def all_primary_up_to_norm(max_norm: int) -> List[GaussInt]:
    out: List[GaussInt] = []
    limit = math.isqrt(max_norm)
    for a in range(1, limit + 1):
        max_b = math.isqrt(max_norm - a * a)
        for b in range(0, max_b + 1):
            out.append(GaussInt(a, b))
    out.sort(key=lambda z: (z.norm_sq(), z.re, z.im))
    return out


def is_rational_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_gauss_prime_square_cutoff(alpha: GaussInt) -> bool:
    """
    Pure Square-Cutoff primality test on Z[i] (no CubeShell proxy):
    N(alpha) >= 2 and no primary delta with 2 <= N(delta) <= floor(sqrt(N(alpha))) divides alpha.
    """
    n = alpha.norm_sq()
    if n < 2:
        return False
    bound = math.isqrt(n)
    lim_a = math.isqrt(bound)
    for a in range(1, lim_a + 1):
        max_b = math.isqrt(bound - a * a)
        for b in range(0, max_b + 1):
            d = GaussInt(a, b)
            if d.norm_sq() < 2:
                continue
            if gauss_divides(d, alpha):
                return False
    return True


def is_gauss_prime_classical(alpha: GaussInt) -> bool:
    """Classical Z[i] prime characterization (for cross-check against Square Cutoff)."""
    n = alpha.norm_sq()
    if n < 2:
        return False
    if alpha.re == 0 or alpha.im == 0:
        coord = abs(alpha.re) + abs(alpha.im)
        return is_rational_prime(coord) and coord % 4 == 3
    return is_rational_prime(n)


def factor_primary_gauss(alpha: GaussInt, primary_primes: List[GaussInt]) -> Dict[GaussInt, int]:
    """Unique primary prime factorization up to unit factor: alpha = unit * prod pi^e."""
    assert alpha.norm_sq() >= 1
    rem = alpha
    exps: Dict[GaussInt, int] = {}
    for pi in primary_primes:
        if pi.norm_sq() < 2:
            continue
        if pi.norm_sq() * pi.norm_sq() > rem.norm_sq():
            break
        while gauss_divides(pi, rem):
            q, _ = gauss_qr_signature(rem, pi)
            _, rem = gauss_primary_decompose(q)
            exps[pi] = exps.get(pi, 0) + 1
    if rem.norm_sq() > 1:
        _, rem_p = gauss_primary_decompose(rem)
        exps[rem_p] = exps.get(rem_p, 0) + 1
    return exps


def prime_ex_registers(e: int) -> Tuple[int, int, int, int, int]:
    """#021 PrimeExDefinitions: (linExp, sqExp, cbExp, sqInd, sharedInd)."""
    cb = min(e % 2, e // 2)
    lin = (e % 2) - cb
    sq = (e // 2) - cb
    sq_ind = min(1, sq)
    shared = sq_ind * cb
    return lin, sq, cb, sq_ind, shared


def classify_exact_species_14(k: int, j: int, ell: int, s: int, B: int) -> str:
    """#023 ExactSpecies_canonicalDefinitions.classify5Tuple."""
    j0 = j - s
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


# =============================================================================
# 3. Norm-Fiber r4(n) & High-Precision Catalan Constant G (Pure Stdlib)
# =============================================================================

def r4_divisor_sum(n: int) -> int:
    """r_4(n) = sum_{d | n} chi_{-4}(d)."""
    assert n >= 1
    total = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            total += chi4_int(d)
            q = n // d
            if q != d:
                total += chi4_int(q)
        d += 1
    return total


def catalan_constant_decimal(prec: int = 50, terms: int = 120) -> decimal.Decimal:
    """
    Compute Catalan's constant G = sum_{n >= 0} (-1)^n / (2n + 1)^2
    to high precision using Euler's series transformation:
      sum_{n >= 0} (-1)^n a_n = sum_{k >= 0} (Delta^k a_0) / 2^{k+1},
    where Delta^k a_0 = sum_{j=0}^k (-1)^j C(k, j) a_j.
    Pure stdlib Decimal arithmetic.
    """
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 20
        D = decimal.Decimal
        # Forward differences via in-place triangle (exact rational/high-prec Decimal)
        a = [D(1) / D((2 * n + 1) ** 2) for n in range(terms)]
        total = D(0)
        pow2 = D(2)
        cur = a
        for k in range(terms):
            total += cur[0] / pow2
            pow2 *= 2
            cur = [cur[i] - cur[i + 1] for i in range(len(cur) - 1)]
        return +total


# =============================================================================
# 4. Complex Gamma Anchor Theta_{Z[i]}(A) & Xi_{Z[i]}(s; A) (Re(A) > 0)
# =============================================================================

def gauss_legendre_nodes_weights(n: int = 16) -> Tuple[List[float], List[float]]:
    """Pure-stdlib Gauss-Legendre quadrature nodes and weights on [-1, 1]."""
    nodes: List[float] = []
    weights: List[float] = []
    m = (n + 1) // 2
    for i in range(m):
        # Initial Chebyshev-type guess
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p0 = 1.0
            p1 = x
            for k in range(2, n + 1):
                p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                p0, p1 = p1, p2
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        # Final derivative for weight
        p0 = 1.0
        p1 = x
        for k in range(2, n + 1):
            p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, p2
        dp = n * (x * p1 - p0) / (x * x - 1.0)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i != n - 1 - i:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights))
    return [p[0] for p in pairs], [p[1] for p in pairs]


GL16_X, GL16_W = gauss_legendre_nodes_weights(16)


def precompute_r4_table(k_max: int) -> List[int]:
    """O(k_max sqrt(k_max)) or sieve table for r_4(1..k_max) via lattice sum m^2 + n^2."""
    counts = [0] * (k_max + 1)
    lim = math.isqrt(k_max)
    for m in range(1, lim + 1):
        m2 = m * m
        max_n = math.isqrt(k_max - m2)
        for n in range(0, max_n + 1):
            counts[m2 + n * n] += 1
    return counts


def theta_zi(A: complex, r4_table: List[int]) -> complex:
    """
    Theta_{Z[i]}(A) = 1 + 4 * sum_{k >= 1} r_4(k) * exp(-pi * A * k), valid for Re(A) > 0.
    Uses early cutoff when exp(-pi * Re(A) * k) < 1e-18.
    """
    if A.real <= 0:
        raise ValueError(f"Re(A) must be > 0, got A={A}")
    decay = math.pi * A.real
    k_cut = min(len(r4_table) - 1, int(42.0 / decay) + 10)
    q = cmath.exp(-math.pi * A)
    q_pow = q
    acc = 0.0j
    for k in range(1, k_cut + 1):
        rk = r4_table[k]
        if rk:
            acc += rk * q_pow
        q_pow *= q
    return 1.0 + 4.0 * acc


def wave_zi(A: complex, r4_table: List[int]) -> complex:
    """W_{Z[i]}(A) = sum_{k >= 1} r_4(k) * exp(-pi * A * k) = (Theta_{Z[i]}(A) - 1) / 4."""
    if A.real <= 0:
        raise ValueError(f"Re(A) must be > 0, got A={A}")
    decay = math.pi * A.real
    k_cut = min(len(r4_table) - 1, int(42.0 / decay) + 10)
    q = cmath.exp(-math.pi * A)
    q_pow = q
    acc = 0.0j
    for k in range(1, k_cut + 1):
        rk = r4_table[k]
        if rk:
            acc += rk * q_pow
        q_pow *= q
    return acc


def xi_zi_anchored(
    s: complex,
    A: complex,
    r4_table: List[int],
    n_panels: int = 24,
) -> complex:
    """
    Complex-anchor split integral for Xi_{Z[i]}(s) = pi^{-s} Gamma(s) zeta_{Q(i)}(s):
      Xi_{Z[i]}(s; A) =
        A^s     * int_0^infty exp(s u)       W_{Z[i]}(A * exp(u)) du
      + A^{s-1} * int_0^infty exp((1 - s) u) W_{Z[i]}(exp(u) / A) du
      - (1/4) * (A^s / s + A^{s-1} / (1 - s))
    valid for all Re(A) > 0 (principal branch cmath.log(A)) and s not in {0, 1}.
    """
    if A.real <= 0:
        raise ValueError(f"Re(A) must be > 0, got A={A}")
    invA = 1.0 / A
    min_re = min(A.real, invA.real)
    # Upper limit u_max where pi * min_re * exp(u_max) >= 48
    u_max = math.log(max(math.e, 48.0 / (math.pi * min_re)))
    # Composite 16-pt Gauss-Legendre on [0, u_max]
    h = u_max / n_panels
    int1 = 0.0j
    int2 = 0.0j
    for p in range(n_panels):
        a = p * h
        b = (p + 1) * h
        mid = 0.5 * (a + b)
        half = 0.5 * (b - a)
        for xi, wi in zip(GL16_X, GL16_W):
            u = mid + half * xi
            eu = math.exp(u)
            w1 = wave_zi(A * eu, r4_table)
            w2 = wave_zi(invA * eu, r4_table)
            int1 += (half * wi) * cmath.exp(s * u) * w1
            int2 += (half * wi) * cmath.exp((1.0 - s) * u) * w2
    logA = cmath.log(A)
    A_s = cmath.exp(s * logA)
    A_sm1 = cmath.exp((s - 1.0) * logA)
    pole = -0.25 * (A_s / s + A_sm1 / (1.0 - s))
    return A_s * int1 + A_sm1 * int2 + pole


# =============================================================================
# 5. Verification & Honest Falsification Suite
# =============================================================================

def run_all_probes() -> None:
    print("=" * 78)
    print("DESIGN TEAM A PROBE: 2D GAUSSIAN Z[i] (D=4), OMEGA=2 HINGE & COMPLEX ANCHOR")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # Probe 1: GaussQRSignature (#130 lift), GUARD-44, !0, Dual-Clock pi^2 -> pi
    # -------------------------------------------------------------------------
    test_vals = [
        GaussInt(0, 0), GaussInt(1, 0), GaussInt(-1, 0), GaussInt(0, 1), GaussInt(0, -1),
        GaussInt(2, 1), GaussInt(-2, 1), GaussInt(3, -4), GaussInt(-5, -7),
        GaussInt(11, 8), GaussInt(-13, 17), GaussInt(1, 1), GaussInt(2, 0),
    ]
    n_qr_pairs = 0
    for a in test_vals:
        for b in test_vals:
            q, r = gauss_qr_signature(a, b)
            n_qr_pairs += 1
            if b == G_ZERO:
                assert (q, r) == (G_ZERO, G_ZERO)
            else:
                assert q * b + r == a
                assert 2 * r.norm_sq() <= b.norm_sq()
                # Exact half-open rotated Voronoi check
                rb = r * b.conj()
                D = b.norm_sq()
                assert -D <= 2 * rb.re < D and -D <= 2 * rb.im < D
                # Dual-clock pi^2 -> pi projection
                q2, r2 = gauss_qr_signature(a, b * b)
                qp, rp = gauss_qr_signature(r2, b)
                q1, r1 = gauss_qr_signature(a, b)
                assert q1 == q2 * b + qp and r1 == rp
                # Primary rep uniqueness check
                u, p = gauss_primary_decompose(a)
                assert u in GAUSS_UNITS and u * p == a
                if a != G_ZERO:
                    assert is_primary_q1(p)
    print(f"[PASS 1] GaussQRSignature & Dual-Clock (pi^2 -> pi) verified across {n_qr_pairs} pairs (incl. beta=0, negatives, unit edges).")

    # -------------------------------------------------------------------------
    # Probe 2: #012 T6-T8 Zero-Surplus Lift & Omega_G = 2 Hinge (2 <= N <= 500)
    # -------------------------------------------------------------------------
    MAX_N = 500
    primaries = all_primary_up_to_norm(MAX_N)
    primary_set = set(primaries)
    primary_primes = [z for z in primaries if is_gauss_prime_square_cutoff(z)]

    # Cross-check Square Cutoff vs classical Z[i] primality
    for z in primaries:
        if z.norm_sq() >= 2:
            assert is_gauss_prime_square_cutoff(z) == is_gauss_prime_classical(z)

    checked_alphas = 0
    omega2_count = 0
    for alpha in primaries:
        if alpha.norm_sq() < 2:
            continue
        checked_alphas += 1
        exps = factor_primary_gauss(alpha, primary_primes)
        omega_small = len(exps)
        big_omega = sum(exps.values())
        tau_g = 1
        for e in exps.values():
            tau_g *= (e + 1)

        proper_fms = {
            d for d in primaries
            if 1 < d.norm_sq() < alpha.norm_sq() and gauss_divides(d, alpha)
        }
        proper_pms = {d for d in proper_fms if is_gauss_prime_square_cutoff(d)}
        sigma0 = len(proper_fms) - len(proper_pms)

        # T7
        assert len(proper_fms) + 2 == tau_g
        is_pr = is_gauss_prime_square_cutoff(alpha)
        assert (len(proper_fms) == 0) == is_pr

        # T6 & T8
        if not is_pr:
            assert len(proper_pms) == omega_small
            assert sigma0 + 2 + omega_small == tau_g
            assert (sigma0 == 0) == (big_omega == 2)
            if big_omega == 2:
                omega2_count += 1

    print(f"[PASS 2] #012 T6-T8 Zero-Surplus Lift verified for all {checked_alphas} primary Z[i] with 2 <= N(alpha) <= {MAX_N} ({omega2_count} at Omega_G = 2).")

    # Explicit rational examples across Omega_G = 2 hinge
    print("  Rational primes & semiprimes across the Omega_G = 2 hinge:")
    rational_probes = [
        (2, "ramified p=2"),
        (5, "split p=5 (1 mod 4)"),
        (13, "split p=13 (1 mod 4)"),
        (3, "inert q=3 (3 mod 4)"),
        (7, "inert q=7 (3 mod 4)"),
        (9, "inert^2 3*3"),
        (21, "inert*inert 3*7"),
        (6, "ramified*inert 2*3"),
        (15, "split*inert 5*3"),
        (65, "split*split 5*13"),
    ]
    for m, label in rational_probes:
        if m * m <= MAX_N:
            z = GaussInt(m, 0)
            exps = factor_primary_gauss(z, primary_primes)
            big_om = sum(exps.values())
            sm_om = len(exps)
            fms = [d for d in primaries if 1 < d.norm_sq() < z.norm_sq() and gauss_divides(d, z)]
            pms = [d for d in fms if is_gauss_prime_square_cutoff(d)]
            sig0 = len(fms) - len(pms)
            fac_str = " * ".join(f"{pi}^{e}" if e > 1 else f"{pi}" for pi, e in exps.items())
            print(f"    n={m:2d} ({label:22s}): Omega_G={big_om}, omega_G={sm_om}, Sigma_0={sig0:2d} | {fac_str}")
        else:
            # Factor m=65 explicitly with primary primes up to 65
            z = GaussInt(m, 0)
            p65 = [w for w in all_primary_up_to_norm(65) if is_gauss_prime_square_cutoff(w)]
            exps = factor_primary_gauss(z, p65)
            big_om = sum(exps.values())
            sm_om = len(exps)
            fac_str = " * ".join(f"{pi}^{e}" if e > 1 else f"{pi}" for pi, e in exps.items())
            print(f"    n={m:2d} ({label:22s}): Omega_G={big_om}, omega_G={sm_om}, Sigma_0>0  | {fac_str}")

    # -------------------------------------------------------------------------
    # Probe 3: 14 Gaussian Exact Species, Sub-Cubic Rough Collapse, r4(n), Catalan G
    # -------------------------------------------------------------------------
    species_counts: Dict[str, int] = {}
    for alpha in primaries:
        exps = factor_primary_gauss(alpha, primary_primes)
        k = j = ell = s = B = 0
        for e in exps.values():
            lin, sq, cb, sqi, sh = prime_ex_registers(e)
            k += lin
            j += sqi
            ell += cb
            s += sh
            B += sq
        j0 = j - s
        assert k + j0 + ell == len(exps)
        assert k + 2 * B + 3 * ell == sum(exps.values())
        sp = classify_exact_species_14(k, j, ell, s, B)
        species_counts[sp] = species_counts.get(sp, 0) + 1

    assert sum(species_counts.values()) == len(primaries)
    # Sub-cubic rough collapse check: M = 8 -> M^3 = 512 > 500
    M = 8
    rough_composites = 0
    for alpha in primaries:
        if alpha.norm_sq() < 2 or is_gauss_prime_square_cutoff(alpha):
            continue
        exps = factor_primary_gauss(alpha, primary_primes)
        if all(pi.norm_sq() > M for pi in exps):
            rough_composites += 1
            big_om = sum(exps.values())
            assert big_om == 2
            k = sum(prime_ex_registers(e)[0] for e in exps.values())
            j = sum(prime_ex_registers(e)[3] for e in exps.values())
            ell = sum(prime_ex_registers(e)[2] for e in exps.values())
            s = sum(prime_ex_registers(e)[4] for e in exps.values())
            B = sum(prime_ex_registers(e)[1] for e in exps.values())
            sp = classify_exact_species_14(k, j, ell, s, B)
            assert sp in ("SQ_A", "P_B")

    print(f"[PASS 3a] 14 Gaussian Exact Species partition {len(primaries)} primary Z[i] (1 <= N <= {MAX_N}); {rough_composites} rough composites (N(pi)>{M}, N<{M**3}) collapse 100% onto {{SQ_A, P_B}} (Omega_G=2).")
    print("  Species counts (N <= 500):", ", ".join(f"{k}:{v}" for k, v in sorted(species_counts.items())))

    # Norm-fiber count r4(n) = sum_{d|n} chi_{-4}(d)
    r4_lattice = precompute_r4_table(MAX_N)
    for n in range(1, MAX_N + 1):
        assert r4_lattice[n] == r4_divisor_sum(n)
    G_dec = catalan_constant_decimal(prec=50, terms=140)
    G = float(G_dec)
    target_density = 6.0 / (math.pi ** 2 * G)

    # Check Euler partial product for 1 / zeta_{Q(i)}(2) up to N(pi) <= 5000
    p5000 = [z for z in all_primary_up_to_norm(5000) if is_gauss_prime_square_cutoff(z)]
    euler_inv_z2 = 1.0
    hp_val = 1.0
    hq_val = 1.0
    for pi in p5000:
        nrm = pi.norm_sq()
        z_pi = 1.0 / nrm
        euler_inv_z2 *= (1.0 - z_pi * z_pi)
        hp_val *= (1.0 + z_pi)
        hq_val *= 1.0 / (1.0 - z_pi * z_pi)
    # Also check exact squarefree count in N <= 500
    sqf_count = sum(1 for a in primaries if all(e == 1 for e in factor_primary_gauss(a, primary_primes).values()))
    print(f"[PASS 3b] Norm-fiber count #{'{primary : N=n}'} == r_4(n) exact for ALL 1 <= n <= {MAX_N}.")
    print(f"  Catalan G (50-digit) = {str(G_dec)[:28]}...")
    print(f"  1/zeta_{{Q(i)}}(2) = 6/(pi^2 G) = {target_density:.10f}; Euler prod (N(pi)<=5000) = {euler_inv_z2:.10f} (err={abs(euler_inv_z2 - target_density):.2e})")
    print(f"  Squarefree primary Z[i] (1 <= N <= {MAX_N}): {sqf_count}/{len(primaries)} = {sqf_count/len(primaries):.6f} vs 6/(pi^2 G) = {target_density:.6f}")

    # -------------------------------------------------------------------------
    # Probe 4: Theta_{Z[i]}(1/A) = A * Theta_{Z[i]}(A) and Xi_{Z[i]}(s; A) Invariance
    # -------------------------------------------------------------------------
    r4_big = precompute_r4_table(20000)
    anchors = [
        1.0 + 0.0j,
        0.7 + 0.5j,
        1.3 - 0.8j,
        0.4 + 0.9j,
        2.1 + 1.7j,
    ]
    max_theta_err = 0.0
    for A in anchors:
        lhs = theta_zi(1.0 / A, r4_big)
        rhs = A * theta_zi(A, r4_big)
        err = abs(lhs - rhs)
        max_theta_err = max(max_theta_err, err)
        assert err < 1e-12
    print(f"[PASS 4a] Modular inversion Theta_{{Z[i]}}(1/A) = A * Theta_{{Z[i]}}(A) verified across {len(anchors)} complex anchors (max_err = {max_theta_err:.2e}).")

    s_points = [
        2.0 + 0.0j,                     # exact value G / 6
        0.5 + 14.134725141734693j,      # 1st Riemann zeta zero (Xi must vanish!)
        0.5 + 6.020948904697597j,       # 1st L(s, chi_{-4}) zero (Xi must vanish!)
        0.7 + 3.2j,                     # off-line generic complex point
    ]
    max_xi_drift = 0.0
    max_fe_err = 0.0
    for s in s_points:
        vals = [xi_zi_anchored(s, A, r4_big) for A in anchors]
        ref = vals[0]
        drift = max(abs(v - ref) for v in vals)
        max_xi_drift = max(max_xi_drift, drift)
        fe_val = xi_zi_anchored(1.0 - s, 1.0 / anchors[1], r4_big)
        fe_err = abs(ref - fe_val)
        max_fe_err = max(max_fe_err, fe_err)
        print(f"  s = {s}: Xi = {ref.real:+.12e} {ref.imag:+.12e}j | anchor_drift = {drift:.2e} | FE_err = {fe_err:.2e}")
        assert drift < 1e-11
        assert fe_err < 1e-11
    # Check exact s = 2 value against G / 6
    s2_err = abs(xi_zi_anchored(2.0 + 0.0j, anchors[1], r4_big) - (G / 6.0))
    assert s2_err < 1e-13
    print(f"[PASS 4b] Exact s=2 check: |Xi_{{Z[i]}}(2; 0.7+0.5i) - G/6| = {s2_err:.2e}; max anchor drift = {max_xi_drift:.2e}, max FE err = {max_fe_err:.2e}.")

    # -------------------------------------------------------------------------
    # Probe 5: Honest Falsification Probes (Re(A) -> 0^+ Boundary & High-t Phase Steering)
    # -------------------------------------------------------------------------
    print("-" * 78)
    print("HONEST FALSIFICATION PROBES (Boundary Failures & Formal Guardrails):")

    # 5a. Imaginary-axis cusp blowup Re(A) -> 0^+ at A = eps + 2i
    print("  [Falsification 5a] Imaginary-axis cusp blowup as Re(A) -> 0^+ at A = eps + 2i:")
    for eps in [0.5, 0.1, 0.02, 0.005]:
        A_cusp = eps + 2.0j
        # At A = eps + 2i, exp(-pi*(eps + 2i)*k) = exp(-pi*eps*k) since k is integer
        val = theta_zi(A_cusp, r4_big)
        print(f"    eps={eps:5.3f}: |Theta_{{Z[i]}}(eps+2i)| = {abs(val):10.4f}  (eps * |Theta| = {eps * abs(val):.6f}, exact limit = 1.0)")

    # 5b. High-t catastrophic cancellation: A=1.0 vs right-sign (+0.42*pi, +0.45*pi) vs wrong-sign (-0.42*pi)
    print("  [Falsification 5b] High-t phase-steering at s = 0.5 + i*t (A=1.0 vs arg(A)=+0.42/+0.45*pi vs -0.42*pi):")
    for t_val in [10.0, 18.0, 30.0, 45.0]:
        s_hi = 0.5 + 1j * t_val
        val_1 = xi_zi_anchored(s_hi, 1.0 + 0.0j, r4_big, n_panels=36)
        A_g1 = cmath.rect(1.0, +0.42 * math.pi)
        A_g2 = cmath.rect(1.0, +0.45 * math.pi)
        A_bad = cmath.rect(1.0, -0.42 * math.pi)
        val_g1 = xi_zi_anchored(s_hi, A_g1, r4_big, n_panels=36)
        val_g2 = xi_zi_anchored(s_hi, A_g2, r4_big, n_panels=36)
        val_bad = xi_zi_anchored(s_hi, A_bad, r4_big, n_panels=36)
        rel_1_vs_g1 = abs(val_1 - val_g1) / max(1e-30, abs(val_g1))
        rel_g1_vs_g2 = abs(val_g1 - val_g2) / max(1e-30, abs(val_g1))
        rel_bad = abs(val_bad - val_g1) / max(1e-30, abs(val_g1))
        print(f"    t={t_val:5.1f}: |Xi(g1)|={abs(val_g1):.3e} | steer_rel_diff={rel_g1_vs_g2:.2e} | A=1_rel_err={rel_1_vs_g1:.2e} | bad_rel_err={rel_bad:.2e}")

    print("=" * 78)
    print("ALL DESIGN TEAM A PROBES COMPLETED CLEANLY.")


if __name__ == "__main__":
    run_all_probes()
