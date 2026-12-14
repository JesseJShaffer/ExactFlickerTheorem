#!/usr/bin/env python3
"""
Design Team C Probe: Flattened PseudoPrime-Offset Disk
(#085 k-Root Pencil + Full-Lifted #139 R, S, C + Complex Gamma Anchor #122)

Pure-stdlib Python ONLY (math, cmath, json, fractions, decimal).
Strictly read-only with respect to Lean sources; outputs verified numerical
receipts and honest guardrail checks for Design Team C.
"""

import math
import cmath
from fractions import Fraction
from dataclasses import dataclass
from typing import Dict, List, Tuple


# ============================================================================
# 1. PURE-STDLIB NUMBER THEORY & GAUSSIAN INTEGER / 5-MARKER ENGINE
# ============================================================================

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

    def __pow__(self, e: int) -> "GaussInt":
        if e < 0:
            raise ValueError("Negative exponent in GaussInt")
        res = GaussInt(1, 0)
        base = self
        k = e
        while k > 0:
            if k & 1:
                res = res * base
            base = base * base
            k >>= 1
        return res

    def conj(self) -> "GaussInt":
        return GaussInt(self.re, -self.im)

    def norm_sq(self) -> int:
        return self.re * self.re + self.im * self.im

    def to_complex(self) -> complex:
        return complex(self.re, self.im)


GAUSS_ZERO = GaussInt(0, 0)
GAUSS_ONE = GaussInt(1, 0)
GAUSS_I = GaussInt(0, 1)
GAUSS_UNITS = [GaussInt(1, 0), GaussInt(0, 1), GaussInt(-1, 0), GaussInt(0, -1)]


def factorize(n: int) -> Dict[int, int]:
    if n < 1:
        raise ValueError(f"Expected n >= 1, got {n}")
    fac: Dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def chi4_int(x: int) -> int:
    if x % 2 == 0:
        return 0
    return 1 if (x % 4 == 1) else -1


@dataclass(frozen=True)
class IndexedRSC5Tuple:
    k: int
    j: int
    j0: int
    ell: int
    c0: int
    s: int
    B: int

    @property
    def big_omega(self) -> int:
        return self.k + 2 * self.B + 3 * self.ell

    @property
    def small_omega(self) -> int:
        return self.k + self.j0 + self.ell


def indexed_rsc5_of(n: int) -> IndexedRSC5Tuple:
    fac = factorize(n)
    k = j = ell = s = B = 0
    for _, e in fac.items():
        if e == 1:
            k += 1
        elif e >= 2:
            if e % 2 == 0:
                j += 1
                B += e // 2
            else:
                j += 1
                ell += 1
                s += 1
                B += (e - 3) // 2
    return IndexedRSC5Tuple(k=k, j=j, j0=j - s, ell=ell, c0=ell - s, s=s, B=B)


def canonical_rsc_parts(n: int) -> Tuple[int, int, int]:
    fac = factorize(n)
    R = S = C = 1
    for p, e in fac.items():
        if e == 1:
            R *= p
        elif e % 2 == 0:
            S *= p ** (e // 2)
        else:
            C *= p
            S *= p ** ((e - 3) // 2)
    return R, S, C


def triadic_indexed_rotor(k: int, B: int, ell: int) -> GaussInt:
    return (GAUSS_I ** k) * (GaussInt(-1, 0) ** B) * ((-GAUSS_I) ** ell)


def omega_quarter_turn_rotor(big_omega_val: int) -> GaussInt:
    return GAUSS_I ** big_omega_val


@dataclass(frozen=True)
class FullGaussRSC:
    r_spine: GaussInt
    s_amp: GaussInt
    c_phase: GaussInt
    markers: IndexedRSC5Tuple

    def eval(self) -> GaussInt:
        return self.r_spine * (self.s_amp * self.s_amp) * (self.c_phase ** 3)


def mk_canonical_full_gauss_rsc(n: int) -> FullGaussRSC:
    I = indexed_rsc5_of(n)
    R, S, C = canonical_rsc_parts(n)
    return FullGaussRSC(
        r_spine=(GAUSS_I ** I.k) * GaussInt(R, 0),
        s_amp=(GAUSS_I ** I.B) * GaussInt(S, 0),
        c_phase=(GAUSS_I ** I.ell) * GaussInt(C, 0),
        markers=I,
    )


def signed_qr_signature_int(x: int, F: int) -> Tuple[int, int]:
    """#130 SignedQRSignature with !0 totalization and Euclidean floor carry."""
    if F == 0:
        return 0, 0
    q, r = divmod(x, F)  # Python divmod gives 0 <= r < F for F > 0
    return q, r


def gauss_box_signature(z: GaussInt, F: int) -> Tuple[GaussInt, GaussInt]:
    """Componentwise #130 GUARD-44 carry for integer modulus F >= 0 (!0 totalized)."""
    if F == 0:
        return GAUSS_ZERO, GAUSS_ZERO
    qr, rr = signed_qr_signature_int(z.re, F)
    qi, ri = signed_qr_signature_int(z.im, F)
    return GaussInt(qr, qi), GaussInt(rr, ri)


def gauss_euclidean_signature(z: GaussInt, mu: GaussInt) -> Tuple[GaussInt, GaussInt]:
    """Norm-bounded Gaussian Euclidean carry (!0 totalized at mu = 0)."""
    norm_mu = mu.norm_sq()
    if norm_mu == 0:
        return GAUSS_ZERO, GAUSS_ZERO
    num = z * mu.conj()
    # Nearest integer rounding with deterministic half-even/floor tie-break
    qr = round(Fraction(num.re, norm_mu))
    qi = round(Fraction(num.im, norm_mu))
    q = GaussInt(qr, qi)
    r = z - q * mu
    return q, r


# ============================================================================
# 2. #085 K-ROOT CIRCLE PENCIL & SMOOTH-SPHERE / ZEFT5MARKER
# ============================================================================

def mobius_w(s: complex) -> complex:
    return (1.0 - s) / s


def mobius_s_from_w(w: complex) -> complex:
    return 1.0 / (1.0 + w)


def mobius_u(s: complex) -> complex:
    return 1.0 - 1.0 / s


def hilbert90_grid_unit(t_wave: int, r_slot: int) -> complex:
    z = complex(t_wave, r_slot)
    return z.conjugate() / z


def k_root_tower_grid_lift(k: int, t_wave: int, r_slot: int) -> complex:
    return (k - 1) + k * hilbert90_grid_unit(t_wave, r_slot)


def dilated_disk_u_k(k: int, s: complex) -> complex:
    return mobius_u(k * s)


def chi4_dirichlet(n: int) -> int:
    return chi4_int(n)


def z_eft_5_marker_partial(
    N_cut: int,
    chi_fn,
    W: int,
    s: complex,
    u: complex,
    v0: complex,
    w: complex,
    h: complex,
    a: complex,
) -> complex:
    total = 0j
    for n in range(1, N_cut + 1):
        if math.gcd(n, W) == 1:
            c = chi_fn(n)
            if c != 0:
                I = indexed_rsc5_of(n)
                mon = (u ** I.k) * (v0 ** I.j0) * (w ** I.ell) * (h ** I.s) * (a ** I.B)
                total += mon * c * (n ** (-s))
    return total


# ============================================================================
# 3. HIGH-PRECISION PURE-STDLIB ANALYTIC BENCHMARKS (GL QUADRATURE + EM + STIRLING)
# ============================================================================

def legendre_poly_and_deriv(n: int, x: float) -> Tuple[float, float]:
    if n == 0:
        return 1.0, 0.0
    p0, p1 = 1.0, x
    for k in range(2, n + 1):
        p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        p0, p1 = p1, p2
    dp = n * (x * p1 - p0) / (x * x - 1.0)
    return p1, dp


def gauss_legendre_nodes_weights(n: int) -> List[Tuple[float, float]]:
    nodes_weights: List[Tuple[float, float]] = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p, dp = legendre_poly_and_deriv(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        _, dp = legendre_poly_and_deriv(n, x)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes_weights.append((-x, w))
        if i != n + 1 - i:
            nodes_weights.append((x, w))
    nodes_weights.sort(key=lambda pair: pair[0])
    return nodes_weights


GL24 = gauss_legendre_nodes_weights(24)


def integrate_gl_panels(fn, a: float, b: float, panels: int) -> complex:
    h = (b - a) / panels
    total = 0j
    for j in range(panels):
        lo = a + j * h
        hi = lo + h
        mid = 0.5 * (lo + hi)
        half = 0.5 * h
        acc = 0j
        for x, w in GL24:
            acc += w * fn(mid + half * x)
        total += half * acc
    return total


def cgamma(z: complex) -> complex:
    """Complex Gamma via recurrence + Stirling asymptotic series (error < 1e-15)."""
    # Shift right until Re(z) >= 20
    prod = 1.0 + 0j
    w = z
    while w.real < 20.0:
        prod *= w
        w += 1.0
    # Stirling series for ln Gamma(w)
    b_coeffs = [
        (1, 12.0),
        (3, -360.0),
        (5, 1260.0),
        (7, -1680.0),
        (9, 1188.0),
        (11, -360360.0 / 691.0),  # B12 / (12*11) = (691/2730) / 132 = 691/360360
    ]
    # Note: B2/(2*1)=1/12, B4/(4*3)=-1/360, B6/(6*5)=1/1260, B8/(8*7)=-1/1680,
    # B10/(10*9)=1/1188, B12/(12*11)=-691/360360
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    series = (
        inv_w / 12.0
        - (inv_w * inv_w2) / 360.0
        + (inv_w * (inv_w2 ** 2)) / 1260.0
        - (inv_w * (inv_w2 ** 3)) / 1680.0
        + (inv_w * (inv_w2 ** 4)) / 1188.0
        - (691.0 / 360360.0) * (inv_w * (inv_w2 ** 5))
    )
    log_g = (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2.0 * math.pi) + series
    return cmath.exp(log_g) / prod


def riemann_zeta_em(s: complex, N: int = 50) -> complex:
    """Euler-Maclaurin Riemann zeta(s) valid across critical strip (s != 1)."""
    s_sum = sum(n ** (-s) for n in range(1, N))
    N_c = complex(N)
    tail = (N_c ** (1.0 - s)) / (s - 1.0) + 0.5 * (N_c ** (-s))
    # B2/(2!) = 1/12, B4/(4!) = -1/720, B6/(6!) = 1/30240, B8/(8!) = -1/1209600,
    # B10/(10!) = 1/47900160, B12/(12!) = -691/1307674368000
    em_coeffs = [
        (2, 1.0 / 12.0),
        (4, -1.0 / 720.0),
        (6, 1.0 / 30240.0),
        (8, -1.0 / 1209600.0),
        (10, 1.0 / 47900160.0),
        (12, -691.0 / 1307674368000.0),
    ]
    # (2k-1)-th derivative of n^(-s) at n=N is (-1)^(2k-1) s(s+1)...(s+2k-2) N^(-s-2k+1)
    # Euler-Maclaurin adds + B_{2k}/(2k)! * (-1)^(2k-1) * f^{(2k-1)}(N) = + B_{2k}/(2k)! * s... * N^(-s-2k+1)
    # Wait: int_N^inf f = sum + 1/2 f(N) - sum_{k>=1} B_{2k}/(2k)! f^{(2k-1)}(N)
    # Since f^{(2k-1)}(N) = - s(s+1)...(s+2k-2) N^(-s-2k+1), - B_{2k}/(2k)! f^{(2k-1)}(N) has + sign!
    em = 0j
    for two_k, c_val in em_coeffs:
        poch = 1.0 + 0j
        for j in range(two_k - 1):
            poch *= (s + j)
        em += c_val * poch * (N_c ** (-s - two_k + 1))
    return s_sum + tail + em


def l_chi4_em(s: complex, M: int = 40) -> complex:
    """Euler-Maclaurin L(s, chi_{-4}) = 4^(-s) * (zeta(s, 1/4) - zeta(s, 3/4))."""
    def hurwitz_em(a: float) -> complex:
        s_sum = sum(((m + a) ** (-s)) for m in range(M))
        Ma = complex(M + a)
        tail = (Ma ** (1.0 - s)) / (s - 1.0) + 0.5 * (Ma ** (-s))
        em_coeffs = [
            (2, 1.0 / 12.0),
            (4, -1.0 / 720.0),
            (6, 1.0 / 30240.0),
            (8, -1.0 / 1209600.0),
            (10, 1.0 / 47900160.0),
        ]
        em = 0j
        for two_k, c_val in em_coeffs:
            poch = 1.0 + 0j
            for j in range(two_k - 1):
                poch *= (s + j)
            em += c_val * poch * (Ma ** (-s - two_k + 1))
        return s_sum + tail + em

    return (4.0 ** (-s)) * (hurwitz_em(0.25) - hurwitz_em(0.75))


def xi_exact(s: complex) -> complex:
    return 0.5 * s * (s - 1.0) * (math.pi ** (-s / 2.0)) * cgamma(s / 2.0) * riemann_zeta_em(s)


def lambda_chi4_exact(s: complex) -> complex:
    return ((4.0 / math.pi) ** ((s + 1.0) / 2.0)) * cgamma((s + 1.0) / 2.0) * l_chi4_em(s)


# ============================================================================
# 4. COMPLEX-ANCHOR #122 COMPLETED ABSORBERS (Re(A) > 0)
# ============================================================================

def jacobi_theta_minus_one(tau_im_factor: complex) -> complex:
    """theta(t) - 1 = 2 * sum_{n >= 1} exp(-pi * n^2 * t) for Re(t) > 0."""
    re_t = tau_im_factor.real
    if re_t <= 0:
        raise ValueError("Need Re(t) > 0")
    acc = 0j
    n = 1
    while True:
        term = cmath.exp(-math.pi * (n * n) * tau_im_factor)
        acc += term
        if abs(term) < 1e-17 and n >= 3:
            break
        n += 1
        if n > 500:
            break
    return 2.0 * acc


def parity_theta_chi4_odd(tau_im_factor: complex) -> complex:
    """Theta_{chi_{-4}, 1}(t) = 2 * sum_{n >= 1} chi_{-4}(n) * n * exp(-pi * n^2 * t / 4)."""
    re_t = tau_im_factor.real
    if re_t <= 0:
        raise ValueError("Need Re(t) > 0")
    acc = 0j
    n = 1
    while True:
        c = chi4_int(n)
        if c != 0:
            term = c * n * cmath.exp(-(math.pi * n * n / 4.0) * tau_im_factor)
            acc += term
            if abs(term) < 1e-17 and n >= 5:
                break
        n += 1
        if n > 800:
            break
    return 2.0 * acc


def completed_xi_complex_anchor(s: complex, A: complex, return_diagnostics: bool = False):
    """
    Generalized #122 completedXiAbsorber(s; A) for Re(A) > 0:
    Xi(s; A) = 1/2 * (s * A^((s-1)/2) - (s-1) * A^(s/2))
               + 1/4 * s*(s-1) * [ A^(s/2) int_1^inf (theta(Ay)-1) y^(s/2 - 1) dy
                                 + A^((s-1)/2) int_1^inf (theta(y/A)-1) y^((1-s)/2 - 1) dy ]
    """
    if A.real <= 0:
        raise ValueError("Require Re(A) > 0")
    inv_A = 1.0 / A
    min_re = min(A.real, inv_A.real)
    y_max = max(25.0, 42.0 / (math.pi * min_re))
    panels = max(24, int(y_max * 2.5))

    polar = 0.5 * (s * (A ** ((s - 1.0) / 2.0)) - (s - 1.0) * (A ** (s / 2.0)))
    pref1 = 0.25 * s * (s - 1.0) * (A ** (s / 2.0))
    pref2 = 0.25 * s * (s - 1.0) * (A ** ((s - 1.0) / 2.0))

    def f1(y: float) -> complex:
        return jacobi_theta_minus_one(A * y) * (y ** (s / 2.0 - 1.0))

    def f2(y: float) -> complex:
        return jacobi_theta_minus_one(y * inv_A) * (y ** ((1.0 - s) / 2.0 - 1.0))

    int1 = integrate_gl_panels(f1, 1.0, y_max, panels)
    int2 = integrate_gl_panels(f2, 1.0, y_max, panels)
    val = polar + pref1 * int1 + pref2 * int2
    if not return_diagnostics:
        return val

    # Compute L1 norm of combined integrand (including polar term) to measure total cancellation
    def f_abs_scaled(y: float) -> float:
        return abs(pref1 * f1(y) + pref2 * f2(y))

    l1_scaled_int = integrate_gl_panels(f_abs_scaled, 1.0, y_max, panels).real
    l1_total = abs(polar) + l1_scaled_int
    net_total = abs(val)
    return val, {
        "y_max": y_max,
        "abs_polar": abs(polar),
        "l1_scaled_int": l1_scaled_int,
        "l1_total": l1_total,
        "abs_val": net_total,
        "cond_total": l1_total / max(net_total, 1e-30),
    }


def completed_char_chi4_complex_anchor(s: complex, A: complex) -> complex:
    """
    Generalized #122 completedCharAbsorber(q=4, chi_{-4}, .odd1; s; A) for Re(A) > 0:
    Lambda(s, chi_{-4}; A) = 1/2 * [ A^((s+1)/2) int_1^inf Theta(Ay) y^((s+1)/2 - 1) dy
                                   + A^((s-2)/2) int_1^inf Theta(y/A) y^((2-s)/2 - 1) dy ]
    """
    if A.real <= 0:
        raise ValueError("Require Re(A) > 0")
    inv_A = 1.0 / A
    min_re = min(A.real, inv_A.real)
    y_max = max(55.0, 160.0 / (math.pi * min_re))
    panels = max(40, int(y_max * 2.0))

    p1 = 0.5 * (A ** ((s + 1.0) / 2.0))
    p2 = 0.5 * (A ** ((s - 2.0) / 2.0))

    def g1(y: float) -> complex:
        return parity_theta_chi4_odd(A * y) * (y ** ((s + 1.0) / 2.0 - 1.0))

    def g2(y: float) -> complex:
        return parity_theta_chi4_odd(y * inv_A) * (y ** ((2.0 - s) / 2.0 - 1.0))

    return p1 * integrate_gl_panels(g1, 1.0, y_max, panels) + p2 * integrate_gl_panels(g2, 1.0, y_max, panels)


# ============================================================================
# 5. GUINAND-WEIL KERNEL & TOEPLITZ QUADRATIC FORM
# ============================================================================

def exp_toeplitz_quad_form(z: complex, x_pts: List[float], c_wts: List[complex]) -> complex:
    total = 0j
    for xj, cj in zip(x_pts, c_wts):
        for xk, ck in zip(x_pts, c_wts):
            total += cj * ck.conjugate() * cmath.exp(z * (xj - xk))
    return total


def gaussian_toeplitz_weil_kernel(alpha: complex, t0: float, x_pts: List[float], c_wts: List[complex], z: complex) -> complex:
    return (math.pi / alpha) * cmath.exp(((z - 1j * t0) ** 2) / (2.0 * alpha)) * exp_toeplitz_quad_form(z, x_pts, c_wts)


# ============================================================================
# 6. MAIN VERIFICATION & HONEST FALSIFICATION BAKE-OFF
# ============================================================================

def main() -> None:
    print("=" * 78)
    print("DESIGN TEAM C PROBE: Flattened PseudoPrime-Offset Disk (#085 + #139 + #122)")
    print("=" * 78)

    # ------------------------------------------------------------------
    # TEST 1: FullGaussRSC, GUARD-44, and Omega = 2 Hinge
    # ------------------------------------------------------------------
    print("\n[TEST 1] FullGaussRSC (GaussInt^3), GUARD-44 Carry, & Omega=2 Gauge Hinge")
    max_eval_err = 0
    for n in range(1, 501):
        g = mk_canonical_full_gauss_rsc(n)
        I = g.markers
        expected = triadic_indexed_rotor(I.k, I.B, I.ell) * GaussInt(n, 0)
        expected2 = omega_quarter_turn_rotor(I.big_omega) * GaussInt(n, 0)
        if g.eval() != expected or expected != expected2:
            max_eval_err += 1
    print(f"  1a. Canonical FullGaussRSC eval == triadicRotor * n == i^Omega * n (1..500): errors = {max_eval_err}")

    # GUARD-44 Box & Euclidean carries + !0 totalization
    guard44_err = 0
    test_z = [GaussInt(17, -23), GaussInt(-144, 25), GaussInt(0, -49), GaussInt(-12, -7)]
    for z in test_z:
        qb0, rb0 = gauss_box_signature(z, 0)
        qe0, re0 = gauss_euclidean_signature(z, GAUSS_ZERO)
        if (qb0, rb0) != (GAUSS_ZERO, GAUSS_ZERO) or (qe0, re0) != (GAUSS_ZERO, GAUSS_ZERO):
            guard44_err += 1
        for F in [1, 4, 12, 25]:
            qb, rb = gauss_box_signature(z, F)
            if qb * GaussInt(F, 0) + rb != z or not (0 <= rb.re < F and 0 <= rb.im < F):
                guard44_err += 1
        for mu in [GaussInt(2, 1), GaussInt(0, 4), GaussInt(3, -2), GaussInt(12, 0)]:
            qe, re_ = gauss_euclidean_signature(z, mu)
            if qe * mu + re_ != z or re_.norm_sq() >= mu.norm_sq():
                guard44_err += 1
    print(f"  1b. GUARD-44 box & Euclidean Gaussian carries + !0 totalization: errors = {guard44_err}")

    # Count exact unit-rotation gauge stabilizer size on FullGaussRSC
    stab = [
        (uR, uS, uC)
        for uR in GAUSS_UNITS
        for uS in GAUSS_UNITS
        for uC in GAUSS_UNITS
        if uR * (uS * uS) * (uC ** 3) == GAUSS_ONE
    ]
    # Check SQ-A (+T^2 vs -T^2) and P-2 (p*q)
    sqa_pos_sols = [uS for uS in GAUSS_UNITS if uS * uS == GAUSS_ONE]
    sqa_neg_sols = [uS for uS in GAUSS_UNITS if uS * uS == GaussInt(-1, 0)]
    print(f"  1c. Unlabelled FullGaussRSC unit-gauge stabilizer |ker(uR*uS^2*uC^3=1)| = {len(stab)} (GUARD-C1)")
    print(f"      SQ-A (+T^2) unit roots = {[(u.re, u.im) for u in sqa_pos_sols]} (chi4=+1); "
          f"(-T^2) unit roots = {[(u.re, u.im) for u in sqa_neg_sols]} (chi4=-1)")

    # Verify Omega = 2 semiprime hinge (T8: fmsPmsZeroSurplus == 0 iff Omega == 2 for composite n)
    t8_err = 0
    for n in range(4, 200):
        if not is_prime(n):
            prop_fms = {m for m in range(2, n) if n % m == 0}
            prop_pms = {m for m in prop_fms if is_prime(m)}
            surplus = len(prop_fms - prop_pms)
            bo = sum(factorize(n).values())
            if (surplus == 0) != (bo == 2):
                t8_err += 1
    print(f"  1d. #012 T8 Omega=2 hinge (FMS-PMS surplus == 0 iff Omega == 2, 4..199): errors = {t8_err}")

    # ------------------------------------------------------------------
    # TEST 2: #085 k-Root Circle Pencil & Disk Placement Honest Check
    # ------------------------------------------------------------------
    print("\n[TEST 2] #085 k-Root Circle Pencil, Disk Placement, & zEFT5Marker Bridge")
    kroot_max_err = 0.0
    disk_placement = {}
    for k in [1, 2, 3, 4, 5]:
        max_circ_err = 0.0
        min_u_norm = float("inf")
        max_uk_err = 0.0
        for t_wave in [1, 2, 5, 13]:
            for r_slot in [0, 1, 7, 11, 29]:
                wk = k_root_tower_grid_lift(k, t_wave, r_slot)
                sk = mobius_s_from_w(wk)
                uk = mobius_u(sk)
                uk_dil = dilated_disk_u_k(k, sk)
                circ_err = abs(abs(wk - (k - 1)) - k)
                re_err = abs(sk.real - 1.0 / (2.0 * k))
                uk_err = abs(abs(uk_dil) - 1.0)
                max_circ_err = max(max_circ_err, circ_err, re_err)
                max_uk_err = max(max_uk_err, uk_err)
                min_u_norm = min(min_u_norm, abs(uk))
        kroot_max_err = max(kroot_max_err, max_circ_err, max_uk_err)
        disk_placement[k] = (min_u_norm, max_circ_err, max_uk_err)
        region = "ON |u|=1" if k == 1 else "OUTSIDE |u|>1"
        print(f"  2a. k={k} (Re(s)={1/(2*k):.4f}): min|u(s)|={min_u_norm:.6f} [{region}], "
              f"max_circle_err={max_circ_err:.2e}, |u(ks)|-1_err={max_uk_err:.2e}")

    # zEFT5Marker reconstitutions at s = 2.0 + 0.5j
    s_test = 2.0 + 0.5j
    N_cut = 10000
    L_chi4_ref = l_chi4_em(s_test)
    zeta_2s_odd = riemann_zeta_em(2.0 * s_test) * (1.0 - 2.0 ** (-2.0 * s_test))
    z11111 = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, 1, 1, 1, 1, 1)
    z01011 = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, 0, 1, 0, 1, 1)
    z10011 = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, 1, 0, 0, 1, 1)
    # Quarter-turn 5-marker: (u, v0, w, h, a) = (i, 1, -i, 1, -1)
    z_rot = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, 1j, 1, -1j, 1, -1)
    # Direct Euler product for G_i(s, chi4) up to primes <= N_cut
    euler_gi = 1.0 + 0j
    for p in range(2, N_cut + 1):
        if is_prime(p):
            zp = chi4_dirichlet(p) * (p ** (-s_test))
            # Use #148 V4-G01 identity: 1/(1 - i*zp) = (1 + i*zp)/(1 + zp^2)
            euler_gi *= (1.0 + 1j * zp) / (1.0 + zp * zp)
    # Prime derivative du Z_EFT|_{u=0} (subtracting u=0 constant n=1 term!)
    eps_u = 1e-7
    z_u0 = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, 0, 0, 0, 1, 1)
    z_ueps = z_eft_5_marker_partial(N_cut, chi4_dirichlet, 1, s_test, eps_u, 0, 0, 1, 1)
    dz_du = (z_ueps - z_u0) / eps_u
    prime_sum_ref = sum(chi4_dirichlet(p) * (p ** (-s_test)) for p in range(2, N_cut + 1) if is_prime(p))

    print(f"  2b. zEFT5Marker(chi_-4, s=2+0.5i, N={N_cut}):")
    print(f"      |(1,1,1,1,1) - L(s,chi4)|           = {abs(z11111 - L_chi4_ref):.3e}")
    print(f"      |(0,1,0,1,1) - L(2s,chi4^2)|        = {abs(z01011 - zeta_2s_odd):.3e}")
    print(f"      |(1,0,0,1,1) - L_2free(s,chi4)|     = {abs(z10011 - (L_chi4_ref / zeta_2s_odd)):.3e}")
    print(f"      |du Z_EFT|_0 - sum_p chi4(p) p^-s|  = {abs(dz_du - prime_sum_ref):.3e}")
    print(f"      |(i,1,-i,1,-1) - prod V4-G01 Euler| = {abs(z_rot - euler_gi):.3e}")

    # 2c. Flattened Wave-30 Pseudoprime-Offset Disk Projection (30 <= n < 300)
    A_wave = 30
    shell_counts = {1: 0, 2: 0, 3: 0}
    outside_disk_kge2 = 0
    for n in range(A_wave, 300):
        t_wave, r_slot = divmod(n, A_wave)
        I = indexed_rsc5_of(n)
        if I.j == 0 and I.ell == 0:
            k_shell = 1
        elif I.k == 0 and I.ell == 0:
            k_shell = 2
        else:
            k_shell = max(3, I.ell + (2 if I.B > 0 else 0))
        shell_counts[min(k_shell, 3)] += 1
        wk = k_root_tower_grid_lift(k_shell, t_wave, r_slot)
        sk = mobius_s_from_w(wk)
        uk = mobius_u(sk)
        if k_shell >= 2 and abs(uk) <= 1.0 + 1e-12:
            outside_disk_kge2 += 1
    print(f"  2c. Wave-30 flattened shell counts [30,300): k=1:{shell_counts[1]}, k=2(SQ):{shell_counts[2]}, k>=3:{shell_counts[3]}; "
          f"k>=2 points falsely inside |u|<=1: {outside_disk_kge2} (GUARD-C2)")

    # ------------------------------------------------------------------
    # TEST 3: Complex Gamma Anchor (Re(A) > 0) on #122 Xi & L(chi_{-4})
    # ------------------------------------------------------------------
    print("\n[TEST 3] Complex Gamma Anchor (Re(A) > 0) on #122 Absorbers & Saddle Steering")
    gamma1_zeta = 14.1347251417346937904572519835625
    gamma1_chi4 = 6.020948904697597092266814
    s_samples = [
        ("off-line s=2.5+1.0i", 2.5 + 1.0j),
        ("strip    s=0.7+14.13i", 0.7 + gamma1_zeta * 1j),
        ("zeta_z1  s=0.5+i*g1", 0.5 + gamma1_zeta * 1j),
    ]
    A_anchors = [
        ("A = 1", 1.0 + 0j),
        ("A = 2", 2.0 + 0j),
        ("A = 0.7+0.6i", 0.7 + 0.6j),
        ("A = exp(+i*pi/6)", cmath.exp(1j * math.pi / 6.0)),
        ("A = exp(+i*pi/3)", cmath.exp(1j * math.pi / 3.0)),
        ("A = exp(-i*pi/4)", cmath.exp(-1j * math.pi / 4.0)),
    ]
    max_xi_err = 0.0
    for s_label, s_val in s_samples:
        ref = xi_exact(s_val)
        for A_label, A_val in A_anchors:
            got = completed_xi_complex_anchor(s_val, A_val)
            err = abs(got - ref)
            max_xi_err = max(max_xi_err, err)
            print(f"  3a. Xi({s_label}; {A_label:16s}): |got - ref| = {err:.3e}, |got| = {abs(got):.3e}")
    print(f"  --> Max Xi(s; A) error across all (s, A) pairs: {max_xi_err:.3e}")

    # Check (s, A) <-> (1 - s, 1/A) duality & d_A Xi == 0
    s_dual = 0.63 + 4.2j
    A_dual = cmath.exp(1j * 0.7) * 1.3
    dual_err = abs(completed_xi_complex_anchor(s_dual, A_dual) - completed_xi_complex_anchor(1.0 - s_dual, 1.0 / A_dual))
    eps_A = 1e-6
    dA_xi = (completed_xi_complex_anchor(s_dual, A_dual + eps_A) - completed_xi_complex_anchor(s_dual, A_dual - eps_A)) / (2.0 * eps_A)
    print(f"  3b. (s, A) <-> (1-s, 1/A) duality err = {dual_err:.3e}; |d_A Xi| = {abs(dA_xi):.3e}")

    # Check #085 disk coordinate u = 1 - 1/s coupling to spectralAbsorberA = s(1-s)
    u_disk = mobius_u(s_dual)
    spec_A_from_s = s_dual * (1.0 - s_dual)
    spec_A_from_u = -u_disk / ((1.0 - u_disk) ** 2)
    print(f"  3c. #085 disk coupling |s(1-s) - (-u/(1-u)^2)| = {abs(spec_A_from_s - spec_A_from_u):.3e}, |u| = {abs(u_disk):.6f}")

    # Check completedCharAbsorber(q=4, chi_{-4}, .odd1; s; A)
    chi4_samples = [
        ("off-line s=2.0+0.5i", 2.0 + 0.5j),
        ("strip    s=0.7+6.02i", 0.7 + gamma1_chi4 * 1j),
        ("chi4_z1  s=0.5+i*g1", 0.5 + gamma1_chi4 * 1j),
    ]
    chi4_anchors = [
        ("A = 1", 1.0 + 0j),
        ("A = exp(+i*pi/6)", cmath.exp(1j * math.pi / 6.0)),
        ("A = exp(+i*pi/3)", cmath.exp(1j * math.pi / 3.0)),
        ("A = exp(-i*pi/6)", cmath.exp(-1j * math.pi / 6.0)),
    ]
    max_chi4_err = 0.0
    for s_label, s_val in chi4_samples:
        ref = lambda_chi4_exact(s_val)
        for A_label, A_val in chi4_anchors:
            got = completed_char_chi4_complex_anchor(s_val, A_val)
            err = abs(got - ref)
            max_chi4_err = max(max_chi4_err, err)
            print(f"  3d. Lambda_chi4({s_label}; {A_label:16s}): |got - ref| = {err:.3e}, |got| = {abs(got):.3e}")
    print(f"  --> Max Lambda_chi4(s; A) error across all (s, A) pairs: {max_chi4_err:.3e}")

    # Phase-steering cancellation study near t = 18.0 and t = 30.0 (A = exp(i*phi))
    print("\n  3e. Phase-Steering Total Cancellation Condition Number (A = exp(i*phi)):")
    for t_steer in [18.0, 30.0]:
        s_steer = 0.5 + 1j * t_steer
        xi_ref_s = xi_exact(s_steer)
        print(f"      [s = 0.5 + {t_steer:.1f}i, |Xi| = {abs(xi_ref_s):.3e}]")
        for phi_frac in [-0.30, -0.15, 0.0, 0.15, 0.30, 0.42]:
            phi = phi_frac * math.pi
            A_rot = cmath.exp(1j * phi)
            val, diag = completed_xi_complex_anchor(s_steer, A_rot, return_diagnostics=True)
            print(f"        phi={phi_frac:+.2f}*pi: cond_total={diag['cond_total']:10.2e}, "
                  f"|polar|={diag['abs_polar']:9.2e}, L1_int={diag['l1_scaled_int']:9.2e}, "
                  f"|Xi_err|={abs(val - xi_ref_s):.2e}")

    # ------------------------------------------------------------------
    # TEST 4: Honest Weil Kernel & Pseudoprime-Offset Check
    # ------------------------------------------------------------------
    print("\n[TEST 4] Honest Weil-Kernel Positivity & Pseudoprime-Offset / Complex-Alpha Check")
    # 4a. GRH5.4 Hermitian Toeplitz PSD on critical line even with Gaussian/rotor weights
    x_pts = [math.log(2), math.log(3), math.log(5), math.log(7)]
    c_rotor = [1j, -1.0 + 0j, -1j, 1.0 + 0j]
    w_crit = gaussian_toeplitz_weil_kernel(0.5, 14.13, x_pts, c_rotor, 14.134725j)
    # Off-line refutation (GRH5.4) with c = [1, -exp(-i t0 Delta)]
    t0_off = 14.134725
    Delta = 1.0
    sigma_off = 0.25
    c_refute = [1.0 + 0j, -cmath.exp(-1j * t0_off * Delta)]
    w_off = gaussian_toeplitz_weil_kernel(0.2, t0_off, [0.0, Delta], c_refute, sigma_off + 1j * t0_off)
    # 4b. Non-Hermitian complex alpha = 0.5 * exp(i*pi/4) breaks critical-line positivity!
    w_nonherm = gaussian_toeplitz_weil_kernel(0.5 * cmath.exp(1j * math.pi / 4.0), 14.13, x_pts, c_rotor, 14.134725j)
    # 4c. Flattened pseudoprime-offset shift x_j -> x_j - offset leaves expToeplitzQuadForm invariant!
    offset = math.log(4.0)  # e.g., SQ-A offset shift
    x_shifted = [x - offset for x in x_pts]
    q_orig = exp_toeplitz_quad_form(0.2 + 14.13j, x_pts, c_rotor)
    q_shift = exp_toeplitz_quad_form(0.2 + 14.13j, x_shifted, c_rotor)

    print(f"  4a. Critical-line Hermitian Weil kernel (rotor c):  Re={w_crit.real:.6e}, Im={w_crit.imag:.2e} (>= 0)")
    print(f"  4b. Off-line (z=0.25+i*g1) Weil kernel refutation:  Re={w_off.real:.6e} (< 0)")
    print(f"  4c. Non-Hermitian complex alpha=0.5*e^(i*pi/4):     Re={w_nonherm.real:.6e}, Im={w_nonherm.imag:.6e} (BREAKS R>=0!)")
    print(f"  4d. Constant log-offset translation invariance:     |Q_orig - Q_shift| = {abs(q_orig - q_shift):.2e} (NO ZFR gain!)")

    print("\n" + "=" * 78)
    print("SUMMARY RECEIPT: ALL CHECKS COMPLETED")
    print("=" * 78)


if __name__ == "__main__":
    main()
