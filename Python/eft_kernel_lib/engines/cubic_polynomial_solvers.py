"""Polynomial Cubic Solutions & Additive Band-Collapse Engine (`17-M1`, `17-M3`, `24-M4`, `25-M4b`).

1-to-1 Lean 4.36 `@lean_spec` reference engine implementing:
- `safe_band_sum`, `half_sum_b`, `upper_cube_band_u`, and Run 18 pure-addition cube-root extractor
  (`HalfSumAdditiveRootAndCardanoBandBridge`, `17-M1`),
- `k_flexp`, `semiprime_centered_odd_band`, and centered Cardano triple spread
  (`ExactSpeciesKFlexpAndCardanoBandUnificationBridge`, `24-M4`),
- `rsc_characteristic_cubic` (`{R, S^2, C^3}` with `Delta_dep >= 0` & Base-`p` QR readout)
  and `mur_integral_kflexp_identity` (`RSCCubicGeodeCollapseAndPillar17BundleBridge`, `25-M4b`),
- `fuss_catalan_korial`, `fuss_catalan_coeff`, and exact `Fraction` Fuss-Catalan cubic solver
  `X_1 = t + c * X_1^3` with certified geometric tail bound `27 * |c| * t^2 < 4`
  (`RealFussCatalanCubicSummationSolverBridge`, `17-M3`).

Pure Python-3 stdlib (`int`, `Fraction`, `math.comb`) — NFF-LAW-2c clean.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, Tuple

from ..ref.spec_contracts import lean_spec


@lean_spec("#001", "Topologies.Domains.NaturalNumbers.icbrtExec", "Nat -> Nat")
def icbrt_exact(n: int) -> int:
    """Exact integer floor cube root `floor(n^(1/3))` via Newton iteration (zero floats)."""
    if n < 0:
        raise ValueError("icbrt_exact requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        x_next = (2 * x + n // (x * x)) // 3
        if x_next >= x:
            break
        x = x_next
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


@lean_spec(
    "17-M1",
    "Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge.safeBandSum",
    "Nat -> Nat -> Nat",
)
def safe_band_sum(a: int, b: int) -> int:
    """Empty-band-safe integer sum `sum_{k=a}^b k` (`0` when `b < a`)."""
    if b < a:
        return 0
    return ((b + 1 - a) * (a + b)) // 2


@lean_spec(
    "17-M1",
    "Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge.halfSumB",
    "Nat -> Nat -> Nat",
)
def half_sum_b(d: int, X: int) -> int:
    """Recursive half-power sum ladder satisfying `2 * half_sum_b(d, X) + X == X^d` (`d >= 1, X >= 1`)."""
    if d <= 1:
        return 0
    h = 0
    for _ in range(2, d + 1):
        h = safe_band_sum(h, h + X - 1)
    return h


@lean_spec(
    "17-M1",
    "Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge.upperCubeBandU",
    "Nat -> Nat",
)
def upper_cube_band_u(d: int) -> int:
    """Run 18 upper cube band `U(d) = S(d^2 - d + 1, d^2)` satisfying `U(d) + halfSumB(2, d) == d^3`."""
    if d < 1:
        return 0
    q = 2 * half_sum_b(2, d) + d
    return safe_band_sum(q - d + 1, q)


@lean_spec(
    "17-M1",
    "Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge.run18_additive_cube_root_extract",
    "Nat -> Dict str int",
)
def verify_run18_additive_cube_extractor(d: int) -> Dict[str, int]:
    """Verify Run 18 pure-addition cube synthesis & root extraction for `d >= 1`."""
    if d < 1:
        raise ValueError("Requires d >= 1")
    h2 = half_sum_b(2, d)
    h3 = half_sum_b(3, d)
    u_d = upper_cube_band_u(d)
    cube_val = u_d + h2
    extracted = cube_val - h3 - h3
    return {
        "d": d,
        "halfSumB_2": h2,
        "halfSumB_3": h3,
        "upperCubeBandU": u_d,
        "cube_synthesized": cube_val,
        "extracted_root": extracted,
        "exact_ok": 1 if (cube_val == d ** 3 and extracted == d) else 0,
    }


@lean_spec(
    "17-M2",
    "Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge.kFlexp",
    "Nat -> Nat -> Nat",
)
def k_flexp(n: int, k: int) -> int:
    """Falling-factorial K-orial operator `kFlexp n k = prod_{j=0}^k (n - j)` (`0` if `n < k`).
    Matches Lean: `kFlexp (M+1) 1 = M*(M+1)`, `kFlexp (M+1) 2 = (M-1)*M*(M+1)`, `kFlexp m 1 + m = m^2`.
    """
    if n <= k:
        return 0
    prod = 1
    for j in range(k + 1):
        prod *= n - j
    return prod


@lean_spec(
    "24-M4",
    "Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge.semiprime_unique_centered_odd_band_bijection",
    "Nat -> Nat -> Dict str int",
)
def semiprime_centered_odd_band(p1: int, p2: int) -> Dict[str, int]:
    """Exact `24-M4` centered odd-band bijection for odd `1 <= p1 <= p2`:
    `m = (p2 + p1) // 2`, `d = (p2 - p1) // 2`, `p1 * p2 == m^2 - d^2 == 2*safeBandSum(d, m-1) + (m-d)`.
    """
    if p1 < 1 or p1 > p2 or (p1 & 1) == 0 or (p2 & 1) == 0:
        raise ValueError("Requires odd 1 <= p1 <= p2")
    m = (p2 + p1) // 2
    d = (p2 - p1) // 2
    prod = p1 * p2
    band_sq = m * m - d * d
    band_sum = 2 * safe_band_sum(d, m - 1) + (m - d)
    kflexp_diff = (k_flexp(m, 1) + m) - (k_flexp(d, 1) + d)
    return {
        "p1": p1,
        "p2": p2,
        "m": m,
        "d": d,
        "product": prod,
        "band_sq": band_sq,
        "band_sum": band_sum,
        "kflexp_diff": kflexp_diff,
        "is_square": 1 if d == 0 else 0,
        "exact_ok": 1 if (prod == band_sq == band_sum == kflexp_diff) else 0,
    }


@dataclass(frozen=True)
class CardanoTripleCubic:
    u: int
    v: int
    w: int
    N: int
    sig: int
    e2: int
    delta2: int
    delta3: int
    dep_discriminant: int
    cardano_27N_ok: bool
    disc_nonneg_ok: bool


@lean_spec(
    "25-M4b",
    "Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge.rsc_characteristic_cubic_roots_and_disc_nonneg",
    "Int -> Int -> Int -> CardanoTripleCubic",
)
def cardano_cubic_from_triple(u: int, v: int, w: int) -> CardanoTripleCubic:
    """Exact characteristic cubic `(X - u)(X - v)(X - w) = X^3 - sig X^2 + e2 X - N`
    with Cardano depressed identity `27*N == sig^3 - 3*sig*delta2 + delta3`
    and discriminant `4*delta2^3 - delta3^2 == 27 * ((u-v)*(v-w)*(w-u))^2 >= 0`.
    """
    N = u * v * w
    sig = u + v + w
    e2 = u * v + u * w + v * w
    delta2 = sig * sig - 3 * e2
    delta3 = (3 * u - sig) * (3 * v - sig) * (3 * w - sig)
    dep_disc = 4 * (delta2 ** 3) - (delta3 ** 2)
    expected_disc = 27 * ((u - v) * (v - w) * (w - u)) ** 2
    cardano_ok = (27 * N == (sig ** 3) - 3 * sig * delta2 + delta3)
    disc_ok = (dep_disc == expected_disc and dep_disc >= 0)
    return CardanoTripleCubic(
        u=u,
        v=v,
        w=w,
        N=N,
        sig=sig,
        e2=e2,
        delta2=delta2,
        delta3=delta3,
        dep_discriminant=dep_disc,
        cardano_27N_ok=cardano_ok,
        disc_nonneg_ok=disc_ok,
    )


@lean_spec(
    "25-M4b",
    "Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge.rsc_characteristic_cubic_roots_and_disc_nonneg",
    "Nat -> Nat -> Nat -> CardanoTripleCubic",
)
def rsc_characteristic_cubic(R: int, S: int, C: int) -> CardanoTripleCubic:
    """RSC characteristic cubic on `{R, S^2, C^3}` for `N = R * S^2 * C^3`."""
    return cardano_cubic_from_triple(R, S * S, C * C * C)


@lean_spec(
    "25-M4b",
    "Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge.fussCatalanKorial",
    "Nat -> Nat -> Nat",
)
def fuss_catalan_korial(k: int, n: int) -> int:
    """Pure-`Nat` order-`k` Fuss-Catalan number `C(k*n, n) // ((k-1)*n + 1)` (`k >= 2`)."""
    if k < 2:
        raise ValueError("Requires k >= 2")
    num = math.comb(k * n, n)
    den = (k - 1) * n + 1
    assert num % den == 0
    return num // den


@lean_spec(
    "17-M3",
    "RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge.fussCatalanCoeff",
    "Nat -> Nat",
)
def fuss_catalan_coeff(n: int) -> int:
    """Order-3 Fuss-Catalan coefficient `C(3n, n) // (2n + 1)`."""
    return fuss_catalan_korial(3, n)


@lean_spec(
    "17-M3",
    "RiemannHypothesis.Research.RealFussCatalanCubicSummationSolverBridge.fussCatalan_tail_bound",
    "Fraction -> Fraction -> Nat -> Dict str Fraction",
)
def fuss_catalan_cubic_solver(
    t: Fraction,
    c: Fraction,
    order_N: int = 12,
) -> Dict[str, Fraction]:
    """Exact pure-`Fraction` Fuss-Catalan cubic solver for `X_1 = t + c * X_1^3`
    under the certified convergence condition `27 * |c| * t^2 < 4`.

    Returns exact partial sum `X_N`, certified geometric tail bound `tail_bound`,
    and exact residual `|X_N - (t + c * X_N^3)|`.
    """
    rho = Fraction(27, 4) * abs(c) * (t * t)
    if rho >= 1:
        raise ValueError(f"Convergence requires 27*|c|*t^2 < 4; got rho = {rho}")
    partial = Fraction(0)
    c_pow = Fraction(1)
    t_pow = t
    t2 = t * t
    for n in range(order_N + 1):
        term = fuss_catalan_coeff(n) * c_pow * t_pow
        partial += term
        c_pow *= c
        t_pow *= t2
    next_term = fuss_catalan_coeff(order_N + 1) * c_pow * t_pow
    tail_bound = abs(next_term) / (1 - rho)
    residual = abs(partial - (t + c * (partial ** 3)))
    return {
        "X_partial": partial,
        "rho": rho,
        "tail_bound": tail_bound,
        "cubic_residual": residual,
    }


@lean_spec(
    "25-M4b",
    "Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge.mur_integral_nat",
    "Nat -> Tuple int int",
)
def mur_integral_kflexp_identity(M: int) -> Tuple[int, int]:
    """Verify exact MUR parabolic integral `6 * sum_{r=0}^{M-1} (M^2 - r^2) == 4*kFlexp(M+1, 2) + 3*kFlexp(M+1, 1)`."""
    lhs = 6 * sum(M * M - r * r for r in range(M))
    rhs = 4 * k_flexp(M + 1, 2) + 3 * k_flexp(M + 1, 1)
    return lhs, rhs
