"""ExactFlickerTheorem `v3.28.0` Compiled-Receiver Primitives & Restored `v3.23–v3.24` Engines.

100% pure Python-3 stdlib (`int`, `Fraction`, `complex`, `math`) with `@lean_spec` contracts
mapping 1-to-1 to our `v3.28.0` compiled Lean 4.36 receivers and restoring earlier native
tools (`(2a)/(2c)` Double Automatic Primality / Midpoint Injectivity, `17-M3` Fuss-Catalan,
`v3.22` signed OMC telescope, `16-M3` quartet excess `4(2*beta-1)^2`, exact-Q cubic B-spline
`L D L^T`, and `#084<->#085` `h_90` Cauchy-Lorentzian blocks) so all `v3.29-research` tracks
share one verified, zero-drift source.

Strict `NFF-LAW-2c` hygiene:
- Zero `math.gcd`, zero 3-arg `pow(a, b, m)`, zero inline Euclidean `while` loops.
- Zero Eratosthenes sieves, zero flat `lpf`/`spf` tables, zero CSVs, zero Bernstein.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

from eft_kernel_lib.ref.spec_contracts import (
    exact_common_divisor,
    isqrt_exact,
    lean_spec,
    mod_inv_prime,
    mod_pow_iter,
)


# ---------------------------------------------------------------------------
# 1. Shared Pure-Integer Helpers (Cube Root & Next Prime From Bank)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.28-GB",
    "GoldbachExtremisSliverZone2AndClampedOverlapBridge.icbrtNat",
    "Nat -> Nat",
)
def icbrt_exact(n: int) -> int:
    """Exact floor integer cube root `c` satisfying `c^3 <= n < (c + 1)^3`."""
    if n < 0:
        raise ValueError("icbrt_exact requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        nx = (2 * x + n // (x * x)) // 3
        if nx >= x:
            break
        x = nx
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


@lean_spec(
    "v3.28-GB",
    "GoldbachExtremisSliverZone2AndClampedOverlapBridge.nextPrimeAbove",
    "Nat -> List Nat -> Nat",
)
def next_prime_from_bank(c: int, prime_bank: Sequence[int]) -> int:
    """Return the least prime `p > c` from a sorted precomputed `#171` prime bank."""
    lo, hi = 0, len(prime_bank)
    while lo < hi:
        mid = (lo + hi) >> 1
        if prime_bank[mid] <= c:
            lo = mid + 1
        else:
            hi = mid
    if lo >= len(prime_bank):
        raise ValueError(f"prime_bank exhausted above {c}")
    return int(prime_bank[lo])


# ---------------------------------------------------------------------------
# 2. Twin Primes (`v3.28.0` Phi_beta Super-Solution, Automaton & Palm Helpers)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.28-TP",
    "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.phiBeta",
    "Rat -> Rat -> Rat",
)
def phi_beta_rat(beta: Fraction, theta: Fraction) -> Fraction:
    """Exact rational super-solution `Phi_beta(theta) = (1 - beta*theta) / (1 - (1 + beta)*theta)`."""
    denom = Fraction(1) - (Fraction(1) + beta) * theta
    if denom <= 0:
        raise ValueError("theta must satisfy (1 + beta) * theta < 1")
    return (Fraction(1) - beta * theta) / denom


@lean_spec(
    "v3.28-TP",
    "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.deltaPhiBeta",
    "Rat -> Nat -> Rat -> Rat",
)
def delta_phi_beta_exact(beta: Fraction, p: int, theta: Fraction) -> Fraction:
    """Exact 5-line discrete super-solution surplus `Phi_beta(theta) - [M_indep(u) + (2/(p-2))*beta*(u-1)^2]`."""
    q = Fraction(2, p)
    u = phi_beta_rat(beta, (Fraction(1) - q) * theta)
    m_indep = (Fraction(1) - q) * u / (Fraction(1) - q * u)
    step_rhs = m_indep + Fraction(2, p - 2) * beta * (u - Fraction(1)) ** 2
    return phi_beta_rat(beta, theta) - step_rhs


@lean_spec(
    "v3.28-TP",
    "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.tauObsCap",
    "Rat -> Rat -> Rat",
)
def twin_tau_obs_cap(beta: Fraction, m_val: Fraction) -> Fraction:
    """Minimal inductive cap `beta * (1 + beta * (M - 1))` for `tau_obs`."""
    return beta * (Fraction(1) + beta * (m_val - Fraction(1)))


@lean_spec(
    "v3.28-TP",
    "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.rSpanRatio",
    "Nat -> Rat -> Rat -> Rat -> Rat -> Rat",
)
def twin_r_span_tier1_exact(
    p: int, m_val: Fraction, a_lam: Fraction, b_lam: Fraction, z_lam: Fraction
) -> Fraction:
    """Exact HM2 Tier-1 ratio `R_span` (`M_Markov2 < M_indep <-> R_span < 1`)."""
    lhs = (a_lam + b_lam + 2 * z_lam * (1 - z_lam) + 2 * a_lam * b_lam) / (
        (1 - z_lam) ** 2 - a_lam * b_lam
    )
    rhs = (4 * m_val) / (Fraction(p) - 2 * m_val)
    return lhs / rhs


@lean_spec(
    "v3.28-TP",
    "TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge.twinArcSpans",
    "Nat -> (Nat, Nat, Nat)",
)
def twin_automaton_arc_spans(p: int) -> Tuple[int, int, int]:
    """Exact 2-state `+-6^{-1} mod p` automaton `(m_p, a_p, b_p)` with `a_p < b_p` and `a_p + b_p = p`."""
    if p < 5:
        raise ValueError("twin_automaton_arc_spans requires prime p >= 5")
    m_p = mod_inv_prime(6, p)
    h1 = min(m_p, p - m_p)
    h2 = max(m_p, p - m_p)
    d1 = h2 - h1
    d2 = p - d1
    a_p, b_p = (d1, d2) if d1 <= d2 else (d2, d1)
    return (m_p, a_p, b_p)


@lean_spec(
    "v3.28-TP",
    "TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge.isMod5HardCoreForbidden",
    "Nat -> Nat -> Bool",
)
def is_mod5_hardcore_forbidden_pair(d0: int, d1: int) -> bool:
    """Mod-5 hard-core exclusion (`P_n(1, 1) = P_n(1, 3) = P_n(3, 1) = 0` for all `n >= 3`)."""
    return (d0 == 1 and d1 == 1) or (d0 == 1 and d1 == 3) or (d0 == 3 and d1 == 1)


@lean_spec(
    "v3.28-TP",
    "TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge.isPrimaryC5ExtinctMod210",
    "Nat -> Nat -> Bool",
)
def is_mod210_arc_extinct(p: int, order: int) -> bool:
    """Exact 1-to-1 Lean `Mod-5 x Mod-7` (`mod 210`) primary arc extinction (`24/48` c=3, `28/48` c=4, `42/48` c=5)."""
    r = p % 210
    a_r = (r - 1) // 3 if (r % 3 == 1) else (r + 1) // 3
    b_r = r - a_r
    open5 = (0, 2, 3)
    open7 = (0, 2, 3, 4, 5)

    def pat5_ok(offs: Tuple[int, ...]) -> bool:
        return any(all(((s + o) % 5) in open5 for o in offs) for s in open5)

    def pat7_ok(offs: Tuple[int, ...]) -> bool:
        return any(all(((s + o) % 7) in open7 for o in offs) for s in open7)

    if order == 3:
        return not (pat5_ok((a_r, r)) or pat5_ok((b_r, r)))
    if order == 4:
        oa = (a_r, r, r + a_r)
        ob = (b_r, r, r + b_r)
        return not ((pat5_ok(oa) and pat7_ok(oa)) or (pat5_ok(ob) and pat7_ok(ob)))
    if order == 5:
        oa = (a_r, r, r + a_r, 2 * r)
        ob = (b_r, r, r + b_r, 2 * r)
        return not ((pat5_ok(oa) and pat7_ok(oa)) or (pat5_ok(ob) and pat7_ok(ob)))
    return False


# ---------------------------------------------------------------------------
# 3. Goldbach (`v3.28.0` A.7 Extremis, 3-MUR/6-Rail, Clamped rho_eff, Signed OMC)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.28-GB",
    "GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.three_mur_arrangements_partition_six_even_rails",
    "Nat -> (Str, Nat, Bool)",
)
def goldbach_three_mur_rail_class(E: int) -> Tuple[str, int, bool]:
    """Return `(arrangement, E % 12, has_squarefree_channel)` for even `E`."""
    r12 = E % 12
    if r12 in (0, 6):
        return ("A1_Threeven", r12, True)
    if r12 in (2, 10):
        return ("A2_HomoRail", r12, True)
    if r12 == 4:
        return ("A3_CrossRail", r12, True)
    if r12 == 8:
        return ("A3_CrossRail", r12, False)
    raise ValueError(f"Expected even E, got {E}")


@lean_spec(
    "v3.28-GB",
    "GoldbachExtremisSliverZone2AndClampedOverlapBridge.extremis_below_midpoint_and_zero_boundary",
    "Nat -> List Nat -> Dict",
)
def extremis_sliver_spec(E: int, prime_bank: Sequence[int]) -> Dict[str, object]:
    """Exact `A.7` Extremis sliver `[7, p_0(E)^2)` parameters (`Bdry_ext == 0` for all even `E >= 50`)."""
    c3 = icbrt_exact(E)
    p0 = next_prime_from_bank(c3, prime_bank)
    arr, r12, sq_free = goldbach_three_mur_rail_class(E)
    return {
        "E": E,
        "C_3": c3,
        "p_0": p0,
        "p_0_sq": p0 * p0,
        "half_E": E // 2,
        "below_midpoint": (p0 * p0) <= (E // 2),
        "p_0_cube_gt_E": (p0 ** 3) > E,
        "arrangement": arr,
        "r12": r12,
        "has_squarefree_subchannel": sq_free,
    }


@lean_spec(
    "v3.28-GB",
    "GoldbachExtremisSliverZone2AndClampedOverlapBridge.clamped_rho_eff_box_monotonicity",
    "Rat -> Rat -> Rat -> Rat -> Rat -> Rat",
)
def clamped_rho_eff_box_margin(
    lam_l: Fraction,
    lam_u: Fraction,
    rho_ovl: Fraction,
    kappa_l: Fraction,
    kappa_u: Fraction,
) -> Fraction:
    """Exact clamped `rho_eff = min(rho_ovl, 1)` 2D Goldbach overlap margin (`v3.27-GUARD-GB-01`)."""
    rho_eff = rho_ovl if rho_ovl <= Fraction(1) else Fraction(1)
    return Fraction(1) - kappa_l * lam_l - kappa_u * lam_u + rho_eff * kappa_l * kappa_u * lam_l * lam_u


@lean_spec(
    "#069",
    "Goldbach.SignedOMCTelescope",
    "Dict -> Dict -> Dict -> Nat -> Dict",
)
def signed_omc_telescope_split(
    hits_by_p: Dict[int, int],
    survivors_before_p: Dict[int, int],
    nu_by_p: Dict[int, int],
    E: int,
    head_cut: int = 19,
) -> Dict[str, Fraction]:
    """Restored `v3.22` exact-Q Signed OMC Telescope `G(M) = A(M) - D(M)` split across 4 exact bands."""
    c3 = icbrt_exact(E)
    half_sqrt = isqrt_exact(E // 2)
    primes_sorted = sorted(hits_by_p.keys())
    # Exact product weights w_p = prod_{q > p} (1 - nu_q / q)
    suffix_weight: Dict[int, Fraction] = {}
    acc = Fraction(1)
    for p in reversed(primes_sorted):
        suffix_weight[p] = acc
        acc *= Fraction(p - nu_by_p[p], p)
    bands: Dict[str, Fraction] = {
        "head": Fraction(0),
        "cube": Fraction(0),
        "mid_semiprime": Fraction(0),
        "zone2_upper_tail": Fraction(0),
    }
    for p in primes_sorted:
        delta_p = Fraction(hits_by_p[p]) - Fraction(nu_by_p[p], p) * Fraction(survivors_before_p[p])
        term = suffix_weight[p] * delta_p
        if p <= head_cut:
            bands["head"] += term
        elif p <= c3:
            bands["cube"] += term
        elif p <= half_sqrt:
            bands["mid_semiprime"] += term
        else:
            bands["zone2_upper_tail"] += term
    bands["total_D"] = (
        bands["head"] + bands["cube"] + bands["mid_semiprime"] + bands["zone2_upper_tail"]
    )
    return bands


# ---------------------------------------------------------------------------
# 4. Legendre (`v3.28.0` #084 Wall, K_q=2, self-QR + Restored (2a)/(2c) & 17-M3)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.28-LEG",
    "LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.reciprocal_wall_cross_mul_iff",
    "Nat -> Nat -> Bool",
)
def reciprocal_wall_cross_mul_holds(N: int, q: int) -> bool:
    """Exact cross-multiplied `#084` wall `hi * (q - 1) <= N^2 * q` (`<-> q <= N // 2 + 1`)."""
    hi = N * N + 2 * N
    return hi * (q - 1) <= (N * N) * q


@lean_spec(
    "v3.28-LEG",
    "LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.kq2_pointwise_card_le_odd_and_bounds",
    "Nat -> Nat -> Nat",
)
def legendre_kq2_odd_cofactor_cap(N: int, q: int) -> int:
    """Prime-free `K_q = 2` upper cap `#{odd u : N^2 < q*u <= N^2 + 2*N}`."""
    u_lo = (N * N) // q + 1
    u_hi = (N * N + 2 * N) // q
    if u_hi < u_lo:
        return 0
    return ((u_hi + 1) // 2) - (u_lo // 2)


@lean_spec(
    "v3.28-LEG",
    "LegendreLiveWaveSelfQRAndContiguousRelayBridge.selfQR_edge_cut_isSquare",
    "Nat -> Nat -> Bool",
)
def self_qr_edge_admissible(a: int, q: int) -> bool:
    """Universal `self-QR` edge cut: `q | (N^2 + a)` requires `(-a) mod q in QR(q)`."""
    r = (-a) % q
    if r == 0:
        return True
    if q == 2:
        return True
    return mod_pow_iter(r, (q - 1) // 2, q) == 1


@lean_spec(
    "v3.28-LEG",
    "LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.double_automatic_primality_and_midpoint_injectivity",
    "Nat -> Nat -> Nat -> List Nat -> Dict",
)
def double_automatic_primality_check(
    N: int, m: int, h: int, c3_primes: Sequence[int]
) -> Dict[str, object]:
    """Restored `v3.23/v3.24` `(2a)` Double Automatic Primality `(m - h, m + h)` & `(2c)` High-`m` Midpoint Injectivity."""
    x = m * m - h * h
    in_shell = (N * N) < x < ((N + 1) * (N + 1))
    u = m - h
    v = m + h
    c3_coprime = (u > 1) and all((u % p != 0) and (v % p != 0) for p in c3_primes)
    # High-m threshold: m >= ceil(sqrt(2*N^2 + 2*N + 1))
    thresh_sq = 2 * N * N + 2 * N + 1
    high_m_injective = (m * m) >= thresh_sq
    return {
        "x": x,
        "u": u,
        "v": v,
        "in_shell": in_shell,
        "c3_bilateral_coprime": c3_coprime,
        "high_m_injective": high_m_injective,
    }


@lean_spec(
    "v3.29-LEG",
    "LegendreGoldenRatioMidpointInjectivityBridge.midpoint_injective_2c_odd",
    "Nat -> Nat -> Bool",
)
def midpoint_injective_2c_odd_exact(N: int, m: int) -> bool:
    """`v3.29` Golden-Ratio `(2c-odd)` midpoint injectivity `4*m^2 >= 5*N^2 + 4*N + 4` (`q <= ((sqrt(5)-1)/2)*N`)."""
    return 4 * m * m >= 5 * N * N + 4 * N + 4


@lean_spec(
    "v3.28-LEG",
    "LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.fuss_catalan_cubic_contraction_17m3",
    "Nat -> Nat -> Fraction",
)
def fuss_catalan_17m3_rho_exact(r_c3_count: int, p2_count: int) -> Fraction:
    """Legacy 2-arg `17-M3` form (`AUDIT-CATCH-T3-17M3-PARAM`: `<= 1` tautologically on `[0,1]` via `(3u-2)^2(3u+1)/4`).

    Use `fuss_catalan_17m3_rho_shell_exact(N, r_c3_count, p2_count)` for the non-tautological shell-density check.
    """
    if r_c3_count <= 0:
        raise ValueError("r_c3_count must be positive")
    t = Fraction(p2_count, r_c3_count)
    c = Fraction(r_c3_count - p2_count, r_c3_count)
    return Fraction(27, 4) * c * t * t


@lean_spec(
    "v3.29-LEG",
    "LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge.fuss_catalan_cubic_contraction_17m3_shell",
    "Nat -> Nat -> Nat -> Fraction",
)
def fuss_catalan_17m3_rho_shell_exact(N: int, r_c3_count: int, p2_count: int) -> Fraction:
    """Non-tautological `17-M3` shell-density contraction `rho_shell = (27/4) * (p2 / r_c3) * (r_c3 / (2*N))^2`."""
    if N <= 0 or r_c3_count <= 0:
        raise ValueError("N and r_c3_count must be positive")
    t_shell = Fraction(r_c3_count, 2 * N)
    c_p2 = Fraction(p2_count, r_c3_count)
    return Fraction(27, 4) * c_p2 * t_shell * t_shell


# ---------------------------------------------------------------------------
# 5. Direct Original RH & ERH / GRH (`v3.28.0` Ring, h_90, #085, B-Spline LDL^T, IVT)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.28-RH",
    "DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge.xStrict_div_succ_sqrt_iff",
    "Nat -> Nat",
)
def x_strict_horizon(k: int) -> int:
    """Exact sharp post-saddle horizon `X_strict(k) = k * (k + 1)`."""
    return k * (k + 1)


@lean_spec(
    "v3.28-RH",
    "DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge.quinticSmoothstep",
    "Rat -> Rat",
)
def quintic_outward_w5_rat(u: Fraction) -> Fraction:
    """Exact outward `C^2` quintic Wave-Tail weight `w_5(u) = 1 - 10u^3 + 15u^4 - 6u^5` on `[0, 1]`."""
    if u <= 0:
        return Fraction(1)
    if u >= 1:
        return Fraction(0)
    u3 = u * u * u
    return Fraction(1) - 10 * u3 + 15 * u3 * u - 6 * u3 * u * u


@lean_spec(
    "v3.28-RH",
    "DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge.signedHilbert90_qSq_free_cauchy_lorentzian",
    "Nat -> Int -> Complex",
)
def cauchy_lorentzian_h90_exact(q: int, r: int) -> complex:
    """Exact `#084<->#085` `q^2`-free Cauchy-Lorentzian block switch `h_90(q, r) = -1 + 2 / (1 + i*r/q)`."""
    if q <= 0:
        raise ValueError("q must be positive")
    return -1.0 + 2.0 / complex(1.0, r / q)


@lean_spec(
    "v3.28-RH",
    "DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge.unified_abel_saddle_ring_identity",
    "Complex -> Dict -> Dict -> Nat -> Nat -> Complex -> (Complex, Complex)",
)
def unified_abel_saddle_ring_decompose(
    s: complex,
    mu_map: Dict[int, int],
    w_map: Dict[int, float],
    q_max_end: int,
    s_end: int,
    zeta_s: complex,
) -> Tuple[complex, complex]:
    """Exact Unified `#084 + #159` Smoothed Abel-Saddle Ring decomposition `(T_saddle^{(w)}, T_Abel^{(w)})`."""
    h_q = sum(q ** (-s) for q in range(1, q_max_end + 1))
    d_tail = [d for d in sorted(mu_map.keys()) if d > s_end and mu_map[d] != 0]
    tail_sum = sum(mu_map[d] * (d ** (-s)) * w_map.get(d, 0.0) for d in d_tail)
    t_saddle = (zeta_s - h_q) * tail_sum
    t_abel = 0j
    for q in range(2, q_max_end + 1):
        q_pow = q ** (-s)
        inner = 0j
        for d in d_tail:
            diff_w = w_map.get(d, 0.0) - w_map.get(q * d, 0.0)
            if diff_w != 0.0:
                inner += mu_map[d] * (d ** (-s)) * diff_w
        t_abel += q_pow * inner
    return (t_saddle, t_abel)


@lean_spec(
    "v3.28-RH",
    "Crescent085PencilBeltramiHNFAndFLogBooleBridge.outer_inner_defect085_and_height_invariant_ratio",
    "Rat -> Rat -> (Rat, Rat, Rat)",
)
def crescent085_height_invariant_defect_rat(
    sigma: Fraction, t: Fraction
) -> Tuple[Fraction, Fraction, Fraction]:
    """Exact rational `#085` boundary defects `(D_o, D_i, D_o/(D_o + 2*D_i) == 2*sigma - 1)`."""
    r = sigma * sigma + t * t
    d_o = (2 * sigma - 1) / r
    d_i = (1 - sigma) / r
    return (d_o, d_i, d_o / (d_o + 2 * d_i))


@lean_spec(
    "v3.28-GRH",
    "WeilBSplineLDLTQuartetExcessAndGRHCapstoneBridge.cubicBSpline_eq_max_comb",
    "Rat -> Rat",
)
def cubic_bspline_b3_rat(v: Fraction) -> Fraction:
    """Exact closed-form cubic B-spline `B_3(v) = (T_1 * T_1)(v)` supported on `[-2, 2]`."""
    a = abs(v)
    if a >= 2:
        return Fraction(0)
    if a >= 1:
        t = Fraction(2) - a
        return (t * t * t) / Fraction(6)
    return Fraction(2, 3) - a * a + (a * a * a) / Fraction(2)


@lean_spec(
    "v3.28-GRH",
    "WeilBSplineLDLTQuartetExcessAndGRHCapstoneBridge.freqModBSpline_quartet_height_invariant_excess",
    "Rat -> Rat",
)
def freq_mod_bspline_quartet_excess_rat(beta: Fraction) -> Fraction:
    """Height-invariant `16-M3` off-line quartet excess `4 * (2*beta - 1)^2` (independent of height `gamma`)."""
    return Fraction(4) * (2 * beta - 1) ** 2


@lean_spec(
    "v3.28-GRH",
    "WeilBSplineLDLTQuartetExcessAndGRHCapstoneBridge.ldlt_rat_lifts_to_real_posDef",
    "Matrix Rat -> (Bool, Matrix Rat, List Rat)",
)
def exact_rat_ldlt_factorize(
    mat: Sequence[Sequence[Fraction]],
) -> Tuple[bool, List[List[Fraction]], List[Fraction]]:
    """Exact pure-`Q` `L D L^T` factorization certifying positive-definiteness (`v3.23-GUARD-01`, zero floats)."""
    n = len(mat)
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for j in range(n):
        s = sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        dj = mat[j][j] - s
        D[j] = dj
        if dj <= 0:
            return (False, L, D)
        for i in range(j + 1, n):
            s_ij = sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = (mat[i][j] - s_ij) / dj
    return (True, L, D)


@lean_spec(
    "v3.28-GRH",
    "GRH19bCanonicalLinearLaplaceAndIVTBoxEngine.checkPolyBoxIVT",
    "Nat -> List (Int, Int) -> List Int -> Nat -> Bool",
)
def check_poly_box_ivt_exact(
    d: int,
    coeff_boxes: Sequence[Tuple[int, int]],
    p_nodes: Sequence[int],
    Q: int,
) -> bool:
    """Exact pure-integer IVT box hyperbolicity verifier matching `GRH19bCanonicalLinearLaplaceAndIVTBoxEngine`."""
    if Q <= 0 or len(p_nodes) != d + 1 or len(coeff_boxes) < d + 1:
        return False
    for idx in range(d):
        if p_nodes[idx] >= p_nodes[idx + 1]:
            return False
    # Alternating signs at p_nodes[0]..p_nodes[d]: (-1)^(d - j)
    for j, pj in enumerate(p_nodes):
        lo_sum = 0
        hi_sum = 0
        q_pow = 1
        p_pow = 1
        # Evaluate Q^d * P(pj / Q) = sum_{k=0}^d c_k * pj^k * Q^(d - k)
        for k in range(d + 1):
            mult = p_pow * (Q ** (d - k))
            c_lo, c_hi = coeff_boxes[k]
            if mult >= 0:
                lo_sum += c_lo * mult
                hi_sum += c_hi * mult
            else:
                lo_sum += c_hi * mult
                hi_sum += c_lo * mult
            p_pow *= pj
            q_pow *= Q
        need_pos = ((d - j) % 2) == 0
        if need_pos:
            if lo_sum <= 0:
                return False
        else:
            if hi_sum >= 0:
                return False
    return True
