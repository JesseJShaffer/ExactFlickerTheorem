"""ExactFlickerTheorem `v3.29.0` Compiled-Receiver Primitives & Selected-Frame Tail-9 Tools.

100% pure Python-3 stdlib (`int`, `Fraction`, `math`, `bisect`) with `@lean_spec` contracts
mapping 1-to-1 to our `v3.29.0` compiled Lean 4.36 receivers plus the 3 standalone algebraic
primitives extracted from `Kurama_Tail9_SelectedWave_SW1` under `GEMINI.md §1.6.2`
(`head_coset_phase_table` / `g_W(m)`, `phase_clipped_midpoint_injective`, and
`rank_local_burau_gap_envelope` `G_cap / E_cap`).

Strict `NFF-LAW-2c` hygiene:
- Zero `math.gcd`, zero 3-arg `pow(a, b, m)`, zero inline Euclidean `while` loops.
- Zero Eratosthenes sieves, zero flat `lpf`/`spf` tables, zero CSVs, zero Bernstein.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from fractions import Fraction
import math
from typing import Dict, List, Sequence, Tuple

from eft_kernel_lib.engines.v328_receiver_primitives import exact_rat_ldlt_factorize
from eft_kernel_lib.ref.spec_contracts import isqrt_exact, lean_spec


# 1. Twin Primes (`v3.29.0` w_orth Repulsion, Mod-35 Extinction & Palm NQD)
@lean_spec("v3.29-TP", "TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge.wOrthQ", "Nat -> Nat -> Nat -> Rat")
def w_orth_value_rat(q: int, k: int, r: int) -> Fraction:
    """Centered zero-DC divisor indicator `w_orth(q; k, r) = q - 1` if `k ≡ r (mod q)` else `-1`."""
    if q <= 0:
        raise ValueError("q must be positive")
    return Fraction(q - 1) if (k % q) == (r % q) else Fraction(-1)


@lean_spec("v3.29-TP", "TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge.w_orth_lag1_covariance_eq_neg_four_div_q_sq", "Nat -> Rat")
def w_orth_lag1_cov_rat(q: int) -> Fraction:
    """Exact lag-1 open-slot covariance `-4 / q^2` for any prime `q >= 5` on `6k ± 1`."""
    if q < 5:
        raise ValueError("w_orth lag-1 twin covariance requires prime q >= 5")
    return Fraction(-4, q * q)


@lean_spec("v3.29-TP", "TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge.crt_four_point_conditional_negative_association", "Nat -> Rat")
def crt_four_point_neg_assoc_factor_rat(q: int) -> Fraction:
    """Exact 4-point conditional CRT negative association ratio `1 - 4/(q - 6)^2 < 1` for `q >= 11`."""
    if q < 11:
        raise ValueError("4-point conditional CRT negative association requires q >= 11")
    return Fraction(1) - Fraction(4, (q - 6) * (q - 6))


@lean_spec("v3.29-TP", "TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge.isMod35TripleAdmissible", "Nat -> Nat -> Nat -> Bool")
def is_mod35_triple_admissible(d0: int, d1: int, d2: int) -> bool:
    """Exact Mod-5 & Mod-7 4-point consecutive-gap admissibility (`63/125` forbidden on `[1..5]^3`)."""
    offs = (0, d0, d0 + d1, d0 + d1 + d2)
    ok5 = any(all((r + o) % 5 not in (1, 4) for o in offs) for r in range(5))
    if not ok5:
        return False
    return any(all((r + o) % 7 not in (1, 6) for o in offs) for r in range(7))


def survival_tail_nqd_from_gaps(
    gaps: Sequence[int], max_a: int, max_b: int
) -> Dict[str, object]:
    """Compute exact all-order survival-tail NQD ratios `Q(A, B) = P(d0>=A, d1>=B)/(P(d0>=A)P(d1>=B))`
    on a cyclic torus gap sequence `gaps` (wrapping `d1 = gaps[(i + 1) % n]`)."""
    n = len(gaps)
    if n == 0:
        raise ValueError("gaps must be nonempty")
    cnt_a = [0] * (max_a + 1)
    cnt_b = [0] * (max_b + 1)
    joint = [[0] * (max_b + 1) for _ in range(max_a + 1)]
    for i, g0 in enumerate(gaps):
        g1 = gaps[(i + 1) % n]
        a_hi = min(g0, max_a)
        b_hi = min(g1, max_b)
        for a in range(1, a_hi + 1):
            cnt_a[a] += 1
        for b in range(1, b_hi + 1):
            cnt_b[b] += 1
        for a in range(1, a_hi + 1):
            row = joint[a]
            for b in range(1, b_hi + 1):
                row[b] += 1
    sup_q = Fraction(0)
    sup_pair = (0, 0)
    min_q = Fraction(10**9)
    pairs_checked = 0
    for a in range(1, max_a + 1):
        if cnt_a[a] == 0:
            continue
        for b in range(1, max_b + 1):
            if cnt_b[b] == 0:
                continue
            q_val = Fraction(joint[a][b] * n, cnt_a[a] * cnt_b[b])
            pairs_checked += 1
            if q_val > sup_q:
                sup_q = q_val
                sup_pair = (a, b)
            if q_val < min_q:
                min_q = q_val
    return {
        "n_gaps": n,
        "pairs_checked": pairs_checked,
        "sup_Q_exact": sup_q,
        "sup_pair": sup_pair,
        "min_Q_exact": min_q if pairs_checked else Fraction(0),
        "beta_0_exact": sup_q - Fraction(1),
    }


# ---------------------------------------------------------------------------
# 2. Goldbach (`v3.29.0` Extremis Weighted Gram CS & Dual (x, y) Expansion)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.29-GB",
    "GoldbachExtremisWeightedGramCSAndSignedOMCBridge.weightedGramEnergyRat",
    "Finset Nat -> Nat -> Finset Nat -> Rat",
)
def extremis_weighted_gram_energy_rat(
    hits_by_q: Dict[int, int],
    s_card: int,
    weights: Dict[int, Fraction] | None = None,
) -> Fraction:
    """Exact pure-Q weighted `#169` Gram energy `E_{169,w} = (1/|S|^2) * sum_q (q / w_q) * (N_R(q) - |S|/q)^2`.
    Convention lock `H2`: pass only unshielded late primes (`q ∤ E`, since `nu_ext[q] = 0` for `q | E`)
    and `s_card = |S_c^{ext}|` on the active rail."""
    if s_card <= 0:
        raise ValueError("s_card must be positive")
    s_f = Fraction(s_card)
    total = Fraction(0)
    for q, nr in hits_by_q.items():
        w_q = Fraction(1) if weights is None else weights[q]
        if w_q <= 0:
            raise ValueError("weights must be strictly positive")
        disc = Fraction(nr) - s_f / Fraction(q)
        total += (Fraction(q) / w_q) * disc * disc
    return total / (s_f * s_f)


@lean_spec(
    "v3.29-GB",
    "GoldbachExtremisWeightedGramCSAndSignedOMCBridge.finset_weighted_cauchy_schwarz_rat",
    "Finset Nat -> (Nat -> Rat) -> (Nat -> Rat) -> Prop",
)
def extremis_dual_xy_gram_decompose_rat(
    s_ext: Sequence[int],
    E: int,
    q_unshielded: Sequence[int],
    weights: Dict[int, Fraction] | None = None,
) -> Dict[str, Fraction]:
    """Exact dual `(x, y)` diagonal + off-diagonal expansion of `E_{169,w}(E)`:
    `E_{169,w}(E) = (1/|S|^2) * sum_{x,y in S} sum_{q in Q} (q/w_q) (1_{q|E-x}-1/q)(1_{q|E-y}-1/q)`.
    Splits exact diagonal (`x = y`) and off-diagonal (`x != y`) contributions with zero error."""
    s_card = len(s_ext)
    if s_card == 0:
        raise ValueError("s_ext must be nonempty")
    s_f = Fraction(s_card)
    # Precompute exact hit sets on S_ext for each unshielded q
    hits_by_q: Dict[int, int] = {}
    diag_num = Fraction(0)
    off_num = Fraction(0)
    for q in q_unshielded:
        if E % q == 0:
            raise ValueError(f"H2 violation: shielded divisor q={q} divides E={E}")
        w_q = Fraction(1) if weights is None else weights[q]
        scale = Fraction(q) / w_q
        nr = sum(1 for x in s_ext if (E - x) % q == 0)
        hits_by_q[q] = nr
        # Diagonal sum over x in S: nr*(1 - 1/q)^2 + (|S| - nr)*(1/q)^2
        inv_q = Fraction(1, q)
        one_m = Fraction(q - 1, q)
        d_q = scale * (Fraction(nr) * one_m * one_m + Fraction(s_card - nr) * inv_q * inv_q)
        # Total exact term: scale * (nr - |S|/q)^2; off-diagonal = total - diag
        disc = Fraction(nr) - s_f * inv_q
        t_q = scale * disc * disc
        diag_num += d_q
        off_num += t_q - d_q
    denom = s_f * s_f
    diag_part = diag_num / denom
    off_part = off_num / denom
    total = extremis_weighted_gram_energy_rat(hits_by_q, s_card, weights)
    if diag_part + off_part != total:
        raise AssertionError("Dual (x, y) Gram identity failed")
    return {
        "total_E169_w": total,
        "diagonal_part": diag_part,
        "off_diagonal_part": off_part,
        "weight_sum_q_inv": sum(
            (Fraction(1) if weights is None else weights[q]) / Fraction(q) for q in q_unshielded
        ),
    }


# ---------------------------------------------------------------------------
# 3. Legendre & Selected-Frame Tail 9 (`v3.29.0` + `SW1` Native Primitives)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.29-LEG",
    "LegendreGoldenRatio2cOddAndFussCatalanShellBridge.goldenQlo_goldenQhi_quadratic_iff",
    "Nat -> Nat * Nat",
)
def golden_ratio_q_band(N: int) -> Tuple[int, int]:
    """Exact `(goldenQlo N, goldenQhi N)` window where `4 m^2 < 5 N^2 + 4 N + 4`."""
    rad = isqrt_exact(N * N + 4 * N + 4)
    q_lo = (isqrt_exact(5 * N * N + 4 * N + 4) - rad) // 2
    q_hi = (isqrt_exact(5 * N * N + 4 * N + 4) + rad) // 2
    return q_lo, q_hi


@lean_spec(
    "SW1-T9",
    "KuramaTail9SelectedFrameBridge.headCosetPhaseTable",
    "Nat -> List Nat -> List (List Nat * Nat)",
)
def head_coset_phase_table(W: int, residues: Sequence[int]) -> List[Tuple[List[int], int]]:
    """For generated head coset `(W, R)`, return for each midpoint residue `m in [0, W)` the sorted
    list of allowed half-difference residues `h` with `(m ± h) mod W in R` and their minimum cyclic
    spacing `g_W(m)` (`0` if forbidden)."""
    if W <= 0:
        raise ValueError("W must be positive")
    r_set = set(residues)
    table: List[Tuple[List[int], int]] = []
    for m in range(W):
        hs = [h for h in range(W) if ((m - h) % W) in r_set and ((m + h) % W) in r_set]
        if not hs:
            table.append((hs, 0))
            continue
        cyc = hs[1:] + [hs[0] + W]
        g_m = min(b - a for a, b in zip(hs, cyc))
        table.append((hs, g_m))
    return table


def ceil_isqrt_exact(x: int) -> int:
    """Exact ceiling integer square root `ceil(sqrt(max(0, x)))`."""
    if x <= 0:
        return 0
    r = isqrt_exact(x)
    return r if r * r == x else r + 1


def midpoint_h_band(m: int, l: int, u: int) -> Tuple[int, int]:
    """Exact closed integer half-difference band `[h_lo, h_hi]` such that `l <= m^2 - h^2 <= u`."""
    m2 = m * m
    if m2 < l:
        return 1, 0
    return ceil_isqrt_exact(m2 - u), isqrt_exact(m2 - l)


@lean_spec(
    "SW1-T9",
    "KuramaTail9SelectedFrameBridge.phaseClippedMidpointInjective",
    "Nat -> Nat -> Nat -> Nat -> Bool",
)
def phase_clipped_midpoint_injective(m: int, l: int, u: int, g_m: int) -> bool:
    """Sufficient integer injectivity test `2 * g_m * h_min + g_m^2 > u - l` for fixed midpoint `m`
    on clipped frame `[l, u]` under head-coset cyclic spacing `g_m >= 1`."""
    if g_m <= 0 or u < l:
        return False
    h_lo, h_hi = midpoint_h_band(m, l, u)
    if h_lo > h_hi:
        return True
    return 2 * g_m * h_lo + g_m * g_m > (u - l)


@lean_spec(
    "v3.28-RW4",
    "LegendreWaveShearPrimeBankWiringBridge.rw4_legendre_live_frame_consumer",
    "Nat -> Nat -> List (Nat * Nat * Nat * Nat)",
)
def select_contained_wave_frames(N: int, A: int) -> List[Tuple[int, int, int, int]]:
    """Deterministic non-peeking candidate contained wave frames `(l, u, j, delta)` inside
    `(N^2, (N+1)^2)` with `u - l + 1 = A` (`1 <= A <= 2N`, non-singleton `A >= 2`)."""
    L = N * N + 1
    U = N * N + 2 * N
    if A < 2 or A > (U - L + 1):
        raise ValueError(f"Frame width A={A} must satisfy 2 <= A <= 2*N={2*N}")
    starts = list(dict.fromkeys([L, U - A + 1] + list(range(L, U - A + 2, A))))
    return [(l, l + A - 1, l // A, l % A) for l in starts]


@lean_spec(
    "v3.29-LEG",
    "LegendreB4BurauUnionCapAndFiveStageRelayBridge.localized_b4_burau_and_disjoint_hk_wave_live",
    "Nat -> Nat -> List Nat -> Nat",
)
def b4_burau_coalescence_energy(l: int, u: int, coords: Sequence[int]) -> int:
    """Exact `#049` Burau gap-energy `sum_{i} (v_{i+1} - v_i)^2` with sentinels `[l-1] + coords + [u+1]`."""
    v = [l - 1] + list(coords) + [u + 1]
    return sum((b - a) * (b - a) for a, b in zip(v, v[1:]))


@lean_spec(
    "SW1-T9",
    "KuramaTail9SelectedFrameBridge.rankLocalBurauGapEnvelope",
    "Nat -> Nat -> List Nat -> List (Nat * Nat) -> List Nat -> Dict",
)
def rank_local_burau_gap_envelope(
    l: int,
    u: int,
    base_survivors: Sequence[int],
    blocks: Sequence[Tuple[int, int]],
    block_caps: Sequence[int],
) -> Dict[str, object]:
    """Rank-local timed `#049` Burau gap ceiling (`G_cap`, `E_cap`, `packed_E_cap`, block deficits).
    No target prime labels consulted; certifies frame liveness (`G_cap < A + 1` and `E_cap < (A + 1)^2`)
    feeding directly into `#172.live_frame_to_legendre` / `rw4_legendre_live_frame_consumer`."""
    if len(blocks) != len(block_caps):
        raise ValueError("blocks and block_caps must have identical length")
    v = [l - 1] + list(base_survivors) + [u + 1]
    n = len(base_survivors)
    ranges: List[Tuple[int, int, int]] = []
    deficits: List[int] = []
    for (a_phys, b_phys), k_cap in zip(blocks, block_caps):
        r_a = 1 + bisect_left(base_survivors, a_phys)
        r_b = bisect_right(base_survivors, b_phys)
        ranges.append((r_a, r_b, int(k_cap)))
        size = max(0, r_b - r_a + 1)
        deficits.append(max(0, size - int(k_cap)))
    g_cap = 0
    for i in range(n + 1):
        j_lim = n + 1
        for r_a, r_b, k_cap in ranges:
            r_start = i + 1 if i + 1 >= r_a else r_a
            if r_b - r_start + 1 > k_cap:
                cand = r_start + k_cap
                if cand < j_lim:
                    j_lim = cand
        span = v[j_lim] - v[i]
        if span > g_cap:
            g_cap = span
    D = u - l + 2  # = A + 1 (dead span)
    e_cap = D * g_cap
    packed_e_cap = (D // g_cap) * g_cap * g_cap + (D % g_cap) ** 2 if g_cap > 0 else 0
    is_live = (g_cap < D) and (e_cap < D * D) and any(d > 0 for d in deficits)
    return {
        "G_cap": g_cap,
        "dead_span": D,
        "E_cap": e_cap,
        "packed_E_cap": packed_e_cap,
        "dead_energy": D * D,
        "deficits": deficits,
        "is_live": is_live,
    }


# ---------------------------------------------------------------------------
# 4. Direct RH & Global GRH (`v3.29.0` Hermite ODE, Abel-2, V_pole & Guard)
# ---------------------------------------------------------------------------


@lean_spec(
    "v3.29-GRH",
    "GRH19bUniversalAllDegreeLaguerreHermiteODEBridge.hermiteProbIntPoly",
    "Nat -> List Int",
)
def hermite_prob_int_coeffs(d: int) -> List[int]:
    """Exact `ℤ` coefficients `[c_0, c_1, ..., c_d]` of probabilists' Hermite `He_d(x)` via
    `He_0 = 1`, `He_1 = x`, `He_{k+1} = x He_k - k He_{k-1}`."""
    if d < 0:
        raise ValueError("d must be nonnegative")
    if d == 0:
        return [1]
    prev2 = [1]
    prev1 = [0, 1]
    for k in range(1, d):
        nxt = [0] * (k + 2)
        for i, c in enumerate(prev1):
            nxt[i + 1] += c
        for i, c in enumerate(prev2):
            nxt[i] -= k * c
        prev2, prev1 = prev1, nxt
    return prev1


@lean_spec(
    "v3.29-RH",
    "DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge.backward_abel2_summation_by_parts_exact",
    "List Rat -> List Rat",
)
def backward_abel2_weights(weights: Sequence[Fraction]) -> List[Fraction]:
    """Exact 2nd-order backward difference `w[i] - 2*w[i+1] + w[i+2]` with zero padding past end."""
    m = len(weights)
    out: List[Fraction] = []
    for i in range(m):
        w0 = weights[i]
        w1 = weights[i + 1] if i + 1 < m else Fraction(0)
        w2 = weights[i + 2] if i + 2 < m else Fraction(0)
        out.append(w0 - 2 * w1 + w2)
    return out


@lean_spec(
    "v3.29-RH",
    "DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge.vPole_projected_ldlt_rat_lifts_to_real_posDef",
    "Matrix Rat -> Vec Rat -> Dict",
)
def v_pole_project_matrix_rat(
    G: Sequence[Sequence[Fraction]], pole_vec: Sequence[Fraction]
) -> Dict[str, object]:
    """Construct exact pure-Q basis `B` of `V_pole = {v : pole_vec · v = 0}`, form `M = B^T G B`,
    and run exact `L D L^T` pivot factorization."""
    m = len(pole_vec)
    pivot_idx = next((i for i, val in enumerate(pole_vec) if val != 0), None)
    if pivot_idx is None:
        raise ValueError("pole_vec must be nonzero")
    p0 = pole_vec[pivot_idx]
    basis_cols: List[List[Fraction]] = []
    for j in range(m):
        if j == pivot_idx:
            continue
        col = [Fraction(0)] * m
        col[j] = p0
        col[pivot_idx] = -pole_vec[j]
        basis_cols.append(col)
    r = len(basis_cols)
    # M[a][b] = sum_{i,k} B[i][a] * G[i][k] * B[k][b]
    M: List[List[Fraction]] = []
    for a in range(r):
        row_m: List[Fraction] = []
        ca = basis_cols[a]
        for b in range(r):
            cb = basis_cols[b]
            acc = Fraction(0)
            for i in range(m):
                if ca[i] == 0:
                    continue
                gi = G[i]
                for k in range(m):
                    if cb[k] != 0:
                        acc += ca[i] * gi[k] * cb[k]
            row_m.append(acc)
        M.append(row_m)
    ok, _L, pivots = exact_rat_ldlt_factorize(M)
    return {
        "dim_V_pole": r,
        "projected_matrix": M,
        "pivots": pivots,
        "all_positive": bool(ok),
    }


@lean_spec(
    "v3.29-RH",
    "DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge.dipole_16m3_quartet_neg_and_bandwidth_law",
    "Rat -> Rat * Rat",
)
def weil_quartet_excess_vs_bspline_guard(beta: Fraction) -> Tuple[Fraction, Fraction]:
    """Enforce `GRH-GUARD-SW1-WEIL-FACTOR`: return BOTH exact `E_{six segments} = 4(2*beta - 1)^2`
    and Lean's proved frequency-modulated B-spline lower bound `E_Weil >= 4(2*beta - 1)^2 / 262144`.
    These two constants are strictly distinct and must never be equated."""
    e_six = Fraction(4) * (Fraction(2) * beta - Fraction(1)) ** 2
    e_weil_bspline = e_six / Fraction(262144)
    return e_six, e_weil_bspline


def dipole_bandwidth_threshold_float(beta: float, B: float, A: float) -> float:
    """Exact `arsinh(sqrt(B / A)) / (beta - 1/2)` threshold from `dipole_16m3_quartet_neg_and_bandwidth_law`."""
    if beta <= 0.5 or A <= 0.0 or B < 0.0:
        raise ValueError("Require beta > 0.5, A > 0, B >= 0")
    x = math.sqrt(B / A)
    return math.log(x + math.sqrt(1.0 + x * x)) / (beta - 0.5)
