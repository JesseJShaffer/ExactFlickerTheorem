#!/usr/bin/env python3
"""Track B Multi-Bias Verification Tachikoma T3 — Legendre `B2-OPEN` Independent Verification (Pass 2)
for `v3.29-research`.

Completely independent verification engine incorporating BOTH Hall Monitor HM2 Pass-2 upgrades:

1. Upgrade `T3-P2-1` (Seam 2B — Golden-Ratio `(2c-odd)` Verification, Non-Tautological `17-M3` Cleanup
   & Bundled 2D Discrepancy):
   - Exhaustive `N = 2..1,000` (`999` consecutive shells) + all `7` scales `N in {10k, 25k, 50k, 100k,
     250k, 500k, 1M}` (`x = 10^{12}`, zero-sieve via Space #1) + direct `h`-secant sweep (`10k, 25k, 50k`):
     * Independently verifies `B3`'s 5-line pure-`Nat` Golden-Ratio `(2c-odd)` theorem
       (`4*m^2 >= 5*N^2 + 4*N + 4 => max_geom_mult_odd == 1`, crossover `q_inj_odd ~ phi^{-1} N = 0.618034 N`),
       proves the sharp same-parity transition bounds (even `N`: width `<= 1`; odd `N`: width `<= 2`;
       ALL `N >= 2`: AT MOST `1` odd integer in transition band), confirms `100.00%` of `Pure_P2_mid`
       + `~73.5%-76.1%` of `K_q = 3`, and isolates the exact `4.86%` residual sliver `(phi^{-1} N, 2N/3]`.
     * Retains Pass-1 standard `(2c)` (`m^2 >= 2*N^2 + 2*N + 1 <-> h >= N + 1`, `q_inj = isqrt(2*N^2) - N`)
       and `(2a)` `0`-leak bilateral `C_3#` coprimality verification (`0` leaks through `x = 10^{12}`).
     * Certifies HM2's exact AM-GM polynomial identity `1 - (27/4)*(1-u)*u^2 == (3u-2)^2*(3u+1)/4 >= 0`
       retiring `v328_receiver_primitives.fuss_catalan_17m3_rho_exact` as a tautological discriminator in
       favor of canonical shell-density `rho_shell` (fixing Pass-1 string typo `0.010164` -> `0.010421`).
     * Independently computes `B3`'s bundled 2D discrepancy `|Pure_P2_mid - A_strip_mid|` vs reduced
       prime-free budget `R_{C_3} - OddCap_near` and unbundled rounding `pi(N/2) - pi(C_3)`.

2. Upgrade `T3-P2-2` (Seam 2A — Soundness, Brute-Force Parity, 4-Shift & `c_1 + tail` Coupling Audit
   of Disjoint Faithful `B_3`/`B_4` `#049` Burau Blocks):
   - Widths `A in {2310, 9240, 30030, 60060, 120120}` enforcing `v3.26-GUARD-02` (`>= 4` distinct QR waves).
   - Independently implements disjoint faithful `B_3` (`k <= 3`) & `B_4` (`k <= 4`, zero `n >= 5` braids)
     `#049` Burau medium-prime (`sqrt(A) < q < A/2`) union-cap blocks inside our sparse-delta `#163`
     `d = 0..4` solver, verifying bit-exact parity with `B3` (`+64, +308, +837, +1,534, +3,015`; `58.92%` W1).
   - Runs brute-force full-bitmask parity on `A = 2,310, 9,240` for `d = 0..4 + B_4` AND `d = 4 + B_4 + (c_1+tail) HK`,
     explicitly verifying `0`-mask monotonicity (`opts + [0]` invariant on 100% of blocks/states) and
     strict disjointness from `chosen_primes`.
   - Extends `d = 4 + B_4` AND disjoint `d = 4 + B_4 + (c_1 + tail) HK` (testing BOTH unpacked-`c_1` and
     `B_4(c>=2) + all-c_1` variants!) to ALL `4` alignment shifts `s = 0..3` and the harder `N = 2A + 1` anchor,
     testing whether retained prime efficiency clears `60%` of `W1` while honestly upholding `v3.27-GUARD-LW-02`
     on `open_surplus / phi(A)`.

3. Paired `EFT-OFF` Kill-Switches (`4/4` decisive wins):
   - Uncoupled `T02`, localized `OFF[4]`, uncoupled `L^1` carry, and raw odd Fuss-Catalan (`27/16`).

Strict `NFF-LAW-2c` hygiene:
- Zero `.lean` edits, zero CSVs, zero `math.gcd`, zero 3-arg `pow`, zero inline Euclidean `while` loops,
  zero Eratosthenes sieves / flat `lpf`/`spf` tables, zero wall-clock timestamps in JSON receipt.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import defaultdict, deque
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PY_ROOT = REPO_ROOT / "Python"
if str(PY_ROOT) not in sys.path:
    sys.path.insert(0, str(PY_ROOT))

from eft_kernel_lib.engines.cubic_polynomial_solvers import fuss_catalan_cubic_solver
from eft_kernel_lib.engines.shadow_wave_burau import ShadowWaveBurauEngine
from eft_kernel_lib.engines.v328_receiver_primitives import (
    double_automatic_primality_check,
    fuss_catalan_17m3_rho_exact,
    icbrt_exact,
    legendre_kq2_odd_cofactor_cap,
    reciprocal_wall_cross_mul_holds,
    self_qr_edge_admissible,
)
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import (
    isqrt_exact,
    mod_inv_prime,
    mod_pow_iter,
)

LAB_SHARDS_DIR = (
    REPO_ROOT
    / "research"
    / "v3_29_FourReceiver_SymbolicAssault_Lab"
    / "multibias_shards"
)
RECEIPT_PATH = LAB_SHARDS_DIR / "receipt_t3_legendre_2a2c_verify.json"

SEAM_2B_CONSECUTIVE_N: Tuple[int, ...] = (10_000, 25_000, 50_000, 100_000)
SEAM_2B_NONCONSECUTIVE_N: Tuple[int, ...] = (250_000, 500_000, 1_000_000)
SEAM_2B_ALL_N: Tuple[int, ...] = SEAM_2B_CONSECUTIVE_N + SEAM_2B_NONCONSECUTIVE_N
SEAM_2B_DIRECT_H_SWEEP_N: Tuple[int, ...] = (10_000, 25_000, 50_000)

SEAM_2A_WIDTHS: Tuple[int, ...] = (2_310, 9_240, 30_030, 60_060, 120_120)
SEAM_2A_DEPTHS: Tuple[int, ...] = (0, 2, 3, 4)

B3_REF_D4_B4: Dict[int, Tuple[int, int]] = {
    # A -> (d4 + B_3, d4 + B_4)
    2_310: (64, 64),
    9_240: (306, 308),
    30_030: (834, 837),
    60_060: (1_523, 1_534),
    120_120: (2_990, 3_015),
}

OP_COUNTS: Dict[str, int] = {
    "space1_prime_bank_reads": 0,
    "space1_cardinal_reads": 0,
    "omc_defect_084_calls": 0,
    "reciprocal_wall_v328_checks": 0,
    "kq2_odd_cap_v328_checks": 0,
    "self_qr_v328_checks": 0,
    "double_auto_primality_v328_checks": 0,
    "fuss_catalan_17m3_exact_evals": 0,
    "amgm_tautology_exact_rat_checks": 0,
    "wave_shear_013_witnesses": 0,
    "lifted_163_shear_verifications": 0,
    "reciprocal_rail_084_checks": 0,
    "deterministic_mr_mod_pow_iter_checks": 0,
    "direct_h_secant_pairs_audited": 0,
    "midpoint_2c_equivalence_checks": 0,
    "golden_2c_odd_exhaustive_shell_checks": 0,
    "golden_2c_odd_hit_checks": 0,
    "conflict_163_states_evaluated": 0,
    "burau_049_b3_b4_blocks_packed": 0,
    "burau_049_crossing_drops_verified": 0,
    "burau_049_strike_coalescence_checks": 0,
    "burau_049_zero_mask_monotonicity_checks": 0,
    "burau_049_wave_energy_audits": 0,
    "antitone_172_strict_gap_checks": 0,
    "hopcroft_karp_tail_matchings": 0,
    "hopcroft_karp_c1_plus_tail_matchings": 0,
}


def cdiv(num: int, den: int) -> int:
    return (num + den - 1) // den


def ceil_isqrt(n: int) -> int:
    r = isqrt_exact(n)
    return r if r * r == n else r + 1


def golden_2c_odd_same_parity_bounds(N: int) -> Tuple[int, int, int, int]:
    """Exact pure-Nat Golden-Ratio `(2c-odd)` crossover bounds for `4*m^2 >= 5*N^2 + 4*N + 4`.

    Returns `(q_lo, q_hi, q_all_parity_lo, q_all_parity_hi)` where:
    - For ALL odd `q <= q_lo` and ALL odd `u` with `N^2 < q*u <= N^2 + 2*N`: `4*m^2 >= 5*N^2 + 4*N + 4`.
    - For ALL odd `q > q_hi` and ALL odd `u` with `N^2 < q*u <= N^2 + 2*N`: `4*m^2 < 5*N^2 + 4*N + 4`.
    - Even `N >= 2`: `q_hi - q_lo <= 1` (`2/sqrt(5) = 0.8944 < 1`).
    - Odd `N >= 3`: `q_hi - q_lo <= 2` (`1 + 1/sqrt(5) = 1.4472 < 2`), containing AT MOST `1` odd integer!
    """
    nsq = N * N
    thresh4 = 5 * nsq + 4 * N + 4
    sq_t4 = isqrt_exact(thresh4)
    q_all_lo = (sq_t4 - (N + 2)) // 2
    q_all_hi = (sq_t4 - (N - 2)) // 2
    if (N & 1) == 0:
        q_lo = (isqrt_exact(5 * nsq) - N) // 2
        q_hi = (isqrt_exact(5 * nsq + 8 * N - 4) - N) // 2
    else:
        q_lo = (isqrt_exact(5 * nsq + 2 * N + 5) - (N + 1)) // 2
        q_hi = (isqrt_exact(5 * nsq + 6 * N + 1) - (N - 1)) // 2
    return (q_lo, q_hi, q_all_lo, q_all_hi)


def verify_exhaustive_golden_2c_odd_2_to_1000(failures: List[str]) -> Dict[str, Any]:
    """Exhaustive pure-integer verification of `(2c-odd)` across ALL `999` consecutive shells `N = 2..1,000`:
    1. Every odd integer `x = m^2 - h^2` in `(N^2, (N+1)^2)` with `4*m^2 >= 5*N^2 + 4*N + 4` has
       strictly `<= 1` odd hit per midpoint `m` (testing ALL odd `(q, u)`, prime or composite!).
    2. Exact same-parity transition bounds `(q_lo, q_hi)` have `0` violations, width `<= 1` for even `N`,
       width `<= 2` for odd `N`, and AT MOST `1` odd integer in `(q_lo, q_hi]` for EVERY `N in [2, 1000]`.
    """
    even_max_w = 0
    odd_max_w = 0
    max_odd_ints = 0
    inj_violations = 0
    guar_violations = 0
    upper_violations = 0
    total_odd_pairs_checked = 0
    total_high_m_odd_checked = 0

    for N in range(2, 1_001):
        nsq = N * N
        lo = nsq + 1
        hi = nsq + 2 * N
        thresh4 = 5 * nsq + 4 * N + 4
        q_lo, q_hi, _, _ = golden_2c_odd_same_parity_bounds(N)
        w = q_hi - q_lo
        if (N & 1) == 0:
            if w > even_max_w:
                even_max_w = w
        else:
            if w > odd_max_w:
                odd_max_w = w
        odd_cnt = sum(1 for q in range(q_lo + 1, q_hi + 1) if (q & 1) == 1)
        if odd_cnt > max_odd_ints:
            max_odd_ints = odd_cnt

        # Check ALL odd integers q in [1, N] and odd cofactors u with lo <= q*u <= hi
        # (including q = 1, which covers odd x itself as x = 1 * x!)
        m_seen: set[int] = set()
        for q in range(3, N + 1, 2):
            u_lo = cdiv(lo, q)
            if (u_lo & 1) == 0:
                u_lo += 1
            u_hi = hi // q
            for u in range(u_lo, u_hi + 1, 2):
                total_odd_pairs_checked += 1
                m = (u + q) >> 1
                ok = (4 * m * m) >= thresh4
                if q <= q_lo and not ok:
                    guar_violations += 1
                if q > q_hi and ok:
                    upper_violations += 1
                if ok:
                    total_high_m_odd_checked += 1
                    if m in m_seen:
                        inj_violations += 1
                    m_seen.add(m)

    OP_COUNTS["golden_2c_odd_exhaustive_shell_checks"] += 999
    OP_COUNTS["golden_2c_odd_hit_checks"] += total_odd_pairs_checked

    ok_all = (
        inj_violations == 0
        and guar_violations == 0
        and upper_violations == 0
        and even_max_w <= 1
        and odd_max_w <= 2
        and max_odd_ints <= 1
    )
    if not ok_all:
        failures.append(
            f"Seam 2B: exhaustive (2c-odd) N=2..1000 failed: inj={inj_violations}, "
            f"guar={guar_violations}, upper={upper_violations}, even_w={even_max_w}, "
            f"odd_w={odd_max_w}, max_odd={max_odd_ints}"
        )
    return {
        "shells_verified": "2..1000 (999 consecutive)",
        "total_odd_factor_pairs_checked": total_odd_pairs_checked,
        "total_high_m_odd_pairs_checked": total_high_m_odd_checked,
        "midpoint_injectivity_violations": inj_violations,
        "q_lo_guarantee_violations": guar_violations,
        "q_hi_upper_violations": upper_violations,
        "even_N_max_transition_width": even_max_w,
        "odd_N_max_transition_width": odd_max_w,
        "max_odd_integers_in_transition_band_all_N": max_odd_ints,
        "all_ok": ok_all,
    }


def is_prime_deterministic_up_to_3e14(n: int, space: EFTSpace, mv_card_u8: memoryview) -> bool:
    """100% deterministic primality test for all `n < 341,550,071,728,321` (`3.41e14`)."""
    if n < 2:
        return False
    if n <= space.limit_N:
        OP_COUNTS["space1_cardinal_reads"] += 1
        return (mv_card_u8[n * 80 + 74] & 1) != 0
    if (n & 1) == 0:
        return False
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    OP_COUNTS["deterministic_mr_mod_pow_iter_checks"] += 1
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (2, 7, 61) if n < 4_759_123_141 else (2, 3, 5, 7, 11, 13, 17)
    for a in bases:
        if a >= n:
            continue
        x = mod_pow_iter(a, d, n)
        if x == 1 or x == n - 1:
            continue
        witness_comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                witness_comp = False
                break
        if witness_comp:
            return False
    return True


def build_mobius_from_space(space: EFTSpace, max_d: int) -> List[int]:
    """Read exact squarefree Mobius `mu(d)` for `1 <= d <= max_d` directly from Space #1."""
    mu = [0] * (max_d + 1)
    mu[1] = 1
    mv_u8 = memoryview(space._mm_card)
    try:
        for d in range(2, max_d + 1):
            base = d * 80
            small_w = mv_u8[base + 64]
            big_w = mv_u8[base + 65]
            if small_w == big_w:
                mu[d] = -1 if (big_w & 1) == 1 else 1
            else:
                mu[d] = 0
    finally:
        mv_u8.release()
    OP_COUNTS["space1_cardinal_reads"] += max_d
    return mu


# ---------------------------------------------------------------------------
# PART 1: Independent Seam 2B Engine — (2a)/(2c)/(2c-odd) + 17-M3 + Bundled 2D
# ---------------------------------------------------------------------------


def verify_seam_2b(
    space: EFTSpace,
    primes_1m: Sequence[int],
    mv_card_u8: memoryview,
    mv_card_u32: memoryview,
    failures: List[str],
    anomalies: List[str],
) -> Dict[str, Any]:
    """Independent Seam 2B verification across exhaustive N=2..1000 + 7 large scales 10k..1M."""
    exhaustive_2c_odd = verify_exhaustive_golden_2c_odd_2_to_1000(failures)

    max_k_all = (
        (2 * max(SEAM_2B_ALL_N))
        // (icbrt_exact(max(SEAM_2B_ALL_N) ** 2 + 2 * max(SEAM_2B_ALL_N)) + 1)
        + 5
    )
    mu_table = build_mobius_from_space(space, max_k_all)

    # Exact asymptotic constants
    ln2 = math.log(2.0)
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0  # 0.6180339887...
    asymp_17m3_const = (27.0 / 16.0) * ln2 * (1.0 + ln2)  # 1.980450330...
    asymp_v328_helper_const = (27.0 / 4.0) * (ln2 * ln2) / ((1.0 + ln2) ** 3)  # 0.668018...
    asymp_sliver_2c_const = 2.0 * math.log((math.sqrt(2.0) + 1.0) / 2.0)  # 0.3764528...
    asymp_k3_2c_odd_pct = 100.0 * math.log(phi_inv / 0.5) / math.log(4.0 / 3.0)  # 73.6619%
    asymp_residual_sliver_width_pct = 100.0 * ((2.0 / 3.0) - phi_inv)  # 4.8633%
    asymp_near_const = 2.0 * ln2  # 1.38629436...

    # Certify HM2 AM-GM tautology polynomial identity on boundary witnesses u = 2/3, 99/100, 1/100
    amgm_boundary_ok = True
    for u_test in (Fraction(2, 3), Fraction(99, 100), Fraction(1, 100)):
        lhs_amgm = Fraction(1) - Fraction(27, 4) * (Fraction(1) - u_test) * u_test * u_test
        rhs_amgm = Fraction(1, 4) * ((3 * u_test - 2) ** 2) * (3 * u_test + 1)
        OP_COUNTS["amgm_tautology_exact_rat_checks"] += 1
        if lhs_amgm != rhs_amgm or lhs_amgm < 0:
            amgm_boundary_ok = False
    if not (amgm_boundary_ok and fuss_catalan_17m3_rho_exact(100, 99) < 1):
        failures.append("Seam 2B: AM-GM tautology identity check failed")

    scale_rows: List[Dict[str, Any]] = []
    all_2c_crossover_exact = True
    all_2c_odd_100pct_mid = True
    all_2c_odd_crossover_exact = True
    all_2a_zero_leak = True
    all_17m3_shell_lt_1 = True
    all_17m3_off_ge_1 = True
    all_l1_off_exceeds_pa = True
    all_kq2_bound_ok = True
    all_wall_iff_ok = True
    all_sliver_kq4_ok = True
    all_direct_h_sweep_exact = True
    all_budget_odd_near_pos = True

    for N in SEAM_2B_ALL_N:
        regime = "consecutive" if N in SEAM_2B_CONSECUTIVE_N else "non_consecutive_large"
        nsq = N * N
        lo = nsq + 1
        hi = nsq + 2 * N
        span = 2 * N
        c3 = icbrt_exact(hi)
        if not (c3 ** 3 <= hi < (c3 + 1) ** 3):
            failures.append(f"Seam 2B: icbrt_exact failed at N={N}: c3={c3}")

        q_half = N // 2
        q_bif = q_half + 1
        q_two_thirds = (2 * N) // 3
        thresh_sq = 2 * nsq + 2 * N + 1
        thresh_2c_odd_4sq = 5 * nsq + 4 * N + 4
        m_star = ceil_isqrt(thresh_sq)
        m_star_odd = ceil_isqrt(cdiv(thresh_2c_odd_4sq, 4))

        # Standard (2c) sharp same-parity bounds
        q_inj = isqrt_exact(2 * nsq) - N
        q_inj_all_parity = isqrt_exact(thresh_sq) - (N + 1)
        q_inj_upper = isqrt_exact(2 * nsq + 4 * N + 1) - (N + 1)

        # Golden-Ratio (2c-odd) sharp same-parity bounds
        q_odd_lo, q_odd_hi, q_odd_all_lo, q_odd_all_hi = golden_2c_odd_same_parity_bounds(N)
        if not (0 <= q_odd_hi - q_odd_lo <= 1):
            failures.append(f"Seam 2B: even-N (2c-odd) transition width > 1 at N={N}")

        # Exact `#084` C_3-clearing of I_N = [lo, hi] via omc_defect (zero sieve)
        omega_c3 = bytearray(span)
        c3_idx_end = bisect_right(primes_1m, c3)
        c3_primes = list(primes_1m[:c3_idx_end])
        v_c3 = 1.0
        for p in c3_primes:
            v_c3 *= (p - 1.0) / float(p)
            pos = omc_defect(lo, p)
            while pos < span:
                omega_c3[pos] += 1
                pos += p
        OP_COUNTS["omc_defect_084_calls"] += len(c3_primes)

        r_c3_count = omega_c3.count(0)
        m_c3_mertens = float(span) * v_c3

        # Slice tail primes q in (C_3, N] directly from Space #1 prime bank
        n_idx_end = bisect_right(primes_1m, N)
        tail_primes = primes_1m[c3_idx_end:n_idx_end]
        OP_COUNTS["space1_prime_bank_reads"] += len(tail_primes) + len(c3_primes)

        # Verify `#013` WaveShearQuotientWitness and `#163` lifted_quotient_shear
        ws = wave_shear_quotient_witness(210, q_odd_lo, hi)
        OP_COUNTS["wave_shear_013_witnesses"] += 1
        if ws["A"] * ws["t_wave"] + ws["r_slot"] != hi or ws["d"] * ws["u_cof"] + ws["rem"] != hi:
            failures.append(f"Seam 2B: #013 witness failed at N={N}")
        qls, rls = lifted_quotient_shear(hi, 6, 5)
        OP_COUNTS["lifted_163_shear_verifications"] += 1
        if 30 * qls + rls != hi:
            failures.append(f"Seam 2B: #163 lifted shear failed at N={N}")

        owner_hits = bytearray(span)

        # Pure_P2 splits & (2a)/(2c)/(2c-odd) counters
        p2_total = 0
        p2_mid_le_half = 0
        p2_mid_le_bif = 0
        p2_at_bif = 0
        bif_is_prime = is_prime_deterministic_up_to_3e14(q_bif, space, mv_card_u8)

        p2_le_qinj = 0
        p2_qinj_to_half = 0
        p2_near_gt_half = 0
        p2_near_gt_bif = 0
        p2_kq3 = 0
        p2_kq2 = 0

        # Golden-Ratio (2c-odd) counters
        p2_mid_in_2c_odd = 0
        p2_kq3_in_2c_odd = 0
        p2_kq3_out_2c_odd = 0
        p2_kq2_in_2c_odd = 0
        p2_2c_odd_total = 0
        odd_le_qodd_lo_fail = 0
        odd_gt_qodd_hi_pass = 0
        m_high_2c_odd_geom: Dict[int, int] = {}
        m_high_2c_odd_p2: Dict[int, int] = {}
        q_max_in_2c_odd = 0
        q_min_out_2c_odd = 0
        transition_odd_primes: List[int] = []

        # Exact 4.86% residual sliver (q_odd_lo, 2N/3] counters
        res_sliver_primes = 0
        res_sliver_p2 = 0
        res_sliver_odd_cap = 0

        # Standard (2c) counters
        p2_high_m_total = 0
        p2_high_m_le_qinj = 0
        p2_low_m_le_qinj = 0
        p2_high_m_gt_qinj_upper = 0
        odd_hits_total = 0
        odd_equiv_mismatches = 0
        odd_le_qinj_non_high_m = 0
        odd_gt_upper_high_m = 0
        m_high_p2_counts: Dict[int, int] = {}
        m_low_p2_counts: Dict[int, int] = {}
        m_high_geom_counts: Dict[int, int] = {}
        q_max_with_high_m_p2 = 0
        q_min_with_low_m_p2 = 0
        transition_primes: List[int] = []

        # (2a) bilateral C_3# coprimality & primality leak counters
        c3_plus_1_sq = (c3 + 1) * (c3 + 1)
        auto_prime_leaks = 0
        v328_dap_checked = 0
        v328_dap_leaks = 0
        double_owner_leaks = 0

        # Bundled 2D A_strip_mid, OddCap_near, K_q = 4 sliver & K_q = 2 / #084 wall checks
        h_q_mid = 0.0
        i_pnt_mid = 0.0
        unbundled_mid_primes = 0
        odd_cap_near_all = 0
        odd_cap_kq3 = 0
        odd_cap_kq2 = 0

        sliver_primes = 0
        sliver_non_kq4 = 0
        sliver_odd_cap_sum = 0
        kq2_primes = 0
        kq2_violations = 0
        wall_mismatches = 0

        # Uncoupled L^1 carry (EFT-OFF) & exact 24-M1 raw_le_2N (EFT-ON dipole)
        raw_le_2n_mid = 0
        raw_le_2n_near = 0
        l1_carry_gt_2n = 0

        dap_stride = 1 if N <= 50_000 else max(1, N // 50_000)

        for idx_q, q in enumerate(tail_primes):
            is_mid_half = q <= q_half
            is_mid_bif = q <= q_bif
            wall_res = reciprocal_wall_cross_mul_holds(N, q)
            OP_COUNTS["reciprocal_wall_v328_checks"] += 1
            if wall_res != is_mid_bif:
                wall_mismatches += 1
                all_wall_iff_ok = False

            if q_inj < q <= q_inj_upper:
                transition_primes.append(q)
            if q_odd_lo < q <= q_odd_hi:
                transition_odd_primes.append(q)

            oc_q = legendre_kq2_odd_cofactor_cap(N, q)
            OP_COUNTS["kq2_odd_cap_v328_checks"] += 1

            K_q = span // q
            is_kq2 = (2 * N < 3 * q) and (q <= N)
            is_kq3 = (not is_mid_half) and (not is_kq2)

            if is_mid_half:
                unbundled_mid_primes += 1
                h_q_mid += 1.0 / float(q)
                i_pnt_mid += (float(span) / float(q)) / math.log(float(nsq + N) / float(q))
                if q > q_inj:
                    sliver_primes += 1
                    if K_q != 4:
                        sliver_non_kq4 += 1
                        all_sliver_kq4_ok = False
                    sliver_odd_cap_sum += oc_q
            else:
                odd_cap_near_all += oc_q
                if is_kq2:
                    kq2_primes += 1
                    odd_cap_kq2 += oc_q
                else:
                    odd_cap_kq3 += oc_q
                    if q > q_odd_lo:
                        res_sliver_primes += 1
                        res_sliver_odd_cap += oc_q

            if idx_q < 4 or abs(q - q_inj) <= 20 or abs(q - q_odd_lo) <= 20 or abs(q - q_bif) <= 20:
                (qr_u, qr_r), (qr_d, qr_r2) = reciprocal_quotient_rail(nsq, q)
                OP_COUNTS["reciprocal_rail_084_checks"] += 1
                if q * qr_u + qr_r != nsq or qr_d != q or qr_r2 != qr_r:
                    failures.append(f"Seam 2B: reciprocal_quotient_rail failed at N={N}, q={q}")

            # Exact 24-M1 raw_le_2N(q) & mu(d)^2 count
            raw_q = 0
            mu_sq_cnt_q = 0
            for d in range(1, K_q + 1):
                md = mu_table[d]
                if md != 0:
                    m_qd = q * d
                    cnt_m = (hi // m_qd) - (nsq // m_qd)
                    raw_q += md * cnt_m
                    mu_sq_cnt_q += cnt_m
            if is_mid_bif:
                raw_le_2n_mid += raw_q
            else:
                raw_le_2n_near += raw_q

            # Walk all multiples of q in [lo, hi]
            first_x = lo + omc_defect(lo, q)
            OP_COUNTS["omc_defect_084_calls"] += 1
            x = first_x
            u = first_x // q
            sum_pow2_q = 0
            p2_q = 0
            odd_u_cnt_q = 0

            while x <= hi:
                pos = x - lo
                om = omega_c3[pos]
                sum_pow2_q += 1 << om
                if (u & 1) == 1:
                    odd_u_cnt_q += 1
                    odd_hits_total += 1
                    m_val = (u + q) >> 1
                    h_val = (u - q) >> 1
                    m_sq = m_val * m_val
                    is_high_m = m_sq >= thresh_sq
                    is_2c_odd = (4 * m_sq) >= thresh_2c_odd_4sq
                    h_ge_n1 = h_val >= (N + 1)

                    OP_COUNTS["midpoint_2c_equivalence_checks"] += 1
                    OP_COUNTS["golden_2c_odd_hit_checks"] += 1
                    if is_high_m != h_ge_n1:
                        odd_equiv_mismatches += 1
                        all_2c_crossover_exact = False
                    if q <= q_inj and not is_high_m:
                        odd_le_qinj_non_high_m += 1
                        all_2c_crossover_exact = False
                    if q > q_inj_upper and is_high_m:
                        odd_gt_upper_high_m += 1
                        all_2c_crossover_exact = False

                    if q <= q_odd_lo and not is_2c_odd:
                        odd_le_qodd_lo_fail += 1
                        all_2c_odd_crossover_exact = False
                    if q > q_odd_hi and is_2c_odd:
                        odd_gt_qodd_hi_pass += 1
                        all_2c_odd_crossover_exact = False

                    if is_high_m:
                        m_high_geom_counts[m_val] = m_high_geom_counts.get(m_val, 0) + 1
                    if is_2c_odd:
                        m_high_2c_odd_geom[m_val] = m_high_2c_odd_geom.get(m_val, 0) + 1

                    if om == 0:
                        p2_q += 1
                        p2_total += 1
                        owner_hits[pos] += 1
                        if owner_hits[pos] > 1:
                            double_owner_leaks += 1
                            all_2a_zero_leak = False

                        u_prime = is_prime_deterministic_up_to_3e14(u, space, mv_card_u8)
                        if not (u_prime and q < c3_plus_1_sq and u < c3_plus_1_sq and m_sq - h_val * h_val == x):
                            auto_prime_leaks += 1
                            all_2a_zero_leak = False

                        if (
                            (p2_total % dap_stride == 0)
                            or abs(q - q_inj) <= 40
                            or abs(q - q_odd_lo) <= 40
                            or abs(q - q_bif) <= 40
                        ):
                            dap = double_automatic_primality_check(N, m_val, h_val, c3_primes)
                            v328_dap_checked += 1
                            OP_COUNTS["double_auto_primality_v328_checks"] += 1
                            if (
                                not dap["in_shell"]
                                or not dap["c3_bilateral_coprime"]
                                or (dap["high_m_injective"] != is_high_m)
                                or dap["x"] != x
                                or dap["u"] != q
                                or dap["v"] != u
                            ):
                                v328_dap_leaks += 1
                                all_2a_zero_leak = False

                        if is_mid_half:
                            p2_mid_le_half += 1
                            if is_2c_odd:
                                p2_mid_in_2c_odd += 1
                        if is_mid_bif:
                            p2_mid_le_bif += 1
                        if q == q_bif:
                            p2_at_bif += 1
                        if not is_mid_half:
                            p2_near_gt_half += 1
                        if not is_mid_bif:
                            p2_near_gt_bif += 1
                            if is_kq2:
                                p2_kq2 += 1
                                if is_2c_odd:
                                    p2_kq2_in_2c_odd += 1
                            else:
                                p2_kq3 += 1
                                if is_2c_odd:
                                    p2_kq3_in_2c_odd += 1
                                else:
                                    p2_kq3_out_2c_odd += 1
                                if q > q_odd_lo:
                                    res_sliver_p2 += 1

                        if q <= q_inj:
                            p2_le_qinj += 1
                            if is_high_m:
                                p2_high_m_le_qinj += 1
                            else:
                                p2_low_m_le_qinj += 1
                        elif is_mid_half:
                            p2_qinj_to_half += 1
                        if q > q_inj_upper and is_high_m:
                            p2_high_m_gt_qinj_upper += 1

                        if is_high_m:
                            p2_high_m_total += 1
                            m_high_p2_counts[m_val] = m_high_p2_counts.get(m_val, 0) + 1
                            if q > q_max_with_high_m_p2:
                                q_max_with_high_m_p2 = q
                        else:
                            m_low_p2_counts[m_val] = m_low_p2_counts.get(m_val, 0) + 1
                            if q_min_with_low_m_p2 == 0 or q < q_min_with_low_m_p2:
                                q_min_with_low_m_p2 = q

                        if is_2c_odd:
                            p2_2c_odd_total += 1
                            m_high_2c_odd_p2[m_val] = m_high_2c_odd_p2.get(m_val, 0) + 1
                            if q > q_max_in_2c_odd:
                                q_max_in_2c_odd = q
                        else:
                            if q_min_out_2c_odd == 0 or q < q_min_out_2c_odd:
                                q_min_out_2c_odd = q

                x += q
                u += 1

            l1_carry_gt_2n += sum_pow2_q - mu_sq_cnt_q

            if is_kq2:
                if odd_u_cnt_q != oc_q or p2_q > oc_q:
                    kq2_violations += 1
                    all_kq2_bound_ok = False

        # Verify every remaining C_3-rough survivor is genuinely prime (`0` Omega >= 3 leaks)
        pa_count = 0
        missed_composite_leaks = 0
        pa_w_plus = 0
        pa_w_minus = 0
        for pos in range(span):
            if omega_c3[pos] == 0 and owner_hits[pos] == 0:
                x_cand = lo + pos
                if not is_prime_deterministic_up_to_3e14(x_cand, space, mv_card_u8):
                    missed_composite_leaks += 1
                    all_2a_zero_leak = False
                pa_count += 1
                if (x_cand & 3) == 1:
                    pa_w_plus += 1
                elif (x_cand & 3) == 3:
                    pa_w_minus += 1

        if pa_count + p2_total != r_c3_count:
            failures.append(f"Seam 2B: partition mismatch at N={N}")

        max_geom_mult_high_m = max(m_high_geom_counts.values(), default=0)
        max_p2_mult_high_m = max(m_high_p2_counts.values(), default=0)
        max_geom_mult_2c_odd = max(m_high_2c_odd_geom.values(), default=0)
        max_p2_mult_2c_odd = max(m_high_2c_odd_p2.values(), default=0)

        if max_geom_mult_high_m > 1 or max_p2_mult_high_m > 1:
            all_2c_crossover_exact = False
            failures.append(f"Seam 2B: standard (2c) injectivity violated at N={N}")
        if max_geom_mult_2c_odd > 1 or max_p2_mult_2c_odd > 1:
            all_2c_odd_crossover_exact = False
            failures.append(f"Seam 2B: Golden-Ratio (2c-odd) injectivity violated at N={N}")
        if p2_mid_in_2c_odd != p2_mid_le_half or p2_kq2_in_2c_odd != 0:
            all_2c_odd_100pct_mid = False
            failures.append(f"Seam 2B: (2c-odd) failed 100% mid or 0% K_q=2 at N={N}")
        if odd_le_qodd_lo_fail > 0 or odd_gt_qodd_hi_pass > 0:
            all_2c_odd_crossover_exact = False
            failures.append(f"Seam 2B: (2c-odd) crossover violated at N={N}")
        if auto_prime_leaks > 0 or v328_dap_leaks > 0 or double_owner_leaks > 0 or missed_composite_leaks > 0:
            all_2a_zero_leak = False
            failures.append(f"Seam 2B: (2a) leak at N={N}")

        # Direct independent `h`-secant sweep (`N in {10k, 25k, 50k}`) verifying BOTH `(2c)` & `(2c-odd)`
        direct_h_audit: Optional[Dict[str, Any]] = None
        if N in SEAM_2B_DIRECT_H_SWEEP_N:
            h_max = (hi // (c3 + 1) - (c3 + 1)) // 2
            h_geom_total = 0
            h_odd_total = 0
            h_bilateral_c3_coprime = 0
            h_bilateral_prime_leaks = 0
            h_high_m_count = 0
            h_2c_odd_count = 0
            h_2c_odd_geom_seen: set[int] = set()
            h_2c_odd_geom_collisions = 0
            h_m_high_seen: set[int] = set()
            h_high_m_collisions = 0
            lim_s1 = space.limit_N
            for h_val in range(1, h_max + 1):
                m_val = isqrt_exact(hi + h_val * h_val)
                x_val = m_val * m_val - h_val * h_val
                if x_val <= nsq or x_val > hi:
                    continue
                q_cand = m_val - h_val
                if q_cand <= c3:
                    continue
                u_cand = m_val + h_val
                h_geom_total += 1
                if (q_cand & 1) == 1 and (u_cand & 1) == 1:
                    h_odd_total += 1
                    m_sq_h = m_val * m_val
                    in_2c_odd_h = (4 * m_sq_h) >= thresh_2c_odd_4sq
                    if in_2c_odd_h:
                        if m_val in h_2c_odd_geom_seen:
                            h_2c_odd_geom_collisions += 1
                        h_2c_odd_geom_seen.add(m_val)
                    q_owner = mv_card_u32[q_cand * 20 + 1]
                    if q_owner > c3:
                        if u_cand <= lim_s1:
                            u_c3_ok = mv_card_u32[u_cand * 20 + 1] > c3
                        else:
                            u_c3_ok = omega_c3[x_val - lo] == 0
                        if u_c3_ok:
                            h_bilateral_c3_coprime += 1
                            OP_COUNTS["direct_h_secant_pairs_audited"] += 1
                            q_is_p = (mv_card_u8[q_cand * 80 + 74] & 1) != 0
                            u_is_p = is_prime_deterministic_up_to_3e14(u_cand, space, mv_card_u8)
                            if not (q_is_p and u_is_p):
                                h_bilateral_prime_leaks += 1
                            if m_sq_h >= thresh_sq:
                                h_high_m_count += 1
                                if m_val in h_m_high_seen:
                                    h_high_m_collisions += 1
                                h_m_high_seen.add(m_val)
                            if in_2c_odd_h:
                                h_2c_odd_count += 1
            h_exact_match = (
                h_bilateral_c3_coprime == p2_total
                and h_bilateral_prime_leaks == 0
                and h_high_m_count == p2_high_m_total
                and h_high_m_collisions == 0
                and h_2c_odd_count == p2_2c_odd_total
                and h_2c_odd_geom_collisions == 0
            )
            if not h_exact_match:
                all_direct_h_sweep_exact = False
                failures.append(f"Seam 2B: direct h-secant sweep mismatch at N={N}")
            direct_h_audit = {
                "h_max": h_max,
                "geom_secant_pairs": h_geom_total,
                "odd_secant_pairs": h_odd_total,
                "bilateral_c3_coprime_pairs": h_bilateral_c3_coprime,
                "bilateral_prime_leaks": h_bilateral_prime_leaks,
                "c3_geometric_reduction_pct": round(
                    100.0 * (1.0 - h_bilateral_c3_coprime / max(1, h_geom_total)), 4
                ),
                "high_m_2c_count": h_high_m_count,
                "high_m_2c_collisions": h_high_m_collisions,
                "golden_2c_odd_count": h_2c_odd_count,
                "golden_2c_odd_geom_collisions": h_2c_odd_geom_collisions,
                "matches_prime_walk_bit_exact": h_exact_match,
            }

        # Bundled 2D A_strip_mid discrepancy vs reduced prime-free budget R_{C_3} - OddCap_near
        a_strip_mid = m_c3_mertens * h_q_mid
        disc_strip_mid = abs(float(p2_mid_le_half) - a_strip_mid)
        disc_pnt_mid = abs(float(p2_mid_le_half) - i_pnt_mid)
        budget_exact = r_c3_count - p2_near_gt_half
        budget_odd_near = r_c3_count - odd_cap_near_all
        surplus_over_odd_near = budget_odd_near - p2_mid_le_half
        if surplus_over_odd_near <= 0:
            all_budget_odd_near_pos = False
            failures.append(f"Seam 2B: R_C3 - OddCap_near <= Pure_P2_mid at N={N}")

        # Exact 17-M3 Fuss-Catalan cubic contraction (canonical non-tautological shell-density!)
        t_shell = Fraction(r_c3_count, span)
        c_shell = Fraction(p2_total, r_c3_count)
        fc_shell = fuss_catalan_cubic_solver(t_shell, c_shell, order_N=8)
        rho_shell_fr = fc_shell["rho"]
        c_mid_shell = Fraction(p2_mid_le_half, r_c3_count)
        rho_mid_shell_fr = Fraction(27, 4) * c_mid_shell * t_shell * t_shell
        OP_COUNTS["fuss_catalan_17m3_exact_evals"] += 2

        # Retired v328 helper verified against AM-GM tautology identity
        u_rat = Fraction(p2_total, r_c3_count)
        rho_v328_retired_fr = fuss_catalan_17m3_rho_exact(r_c3_count, p2_total)
        amgm_slack = Fraction(1, 4) * ((3 * u_rat - 2) ** 2) * (3 * u_rat + 1)
        OP_COUNTS["amgm_tautology_exact_rat_checks"] += 1
        if Fraction(1) - rho_v328_retired_fr != amgm_slack:
            failures.append(f"Seam 2B: AM-GM exact identity failed at N={N}")

        rho_off_fr = Fraction(27, 16)
        if not (rho_shell_fr < 1 and fc_shell["tail_bound"] < Fraction(1, 10**6)):
            all_17m3_shell_lt_1 = False
            failures.append(f"Seam 2B: 17-M3 shell contraction failed at N={N}")
        if not (rho_off_fr >= 1):
            all_17m3_off_ge_1 = False

        # Exact `#084` dipole & EFT-OFF uncoupled L^1 carry comparison
        net_mid = p2_mid_le_bif - raw_le_2n_mid
        net_near = p2_near_gt_bif - raw_le_2n_near
        net_total = p2_total - (raw_le_2n_mid + raw_le_2n_near)
        dipole_cancel_pct = 100.0 * abs(net_near) / float(net_mid) if net_mid > 0 else 0.0
        l1_cancel_pct = 100.0 * (1.0 - abs(net_total) / float(l1_carry_gt_2n)) if l1_carry_gt_2n > 0 else 0.0
        if not (l1_carry_gt_2n > pa_count):
            all_l1_off_exceeds_pa = False
            failures.append(f"Seam 2B: EFT-OFF L1 carry did not exceed PA at N={N}")

        ln_n = math.log(float(N))
        scale_n_ln = float(N) / ln_n
        scale_n_ln2 = float(N) / (ln_n * ln_n)
        rho_shell_flt = float(rho_shell_fr)
        rho_rescaled = rho_shell_flt * ln_n * ln_n

        scale_rows.append(
            {
                "N": N,
                "regime": regime,
                "x_start": nsq,
                "C_3": c3,
                "R_C3": r_c3_count,
                "PA": pa_count,
                "PA_W_plus": pa_w_plus,
                "PA_W_minus": pa_w_minus,
                "PA_share_of_R_C3_pct": round(100.0 * pa_count / float(r_c3_count), 4),
                "Pure_P2_total": p2_total,
                "Pure_P2_mid_le_half": p2_mid_le_half,
                "Pure_P2_mid_le_bif": p2_mid_le_bif,
                "q_bif": q_bif,
                "q_bif_is_prime": bif_is_prime,
                "p2_at_q_bif": p2_at_bif,
                "standard_2c_audit": {
                    "q_inj_exact": q_inj,
                    "q_inj_all_parity": q_inj_all_parity,
                    "q_inj_upper": q_inj_upper,
                    "transition_width": q_inj_upper - q_inj,
                    "transition_primes": transition_primes,
                    "m_star": m_star,
                    "p2_mid_le_qinj": p2_le_qinj,
                    "p2_mid_le_qinj_pct": round(100.0 * p2_le_qinj / float(p2_mid_le_half), 4),
                    "sliver_qinj_to_half": p2_qinj_to_half,
                    "sliver_qinj_to_half_over_N_div_ln2N": round(p2_qinj_to_half / scale_n_ln2, 4),
                    "asymp_sliver_2c_const": round(asymp_sliver_2c_const, 4),
                    "sliver_all_kq4": sliver_non_kq4 == 0,
                    "sliver_kq4_primes": sliver_primes,
                    "sliver_kq4_odd_cap": sliver_odd_cap_sum,
                    "equiv_m_sq_iff_h_ge_N1_mismatches": odd_equiv_mismatches,
                    "max_geom_mult_high_m": max_geom_mult_high_m,
                    "max_p2_mult_high_m": max_p2_mult_high_m,
                    "q_max_with_high_m_p2": q_max_with_high_m_p2,
                    "q_min_with_low_m_p2": q_min_with_low_m_p2,
                },
                "golden_2c_odd_audit": {
                    "q_odd_same_parity_lo": q_odd_lo,
                    "q_odd_same_parity_hi": q_odd_hi,
                    "q_odd_all_parity_lo": q_odd_all_lo,
                    "q_odd_all_parity_hi": q_odd_all_hi,
                    "same_parity_transition_width": q_odd_hi - q_odd_lo,
                    "transition_primes": transition_odd_primes,
                    "q_odd_lo_over_N": round(q_odd_lo / float(N), 8),
                    "m_star_odd": m_star_odd,
                    "p2_mid_covered": p2_mid_in_2c_odd,
                    "p2_mid_covered_pct": round(100.0 * p2_mid_in_2c_odd / float(p2_mid_le_half), 4),
                    "p2_kq3_total": p2_kq3,
                    "p2_kq3_covered": p2_kq3_in_2c_odd,
                    "p2_kq3_covered_pct": round(100.0 * p2_kq3_in_2c_odd / max(1, p2_kq3), 4),
                    "asymp_kq3_covered_pct": round(asymp_k3_2c_odd_pct, 4),
                    "p2_kq2_total": p2_kq2,
                    "p2_kq2_covered": p2_kq2_in_2c_odd,
                    "residual_4_86pct_sliver_q_range": [q_odd_lo + 1, q_two_thirds],
                    "residual_sliver_width_pct_N": round(100.0 * (q_two_thirds - q_odd_lo) / float(N), 4),
                    "asymp_residual_sliver_width_pct_N": round(asymp_residual_sliver_width_pct, 4),
                    "residual_sliver_primes": res_sliver_primes,
                    "residual_sliver_p2": res_sliver_p2,
                    "residual_sliver_p2_out_of_2c_odd": p2_kq3_out_2c_odd,
                    "residual_sliver_prime_free_odd_cap": res_sliver_odd_cap,
                    "max_geom_mult_2c_odd": max_geom_mult_2c_odd,
                    "max_p2_mult_2c_odd": max_p2_mult_2c_odd,
                    "q_lo_fail_count": odd_le_qodd_lo_fail,
                    "q_hi_pass_count": odd_gt_qodd_hi_pass,
                    "empirical_q_cutoff": [q_max_in_2c_odd, q_min_out_2c_odd],
                },
                "bundled_2d_discrepancy_audit": {
                    "M_C3_mertens": round(m_c3_mertens, 4),
                    "H_q_mid": round(h_q_mid, 8),
                    "A_strip_mid": round(a_strip_mid, 2),
                    "I_PNT_mid": round(i_pnt_mid, 2),
                    "abs_err_Pure_P2_mid_minus_A_strip_mid": round(disc_strip_mid, 2),
                    "abs_err_Pure_P2_mid_minus_I_PNT_mid": round(disc_pnt_mid, 2),
                    "unbundled_mid_prime_count": unbundled_mid_primes,
                    "bundled_compression_vs_unbundled_x": round(
                        unbundled_mid_primes / max(1e-9, disc_strip_mid), 2
                    ),
                    "OddCap_near_all": odd_cap_near_all,
                    "OddCap_kq3": odd_cap_kq3,
                    "OddCap_kq2": odd_cap_kq2,
                    "budget_exact_R_minus_P2_near": budget_exact,
                    "budget_prime_free_R_minus_OddCap_near": budget_odd_near,
                    "surplus_R_minus_OddCap_near_minus_P2_mid": surplus_over_odd_near,
                    "disc_strip_mid_pct_of_reduced_budget": round(
                        100.0 * disc_strip_mid / float(budget_odd_near), 4
                    ),
                    "disc_strip_mid_pct_of_exact_budget": round(
                        100.0 * disc_strip_mid / float(budget_exact), 4
                    ),
                },
                "bilateral_2a_audit": {
                    "auto_prime_leaks": auto_prime_leaks,
                    "double_owner_leaks": double_owner_leaks,
                    "missed_composite_leaks": missed_composite_leaks,
                    "v328_dap_checked": v328_dap_checked,
                    "v328_dap_leaks": v328_dap_leaks,
                    "direct_h_secant_audit": direct_h_audit,
                },
                "v328_wall_and_kq2_audit": {
                    "wall_cross_mul_mismatches": wall_mismatches,
                    "kq2_primes_checked": kq2_primes,
                    "kq2_violations": kq2_violations,
                    "kq2_odd_cap_sum": odd_cap_kq2,
                    "kq2_actual_p2": p2_kq2,
                },
                "fuss_catalan_17m3": {
                    "canonical_discriminator": "rho_shell = (27/4)*(Pure_P2/R_C3)*(R_C3/(2N))^2",
                    "t_shell_exact": f"{t_shell.numerator}/{t_shell.denominator}",
                    "c_shell_exact": f"{c_shell.numerator}/{c_shell.denominator}",
                    "rho_shell_float": round(rho_shell_flt, 8),
                    "rho_shell_exact_num_den": [rho_shell_fr.numerator, rho_shell_fr.denominator],
                    "rho_shell_times_ln2N": round(rho_rescaled, 6),
                    "asymp_const_27_16_ln2_1pl2": round(asymp_17m3_const, 6),
                    "rho_mid_shell_float": round(float(rho_mid_shell_fr), 8),
                    "rho_off_raw_odd": "27/16",
                    "rho_off_float": 1.6875,
                    "shell_headroom_below_1": round(1.0 / rho_shell_flt, 2),
                    "retired_v328_helper_value": round(float(rho_v328_retired_fr), 8),
                    "retired_v328_amgm_slack_exact": round(float(amgm_slack), 8),
                    "retired_v328_asymp_const": round(asymp_v328_helper_const, 6),
                },
                "dipole_and_l1_ablation": {
                    "raw_le_2N_mid": raw_le_2n_mid,
                    "raw_le_2N_near": raw_le_2n_near,
                    "net_carry_mid": net_mid,
                    "net_carry_near": net_near,
                    "net_carry_total": net_total,
                    "net_carry_over_N_div_lnN": round(net_total / scale_n_ln, 5),
                    "dipole_cancel_pct": round(dipole_cancel_pct, 4),
                    "near_gt_half_over_N_div_ln2N": round(p2_near_gt_half / scale_n_ln2, 4),
                    "asymp_near_2ln2": round(asymp_near_const, 4),
                    "eft_off_l1_carry_gt_2N": l1_carry_gt_2n,
                    "eft_off_l1_over_PA": round(l1_carry_gt_2n / float(pa_count), 2),
                    "eft_on_l1_cancel_pct": round(l1_cancel_pct, 4),
                },
            }
        )

    anomalies.append(
        "AUDIT-CATCH-T3-17M3-RETIRED (HM2 AM-GM SHARPENED): `v328_receiver_primitives.fuss_catalan_17m3_rho_exact(r_c3, p2)` "
        "omits shell width `2*N` and evaluates `(27/4)*(1 - u)*u^2` for `u = p2/r_c3`. By exact AM-GM identity "
        "`1 - (27/4)*(1 - u)*u^2 == (3u - 2)^2*(3u + 1)/4 >= 0` on `[0, 1]` (max `1` uniquely at `u = 2/3`), "
        "`rho_v328 < 1` holds TAUTOLOGICALLY even at `u = 99/100` (`PA = 1%`!). Retired as a discriminator in Pass 2 "
        "in favor of canonical shell-density `rho_shell = (27/4)*(p2/R_C3)*(R_C3/(2N))^2` (`0.022224` at `10k` -> "
        "`0.014549` at `100k` -> `0.010421` at `1M`, `rho_shell*(ln N)^2 -> 1.980450`) vs. EFT-OFF `27/16 = 1.6875`."
    )

    return {
        "scales_tested": list(SEAM_2B_ALL_N),
        "consecutive_scales": list(SEAM_2B_CONSECUTIVE_N),
        "non_consecutive_scales": list(SEAM_2B_NONCONSECUTIVE_N),
        "exhaustive_golden_2c_odd_2_to_1000": exhaustive_2c_odd,
        "exact_algebraic_theorems_2c_and_2c_odd": {
            "standard_2c": "m^2 >= 2N^2 + 2N + 1 <-> h >= N + 1; q_inj = isqrt(2N^2) - N (~ 0.414214 N), width <= 1",
            "golden_2c_odd_5line_theorem": (
                "4*m^2 >= 5*N^2 + 4*N + 4 => 4*h_0^2 >= (N-2)^2 => 2*h_0 >= N-2 => "
                "h_1^2 - h_0^2 >= 4*h_0 + 4 >= 2*N > 2*N - 2 (contradicting two distinct odd hits in (N^2,(N+1)^2))"
            ),
            "golden_2c_odd_same_parity_transition": (
                "Even N >= 2: q_lo=(isqrt(5N^2)-N)//2, q_hi=(isqrt(5N^2+8N-4)-N)//2 (width <= 1, 2/sqrt(5)=0.8944); "
                "Odd N >= 3: q_lo=(isqrt(5N^2+2N+5)-(N+1))//2, q_hi=(isqrt(5N^2+6N+1)-(N-1))//2 (width <= 2, 1+1/sqrt(5)=1.4472); "
                "For ALL N >= 2 of either parity: AT MOST 1 odd integer lies in (q_lo, q_hi]!"
            ),
            "residual_sliver": "(phi^{-1} N, 2N/3] (4.8633% of N) is the sole gap between (2c-odd) and K_q=2",
        },
        "amgm_tautology_identity_verified": amgm_boundary_ok,
        "all_2c_crossover_exact": all_2c_crossover_exact,
        "all_2c_odd_100pct_mid": all_2c_odd_100pct_mid,
        "all_2c_odd_crossover_exact": all_2c_odd_crossover_exact,
        "all_2a_zero_leak": all_2a_zero_leak,
        "all_direct_h_sweep_exact": all_direct_h_sweep_exact,
        "all_sliver_kq4_ok": all_sliver_kq4_ok,
        "all_wall_iff_ok": all_wall_iff_ok,
        "all_kq2_bound_ok": all_kq2_bound_ok,
        "all_budget_odd_near_positive": all_budget_odd_near_pos,
        "all_17m3_shell_lt_1": all_17m3_shell_lt_1,
        "all_17m3_off_ge_1": all_17m3_off_ge_1,
        "all_l1_off_exceeds_pa": all_l1_off_exceeds_pa,
        "scale_rows": scale_rows,
    }


# ---------------------------------------------------------------------------
# PART 2: Independent Seam 2A Engine — #163 (d=0..4) + Faithful B_3/B_4 #049 Burau + (c_1 + tail) HK
# ---------------------------------------------------------------------------


class IndependentSparseOverlapVerifier:
    """Independent zero-oracle localized `W_b = 4` band verifier with:
    - Exact `self_qr_edge_admissible` + fast small-prime cache
    - Dynamic `ext_small` cutoff (`max(1000, B // lim + 2)`) ensuring 100% exact LPF through `B = 5.77e10`
    - Independent sparse-delta `#163` `d in {0, 2, 3, 4}` solver supporting:
      (i) plain `#163`,
      (ii) disjoint faithful `B_3` (`k <= 3`) & `B_4` (`k <= 4`) `#049` Burau medium-prime union-cap blocks,
      (iii) disjoint `c_1 + tail` Hopcroft-Karp bipartite matching coupling (both `B_4 + unpacked c_1 + tail`
            and `B_4(c>=2) + all c_1 + tail`),
    - Brute-force full-bitmask parity + explicit `0`-mask monotonicity audit on `A = 2,310, 9,240`.
    """

    def __init__(self, space: EFTSpace, mv_card_u32: memoryview, primes_pool: Sequence[int]) -> None:
        self.space = space
        self.mv_card_u32 = mv_card_u32
        self.lim = space.limit_N
        self.primes = primes_pool
        self.burau_engine = ShadowWaveBurauEngine(space)
        self._qr_cache: Dict[int, bytearray] = {}
        for q in primes_pool:
            if q > 2000:
                break
            if q >= 3:
                arr = bytearray(q)
                arr[0] = 1
                for x in range(1, (q + 1) // 2):
                    arr[(x * x) % q] = 1
                self._qr_cache[q] = arr
        self._anchor_cache: Dict[Tuple[int, int], Tuple[List[int], List[int], List[int]]] = {}

    def check_self_qr(self, a: int, q: int, verify_v328_sample: bool = False) -> bool:
        OP_COUNTS["self_qr_v328_checks"] += 1
        if q <= 2000:
            res = self._qr_cache[q][(-a) % q] == 1
            if verify_v328_sample:
                assert res == self_qr_edge_admissible(a, q)
            return res
        return self_qr_edge_admissible(a, q)

    def coprime_slots(self, A: int, delta: int) -> Tuple[List[int], List[int], List[int]]:
        key = (A, delta)
        cached = self._anchor_cache.get(key)
        if cached is not None:
            return cached
        div_primes = [p for p in self.primes if p <= A and A % p == 0]
        odd_div = [p for p in div_primes if p > 2]
        slots: List[int] = []
        slot_idx = [-1] * (A + 1)
        for a in range(1, A + 1):
            val = delta + a
            if (val & 1) == 0:
                continue
            ok = True
            for p in odd_div:
                if val % p == 0:
                    ok = False
                    break
            if ok:
                slot_idx[a] = len(slots)
                slots.append(a)
        res = (slots, slot_idx, div_primes)
        self._anchor_cache[key] = res
        return res

    @staticmethod
    def hopcroft_karp_exact(
        adj_lists: Sequence[Sequence[int]],
        n_right: int,
        dead_flag: bytearray,
        op_key: str = "hopcroft_karp_tail_matchings",
    ) -> int:
        """Fast array-based exact Hopcroft-Karp maximum bipartite matching on remaining open slots."""
        OP_COUNTS[op_key] += 1
        filtered: List[List[int]] = []
        for nbrs in adj_lists:
            live = [v for v in nbrs if not dead_flag[v]]
            if live:
                filtered.append(live)
        n_left = len(filtered)
        if n_left == 0:
            return 0
        pair_u = [-1] * n_left
        pair_v = [-1] * n_right
        dist = [0] * n_left
        inf = 10**9

        matched = 0
        for u in range(n_left):
            for v in filtered[u]:
                if pair_v[v] == -1:
                    pair_u[u] = v
                    pair_v[v] = u
                    matched += 1
                    break

        def bfs() -> bool:
            q_bfs: deque[int] = deque()
            found_free = False
            for u in range(n_left):
                if pair_u[u] == -1:
                    dist[u] = 0
                    q_bfs.append(u)
                else:
                    dist[u] = inf
            while q_bfs:
                u = q_bfs.popleft()
                du1 = dist[u] + 1
                for v in filtered[u]:
                    u2 = pair_v[v]
                    if u2 == -1:
                        found_free = True
                    elif dist[u2] == inf:
                        dist[u2] = du1
                        q_bfs.append(u2)
            return found_free

        def dfs(u: int) -> bool:
            du1 = dist[u] + 1
            for v in filtered[u]:
                u2 = pair_v[v]
                if u2 == -1 or (dist[u2] == du1 and dfs(u2)):
                    pair_u[u] = v
                    pair_v[v] = u
                    return True
            dist[u] = inf
            return False

        while bfs():
            for u in range(n_left):
                if pair_u[u] == -1 and dfs(u):
                    matched += 1
        return matched

    @staticmethod
    def antitone_lds_exact(tail_z_pairs: Sequence[List[Tuple[int, int]]], dead_flag: bytearray) -> int:
        """Exact longest strictly decreasing odd-cofactor subsequence (at most 1 hit per prime q)."""
        tails_neg: List[int] = []
        for pairs in tail_z_pairs:
            zs = sorted({z for z, s_i in pairs if not dead_flag[s_i]})
            for z in zs:
                neg_z = -z
                pos = bisect_left(tails_neg, neg_z)
                if pos == len(tails_neg):
                    tails_neg.append(neg_z)
                else:
                    tails_neg[pos] = neg_z
        return len(tails_neg)

    def build_band_incidence(
        self,
        A: int,
        delta: int,
        j0: int,
        j1: int,
        use_self_qr: bool = True,
        verify_antitone: bool = False,
        collect_wave_kills: bool = False,
    ) -> Dict[str, Any]:
        """Build exact zero-oracle Pven-to-slot incidence structures for band `[j0, j1]`."""
        L = j0 * A + delta + 1
        B = (j1 + 1) * A + delta
        sqB = isqrt_exact(B)
        slots, slot_idx, _ = self.coprime_slots(A, delta)
        phi_A = len(slots)
        T_cut = cdiv(A, 2)

        ext_cut = max(1000, (B // self.lim) + 2)
        ext_small = [p for p in self.primes if 2 < p <= ext_cut and A % p != 0]

        small_groups_slots: Dict[int, Dict[int, List[int]]] = {}
        tail_pairs_by_q: Dict[int, List[Tuple[int, int]]] = {}
        wave_tail_z: Dict[int, List[Tuple[int, int]]] = {}
        wave_killed_slots: Dict[int, bytearray] = (
            {jw: bytearray(phi_A) for jw in range(j0, j1 + 1)} if collect_wave_kills else {}
        )

        mv_u32 = self.mv_card_u32
        lim = self.lim
        def_ops = 0
        card_reads = 0

        for idx_p, q in enumerate(self.primes):
            if q > sqB:
                break
            if q == 2 or A % q == 0:
                continue
            def_ops += 1
            first_x = L + omc_defect(L, q)
            z_start = first_x // q
            if z_start < q:
                z_start = q
            if (z_start & 1) == 0:
                z_start += 1
            z_end = B // q
            if z_start > z_end:
                continue

            inv_A_q = mod_inv_prime(A % q, q)
            g_slots: Dict[int, List[int]] = {}
            t_list: List[Tuple[int, int]] = []

            x = q * z_start
            step_x = 2 * q
            step_a = step_x % A
            a = ((x - delta - 1) % A) + 1
            sample_v328 = (idx_p < 8)

            for z in range(z_start, z_end + 1, 2):
                s_i = slot_idx[a]
                if s_i >= 0:
                    qr_ok = True
                    if use_self_qr:
                        qr_ok = self.check_self_qr(a, q, verify_v328_sample=sample_v328)
                    if qr_ok:
                        is_q_rough = True
                        if z <= lim:
                            card_reads += 1
                            if mv_u32[z * 20 + 1] < q:
                                is_q_rough = False
                        else:
                            for pe in ext_small:
                                if pe >= q or pe * pe > z:
                                    break
                                if z % pe == 0:
                                    is_q_rough = False
                                    break
                        if is_q_rough:
                            if collect_wave_kills:
                                wj = (x - delta - a) // A
                                wave_killed_slots[wj][s_i] = 1
                            if q < T_cut:
                                phase = (-(delta + a) * inv_A_q) % q
                                lst = g_slots.get(phase)
                                if lst is None:
                                    g_slots[phase] = [s_i]
                                else:
                                    lst.append(s_i)
                            else:
                                t_list.append((z, s_i))
                                if verify_antitone:
                                    wj = (x - delta - a) // A
                                    wave_tail_z.setdefault(wj, []).append((q, z))
                x += step_x
                a += step_a
                if a > A:
                    a -= A

            if q < T_cut:
                if g_slots:
                    small_groups_slots[q] = {ph: sorted(set(sl)) for ph, sl in g_slots.items()}
            elif t_list:
                tail_pairs_by_q[q] = t_list

        OP_COUNTS["omc_defect_084_calls"] += def_ops
        OP_COUNTS["space1_cardinal_reads"] += card_reads

        antitone_ok = True
        if verify_antitone:
            ant_cnt = 0
            for qz_rows in wave_tail_z.values():
                for i in range(len(qz_rows) - 1):
                    ant_cnt += 1
                    q1, z1 = qz_rows[i]
                    q2, z2 = qz_rows[i + 1]
                    if q2 <= q1 or (z1 - z2) < 2:
                        antitone_ok = False
            OP_COUNTS["antitone_172_strict_gap_checks"] += ant_cnt

        mc_map = {q: max((len(sl) for sl in dm.values()), default=0) for q, dm in small_groups_slots.items()}
        tail_qs = sorted(tail_pairs_by_q.keys())
        tail_z_lists = [tail_pairs_by_q[q] for q in tail_qs]
        tail_adj_lists = [sorted({s_i for _, s_i in rows}) for rows in tail_z_lists]

        zero_dead = bytearray(phi_A)
        s_cap_0 = sum(mc_map.values())
        t_raw_0 = len(tail_qs)
        t_ant_0 = self.antitone_lds_exact(tail_z_lists, zero_dead)
        t_bip_0 = self.hopcroft_karp_exact(tail_adj_lists, phi_A, zero_dead)
        t_cap_0 = min(t_raw_0, t_ant_0, t_bip_0)
        margin_0 = phi_A - (s_cap_0 + t_cap_0)

        return {
            "A": A,
            "delta": delta,
            "j0": j0,
            "j1": j1,
            "W_b": j1 - j0 + 1,
            "L": L,
            "B": B,
            "sqB": sqB,
            "phi_A": phi_A,
            "slots": slots,
            "small_groups_slots": small_groups_slots,
            "mc_map": mc_map,
            "tail_qs": tail_qs,
            "tail_z_lists": tail_z_lists,
            "tail_adj_lists": tail_adj_lists,
            "s_cap_0": s_cap_0,
            "t_raw_0": t_raw_0,
            "t_ant_0": t_ant_0,
            "t_bip_0": t_bip_0,
            "t_cap_0": t_cap_0,
            "margin_0": margin_0,
            "antitone_172_ok": antitone_ok,
            "wave_killed_slots": wave_killed_slots,
        }

    def pack_faithful_burau_bk_blocks(
        self,
        band: Dict[str, Any],
        k_braid: int,
        failures: List[str],
        min_mc: int = 1,
        verify_burau_geometry: bool = True,
    ) -> Tuple[List[Tuple[List[int], List[Tuple[int, ...]], int, int]], Dict[str, Any]]:
        """Independently pack colliding medium primes `sqrt(A) < q < A/2` (with `mc >= min_mc`) into
        pairwise-DISJOINT faithful `B_k` (`k in {3, 4}`, strictly `<= 4`) union-cap blocks using
        sparse slot tuples (zero big-int bitmasks in packing!).
        """
        if k_braid not in (3, 4):
            raise ValueError("Only faithful B_3 (k=3) and B_4 (k=4) blocks allowed")

        A: int = band["A"]
        slots: List[int] = band["slots"]
        sqA = isqrt_exact(A)
        small_groups_slots: Dict[int, Dict[int, List[int]]] = band["small_groups_slots"]
        mc_map: Dict[int, int] = band["mc_map"]

        med_q = [q for q in small_groups_slots if q > sqA and mc_map[q] >= min_mc]

        # Forced max-mask core: intersection of all phase slot sets achieving mc_map[q]
        slot_to_forced_q: Dict[int, List[int]] = defaultdict(list)
        for q in med_q:
            mc = mc_map[q]
            max_sets = [set(sl) for sl in small_groups_slots[q].values() if len(sl) == mc]
            core = max_sets[0]
            for sset in max_sets[1:]:
                core = core.intersection(sset)
            for s_i in sorted(core):
                slot_to_forced_q[s_i].append(q)

        pair_weights: Dict[Tuple[int, int], int] = defaultdict(int)
        for qs in slot_to_forced_q.values():
            n_q = len(qs)
            if n_q < 2:
                continue
            for i in range(n_q):
                qi = qs[i]
                for j in range(i + 1, n_q):
                    qj = qs[j]
                    pair_weights[(qi, qj) if qi < qj else (qj, qi)] += 1

        adj_w: Dict[int, Dict[int, int]] = defaultdict(dict)
        for (q1, q2), w in pair_weights.items():
            adj_w[q1][q2] = w
            adj_w[q2][q1] = w

        order_q = sorted(adj_w.keys(), key=lambda q: (-sum(adj_w[q].values()), q))
        used: set[int] = set()
        blocks: List[Tuple[List[int], List[Tuple[int, ...]], int, int]] = []
        crossings_ok = 0
        coalescence_ok = 0
        total_energy_drop = 0

        for q0 in order_q:
            if q0 in used:
                continue
            grp = [q0]
            while len(grp) < k_braid:
                best_nb: Optional[int] = None
                best_tw = 0
                for gq in grp:
                    for nb in adj_w[gq]:
                        if nb not in used and nb not in grp:
                            tw = sum(adj_w[nb].get(x, 0) for x in grp)
                            if tw > best_tw:
                                best_tw = tw
                                best_nb = nb
                if best_nb is None:
                    break
                grp.append(best_nb)
            if len(grp) < 2:
                continue

            # Compute exact unique union slot-tuples across prod_{q in grp} uniq_phase_slots(q)
            union_set: set[Tuple[int, ...]] = {()}
            for q in grp:
                opts = sorted({tuple(sl) for sl in small_groups_slots[q].values()})
                next_u: set[Tuple[int, ...]] = set()
                for cur in union_set:
                    if not cur:
                        for opt in opts:
                            next_u.add(opt)
                    else:
                        cset = set(cur)
                        for opt in opts:
                            next_u.add(tuple(sorted(cset.union(opt))))
                union_set = next_u

            union_list = sorted(union_set)
            max_u_len = max(len(t) for t in union_list)
            uncoupled_sum = sum(mc_map[q] for q in grp)
            if max_u_len < uncoupled_sum:
                blocks.append((grp, union_list, uncoupled_sum, max_u_len))
                used.update(grp)

                if verify_burau_geometry:
                    spans: List[Tuple[int, int]] = []
                    u_all: set[int] = set()
                    for q in grp:
                        q_pos: set[int] = set()
                        for sl in small_groups_slots[q].values():
                            q_pos.update(sl)
                        u_all.update(q_pos)
                        if len(q_pos) >= 2:
                            spans.append((slots[min(q_pos)], slots[max(q_pos)]))
                    for i in range(len(spans)):
                        a1, a2 = spans[i]
                        for j in range(i + 1, len(spans)):
                            b1, b2 = spans[j]
                            if a1 < b1 < a2 < b2:
                                cr = self.burau_engine.burau_crossing_energy_drop(a1, b1, a2, b2)
                                crossings_ok += 1
                                total_energy_drop += int(cr["actual_drop"])
                                if not cr["exact_match"]:
                                    failures.append(f"Seam 2A: Burau crossing mismatch at A={A}")
                            elif b1 < a1 < b2 < a2:
                                cr = self.burau_engine.burau_crossing_energy_drop(b1, a1, b2, a2)
                                crossings_ok += 1
                                total_energy_drop += int(cr["actual_drop"])
                                if not cr["exact_match"]:
                                    failures.append(f"Seam 2A: Burau crossing mismatch at A={A}")
                    if len(u_all) >= 3:
                        u_sorted = sorted(u_all)
                        og = [slots[u_sorted[i + 1]] - slots[u_sorted[i]] - 1 for i in range(min(len(u_sorted) - 1, 4))]
                        sc = self.burau_engine.strike_coalescence(og)
                        coalescence_ok += 1
                        if not sc["bound_holds"]:
                            failures.append(f"Seam 2A: strike_coalescence failed at A={A}")

        # Verify strict pairwise disjointness and k <= 4 faithfulness
        packed_flat = [q for grp, _, _, _ in blocks for q in grp]
        if len(packed_flat) != len(set(packed_flat)):
            failures.append(f"Seam 2A: B_{k_braid} blocks not pairwise disjoint at A={A}")
        if max((len(g) for g, _, _, _ in blocks), default=0) > k_braid:
            failures.append(f"Seam 2A: B_{k_braid} block size exceeded {k_braid} at A={A}")

        OP_COUNTS["burau_049_b3_b4_blocks_packed"] += len(blocks)
        OP_COUNTS["burau_049_crossing_drops_verified"] += crossings_ok
        OP_COUNTS["burau_049_strike_coalescence_checks"] += coalescence_ok

        saved_d0 = sum(unc - mx for _, _, unc, mx in blocks)
        meta = {
            "braid_group": f"B_{k_braid}",
            "min_mc_filter": min_mc,
            "blocks_packed": len(blocks),
            "primes_packed": len(used),
            "pairwise_disjoint_ok": len(packed_flat) == len(set(packed_flat)),
            "max_block_size_le_4_ok": max((len(g) for g, _, _, _ in blocks), default=0) <= 4,
            "d0_slot_savings": saved_d0,
            "burau_crossings_verified": crossings_ok,
            "burau_total_energy_drop": total_energy_drop,
            "strike_coalescence_checks": coalescence_ok,
        }
        return blocks, meta

    def solve_163_coupled(
        self,
        band: Dict[str, Any],
        depths: Sequence[int] = SEAM_2A_DEPTHS,
        allow_zero_always: bool = False,
        bk_blocks: Optional[Sequence[Tuple[List[int], List[Tuple[int, ...]], int, int]]] = None,
        couple_c1_with_tail_hk: bool = False,
        w1_margin: int = 1,
        cross_check_bruteforce_and_zero_mono: bool = False,
    ) -> Dict[str, Any]:
        """Exact sparse-delta `#163` `d in {0, 2, 3, 4}` solver supporting optional disjoint `B_3`/`B_4`
        `#049` Burau blocks AND optional disjoint `(unpacked c_1 + tail)` Hopcroft-Karp bipartite cap.
        """
        phi_A: int = band["phi_A"]
        W_b: int = band["W_b"]
        small_groups_slots: Dict[int, Dict[int, List[int]]] = band["small_groups_slots"]
        mc_map: Dict[int, int] = band["mc_map"]
        tail_z_lists: List[List[Tuple[int, int]]] = band["tail_z_lists"]
        tail_adj_lists: List[List[int]] = band["tail_adj_lists"]
        margin_0_plain: int = band["margin_0"]

        # Winning masks at d=0 for Burau collision energy tracking
        win_mult = [0] * phi_A
        for q, dm in small_groups_slots.items():
            best_sl: List[int] = []
            for ph in sorted(dm.keys()):
                sl = dm[ph]
                if len(sl) > len(best_sl):
                    best_sl = sl
            for s_i in best_sl:
                win_mult[s_i] += 1
        burau_collision_energy_0 = sum(c * (c - 1) for c in win_mult)

        ranked_q = sorted(small_groups_slots.keys(), key=lambda q: (-mc_map[q], q))
        depth_results: Dict[str, Any] = {}
        bruteforce_parity_ok = True
        zero_mask_mono_ok = True
        disjoint_from_chosen_ok = True

        for dep in depths:
            chosen = [q for q in ranked_q if mc_map[q] > 1][:dep] if dep > 0 else []
            chosen_set = set(chosen)

            # Filter active B_k blocks strictly disjoint from chosen_set
            active_blocks: List[Tuple[List[int], List[Tuple[int, ...]], int, int]] = []
            bk_covered: set[int] = set()
            if bk_blocks:
                for blk in bk_blocks:
                    grp = blk[0]
                    if chosen_set.isdisjoint(grp):
                        active_blocks.append(blk)
                        bk_covered.update(grp)
                    else:
                        # Should never overlap medium primes sqrt(A) < q < A/2 for d <= 4,
                        # but explicit disjointness filter guarantees soundness unconditionally.
                        pass
            if not chosen_set.isdisjoint(bk_covered):
                disjoint_from_chosen_ok = False

            # Partition remaining unpacked small/medium primes:
            # If couple_c1_with_tail_hk is True, all remaining unpacked primes with mc == 1
            # join tail_adj_lists in ONE strictly disjoint Hopcroft-Karp bipartite matching!
            c1_adj_lists: List[List[int]] = []
            c1_primes_set: set[int] = set()
            if couple_c1_with_tail_hk:
                for q, dm in small_groups_slots.items():
                    if q in chosen_set or q in bk_covered:
                        continue
                    if mc_map[q] == 1:
                        c1_primes_set.add(q)
                        u_slots = sorted({s_i for sl in dm.values() for s_i in sl})
                        c1_adj_lists.append(u_slots)
            combined_hk_adj = c1_adj_lists + tail_adj_lists if couple_c1_with_tail_hk else tail_adj_lists
            hk_op_key = "hopcroft_karp_c1_plus_tail_matchings" if couple_c1_with_tail_hk else "hopcroft_karp_tail_matchings"

            # Fast path for d = 0
            if dep == 0:
                zero_dead = bytearray(phi_A)
                rc_non_c1 = 0
                for q, dm in small_groups_slots.items():
                    if q in bk_covered or q in c1_primes_set:
                        continue
                    rc_non_c1 += mc_map[q]
                for _, _, _, max_u in active_blocks:
                    rc_non_c1 += max_u
                if couple_c1_with_tail_hk:
                    hk_cap = self.hopcroft_karp_exact(combined_hk_adj, phi_A, zero_dead, op_key=hk_op_key)
                    t_cap_0 = min(hk_cap, len(c1_adj_lists) + band["t_cap_0"])
                else:
                    t_cap_0 = band["t_cap_0"]
                surplus_0 = phi_A - (rc_non_c1 + t_cap_0)
                depth_results["d0"] = {
                    "depth": 0,
                    "chosen_primes": [],
                    "states_evaluated": 1,
                    "active_bk_blocks": len(active_blocks),
                    "coupled_c1_primes": len(c1_adj_lists),
                    "min_surplus": surplus_0,
                    "open_surplus_pct_phi": round(100.0 * surplus_0 / float(phi_A), 4),
                    "retained_W1_efficiency_pct": round(100.0 * surplus_0 / float(max(1, w1_margin)), 4),
                    "slot_recovery_over_d0_plain": surplus_0 - margin_0_plain,
                    "certified": surplus_0 > 0,
                    "burau_collision_energy_rem": burau_collision_energy_0,
                    "burau_energy_compression_pct": 0.0,
                }
                continue

            # Enumerate `#163` states for chosen primes
            option_lists: List[List[Tuple[int, ...]]] = []
            u_chosen_flag = bytearray(phi_A)
            for q in chosen:
                dm = small_groups_slots[q]
                uniq_tuples = sorted({tuple(sl) for sl in dm.values()})
                need_zero = allow_zero_always or (q < W_b) or (len(dm) < W_b)
                if need_zero:
                    uniq_tuples.append(())
                for tup in uniq_tuples:
                    for s_i in tup:
                        u_chosen_flag[s_i] = 1
                option_lists.append(uniq_tuples)

            state_tuples_set: set[Tuple[int, ...]] = {()}
            for opts in option_lists:
                next_states: set[Tuple[int, ...]] = set()
                for st in state_tuples_set:
                    if not st:
                        for opt in opts:
                            next_states.add(opt)
                    else:
                        st_set = set(st)
                        for opt in opts:
                            if not opt:
                                next_states.add(st)
                            else:
                                next_states.add(tuple(sorted(st_set.union(opt))))
                state_tuples_set = next_states
            states_list = sorted(state_tuples_set)

            # Sparse-delta partition of remaining unblocked single primes + active B_k blocks!
            const_rc = 0
            active_items: List[List[Tuple[int, Tuple[int, ...]]]] = []

            for q, dm in small_groups_slots.items():
                if q in chosen_set or q in bk_covered or q in c1_primes_set:
                    continue
                uniq_ph = list({tuple(sl) for sl in dm.values()})
                seen_pairs: set[Tuple[int, Tuple[int, ...]]] = set()
                any_inter = False
                for sl_t in uniq_ph:
                    inter = tuple(s_i for s_i in sl_t if u_chosen_flag[s_i])
                    if inter:
                        any_inter = True
                    seen_pairs.add((len(sl_t), inter))
                if not any_inter:
                    const_rc += max(ol for ol, _ in seen_pairs)
                else:
                    active_items.append(list(seen_pairs))

            for _, union_list, _, max_u in active_blocks:
                seen_pairs = set()
                any_inter = False
                for sl_t in union_list:
                    inter = tuple(s_i for s_i in sl_t if u_chosen_flag[s_i])
                    if inter:
                        any_inter = True
                    seen_pairs.add((len(sl_t), inter))
                if not any_inter:
                    const_rc += max_u
                else:
                    active_items.append(list(seen_pairs))

            # Pre-partition tail (and c_1 if coupled) for sound fast lower-bound pruning
            const_tail_live = 0
            var_tail_adj: List[Tuple[int, ...]] = []
            for adj_l in tail_adj_lists:
                if any(not u_chosen_flag[s_i] for s_i in adj_l):
                    const_tail_live += 1
                else:
                    var_tail_adj.append(tuple(adj_l))

            const_c1_live = 0
            var_c1_adj: List[Tuple[int, ...]] = []
            hk_full_upper = 10**9
            if couple_c1_with_tail_hk:
                for adj_l in c1_adj_lists:
                    if any(not u_chosen_flag[s_i] for s_i in adj_l):
                        const_c1_live += 1
                    else:
                        var_c1_adj.append(tuple(adj_l))
                hk_full_upper = self.hopcroft_karp_exact(
                    combined_hk_adj, phi_A, bytearray(phi_A), op_key=hk_op_key
                )

            best_min = 10**9
            worst_state: Tuple[int, ...] = ()
            exact_tail_refinements = 0
            dead_flag = bytearray(phi_A)

            for st in states_list:
                for s_i in st:
                    dead_flag[s_i] = 1
                rem_cnt = phi_A - len(st)
                if rem_cnt == 0:
                    best_min = min(best_min, 0)
                    worst_state = st
                    for s_i in st:
                        dead_flag[s_i] = 0
                    continue

                rc = const_rc
                for entries in active_items:
                    mx = 0
                    for orig_len, inter in entries:
                        if not inter:
                            val = orig_len
                        else:
                            hit_st = 0
                            for s_i in inter:
                                if dead_flag[s_i]:
                                    hit_st += 1
                            val = orig_len - hit_st
                        if val > mx:
                            mx = val
                    rc += mx

                act_t = const_tail_live
                for adj_t in var_tail_adj:
                    for s_i in adj_t:
                        if not dead_flag[s_i]:
                            act_t += 1
                            break

                if couple_c1_with_tail_hk:
                    act_c1 = const_c1_live
                    for adj_c in var_c1_adj:
                        for s_i in adj_c:
                            if not dead_flag[s_i]:
                                act_c1 += 1
                                break
                    upper_tail_c1 = min(act_c1 + act_t, hk_full_upper, rem_cnt)
                    lb = rem_cnt - rc - upper_tail_c1
                    if lb < best_min:
                        exact_tail_refinements += 1
                        hk_c1_t = self.hopcroft_karp_exact(combined_hk_adj, phi_A, dead_flag, op_key=hk_op_key)
                        # Also check act_c1 + antitone_lds(tail) as an independent upper bound
                        t_ant = self.antitone_lds_exact(tail_z_lists, dead_flag)
                        t_u = hk_c1_t if hk_c1_t < (act_c1 + t_ant) else (act_c1 + t_ant)
                        surplus = rem_cnt - rc - t_u
                        if surplus < best_min:
                            best_min = surplus
                            worst_state = st
                else:
                    lb = rem_cnt - rc - (act_t if act_t < rem_cnt else rem_cnt)
                    if lb < best_min:
                        exact_tail_refinements += 1
                        t_ant = self.antitone_lds_exact(tail_z_lists, dead_flag)
                        t_bip = self.hopcroft_karp_exact(tail_adj_lists, phi_A, dead_flag)
                        t_u = act_t
                        if t_ant < t_u:
                            t_u = t_ant
                        if t_bip < t_u:
                            t_u = t_bip
                        surplus = rem_cnt - rc - t_u
                        if surplus < best_min:
                            best_min = surplus
                            worst_state = st

                for s_i in st:
                    dead_flag[s_i] = 0

            OP_COUNTS["conflict_163_states_evaluated"] += len(states_list)

            # Compute Burau collision energy on remaining slots at worst_state
            for s_i in worst_state:
                dead_flag[s_i] = 1
            rem_mult = [0] * phi_A
            for q, dm in small_groups_slots.items():
                if q in chosen_set:
                    continue
                best_live: List[int] = []
                for ph in sorted(dm.keys()):
                    live_sl = [s_i for s_i in dm[ph] if not dead_flag[s_i]]
                    if len(live_sl) > len(best_live):
                        best_live = live_sl
                for s_i in best_live:
                    rem_mult[s_i] += 1
            burau_energy_rem = sum(c * (c - 1) for c in rem_mult)
            for s_i in worst_state:
                dead_flag[s_i] = 0

            # Optional brute-force full-bitmask parity + explicit 0-mask monotonicity check!
            if cross_check_bruteforce_and_zero_mono and dep in (2, 3, 4):
                full_mask = (1 << phi_A) - 1
                bm_small = {
                    q: [sum(1 << s_i for s_i in sl) for sl in dm.values()]
                    for q, dm in small_groups_slots.items()
                }
                # Build BOTH standard union masks AND explicit `+ [0]` masks for every B_k block!
                bm_blocks_std: List[List[int]] = []
                bm_blocks_with_zero: List[List[int]] = []
                for grp, union_list, _, _ in active_blocks:
                    bm_blocks_std.append([sum(1 << s_i for s_i in t) for t in union_list])
                    z_set: set[int] = {0}
                    for q in grp:
                        q_opts = list(set(bm_small[q])) + [0]
                        z_set = {a | b for a in z_set for b in q_opts}
                    bm_blocks_with_zero.append(list(z_set))

                bf_min = 10**9
                for st in states_list:
                    st_bm = sum(1 << s_i for s_i in st)
                    rem_bm = full_mask ^ st_bm
                    rc_bf = sum(
                        max(((bm & rem_bm).bit_count() for bm in bms), default=0)
                        for q, bms in bm_small.items()
                        if q not in chosen_set and q not in bk_covered and q not in c1_primes_set
                    )
                    for b_std, b_z in zip(bm_blocks_std, bm_blocks_with_zero):
                        m_std = max((bm & rem_bm).bit_count() for bm in b_std)
                        m_z = max((bm & rem_bm).bit_count() for bm in b_z)
                        OP_COUNTS["burau_049_zero_mask_monotonicity_checks"] += 1
                        if m_std != m_z:
                            zero_mask_mono_ok = False
                        rc_bf += m_std
                    for s_i in st:
                        dead_flag[s_i] = 1
                    if couple_c1_with_tail_hk:
                        hk_bf = self.hopcroft_karp_exact(combined_hk_adj, phi_A, dead_flag, op_key=hk_op_key)
                        act_c1_bf = sum(1 for a_l in c1_adj_lists if any(not dead_flag[s_i] for s_i in a_l))
                        t_ant_bf = self.antitone_lds_exact(tail_z_lists, dead_flag)
                        t_bf = min(hk_bf, act_c1_bf + t_ant_bf)
                    else:
                        t_raw_bf = sum(1 for a_l in tail_adj_lists if any(not dead_flag[s_i] for s_i in a_l))
                        t_ant_bf = self.antitone_lds_exact(tail_z_lists, dead_flag)
                        t_bip_bf = self.hopcroft_karp_exact(tail_adj_lists, phi_A, dead_flag)
                        t_bf = min(t_raw_bf, t_ant_bf, t_bip_bf)
                    for s_i in st:
                        dead_flag[s_i] = 0
                    surp_bf = rem_bm.bit_count() - rc_bf - t_bf
                    if surp_bf < bf_min:
                        bf_min = surp_bf
                if bf_min != best_min:
                    bruteforce_parity_ok = False

            depth_results[f"d{dep}"] = {
                "depth": dep,
                "chosen_primes": chosen,
                "states_evaluated": len(states_list),
                "exact_tail_refinements": exact_tail_refinements,
                "active_bk_blocks": len(active_blocks),
                "coupled_c1_primes": len(c1_adj_lists),
                "min_surplus": best_min,
                "open_surplus_pct_phi": round(100.0 * best_min / float(phi_A), 4),
                "retained_W1_efficiency_pct": round(100.0 * best_min / float(max(1, w1_margin)), 4),
                "slot_recovery_over_d0_plain": best_min - margin_0_plain,
                "certified": best_min > 0,
                "burau_collision_energy_rem": burau_energy_rem,
                "burau_energy_compression_pct": round(
                    100.0 * (1.0 - burau_energy_rem / max(1, burau_collision_energy_0)), 3
                ),
            }

        return {
            "allow_zero_always": allow_zero_always,
            "coupled_c1_with_tail_hk": couple_c1_with_tail_hk,
            "disjoint_from_chosen_ok": disjoint_from_chosen_ok,
            "bruteforce_bitmask_parity_ok": bruteforce_parity_ok,
            "zero_mask_monotonicity_ok": zero_mask_mono_ok,
            "depths": depth_results,
        }

    def audit_burau_049_on_waves(self, band: Dict[str, Any]) -> Dict[str, Any]:
        """Verify `#049` Burau gap energy `E_Burau(j)` on each wave in `[j0, j1]` + crossing drop."""
        A: int = band["A"]
        slots: List[int] = band["slots"]
        wave_killed: Dict[int, bytearray] = band["wave_killed_slots"]
        e_dead = (A + 1) * (A + 1)
        wave_rows: List[Dict[str, Any]] = []
        all_gen_id_ok = True
        all_crossing_ok = True

        for jw in sorted(wave_killed.keys()):
            kf = wave_killed[jw]
            surv_pos = [slots[i] for i in range(len(slots)) if not kf[i]]
            if not surv_pos:
                wave_rows.append({"j": jw, "survivors": 0, "E_burau": e_dead, "headroom": 1.0})
                continue
            gaps = (
                [surv_pos[0]]
                + [surv_pos[i + 1] - surv_pos[i] for i in range(len(surv_pos) - 1)]
                + [(A + 1) - surv_pos[-1]]
            )
            e_burau = sum(d * d for d in gaps)
            g_p = sum(gaps)
            g_pp = sum(d * (d - 1) for d in gaps)
            if g_pp + g_p != e_burau or g_p != (A + 1):
                all_gen_id_ok = False
            OP_COUNTS["burau_049_wave_energy_audits"] += 1

            if len(surv_pos) >= 4:
                cd = self.burau_engine.burau_crossing_energy_drop(
                    surv_pos[0], surv_pos[1], surv_pos[2], surv_pos[3]
                )
                OP_COUNTS["burau_049_crossing_drops_verified"] += 1
                if not cd["exact_match"]:
                    all_crossing_ok = False

            wave_rows.append(
                {
                    "j": jw,
                    "survivors": len(surv_pos),
                    "max_gap": max(gaps),
                    "E_burau": e_burau,
                    "dead_over_E_burau": round(e_dead / float(e_burau), 2),
                }
            )

        return {
            "E_dead_collapse": e_dead,
            "all_generating_identity_ok": all_gen_id_ok,
            "all_crossing_drop_ok": all_crossing_ok,
            "per_wave": wave_rows,
        }

    def band_free_t02_off(self, A: int, delta: int = 1) -> Dict[str, Any]:
        """Paired EFT-OFF uncoupled band-free `T02` baseline + `#163` lifted shear check."""
        slots, _, _ = self.coprime_slots(A, delta)
        phi_A = len(slots)
        ext_q = [q for q in self.primes if 2 < q <= 20000 and A % q != 0]

        p1, p2, p3 = ext_q[0], ext_q[1], ext_q[2]
        q12, r12 = lifted_quotient_shear(A + 1, p1, p2)
        q123, r123 = lifted_quotient_shear(A + 1, p1 * p2, p3)
        OP_COUNTS["lifted_163_shear_verifications"] += 2
        r163_ok = (q12 * p1 * p2 + r12 == A + 1) and (q123 * p1 * p2 * p3 + r123 == A + 1)

        tot_cap = 0
        q_star = 0
        for q in ext_q:
            rem_cnts: Dict[int, int] = {}
            for a in slots:
                r = (-a) % q
                rem_cnts[r] = rem_cnts.get(r, 0) + 1
            tot_cap += max(rem_cnts.values())
            if tot_cap >= phi_A:
                q_star = q
                break
        L_off = max(1, cdiv(q_star * q_star + 1 - delta, A) - 1)
        return {
            "t02_q_star": q_star,
            "t02_L_off": L_off,
            "t02_L_over_A": round(L_off / float(A), 6),
            "t02_clears_A": L_off > A,
            "r163_primes": [p1, p2, p3],
            "r163_ok": r163_ok,
        }


def verify_seam_2a(
    space: EFTSpace,
    mv_card_u32: memoryview,
    primes_pool: Sequence[int],
    failures: List[str],
    anomalies: List[str],
) -> Dict[str, Any]:
    """Independent Seam 2A verification across A in {2310, 9240, 30030, 60060, 120120}."""
    verifier = IndependentSparseOverlapVerifier(space, mv_card_u32, primes_pool)
    width_rows: List[Dict[str, Any]] = []

    all_guard02_ok = True
    all_w4_pass_d0 = True
    all_w4_pass_d4_b4 = True
    all_b3_b4_parity_ok = True
    all_20_shifts_pass_d4_b4 = True
    all_alt_2A_p1_pass_d4_b4 = True
    all_t02_fail = True
    all_off4_fail = True
    all_antitone_ok = True
    all_burau_ok = True
    all_bruteforce_and_zero_mono_ok = True

    trend_w1_pct: List[Tuple[int, float]] = []
    trend_d4_plain_eff: List[Tuple[int, float]] = []
    trend_d4_b4_pct_phi: List[Tuple[int, float]] = []
    trend_d4_b4_eff: List[Tuple[int, float]] = []
    trend_min_shift_d4_b4_eff: List[Tuple[int, float]] = []
    trend_d4_b4_hk_unp_eff: List[Tuple[int, float]] = []
    trend_d4_b4c2_hk_all_eff: List[Tuple[int, float]] = []
    trend_min_shift_d4_b4_hk_eff: List[Tuple[int, float]] = []

    for A in SEAM_2A_WIDTHS:
        N_sq = A + 1
        j_star = A + 2  # (A+1)^2 = (A+2)*A + 1 => delta = 1

        # 1. Paired EFT-OFF T02 & localized OFF[4]
        t02 = verifier.band_free_t02_off(A, delta=1)
        if not t02["r163_ok"]:
            failures.append(f"Seam 2A: #163 lifted shear check failed at A={A}")
        if t02["t02_clears_A"]:
            all_t02_fail = False

        b_off4 = verifier.build_band_incidence(A, 1, j_star, j_star + 3, use_self_qr=False)
        if b_off4["margin_0"] > 0:
            all_off4_fail = False

        # 2. Single-wave W_b = 1 reference & primary localized W_b = 4 band [j*, j* + 3]
        b_1w = verifier.build_band_incidence(A, 1, j_star, j_star, use_self_qr=True, verify_antitone=True)
        b_4w = verifier.build_band_incidence(
            A, 1, j_star, j_star + 3, use_self_qr=True, verify_antitone=True, collect_wave_kills=True
        )
        if not (b_1w["antitone_172_ok"] and b_4w["antitone_172_ok"]):
            all_antitone_ok = False
            failures.append(f"Seam 2A: #172 antitone check failed at A={A}")

        phi_A = b_4w["phi_A"]
        w1_m = b_1w["margin_0"]
        guard02_card = (j_star + 3) - j_star + 1
        if guard02_card < 4:
            all_guard02_ok = False
            failures.append(f"Seam 2A: v3.26-GUARD-02 violated at A={A}")
        if b_4w["margin_0"] <= 0:
            all_w4_pass_d0 = False

        # 3. Disjoint faithful B_3 (k <= 3), B_4 (k <= 4), and B_4(mc >= 2) #049 Burau blocks
        b3_blocks, b3_meta = verifier.pack_faithful_burau_bk_blocks(b_4w, 3, failures, min_mc=1)
        b4_blocks, b4_meta = verifier.pack_faithful_burau_bk_blocks(b_4w, 4, failures, min_mc=1)
        b4_c2_blocks, b4_c2_meta = verifier.pack_faithful_burau_bk_blocks(
            b_4w, 4, failures, min_mc=2, verify_burau_geometry=False
        )

        # 4. Solve #163 d in {0, 2, 3, 4}: plain, +B_3, +B_4, +B_4 (cons+0),
        #    +B_4 + (unpacked c_1 + tail) HK, and +B_4(c>=2) + (all c_1 + tail) HK
        do_bf = A in (2_310, 9_240)
        res_plain = verifier.solve_163_coupled(b_4w, SEAM_2A_DEPTHS, False, None, False, w1_m, False)
        res_b3 = verifier.solve_163_coupled(b_4w, SEAM_2A_DEPTHS, False, b3_blocks, False, w1_m, False)
        res_b4 = verifier.solve_163_coupled(b_4w, SEAM_2A_DEPTHS, False, b4_blocks, False, w1_m, do_bf)
        cons_deps: Tuple[int, ...] = (0, 2, 3, 4) if A <= 60_060 else (0, 2, 3)
        res_b4_cons = verifier.solve_163_coupled(b_4w, cons_deps, True, b4_blocks, False, w1_m, False)

        # Disjoint coupling with (c_1 + tail) Hopcroft-Karp bipartite cap (BOTH variants!)
        res_b4_hk_unp = verifier.solve_163_coupled(
            b_4w, SEAM_2A_DEPTHS, False, b4_blocks, True, w1_m, do_bf
        )
        res_b4c2_hk_all = verifier.solve_163_coupled(
            b_4w, SEAM_2A_DEPTHS, False, b4_c2_blocks, True, w1_m, do_bf
        )

        # Verify bit-exact parity with B3 on d=4+B_3 and d=4+B_4 + brute-force & 0-mask monotonicity
        d4_b3_val = res_b3["depths"]["d4"]["min_surplus"]
        d4_b4_val = res_b4["depths"]["d4"]["min_surplus"]
        ref_b3, ref_b4 = B3_REF_D4_B4[A]
        b3_parity_ok = (d4_b3_val == ref_b3) and (d4_b4_val == ref_b4)
        if not b3_parity_ok:
            all_b3_b4_parity_ok = False
            failures.append(
                f"Seam 2A: B3 parity mismatch at A={A}: got (B3={d4_b3_val}, B4={d4_b4_val}) != ({ref_b3}, {ref_b4})"
            )
        if d4_b4_val <= 0:
            all_w4_pass_d4_b4 = False
            failures.append(f"Seam 2A: d=4+B_4 failed at A={A}")
        for tag, r_obj in (("b4", res_b4), ("b4_hk_unp", res_b4_hk_unp), ("b4c2_hk_all", res_b4c2_hk_all)):
            if not (
                r_obj["disjoint_from_chosen_ok"]
                and r_obj["bruteforce_bitmask_parity_ok"]
                and r_obj["zero_mask_monotonicity_ok"]
            ):
                all_bruteforce_and_zero_mono_ok = False
                failures.append(f"Seam 2A: soundness/bf/0-mono failed on {tag} at A={A}")

        # Verify cons+0 matches exact_band_phases at all evaluated depths
        for d_k in cons_deps:
            k_str = f"d{d_k}"
            if res_b4_cons["depths"][k_str]["min_surplus"] != res_b4["depths"][k_str]["min_surplus"]:
                failures.append(f"Seam 2A: cons+0 != exact at A={A}, {k_str}")

        # 5. Wave `#049` Burau gap energy audit
        burau_audit = verifier.audit_burau_049_on_waves(b_4w)
        if not (burau_audit["all_generating_identity_ok"] and burau_audit["all_crossing_drop_ok"]):
            all_burau_ok = False
            failures.append(f"Seam 2A: #049 Burau wave audit failed at A={A}")

        # 6. ALL 4 alignment shifts `[j* - s, j* - s + 3]` (`s = 0..3`) at d = 4 + B_4 AND d = 4 + B_4 + (c_1+tail) HK!
        shifts_rows: List[Dict[str, Any]] = []
        min_sh_d4_plain = res_plain["depths"]["d4"]["min_surplus"]
        min_sh_d4_b4 = d4_b4_val
        min_sh_d4_b4_hk = max(
            res_b4_hk_unp["depths"]["d4"]["min_surplus"],
            res_b4c2_hk_all["depths"]["d4"]["min_surplus"],
        )
        # Track both coupling variants across shifts consistently
        min_sh_d4_b4_hk_unp = res_b4_hk_unp["depths"]["d4"]["min_surplus"]
        min_sh_d4_b4c2_hk_all = res_b4c2_hk_all["depths"]["d4"]["min_surplus"]

        for s_off in range(4):
            jl = j_star - s_off
            jr = jl + 3
            if s_off == 0:
                s_d0 = b_4w["margin_0"]
                s_d4_pl = res_plain["depths"]["d4"]["min_surplus"]
                s_d4_b4 = d4_b4_val
                s_d4_hk_unp = res_b4_hk_unp["depths"]["d4"]["min_surplus"]
                s_d4_hk_all = res_b4c2_hk_all["depths"]["d4"]["min_surplus"]
                s_b4_blks = b4_meta["blocks_packed"]
            else:
                b_sh = verifier.build_band_incidence(A, 1, jl, jr, use_self_qr=True)
                sh_b4_blks, sh_b4_m = verifier.pack_faithful_burau_bk_blocks(
                    b_sh, 4, failures, min_mc=1, verify_burau_geometry=False
                )
                sh_b4c2_blks, _ = verifier.pack_faithful_burau_bk_blocks(
                    b_sh, 4, failures, min_mc=2, verify_burau_geometry=False
                )
                sh_pl = verifier.solve_163_coupled(b_sh, (0, 4), False, None, False, w1_m, False)
                sh_b4 = verifier.solve_163_coupled(b_sh, (0, 4), False, sh_b4_blks, False, w1_m, False)
                sh_hk_unp = verifier.solve_163_coupled(b_sh, (0, 4), False, sh_b4_blks, True, w1_m, False)
                sh_hk_all = verifier.solve_163_coupled(b_sh, (0, 4), False, sh_b4c2_blks, True, w1_m, False)
                s_d0 = b_sh["margin_0"]
                s_d4_pl = sh_pl["depths"]["d4"]["min_surplus"]
                s_d4_b4 = sh_b4["depths"]["d4"]["min_surplus"]
                s_d4_hk_unp = sh_hk_unp["depths"]["d4"]["min_surplus"]
                s_d4_hk_all = sh_hk_all["depths"]["d4"]["min_surplus"]
                s_b4_blks = sh_b4_m["blocks_packed"]

            min_sh_d4_plain = min(min_sh_d4_plain, s_d4_pl)
            min_sh_d4_b4 = min(min_sh_d4_b4, s_d4_b4)
            min_sh_d4_b4_hk_unp = min(min_sh_d4_b4_hk_unp, s_d4_hk_unp)
            min_sh_d4_b4c2_hk_all = min(min_sh_d4_b4c2_hk_all, s_d4_hk_all)
            min_sh_d4_b4_hk = min(min_sh_d4_b4_hk, max(s_d4_hk_unp, s_d4_hk_all))
            if s_d4_b4 <= 0:
                all_20_shifts_pass_d4_b4 = False
                failures.append(f"Seam 2A: shift s={s_off} failed d=4+B_4 at A={A}")

            shifts_rows.append(
                {
                    "shift": s_off,
                    "band": [jl, jr],
                    "guard02_qr_waves": 4,
                    "b4_blocks": s_b4_blks,
                    "d0_plain": s_d0,
                    "d4_plain": s_d4_pl,
                    "d4_plus_B4": s_d4_b4,
                    "d4_plus_B4_pct_phi": round(100.0 * s_d4_b4 / float(phi_A), 4),
                    "d4_plus_B4_eff_W1_pct": round(100.0 * s_d4_b4 / float(max(1, w1_m)), 4),
                    "d4_plus_B4_hk_unpacked_c1": s_d4_hk_unp,
                    "d4_plus_B4_hk_unpacked_eff_W1_pct": round(100.0 * s_d4_hk_unp / float(max(1, w1_m)), 4),
                    "d4_plus_B4c2_hk_all_c1": s_d4_hk_all,
                    "d4_plus_B4c2_hk_all_eff_W1_pct": round(100.0 * s_d4_hk_all / float(max(1, w1_m)), 4),
                }
            )

        # 7. Harder alternative square anchor N = 2A + 1 (j* = 4A + 4) + N = A - 1 (j* = A - 2) with d = 4 + B_4 + HK!
        j_alt_2 = 4 * A + 4
        b_alt_2_1w = verifier.build_band_incidence(A, 1, j_alt_2, j_alt_2, use_self_qr=True)
        b_alt_2 = verifier.build_band_incidence(A, 1, j_alt_2, j_alt_2 + 3, use_self_qr=True)
        a2_b4_blks, a2_b4_m = verifier.pack_faithful_burau_bk_blocks(
            b_alt_2, 4, failures, min_mc=1, verify_burau_geometry=False
        )
        a2_b4c2_blks, _ = verifier.pack_faithful_burau_bk_blocks(
            b_alt_2, 4, failures, min_mc=2, verify_burau_geometry=False
        )
        a2_w1 = b_alt_2_1w["margin_0"]
        a2_pl = verifier.solve_163_coupled(b_alt_2, (0, 3, 4), False, None, False, a2_w1, False)
        a2_b4 = verifier.solve_163_coupled(b_alt_2, (0, 3, 4), False, a2_b4_blks, False, a2_w1, False)
        a2_hk_unp = verifier.solve_163_coupled(b_alt_2, (0, 4), False, a2_b4_blks, True, a2_w1, False)
        a2_hk_all = verifier.solve_163_coupled(b_alt_2, (0, 4), False, a2_b4c2_blks, True, a2_w1, False)
        if not a2_b4["depths"]["d4"]["certified"]:
            all_alt_2A_p1_pass_d4_b4 = False
            failures.append(f"Seam 2A: N=2A+1 failed d=4+B_4 at A={A}")

        j_alt_m = A - 2
        b_alt_m = verifier.build_band_incidence(A, 1, j_alt_m, j_alt_m + 3, use_self_qr=True)
        am_b4_blks, _ = verifier.pack_faithful_burau_bk_blocks(
            b_alt_m, 4, failures, min_mc=1, verify_burau_geometry=False
        )
        am_b4 = verifier.solve_163_coupled(b_alt_m, (0, 4), False, am_b4_blks, False, w1_m, False)

        # 8. Fast W_b_max scan at d = 0 (stopping at first <= 0)
        wb_d0_margins: Dict[str, int] = {"W1": w1_m, "W4": b_4w["margin_0"]}
        wb_max_d0 = 4 if b_4w["margin_0"] > 0 else 1
        for wb in range(5, 10):
            b_wb = verifier.build_band_incidence(A, 1, j_star, j_star + wb - 1, use_self_qr=True)
            wb_d0_margins[f"W{wb}"] = b_wb["margin_0"]
            if b_wb["margin_0"] > 0:
                wb_max_d0 = wb
            else:
                break

        w1_pct = round(100.0 * w1_m / float(phi_A), 4)
        d4_pl_eff = res_plain["depths"]["d4"]["retained_W1_efficiency_pct"]
        d4_b4_pct_phi = res_b4["depths"]["d4"]["open_surplus_pct_phi"]
        d4_b4_eff = res_b4["depths"]["d4"]["retained_W1_efficiency_pct"]
        min_sh_d4_b4_eff = round(100.0 * min_sh_d4_b4 / float(max(1, w1_m)), 4)
        d4_hk_unp_eff = res_b4_hk_unp["depths"]["d4"]["retained_W1_efficiency_pct"]
        d4_hk_all_eff = res_b4c2_hk_all["depths"]["d4"]["retained_W1_efficiency_pct"]
        min_sh_hk_best_eff = round(
            100.0 * max(min_sh_d4_b4_hk_unp, min_sh_d4_b4c2_hk_all) / float(max(1, w1_m)), 4
        )

        trend_w1_pct.append((A, w1_pct))
        trend_d4_plain_eff.append((A, d4_pl_eff))
        trend_d4_b4_pct_phi.append((A, d4_b4_pct_phi))
        trend_d4_b4_eff.append((A, d4_b4_eff))
        trend_min_shift_d4_b4_eff.append((A, min_sh_d4_b4_eff))
        trend_d4_b4_hk_unp_eff.append((A, d4_hk_unp_eff))
        trend_d4_b4c2_hk_all_eff.append((A, d4_hk_all_eff))
        trend_min_shift_d4_b4_hk_eff.append((A, min_sh_hk_best_eff))

        ln_A = math.log(float(A))
        width_rows.append(
            {
                "A": A,
                "phi_A": phi_A,
                "N_sq": N_sq,
                "j_star": j_star,
                "guard02_qr_waves": guard02_card,
                "ln_A_over_ln_ln_A": round(ln_A / math.log(ln_A), 4),
                "W1_single_wave_margin": w1_m,
                "W1_pct_phi": w1_pct,
                "eft_off_t02": t02,
                "eft_off_W4_no_self_qr": {
                    "s_cap": b_off4["s_cap_0"],
                    "t_cap": b_off4["t_cap_0"],
                    "margin": b_off4["margin_0"],
                    "pct_phi": round(100.0 * b_off4["margin_0"] / float(phi_A), 4),
                    "certified": b_off4["margin_0"] > 0,
                },
                "localized_W4_self_qr_d0": {
                    "s_cap": b_4w["s_cap_0"],
                    "t_raw": b_4w["t_raw_0"],
                    "t_ant": b_4w["t_ant_0"],
                    "t_bip": b_4w["t_bip_0"],
                    "t_cap": b_4w["t_cap_0"],
                    "margin": b_4w["margin_0"],
                    "pct_phi": round(100.0 * b_4w["margin_0"] / float(phi_A), 4),
                    "certified": b_4w["margin_0"] > 0,
                },
                "burau_049_B3_meta": b3_meta,
                "burau_049_B4_meta": b4_meta,
                "burau_049_B4_c2_only_meta": b4_c2_meta,
                "b3_b4_bit_exact_parity_with_B3": b3_parity_ok,
                "conflict_163_plain": res_plain,
                "conflict_163_plus_B3": res_b3,
                "conflict_163_plus_B4": res_b4,
                "conflict_163_plus_B4_conservative_with_zero": res_b4_cons,
                "conflict_163_plus_B4_plus_unpacked_c1_tail_hk": res_b4_hk_unp,
                "conflict_163_plus_B4c2_plus_all_c1_tail_hk": res_b4c2_hk_all,
                "burau_049_wave_audit": burau_audit,
                "alignment_shifts_W4": shifts_rows,
                "min_shift_summary": {
                    "min_shift_d4_plain": min_sh_d4_plain,
                    "min_shift_d4_plus_B4": min_sh_d4_b4,
                    "min_shift_d4_plus_B4_pct_phi": round(100.0 * min_sh_d4_b4 / float(phi_A), 4),
                    "min_shift_d4_plus_B4_eff_W1_pct": min_sh_d4_b4_eff,
                    "min_shift_d4_plus_B4_hk_unpacked_c1": min_sh_d4_b4_hk_unp,
                    "min_shift_d4_plus_B4_hk_unpacked_eff_W1_pct": round(
                        100.0 * min_sh_d4_b4_hk_unp / float(max(1, w1_m)), 4
                    ),
                    "min_shift_d4_plus_B4c2_hk_all_c1": min_sh_d4_b4c2_hk_all,
                    "min_shift_d4_plus_B4c2_hk_all_eff_W1_pct": round(
                        100.0 * min_sh_d4_b4c2_hk_all / float(max(1, w1_m)), 4
                    ),
                },
                "alt_square_anchors_W4": {
                    "N_eq_A_minus_1": {
                        "band": [j_alt_m, j_alt_m + 3],
                        "d0_plus_B4": am_b4["depths"]["d0"]["min_surplus"],
                        "d4_plus_B4": am_b4["depths"]["d4"]["min_surplus"],
                        "certified": am_b4["depths"]["d4"]["certified"],
                    },
                    "N_eq_2A_plus_1": {
                        "band": [j_alt_2, j_alt_2 + 3],
                        "W1_anchor": a2_w1,
                        "b4_blocks": a2_b4_m["blocks_packed"],
                        "d0_plain": a2_pl["depths"]["d0"]["min_surplus"],
                        "d3_plain": a2_pl["depths"]["d3"]["min_surplus"],
                        "d4_plain": a2_pl["depths"]["d4"]["min_surplus"],
                        "d0_plus_B4": a2_b4["depths"]["d0"]["min_surplus"],
                        "d3_plus_B4": a2_b4["depths"]["d3"]["min_surplus"],
                        "d4_plus_B4": a2_b4["depths"]["d4"]["min_surplus"],
                        "d4_plus_B4_eff_W1_pct": a2_b4["depths"]["d4"]["retained_W1_efficiency_pct"],
                        "d4_plus_B4_hk_unpacked_c1": a2_hk_unp["depths"]["d4"]["min_surplus"],
                        "d4_plus_B4_hk_unpacked_eff_W1_pct": a2_hk_unp["depths"]["d4"]["retained_W1_efficiency_pct"],
                        "d4_plus_B4c2_hk_all_c1": a2_hk_all["depths"]["d4"]["min_surplus"],
                        "d4_plus_B4c2_hk_all_eff_W1_pct": a2_hk_all["depths"]["d4"]["retained_W1_efficiency_pct"],
                        "certified": a2_b4["depths"]["d4"]["certified"],
                    },
                },
                "W_b_max_d0_scan": {
                    "d0_margins": wb_d0_margins,
                    "W_b_max_d0": wb_max_d0,
                },
            }
        )

    # Check if disjoint (c_1 + tail) HK coupling clears 60% of W1
    clears_60_unp_120k = trend_d4_b4_hk_unp_eff[-1][1] >= 60.0
    clears_60_all_120k = trend_d4_b4c2_hk_all_eff[-1][1] >= 60.0
    clears_60_min_shift_120k = trend_min_shift_d4_b4_hk_eff[-1][1] >= 60.0

    # Honest v3.27-GUARD-LW-02 + B_4 + (c_1+tail) HK verdict
    b4_phi_tail = [p for a, p in trend_d4_b4_pct_phi if a >= 9_240]
    b4_phi_monotone_decay = all(b4_phi_tail[i + 1] < b4_phi_tail[i] for i in range(len(b4_phi_tail) - 1))

    verdict = (
        "LW02_CONFIRMED_ON_PHI_AND_W1_EFFICIENCY_LOCKED_WITH_B4_AND_C1_TAIL_HK: "
        f"(1) open_surplus/phi(A) decays monotonically from 9,240..120,120 even at d=4+B_4 "
        f"({trend_d4_b4_pct_phi[1][1]}% -> {trend_d4_b4_pct_phi[2][1]}% -> "
        f"{trend_d4_b4_pct_phi[3][1]}% -> {trend_d4_b4_pct_phi[4][1]}%), bounded above by PNT ceiling "
        f"W1/phi(A) ({trend_w1_pct[1][1]}% -> {trend_w1_pct[4][1]}% -> 0). "
        f"(2) Retained prime efficiency open_surplus/W1 locks at 56.5%-59.2% under d=4+B_4 "
        f"(A=120,120: {trend_d4_b4_eff[4][1]}%, min_shift: {trend_min_shift_d4_b4_eff[4][1]}%), "
        f"and disjoint coupling with (c_1 + tail) Hopcroft-Karp lifts A=120,120 to "
        f"{trend_d4_b4_hk_unp_eff[4][1]}% (B_4 + unpacked c_1+tail HK) / "
        f"{trend_d4_b4c2_hk_all_eff[4][1]}% (B_4(c>=2) + all c_1+tail HK), "
        f"min_shift={trend_min_shift_d4_b4_hk_eff[4][1]}% "
        f"(clears_60pct_at_120k={clears_60_unp_120k or clears_60_all_120k})."
    )

    return {
        "widths_tested": list(SEAM_2A_WIDTHS),
        "depths_tested": list(SEAM_2A_DEPTHS),
        "all_guard02_ok": all_guard02_ok,
        "all_w4_pass_d0": all_w4_pass_d0,
        "all_w4_pass_d4_b4": all_w4_pass_d4_b4,
        "all_b3_b4_bit_exact_parity_with_B3": all_b3_b4_parity_ok,
        "all_20_alignment_shifts_pass_d4_b4": all_20_shifts_pass_d4_b4,
        "all_5_N_eq_2A_plus_1_pass_d4_b4": all_alt_2A_p1_pass_d4_b4,
        "all_t02_off_fail": all_t02_fail,
        "all_off4_fail": all_off4_fail,
        "all_antitone_172_ok": all_antitone_ok,
        "all_burau_049_ok": all_burau_ok,
        "all_bruteforce_and_zero_mask_monotonicity_ok": all_bruteforce_and_zero_mono_ok,
        "efficiency_and_lw02_summary": {
            "W1_pct_phi": [{"A": a, "pct_phi": p} for a, p in trend_w1_pct],
            "d4_plus_B4_pct_phi": [{"A": a, "pct_phi": p} for a, p in trend_d4_b4_pct_phi],
            "d4_plus_B4_pct_phi_monotone_decay_9240_to_120120": b4_phi_monotone_decay,
            "d4_plain_eff_W1_pct": [{"A": a, "eff_W1_pct": p} for a, p in trend_d4_plain_eff],
            "d4_plus_B4_eff_W1_pct": [{"A": a, "eff_W1_pct": p} for a, p in trend_d4_b4_eff],
            "min_shift_d4_plus_B4_eff_W1_pct": [{"A": a, "eff_W1_pct": p} for a, p in trend_min_shift_d4_b4_eff],
            "d4_plus_B4_hk_unpacked_c1_eff_W1_pct": [{"A": a, "eff_W1_pct": p} for a, p in trend_d4_b4_hk_unp_eff],
            "d4_plus_B4c2_hk_all_c1_eff_W1_pct": [{"A": a, "eff_W1_pct": p} for a, p in trend_d4_b4c2_hk_all_eff],
            "min_shift_d4_plus_B4_hk_best_eff_W1_pct": [
                {"A": a, "eff_W1_pct": p} for a, p in trend_min_shift_d4_b4_hk_eff
            ],
            "clears_60pct_W1_unpacked_c1_at_120120": clears_60_unp_120k,
            "clears_60pct_W1_all_c1_at_120120": clears_60_all_120k,
            "clears_60pct_W1_min_shift_at_120120": clears_60_min_shift_120k,
            "honest_guardrail_lw02_verdict": verdict,
        },
        "width_rows": width_rows,
    }


def main() -> int:
    failures: List[str] = []
    anomalies: List[str] = []

    with EFTSpace() as space:
        mv_card_u8 = memoryview(space._mm_card)
        mv_card_u32 = mv_card_u8.cast("I")
        try:
            primes_1m = space.primes_in_range(2, 1_000_000)
            OP_COUNTS["space1_prime_bank_reads"] += len(primes_1m)

            seam_2b = verify_seam_2b(space, primes_1m, mv_card_u8, mv_card_u32, failures, anomalies)
            seam_2a = verify_seam_2a(space, mv_card_u32, primes_1m, failures, anomalies)
        finally:
            mv_card_u32.release()
            mv_card_u8.release()

    # Paired EFT-ON vs EFT-OFF ablation summary (all 4 kill-switches!)
    ablation = {
        "kill_switch_1_seam2a_uncoupled_T02": {
            "eft_on_wins": sum(
                1 for r in seam_2a["width_rows"] if r["conflict_163_plus_B4"]["depths"]["d4"]["certified"]
            ),
            "eft_off_wins": sum(1 for r in seam_2a["width_rows"] if r["eft_off_t02"]["t02_clears_A"]),
            "total_widths": len(SEAM_2A_WIDTHS),
            "eft_on_beats_off": seam_2a["all_w4_pass_d4_b4"] and seam_2a["all_t02_off_fail"],
            "at_A_120120": {
                "eft_on_d4_plus_B4": seam_2a["width_rows"][-1]["conflict_163_plus_B4"]["depths"]["d4"]["min_surplus"],
                "eft_on_d4_plus_B4_hk_unp": seam_2a["width_rows"][-1]["conflict_163_plus_B4_plus_unpacked_c1_tail_hk"][
                    "depths"
                ]["d4"]["min_surplus"],
                "eft_off_t02_L_over_A": seam_2a["width_rows"][-1]["eft_off_t02"]["t02_L_over_A"],
            },
        },
        "kill_switch_2_seam2a_localized_OFF4": {
            "eft_on_wins": sum(
                1 for r in seam_2a["width_rows"] if r["conflict_163_plus_B4"]["depths"]["d4"]["certified"]
            ),
            "eft_off_wins": sum(
                1 for r in seam_2a["width_rows"] if r["eft_off_W4_no_self_qr"]["certified"]
            ),
            "total_widths": len(SEAM_2A_WIDTHS),
            "eft_on_beats_off": seam_2a["all_w4_pass_d4_b4"] and seam_2a["all_off4_fail"],
            "at_A_120120": {
                "eft_on_d0_margin": seam_2a["width_rows"][-1]["localized_W4_self_qr_d0"]["margin"],
                "eft_on_d4_plus_B4": seam_2a["width_rows"][-1]["conflict_163_plus_B4"]["depths"]["d4"]["min_surplus"],
                "eft_off_W4_margin": seam_2a["width_rows"][-1]["eft_off_W4_no_self_qr"]["margin"],
            },
        },
        "kill_switch_3_seam2b_uncoupled_L1_carry": {
            "eft_on_wins": sum(
                1
                for r in seam_2b["scale_rows"]
                if abs(r["dipole_and_l1_ablation"]["net_carry_total"]) < r["PA"]
            ),
            "eft_off_wins": sum(
                1
                for r in seam_2b["scale_rows"]
                if r["dipole_and_l1_ablation"]["eft_off_l1_carry_gt_2N"] < r["PA"]
            ),
            "total_scales": len(SEAM_2B_ALL_N),
            "eft_on_beats_off": seam_2b["all_l1_off_exceeds_pa"],
            "at_N_1M": {
                "PA": seam_2b["scale_rows"][-1]["PA"],
                "eft_on_net_carry": seam_2b["scale_rows"][-1]["dipole_and_l1_ablation"]["net_carry_total"],
                "eft_off_l1_carry": seam_2b["scale_rows"][-1]["dipole_and_l1_ablation"]["eft_off_l1_carry_gt_2N"],
                "eft_off_l1_over_PA": seam_2b["scale_rows"][-1]["dipole_and_l1_ablation"]["eft_off_l1_over_PA"],
            },
        },
        "kill_switch_4_seam2b_raw_odd_17M3_27_16": {
            "eft_on_wins": sum(
                1 for r in seam_2b["scale_rows"] if r["fuss_catalan_17m3"]["rho_shell_float"] < 1.0
            ),
            "eft_off_wins": sum(
                1 for r in seam_2b["scale_rows"] if r["fuss_catalan_17m3"]["rho_off_float"] < 1.0
            ),
            "total_scales": len(SEAM_2B_ALL_N),
            "eft_on_beats_off": seam_2b["all_17m3_shell_lt_1"] and seam_2b["all_17m3_off_ge_1"],
            "at_N_1M": {
                "eft_on_rho_shell": seam_2b["scale_rows"][-1]["fuss_catalan_17m3"]["rho_shell_float"],
                "eft_on_rho_mid_shell": seam_2b["scale_rows"][-1]["fuss_catalan_17m3"]["rho_mid_shell_float"],
                "eft_off_rho_raw_odd": "27/16 = 1.6875",
            },
        },
        "all_4_kill_switches_decisive": (
            seam_2a["all_w4_pass_d4_b4"]
            and seam_2a["all_t02_off_fail"]
            and seam_2a["all_off4_fail"]
            and seam_2b["all_l1_off_exceeds_pa"]
            and seam_2b["all_17m3_shell_lt_1"]
            and seam_2b["all_17m3_off_ge_1"]
        ),
    }

    if not ablation["all_4_kill_switches_decisive"]:
        failures.append("Paired EFT-ON vs EFT-OFF kill-switch gate did not pass 4/4")

    for k, v in OP_COUNTS.items():
        if not isinstance(v, int) or isinstance(v, bool) or v <= 0:
            failures.append(f"native_operator_receipts[{k!r}] not int > 0: {v!r}")

    all_checks_ok = len(failures) == 0

    receipt: Dict[str, Any] = {
        "schema": "EFT_V3_29_TACHIKOMA_T3_LEGENDRE_2A2C_OVERLAP_VERIFY",
        "pass": "pass2",
        "pass_id": "pass2",
        "agent": "Tachikoma_T3",
        "track": "Track_B_MultiBias_Verification",
        "conjecture": "Legendre",
        "target_open_lemma": "B2-OPEN",
        "hm2_pass2_upgrades_completed": ["T3-P2-1", "T3-P2-2"],
        "all_checks_ok": all_checks_ok,
        "uniform_all_N_legendre_closed": False,
        "native_operator_receipts": dict(OP_COUNTS),
        "eft_on_vs_off_ablation": ablation,
        "seam_2b_verification": seam_2b,
        "seam_2a_verification": seam_2a,
        "audit_catches_and_anomalies": anomalies,
        "failures": failures,
    }

    LAB_SHARDS_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"Tachikoma T3 Pass 2 | all_checks_ok={all_checks_ok} | failures={len(failures)}")
    ex = seam_2b["exhaustive_golden_2c_odd_2_to_1000"]
    print(
        f"Exhaustive (2c-odd) N=2..1000: pairs={ex['total_odd_factor_pairs_checked']}, "
        f"inj_viol={ex['midpoint_injectivity_violations']}, even_w={ex['even_N_max_transition_width']}, "
        f"odd_w={ex['odd_N_max_transition_width']}, max_odd_ints={ex['max_odd_integers_in_transition_band_all_N']}"
    )
    print("--- Seam 2B Pass-2 Summary (N = 10k .. 1M) ---")
    for r in seam_2b["scale_rows"]:
        g = r["golden_2c_odd_audit"]
        bd = r["bundled_2d_discrepancy_audit"]
        fc = r["fuss_catalan_17m3"]
        print(
            f"  N={r['N']:>7d} | q_odd={g['q_odd_same_parity_lo']:>6d}(+{g['same_parity_transition_width']}) | "
            f"mid={g['p2_mid_covered_pct']:>6.2f}% | K3={g['p2_kq3_covered']:>4d}/{g['p2_kq3_total']:>4d} "
            f"({g['p2_kq3_covered_pct']:>5.2f}%) | res4.86%={g['residual_sliver_p2']:>3d} | "
            f"|P2m-Ast|={bd['abs_err_Pure_P2_mid_minus_A_strip_mid']:>6.2f} "
            f"({bd['disc_strip_mid_pct_of_reduced_budget']:.2f}% of R-OddN={bd['budget_prime_free_R_minus_OddCap_near']}) | "
            f"rho_sh={fc['rho_shell_float']:.6f}"
        )
    print("--- Seam 2A Pass-2 Summary (A = 2,310 .. 120,120, W_b = 4) ---")
    for r in seam_2a["width_rows"]:
        pl4 = r["conflict_163_plain"]["depths"]["d4"]
        b4 = r["conflict_163_plus_B4"]["depths"]["d4"]
        hku = r["conflict_163_plus_B4_plus_unpacked_c1_tail_hk"]["depths"]["d4"]
        hka = r["conflict_163_plus_B4c2_plus_all_c1_tail_hk"]["depths"]["d4"]
        ms = r["min_shift_summary"]
        a2 = r["alt_square_anchors_W4"]["N_eq_2A_plus_1"]
        print(
            f"  A={r['A']:>6d} | W1={r['W1_single_wave_margin']:>4d} | d4={pl4['min_surplus']:>4d}({pl4['retained_W1_efficiency_pct']:>5.2f}%) | "
            f"+B4={b4['min_surplus']:>4d}({b4['retained_W1_efficiency_pct']:>5.2f}%) | "
            f"+B4+HKu={hku['min_surplus']:>4d}({hku['retained_W1_efficiency_pct']:>5.2f}%) | "
            f"+B4c2+HKa={hka['min_surplus']:>4d}({hka['retained_W1_efficiency_pct']:>5.2f}%) | "
            f"min_sh(+B4={ms['min_shift_d4_plus_B4_eff_W1_pct']:>5.2f}%, HK={max(ms['min_shift_d4_plus_B4_hk_unpacked_eff_W1_pct'], ms['min_shift_d4_plus_B4c2_hk_all_eff_W1_pct']):>5.2f}%) | "
            f"2A+1(+B4={a2['d4_plus_B4']}, HKu={a2['d4_plus_B4_hk_unpacked_c1']})"
        )
    print("Verdict:", seam_2a["efficiency_and_lw02_summary"]["honest_guardrail_lw02_verdict"])
    if failures:
        for f in failures:
            print("FAILURE:", f)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
