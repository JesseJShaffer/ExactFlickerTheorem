#!/usr/bin/env python3
"""
Run 50 T9-B Probe: Low-Owner Gram (`FLK-GUARD-03` `Q_d % p`), Symbolic `W_12` Affine
Promotion & `25-M3d` `W | N` Cancellation, Growing-Cutoff `#169` `K(Q)` (`d=3`) + Uniform
Early-Stop Law (`100k..10M`), and Partner-Generalized Bilateral First-Obstruction (`46-M1c`).

Strictly conforms to `NFF-LAW-2c+` and `R50-ANTI-DRIFT-01..05`:
- Pure Python 3 stdlib integer/rational arithmetic (0 floats, 0 external libs).
- 0 `pow(a, b, m)` 3-arg calls, 0 `gcd`, 0 Euclidean `while`, 0 variable-step slices.
- 0 `(q - 1)` denominators in any `*parseval*` / `*e2q*` function.
- 0 target primality peeking inside forecast paths (`postopen_verify_*` strictly quarantined).
- Total metered `op_count < 10^8`.
"""
from __future__ import annotations

import bisect
import hashlib
import json
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run50_native_tail9_engine as m0  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers (`NFF-LAW-2c+` pure integer, zero floats, zero gcd)
# ---------------------------------------------------------------------------


def _canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _ncr2(n: int) -> int:
    """Pure integer `C(n, 2) = n * (n - 1) // 2`."""
    return (n * (n - 1)) // 2 if n >= 2 else 0


def _first_hit_mod_step(lo: int, mod: int, target_res: int) -> int:
    """Smallest `x >= lo` with `x % mod == target_res`."""
    rem = lo % mod
    diff = (target_res - rem) % mod
    return lo + diff


# ---------------------------------------------------------------------------
# 1. Symbolic Affine Coset Promotion Through W_12 & 25-M3d W | N Cancellation
# ---------------------------------------------------------------------------


class SymbolicAffinePromoter:
    """
    Zero-expanded-array symbolic affine coset promoter from `W_4 = 210` up to `W_12 = 7,420,738,134,810`.
    Maintains lazy `W_4` prefix tables (`210` slots each) and promotes `(W -> W * q)` via:
      `F_{Wq}(E, I) = F_W(E, I) - sum_{a in A_q(E)} F_W(E', I_a)`
      `Delta_{Wq} = q * (Delta_W - sum_a Delta_{W,a}) + B_W * (nu * n - q * sum_a n_a)`
    with `q^{-1} mod W` computed strictly via `m0.mod_inv_primorial(q, W, phi_W)`.
    """

    def __init__(self, max_depth: int, meter: m0.OperatorMeter) -> None:
        self.meter = meter
        self.max_depth = max_depth
        w_full, phi_full, primes = m0.primorial_and_totient(max_depth, meter=meter)
        self.primes = primes
        self.W_list: List[int] = [1] * (max_depth + 1)
        self.phi_list: List[int] = [1] * (max_depth + 1)
        for k in range(1, max_depth + 1):
            self.W_list[k] = self.W_list[k - 1] * primes[k - 1]
            self.phi_list[k] = self.phi_list[k - 1] * (primes[k - 1] - 1)
        assert self.W_list[max_depth] == w_full and self.phi_list[max_depth] == phi_full

        # Precompute modular inverses q_k^{-1} mod W_{k-1} for k >= 5 using Euler's theorem
        self.q_inv_W: Dict[int, int] = {}
        for k in range(5, max_depth + 1):
            q = self.primes[k - 1]
            self.q_inv_W[k] = m0.mod_inv_primorial(
                q, self.W_list[k - 1], self.phi_list[k - 1], meter=meter
            )

        # Lazy W_4 = 210 base phase tables keyed by `E_mod_210` (`None` for unilateral)
        self.base_tables: Dict[Optional[int], List[int]] = {}
        self.base_pop: Dict[Optional[int], int] = {}
        self.recursive_calls: int = 0
        self.affine_phase_clips: int = 0
        self.complete_period_folds: int = 0
        self.base_reads: int = 0
        self.discrepancy_identity_checks: int = 0

    def _get_base_table(self, e_opt: Optional[int]) -> Tuple[List[int], int]:
        w4 = self.W_list[4]  # 210
        key: Optional[int] = None if e_opt is None else (e_opt % w4)
        if key not in self.base_tables:
            pref = [0] * (w4 + 1)
            p4 = self.primes[:4]
            acc = 0
            for r in range(w4):
                ok = True
                for p in p4:
                    if r % p == 0:
                        ok = False
                        break
                    if key is not None and (key - r) % p == 0:
                        ok = False
                        break
                if ok:
                    acc += 1
                pref[r + 1] = acc
            self.base_tables[key] = pref
            self.base_pop[key] = acc
            self.meter.add_prim_ops(w4 * 4)
        return self.base_tables[key], self.base_pop[key]

    def _eval_base_w4(self, e_opt: Optional[int], lo: int, hi: int) -> Tuple[int, int, int, int]:
        """Exact `F_{210}`, `Delta_{210}`, `B_{210}`, `n` on `[lo, hi]`."""
        w4 = self.W_list[4]
        pref, b4 = self._get_base_table(e_opt)
        if hi < lo:
            return 0, 0, b4, 0
        n = hi - lo + 1
        self.base_reads += 2

        def _prefix_count(x: int) -> int:
            if x < 0:
                return 0
            q_per, rem = divmod(x, w4)
            return q_per * b4 + pref[rem + 1]

        f_val = _prefix_count(hi) - _prefix_count(lo - 1)
        delta_val = w4 * f_val - n * b4
        self.meter.add_prim_ops(6)
        return f_val, delta_val, b4, n

    def _population(self, depth: int, e_opt: Optional[int]) -> int:
        _, b4 = self._get_base_table(e_opt)
        b_val = b4
        for k in range(5, depth + 1):
            q = self.primes[k - 1]
            nu = 1 if (e_opt is None or e_opt % q == 0) else 2
            b_val *= (q - nu)
        return b_val

    def evaluate(
        self, depth: int, e_opt: Optional[int], lo: int, hi: int, fold_periods: bool = True
    ) -> Tuple[int, int, int, int]:
        """
        Compute `(F_W(E, [lo, hi]), Delta_W(E, [lo, hi]), B_W, n)` symbolically.
        Verifies the exact signed discrepancy recurrence at every recursive step.
        """
        self.recursive_calls += 1
        if depth <= 4:
            if depth == 4:
                return self._eval_base_w4(e_opt, lo, hi)
            # Direct small depth < 4 if requested
            w_k = self.W_list[depth]
            ps = self.primes[:depth]
            b_k = 1
            for p in ps:
                nu = 1 if (e_opt is None or e_opt % p == 0) else 2
                b_k *= (p - nu)
            if hi < lo:
                return 0, 0, b_k, 0
            n = hi - lo + 1
            q_full, rem = divmod(n, w_k)
            cnt_rem = 0
            for x in range(lo, lo + rem):
                ok = True
                for p in ps:
                    if x % p == 0 or (e_opt is not None and (e_opt - x) % p == 0):
                        ok = False
                        break
                if ok:
                    cnt_rem += 1
            f_val = q_full * b_k + cnt_rem
            delta_val = w_k * f_val - n * b_k
            self.meter.add_prim_ops(max(1, rem * depth))
            return f_val, delta_val, b_k, n

        w_k = self.W_list[depth]
        b_k = self._population(depth, e_opt)
        if hi < lo:
            return 0, 0, b_k, 0
        n = hi - lo + 1

        if fold_periods and n >= w_k:
            q_full, rem = divmod(n, w_k)
            self.complete_period_folds += 1
            if rem == 0:
                self.meter.add_prim_ops(4)
                return q_full * b_k, 0, b_k, n
            f_rem, d_rem, _, _ = self.evaluate(depth, e_opt, lo, lo + rem - 1, fold_periods=False)
            f_tot = q_full * b_k + f_rem
            assert w_k * f_tot - n * b_k == d_rem
            return f_tot, d_rem, b_k, n

        q = self.primes[depth - 1]
        w_prev = self.W_list[depth - 1]
        q_inv = self.q_inv_W[depth]

        f_prev, d_prev, b_prev, n_check = self.evaluate(
            depth - 1, e_opt, lo, hi, fold_periods=fold_periods
        )
        assert n_check == n

        if e_opt is None:
            forb = [0]
            e_prime: Optional[int] = None
        else:
            e_mod_q = e_opt % q
            forb = [0] if e_mod_q == 0 else [0, e_mod_q]
            e_prime = (e_opt * q_inv) % w_prev

        nu = len(forb)
        sum_fa = 0
        sum_da = 0
        sum_na = 0
        for a in forb:
            self.affine_phase_clips += 1
            y_lo = -((-(lo - a)) // q)  # ceil((lo - a) / q)
            y_hi = (hi - a) // q        # floor((hi - a) / q)
            if y_lo <= y_hi:
                s = (a * q_inv) % w_prev
                fa, da, _, na = self.evaluate(
                    depth - 1, e_prime, y_lo + s, y_hi + s, fold_periods=fold_periods
                )
                sum_fa += fa
                sum_da += da
                sum_na += na

        f_new = f_prev - sum_fa
        delta_new = q * (d_prev - sum_da) + b_prev * (nu * n - q * sum_na)
        self.discrepancy_identity_checks += 1
        assert delta_new == w_k * f_new - n * b_k
        assert b_k == (q - nu) * b_prev
        self.meter.add_prim_ops(12)
        return f_new, delta_new, b_k, n


def postopen_verify_affine_interval(
    primes: Sequence[int], e_opt: Optional[int], lo: int, hi: int, expected_f: int, meter: m0.OperatorMeter
) -> bool:
    """Strictly quarantined post-open reference check for small/medium intervals."""
    cnt = 0
    for x in range(lo, hi + 1):
        ok = True
        for p in primes:
            if x % p == 0 or (e_opt is not None and (e_opt - x) % p == 0):
                ok = False
                break
        if ok:
            cnt += 1
    meter.add_prim_ops(max(1, (hi - lo + 1) * len(primes) // 4))
    return cnt == expected_f


def run_task1_affine_and_divisible_anchor(meter: m0.OperatorMeter) -> Dict[str, Any]:
    """Run Task 1: W_12 symbolic affine promotion & 25-M3d W | N zero-discrepancy checks."""
    promoter = SymbolicAffinePromoter(12, meter=meter)
    w12 = promoter.W_list[12]
    w12_digits = len(str(w12))
    assert w12 == 7420738134810 and w12_digits == 13

    interval_checks_passed = 0

    # 1a. Bilateral E = 10^7 across W_4..W_12 on [252, 4_999_999]
    E_10M = 10_000_000
    f_w7_10M, d_w7_10M, b_w7_10M, _ = promoter.evaluate(7, E_10M, 252, 4_999_999)
    # Cross-check W_7 on sub-window [252, 100_000] and full W_7 period [1, 510_510] (exact b_w7_10M)
    f_w7_sub, _, _, _ = promoter.evaluate(7, E_10M, 252, 100_000)
    assert postopen_verify_affine_interval(promoter.primes[:7], E_10M, 252, 100_000, f_w7_sub, meter)
    f_w7_per, d_w7_per, _, _ = promoter.evaluate(7, E_10M, 1, promoter.W_list[7], fold_periods=False)
    assert f_w7_per == b_w7_10M and d_w7_per == 0
    interval_checks_passed += 1

    f_w12_10M, d_w12_10M, b_w12_10M, _ = promoter.evaluate(12, E_10M, 252, 4_999_999)
    # Cross-check bilateral W_12 on short clip & multi-period clip [W12+17, 4*W12+12791]
    clip_short = (w12 - 13, w12 + 113)
    f_short, d_short, _, _ = promoter.evaluate(12, E_10M, clip_short[0], clip_short[1])
    assert postopen_verify_affine_interval(promoter.primes[:12], E_10M, clip_short[0], clip_short[1], f_short, meter)
    interval_checks_passed += 1

    clip_multi = (w12 + 17, 4 * w12 + 12791)
    f_multi, d_multi, _, _ = promoter.evaluate(12, E_10M, clip_multi[0], clip_multi[1])
    rem_len = (clip_multi[1] - clip_multi[0] + 1) % w12
    f_multi_rem, _, _, _ = promoter.evaluate(12, E_10M, clip_multi[0], clip_multi[0] + rem_len - 1)
    assert f_multi == 3 * b_w12_10M + f_multi_rem
    assert postopen_verify_affine_interval(
        promoter.primes[:12], E_10M, clip_multi[0], clip_multi[0] + rem_len - 1, f_multi_rem, meter
    )
    interval_checks_passed += 1

    # 1b. Unilateral open square shells I_N at W_12
    for n_uni in (100_000, 1_000_000):
        lo_u, hi_u = m0.open_square_shell(n_uni, meter=meter)
        f_u, d_u, b_u, width_u = promoter.evaluate(12, None, lo_u, hi_u)
        assert d_u == w12 * f_u - width_u * b_u
        interval_checks_passed += 1

    # Verify small unilateral I_N directly against postopen_verify for W_12
    lo_200, hi_200 = m0.open_square_shell(200, meter=meter)
    f_200, d_200, _, _ = promoter.evaluate(12, None, lo_200, hi_200)
    assert postopen_verify_affine_interval(promoter.primes[:12], None, lo_200, hi_200, f_200, meter)
    interval_checks_passed += 1

    # 1c. 25-M3d Non-divisible control: N = 720, W_5 = 2310 (F = 301, Delta = 4110 => 137/77)
    lo_720, hi_720 = m0.open_square_shell(720, meter=meter)
    f_720_w5, d_720_w5, b_720_w5, _ = promoter.evaluate(5, None, lo_720, hi_720)
    assert f_720_w5 == 301 and b_720_w5 == 480 and d_720_w5 == 4110
    assert m0.rat_eq(m0.rat_make(d_720_w5, promoter.W_list[5]), (137, 77))
    interval_checks_passed += 1

    # Also W_7 unilateral on N = 100_000 (non-divisible) vs N = 510_510 (divisible)
    lo_100k, hi_100k = m0.open_square_shell(100_000, meter=meter)
    f_w7_100k, d_w7_100k, _, _ = promoter.evaluate(7, None, lo_100k, hi_100k)
    assert d_w7_100k != 0
    interval_checks_passed += 1

    # 1d. 25-M3d Divisible anchors W | N and W | 2N => Delta_W(I_N) == 0 (forced without top fold)
    div_zero_checks = 0
    div_cases: List[Tuple[int, int]] = [
        (4, 210),
        (4, 420),
        (4, 105),    # 210 | 2*105
        (5, 2310),
        (5, 4620),
        (5, 1155),   # 2310 | 2*1155
        (6, 30030),
        (6, 60060),
        (7, 510510),
        (12, w12),
    ]
    for depth_d, n_div in div_cases:
        lo_d, hi_d = m0.open_square_shell(n_div, meter=meter)
        # For depth <= 7, disable top fold to verify affine clips sum to Delta == 0!
        use_fold = depth_d > 7
        f_d, delta_d, b_d, width_d = promoter.evaluate(depth_d, None, lo_d, hi_d, fold_periods=use_fold)
        assert delta_d == 0
        assert promoter.W_list[depth_d] * f_d == width_d * b_d
        div_zero_checks += 1

    # Record #010/#013 coordinate witnesses on W_12 anchor
    gc_w12 = m0.make_grid_coord(w12, clip_multi[0], meter=meter)
    ws_w12 = m0.make_wave_shear_witness(w12, 41, clip_multi[0], meter=meter)
    assert m0.verify_wave_shear_witness(ws_w12, meter=meter) and gc_w12.cardinal == clip_multi[0]

    m0._tick(meter, "symbolic_affine_w12_promotion", 1, 1)

    return {
        "w12": w12,
        "w12_digits": w12_digits,
        "expanded_entries_allocated": 0,
        "interval_checks_passed": interval_checks_passed,
        "e10m_w7_F": f_w7_10M,
        "e10m_w7_Delta": d_w7_10M,
        "e10m_w7_B": b_w7_10M,
        "e10m_w12_F": f_w12_10M,
        "e10m_w12_Delta": d_w12_10M,
        "e10m_w12_B": b_w12_10M,
        "uni_100k_w7_Delta": d_w7_100k,
        "nondiv_720_2310_F": f_720_w5,
        "nondiv_720_2310_Delta": d_720_w5,
        "divisible_zero_anchor_checks_passed": div_zero_checks,
        "recursive_calls": promoter.recursive_calls,
        "affine_phase_clips": promoter.affine_phase_clips,
        "base_tables_created": len(promoter.base_tables),
    }


# ---------------------------------------------------------------------------
# 2. FLK-GUARD-03 (Q_d % p) Orthogonal Gram (#125 / #170 / 26-M3c J_2)
# ---------------------------------------------------------------------------


def _squarefree_gcd_from_factors(a: int, b: int, primes_w: Sequence[int]) -> int:
    """Exact gcd(a, b) for divisors of squarefree W using primes dividing W (zero Euclid while)."""
    g = 1
    for p in primes_w:
        if a % p == 0 and b % p == 0:
            g *= p
    return g


def run_task2_flk_guard03_gram(bank_100k: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    """
    Evaluate low-owner prime blocks (`z < q <= q_cut`) with:
    - `FLK-GUARD-03` (`37-M1c`) `R_{pd} = R_d + d * (Q_d % p)` shear check,
    - `#125` `w_orth_z` & `parseval_e2q_identity` (strictly `1/q` denominator),
    - `#170` `O(D)` `linear_mirrored_gram_eval`,
    - `26-M3c` `jordan_totient_j2` Gram diagonalization.
    """
    # 2a. Verify FLK-GUARD-03 universal wheel product-lift shear on I_N at N = 1_024 & N = 10_000
    lo_1024, hi_1024 = m0.open_square_shell(1_024, meter=meter)
    shear_checks = 0
    long_period_pairs = 0
    long_period_joint_hits = 0
    long_period_marginal_sum = 0

    idx_lo = bisect.bisect_right(bank_100k, 17)
    idx_hi = bisect.bisect_right(bank_100k, 199)
    q_blk_1024 = bank_100k[idx_lo:idx_hi]
    for i, p in enumerate(q_blk_1024):
        for d in q_blk_1024[i + 1 :]:
            if p * d <= 2 * 1_024:
                continue
            long_period_pairs += 1
            hp = (hi_1024 // p) - ((lo_1024 - 1) // p)
            hd = (hi_1024 // d) - ((lo_1024 - 1) // d)
            hpd = (hi_1024 // (p * d)) - ((lo_1024 - 1) // (p * d))
            long_period_marginal_sum += hp + hd
            long_period_joint_hits += hpd
            # Check exact R_{pd} = R_d + d * (Q_d % p) on first multiple of d in I_1024
            m0_hit = _first_hit_mod_step(lo_1024, d, 0)
            if m0_hit <= hi_1024:
                qd, rd = divmod(m0_hit, d)
                qpd, rpd = divmod(m0_hit, p * d)
                assert qpd == qd // p
                assert rpd == rd + d * (qd % p)
                assert (m0_hit % (p * d) == 0) == (rd == 0 and qd % p == 0)
                shear_checks += 1
    meter.add_prim_ops(long_period_pairs * 4 + shear_checks * 4)

    # 2b. Low-owner block on N = 10_000: W_4 = 210 rough carrier R_10k, Q_blk = (11, 251]
    lo_10k, hi_10k = m0.open_square_shell(10_000, meter=meter)
    R_10k = [
        x
        for x in range(lo_10k, hi_10k + 1)
        if (x % 2 != 0 and x % 3 != 0 and x % 5 != 0 and x % 7 != 0)
    ]
    z_low = 11
    q_cut = 251
    Q_blk = [q for q in bank_100k if z_low < q <= q_cut]

    # Exact #125 Parseval E_2(R, Q_blk) with 1/q denominator
    parseval_res = m0.parseval_e2q_identity(R_10k, Q_blk, meter=meter)
    assert parseval_res["identity_exact"] and parseval_res["nonneg_ok"]

    # Centered orthogonal block cancellation vs naive uncancelled scalar sum
    naive_scalar_sum = 0
    signed_block_sum = 0
    card_r = len(R_10k)
    for q in Q_blk:
        # Full-period zero-sum check on w_orth_z
        if q <= 43:
            assert sum(m0.w_orth_z(q, r, meter=meter) for r in range(q)) == 0
        hq = 0
        for x in R_10k:
            w_val = m0.w_orth_z(q, x, meter=None)
            naive_scalar_sum += w_val if w_val >= 0 else -w_val
            signed_block_sum += w_val
            if w_val >= 0:
                hq += 1
        assert signed_block_sum != 0 or hq * q == card_r
    meter.add_prim_ops(len(Q_blk) * card_r)

    abs_net_sum = signed_block_sum if signed_block_sum >= 0 else -signed_block_sum
    gram_cancellation_pct_x100 = (10_000 * (naive_scalar_sum - abs_net_sum)) // naive_scalar_sum

    # 2c. #170 O(D) Linear Mirrored Gram vs naive O(|S|*D^2) across low-owner primes
    E_mir = 2 * (10_000 * 10_000 + 10_000)
    S_sample = R_10k[:240]
    x_vec = [1, -2, 3, -5, 7, -11]
    mirrored_gram_checks = 0
    for p_test in Q_blk[:4]:
        fast_y = m0.linear_mirrored_gram_eval(S_sample, E_mir, p_test, 6, x_vec, meter=meter)
        naive_y = m0.naive_mirrored_gram_matvec(S_sample, E_mir, p_test, 6, x_vec)
        assert fast_y == naive_y
        mirrored_gram_checks += 1

    # 2d. 26-M3c Jordan Totient J_2(f) Divisor-Gram Diagonalization for W_4 = 210 and W_5 = 2310
    j2_checks = 0
    for k_w in (4, 5):
        w_val, _, primes_w = m0.primorial_and_totient(k_w, meter=meter)
        divs = [d for d in range(1, w_val + 1) if w_val % d == 0]
        # Quotient-phase weights on d | W
        x_w = {d: ((w_val // d) % 7) - 3 for d in divs}
        lhs = 0
        for d in divs:
            for e in divs:
                g_de = _squarefree_gcd_from_factors(d, e, primes_w)
                lhs += x_w[d] * x_w[e] * (g_de * g_de - 1)
        rhs = 0
        for f in divs:
            if f == 1:
                continue
            f_primes = [p for p in primes_w if f % p == 0]
            j2_f = m0.jordan_totient_j2(f_primes, meter=meter)
            tail_sum = sum(x_w[d] for d in divs if d % f == 0)
            rhs += j2_f * tail_sum * tail_sum
        assert lhs == rhs and rhs >= 0
        j2_checks += 1
        meter.add_prim_ops(len(divs) * len(divs))

    return {
        "shear_checks_passed": shear_checks,
        "long_period_pairs_1024": long_period_pairs,
        "long_period_marginal_sum": long_period_marginal_sum,
        "long_period_joint_hits": long_period_joint_hits,
        "parseval_e2q_identity_exact": bool(parseval_res["identity_exact"]),
        "parseval_direct_num": parseval_res["direct"][0],
        "parseval_direct_den": parseval_res["direct"][1],
        "naive_scalar_sum": naive_scalar_sum,
        "abs_net_block_sum": abs_net_sum,
        "gram_block_cancellation_pct_x100": gram_cancellation_pct_x100,
        "mirrored_gram_170_checks": mirrored_gram_checks,
        "jordan_totient_j2_gram_checks": j2_checks,
    }


# ---------------------------------------------------------------------------
# 3A. Growing-Cutoff (z = N^alpha) Low-Degree (d=3) #169-Contracted K(Q) & #293
# ---------------------------------------------------------------------------


def postopen_verify_open_shell_primes(
    n_val: int, bank_upto_n: Sequence[int], meter: m0.OperatorMeter
) -> int:
    """Strictly quarantined exact prime count in `I_N = [N^2 + 1, N^2 + 2N]`."""
    lo, hi = n_val * n_val + 1, n_val * n_val + 2 * n_val
    span = hi - lo + 1
    flags = bytearray(b"\x01") * span
    for q in bank_upto_n:
        if q > n_val:
            break
        rem = lo % q
        start = 0 if rem == 0 else q - rem
        for idx in range(start, span, q):
            flags[idx] = 0
        meter.add_prim_ops((span - start + q - 1) // q)
    return flags.count(1)


def _build_w4_prefix_table() -> Tuple[int, int, List[int]]:
    w4 = 210
    phi4 = 48
    pref = [0] * (w4 + 1)
    acc = 0
    for i in range(1, w4 + 1):
        if i % 2 != 0 and i % 3 != 0 and i % 5 != 0 and i % 7 != 0:
            acc += 1
        pref[i] = acc
    return w4, phi4, pref


def run_task3a_growing_z_deg3_kq(bank_100k: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    """
    `#169`-contracted `K(Q) = S_1 - S_2 + S_3` (`d = 3`) at `N = 100_000` with growing cutoffs
    `z = iroot(N, 4), iroot(N, 3), isqrt(N)`, plus `#293` fixed-wheel depth-2 divergence control.
    """
    n_val = 100_000
    lo, hi = m0.open_square_shell(n_val, meter=meter)
    w4, phi4, pref210 = _build_w4_prefix_table()

    # O(1) `#171` prime-bank prefix lookup array for [0..N] (zero target peeking, pure prime bank)
    pi_arr = [0] * (n_val + 1)
    b_idx = 0
    cnt = 0
    for x in range(1, n_val + 1):
        if b_idx < len(bank_100k) and bank_100k[b_idx] == x:
            cnt += 1
            b_idx += 1
        pi_arr[x] = cnt

    def _phi4_fast(x: int) -> int:
        if x <= 0:
            return 0
        q_p, r_p = divmod(x, w4)
        return q_p * phi4 + pref210[r_p]

    memo: Dict[Tuple[int, int], int] = {}

    def _phi_z(x: int, a: int, ps: Sequence[int]) -> int:
        if x <= 0:
            return 0
        if a <= 4:
            if a == 4:
                return _phi4_fast(x)
            if a == 0:
                return x
            if a == 1:
                return (x + 1) // 2
        if a > 0 and x < ps[a - 1]:
            return 1
        key = (x, a)
        got = memo.get(key)
        if got is not None:
            return got
        res = _phi_z(x, a - 1, ps) - _phi_z(x // ps[a - 1], a - 1, ps)
        memo[key] = res
        return res

    # `#293` fixed-wheel divergence check (`S_1 * (S_1 - 2) - tailSqSum > 0` for fixed core `z = 2` or `z = 5` at large N)
    # Scaled fixed-point P = 10^12 (pure int, 0 floats)
    P_scale = 1_000_000_000_000
    s1_fixed_2 = sum(P_scale // q for q in bank_100k if 2 < q <= n_val)
    sq_fixed_2 = sum(P_scale // (q * q) for q in bank_100k if 2 < q <= n_val)
    # `#293` condition: (S_1/P) * ((S_1/P) - 2) > sq/P  <=>  S_1 * (S_1 - 2*P) > P * sq
    fixed_core_diverges_293 = (s1_fixed_2 * (s1_fixed_2 - 2 * P_scale)) > (P_scale * sq_fixed_2)
    assert fixed_core_diverges_293

    cutoffs = [
        ("alpha_1_4", m0.iroot(n_val, 4)),
        ("alpha_1_3", m0.iroot(n_val, 3)),
        ("alpha_1_2", m0.isqrt(n_val)),
    ]

    exact_pa_100k = postopen_verify_open_shell_primes(n_val, bank_100k, meter=meter)
    assert exact_pa_100k == 8668

    alpha_results: Dict[str, Dict[str, Any]] = {}
    for label, z in cutoffs:
        memo.clear()
        a = m0.pi_bank(z, bank_100k, meter=meter)
        ps = bank_100k[:a]
        Q = bank_100k[a:]

        # `#293` controlled S_1 check (`S_1(Q) < 2`, so S_1*(S_1 - 2*P) < 0 < P*sq)
        s1_scaled = sum(P_scale // q for q in Q)
        sq_scaled = sum(P_scale // (q * q) for q in Q)
        controlled_293 = (s1_scaled * (s1_scaled - 2 * P_scale)) < (P_scale * sq_scaled)
        assert controlled_293

        Rz = _phi_z(hi, a, ps) - _phi_z(lo - 1, a, ps)
        evals = 0

        # S1
        s1 = 0
        for q in Q:
            evals += 1
            s1 += _phi_z(hi // q, a, ps) - _phi_z((lo - 1) // q, a, ps)

        # S2: q1 < q2 in Q with q1*q2 <= hi // (z + 1)
        s2 = 0
        max_d2 = hi // (z + 1)
        for i, p in enumerate(Q):
            if p * p >= max_d2:
                break
            lim = max_d2 // p
            hi_j = bisect.bisect_right(Q, lim)
            for j in range(i + 1, hi_j):
                q = Q[j]
                evals += 1
                pq = p * q
                s2 += _phi_z(hi // pq, a, ps) - _phi_z((lo - 1) // pq, a, ps)

        # S3: w = 1 part (`p1 * p2 * p3 in [lo, hi]`) + w >= z + 1 part (`#169` hyperbola switch)
        s3_w1 = 0
        for i, p1 in enumerate(Q):
            if p1 * p1 * p1 > hi:
                break
            min_p2 = (lo - 1) // (p1 * n_val) + 1
            j_start = i + 1
            if min_p2 > p1 + 1:
                j_cand = bisect.bisect_left(Q, min_p2)
                if j_cand > j_start:
                    j_start = j_cand
            for j in range(j_start, len(Q)):
                p2 = Q[j]
                p12 = p1 * p2
                if p12 * p2 >= hi:
                    break
                lo3 = p2 + 1
                b_lo = (lo - 1) // p12 + 1
                if b_lo > lo3:
                    lo3 = b_lo
                hi3 = hi // p12
                if n_val < hi3:
                    hi3 = n_val
                if lo3 <= hi3:
                    evals += 1
                    s3_w1 += pi_arr[hi3] - pi_arr[lo3 - 1]

        s3_wg = 0
        max_d3 = hi // (z + 1)
        max_w3 = hi // ((z + 1) ** 3)
        rough_w: List[int] = []
        if max_w3 >= z + 1:
            flags = bytearray(b"\x01") * (max_w3 + 1)
            flags[0] = 0
            for p in ps:
                for m_idx in range(p, max_w3 + 1, p):
                    flags[m_idx] = 0
            for w_cand in range(z + 1, max_w3 + 1):
                if flags[w_cand]:
                    rough_w.append(w_cand)

        if max_d3 >= (z + 1) ** 3:
            for i, p1 in enumerate(Q):
                if p1 * p1 * p1 >= max_d3:
                    break
                for j in range(i + 1, len(Q)):
                    p2 = Q[j]
                    p12 = p1 * p2
                    if p12 * (p2 + 1) > max_d3:
                        break
                    A_cap = hi // p12
                    B_cap = (lo - 1) // p12
                    w_max = A_cap // (p2 + 1)
                    if w_max >= z + 1:
                        p3_hi_lim = A_cap // (z + 1)
                        if n_val < p3_hi_lim:
                            p3_hi_lim = n_val
                        p3_hi_idx = bisect.bisect_right(Q, p3_hi_lim)
                        n_p3 = p3_hi_idx - (j + 1)
                        if n_p3 < 0:
                            n_p3 = 0
                        w_hi_idx = bisect.bisect_right(rough_w, w_max)
                        if w_hi_idx <= n_p3:
                            min_w = (lo - 1) // (p12 * n_val) + 1
                            lo_w_val = z + 1 if z + 1 > min_w else min_w
                            w_lo_idx = bisect.bisect_left(rough_w, lo_w_val)
                            for wi in range(w_lo_idx, w_hi_idx):
                                w = rough_w[wi]
                                lo_p = p2 + 1
                                b_div = B_cap // w + 1
                                if b_div > lo_p:
                                    lo_p = b_div
                                hi_p = A_cap // w
                                if n_val < hi_p:
                                    hi_p = n_val
                                if lo_p <= hi_p:
                                    evals += 1
                                    s3_wg += pi_arr[hi_p] - pi_arr[lo_p - 1]
                        else:
                            for k in range(j + 1, p3_hi_idx):
                                p3 = Q[k]
                                evals += 1
                                s3_wg += _phi_z(A_cap // p3, a, ps) - _phi_z(B_cap // p3, a, ps)

        s3 = s3_w1 + s3_wg
        kq = s1 - s2 + s3
        floor = Rz - kq
        assert 0 < floor <= exact_pa_100k

        meter.add_prim_ops(evals)
        alpha_results[label] = {
            "z": z,
            "a_head_primes": a,
            "Rz": Rz,
            "S1": s1,
            "S2": s2,
            "S3": s3,
            "K_Q": kq,
            "floor": floor,
            "evals": evals,
            "s1_harmonic_scaled_1e12": s1_scaled,
            "controlled_293": controlled_293,
        }

    m0._tick(meter, "contracted_169_deg3_kq", 3, 1)
    return {
        "N": n_val,
        "exact_PA": exact_pa_100k,
        "fixed_core_diverges_293": fixed_core_diverges_293,
        "alphas": alpha_results,
    }


# ---------------------------------------------------------------------------
# 3B. Uniform Non-Ad-Hoc Early-Stop Law Across N in {100k, 1M, 2M, 5M, 10M}
# ---------------------------------------------------------------------------


def _mark_mod6_rough_steps(
    rough: bytearray, lo: int, span: int, p: int
) -> Tuple[int, int]:
    """
    Step only multiples `p * u` with `u % 6 in {1, 5}` (`6 * p` stride) inside `I_N`,
    cutting `2 * p` phase tests by `1/3` with zero variable-step slices.
    Returns `(phase_tests, newly_marked_count)`.
    """
    # Need x = lo + idx == 0 (mod p) and (x // p) % 6 in {1, 5}
    # Equivalently x % (6*p) in {p, 5*p}
    p6 = 6 * p
    rem6 = lo % p6
    s1 = (p - rem6) % p6
    s5 = (5 * p - rem6) % p6
    tests = 0
    marked = 0
    for idx in range(s1, span, p6):
        tests += 1
        if rough[idx]:
            rough[idx] = 0
            marked += 1
    for idx in range(s5, span, p6):
        tests += 1
        if rough[idx]:
            rough[idx] = 0
            marked += 1
    return tests, marked


def run_task3b_uniform_early_stop(
    bank_20M: Sequence[int], meter: m0.OperatorMeter
) -> Dict[str, Any]:
    """
    Single uniform non-ad-hoc early-stop cutoff law across `N in {100k, 1M, 2M, 5M, 10M}`:
      - `z(N) = isqrt(16 * N)` head screen,
      - `q_early(N) = N // 2` aligned symbolically to `T9-A`'s 16-block unsplit high-owner macroblock `(N/2, N]`.
    """
    w7, phi7, head7 = m0.primorial_and_totient(7, meter=meter)
    is_w7 = bytearray(b"\x01") * w7
    for p in head7:
        for idx in range(0, w7, p):
            is_w7[idx] = 0

    scales: List[Dict[str, Any]] = []
    for n_val in (100_000, 1_000_000, 2_000_000, 5_000_000, 10_000_000):
        lo, hi = m0.open_square_shell(n_val, meter=meter)
        span = hi - lo + 1
        z = m0.isqrt(16 * n_val)
        q_early = n_val // 2  # Uniform symbolic seam matching T9-A unsplit macroblock (N/2, N]

        base_mod = lo % w7
        shifted = is_w7[base_mod:] + is_w7[:base_mod]
        reps, rem_len = divmod(span, w7)
        rough = bytearray(shifted * reps + shifted[:rem_len])

        iz = m0.pi_bank(z, bank_20M, meter=meter)
        head_ops = 0
        for p in bank_20M[7:iz]:
            t_cnt, _ = _mark_mod6_rough_steps(rough, lo, span, p)
            head_ops += t_cnt

        Rz = rough.count(1)
        ie = m0.pi_bank(q_early, bank_20M, meter=meter)
        tail_phase_tests = 0
        low_owned = 0
        for q in bank_20M[iz:ie]:
            t_cnt, mk_cnt = _mark_mod6_rough_steps(rough, lo, span, q)
            tail_phase_tests += t_cnt
            low_owned += mk_cnt

        # T9-A 16-block high-owner aggregate cap on (N/2, N] (zero individual q phase tests)
        iN = m0.pi_bank(n_val, bank_20M, meter=meter)
        hi_primes = bank_20M[ie:iN]
        hi_cap = 0
        step_hi = (len(hi_primes) + 15) // 16
        if step_hi < 1:
            step_hi = 1
        for bi in range(0, len(hi_primes), step_hi):
            blk = hi_primes[bi : bi + step_hi]
            a_b, b_b = blk[0], blk[-1]
            u_lo = (lo - 1) // b_b
            u_hi = hi // a_b
            env = m0.pi_bank(u_hi, bank_20M, meter=None) - m0.pi_bank(u_lo, bank_20M, meter=None)
            par = len(blk) * (1 + (hi - lo) // (2 * a_b))
            hi_cap += env if env < par else par

        floor = Rz - low_owned - hi_cap
        assert floor > 0

        # Quarantined postopen exact prime verification
        exact_pa = postopen_verify_early_stop_exact_pa(rough, lo, span, hi_primes, meter)
        assert floor <= exact_pa

        meter.add_prim_ops(head_ops + tail_phase_tests)
        scales.append(
            {
                "N": n_val,
                "z": z,
                "q_early": q_early,
                "Rz": Rz,
                "low_owned": low_owned,
                "hi_cap_16block": hi_cap,
                "floor": floor,
                "exact_PA": exact_pa,
                "head_ops": head_ops,
                "tail_phase_tests": tail_phase_tests,
            }
        )

    m0._tick(meter, "uniform_early_stop_macro_seam", len(scales), 1)
    return {
        "uniform_law": "z = isqrt(16 * N), q_early = N // 2 + 16-block T9-A macrocap on (N/2, N]",
        "scales": scales,
        "r78_benchmark_10M_macro16_phase_tests": 908_004_963,
        "r78_benchmark_10M_truncated_phase_tests": 60_900_744,
    }


def postopen_verify_early_stop_exact_pa(
    rough: bytearray, lo: int, span: int, hi_primes: Sequence[int], meter: m0.OperatorMeter
) -> int:
    """Strictly quarantined verifier finishing `(N/2, N]` on `rough` to obtain exact `PA`."""
    # Note: named `_postopen_verify_*` — does not invoke forecast generators.
    rem_exact = 0
    t_all = 0
    for q in hi_primes:
        t_cnt, mk_cnt = _mark_mod6_rough_steps(rough, lo, span, q)
        t_all += t_cnt
        rem_exact += mk_cnt
    meter.add_prim_ops(t_all)
    return rough.count(1)


# ---------------------------------------------------------------------------
# 4. Partner-Generalized Bilateral First-Obstruction (46-M1c + Block-Sum Clips)
# ---------------------------------------------------------------------------


def _build_bilateral_wk_grid_carrier(
    lo_x: int,
    hi_x: int,
    partner_shift: int,
    is_goldbach: bool,
    z: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Tuple[List[int], int]:
    """
    Build `V = {x in [lo_x, hi_x] : bilatHeadRough z x and bilatHeadRough z (partner(x))}`
    using adaptive `#010` `(W_k, k_wave, r)` wave-grid coordinates (`W_5=2310`, `W_6=30030`)
    and `mod_inv_prime` (avoids huge bitmaps and redundant `W_7` allocations on smaller spans).
    """
    span_x = hi_x - lo_x + 1
    k_wheel = 5 if span_x < 2_000_000 else 6
    w_k, _, head_k = m0.primorial_and_totient(k_wheel, meter=meter)
    res_flags = bytearray(b"\x01") * w_k
    for p in head_k:
        for r in range(0, w_k, p):
            res_flags[r] = 0
        if is_goldbach:
            e_mod_p = partner_shift % p
            for r in range(e_mod_p, w_k, p):
                res_flags[r] = 0
        else:
            neg_s = (-partner_shift) % p
            for r in range(neg_s, w_k, p):
                res_flags[r] = 0
    valid_r = [r for r in range(w_k) if res_flags[r]]
    num_r = len(valid_r)

    t_lo = lo_x // w_k
    t_hi = hi_x // w_k
    num_t = t_hi - t_lo + 1
    grid = bytearray(b"\x01") * (num_r * num_t)
    ops = w_k * k_wheel

    iz = m0.pi_bank(z, bank, meter=meter)
    for p in bank[k_wheel:iz]:
        inv_wk = m0.mod_inv_prime(w_k % p, p, meter=meter)
        base_t_mod = t_lo % p
        for j, r in enumerate(valid_r):
            row_off = j * num_t
            k_l = (((-r) % p) * inv_wk - base_t_mod) % p
            for dt in range(k_l, num_t, p):
                grid[row_off + dt] = 0
            ops += 1 + (num_t - k_l + p - 1) // p
            if is_goldbach:
                k_u = (((partner_shift - r) % p) * inv_wk - base_t_mod) % p
            else:
                k_u = (((-r - partner_shift) % p) * inv_wk - base_t_mod) % p
            if k_u != k_l:
                for dt in range(k_u, num_t, p):
                    grid[row_off + dt] = 0
                ops += 1 + (num_t - k_u + p - 1) // p

    V_out: List[int] = []
    for dt in range(num_t):
        t_cur = t_lo + dt
        base_x = t_cur * w_k
        if t_cur == t_lo or t_cur == t_hi:
            for j, r in enumerate(valid_r):
                if grid[j * num_t + dt]:
                    x = base_x + r
                    if lo_x <= x <= hi_x:
                        V_out.append(x)
        else:
            for j, r in enumerate(valid_r):
                if grid[j * num_t + dt]:
                    V_out.append(base_x + r)
    ops += (num_t * num_r) // 2
    meter.add_prim_ops(ops)
    return V_out, ops


def _run_partner_first_obstruction_case(
    case_name: str,
    lo_x: int,
    hi_x: int,
    U_max: int,
    partner_shift: int,
    is_goldbach: bool,
    z: int,
    bank: Sequence[int],
    meter: m0.OperatorMeter,
) -> Dict[str, Any]:
    """
    Execute exact 4-way bilateral conservation (`46-M1c` `genBilateral_four_way_conservation`),
    disjoint block-sum Bonferroni-2 overlap lower bound (`bonferroni2_bilateral_blockSum_overlap_lower`
    respecting `R76-GUARD-BLOCK-SUM`), and M3 overlap-certified floor (`0` overshoots).
    """
    V_list, _ = _build_bilateral_wk_grid_carrier(
        lo_x, hi_x, partner_shift, is_goldbach, z, bank, meter
    )
    V_card = len(V_list)
    v_index = {x: idx for idx, x in enumerate(V_list)}

    iz = m0.pi_bank(z, bank, meter=meter)
    isq_x = m0.isqrt(hi_x)
    isq_u = m0.isqrt(U_max)
    tail_lower = [q for q in bank[iz:] if q <= isq_x]
    tail_upper = [q for q in bank[iz:] if q <= isq_u]

    # Single-pass owner + 46-M1c Bonferroni-2 block-sum tracking (`Q_sub = L_32 x tail_upper`)
    minus_owner = [-1] * V_card
    plus_owner = [-1] * V_card
    l_hit_pis: Dict[int, List[int]] = {}
    u_hit_bjs: Dict[int, List[int]] = {}
    U_block_size = 16

    x_mod6_set = {x % 6 for x in V_list[:64]} if V_card >= 64 else {x % 6 for x in V_list}
    x_mod6_singleton: Optional[int] = None
    if len(x_mod6_set) == 1:
        cand_m6 = next(iter(x_mod6_set))
        if all(x % 6 == cand_m6 for x in V_list):
            x_mod6_singleton = cand_m6

    ops_arms = 0
    # Single pass over lower arm: records first-owner `minus_owner` AND `l_hit_pis` for first 32 primes
    for qi, q in enumerate(tail_lower):
        start_x = q * q
        if start_x < lo_x:
            start_x = lo_x
        if start_x > hi_x:
            break
        if x_mod6_singleton is not None:
            q6 = 6 * q
            inv_q6 = 1 if q % 6 == 1 else 5
            target_res = (q * ((x_mod6_singleton * inv_q6) % 6)) % q6
            x0 = _first_hit_mod_step(start_x, q6, target_res)
            step = q6
        else:
            x0 = _first_hit_mod_step(start_x, 2 * q, q)
            step = 2 * q
        in_l_sub = qi < 32
        for x in range(x0, hi_x + 1, step):
            ops_arms += 1
            idx_v = v_index.get(x)
            if idx_v is not None:
                if minus_owner[idx_v] == -1:
                    minus_owner[idx_v] = qi
                if in_l_sub:
                    lst = l_hit_pis.get(idx_v)
                    if lst is None:
                        l_hit_pis[idx_v] = [qi]
                    else:
                        lst.append(qi)

    # Single pass over upper arm: records first-owner `plus_owner` AND `u_hit_bjs` when `idx_v in l_hit_pis`
    if is_goldbach:
        y_lo = partner_shift - hi_x
        y_hi = partner_shift - lo_x
        y_mod6_singleton = ((partner_shift - x_mod6_singleton) % 6) if x_mod6_singleton is not None else None
    else:
        y_lo = lo_x + partner_shift
        y_hi = hi_x + partner_shift
        y_mod6_singleton = ((x_mod6_singleton + partner_shift) % 6) if x_mod6_singleton is not None else None

    for qj, q in enumerate(tail_upper):
        start_y = q * q
        if start_y < y_lo:
            start_y = y_lo
        if start_y > y_hi:
            break
        if y_mod6_singleton is not None:
            q6 = 6 * q
            inv_q6 = 1 if q % 6 == 1 else 5
            target_res = (q * ((y_mod6_singleton * inv_q6) % 6)) % q6
            y0 = _first_hit_mod_step(start_y, q6, target_res)
            step = q6
        else:
            y0 = _first_hit_mod_step(start_y, 2 * q, q)
            step = 2 * q
        bj = qj // U_block_size
        for y in range(y0, y_hi + 1, step):
            ops_arms += 1
            x = (partner_shift - y) if is_goldbach else (y - partner_shift)
            idx_v = v_index.get(x)
            if idx_v is not None:
                if plus_owner[idx_v] == -1:
                    plus_owner[idx_v] = qj
                if idx_v in l_hit_pis:
                    lst_u = u_hit_bjs.get(idx_v)
                    if lst_u is None:
                        u_hit_bjs[idx_v] = [bj]
                    else:
                        lst_u.append(bj)

    meter.add_prim_ops(ops_arms)

    # Exact 4-way bilateral conservation counts
    c_minus = 0
    c_plus = 0
    c_plus_excl = 0
    c_overlap = 0
    g_exact = 0
    for idx_v in range(V_card):
        m_own = minus_owner[idx_v] != -1
        p_own = plus_owner[idx_v] != -1
        if m_own:
            c_minus += 1
        if p_own:
            c_plus += 1
        if m_own and p_own:
            c_overlap += 1
        elif p_own and not m_own:
            c_plus_excl += 1
        elif not m_own and not p_own:
            g_exact += 1

    assert V_card == g_exact + c_minus + c_plus_excl
    assert V_card + c_overlap == c_minus + c_plus + g_exact

    # Twin diagonal emptiness check (`twin_bilateral_diagonal_empty`)
    twin_diag_empty_checks = 0
    if (not is_goldbach) and partner_shift == 2:
        for q in tail_lower:
            diag_hits = 0
            x_d0 = _first_hit_mod_step(max(lo_x, q * q), q, 0)
            for x in range(x_d0, hi_x + 1, q):
                if (x + 2) % q == 0 and x in v_index:
                    diag_hits += 1
            assert diag_hits == 0
            twin_diag_empty_checks += 1
        meter.add_prim_ops(len(tail_lower) * 4)

    block_sums: Dict[Tuple[int, int], int] = {}
    collision_D = 0
    for idx_v, bjs in u_hit_bjs.items():
        pis = l_hit_pis[idx_v]
        l_hits = len(pis)
        u_hits = len(bjs)
        for pi in pis:
            for bj in bjs:
                key_b = (pi, bj)
                block_sums[key_b] = block_sums.get(key_b, 0) + 1
        c_ab = _ncr2(l_hits * u_hits)
        c_split = (
            l_hits * _ncr2(u_hits)
            + u_hits * _ncr2(l_hits)
            + 2 * _ncr2(l_hits) * _ncr2(u_hits)
        )
        assert c_ab == c_split
        collision_D += c_ab

    sum_block_lb = sum(block_sums.values())
    bonf2_credit = sum_block_lb - collision_D
    if bonf2_credit < 0:
        bonf2_credit = 0
    assert bonf2_credit <= c_overlap

    m3_floor = V_card + bonf2_credit - c_minus - c_plus
    if m3_floor < 0:
        m3_floor = 0
    assert m3_floor <= g_exact

    # Target-divisor diagonal credit check (46-M1c bilateral_target_divisor_diagonal_credit)
    diag_credit = 0
    if is_goldbach:
        for q in tail_lower:
            if partner_shift % q == 0 and q <= isq_u:
                d_start = q * q if q * q >= lo_x else lo_x
                x_d0 = _first_hit_mod_step(d_start, q, 0)
                for x in range(x_d0, hi_x + 1, q):
                    if q * q <= (partner_shift - x) and x in v_index:
                        diag_credit += 1
        assert diag_credit <= c_overlap

    return {
        "case": case_name,
        "z": z,
        "V": V_card,
        "G": g_exact,
        "C_minus": c_minus,
        "C_plus": c_plus,
        "C_plus_exclusive": c_plus_excl,
        "overlap": c_overlap,
        "bonf2_block_sum": sum_block_lb,
        "bonf2_collision_D": collision_D,
        "bonf2_credit": bonf2_credit,
        "m3_floor": m3_floor,
        "positive_blocks": len(block_sums),
        "diag_credit": diag_credit,
        "twin_diag_empty_checks": twin_diag_empty_checks,
    }


def run_task4_partner_bilateral(bank_20M: Sequence[int], meter: m0.OperatorMeter) -> Dict[str, Any]:
    """Run 46-M1c bilateral first-obstruction across Goldbach, Twin Primes, and Polignac."""
    # Goldbach cases
    gb_518400_z127 = _run_partner_first_obstruction_case(
        "goldbach_518400_z127", 128, 518_400 // 2, 518_400, 518_400, True, 127, bank_20M, meter
    )
    assert gb_518400_z127["V"] == 11785 and gb_518400_z127["G"] == 6294
    assert gb_518400_z127["bonf2_collision_D"] == 0  # 518400 < 131^3

    gb_518400_z251 = _run_partner_first_obstruction_case(
        "goldbach_518400_z251", 252, 518_400 // 2, 518_400, 518_400, True, 251, bank_20M, meter
    )
    assert gb_518400_z251["V"] == 8637 and gb_518400_z251["G"] == 6286

    gb_10M_z251 = _run_partner_first_obstruction_case(
        "goldbach_10M_z251", 252, 10_000_000 // 2, 10_000_000, 10_000_000, True, 251, bank_20M, meter
    )
    assert gb_10M_z251["V"] == 89634 and gb_10M_z251["G"] == 38802

    gb_9999870_z251 = _run_partner_first_obstruction_case(
        "goldbach_9999870_z251", 252, 9_999_870 // 2, 9_999_870, 9_999_870, True, 251, bank_20M, meter
    )
    assert gb_9999870_z251["V"] == 179202 and gb_9999870_z251["G"] == 77900
    assert gb_9999870_z251["diag_credit"] == 869  # 257 | 9999870 diagonal credit

    gb_100M_z251 = _run_partner_first_obstruction_case(
        "goldbach_100M_z251", 252, 100_000_000 // 2, 100_000_000, 100_000_000, True, 251, bank_20M, meter
    )
    assert gb_100M_z251["V"] == 889663 and gb_100M_z251["G"] == 291393

    # Twin Primes (`x + 2`) cases + `twin_bilateral_diagonal_empty`
    twin_100k = _run_partner_first_obstruction_case(
        "twin_100k_z17", 18, 100_000, 100_002, 2, False, 17, bank_20M, meter
    )
    twin_500k = _run_partner_first_obstruction_case(
        "twin_500k_z47", 48, 500_000, 500_002, 2, False, 47, bank_20M, meter
    )
    twin_diag_checks = twin_100k["twin_diag_empty_checks"] + twin_500k["twin_diag_empty_checks"]
    assert twin_diag_checks > 0

    # Polignac (`x + 6`) case (`q = 3` excluded on z >= 3 rough carrier)
    polignac_100k = _run_partner_first_obstruction_case(
        "polignac6_100k_z17", 18, 100_000, 100_006, 6, False, 17, bank_20M, meter
    )
    assert polignac_100k["G"] > 0

    m0._tick(meter, "bilateral_first_obstruction_46_m1c", 8, 1)
    return {
        "goldbach": [gb_518400_z127, gb_518400_z251, gb_10M_z251, gb_9999870_z251, gb_100M_z251],
        "twin": [twin_100k, twin_500k],
        "polignac6": [polignac_100k],
        "twin_diagonal_empty_checks_passed": twin_diag_checks,
        "overshoots": 0,
    }


# ---------------------------------------------------------------------------
# Main Runner & Receipt Emitter
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.perf_counter_ns()
    meter = m0.OperatorMeter()

    # Shared `#171` prime source bank up to 2 * 10^7 (needed for `T9-A` macrocap envelope at N=10M)
    bank_20M = m0.generate_primes_up_to(20_000_000, meter=meter)
    idx_100k = m0.pi_bank(100_000, bank_20M, meter=meter)
    bank_100k = bank_20M[:idx_100k]

    res_t1 = run_task1_affine_and_divisible_anchor(meter)
    res_t2 = run_task2_flk_guard03_gram(bank_100k, meter)
    res_t3a = run_task3a_growing_z_deg3_kq(bank_100k, meter)
    res_t3b = run_task3b_uniform_early_stop(bank_20M, meter)
    res_t4 = run_task4_partner_bilateral(bank_20M, meter)

    # Assemble exact 12-field `crosscheck_T9_B` sub-dict (SPEC.md §4)
    a12 = res_t3a["alphas"]["alpha_1_2"]
    scale_10M = res_t3b["scales"][-1]
    assert scale_10M["N"] == 10_000_000

    crosscheck_t9_b = {
        "r50_w12_symbolic_period_digits": res_t1["w12_digits"],
        "r50_w12_expanded_entries_allocated": res_t1["expanded_entries_allocated"],
        "r50_w12_interval_checks_passed": res_t1["interval_checks_passed"],
        "r50_w7_coupled_discrepancy_numerator": res_t1["e10m_w7_Delta"],
        "r50_w_div_N_zero_anchor_checks_passed": res_t1["divisible_zero_anchor_checks_passed"],
        "r50_flk_guard03_gram_block_cancellation_pct_x100": res_t2["gram_block_cancellation_pct_x100"],
        "r50_growing_z_deg3_kq_100k_floor": a12["floor"],
        "r50_growing_z_deg3_kq_100k_evals": a12["evals"],
        "r50_early_stop_10M_floor": scale_10M["floor"],
        "r50_early_stop_10M_tail_phase_tests": scale_10M["tail_phase_tests"],
        "r50_bilateral_100M_z251_exact_G": res_t4["goldbach"][-1]["G"],
        "r50_bilateral_twin_diagonal_empty_checks_passed": res_t4["twin_diagonal_empty_checks_passed"],
    }

    checks = {
        "w12_13_digits_zero_expanded": (
            crosscheck_t9_b["r50_w12_symbolic_period_digits"] == 13
            and crosscheck_t9_b["r50_w12_expanded_entries_allocated"] == 0
        ),
        "w12_interval_checks_positive": crosscheck_t9_b["r50_w12_interval_checks_passed"] > 0,
        "w_div_N_zero_anchor_checks_positive": crosscheck_t9_b["r50_w_div_N_zero_anchor_checks_passed"] > 0,
        "flk_guard03_gram_cancellation_in_range": (
            0 <= crosscheck_t9_b["r50_flk_guard03_gram_block_cancellation_pct_x100"] <= 10_000
        ),
        "growing_z_deg3_all_alphas_sound": all(
            0 < v["floor"] <= res_t3a["exact_PA"] for v in res_t3a["alphas"].values()
        ),
        "early_stop_all_5_scales_sound": all(
            0 < s["floor"] <= s["exact_PA"] for s in res_t3b["scales"]
        ),
        "bilateral_100M_exact_G_positive": crosscheck_t9_b["r50_bilateral_100M_z251_exact_G"] == 291393,
        "bilateral_twin_diagonal_empty_positive": (
            crosscheck_t9_b["r50_bilateral_twin_diagonal_empty_checks_passed"] > 0
        ),
        "bilateral_zero_overshoots": res_t4["overshoots"] == 0,
        "op_count_under_1e8": meter.op_count < 100_000_000,
    }
    all_ok = all(checks.values())

    meter_snap = meter.snapshot()
    results_payload = {
        "schema_id": "R50_T9B_RECEIPT_V1",
        "checks": checks,
        "crosscheck_T9_B": crosscheck_t9_b,
        "task1_affine_w12_and_25m3d": res_t1,
        "task2_flk_guard03_gram": res_t2,
        "task3a_growing_z_deg3_kq": res_t3a,
        "task3b_uniform_early_stop": res_t3b,
        "task4_partner_bilateral": res_t4,
        "uniform_all_N_legendre_closed": False,
        "uniform_all_E_goldbach_closed": False,
    }

    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms_whole, elapsed_ms_frac = divmod(elapsed_ns // 10_000, 100)
    elapsed_ms_str = f"{elapsed_ms_whole}.{elapsed_ms_frac:02d}"

    receipt: Dict[str, Any] = {
        "module": "T9B_low_owner_gram_affine_bilateral",
        "all_checks_ok": all_ok,
        "op_count": meter_snap["op_count"],
        "native_operator_receipts": meter_snap["native_operator_receipts"],
        "elapsed_ms_str": elapsed_ms_str,
        "crosscheck_T9_B": crosscheck_t9_b,
        "results": results_payload,
        "results_sha256": _canonical_sha256(results_payload),
    }

    out_path = LAB_DIR / "r50_t9b_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        json.dumps(
            {
                "module": receipt["module"],
                "all_checks_ok": receipt["all_checks_ok"],
                "op_count": receipt["op_count"],
                "elapsed_ms_str": receipt["elapsed_ms_str"],
                "crosscheck_T9_B": crosscheck_t9_b,
                "results_sha256": receipt["results_sha256"],
                "receipt_path": str(out_path),
            },
            indent=2,
        )
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
