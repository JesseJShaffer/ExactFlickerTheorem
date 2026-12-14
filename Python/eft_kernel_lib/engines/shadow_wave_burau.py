"""Engine 3: Timing Burau (`#049`), Time-Division Gap Multiplexor (`#052`),
Twin-Flicker T5 Prime-Cofactor Recurrence (`LiftedQuotientGeodesAndT5Recurrence`),
Fibonacci Exact-Species Timing, Newton's Shadow Clock, & 6-Branch Mirrored FAPA Gram (`#166/#167`).

Pulls strictly from Precomputed Space #1. Zero re-sieving, zero floats, zero `math.gcd`.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

from ..native.loader import NativeEFTKernels
from ..ref.space_access import EFTSpace
from ..ref.spec_contracts import lean_spec, mod_inv_prime


class ShadowWaveBurauEngine:
    """Timing Burau, TDM Gap Multiplexor, Twin-Flicker T5, and Mirrored FAPA Gram engine."""

    def __init__(self, space: EFTSpace, native: Optional[NativeEFTKernels] = None) -> None:
        self.space = space
        self.native = native

    @lean_spec("#049", "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation", "Nat -> Nat -> Dict")
    def burau_gap_energy_window(self, lo: int, hi: int) -> Dict[str, Any]:
        """Exact prime gaps, open interior gaps `G_i = d_i - 1`, and Burau quadratic gap energy `sum d_i^2`."""
        primes = self.space.primes_in_range(lo, hi)
        if len(primes) < 2:
            return {
                "lo": lo,
                "hi": hi,
                "prime_count": len(primes),
                "gap_count": 0,
                "max_gap": 0,
                "sum_gaps": 0,
                "burau_energy_sum_sq": 0,
                "twin_count": 0,
                "telescope_exact": True,
            }
        gaps = [primes[i + 1] - primes[i] for i in range(len(primes) - 1)]
        open_gaps = [d - 1 for d in gaps]
        sum_gaps = sum(gaps)
        energy = sum(d * d for d in gaps)
        max_gap = max(gaps)
        max_idx = gaps.index(max_gap)
        twin_cnt = sum(1 for d in gaps if d == 2)
        # G'(1) = sum d_i, G''(1) = sum d_i*(d_i - 1) => G''(1) + G'(1) == sum d_i^2
        g_prime_1 = sum_gaps
        g_double_prime_1 = sum(d * (d - 1) for d in gaps)
        return {
            "lo": lo,
            "hi": hi,
            "first_prime": primes[0],
            "last_prime": primes[-1],
            "prime_count": len(primes),
            "gap_count": len(gaps),
            "max_gap": max_gap,
            "max_gap_start_p": primes[max_idx],
            "sum_gaps": sum_gaps,
            "open_gap_telescope": sum(g + 1 for g in open_gaps),
            "telescope_exact": (sum_gaps == primes[-1] - primes[0]),
            "burau_energy_sum_sq": energy,
            "generating_identity_exact": (g_double_prime_1 + g_prime_1 == energy),
            "max_gap_sq_le_energy": (max_gap * max_gap <= energy),
            "twin_count": twin_cnt,
        }

    @lean_spec("#049", "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation.crossingDrop", "Int -> Int -> Int -> Int -> Dict")
    def burau_crossing_energy_drop(self, s1: int, s3: int, s2: int, s4: int) -> Dict[str, Any]:
        """Verify exact Burau crossing energy drop `E_before - E_after == 2 * delta * (s4 - s1) > 0` for `s1 < s3 < s2 < s4`."""
        if not (s1 < s3 < s2 < s4):
            raise ValueError("Crossing requires s1 < s3 < s2 < s4")
        # Before uncrossing: intervals (s1, s2) and (s3, s4) -> lengths d_a = s2 - s1, d_b = s4 - s3
        # After uncrossing: intervals (s1, s3) and (s2, s4) -> lengths d_a' = s3 - s1, d_b' = s4 - s2
        delta = s2 - s3
        e_before = (s2 - s1) ** 2 + (s4 - s3) ** 2
        e_after = (s3 - s1) ** 2 + (s4 - s2) ** 2
        formula_drop = 2 * delta * (s4 - s1)
        return {
            "delta": delta,
            "e_before": e_before,
            "e_after": e_after,
            "actual_drop": e_before - e_after,
            "formula_drop": formula_drop,
            "exact_match": (e_before - e_after == formula_drop and formula_drop > 0),
        }

    @lean_spec("#052", "FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor", "Nat -> Nat -> Dict")
    def tdm_odd_slot_phases(self, p: int, E: int) -> Dict[str, Any]:
        """Forward/reflected odd-slot timing `c_p^+`, `c_p^-(E)`, stepping law `E -> E + 2`, & cyclic steps."""
        if p < 3 or (p & 1) == 0:
            raise ValueError("p must be an odd prime >= 3")
        half_p = (p - 1) // 2
        inv2 = (p + 1) // 2
        c_plus = half_p
        c_minus_E = 1 + (half_p + inv2 * E - 1) % p
        c_minus_E2 = 1 + (half_p + inv2 * (E + 2) - 1) % p
        step_law_val = 1 + (c_minus_E % p)
        d_p = (c_minus_E - c_plus) % p
        steps = (p,) if d_p == 0 else (d_p, p - d_p)
        return {
            "p": p,
            "E": E,
            "c_plus": c_plus,
            "c_minus_E": c_minus_E,
            "c_minus_E_plus_2": c_minus_E2,
            "stepping_law_exact": (c_minus_E2 == step_law_val),
            "d_p": d_p,
            "coincident_iff_p_dvd_E": ((d_p == 0) == (E % p == 0)),
            "cyclic_slot_steps": steps,
            "physical_x_steps": tuple(2 * s for s in steps),
        }

    @lean_spec("#052", "WeightedCyclicShearOperator_Tm_z", "Nat -> Nat -> Nat -> (Nat, Nat)")
    def weighted_cyclic_shear_step(self, m: int, r: int, h: int) -> Tuple[int, int]:
        """Exact weighted cyclic Shear `T_m(z)^h e_r = z^{floor((r+h)/m)} e_{(r+h) mod m}`."""
        z_exp, r_new = divmod(r + h, m)
        return (z_exp, r_new)

    @lean_spec("#052", "ClippedChannelCapacity", "Int -> Int -> Int -> Int")
    def clipped_channel_capacity(self, first_strike: int, end_b: int, period_P: int) -> int:
        """Exact clipped channel capacity `Cap(f, b; P) = 0 if b < f else 1 + floor((b - f)/P)`."""
        if period_P <= 0:
            raise ValueError("period_P must be positive")
        if end_b < first_strike:
            return 0
        return 1 + (end_b - first_strike) // period_P

    @lean_spec("#052", "StrikeCoalescenceBound", "Sequence Int -> Dict")
    def strike_coalescence(self, consecutive_open_gaps: Sequence[int]) -> Dict[str, Any]:
        """Removing `c = len - 1` consecutive interior survivors yields `G_merged = sum(G_i) + c <= (c+1)*G_0 + c`."""
        if not consecutive_open_gaps:
            return {"c_removed": 0, "G_merged": 0, "G_0_max": 0, "upper_bound": 0, "bound_holds": True}
        c_rem = len(consecutive_open_gaps) - 1
        g_merged = sum(consecutive_open_gaps) + c_rem
        g0 = max(consecutive_open_gaps)
        ub = (c_rem + 1) * g0 + c_rem
        return {
            "c_removed": c_rem,
            "G_merged": g_merged,
            "G_0_max": g0,
            "upper_bound": ub,
            "bound_holds": (g_merged <= ub),
        }

    @lean_spec("#163", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence.t5Discrepancy", "Dict")
    def twin_flicker_t5_cofactor_chain(
        self,
        q_stage: int,
        cofactor_primes: Sequence[int],
        orientation: str = "left",
        earlier_primes: Optional[Sequence[int]] = None,
    ) -> Dict[str, Any]:
        """Exact Twin-Flicker T5 signed cofactor recurrence (`J_ell`, `E_k`, zero-mean phase balance `sum J_r = 0`).

        - `orientation == "left"`: pair `(q*p - 2, q*p)`, forbidden `p ≡ 2 * q^{-1} (mod ell)`.
        - `orientation == "right"`: pair `(q*p, q*p + 2)`, forbidden `p ≡ -2 * q^{-1} (mod ell)`.
        """
        if orientation not in ("left", "right"):
            raise ValueError("orientation must be 'left' or 'right'")
        if earlier_primes is None:
            earlier_primes = [ell for ell in self.space.primes_in_range(5, q_stage - 1)]

        cur_cohort = list(cofactor_primes)
        C_0 = len(cur_cohort)
        A_k = 1
        B_k = 1
        E_k = 0
        stages: List[Dict[str, Any]] = []
        all_zero_mean = True
        all_recurrences_exact = True

        for ell in earlier_primes:
            if ell < 5 or ell >= q_stage:
                continue
            inv_q = mod_inv_prime(q_stage, ell)
            r_forb = (2 * inv_q) % ell if orientation == "left" else (-2 * inv_q) % ell
            C_minus = len(cur_cohort)
            # Full nonzero phase histogram for zero-mean balance & phase energy
            m_by_r = [0] * ell
            for p in cur_cohort:
                m_by_r[p % ell] += 1
            M_ell = m_by_r[r_forb]
            next_cohort = [p for p in cur_cohort if (p % ell) != r_forb]
            C_plus = len(next_cohort)
            assert C_plus == C_minus - M_ell

            # Local signed discrepancy J_ell = C_- - (ell - 1) * M_ell
            m_units = ell - 1
            J_ell = C_minus - m_units * M_ell
            # Zero-mean phase balance across all nonzero residues r in 1..ell-1
            J_all = [C_minus - m_units * m_by_r[r] for r in range(1, ell)]
            phase_sum = sum(J_all)
            phase_energy = sum(j_val * j_val for j_val in J_all)
            if phase_sum != 0:
                all_zero_mean = False

            # Cumulative recurrence: E_new = (ell - 2)*E_old + B_old * J_ell
            E_new = (ell - 2) * E_k + B_k * J_ell
            A_new = (ell - 2) * A_k
            B_new = m_units * B_k
            direct_E = B_new * C_plus - A_new * C_0
            if E_new != direct_E:
                all_recurrences_exact = False

            stages.append(
                {
                    "ell": ell,
                    "r_forbidden": r_forb,
                    "C_minus": C_minus,
                    "M_ell": M_ell,
                    "C_plus": C_plus,
                    "J_ell": J_ell,
                    "phase_sum_zero": (phase_sum == 0),
                    "phase_energy_sum_sq": phase_energy,
                    "A_k": A_new,
                    "B_k": B_new,
                    "E_k": E_new,
                }
            )
            A_k, B_k, E_k = A_new, B_new, E_new
            cur_cohort = next_cohort

        return {
            "q_stage": q_stage,
            "orientation": orientation,
            "C_0": C_0,
            "C_final": len(cur_cohort),
            "surviving_cofactors": cur_cohort,
            "A_final": A_k,
            "B_final": B_k,
            "E_final": E_k,
            "D_final_frac": Fraction(A_k, B_k),
            "all_zero_mean_balance": all_zero_mean,
            "all_recurrences_exact": all_recurrences_exact,
            "stages": stages,
        }

    @lean_spec("#167", "LimitsAndBounds.MirroredFAPAGram", "Sequence Nat -> Nat -> Dict")
    def mirrored_fapa_gram_6branch(self, primes_P: Sequence[int], E: int) -> Dict[str, Any]:
        """Exact integer 6-branch Mirrored FAPA Valuation Gram matrix & quadratic form over odd primes `P`."""
        # 6 branches: (±1 mod 6) × {lower, upper, resonant} on odd-slot carrier [3, E-3]
        M = E // 2
        n = len(primes_P)
        # Branch occupancy vectors per prime p in P: (lo_r1, lo_r5, hi_r1, hi_r5, dual_sync, open_clear)
        vecs: List[Tuple[int, int, int, int, int, int]] = []
        for p in primes_P:
            if p < 5:
                vecs.append((0, 0, 0, 0, 0, 0))
                continue
            sync = 1 if (E % p == 0) else 0
            b = [0, 0, 0, 0, 0, 0]
            # Exact counts on odd lower s in [3, M]
            # Use O(M/p) direct arithmetic progression walk (zero re-sieving!)
            s = p if (p & 1) == 1 else 2 * p
            while s <= M:
                if s >= 3:
                    if s % 6 == 1:
                        b[0] += 1
                    elif s % 6 == 5:
                        b[1] += 1
                    if (E - s) % p == 0:
                        b[4] += 1
                s += 2 * p
            # Upper hits: E - s divisible by p => s ≡ E (mod p), s odd in [3, M]
            r_u = E % p
            s_u = r_u if (r_u & 1) == 1 else (r_u + p)
            if s_u < 3:
                s_u += 2 * p * ((3 - s_u + 2 * p - 1) // (2 * p))
            while s_u <= M:
                u = E - s_u
                if u % 6 == 1:
                    b[2] += 1
                elif u % 6 == 5:
                    b[3] += 1
                s_u += 2 * p
            b[5] = (M - 1) // 2 - (b[0] + b[1] + b[2] + b[3] - b[4])
            _ = sync
            vecs.append(tuple(b))  # type: ignore[arg-type]

        gram = [
            [sum(vecs[i][c] * vecs[j][c] for c in range(6)) for j in range(n)]
            for i in range(n)
        ]
        trace = sum(gram[i][i] for i in range(n))
        diag_positive = all(gram[i][i] >= 0 for i in range(n))
        return {
            "E": E,
            "primes": list(primes_P),
            "branch_vectors": vecs,
            "gram_matrix": gram,
            "gram_trace": trace,
            "diag_nonneg": diag_positive,
        }

    @lean_spec("#052", "FibonacciExactSpecies_ValuationAndGapRecurrence", "Nat -> Dict")
    def fibonacci_valuation_and_gap_audit(self, k_max: int = 12) -> Dict[str, Any]:
        """Verify `v_2(F_{6k}) = 3 + v_2(k)` and exact recurrence `a_{j+2} = 322*a_{j+1} - a_j` for `a_j = F_{6 + 12j}`."""
        n_max = 6 * max(k_max, 2 * 6 + 1)
        fib = [0, 1]
        for _ in range(2, n_max + 2):
            fib.append(fib[-1] + fib[-2])

        def v2(val: int) -> int:
            c = 0
            while val > 0 and (val & 1) == 0:
                val >>= 1
                c += 1
            return c

        val_ok = True
        for k in range(1, k_max + 1):
            if v2(fib[6 * k]) != 3 + v2(k):
                val_ok = False
                break

        a_seq = [fib[6 + 12 * j] for j in range(min(6, (n_max - 6) // 12 + 1))]
        rec_ok = all(
            a_seq[j + 2] == 322 * a_seq[j + 1] - a_seq[j] for j in range(len(a_seq) - 2)
        )
        g_seq = [a_seq[j + 1] - a_seq[j] - 1 for j in range(len(a_seq) - 1)]
        gap_rec_ok = all(
            g_seq[j + 2] == 322 * g_seq[j + 1] - g_seq[j] + 320 for j in range(len(g_seq) - 2)
        )
        return {
            "k_max": k_max,
            "v2_F6k_law_exact": val_ok,
            "a_seq_recurrence_322_exact": rec_ok,
            "gap_seq_recurrence_322_320_exact": gap_rec_ok,
        }
