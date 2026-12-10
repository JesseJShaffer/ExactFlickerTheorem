"""Engine 2: Exact Flicker, `#163` Lifted Quotient Shear `R_{pd}`, Stepped Bisection `#039`,
Deterministic Exclusion Discrepancy (`E(n) = L C(n) - D n`, `G_Q`), Direct/Reverse Resonance,
and 4-Channel Dynamic Wave-Flicker Telemetry.

Pulls strictly from Precomputed Space #1. Zero re-sieving, zero floats, zero `math.gcd`.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from ..native.loader import NativeEFTKernels
from ..ref.space_access import EFTSpace, lifted_quotient_shear
from ..ref.spec_contracts import exact_common_divisor, lean_spec
from ..ref.wave_bank_ref import divisor_pulse_intdiv


class FlickerEngine:
    """Native ExactFlicker engine bound to Space #1."""

    def __init__(self, space: EFTSpace, native: Optional[NativeEFTKernels] = None) -> None:
        self.space = space
        self.native = native

    @lean_spec("#016", "PrimePulseGenerator.ExactPulseGenerator.divisorPulse", "Nat -> Nat -> Nat")
    def divisor_pulse(self, q: int, x: int) -> int:
        return divisor_pulse_intdiv(q, x)

    @lean_spec("#166", "ExactSpecies.ValuationShells", "Nat -> Nat -> Nat -> Nat -> Nat -> List Nat")
    def valuation_shell_positions(self, p: int, k: int, r: int, lo: int, hi: int) -> List[int]:
        """Exact `V_{p, k, r}` valuation shell: `{x in [lo, hi] : v_p(x) == k and (x // p^k) % p == r}`."""
        if p < 2 or k < 0 or r <= 0 or r >= p:
            return []
        pk = p**k
        pk1 = pk * p
        target_mod = pk * r
        rem = lo % pk1
        start = lo + ((target_mod - rem) % pk1)
        out: List[int] = []
        x = start
        while x <= hi:
            out.append(x)
            x += pk1
        return out

    @lean_spec("#163", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence.lifted_quotient_remainder_identity", "Sequence Nat -> Nat -> Nat -> Dict")
    def lifted_shear_cancellation_probe(
        self, carrier_xs: Sequence[int], d: int, p: int
    ) -> Dict[str, Any]:
        """Measure `#163` lifted quotient shear `R_{pd} = R_d + d*(Q_d % p)` occupancy spread vs. unlifted."""
        pd = p * d
        lifted_bins: Dict[int, int] = {}
        base_bins: Dict[int, int] = {}
        exact_identities = 0
        for x in carrier_xs:
            q_pd, r_pd = lifted_quotient_shear(x, d, p)
            if q_pd * pd + r_pd == x and r_pd == x % pd:
                exact_identities += 1
            lifted_bins[r_pd] = lifted_bins.get(r_pd, 0) + 1
            r_d = x % d
            base_bins[r_d] = base_bins.get(r_d, 0) + 1

        n_pts = len(carrier_xs)
        # Signed L1 deviation from uniform per-bin expectation
        lifted_var_num = sum((pd * cnt - n_pts) ** 2 for cnt in lifted_bins.values())
        lifted_var_num += (pd - len(lifted_bins)) * (n_pts * n_pts)
        base_var_num = sum((d * cnt - n_pts) ** 2 for cnt in base_bins.values())
        base_var_num += (d - len(base_bins)) * (n_pts * n_pts)
        return {
            "d": d,
            "p": p,
            "pd": pd,
            "carrier_size": n_pts,
            "identities_verified": exact_identities,
            "all_identities_exact": (exact_identities == n_pts),
            "lifted_occupied_bins": len(lifted_bins),
            "base_occupied_bins": len(base_bins),
            "lifted_max_bin": max(lifted_bins.values()) if lifted_bins else 0,
            "base_max_bin": max(base_bins.values()) if base_bins else 0,
            "lifted_l2_defect_num": lifted_var_num,
            "base_l2_defect_num": base_var_num,
        }

    @lean_spec("#039", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence.anchored_prefix_tail_bisection_sum", "Dict")
    def anchored_prefix_tail_bisection(
        self,
        a: int,
        H: int,
        period_A: int,
        t_waves: int,
        r_rem: int,
        periodic_fn: Callable[[int], int],
    ) -> Dict[str, Any]:
        """Verify anchored prefix/tail bisection `C(a, H + t*A + r) == C(a, H) + t*|R| + C(a + H, r)`."""
        c_prefix = sum(periodic_fn(a + i) for i in range(H))
        c_period = sum(periodic_fn(i) for i in range(period_A))
        c_rem = sum(periodic_fn(a + H + i) for i in range(r_rem))
        decomposed = c_prefix + t_waves * c_period + c_rem
        direct = sum(periodic_fn(a + i) for i in range(H + t_waves * period_A + r_rem))
        return {
            "c_prefix": c_prefix,
            "c_period": c_period,
            "c_rem": c_rem,
            "decomposed": decomposed,
            "direct": direct,
            "exact_match": (decomposed == direct),
        }

    @lean_spec("#069", "DeterministicExclusionDiscrepancy_Universal", "Dict")
    def deterministic_exclusion_discrepancy(
        self,
        Q_primes: Sequence[int],
        forbidden_map: Dict[int, Sequence[int]],
        start_s: int,
        length_n: int,
        compute_exact_period_extremes: bool = True,
        max_exact_period: int = 200_000,
    ) -> Dict[str, Any]:
        """Exact Deterministic Exclusion Discrepancy (`E(n) = L*C(n) - D*n`, stagewise recurrence, `U_Q`, `G_Q`)."""
        # Stagewise integer discrepancy tracking
        L = 1
        D = 1
        E_num = 0
        survivors = list(range(start_s, start_s + length_n))
        U_prod = 1
        stage_ledger: List[Dict[str, int]] = []

        for q in Q_primes:
            fset = {r % q for r in forbidden_map[q]}
            f_q = len(fset)
            U_prod *= 1 + f_q
            C_before = len(survivors)
            next_surv = [k for k in survivors if (k % q) not in fset]
            m_q = C_before - len(next_surv)
            J_q = f_q * C_before - q * m_q
            E_next = (q - f_q) * E_num + L * J_q
            L_next = q * L
            D_next = (q - f_q) * D
            # Verify exact identity E_next == L_next * len(next_surv) - D_next * length_n
            direct_E = L_next * len(next_surv) - D_next * length_n
            assert E_next == direct_E, f"Stage discrepancy identity failed at q={q}"
            stage_ledger.append(
                {
                    "q": q,
                    "f_q": f_q,
                    "C_before": C_before,
                    "removed_m_q": m_q,
                    "C_after": len(next_surv),
                    "L": L_next,
                    "D": D_next,
                    "J_q": J_q,
                    "E_num": E_next,
                }
            )
            L = L_next
            D = D_next
            E_num = E_next
            survivors = next_surv

        U_Q = U_prod - 1
        C_final = len(survivors)
        ie_bound_holds = abs(E_num) < L * U_Q if Q_primes else (E_num == 0)
        ie_guarantees_pos = (D * length_n) > (L * U_Q)

        out: Dict[str, Any] = {
            "Q_primes": list(Q_primes),
            "start_s": start_s,
            "length_n": length_n,
            "L_period": L,
            "D_allowed": D,
            "rho": Fraction(D, L),
            "C_exact": C_final,
            "E_int_num": E_num,
            "eps_exact": Fraction(E_num, L),
            "U_Q_ie_bound": U_Q,
            "ie_bound_holds": ie_bound_holds,
            "ie_guarantees_pos": ie_guarantees_pos,
            "ie_min_length_for_pos": (L * U_Q) // D + 1 if D > 0 else 0,
            "stage_ledger": stage_ledger,
        }

        if compute_exact_period_extremes and 1 <= L <= max_exact_period and D > 0:
            allowed_positions: List[int] = []
            for k in range(L):
                ok = True
                for q in Q_primes:
                    if (k % q) in {r % q for r in forbidden_map[q]}:
                        ok = False
                        break
                if ok:
                    allowed_positions.append(k)
            assert len(allowed_positions) == D
            # Exact maximal cyclic admissible gap G_Q
            max_gap = 0
            for idx in range(D - 1):
                g = allowed_positions[idx + 1] - allowed_positions[idx]
                if g > max_gap:
                    max_gap = g
            wrap_gap = L + allowed_positions[0] - allowed_positions[-1]
            if wrap_gap > max_gap:
                max_gap = wrap_gap
            out["G_Q_max_cyclic_gap"] = max_gap

            # Exact fixed-start discrepancy max over partial period r < L
            s0 = start_s % L
            rank_prefix = [0] * (L + 1)
            for idx, pos in enumerate(allowed_positions):
                rank_prefix[pos + 1] = 1
            for t in range(1, L + 1):
                rank_prefix[t] += rank_prefix[t - 1]
            max_abs_E_s0 = 0
            for r in range(L):
                if s0 + r <= L:
                    c_r = rank_prefix[s0 + r] - rank_prefix[s0]
                else:
                    c_r = D - rank_prefix[s0] + rank_prefix[s0 + r - L]
                e_r = abs(L * c_r - D * r)
                if e_r > max_abs_E_s0:
                    max_abs_E_s0 = e_r
            out["D_Q_start_max_E_num"] = max_abs_E_s0
            out["D_Q_start_max_frac"] = Fraction(max_abs_E_s0, L)
        return out

    @lean_spec("#069", "DirectReverseResonanceDuality", "Nat -> Nat -> Sequence Nat -> Dict")
    def direct_reverse_resonance(
        self, support_P: int, mult_X: int, ext_primes_Q: Sequence[int]
    ) -> Dict[str, Any]:
        """Exact direct/reverse external-prime collision & resonance ratio `R_P(X)`."""
        res_ratio = Fraction(1, 1)
        f_map: Dict[int, int] = {}
        for q in ext_primes_Q:
            if q <= support_P:
                raise ValueError(f"external prime q={q} must exceed support_P={support_P}")
            if mult_X % q == 0:
                f_map[q] = 1
                res_ratio *= Fraction(q - 1, q - 2)
            else:
                f_map[q] = 2
        return {
            "support_P": support_P,
            "mult_X": mult_X,
            "f_q_by_prime": f_map,
            "resonance_factor": res_ratio,
        }

    @lean_spec("#043+#067", "DynamicWaveFlicker_4Channel_Telemetry", "Nat -> Nat -> Nat -> Nat -> Dict")
    def dynamic_wave_flicker_4channel(
        self, anchor_A: int, coprime_W_bits: int, j1: int, j2: int
    ) -> Dict[str, Any]:
        """Full 4-channel dynamic Flicker telemetry between Wave `j1` and Wave `j2` on Space #1.

        Measures (1) net drift `T_{j,h}`, (2) full owner-state turnover `Xi_{j,h}`,
        (3) `L^1` owner-count spectrum drift `sum |D_q(j2) - D_q(j1)|`, and
        (4) inherited vs. newly-activated square-frontier split + `q | (j2 - j1)` same-owner return.
        """
        h_shift = abs(j2 - j1)
        base1 = j1 * anchor_A
        base2 = j2 * anchor_A
        if base1 + anchor_A > self.space.limit_N or base2 + anchor_A > self.space.limit_N:
            raise ValueError("Wave segments exceed Space #1 limit")

        fast_metrics = (
            self.native.wave_flicker_transition(anchor_A, coprime_W_bits, j1, j2)
            if self.native is not None
            else None
        )

        # Compute exact owner-count spectrum & verify q | h same-owner return theorem
        spec1: Dict[int, int] = {}
        spec2: Dict[int, int] = {}
        K = 0
        P1 = 0
        P2 = 0
        dep_p = 0
        arr_p = 0
        owner_turn = 0
        same_owner = 0
        same_owner_divides_h_violations = 0
        frontier_j2 = 0
        for u in range(1, anchor_A):
            if (self.space.cardinal(u).coprime_mask_19up & coprime_W_bits) != coprime_W_bits:
                continue
            c1 = self.space.cardinal(base1 + u)
            c2 = self.space.cardinal(base2 + u)
            K += 1
            o1 = 0 if c1.is_prime else c1.y_owner
            o2 = 0 if c2.is_prime else c2.y_owner
            if o1 == 0:
                P1 += 1
            else:
                spec1[o1] = spec1.get(o1, 0) + 1
            if o2 == 0:
                P2 += 1
            else:
                spec2[o2] = spec2.get(o2, 0) + 1
                if base2 <= o2 * o2 < base2 + anchor_A:
                    frontier_j2 += 1
            if o1 == 0 and o2 != 0:
                dep_p += 1
            elif o1 != 0 and o2 == 0:
                arr_p += 1
            if o1 != o2:
                owner_turn += 1
            elif o1 != 0:
                same_owner += 1
                if h_shift > 0 and exact_common_divisor(o1, anchor_A) == 1 and (h_shift % o1 != 0):
                    same_owner_divides_h_violations += 1

        all_owners = set(spec1.keys()) | set(spec2.keys())
        l1_spectrum_drift = sum(abs(spec2.get(q, 0) - spec1.get(q, 0)) for q in all_owners)
        net_drift = P1 - P2  # == D_j2 - D_j1 == dep_p - arr_p

        if fast_metrics is not None:
            assert fast_metrics["K"] == K
            assert fast_metrics["P_j1"] == P1
            assert fast_metrics["P_j2"] == P2
            assert fast_metrics["owner_turnover"] == owner_turn
            assert fast_metrics["same_owner_composites"] == same_owner
            assert fast_metrics["frontier_j2_composites"] == frontier_j2

        return {
            "anchor_A": anchor_A,
            "j1": j1,
            "j2": j2,
            "shift_h": h_shift,
            "K_slots": K,
            "P_j1": P1,
            "P_j2": P2,
            "D_j1": K - P1,
            "D_j2": K - P2,
            "net_drift_T": net_drift,
            "departing_primes": dep_p,
            "arriving_primes": arr_p,
            "owner_state_turnover_Xi": owner_turn,
            "l1_owner_spectrum_drift": l1_spectrum_drift,
            "same_owner_composites": same_owner,
            "same_owner_divides_h_exact": (same_owner_divides_h_violations == 0),
            "frontier_j2_composites": frontier_j2,
            "inherited_j2_composites": (K - P2) - frontier_j2,
            "drift_identity_exact": (net_drift == dep_p - arr_p),
        }
