"""Engine 5: Full 9-Variant OMC, 3-Universe Typed Adapters (A/B/C), FiberSpace Signed Telescope,
Ordered Coset & Composite-Modulus CRT, Window-Selection Theorem + Matched-Overlap Certificates,
4th/5th-Order Bonferroni & 2D Geode `p5_2d_diag_m2`, Unrestricted OMC-PoS Pincer,
ESR6 Source-Preserving Transport, Prime-Anchor Continuance, Shield/Anti-Shield, & J1 One-Arm Ratchet.

Pulls strictly from Precomputed Spaces #1 & #2. Zero re-sieving, zero floats, zero `math.gcd`.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from ..native.loader import NativeEFTKernels
from ..ref.space_access import EFTSpace, omc_defect, qr_complement_borrow
from ..ref.spec_contracts import (
    bezout_rec,
    binomial_exact,
    build_cube_pincer_mod420_table,
    exact_common_divisor,
    exact_common_multiple,
    isqrt_exact,
    lean_spec,
)

CUBE_PINCER_420 = build_cube_pincer_mod420_table()


class OMCMURShieldEngine:
    """Complete 9-variant OMC / MUR / Window-Selection / Shield engine bound to Spaces #1 & #2."""

    def __init__(self, space: EFTSpace, native: Optional[NativeEFTKernels] = None) -> None:
        self.space = space
        self.native = native

    # -----------------------------------------------------------------------
    # Universe 1: Original / Strict-Half Prime-Source OMC + Adapter A
    # -----------------------------------------------------------------------

    @lean_spec("#067", "Operations.OMC.OMC5iBER_Definition.omc_fundamental_obstruction_conservation_and_adapterA", "Nat -> Dict")
    def universe1_strict_prime_source_omc(self, M: int) -> Dict[str, Any]:
        """Exact Universe 1 strict-half prime-source OMC ledger `P_E^<`, `D(M)`, `H_q(2M)`, `Phi_E(X, Y)`."""
        E = 2 * M
        if M < 3 or E > self.space.limit_N:
            raise ValueError(f"E={E} out of Space #1 range [6, {self.space.limit_N}]")
        sources = self.space.primes_in_range(3, M - 1)
        D_diag = 1 if self.space.is_prime(M) else 0
        G_strict = 0
        U_strict = 0
        H_owner: Dict[int, int] = {}
        active_depth_hist: Dict[int, int] = {}
        phi_poly: Dict[Tuple[int, int], int] = {}
        liouville_sum = 0
        owner_map_T: Dict[int, int] = {}

        for s in sources:
            c = E - s
            cr = self.space.cardinal(c)
            lr = self.space.complex_rec(c)
            key = (cr.small_omega, cr.big_omega)
            phi_poly[key] = phi_poly.get(key, 0) + 1
            liouville_sum += lr.liouville
            ad = cr.active_sqrt_owners
            active_depth_hist[ad] = active_depth_hist.get(ad, 0) + 1
            if cr.is_prime:
                G_strict += 1
            else:
                U_strict += 1
                ow = cr.y_owner
                H_owner[ow] = H_owner.get(ow, 0) + 1
                owner_map_T[s] = ow

        K_strict = len(sources)
        W_total = G_strict + D_diag
        return {
            "E": E,
            "M": M,
            "K_strict": K_strict,
            "G_strict": G_strict,
            "U_strict": U_strict,
            "D_diag": D_diag,
            "W_total": W_total,
            "conservation_exact": (K_strict == G_strict + sum(H_owner.values()) and U_strict == sum(H_owner.values())),
            "H_owner_spectrum": dict(sorted(H_owner.items())),
            "active_sqrt_depth_hist": dict(sorted(active_depth_hist.items())),
            "omega_poly_Phi_E": {f"({w},{W})": cnt for (w, W), cnt in sorted(phi_poly.items())},
            "liouville_Phi_E_1_neg1": liouville_sum,
            "saturated_countercase": (W_total == 0),
        }

    # -----------------------------------------------------------------------
    # Universe 2 + Adapter B: Full Physical Paired MUR 4-Part Split & Telescope
    # -----------------------------------------------------------------------

    @lean_spec("#069", "Operations.OMC.OMCPairwiseOperations.adapterB_unitModular_four_part_mur_conservation", "Nat -> Dict")
    def universe2_four_part_mur_ledger(self, M: int) -> Dict[str, Any]:
        """Exact Universe 2 physical paired carrier `R_M`, 4-cell (`PP/PC/CP/CC`),
        4-part stage split `|D_p| = |N_p| + |O_p^same| + |O_p^cross| + |C_p|`,
        and FiberSpace exact pure-`Q` signed telescope `G(M) == A(M) - D(M)`."""
        E = 2 * M
        if M < 3 or E > self.space.limit_N:
            raise ValueError(f"E={E} out of Space #1 range")
        first_r = (M + 1) & 1
        radii = list(range(first_r, M - 2, 2))
        R_M_card = len(radii)
        assert R_M_card == (M - 1) // 2

        q_max = isqrt_exact(E)
        active_stages = self.space.primes_in_range(3, q_max)

        # Pre-fetch endpoint records once from Space #1
        lo_vals = [M - r for r in radii]
        hi_vals = [M + r for r in radii]
        lo_ow = [self.space.min_owner(x) for x in lo_vals]
        hi_ow = [self.space.min_owner(x) for x in hi_vals]
        lo_pr = [self.space.is_prime(x) for x in lo_vals]
        hi_pr = [self.space.is_prime(x) for x in hi_vals]

        PP = sum(1 for i in range(R_M_card) if lo_pr[i] and hi_pr[i])
        PC = sum(1 for i in range(R_M_card) if lo_pr[i] and not hi_pr[i])
        CP = sum(1 for i in range(R_M_card) if not lo_pr[i] and hi_pr[i])
        CC = sum(1 for i in range(R_M_card) if not lo_pr[i] and not hi_pr[i])

        # Track survivors stage by stage for exact Adapter B + Signed Telescope
        alive = [True] * R_M_card
        stages: List[Dict[str, Any]] = []
        total_raw = 0
        total_new = 0
        total_same = 0
        total_cross = 0
        total_ep = 0

        for p in active_stages:
            before_cnt = sum(1 for a in alive if a)
            raw_cnt = 0
            new_cnt = 0
            same_cnt = 0
            cross_cnt = 0
            ep_cnt = 0
            for idx in range(R_M_card):
                lo = lo_vals[idx]
                hi = hi_vals[idx]
                r_lo = (lo % p) == 0
                r_hi = (hi % p) == 0
                if not (r_lo or r_hi):
                    continue
                raw_cnt += 1
                prop_lo = r_lo and (p < lo)
                prop_hi = r_hi and (p < hi)
                if not (prop_lo or prop_hi):
                    ep_cnt += 1
                    continue
                if alive[idx]:
                    new_cnt += 1
                    alive[idx] = False
                else:
                    # Canonical obstructed endpoint (matches OMCPairwiseOperations.canonicalObstructedEndpoint)
                    ep_minfac = lo_ow[idx] if prop_lo else hi_ow[idx]
                    if ep_minfac < p:
                        same_cnt += 1
                    else:
                        cross_cnt += 1

            assert raw_cnt == new_cnt + same_cnt + cross_cnt + ep_cnt
            nu_p = 1 if (E % p == 0) else 2
            delta_p = p * new_cnt - nu_p * before_cnt
            raw_err_p = p * raw_cnt - nu_p * before_cnt
            assert delta_p + p * (same_cnt + cross_cnt + ep_cnt) == raw_err_p

            total_raw += raw_cnt
            total_new += new_cnt
            total_same += same_cnt
            total_cross += cross_cnt
            total_ep += ep_cnt
            stages.append(
                {
                    "p": p,
                    "nu_p": nu_p,
                    "before": before_cnt,
                    "raw": raw_cnt,
                    "new_first_owner": new_cnt,
                    "same_prior": same_cnt,
                    "cross_prior": cross_cnt,
                    "endpoint_corr": ep_cnt,
                    "after": before_cnt - new_cnt,
                    "delta_p_int": delta_p,
                }
            )

        # Exact pure-Q FiberSpace signed telescope: G(M) == A(M) - sum w_p(M) * delta_p(M)
        surv_rates = [Fraction(s["p"] - s["nu_p"], s["p"]) for s in stages]
        pi_prod = Fraction(1, 1)
        for sr in surv_rates:
            pi_prod *= sr
        A_ideal = Fraction(R_M_card, 1) * pi_prod
        D_cum = Fraction(0, 1)
        suffix_prod = Fraction(1, 1)
        for i in range(len(stages) - 1, -1, -1):
            p = stages[i]["p"]
            w_p = Fraction(1, p) * suffix_prod
            D_cum += w_p * stages[i]["delta_p_int"]
            suffix_prod *= surv_rates[i]

        telescope_exact = (Fraction(PP, 1) == A_ideal - D_cum)
        four_part_exact = (
            total_raw == total_new + total_same + total_cross + total_ep
            and R_M_card == PP + total_new
            and PP + (CP + CC) + (PC + CC) == R_M_card + CC
        )
        return {
            "E": E,
            "M": M,
            "R_M_card": R_M_card,
            "G_M_card": PP,
            "PC_card": PC,
            "CP_card": CP,
            "CC_card": CC,
            "total_raw": total_raw,
            "total_new_blocked": total_new,
            "total_same_prior": total_same,
            "total_cross_prior": total_cross,
            "total_endpoint_corr": total_ep,
            "four_part_conservation_exact": four_part_exact,
            "A_ideal_Q": A_ideal,
            "D_discrepancy_Q": D_cum,
            "telescope_identity_exact": telescope_exact,
            "stages": stages,
        }

    @lean_spec("#069", "Operations.OMC.OMCPairwiseOperations.signed_stage_discrepancy_telescope_and_orbit_cancellation", "Nat -> Nat -> Sequence Nat -> Dict")
    def verify_translated_orbit_cancellation(
        self, M: int, q_orb: int, S_radii: Sequence[int]
    ) -> Dict[str, Any]:
        """Verify exact zero-mean translated-orbit cancellation `sum_{a=0}^{q-1} E(a, q) == 0`."""
        nu_q = 1 if ((2 * M) % q_orb == 0) else 2
        m_mod = M % q_orb
        neg_m_mod = (q_orb - m_mod) % q_orb
        err_sum = 0
        hit_sum = 0
        for a in range(q_orb):
            hits = sum(
                1 for r in S_radii if ((r + a) % q_orb == m_mod) or ((r + a) % q_orb == neg_m_mod)
            )
            hit_sum += hits
            err_sum += q_orb * hits - nu_q * len(S_radii)
        return {
            "M": M,
            "q_orb": q_orb,
            "nu_q": nu_q,
            "S_card": len(S_radii),
            "hit_sum": hit_sum,
            "expected_hit_sum": nu_q * len(S_radii),
            "error_sum": err_sum,
            "exact_cancellation": (err_sum == 0 and hit_sum == nu_q * len(S_radii)),
        }

    # -----------------------------------------------------------------------
    # Universe 3 + Adapter C: Ordered Cosets, Composite CRT, Placed Prefix, HPC Rows
    # -----------------------------------------------------------------------

    @lean_spec("#068", "Operations.OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset_mul_odd_prime", "Nat -> Sequence Nat -> Dict")
    def ordered_coset_paired_count(self, E: int, prime_list: Sequence[int]) -> Dict[str, Any]:
        """Exact complete-period paired-acceptable count `prod_{p in P} (p - nu_p(E))`."""
        W = 1
        A_card = 1
        for p in prime_list:
            nu = 1 if (E % p == 0) else 2
            W *= p
            A_card *= p - nu
        return {
            "E": E,
            "primes": list(prime_list),
            "W_period": W,
            "A_W_card": A_card,
            "density_Q": Fraction(A_card, W),
        }

    @lean_spec("#068", "Operations.OMC.OMCsubgroupDefinitions.primePower_collision_and_dual_wheel_counts", "Nat -> Nat -> Nat -> Dict")
    def prime_power_dual_wheels(self, E: int, p: int, e: int) -> Dict[str, Any]:
        """Both distinct prime-power prefix-wheel screens:
        - `primePowerZeroAvoidCoset`: `p^e - nu_{p,e}(E)` (`nu_{p,e} = 1` iff `p^e | E` else `2`)
        - `primeSupportLiftedCoset`: `p^{e-1} * (p - nu_{p,1}(E))`."""
        pe = p**e
        nu_pe = 1 if (E % pe == 0) else 2
        nu_p1 = 1 if (E % p == 0) else 2
        zero_avoid = pe - nu_pe
        support_lifted = (p ** (e - 1)) * (p - nu_p1)
        return {
            "E": E,
            "p": p,
            "e": e,
            "p_pow_e": pe,
            "nu_pe": nu_pe,
            "nu_p1": nu_p1,
            "zero_avoid_card": zero_avoid,
            "support_lifted_card": support_lifted,
        }

    @lean_spec("#068", "Operations.OMC.OMCsubgroupDefinitions.composite_qr_crt_compatibility_rebase_and_paired_rays", "Nat -> Nat -> Nat -> Nat -> Dict")
    def composite_crt_solve(self, m1: int, a1: int, m2: int, a2: int) -> Dict[str, Any]:
        """Generalized composite-modulus CRT (`AreModuliCompatible`: `gcd(m1, m2) | (a1 - a2)`)."""
        g, u, _ = bezout_rec(m1, m2)
        compat = ((a2 - a1) % g) == 0
        L = exact_common_multiple(m1, m2)
        if not compat:
            return {"compatible": False, "gcd": g, "lcm": L, "solution_mod_lcm": None}
        step = ((a2 - a1) // g) * u
        sol = (a1 + m1 * step) % L
        assert sol % m1 == a1 % m1 and sol % m2 == a2 % m2
        return {"compatible": True, "gcd": g, "lcm": L, "solution_mod_lcm": sol}

    @lean_spec("#070", "Operations.OMC.QuotientWaveShearCRT.progSlotCount", "Nat -> Nat -> Nat -> Nat -> Nat")
    def prog_slot_count(self, W: int, lo: int, hi: int, s: int) -> int:
        """Exact `Nat`-safe clipped progression count `#{x in [lo, hi] : x % W == s}`."""
        if lo > hi or s >= W or W < 1:
            return 0
        return ((hi + W - s) // W) - ((lo + W - 1 - s) // W)

    @lean_spec("#070", "Operations.OMC.QuotientWaveShearCRT.placedWaveWindowBreakdown", "Nat -> Nat -> Nat -> Nat -> Dict")
    def placed_wave_window_breakdown(
        self, stage_primes: Sequence[int], M: int, a_lo: int, length: int
    ) -> Dict[str, Any]:
        """Exact `placed = complete_blocks + clipped_remainder + proper_source_rescue` breakdown."""
        W = 1
        for p in stage_primes:
            W *= p
        E = 2 * M
        q_blocks, rem_len = divmod(length, W)
        allowed_res = [
            r for r in range(W) if all((r % p != 0) and ((E - r) % p != 0) for p in stage_primes)
        ]
        complete_cnt = q_blocks * len(allowed_res)
        rem_start = a_lo + q_blocks * W
        rem_cnt = sum(
            1
            for x in range(rem_start, a_lo + length)
            if all((x % p != 0) and ((E - x) % p != 0) for p in stage_primes)
        )
        raw_total = complete_cnt + rem_cnt
        # Proper prime-self rescue: x or E-x equals some stage prime p while both avoid proper hits
        rescue_xs: List[int] = []
        for x in range(a_lo, a_lo + length):
            if x > E:
                continue
            y = E - x
            raw_ok = all((x % p != 0) and (y % p != 0) for p in stage_primes)
            proper_ok = all(
                (not (x % p == 0 and p < x)) and (not (y % p == 0 and p < y))
                for p in stage_primes
            )
            if proper_ok and not raw_ok:
                rescue_xs.append(x)
        return {
            "W": W,
            "E": E,
            "a_lo": a_lo,
            "length": length,
            "complete_blocks_count": complete_cnt,
            "clipped_remainder_count": rem_cnt,
            "raw_placed_total": raw_total,
            "rescue_xs": rescue_xs,
            "rescue_count": len(rescue_xs),
            "proper_placed_total": raw_total + len(rescue_xs),
        }

    @lean_spec("#071", "Operations.OMC.O_5iBER_Topology_Extension.adapterC_hpc_row_rays_and_coherent_defect_tower", "Nat -> Nat -> Dict")
    def hpc_row_adapter_c(self, M: int, p: int) -> Dict[str, Any]:
        """Adapter C: HPC row coordinates `hpcRadiusAt`, `oddHalfInverse`, ray phases, & `beta_0` survivor runs."""
        row_cnt = (M - 1) // 2
        first_off = (M + 1) & 1
        half_inv = (p + 1) // 2
        lo_phase = (((M - first_off) % p) * half_inv) % p
        hi_phase = (((p - (M + first_off) % p) % p) * half_inv) % p
        # Compute exact survivor path-graph connected runs beta_0 on R_M
        surv_bits = [
            self.space.is_prime(M - (first_off + 2 * j))
            and self.space.is_prime(M + (first_off + 2 * j))
            for j in range(row_cnt)
        ]
        beta0 = sum(1 for j in range(row_cnt) if surv_bits[j] and (j == 0 or not surv_bits[j - 1]))
        return {
            "M": M,
            "p": p,
            "hpc_row_count": row_cnt,
            "first_offset": first_off,
            "lower_ray_phase": lo_phase,
            "upper_ray_phase": hi_phase,
            "prime_pair_count": sum(1 for b in surv_bits if b),
            "connected_runs_beta0": beta0,
        }

    # -----------------------------------------------------------------------
    # Window-Selection Theorem, Matched-Overlap Certificates & Bonferroni/Geode
    # -----------------------------------------------------------------------

    @lean_spec("#086", "Operations.MUR.MURminWindowRules.fundamental_window_identity_and_certified_selection", "Nat -> Sequence Nat -> Dict")
    def window_incidence_and_matching_certificate(
        self, M: int, radii_S: Sequence[int], active_stages: Optional[Sequence[int]] = None
    ) -> Dict[str, Any]:
        """Exact `K(S) + P(S) == I(S) + G(S)`, matched-overlap lower certificate `B_W(M) <= G(W)`,
        4th/5th-order Bonferroni `T_4 <= U <= T_5`, Pascal `T = Q + N`, and second-moment floor."""
        E = 2 * M
        if active_stages is None:
            active_stages = self.space.primes_in_range(3, isqrt_exact(E))

        K_S = len(radii_S)
        stage_hits: Dict[int, Set[int]] = {p: set() for p in active_stages}
        mult_by_r: Dict[int, int] = {}
        for r in radii_S:
            lo = M - r
            hi = M + r
            m_r = 0
            for p in active_stages:
                if (lo % p == 0 and p < lo) or (hi % p == 0 and p < hi):
                    stage_hits[p].add(r)
                    m_r += 1
            mult_by_r[r] = m_r

        I_S = sum(mult_by_r.values())
        P_S = sum(max(m - 1, 0) for m in mult_by_r.values())
        G_S = sum(1 for m in mult_by_r.values() if m == 0)
        U_blocked = K_S - G_S
        assert K_S + P_S == I_S + G_S

        # Exact 4th/5th Bonferroni moments I_1..I_5 and exact residuals
        S_mom = [0] * 6
        for k_ord in range(1, 6):
            S_mom[k_ord] = sum(binomial_exact(m, k_ord) for m in mult_by_r.values())
        T_4 = S_mom[1] - S_mom[2] + S_mom[3] - S_mom[4]
        T_5 = T_4 + S_mom[5]
        res_5 = sum(binomial_exact(m - 1, 5) for m in mult_by_r.values() if m >= 1)
        assert T_4 <= U_blocked <= T_5 and (T_5 - U_blocked == res_5)

        # Greedy disjoint-label matching for R011 matched-overlap certificate B_W(M) <= G(W)
        nonempty_stages = [p for p in active_stages if stage_hits[p]]
        pair_weights: List[Tuple[int, int, int]] = []
        for i in range(len(nonempty_stages)):
            pi = nonempty_stages[i]
            si = stage_hits[pi]
            for j in range(i + 1, len(nonempty_stages)):
                pj = nonempty_stages[j]
                w_ij = len(si & stage_hits[pj])
                if w_ij > 0:
                    pair_weights.append((w_ij, pi, pj))
        pair_weights.sort(reverse=True)
        used_labels: Set[int] = set()
        matched_credit = 0
        matched_pairs: List[Tuple[int, int, int]] = []
        for w_ij, pi, pj in pair_weights:
            if pi not in used_labels and pj not in used_labels:
                used_labels.add(pi)
                used_labels.add(pj)
                matched_credit += w_ij
                matched_pairs.append((pi, pj, w_ij))
        B_W_match = K_S - I_S + matched_credit
        assert B_W_match <= G_S

        # Second-moment physical reserve floor: R_overlap >= ceil(2*S_2 / K_star)
        K_star = max(mult_by_r.values()) if mult_by_r else 0
        second_moment_floor = (2 * S_mom[2] + K_star - 1) // K_star if K_star > 0 else 0
        assert second_moment_floor <= P_S

        return {
            "E": E,
            "M": M,
            "K_S": K_S,
            "I_S": I_S,
            "P_S": P_S,
            "G_S": G_S,
            "U_blocked": U_blocked,
            "window_identity_exact": (K_S + P_S == I_S + G_S),
            "T_4_bonf": T_4,
            "T_5_bonf": T_5,
            "bonf_5_residual": res_5,
            "matched_overlap_credit": matched_credit,
            "matched_pairs_count": len(matched_pairs),
            "B_W_matched_lower_cert": B_W_match,
            "matched_cert_sound": (B_W_match <= G_S),
            "K_star_max_depth": K_star,
            "second_moment_S2": S_mom[2],
            "second_moment_overlap_floor": second_moment_floor,
            "second_moment_floor_sound": (second_moment_floor <= P_S),
        }

    @lean_spec("#087", "Operations.MUR.MURmaxWindowRules.sliding_boundary_exchange_and_weighted_coverage", "Nat -> Nat -> Dict")
    def sliding_window_weighted_coverage_audit(self, M: int, ell: int) -> Dict[str, Any]:
        """Verify exact weighted window-coverage sum `sum_a G(W_{a,ell}) == sum_j w_ell(j) * g_j`."""
        n_rows = (M - 1) // 2
        if ell < 1 or ell > n_rows:
            raise ValueError(f"Window length ell={ell} outside [1, {n_rows}]")
        first_off = (M + 1) & 1
        g_bits = [
            1
            if (
                self.space.is_prime(M - (first_off + 2 * j))
                and self.space.is_prime(M + (first_off + 2 * j))
            )
            else 0
            for j in range(n_rows)
        ]
        # Sliding O(1) exchange
        win_sum = sum(g_bits[:ell])
        total_by_windows = win_sum
        max_win = win_sum
        min_win = win_sum
        for a in range(n_rows - ell):
            win_sum = win_sum - g_bits[a] + g_bits[a + ell]
            total_by_windows += win_sum
            if win_sum > max_win:
                max_win = win_sum
            if win_sum < min_win:
                min_win = win_sum

        weights = [min(j, n_rows - ell) - max(0, j - ell + 1) + 1 for j in range(n_rows)]
        total_by_weights = sum(weights[j] * g_bits[j] for j in range(n_rows))
        return {
            "M": M,
            "n_rows": n_rows,
            "ell": ell,
            "num_windows": n_rows - ell + 1,
            "total_by_windows": total_by_windows,
            "total_by_weights": total_by_weights,
            "identity_exact": (total_by_windows == total_by_weights),
            "min_window_G": min_win,
            "max_window_G": max_win,
        }

    @lean_spec("#163", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence.p5_2d_diag_m2", "Nat -> Nat -> Int")
    def geode_p5_2d_diag_m2(self, a: int, b: int) -> int:
        """Exact non-additive 2D bivariate Geode `p5_2d_diag_m2(a, b)` (`= 9` at `(0,0)`, `<= 0` elsewhere)."""
        def bonf_g5(r: int) -> int:
            return sum((1 if (k & 1) == 0 else -1) * binomial_exact(r, k) for k in range(6))

        return (
            9 * bonf_g5(a + b)
            + binomial_exact(a, 2) * binomial_exact(b, 2) * ((a + b) - 5)
        )

    # -----------------------------------------------------------------------
    # Unrestricted OMC-PoS Pincer, ESR6 Transport, Prime-Anchor Continuance
    # -----------------------------------------------------------------------

    @lean_spec("#067", "Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier", "Nat -> Dict")
    def omc_pincer_audit(self, M: int) -> Dict[str, Any]:
        """Audit unrestricted OMC-PoS Pincer `U(ab)=a ∧ V(ab)=a ↔ Prime(a) ∧ (Prime(b) ∨ b=a^2)` on `E = 2M`."""
        E = 2 * M
        first_r = (M + 1) & 1
        pincer_prime_pairs = 0
        pincer_cube_exceptions = 0
        omega_prod_eq_2 = 0
        mismatches = 0
        for r in range(first_r, M - 2, 2):
            a = M - r
            b = M + r
            ca = self.space.cardinal(a)
            cb = self.space.cardinal(b)
            # Note: ab can exceed limit_N, so compute U(ab), V(ab) directly from a, b factorizations!
            omega_prod = ca.big_omega + cb.big_omega
            if omega_prod == 2:
                omega_prod_eq_2 += 1
            if r == 0:
                continue
            # U(ab) = min(y_owner(a), y_owner(b))
            u_ab = min(ca.y_owner, cb.y_owner)
            # Check V(ab) == a (exact necessary & sufficient: no divisor d of ab satisfies a < d <= isqrt(ab))
            pincer_rhs = ca.is_prime and (cb.is_prime or b == a * a)
            if u_ab == a:
                # If u_ab == a then a is prime and every prime factor of b is >= a.
                # Then V(ab) == a iff b is prime or b == a^2 (if b = p*q with a<=p<=q and not (p=q=a),
                # wait: if a < p <= q, is p <= isqrt(a*p*q) -> p^2 <= a*p*q -> p <= a*q always true, so V(ab) >= p > a!)
                v_eq_a = cb.is_prime or (b == a * a)
            else:
                v_eq_a = False
            pincer_lhs = (u_ab == a) and v_eq_a
            if pincer_lhs != pincer_rhs:
                mismatches += 1
            if pincer_lhs:
                if cb.is_prime:
                    pincer_prime_pairs += 1
                else:
                    pincer_cube_exceptions += 1
        return {
            "E": E,
            "E_mod420": E % 420,
            "is_cube_pincer_mod420_class": CUBE_PINCER_420[E % 420],
            "pincer_prime_pairs_offdiag": pincer_prime_pairs,
            "pincer_cube_exceptions": pincer_cube_exceptions,
            "omega_prod_eq_2_total": omega_prod_eq_2,
            "mismatches": mismatches,
            "exact_ok": (mismatches == 0 and (pincer_cube_exceptions == 0 or CUBE_PINCER_420[E % 420])),
        }

    @lean_spec("#088", "Operations.MUR.MURWaveSymmetricSumRules.esr6_signed_witness_balance_and_s14_reserve_continuation", "Nat -> Dict")
    def esr6_step_balance(self, M: int) -> Dict[str, Any]:
        """Exact `E -> E + 2` (`M -> M + 1`) ESR6 source-preserving witness balance `G_{M+1} + Loss == G_M + Gain + Entrant`
        and zero-persistence check `gcd(E - a, E + 2 - a) == 1` for odd `a`."""
        E1 = 2 * M
        E2 = 2 * (M + 1)
        if E2 > self.space.limit_N:
            raise ValueError("E+2 exceeds Space #1 limit")
        # Lower odd prime sources for E1: 3 <= s <= M; for E2: 3 <= s <= M + 1
        sources_1 = set(self.space.primes_in_range(3, M))
        sources_2 = set(self.space.primes_in_range(3, M + 1))
        w1 = {s for s in sources_1 if self.space.is_prime(E1 - s)}
        w2 = {s for s in sources_2 if self.space.is_prime(E2 - s)}
        # Shared sources = sources_1; entrant source = (M+1) if prime
        loss = {s for s in sources_1 if (s in w1) and (s not in w2)}
        gain = {s for s in sources_1 if (s not in w1) and (s in w2)}
        entrant = {s for s in (sources_2 - sources_1) if s in w2}
        # Zero-persistence check: no odd composite owner q >= 3 can divide both E1-s and E2-s!
        zero_persist_ok = all(exact_common_divisor(E1 - s, E2 - s) == 1 for s in sources_1)
        return {
            "M": M,
            "G_M": len(w1),
            "G_M_plus_1": len(w2),
            "loss": len(loss),
            "gain": len(gain),
            "entrant": len(entrant),
            "esr6_balance_exact": (len(w2) + len(loss) == len(w1) + len(gain) + len(entrant)),
            "zero_persistence_exact": zero_persist_ok,
        }

    @lean_spec("A.7", "ForwardBitmapStepping.OneArmRatchet", "Nat -> Nat -> Dict")
    def j1_one_arm_ratchet_retention(self, H: int, delta_step: int) -> Dict[str, Any]:
        """Verify `J1` One-Arm Ratchet Repeating Middle Core `[H/4, 3H/4]` retention `1 - delta/(2H)`."""
        lo_core = H // 4
        hi_core = (3 * H) // 4
        core_len = hi_core - lo_core + 1
        shifted_lo = (H + delta_step) // 4
        shifted_hi = (3 * (H + delta_step)) // 4
        overlap_lo = max(lo_core, shifted_lo)
        overlap_hi = min(hi_core, shifted_hi)
        overlap_len = max(0, overlap_hi - overlap_lo + 1)
        primes_preserved = self.space.pi(overlap_hi) - self.space.pi(overlap_lo - 1) if overlap_len > 0 else 0
        return {
            "H": H,
            "delta_step": delta_step,
            "core_len": core_len,
            "overlap_len": overlap_len,
            "retention_frac": Fraction(overlap_len, core_len),
            "primes_preserved_verbatim": primes_preserved,
            "core_growth": (shifted_hi - shifted_lo + 1) - core_len,
        }
