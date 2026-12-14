"""Engine 1: Exact Species, PseudoPrime Species, Catalan 13-Family, & LPF/GPF Horizon Filters.

Pulls strictly from Precomputed Space #1 (`cardinal_spine.bin`, `prime_bank.bin`, `pi_prefix.bin`).
Zero re-sieving, zero floats, zero `math.gcd`.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

from ..ref.space_access import EFTSpace
from ..ref.spec_contracts import binomial_exact, lean_spec

SPECIES14_NAMES: Tuple[str, ...] = (
    "Unit",
    "P-A",
    "P-B",
    "SQ-A",
    "SQ-B",
    "SQ/SQ",
    "C-A",
    "SQ-A/C-A",
    "SQ-B/C-A",
    "C/C",
    "P/SQ",
    "P/C",
    "SQ/C",
    "P/SQ/C",
)

NATIVE8_NAMES: Tuple[str, ...] = (
    "Unit",
    "Prime(1,1)",
    "MixSemi(2,2)",
    "PrimeSq(1,2)",
    "SqFree3(3,3)",
    "SqLike3(2,3)",
    "PrimeCube(1,3)",
    "HighSqFree",
    "HighRepeated",
)


class SpeciesFilterEngine:
    """Exact Species & PseudoSpecies filter engine bound to Space #1."""

    def __init__(self, space: EFTSpace) -> None:
        self.space = space

    @lean_spec("#021+#032", "ExactSpecies.CatalanWeighting + MURsummation", "Nat -> Nat -> Dict")
    def catalan_13_family_window(self, lo: int, hi: int) -> Dict[str, Any]:
        """Exact counts and rational Catalan `chi_4(n)/n^2` weights per 13-family + Unit on `[lo, hi]`."""
        counts = [0] * 14
        weights: List[Fraction] = [Fraction(0, 1) for _ in range(14)]
        for x in range(max(1, lo), min(self.space.limit_N, hi) + 1):
            rec = self.space.cardinal(x)
            sid = rec.species14_id
            counts[sid] += 1
            if rec.chi4 != 0:
                weights[sid] += Fraction(rec.chi4, x * x)
        total_w = sum(weights, Fraction(0, 1))
        return {
            "lo": lo,
            "hi": hi,
            "counts_by_species14": {SPECIES14_NAMES[i]: counts[i] for i in range(14)},
            "catalan_weights_by_species14": {SPECIES14_NAMES[i]: str(weights[i]) for i in range(14)},
            "total_catalan_weight": total_w,
        }

    @lean_spec("#021", "Species_13Family_Euler_Master_Identity", "List Nat -> Dict")
    def verify_catalan_13_euler_identity(self, odd_primes: Sequence[int]) -> Dict[str, Any]:
        """Verify exact rational identity `1 + sum_{sigma=1}^{13} D_sigma == H_P * H_Q == H_{PQT}`."""
        H_P = Fraction(1, 1)
        H_Q = Fraction(1, 1)
        H_T = Fraction(1, 1)
        H_PQ = Fraction(1, 1)
        H_PT = Fraction(1, 1)
        H_QT = Fraction(1, 1)
        H_PQT = Fraction(1, 1)
        sum_P = Fraction(0, 1)
        sum_Q_sqa = Fraction(0, 1)
        sum_Q_sqb = Fraction(0, 1)
        sum_Q_all = Fraction(0, 1)
        sum_T_ca = Fraction(0, 1)
        sum_T_sqaca = Fraction(0, 1)
        sum_T_sqbca = Fraction(0, 1)
        sum_T_all = Fraction(0, 1)

        for p in odd_primes:
            chi4 = 1 if (p & 3) == 1 else -1
            zp = Fraction(chi4, p * p)
            zp2 = zp * zp
            Pp = zp
            Qp = zp2 / (1 - zp2)
            Tp = Pp * Qp
            H_P *= 1 + Pp
            H_Q *= 1 + Qp
            H_T *= 1 + Tp
            H_PQ *= 1 + Pp + Qp
            H_PT *= 1 + Pp + Tp
            H_QT *= 1 + Qp + Tp
            H_PQT *= 1 + Pp + Qp + Tp

            sum_P += Pp
            sqa = zp2
            sqb = (zp2 * zp2) / (1 - zp2)
            sum_Q_sqa += sqa
            sum_Q_sqb += sqb
            sum_Q_all += Qp
            ca = zp * zp2
            sqaca = ca * zp2
            sqbca = (sqaca * zp2) / (1 - zp2)
            sum_T_ca += ca
            sum_T_sqaca += sqaca
            sum_T_sqbca += sqbca
            sum_T_all += Tp

        D_PA = sum_P
        D_PB = H_P - 1 - sum_P
        D_SQA = sum_Q_sqa
        D_SQB = sum_Q_sqb
        D_SQSQ = H_Q - 1 - sum_Q_all
        D_CA = sum_T_ca
        D_SQACA = sum_T_sqaca
        D_SQBCA = sum_T_sqbca
        D_CC = H_T - 1 - sum_T_all
        D_PSQ = H_PQ - H_P - H_Q + 1
        D_PC = H_PT - H_P - H_T + 1
        D_SQC = H_QT - H_Q - H_T + 1
        D_PSQC = H_PQT - H_PQ - H_PT - H_QT + H_P + H_Q + H_T - 1

        lhs = (
            1
            + D_PA
            + D_PB
            + D_SQA
            + D_SQB
            + D_SQSQ
            + D_CA
            + D_SQACA
            + D_SQBCA
            + D_CC
            + D_PSQ
            + D_PC
            + D_SQC
            + D_PSQC
        )
        rhs = H_P * H_Q
        return {
            "prime_count": len(odd_primes),
            "identity_exact": (lhs == rhs == H_PQT),
            "lhs": lhs,
            "rhs": rhs,
            "H_PQT": H_PQT,
        }

    @lean_spec("#039+#043+#072", "PureNDyadicPrimeSupply + OwnershipWindowNonFilling", "Nat -> Dict")
    def ownership_window_nonfilling_audit(self, prime_idx0: int) -> Dict[str, Any]:
        """Verify `[p_n, p_n^2)` non-filling, disjoint LPF ownership, and `pi(p_n^2) > 2*pi(p_n)` (`p_n >= 5`)."""
        p_n = self.space.prime_at(prime_idx0)
        p_sq = p_n * p_n
        if p_sq > self.space.limit_N:
            raise ValueError(f"p_n^2 = {p_sq} exceeds Space #1 limit {self.space.limit_N}")
        pi_pn = self.space.pi(p_n)
        pi_psq = self.space.pi(p_sq)
        primes_in_open = pi_psq - pi_pn
        # Disjoint first-owner counts inside (p_n, p_n^2)
        owner_counts: Dict[int, int] = {}
        comp_total = 0
        for x in range(p_n + 1, p_sq):
            rec = self.space.cardinal(x)
            if not rec.is_prime:
                comp_total += 1
                ow = rec.y_owner
                owner_counts[ow] = owner_counts.get(ow, 0) + 1
        window_len = p_sq - p_n - 1
        return {
            "prime_idx0": prime_idx0,
            "p_n": p_n,
            "p_n_sq": p_sq,
            "window_open_len": window_len,
            "primes_in_open_window": primes_in_open,
            "composites_in_open_window": comp_total,
            "partition_exact": (primes_in_open + comp_total == window_len),
            "all_owners_lt_pn": all(ow < p_n for ow in owner_counts),
            "pi_pn": pi_pn,
            "pi_pn_sq": pi_psq,
            "pi_psq_gt_2_pi_pn": (pi_psq > 2 * pi_pn),
            "distinct_owners_active": len(owner_counts),
        }

    @lean_spec("#021+#033", "ExactSpecies_Combinatorics", "Nat -> Nat -> Nat -> Nat")
    def species_alphabet_count(self, n_primes: int, k_support: int, t_depth: int) -> int:
        """Universal Exact Species count `A_n(k, t) = C(n, k) * C(t - 1, k - 1)`."""
        if k_support < 1 or t_depth < k_support or k_support > n_primes:
            return 0
        return binomial_exact(n_primes, k_support) * binomial_exact(t_depth - 1, k_support - 1)

    @lean_spec("#021+#033", "ExactSpecies_FixedGPF_Combinatorics", "Nat -> Nat -> Nat -> Nat")
    def fixed_gpf_species_count(self, gpf_idx1: int, k_support: int, t_depth: int) -> int:
        """Exact count of products with GPF `P_j`, support `k`, depth `t`: `C(j-1, k-1) * C(t-1, k-1)`."""
        if gpf_idx1 < 1 or k_support < 1 or t_depth < k_support:
            return 0
        return binomial_exact(gpf_idx1 - 1, k_support - 1) * binomial_exact(t_depth - 1, k_support - 1)

    @lean_spec("#021+#033", "ExactSpecies_DualLPF_GPF_Combinatorics", "Nat -> Nat -> Nat -> Nat -> Nat")
    def dual_owner_gpf_count(self, i_idx1: int, j_idx1: int, k_support: int, t_depth: int) -> int:
        """Exact dual-boundary count `A_{i,j}(k, t) = C(j-i-1, k-2) * C(t-1, k-1)` for `i < j`."""
        if i_idx1 == j_idx1:
            return 1 if (k_support == 1 and t_depth >= 1) else 0
        if i_idx1 > j_idx1 or k_support < 2 or t_depth < k_support:
            return 0
        return binomial_exact(j_idx1 - i_idx1 - 1, k_support - 2) * binomial_exact(t_depth - 1, k_support - 1)

    @lean_spec("#021", "ExactGapSignature", "Sequence Nat -> List Nat")
    def exact_gap_signature(self, sorted_positions: Sequence[int]) -> List[int]:
        """Open-interior gap signature `(n_{i+1} - n_i - 1)` for a sorted species stream."""
        return [sorted_positions[i + 1] - sorted_positions[i] - 1 for i in range(len(sorted_positions) - 1)]

    @lean_spec("#068", "Operations.OMC.NegativePseudoPrimeParityBridge.mod30_wheel_at_least_six_sqa_immune_lanes", "Int -> Dict")
    def mod30_square_immunity_audit(self, E: int) -> Dict[str, Any]:
        """Exact mod-30 open-wheel (`U_30`) SQ-A square-immunity classification for target `E`."""
        u30 = (1, 7, 11, 13, 17, 19, 23, 29)
        # Odd squares coprime to 30 are congruent to 1 or 19 (mod 30) (since (30k±1)^2=1, (30k±7)^2=19, (30k±11)^2=1, (30k±13)^2=19)
        sq_residues_30 = {1, 19}
        struck_lanes = [r for r in u30 if (E - r) % 30 in sq_residues_30]
        immune_lanes = [r for r in u30 if r not in struck_lanes]
        return {
            "E": E,
            "E_mod6": E % 6,
            "E_mod12": E % 12,
            "struck_lanes_mod30": struck_lanes,
            "immune_lanes_mod30": immune_lanes,
            "immune_count": len(immune_lanes),
            "at_least_6_immune": len(immune_lanes) >= 6,
            "all_8_immune_mod6_eq4": (E % 6 == 4 and len(immune_lanes) == 8),
        }
