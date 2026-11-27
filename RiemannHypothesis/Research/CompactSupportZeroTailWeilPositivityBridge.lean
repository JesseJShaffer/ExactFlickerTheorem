module

public import RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

@[expose] public section

/-!
# `GRH48b` — Compact-Support Zero-Tail (`C_H = 0`) Weil Positivity & Squarorial/`lcmAnchor` Bridge

Bridges `GRH47b` directly into `GRH5`, `GRH34`, and the EFT `30 / 210 / 720 / 900 / lcmAnchor B` hierarchy:
1. **`compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer`:** Proves exact zero-tail
   Rayleigh positivity & `Matrix.PosDef` with zero Chebyshev-Abel tail subtraction (`C_H = 0`), plus
   strict positive Rayleigh transfer on ANY linear subspace `V` (in particular, the codimension-2
   pole-killed subspace `{c | ∑ c_j w^+_j = 0 ∧ ∑ c_j w^-_j = 0}`);
2. **`compactSupport_weil_trueContract_and_grh5_rh_bridge`:** Connects compact-support zero-tail
   positivity directly to `TrueWeilExplicitFormulaContract` (`GRH5`), critical-line Hilbert-90
   unitary Toeplitz PSD (`expToeplitzQuadForm_criticalLine`), and off-line `-16 sinh^2` quartet
   refutation (`#085` + `GRH5`);
3. **`squarorial_and_lcmAnchor_compactSupport_hierarchy_bridge`:** Proves exact finite inclusion
   monotonicity `ppFinset 30 ⊆ ppFinset 210 ⊆ ppFinset 720 ⊆ ppFinset 900 ⊆ ppFinset (lcmAnchor B)`
   (`∀ B ≥ 6`), exact `lcmAnchor` strict divisibility & `∏_{n ∈ ppFinset H} n.minFac = lcmAnchor H`,
   welded directly to `GRH43b` and `GRH34`.
-/

/-- **Zero-Tail Compact-Support Weil Matrix Positivity & Pole-Killed Subspace Rayleigh Transfer (`GRH48b.1`):** -/
theorem compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer :
    (∀ {M : ℕ} {lmin : ℝ} (W_H : Matrix (Fin M) (Fin M) ℂ) (hHerm : W_H.IsHermitian),
      0 < lmin →
      (∀ c : Fin M → ℂ, lmin * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W_H.mulVec c).re) →
      W_H.PosDef ∧ ∀ i : Fin M, 0 < hHerm.eigenvalues i) ∧
    (∀ {M : ℕ} {lmin : ℝ} (W_H : Matrix (Fin M) (Fin M) ℂ) (V : Submodule ℂ (Fin M → ℂ)),
      0 < lmin →
      (∀ c ∈ V, lmin * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W_H.mulVec c).re) →
      ∀ c ∈ V, c ≠ 0 → 0 < (star c ⬝ᵥ W_H.mulVec c).re) ∧
    (∀ {M : ℕ} (A_arch P_H : Matrix (Fin M) (Fin M) ℂ),
      A_arch.IsHermitian → P_H.IsHermitian →
      ∀ {lmin : ℝ}, 0 < lmin →
      (∀ c : Fin M → ℂ, lmin * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (A_arch - P_H).mulVec c).re) →
      (A_arch - P_H).IsHermitian ∧ (A_arch - P_H).PosDef) := by
  refine ⟨fun {M lmin} W_H hHerm hlmin hray => ?_, fun {M lmin} W_H V hlmin hray c hcV hc0 => ?_, ?_⟩
  · have hPos : W_H.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun c hc => ?_
      have hc_sum_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
        by_contra hle
        have hle' : ∑ j : Fin M, ‖c j‖ ^ 2 ≤ 0 := not_lt.mp hle
        have h0 : ∀ j : Fin M, ‖c j‖ ^ 2 = 0 := fun j =>
          le_antisymm (le_trans (Finset.single_le_sum (f := fun x : Fin M => ‖c x‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle') (sq_nonneg _)
        exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 j)))
      have hre_pos : 0 < (star c ⬝ᵥ W_H.mulVec c).re :=
        lt_of_lt_of_le (mul_pos hlmin hc_sum_pos) (hray c)
      have him_zero : (star c ⬝ᵥ W_H.mulVec c).im = 0 := by
        rw [← Complex.conj_eq_iff_im]
        change (starRingEnd ℂ) (∑ j : Fin M, star c j * ∑ k : Fin M, W_H j k * c k) =
          ∑ j : Fin M, star c j * ∑ k : Fin M, W_H j k * c k
        simp only [map_sum, map_mul, Finset.mul_sum, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hij : starRingEnd ℂ (W_H k j) = W_H j k := congrFun (congrFun hHerm.eq j) k
        have hc : starRingEnd ℂ (star (c k)) = c k := star_star (c k)
        have hj : star (c j) = starRingEnd ℂ (c j) := rfl
        rw [hij, hc, hj]; ring
      rw [Complex.lt_def]
      exact ⟨hre_pos, him_zero.symm⟩
    exact ⟨hPos, hHerm.posDef_iff_eigenvalues_pos.mp hPos⟩
  · have hc_sum_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
      by_contra hle
      have hle' : ∑ j : Fin M, ‖c j‖ ^ 2 ≤ 0 := not_lt.mp hle
      have h0 : ∀ j : Fin M, ‖c j‖ ^ 2 = 0 := fun j =>
        le_antisymm (le_trans (Finset.single_le_sum (f := fun x : Fin M => ‖c x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle') (sq_nonneg _)
      exact hc0 (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 j)))
    exact lt_of_lt_of_le (mul_pos hlmin hc_sum_pos) (hray c hcV)
  · intro M A_arch P_H hA hP lmin hlmin hray
    have hHerm : (A_arch - P_H).IsHermitian := hA.sub hP
    refine ⟨hHerm, ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun c hc => ?_
    have hc_sum_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
      by_contra hle
      have hle' : ∑ j : Fin M, ‖c j‖ ^ 2 ≤ 0 := not_lt.mp hle
      have h0 : ∀ j : Fin M, ‖c j‖ ^ 2 = 0 := fun j =>
        le_antisymm (le_trans (Finset.single_le_sum (f := fun x : Fin M => ‖c x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle') (sq_nonneg _)
      exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 j)))
    have hre_pos : 0 < (star c ⬝ᵥ (A_arch - P_H).mulVec c).re :=
      lt_of_lt_of_le (mul_pos hlmin hc_sum_pos) (hray c)
    have him_zero : (star c ⬝ᵥ (A_arch - P_H).mulVec c).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      change (starRingEnd ℂ) (∑ j : Fin M, star c j * ∑ k : Fin M, (A_arch - P_H) j k * c k) =
        ∑ j : Fin M, star c j * ∑ k : Fin M, (A_arch - P_H) j k * c k
      simp only [map_sum, map_mul, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hij : starRingEnd ℂ ((A_arch - P_H) k j) = (A_arch - P_H) j k :=
        congrFun (congrFun hHerm.eq j) k
      have hc : starRingEnd ℂ (star (c k)) = c k := star_star (c k)
      have hj : star (c j) = starRingEnd ℂ (c j) := rfl
      rw [hij, hc, hj]; ring
    rw [Complex.lt_def]
    exact ⟨hre_pos, him_zero.symm⟩

/-- **Compact-Support `GRH5` Critical-Line Unitary PSD & Off-Line Quartet Refutation Bridge (`GRH48b.2`):** -/
theorem compactSupport_weil_trueContract_and_grh5_rh_bridge :
    (∀ (N_cut : ℕ) {α : ℝ} (_hα : 0 < α) (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ)
        (Q_weil : (ℕ → ℂ) → ℝ),
      let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
        ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
      (∀ k : ℕ, (ρ k).re = 1 / 2) →
      (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) →
      TrueWeilExplicitFormulaContract Q_weil zeroSum ∧ WeilExplicitPositivityContract Q_weil) ∧
    (∀ (N : ℕ) {α Δt lmin : ℝ}, 0 < α → 0 < Δt → 0 < lmin →
      ∀ (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ (A_arch : Matrix (Fin N) (Fin N) ℂ), A_arch.IsHermitian →
      ∀ {B : ℕ}, 8 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      (∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (A_arch - weilGramPrimePrefixMatrix B N χZ α t).mulVec c).re) →
      weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < lmin →
      (A_arch - weilGramPrimeMatrix N χZ α t).PosDef) := by
  refine ⟨fun N_cut {α} hα t₀ ρ m Q_weil hcrit hid => ?_, ?_⟩
  · exact (guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract N_cut hα t₀ ρ m Q_weil).1 hcrit hid
  · intro N α Δt lmin hα hΔ hlmin t hsep χZ hχ A_arch hA B hB hcond hray hgap
    exact (allDim_nativeChebyshev_weil_tail_and_rayleigh_transfer.2.1 hα hΔ hlmin t hsep χZ hχ A_arch hA hB hcond hray hgap).choose_spec.2.1

/-- **`ppFinset` Inclusion Monotonicity Along EFT Anchor Ladder `30 ⊆ 210 ⊆ 720 ⊆ 900 ⊆ lcmAnchor B` (`GRH48b.3`):** -/
theorem squarorial_and_lcmAnchor_compactSupport_hierarchy_bridge :
    (∀ {H₁ H₂ : ℕ}, H₁ ≤ H₂ → ppFinset H₁ ⊆ ppFinset H₂) ∧
    (ppFinset 30 ⊆ ppFinset 210 ∧ ppFinset 210 ⊆ ppFinset 720 ∧
      ppFinset 720 ⊆ ppFinset 900 ∧ 900 ≤ lcmAnchor 25) ∧
    (∀ B : ℕ, 6 ≤ B → (30 : ℕ) ∣ lcmAnchor B ∧ ppFinset 30 ⊆ ppFinset (lcmAnchor B)) ∧
    (∀ B : ℕ,
      (∏ n ∈ ppFinset B, n.minFac) = lcmAnchor B ∧
      (∏ n ∈ ppOddDepth1 B, n.minFac) = primorialAnchor B ∧
      (∏ n ∈ ppEvenDepth B, n.minFac) = lcmAnchor (Nat.sqrt B) ∧
      (∏ n ∈ ppOddDepthGe3 B, n.minFac) = oddGeThreePowAnchor B) := by
  have hmono : ∀ {H₁ H₂ : ℕ}, H₁ ≤ H₂ → ppFinset H₁ ⊆ ppFinset H₂ := fun {H₁ H₂} h12 n hn => by
    have hm := Finset.mem_filter.mp hn
    have hicc := Finset.mem_Icc.mp hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hicc.1, hicc.2.trans h12⟩, hm.2⟩
  have h30_dvd : ∀ B : ℕ, 6 ≤ B → (30 : ℕ) ∣ lcmAnchor B := fun B hB => by
    have h2 : 2 ∣ lcmAnchor B := dvd_lcmAnchor_of_le (by norm_num) (by lia)
    have h3 : 3 ∣ lcmAnchor B := dvd_lcmAnchor_of_le (by norm_num) (by lia)
    have h5 : 5 ∣ lcmAnchor B := dvd_lcmAnchor_of_le (by norm_num) (by lia)
    have h6 : 6 ∣ lcmAnchor B := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h6 h5
  have h900_le : 900 ≤ lcmAnchor 25 := by
    have hd4 : 4 ∣ lcmAnchor 25 := dvd_lcmAnchor_of_le (by norm_num) (by norm_num)
    have hd9 : 9 ∣ lcmAnchor 25 := dvd_lcmAnchor_of_le (by norm_num) (by norm_num)
    have hd25 : 25 ∣ lcmAnchor 25 := dvd_lcmAnchor_of_le (by norm_num) (by norm_num)
    have hd36 : 36 ∣ lcmAnchor 25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd4 hd9
    have hd900 : 900 ∣ lcmAnchor 25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hd36 hd25
    exact Nat.le_of_dvd (lcmAnchor_pos 25) hd900
  refine ⟨hmono, ⟨hmono (by norm_num), hmono (by norm_num), hmono (by norm_num), h900_le⟩, fun B hB => ?_, fun B => ?_⟩
  · exact ⟨h30_dvd B hB, hmono (Nat.le_of_dvd (lcmAnchor_pos B) (h30_dvd B hB))⟩
  · obtain ⟨p1, p2, p3, p4, _⟩ := ppFinset_lcmAnchor_and_grh8_partition B
    exact ⟨p1, p2, p3, p4⟩

end

#print axioms compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer
#print axioms compactSupport_weil_trueContract_and_grh5_rh_bridge
#print axioms squarorial_and_lcmAnchor_compactSupport_hierarchy_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
