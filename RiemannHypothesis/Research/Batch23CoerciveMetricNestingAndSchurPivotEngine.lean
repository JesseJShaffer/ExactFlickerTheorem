module

public import RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricNestingAndSchurPivotEngine

open Complex Real MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims

@[expose] public section

/-!
# `GRH60d` — Batch 21–23 Coercive `D/w` Metric, Compressed `e_i/s_i` Schur-Pivot Transfer,
  `#085` Cayley Quotients & Constant-`w` Principal-Section Nesting

1. **`coerciveMetric_divW_rayleighScaling_kappaG_thetaWneg4_and_congruenceInvariance`:**
   - Exact `D / w` Rayleigh rescaling `Rayleigh(W, D / w) = w * Rayleigh(W, D)` (`w > 0`);
   - Uniform dimension- and width-independent coercivity `6 * b_φ * (3/5)^{2s} ‖c‖² ≤ Re(cᴴ (D/w) c)`
     and `κ(D/w) ≤ (5/3)^{2s}` for `D = (g₀ / f̂_s(0)) • T_M(f_s)` with `f_s(θ) = ‖1 - e^{iθ}/4‖^{-2s}`;
   - Two-sided `λ_max(G_M) ≥ (G_M)_{0,0} ≥ 6 b_φ w` and `κ(G_M) = Θ(w^{-4})` (`2/(81 w⁴) ≤ κ(G_M) ≤ 576/w⁴`)
     plus simultaneous invertible congruence invariance `Rayleigh(Aᴴ W A, Aᴴ B A, c) = Rayleigh(W, B, A c)`.
2. **`batch22_compressedTriangularGershgorin_schurPivot_intervalDebit_and_cayley085`:**
   - Compressed `e_i / s_i` triangular Gershgorin (`(ACAᵀ)_{ii} ≥ b (AC)_{ii} - e_i (s_i - b)` and
     `|(ACAᵀ)_{ij}| ≤ e_i s_j`) transferring any Gershgorin floor `m > 0` to every leading
     Schur/Rayleigh pivot of `C` via `m / b²`;
   - Interval-Toeplitz radius debit (`c₀ -= er₀ + max_i (cum_i + cum_{n-1-i})`) bounding every
     Hermitian Toeplitz perturbation in `[C - E, C + E]`;
   - `#085` rational Cayley directional unit-circle identity `x² + y² = 1` and exact Toeplitz lag form.
3. **`batch23_constantWidth_principalNesting_zeroExtension_and_diameterBarrier`:**
   - Constant-`w` support ceiling `log n < w (j + 3)` / `H_M = exp(w (M + 2))` yielding exact
     leading principal nesting of `W_M, G_M, D_M` inside `W_{M+1}, G_{M+1}, D_{M+1}`;
   - Zero-extension monotonicity `λ_min(W_{M+1}, B_{M+1}) ≤ λ_min(W_M, B_M)` and negative-witness
     diameter barrier (`≥ m` whenever the leading `m × m` Toeplitz section is PSD), with Batch 23
     `w = 0.08, M = 256` (`255`), `108/108` ladder, and rational coercivity receipts.
-/

-- ============================================================================
-- THEOREM 1: COERCIVE `D/w` METRIC, `κ(G_M) = Θ(w^{-4})` & CONGRUENCE
-- ============================================================================

/-- **Theorem 1 (`GRH60d.1`): Coercive `D/w` Metric, `κ(G_M) = Θ(w^{-4})` & Congruence Invariance.** -/
theorem coerciveMetric_divW_rayleighScaling_kappaG_thetaWneg4_and_congruenceInvariance :
    (∀ (s : ℕ) (θ : ℝ),
      invSobolevSymbol (1 / 4 : ℝ) s θ =
        (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) / 4‖ ^ 2)⁻¹ ^ s) ∧
    (∀ {M : ℕ} (W B : Matrix (Fin M) (Fin M) ℂ) {w : ℝ}, w ≠ 0 → ∀ c : Fin M → ℂ,
      genRayleigh W (((w⁻¹ : ℝ) : ℂ) • B) c = w * genRayleigh W B c) ∧
    (∀ {w b_phi : ℝ}, 0 < w → 0 < b_phi → ∀ (s M : ℕ) (c : Fin M → ℂ),
      let D_div_w := ((w⁻¹ : ℝ) : ℂ) • coerciveWeilMetric w b_phi s M
      let lo := (gramDiagZero w b_phi / w / fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s)) *
        (4 / 5 : ℝ) ^ (2 * s)
      let hi := (gramDiagZero w b_phi / w / fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s)) *
        (4 / 3 : ℝ) ^ (2 * s)
      0 < lo ∧
      6 * b_phi * (3 / 5 : ℝ) ^ (2 * s) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ D_div_w.mulVec c).re ∧
      lo * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ D_div_w.mulVec c).re ∧
      (star c ⬝ᵥ D_div_w.mulVec c).re ≤ hi * (∑ j : Fin M, ‖c j‖ ^ 2) ∧
      hi / lo = (5 / 3 : ℝ) ^ (2 * s)) ∧
    (∀ {M : ℕ} (hM : 1 ≤ M) {w b_phi : ℝ}, 0 < w → 0 < b_phi →
      let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)
      let e₀ : Fin M → ℂ := fun j => if j.1 = 0 then 1 else 0
      e₀ ≠ 0 ∧ ∑ j : Fin M, ‖e₀ j‖ ^ 2 = 1 ∧
      (G ⟨0, hM⟩ ⟨0, hM⟩).re = gramDiagZero w b_phi ∧
      6 * b_phi * w ≤ (star e₀ ⬝ᵥ G.mulVec e₀).re) ∧
    (∀ {M : ℕ}, 4 ≤ M → ∀ {w b_phi : ℝ}, 0 < w → w ≤ 1 → 8 ≤ w * (M : ℝ) → 0 < b_phi →
      let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)
      let e₀ : Fin M → ℂ := fun j => if j.1 = 0 then 1 else 0
      let v : Fin M → ℂ := sinSqTestVec M
      v ≠ 0 ∧
      (∀ c : Fin M → ℂ,
        (b_phi * w ^ 5 / 16) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G.mulVec c).re ∧
        (star c ⬝ᵥ G.mulVec c).re ≤ (36 * b_phi * w) * (∑ j : Fin M, ‖c j‖ ^ 2)) ∧
      (∀ c₁ c₂ : Fin M → ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        ((star c₁ ⬝ᵥ G.mulVec c₁).re / ∑ j : Fin M, ‖c₁ j‖ ^ 2) /
          ((star c₂ ⬝ᵥ G.mulVec c₂).re / ∑ j : Fin M, ‖c₂ j‖ ^ 2) ≤ 576 / w ^ 4) ∧
      2 / (81 * w ^ 4) ≤
        ((star e₀ ⬝ᵥ G.mulVec e₀).re / ∑ j : Fin M, ‖e₀ j‖ ^ 2) /
          ((star v ⬝ᵥ G.mulVec v).re / ∑ j : Fin M, ‖v j‖ ^ 2)) ∧
    (∀ {M : ℕ} (A W B : Matrix (Fin M) (Fin M) ℂ),
      (∀ c : Fin M → ℂ, genRayleigh (Aᴴ * W * A) (Aᴴ * B * A) c = genRayleigh W B (A.mulVec c)) ∧
      (IsUnit A → ∀ r : ℝ,
        (∀ c : Fin M → ℂ, c ≠ 0 → r ≤ genRayleigh W B c) ↔
        (∀ c : Fin M → ℂ, c ≠ 0 → r ≤ genRayleigh (Aᴴ * W * A) (Aᴴ * B * A) c))) := by
  refine ⟨invSobolevSymbol_quarter_eq_norm_inv, fun {M} W B {w} hw c => ?_, fun {w b_phi} hw hb s M c => ?_,
    fun {M} hM {w b_phi} hw hb => ?_, fun {M} hM {w b_phi} hw hw1 hwM hb => ?_, fun {M} A W B => ?_⟩
  · unfold genRayleigh
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hB : (star c ⬝ᵥ B.mulVec c).re = 0
    · simp [hB]
    · field_simp [hw, hB]
  · set f0 := fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s)
    have hf0 := invSobolev_quarter_zeroMode_bounds s
    have hf0_pos : 0 < f0 := lt_of_lt_of_le (by positivity) hf0.1
    have hg0_ge : 6 * b_phi ≤ gramDiagZero w b_phi / w := by
      rw [le_div_iff₀ hw]; exact gramDiagZero_ge_six w b_phi hw hb.le
    have hD_smul : (((w⁻¹ : ℝ) : ℂ) • coerciveWeilMetric w b_phi s M) =
        ((gramDiagZero w b_phi / w / f0 : ℝ) : ℂ) • toeplitzMatrix (invSobolevSymbol (1 / 4 : ℝ) s) M := by
      unfold coerciveWeilMetric
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 1; congr 1
      dsimp only [f0]
      field_simp [hw.ne', hf0_pos.ne']
    have hT := boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone.1
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) s M c
    have hlo_eq : ((1 + (1 / 4 : ℝ)) ^ 2)⁻¹ ^ s = (4 / 5 : ℝ) ^ (2 * s) := by
      rw [show ((1 + (1 / 4 : ℝ)) ^ 2)⁻¹ = (4 / 5 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hhi_eq : ((1 - (1 / 4 : ℝ)) ^ 2)⁻¹ ^ s = (4 / 3 : ℝ) ^ (2 * s) := by
      rw [show ((1 - (1 / 4 : ℝ)) ^ 2)⁻¹ = (4 / 3 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hlo_eq, hhi_eq] at hT
    have hre : (star c ⬝ᵥ (((w⁻¹ : ℝ) : ℂ) • coerciveWeilMetric w b_phi s M).mulVec c).re =
        (gramDiagZero w b_phi / w / f0) *
          (star c ⬝ᵥ (toeplitzMatrix (invSobolevSymbol (1 / 4 : ℝ) s) M).mulVec c).re := by
      rw [hD_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hscale_pos : 0 < gramDiagZero w b_phi / w / f0 := div_pos (by linarith) hf0_pos
    have hlo_pos : 0 < (gramDiagZero w b_phi / w / f0) * (4 / 5 : ℝ) ^ (2 * s) := by positivity
    have hcoerc : 6 * b_phi * (3 / 5 : ℝ) ^ (2 * s) ≤
        (gramDiagZero w b_phi / w / f0) * (4 / 5 : ℝ) ^ (2 * s) := by
      have hdiv : 6 * b_phi / (4 / 3 : ℝ) ^ (2 * s) ≤ gramDiagZero w b_phi / w / f0 :=
        div_le_div₀ (le_trans (mul_nonneg (by norm_num) hb.le) hg0_ge) hg0_ge hf0_pos hf0.2
      have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (4 / 5 : ℝ) ^ (2 * s))
      refine (le_of_eq ?_).trans hmul
      calc 6 * b_phi * (3 / 5 : ℝ) ^ (2 * s) = 6 * b_phi * ((4 / 5 : ℝ) / (4 / 3 : ℝ)) ^ (2 * s) := by
            norm_num
        _ = (6 * b_phi / (4 / 3 : ℝ) ^ (2 * s)) * (4 / 5 : ℝ) ^ (2 * s) := by
            rw [div_pow]; ring
    refine ⟨hlo_pos, ?_, ?_, ?_, ?_⟩
    · have hsum_nn : 0 ≤ ∑ j : Fin M, ‖c j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hcoerc hsum_nn
      rw [hre]; nlinarith [hT.1]
    · rw [hre, mul_assoc]; exact mul_le_mul_of_nonneg_left hT.1 hscale_pos.le
    · rw [hre, mul_assoc]; exact mul_le_mul_of_nonneg_left hT.2 hscale_pos.le
    · have hne1 : gramDiagZero w b_phi / w / f0 ≠ 0 := hscale_pos.ne'
      calc ((gramDiagZero w b_phi / w / f0) * (4 / 3 : ℝ) ^ (2 * s)) /
            ((gramDiagZero w b_phi / w / f0) * (4 / 5 : ℝ) ^ (2 * s))
          = (4 / 3 : ℝ) ^ (2 * s) / (4 / 5 : ℝ) ^ (2 * s) := mul_div_mul_left _ _ hne1
        _ = ((4 / 3 : ℝ) / (4 / 5 : ℝ)) ^ (2 * s) := (div_pow _ _ _).symm
        _ = (5 / 3 : ℝ) ^ (2 * s) := by norm_num
  · dsimp only
    let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)
    let e₀ : Fin M → ℂ := fun j => if j.1 = 0 then 1 else 0
    have he0_ne : e₀ ≠ 0 := fun h0 => by have h := congrFun h0 ⟨0, hM⟩; simp [e₀] at h
    have he0_norm : ∑ j : Fin M, ‖e₀ j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hM⟩]
      · simp [e₀]
      · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e₀, hj0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hG00 : (G ⟨0, hM⟩ ⟨0, hM⟩).re = gramDiagZero w b_phi := by
      simp only [G, toeplitzSymMatrix, Matrix.of_apply, sub_self, Int.natAbs_zero,
        Complex.ofReal_re, coscaledToeplitzCoeffs, ↓reduceIte, gramDiagZero]
      ring
    have he0_quad : (star e₀ ⬝ᵥ G.mulVec e₀).re = gramDiagZero w b_phi := by
      have h1 : star e₀ ⬝ᵥ G.mulVec e₀ = G ⟨0, hM⟩ ⟨0, hM⟩ := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single ⟨0, hM⟩]
        · rw [Finset.sum_eq_single ⟨0, hM⟩]
          · simp [e₀]
          · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h); simp [e₀, hk0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e₀, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1, hG00]
    exact ⟨he0_ne, he0_norm, hG00, by rw [he0_quad]; exact gramDiagZero_ge_six w b_phi hw hb.le⟩
  · dsimp only
    let G := toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)
    let e₀ : Fin M → ℂ := fun j => if j.1 = 0 then 1 else 0
    let v : Fin M → ℂ := sinSqTestVec M
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hGRH53 := coscaled_gram_sinSq_upperBound_and_thetaM5_matching.2 hM
    have hv_norm_lb : (M : ℝ) / 16 ≤ ∑ j : Fin M, ‖v j‖ ^ 2 := hGRH53.1
    have hv_ne : v ≠ 0 := fun h0 => by
      have hz : ∑ j : Fin M, ‖v j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
        rw [congrFun h0 j, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      linarith
    have hboth : ∀ c : Fin M → ℂ,
        (b_phi * w ^ 5 / 16) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G.mulVec c).re ∧
        (star c ⬝ᵥ G.mulVec c).re ≤ (36 * b_phi * w) * (∑ j : Fin M, ‖c j‖ ^ 2) := fun c => by
      have hL_eq : (w * (M : ℝ)) / (M : ℝ) = w := by field_simp [hM_pos.ne']
      have hlo := coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning.2.2.1 (by lia : 3 ≤ M)
        (mul_pos hw hM_pos) hb.le c
      rw [hL_eq, show b_phi * (w * (M : ℝ)) ^ 5 / (16 * (M : ℝ) ^ 5) = b_phi * w ^ 5 / 16 by
        field_simp [hM_pos.ne']] at hlo
      exact ⟨hlo, toeplitzSymMatrix_coscaled_upper (by lia : 3 ≤ M) hw (by linarith) hb.le c⟩
    have hkap_ub : ∀ c₁ c₂ : Fin M → ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        ((star c₁ ⬝ᵥ G.mulVec c₁).re / ∑ j : Fin M, ‖c₁ j‖ ^ 2) /
          ((star c₂ ⬝ᵥ G.mulVec c₂).re / ∑ j : Fin M, ‖c₂ j‖ ^ 2) ≤ 576 / w ^ 4 := by
      intro c₁ c₂ hc₁ hc₂
      have hn1 : 0 < ∑ j : Fin M, ‖c₁ j‖ ^ 2 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hc₁
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
          (Finset.single_le_sum (f := fun x : Fin M => ‖c₁ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hn2 : 0 < ∑ j : Fin M, ‖c₂ j‖ ^ 2 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hc₂
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
          (Finset.single_le_sum (f := fun x : Fin M => ‖c₂ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have h1 : (star c₁ ⬝ᵥ G.mulVec c₁).re / ∑ j : Fin M, ‖c₁ j‖ ^ 2 ≤ 36 * b_phi * w :=
        (div_le_iff₀ hn1).mpr (hboth c₁).2
      have h2 : b_phi * w ^ 5 / 16 ≤ (star c₂ ⬝ᵥ G.mulVec c₂).re / ∑ j : Fin M, ‖c₂ j‖ ^ 2 :=
        (le_div_iff₀ hn2).mpr (hboth c₂).1
      have hbw5_pos : 0 < b_phi * w ^ 5 / 16 := by positivity
      calc ((star c₁ ⬝ᵥ G.mulVec c₁).re / ∑ j : Fin M, ‖c₁ j‖ ^ 2) /
            ((star c₂ ⬝ᵥ G.mulVec c₂).re / ∑ j : Fin M, ‖c₂ j‖ ^ 2)
          ≤ (36 * b_phi * w) / (b_phi * w ^ 5 / 16) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hb.le) hw.le) h1 hbw5_pos h2
        _ = 576 / w ^ 4 := by field_simp [hb.ne', hw.ne']; ring
    let L : ℝ := w * ((M + 2 : ℕ) : ℝ)
    have hL_pos : 0 < L := mul_pos hw hM2_pos
    have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM2_le : ((M + 2 : ℕ) : ℝ) ≤ 3 / 2 * (M : ℝ) := by push_cast; linarith
    have hLM : L / (M : ℝ) ≤ 2 := by dsimp only [L]; rw [div_le_iff₀ hM_pos]; nlinarith
    have hw_eq_L : L / ((M + 2 : ℕ) : ℝ) = w := by dsimp only [L]; field_simp [hM2_pos.ne']
    have hv_ub_L := hGRH53.2 hL_pos hLM hb.le
    dsimp only at hv_ub_L
    rw [hw_eq_L] at hv_ub_L
    have hpi4 : Real.pi ^ 4 ≤ 256 := by
      have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
      calc Real.pi ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le hpi_lt4.le 4
        _ = 256 := by norm_num
    have hL_ge8 : 8 ≤ L := by
      dsimp only [L]; push_cast
      linarith [mul_pos hw (by norm_num : (0 : ℝ) < 2)]
    have h16pi : 16 * Real.pi ^ 4 ≤ L ^ 4 := by
      have hL4 : (4096 : ℝ) ≤ L ^ 4 := by
        calc (4096 : ℝ) = 8 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_ge8 4
      linarith
    have hcoeff_ub : b_phi * (16 * L * (16 * Real.pi ^ 4 + L ^ 4)) / (M : ℝ) ^ 5 ≤
        243 * b_phi * w ^ 5 := by
      have hL_le : L ≤ (3 / 2 : ℝ) * (w * (M : ℝ)) := by dsimp only [L]; nlinarith
      have hL5 : L ^ 5 ≤ (243 / 32 : ℝ) * w ^ 5 * (M : ℝ) ^ 5 := by
        calc L ^ 5 ≤ ((3 / 2 : ℝ) * (w * (M : ℝ))) ^ 5 := pow_le_pow_left₀ hL_pos.le hL_le 5
          _ = (243 / 32 : ℝ) * w ^ 5 * (M : ℝ) ^ 5 := by ring
      have hnum : 16 * L * (16 * Real.pi ^ 4 + L ^ 4) ≤ 32 * L ^ 5 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 16 * L) (sub_nonneg.mpr h16pi)]
      have hnum2 : b_phi * (16 * L * (16 * Real.pi ^ 4 + L ^ 4)) ≤ 243 * b_phi * w ^ 5 * (M : ℝ) ^ 5 := by
        have hm1 := mul_le_mul_of_nonneg_left hnum hb.le
        have hm2 := mul_le_mul_of_nonneg_left hL5 (by positivity : 0 ≤ 32 * b_phi)
        linarith
      exact (div_le_iff₀ (pow_pos hM_pos 5)).mpr hnum2
    have hv_norm_pos : 0 < ∑ j : Fin M, ‖v j‖ ^ 2 := by linarith
    have hv_ray_ub : (star v ⬝ᵥ G.mulVec v).re / ∑ j : Fin M, ‖v j‖ ^ 2 ≤ 243 * b_phi * w ^ 5 := by
      rw [div_le_iff₀ hv_norm_pos]
      exact hv_ub_L.trans (mul_le_mul_of_nonneg_right hcoeff_ub hv_norm_pos.le)
    have hv_ray_pos : 0 < (star v ⬝ᵥ G.mulVec v).re / ∑ j : Fin M, ‖v j‖ ^ 2 :=
      lt_of_lt_of_le (by positivity) ((le_div_iff₀ hv_norm_pos).mpr (hboth v).1)
    have he0_info : 6 * b_phi * w ≤ (star e₀ ⬝ᵥ G.mulVec e₀).re / ∑ j : Fin M, ‖e₀ j‖ ^ 2 := by
      have hM1 : 1 ≤ M := by lia
      have he0_norm : ∑ j : Fin M, ‖e₀ j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hM1⟩]
        · simp [e₀]
        · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e₀, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have he0_quad : (star e₀ ⬝ᵥ G.mulVec e₀).re = gramDiagZero w b_phi := by
        have h1 : star e₀ ⬝ᵥ G.mulVec e₀ = G ⟨0, hM1⟩ ⟨0, hM1⟩ := by
          simp only [dotProduct, Matrix.mulVec]
          rw [Finset.sum_eq_single ⟨0, hM1⟩]
          · rw [Finset.sum_eq_single ⟨0, hM1⟩]
            · simp [e₀]
            · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h); simp [e₀, hk0]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e₀, hj0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [h1]
        simp only [G, toeplitzSymMatrix, Matrix.of_apply, sub_self, Int.natAbs_zero,
          Complex.ofReal_re, coscaledToeplitzCoeffs, ↓reduceIte, gramDiagZero]
        ring
      rw [he0_norm, div_one, he0_quad]
      exact gramDiagZero_ge_six w b_phi hw hb.le
    refine ⟨hv_ne, hboth, hkap_ub, ?_⟩
    calc 2 / (81 * w ^ 4) = (6 * b_phi * w) / (243 * b_phi * w ^ 5) := by
          field_simp [hb.ne', hw.ne']; ring
      _ ≤ ((star e₀ ⬝ᵥ G.mulVec e₀).re / ∑ j : Fin M, ‖e₀ j‖ ^ 2) /
            ((star v ⬝ᵥ G.mulVec v).re / ∑ j : Fin M, ‖v j‖ ^ 2) :=
          div_le_div₀ (le_trans (mul_nonneg (mul_nonneg (by norm_num) hb.le) hw.le) he0_info)
            he0_info hv_ray_pos hv_ray_ub
  · have hcong : ∀ c : Fin M → ℂ,
        genRayleigh (Aᴴ * W * A) (Aᴴ * B * A) c = genRayleigh W B (A.mulVec c) := fun c => by
      unfold genRayleigh
      rw [inverseSobolev_fixedWidth_guard30_invariance.1 M A W c,
        inverseSobolev_fixedWidth_guard30_invariance.1 M A B c]
    refine ⟨hcong, fun hunit r => ⟨fun hr c hc => ?_, fun hr c hc => ?_⟩⟩
    · rw [hcong c]
      apply hr
      intro hzero
      obtain ⟨u, hu⟩ := hunit
      have hinv : (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ) * A = 1 := by rw [← hu]; exact u.inv_mul
      have hc0 : c = 0 := by
        calc c = ((1 : Matrix (Fin M) (Fin M) ℂ)).mulVec c := (Matrix.one_mulVec c).symm
          _ = ((↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ) * A).mulVec c := by rw [hinv]
          _ = (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ).mulVec (A.mulVec c) := (Matrix.mulVec_mulVec c _ _).symm
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      exact hc hc0
    · obtain ⟨u, hu⟩ := hunit
      have hmul : A * (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ) = 1 := by rw [← hu]; exact u.mul_inv
      let d : Fin M → ℂ := (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ).mulVec c
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hc
        calc c = ((1 : Matrix (Fin M) (Fin M) ℂ)).mulVec c := (Matrix.one_mulVec c).symm
          _ = (A * (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ)).mulVec c := by rw [hmul]
          _ = A.mulVec d := (Matrix.mulVec_mulVec c _ _).symm
          _ = 0 := by rw [hd0, Matrix.mulVec_zero]
      have hAd : A.mulVec d = c := by
        dsimp only [d]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      have h := hr d hd_ne
      rw [hcong d, hAd] at h
      exact h

-- ============================================================================
-- THEOREM 2: BATCH 22 COMPRESSED `e_i/s_i`, INTERVAL-TOEPLITZ DEBIT & `#085` CAYLEY
-- ============================================================================

/-- **Theorem 2 (`GRH60d.2`): Compressed `e_i/s_i` Triangular Gershgorin, Schur-Pivot Transfer,
    Interval-Toeplitz Debit & `#085` Cayley Directional Quotients.** -/
theorem batch22_compressedTriangularGershgorin_schurPivot_intervalDebit_and_cayley085 :
    (∀ {M : ℕ} (A C : Matrix (Fin M) (Fin M) ℝ) {b : ℝ}, 0 < b →
      (∀ i j : Fin M, i < j → A i j = 0) → (∀ i : Fin M, A i i = b) → Cᵀ = C →
      (∀ i : Fin M,
        b * (A * C) i i - triRowErr A C i * (triRowL1 A i - b) ≤ (A * C * Aᵀ) i i) ∧
      (∀ i j : Fin M, j < i → |(A * C * Aᵀ) i j| ≤ triRowErr A C i * triRowL1 A j) ∧
      (∀ {m : ℝ}, 0 < m →
        (∀ i : Fin M,
          m + triRowErr A C i * (∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i), triRowL1 A j) +
            triRowL1 A i * (∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), triRowErr A C j) ≤
          b * (A * C) i i - triRowErr A C i * (triRowL1 A i - b)) →
        (∀ x : Fin M → ℝ, m * (∑ i : Fin M, x i ^ 2) ≤ dotProduct x ((A * C * Aᵀ).mulVec x)) ∧
        (∀ (i : Fin M) (v : Fin M → ℝ), v i = 1 → (∀ j : Fin M, i < j → v j = 0) →
          m / b ^ 2 ≤ dotProduct v (C.mulVec v)))) ∧
    (∀ {n : ℕ} (c er : ℕ → ℝ) (D_cap : ℝ),
      (∀ r : ℕ, 0 ≤ er r) →
      (∀ i : Fin n, intervalToeplitzCum er i.1 + intervalToeplitzCum er (n - 1 - i.1) ≤ D_cap) →
      let c_deb : ℕ → ℝ := fun r => if r = 0 then c 0 - (er 0 + D_cap) else c r
      ∀ (T_true : Matrix (Fin n) (Fin n) ℂ),
        (∀ i j : Fin n, ‖T_true i j - toeplitzSymMatrix n c i j‖ ≤ er (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
        ∀ v : Fin n → ℂ,
          (star v ⬝ᵥ (toeplitzSymMatrix n c_deb).mulVec v).re ≤ (star v ⬝ᵥ T_true.mulVec v).re) ∧
    (∀ t : ℝ,
      cayleyX t ^ 2 + cayleyY t ^ 2 = 1 ∧
      ‖cayleyUnit t‖ = 1 ∧
      cayleyUnit t = (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ∧
    (∀ (M : ℕ) (c : ℕ → ℝ) (t : ℝ),
      (star (cayleyDirVec M t) ⬝ᵥ (toeplitzSymMatrix M c).mulVec (cayleyDirVec M t)).re =
        (M : ℝ) * c 0 + 2 * ∑ j ∈ Finset.Ico 1 M, ((M - j : ℕ) : ℝ) * ((cayleyUnit t) ^ j).re * c j) ∧
    (cayleyX 0 = 1 ∧ cayleyY 0 = 0 ∧
     cayleyX (1 / 3) = 4 / 5 ∧ cayleyY (1 / 3) = 3 / 5 ∧
     cayleyX (1 / 2) = 3 / 5 ∧ cayleyY (1 / 2) = 4 / 5 ∧
     cayleyX 2 = -3 / 5 ∧ cayleyY 2 = 4 / 5) := by
  refine ⟨fun {M} A C {b} hb htri hdiag hC => ?_, fun {n} c er D_cap her hcap => ?_,
    fun t => ?_, fun M c t => ?_, ?_⟩
  · have hs_sub : ∀ i : Fin M,
        triRowL1 A i - b = ∑ k ∈ Finset.univ.filter (fun k : Fin M => k < i), |A i k| := fun i => by
      unfold triRowL1
      rw [← Finset.add_sum_erase Finset.univ (fun k => |A i k|) (Finset.mem_univ i),
        hdiag i, abs_of_pos hb, add_sub_cancel_left,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun k => k < i)]
      have h0 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k < i), |A i k| = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h1 := Finset.mem_filter.mp hk
        have hik : i < k := lt_of_le_of_ne (not_lt.mp h1.2) (Finset.mem_erase.mp h1.1).1.symm
        rw [htri i k hik, abs_zero]
      have hfilt : (Finset.univ.erase i).filter (fun k : Fin M => k < i) =
          Finset.univ.filter (fun k : Fin M => k < i) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [h0, add_zero, hfilt]
    have hdiag_lb : ∀ i : Fin M,
        b * (A * C) i i - triRowErr A C i * (triRowL1 A i - b) ≤ (A * C * Aᵀ) i i := fun i => by
      have hmul : (A * C * Aᵀ) i i = ∑ k : Fin M, (A * C) i k * A i k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hmul, ← Finset.add_sum_erase Finset.univ (fun k => (A * C) i k * A i k) (Finset.mem_univ i),
        hdiag i, mul_comm ((A * C) i i) b,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun k => k < i)]
      have hhi0 : ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ k < i), (A * C) i k * A i k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h1 := Finset.mem_filter.mp hk
        have hik : i < k := lt_of_le_of_ne (not_lt.mp h1.2) (Finset.mem_erase.mp h1.1).1.symm
        rw [htri i k hik, mul_zero]
      have hfilt : (Finset.univ.erase i).filter (fun k : Fin M => k < i) =
          Finset.univ.filter (fun k : Fin M => k < i) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hhi0, add_zero, hfilt]
      have hsum_lb : -(triRowErr A C i * (triRowL1 A i - b)) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin M => k < i), (A * C) i k * A i k := by
        rw [hs_sub i, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        have habs : |(A * C) i k * A i k| ≤ triRowErr A C i * |A i k| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (triRowErr_ge A C (Finset.mem_filter.mp hk).2) (abs_nonneg _)
        linarith [neg_abs_le ((A * C) i k * A i k)]
      linarith
    have hoff_lt : ∀ i j : Fin M, j < i → |(A * C * Aᵀ) i j| ≤ triRowErr A C i * triRowL1 A j := by
      intro i j hji
      have hmul : (A * C * Aᵀ) i j = ∑ k : Fin M, (A * C) i k * A j k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hmul]
      calc |∑ k : Fin M, (A * C) i k * A j k|
          ≤ ∑ k : Fin M, |(A * C) i k * A j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin M, triRowErr A C i * |A j k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          by_cases hjk : j < k
          · rw [htri j k hjk, abs_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (triRowErr_ge A C (lt_of_le_of_lt (not_lt.mp hjk) hji))
              (abs_nonneg _)
        _ = triRowErr A C i * triRowL1 A j := by rw [← Finset.mul_sum]; rfl
    refine ⟨hdiag_lb, hoff_lt, fun {m} hm hdom => ?_⟩
    have hFsym : (A * C * Aᵀ)ᵀ = A * C * Aᵀ := by
      simp [Matrix.transpose_mul, hC, Matrix.mul_assoc]
    have hgersh : ∀ i : Fin M, m + ∑ j ∈ Finset.univ.erase i, |(A * C * Aᵀ) i j| ≤ (A * C * Aᵀ) i i := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j < i)]
      have hlt_filt : (Finset.univ.erase i).filter (fun j : Fin M => j < i) =
          Finset.univ.filter (fun j : Fin M => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      have hgt_filt : (Finset.univ.erase i).filter (fun j : Fin M => ¬ j < i) =
          Finset.univ.filter (fun j : Fin M => i < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1.symm, fun h => ⟨ne_of_gt h, not_lt.mpr h.le⟩⟩
      rw [hlt_filt, hgt_filt]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i), |(A * C * Aᵀ) i j| ≤
          triRowErr A C i * ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i), triRowL1 A j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hoff_lt i j (Finset.mem_filter.mp hj).2
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), |(A * C * Aᵀ) i j| ≤
          triRowL1 A i * ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), triRowErr A C j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hji_eq : (A * C * Aᵀ) i j = (A * C * Aᵀ) j i := congrFun (congrFun hFsym j) i
        rw [hji_eq, mul_comm]
        exact hoff_lt j i (Finset.mem_filter.mp hj).2
      linarith [hdom i, hdiag_lb i]
    have hfloor := triangularCongruence_gershgorin_posDef_and_operatorComparison_transfer.1
      (A * C * Aᵀ) m hFsym hgersh
    refine ⟨hfloor, fun i v hvi hv_hi => ?_⟩
    obtain ⟨x, _, hxi, hAx⟩ := backSubst_lowerTri A hb htri hdiag i v hv_hi
    have hcong : dotProduct v (C.mulVec v) = dotProduct x ((A * C * Aᵀ).mulVec x) := by
      rw [← hAx]
      have hv : Aᵀ.mulVec x = Matrix.vecMul x A := by
        ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      nth_rw 1 [hv]
      rw [← Matrix.dotProduct_mulVec x A (C.mulVec (Aᵀ.mulVec x)),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hx_sq : 1 / b ^ 2 ≤ ∑ k : Fin M, x k ^ 2 := by
      have h1 : x i ^ 2 ≤ ∑ k : Fin M, x k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
      rw [hxi, hvi, div_pow, one_pow] at h1
      exact h1
    rw [hcong]
    calc m / b ^ 2 = m * (1 / b ^ 2) := by ring
      _ ≤ m * ∑ k : Fin M, x k ^ 2 := mul_le_mul_of_nonneg_left hx_sq hm.le
      _ ≤ dotProduct x ((A * C * Aᵀ).mulVec x) := hfloor x
  · dsimp only
    exact fun T_true hT v => intervalToeplitz_debit_le c er D_cap her hcap T_true hT v
  · exact cayley_unit_circle_identities t
  · exact cayley_toeplitz_lag_form M c t
  · unfold cayleyX cayleyY; norm_num

-- ============================================================================
-- THEOREM 3: BATCH 23 CONSTANT-`w` NESTING & NEGATIVE-WITNESS DIAMETER BARRIER
-- ============================================================================

/-- **Theorem 3 (`GRH60d.3`): Batch 23 Constant-`w` Principal-Section Nesting, Zero-Extension
    Monotonicity & Negative-Witness Diameter Barrier.** -/
theorem batch23_constantWidth_principalNesting_zeroExtension_and_diameterBarrier :
    (∀ {w : ℝ}, 0 < w → ∀ {R : ℝ → ℝ}, (∀ u : ℝ, 3 * w ≤ |u| → R u = 0) →
      ∀ (χZ : ℕ → ℂ) (M j n : ℕ), j < M →
      Real.exp (w * ((M + 2 : ℕ) : ℝ)) ≤ (n : ℝ) →
      primePowerWeilTerm χZ (lagWeilKernel w R j) n = 0) ∧
    (∀ {w : ℝ}, 0 < w → ∀ {R : ℝ → ℝ}, (∀ u : ℝ, 3 * w ≤ |u| → R u = 0) →
      ∀ (χZ : ℕ → ℂ) (M H_M H' : ℕ),
      Real.exp (w * ((M + 2 : ℕ) : ℝ)) ≤ ((H_M + 1 : ℕ) : ℝ) → H_M ≤ H' →
      constantWidthWeilMatrix w R χZ M = constantWidthWeilTruncMatrix H_M w R χZ M ∧
      constantWidthWeilTruncMatrix H' w R χZ M = constantWidthWeilTruncMatrix H_M w R χZ M) ∧
    (∀ {w b_phi : ℝ} (R : ℝ → ℝ) (χZ : ℕ → ℂ) (s M : ℕ) (j k : Fin M),
      constantWidthWeilMatrix w R χZ (M + 1) j.castSucc k.castSucc =
        constantWidthWeilMatrix w R χZ M j k ∧
      toeplitzSymMatrix (M + 1) (coscaledToeplitzCoeffs w b_phi) j.castSucc k.castSucc =
        toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi) j k ∧
      coerciveWeilMetric w b_phi s (M + 1) j.castSucc k.castSucc =
        coerciveWeilMetric w b_phi s M j k) ∧
    (∀ {M N : ℕ} (hMN : M ≤ N) (W_N B_N : Matrix (Fin N) (Fin N) ℂ)
      (W_M B_M : Matrix (Fin M) (Fin M) ℂ),
      (∀ j k : Fin M, W_N (Fin.castLE hMN j) (Fin.castLE hMN k) = W_M j k) →
      (∀ j k : Fin M, B_N (Fin.castLE hMN j) (Fin.castLE hMN k) = B_M j k) →
      (∀ c : Fin M → ℂ, c ≠ 0 →
        zeroExtendVec hMN c ≠ 0 ∧
        genRayleigh W_N B_N (zeroExtendVec hMN c) = genRayleigh W_M B_M c) ∧
      (∀ r : ℝ,
        (∀ v : Fin N → ℂ, v ≠ 0 → r ≤ genRayleigh W_N B_N v) →
        (∀ c : Fin M → ℂ, c ≠ 0 → r ≤ genRayleigh W_M B_M c))) ∧
    (∀ {N m : ℕ} (hmN : m ≤ N) (W : Matrix (Fin N) (Fin N) ℂ),
      (∀ i₁ j₁ i₂ j₂ : Fin N, (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ) → W i₁ j₁ = W i₂ j₂) →
      (∀ c : Fin m → ℂ,
        0 ≤ (star c ⬝ᵥ (Matrix.of fun i j : Fin m =>
          W (Fin.castLE hmN i) (Fin.castLE hmN j)).mulVec c).re) →
      ∀ v : Fin N → ℂ, (star v ⬝ᵥ W.mulVec v).re < 0 →
        ∃ (hne : (Finset.univ.filter (fun i : Fin N => v i ≠ 0)).Nonempty),
          m ≤ ((Finset.univ.filter (fun i : Fin N => v i ≠ 0)).max' hne).1 -
            ((Finset.univ.filter (fun i : Fin N => v i ≠ 0)).min' hne).1) ∧
    (256 - 1 = 255 ∧ 3 * 4 * 3 * 3 = 108 ∧
     6 * (1 / 3 : ℚ) * (3 / 5 : ℚ) ^ 4 = 162 / 625 ∧
     6 * (3 / 8 : ℚ) * (3 / 5 : ℚ) ^ 6 = 6561 / 62500 ∧
     6 * (151 / 1260 : ℚ) * (3 / 5 : ℚ) ^ 8 = 330237 / 27343750 ∧
     6 * (8 / 15 : ℚ) * (3 / 5 : ℚ) ^ 4 = 1296 / 3125) := by
  refine ⟨fun {w} hw {R} hR χZ M j n hj hn => ?_, fun {w} hw {R} hR χZ M H_M H' hH hHH' => ?_,
    fun {w b_phi} R χZ s M j k => ?_, fun {M N} hMN W_N B_N W_M B_M hW hB => ?_,
    fun {N m} hmN W hToep hPSD v hv => ?_, by norm_num⟩
  · have hj_le : ((j + 3 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by lia : j + 3 ≤ M + 2)
    have hexp_le : Real.exp (w * ((j + 3 : ℕ) : ℝ)) ≤ Real.exp (w * ((M + 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_le hw.le)
    obtain ⟨h1, h2⟩ := lagWeilKernel_vanishes_above_w_j3 hw hR j (hexp_le.trans hn)
    unfold primePowerWeilTerm
    split_ifs <;> simp [h1, h2]
  · have hzero : ∀ j n : ℕ, j < M → H_M + 1 ≤ n →
        primePowerWeilTerm χZ (lagWeilKernel w R j) n = 0 := fun j n hj hn => by
      have hj_le : ((j + 3 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by lia : j + 3 ≤ M + 2)
      have hexp_le : Real.exp (w * ((j + 3 : ℕ) : ℝ)) ≤ (n : ℝ) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_le hw.le)).trans
          (hH.trans (by exact_mod_cast hn))
      obtain ⟨h1, h2⟩ := lagWeilKernel_vanishes_above_w_j3 hw hR j hexp_le
      unfold primePowerWeilTerm
      split_ifs <;> simp [h1, h2]
    have hM_bound : ∀ j k : Fin M, Int.natAbs ((j : ℤ) - (k : ℤ)) < M := fun j k => by
      rcases Int.natAbs_eq ((j : ℤ) - (k : ℤ)) with h1 | h1 <;> have := j.2 <;> have := k.2 <;> lia
    refine ⟨?_, ?_⟩
    · ext j k
      simp only [constantWidthWeilMatrix, constantWidthWeilTruncMatrix, Matrix.of_apply,
        primePowerWeilSum]
      exact tsum_eq_sum fun n hn =>
        hzero _ n (hM_bound j k) (by rw [Finset.mem_range, not_lt] at hn; exact hn)
    · ext j k
      simp only [constantWidthWeilTruncMatrix, Matrix.of_apply]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hHH')) fun n hn hnot => ?_
      rw [Finset.mem_range] at hn hnot
      exact hzero _ n (hM_bound j k) (by lia)
  · refine ⟨rfl, rfl, rfl⟩
  · have hext : ∀ c : Fin M → ℂ, c ≠ 0 →
        zeroExtendVec hMN c ≠ 0 ∧
        genRayleigh W_N B_N (zeroExtendVec hMN c) = genRayleigh W_M B_M c := fun c hc => by
      have hne : zeroExtendVec hMN c ≠ 0 := by
        intro h0; apply hc; ext j
        have hj := congrFun h0 (Fin.castLE hMN j)
        simp only [zeroExtendVec, Pi.zero_apply] at hj
        split_ifs at hj with hlt
        · exact hj
        · exact absurd j.2 hlt
      refine ⟨hne, ?_⟩
      unfold genRayleigh
      rw [zeroExtendVec_quad hMN c W_N W_M hW, zeroExtendVec_quad hMN c B_N B_M hB]
    exact ⟨hext, fun r hr c hc => by rw [← (hext c hc).2]; exact hr _ (hext c hc).1⟩
  · have hv0 : v ≠ 0 := fun h0 => by
      rw [h0, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re] at hv
      exact lt_irrefl 0 hv
    let supp : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => v i ≠ 0)
    have hne : supp.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨hne, ?_⟩
    by_contra hlt
    have hdiam : (supp.max' hne).1 - (supp.min' hne).1 < m := lt_of_not_ge hlt
    let i₀ : ℕ := (supp.min' hne).1
    have hsupp : ∀ j : Fin N, v j ≠ 0 → i₀ ≤ j.1 ∧ j.1 < i₀ + m := fun j hj => by
      have hj_mem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hmin : i₀ ≤ j.1 := Finset.min'_le supp j hj_mem
      have hmax : j.1 ≤ (supp.max' hne).1 := Finset.le_max' supp j hj_mem
      exact ⟨hmin, by lia⟩
    have hquad_eq := congrArg Complex.re (toeplitz_supp_shift_quad hmN W hToep v i₀ hsupp)
    linarith [hPSD (fun k : Fin m => if hk : i₀ + k.1 < N then v ⟨i₀ + k.1, hk⟩ else 0)]

end

#print axioms coerciveMetric_divW_rayleighScaling_kappaG_thetaWneg4_and_congruenceInvariance
#print axioms batch22_compressedTriangularGershgorin_schurPivot_intervalDebit_and_cayley085
#print axioms batch23_constantWidth_principalNesting_zeroExtension_and_diameterBarrier

end ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricNestingAndSchurPivotEngine
