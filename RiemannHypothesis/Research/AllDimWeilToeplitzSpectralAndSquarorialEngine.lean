module

public import RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
public import RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
public import RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
public import RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Primorial

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder NNReal ENNReal
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

@[expose] public section

/-!
# `GRH34` (Lane S3, Part 2): All-Dimension Weil Toeplitz Spectral Transfer & `30^2 = 900` Squarorial Bridge

Builds on `AllDimBochnerGershgorinToeplitzEngine`, `EFTGlobalWeilBasisAndTailEngine`,
`EFTGlobalWeilOperatorBisectionEngine`, and `UnitCircleLiGrowthCriterion` to establish:
1. **`RH-GUARD-25a`/`25b`/`25c` (`rhGuard25_gershgorin_nyquist_collapse_and_arch_exhaustion`):**
   Formalizes (a) Gershgorin diagonal-dominance breakdown (`α = 1/2, Δt = 1, M = 4`) vs. all-`M`
   Bochner `PosDef`, (b) super-exponential Nyquist collapse `gaborBochnerRayleighFloor α Δt → 0` as
   `Δt → 0+`, and (c) Archimedean floor exhaustion on `W = A_arch - W_prime` across indefinite-origin,
   `rayleighLossRatio > 1`, and Nyquist-collapsed regimes;
2. **All-Dimension `lcmAnchorB` Weil Transfer (`GRH26` & `GRH5`):**
   Prefix/tail decomposition `weilGramPrimeMatrix = weilGramPrimePrefixMatrix + weilGramPrimeTailMatrix`,
   dimension-uniform `gaborUniformSchurInf` Chebyshev-Abel tail operator bound, super-polynomial
   tail vanish as `B → ∞`, and direct all-`M` `PosDef` transfer via `rayleigh_margin_transfer_from_lcmAnchor_prefix`
   and `GRH5` (`TrueWeilExplicitFormulaContract` / `WeilExplicitPositivityContract`);
3. **Generalized Squarorial `(primorial B)^2` & `30^2 = 900` DFT Prime-Power Basis Bridge:**
   Zero DFT leakage on `{p, p^2 : p ≤ B}`, exact `L^2(ℤ/Aℤ)` pairwise harmonic orthogonality &
   residue equipartition (`{450, 300, 180, 225, 100, 36}` on `{2, 3, 5, 4, 9, 25}` at `900`), and
   direct bisection into `GRH26`/`GRH6`/`UnitCircleLiGrowthCriterion`.
-/

-- ============================================================================
-- SECTION 1: `RH-GUARD-25a/25b/25c` SPECTRAL & PRIME-SUBTRACTION GUARDRAILS
-- ============================================================================

/-- Rayleigh loss ratio `Re(cᴴ W_prime c) / Re(cᴴ A_arch c)`. -/
public noncomputable def rayleighLossRatio {M : ℕ} (A_arch W_prime : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) : ℝ :=
  (star c ⬝ᵥ W_prime.mulVec c).re / (star c ⬝ᵥ A_arch.mulVec c).re

/-- **Theorem 5 (`GRH34.5` — Formalized `RH-GUARD-25a`, `RH-GUARD-25b` & `RH-GUARD-25c`):**
    1. **`RH-GUARD-25a`:** At `α = 1/2, Δt = 1`, `α * Δt^2 ≤ log 3`, `gaborGeomGershgorinMargin (1/2) 1 < 0`,
       and `gershgorinRowMargin < 0` at `M = 4, j = 1`; yet for ALL `M : ℕ`, `gaborOverlapMatrix M (1/2) (fun j => j)`
       satisfies `gaborBochnerRayleighFloor (1/2) 1 > 0` and is strictly `PosDef`;
    2. **`RH-GUARD-25b`:** For all `α > 0`, `gaborBochnerRayleighFloor α Δt ≤ √(π/α) * (4α / π^2) * Δt`
       and `Tendsto (gaborBochnerRayleighFloor α) (𝓝[>] 0) (𝓝 0)`;
    3. **`RH-GUARD-25c`:** Rules out `(A_arch - W_prime).PosSemidef` in (i) indefinite `A_arch`,
       (ii) `1 < rayleighLossRatio`, and (iii) Nyquist-collapsed `Δt → 0+` below `c_prime > 0`. -/
public theorem rhGuard25_gershgorin_nyquist_collapse_and_arch_exhaustion :
    ((1 / 2 : ℝ) * 1 ^ 2 ≤ Real.log 3 ∧
      gaborGeomGershgorinMargin (1 / 2) 1 < 0 ∧
      gershgorinRowMargin ((gaborOverlapMatrix 4 (1 / 2) (fun j => (j : ℝ))).map Complex.ofReal) 1 < 0 ∧
      (∀ M : ℕ, 0 < gaborBochnerRayleighFloor (1 / 2) 1 ∧
        (gaborOverlapMatrix M (1 / 2) (fun j => (j : ℝ))).PosDef)) ∧
    (∀ {α : ℝ}, 0 < α →
      (∀ {Δt : ℝ}, 0 < Δt →
        gaborBochnerRayleighFloor α Δt ≤ Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) ∧
      Tendsto (gaborBochnerRayleighFloor α) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {M : ℕ} (A_arch W_prime : Matrix (Fin M) (Fin M) ℂ),
      ((∃ c : Fin M → ℂ, (star c ⬝ᵥ A_arch.mulVec c).re < 0 ∧
        0 ≤ (star c ⬝ᵥ W_prime.mulVec c).re) → ¬ (A_arch - W_prime).PosSemidef) ∧
      ((∃ c : Fin M → ℂ, 0 < (star c ⬝ᵥ A_arch.mulVec c).re ∧
        1 < rayleighLossRatio A_arch W_prime c) → ¬ (A_arch - W_prime).PosSemidef) ∧
      (∀ {α Δt c_prime : ℝ} (c : Fin M → ℂ), 0 < α → 0 < Δt → 0 < c_prime → c ≠ 0 →
        (star c ⬝ᵥ A_arch.mulVec c).re ≤ gaborBochnerRayleighFloor α Δt * (∑ j : Fin M, ‖c j‖ ^ 2) →
        c_prime * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W_prime.mulVec c).re →
        Δt < c_prime / (Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2)) →
        ¬ (A_arch - W_prime).PosSemidef)) := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_half : Real.exp (1 / 2) < (1.7 : ℝ) := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_neg_half : (1 / 1.7 : ℝ) < Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos (1 / 2))).mpr hexp_half
  have hln3 : (1 / 2 : ℝ) * 1 ^ 2 ≤ Real.log 3 :=
    Real.exp_le_exp.mp (by rw [Real.exp_log (by norm_num), show (1 / 2 : ℝ) * 1 ^ 2 = 1 / 2 by ring]; linarith)
  have hgeom_neg : gaborGeomGershgorinMargin (1 / 2) 1 < 0 := by
    unfold gaborGeomGershgorinMargin
    have hq_rew : Real.exp (-(1 / 2 : ℝ) * 1 ^ 2) = Real.exp (-(1 / 2)) := by congr 1; ring
    have hq_lt1 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [hq_rew, sub_lt_zero, one_lt_div (by linarith)]; linarith
  have hm4_neg : gershgorinRowMargin ((gaborOverlapMatrix 4 (1 / 2) (fun j => (j : ℝ))).map Complex.ofReal) 1 < 0 := by
    unfold gershgorinRowMargin gaborOverlapMatrix
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
    have he10 : (Finset.univ.erase (1 : Fin 4) : Finset (Fin 4)) = {0, 2, 3} := by ext k; fin_cases k <;> simp
    rw [he10, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [fun k : Fin 4 => abs_of_pos (Real.exp_pos (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - (k : ℝ)) ^ 2))]
    rw [show Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((0 : Fin 4) : ℝ)) ^ 2) = Real.exp (-(1 / 2)) by congr 1; norm_num,
      show Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((2 : Fin 4) : ℝ)) ^ 2) = Real.exp (-(1 / 2)) by congr 1; norm_num]
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((3 : Fin 4) : ℝ)) ^ 2)]
  have hboch_all : ∀ M : ℕ, 0 < gaborBochnerRayleighFloor (1 / 2) 1 ∧
      (gaborOverlapMatrix M (1 / 2) (fun j => (j : ℝ))).PosDef := fun M => by
    have hres := (allDim_gaborOverlap_bochner_posDef_and_rayleigh_floor (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.2.2 (by norm_num : (0 : ℝ) < 1) M 0
    rw [show (fun j : Fin M => (0 : ℝ) + (j : ℝ) * 1) = fun j : Fin M => (j : ℝ) from funext fun _ => by ring] at hres
    exact ⟨hres.1, hres.2.2.1⟩
  have hnyq : ∀ {α : ℝ}, 0 < α → (∀ {Δt : ℝ}, 0 < Δt →
      gaborBochnerRayleighFloor α Δt ≤ Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) ∧
      Tendsto (gaborBochnerRayleighFloor α) (𝓝[>] 0) (𝓝 0) := fun {α} hα => by
    have hle : ∀ {Δt : ℝ}, 0 < Δt → gaborBochnerRayleighFloor α Δt ≤ Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt := by
      intro Δt hΔ
      set x : ℝ := Real.pi ^ 2 / (4 * α * Δt ^ 2)
      have hx_pos : 0 < x := by dsimp only [x]; positivity [Real.pi_pos]
      have hexp_neg : Real.exp (-x) ≤ 1 / x := by
        rw [Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos _) hx_pos).mpr (by linarith [Real.add_one_le_exp x])
      unfold gaborBochnerRayleighFloor; rw [show -Real.pi ^ 2 / (4 * α * Δt ^ 2) = -x by dsimp only [x]; ring]
      refine (mul_le_mul_of_nonneg_left hexp_neg (by positivity)).trans_eq ?_
      rw [show 1 / x = (4 * α * Δt ^ 2) / Real.pi ^ 2 by dsimp only [x]; field_simp [Real.pi_pos.ne']]
      field_simp [Real.pi_pos.ne', hΔ.ne']
    have hzero : Tendsto (fun Δt : ℝ => Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2))
    exact ⟨hle, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (by filter_upwards [self_mem_nhdsWithin] with Δt hΔ; unfold gaborBochnerRayleighFloor; positivity [Real.pi_pos, Set.mem_Ioi.mp hΔ])
      (by filter_upwards [self_mem_nhdsWithin] with Δt hΔ; exact hle (Set.mem_Ioi.mp hΔ))⟩
  refine ⟨⟨hln3, hgeom_neg, hm4_neg, hboch_all⟩, @hnyq, fun {M} A_arch W_prime => ?_⟩
  have hneg_not_psd : ∀ c : Fin M → ℂ, (star c ⬝ᵥ (A_arch - W_prime).mulVec c).re < 0 → ¬ (A_arch - W_prime).PosSemidef :=
    fun c hc hpsd => by have hge := Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg c); rw [Complex.zero_re] at hge; linarith
  refine ⟨fun ⟨c, _, _⟩ => hneg_not_psd c (by rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; linarith),
    fun ⟨c, hA, hloss⟩ => hneg_not_psd c (by unfold rayleighLossRatio at hloss; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; linarith [(lt_div_iff₀ hA).mp hloss]),
    @fun α Δt c_prime c hα hΔ hcp hc hA hW hΔ_lt => ?_⟩
  have hc_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
    by_contra hle; push Not at hle
    exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun x _ => sq_nonneg ‖c x‖) (Finset.mem_univ j)).trans hle) (sq_nonneg _))))
  have hfl_lt : gaborBochnerRayleighFloor α Δt < c_prime := by
    have hK_pos : 0 < Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) := by positivity [Real.pi_pos]
    linarith [(@hnyq α hα).1 hΔ, (lt_div_iff₀ hK_pos).mp hΔ_lt]
  exact hneg_not_psd c (by rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; nlinarith)

-- ============================================================================
-- SECTION 2: ALL-DIMENSION `lcmAnchorB` WEIL RAYLEIGH MARGIN TRANSFER (`GRH26`/`GRH5`)
-- ============================================================================

/-- Finite prefix `[0, B + 1)` of the prime-power Weil matrix on `Fin N × Fin N`. -/
public noncomputable def weilGramPrimePrefixMatrix (B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ)
    (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => weilPrimeGramEntry (some (B + 1)) χZ α (t j) (t k)

/-- Infinite tail `[B + 1, ∞)` of the prime-power Weil matrix on `Fin N × Fin N`. -/
public noncomputable def weilGramPrimeTailMatrix (B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ)
    (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => primePowerWeilTail B χZ (weilBasisConvPair α (t j) (t k))

private lemma basisPair_summable_loc {α : ℝ} (hα : 0 < α) (tj tk : ℝ) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n‖) := by
  let u : ℂ := Complex.exp (-(((tj - tk : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)))
  let g₀ := shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1)
  have hrel : ∀ y : ℝ, weilBasisConvPair α tj tk y = u * g₀ y := fun y => by
    unfold weilBasisConvPair g₀ shiftedGaussianConv u; simp only [Finset.sum_singleton, map_one, one_mul, sub_self, sub_zero]; ring
  refine ((primePowerWeilSum_summable_and_6fact_bisection ({()} : Finset Unit) hα ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) χZ hχ).2.1.mul_left ‖u‖).congr fun n => ?_
  unfold primePowerWeilTerm; split_ifs with hss
  · rw [hrel (Real.log (n : ℝ)), hrel (-Real.log (n : ℝ))]; dsimp only [g₀]
    rw [show -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (χZ n * (u * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ))) +
      starRingEnd ℂ (χZ n) * (u * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) =
      u * (-((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (χZ n * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ)) +
      starRingEnd ℂ (χZ n) * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) by ring]; simp only [norm_mul]
  · simp

private lemma weilBasisPair_conj_symm {α : ℝ} (tj tk y : ℝ) :
    starRingEnd ℂ (weilBasisConvPair α tj tk y) = weilBasisConvPair α tj tk (-y) ∧ weilBasisConvPair α tk tj y = weilBasisConvPair α tj tk y :=
  ⟨by unfold weilBasisConvPair; simp only [map_mul, map_div₀, map_neg, map_pow, map_sub, map_ofNat, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring,
   by unfold weilBasisConvPair; congr 2 <;> [congr 2; congr 1] <;> push_cast <;> ring⟩

/-- Filtered infinite tail `[B + 1, ∞)` of the prime-power Weil matrix on `Fin N × Fin N`. -/
public noncomputable def weilGramFilteredTailMatrix (P : ℕ → Prop) (B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => ∑' n : ℕ, if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1)) else 0

private lemma weilTerm_conj_symm (α : ℝ) (χZ : ℕ → ℂ) (tj tk : ℝ) (n : ℕ) :
    starRingEnd ℂ (primePowerWeilTerm χZ (weilBasisConvPair α tk tj) n) = primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n := by
  unfold primePowerWeilTerm; split_ifs with hss
  · rw [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, map_add, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      (weilBasisPair_conj_symm tk tj _).1, (weilBasisPair_conj_symm tk tj _).1, neg_neg, (weilBasisPair_conj_symm tk tj _).2, (weilBasisPair_conj_symm tk tj _).2]; ring
  · simp

private lemma filteredTail_split_and_quad (P : ℕ → Prop) (B N : ℕ) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) {α : ℝ} (hα : 0 < α) (t : Fin N → ℝ) :
    weilGramPrimeTailMatrix B N χZ α t = weilGramFilteredTailMatrix P B N χZ α t + weilGramFilteredTailMatrix (fun m => ¬ P m) B N χZ α t ∧
    (weilGramFilteredTailMatrix P B N χZ α t).IsHermitian ∧ (weilGramFilteredTailMatrix (fun m => ¬ P m) B N χZ α t).IsHermitian ∧
    (∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramFilteredTailMatrix P B N χZ α t).mulVec c =
      ∑' n : ℕ, if P (n + (B + 1)) then primePowerWeilTerm χZ (multiFreqGaussianConv Finset.univ α t c) (n + (B + 1)) else 0) := by
  have hs_n : ∀ j k : Fin N, Summable (fun n : ℕ => ‖primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1))‖) :=
    fun j k => (summable_nat_add_iff (B + 1) (f := fun n => ‖primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n‖)).mpr (basisPair_summable_loc hα (t j) (t k) χZ hχ)
  have hsQ : ∀ (Q : ℕ → Prop) (j k : Fin N), Summable (fun n : ℕ => if Q (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1)) else 0) :=
    fun Q j k => Summable.of_norm_bounded (hs_n j k) fun n => by split_ifs <;> [exact le_rfl; simp [norm_nonneg]]
  have hh : ∀ Q : ℕ → Prop, (weilGramFilteredTailMatrix Q B N χZ α t).IsHermitian := fun Q => by
    ext j k; simp only [Matrix.conjTranspose_apply, weilGramFilteredTailMatrix, Matrix.of_apply]
    change starRingEnd ℂ (∑' n : ℕ, _) = ∑' n : ℕ, _; rw [Complex.conj_tsum]
    exact tsum_congr fun n => by split_ifs <;> [exact weilTerm_conj_symm α χZ _ _ _; simp]
  refine ⟨by ext j k; simp only [Matrix.add_apply, weilGramPrimeTailMatrix, weilGramFilteredTailMatrix, primePowerWeilTail, Matrix.of_apply]; rw [← (hsQ P j k).tsum_add (hsQ (fun m => ¬ P m) j k)]; exact tsum_congr fun n => by by_cases hp : P (n + (B + 1)) <;> simp [hp],
    hh P, hh _, fun c => ?_⟩
  have hs_m : ∀ k j : Fin N, Summable (fun n : ℕ => c k * starRingEnd ℂ (c j) * (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) else 0)) :=
    fun k j => (hsQ P k j).mul_left _
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : (∑ k : Fin N, ∑ j : Fin N, star (c j) * (weilGramFilteredTailMatrix P B N χZ α t j k * c k)) =
      ∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) * (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) else 0) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    unfold weilGramFilteredTailMatrix; simp only [Matrix.of_apply]; rw [← tsum_mul_right, ← tsum_mul_left]; refine tsum_congr fun n => ?_
    have hsym : (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1)) else 0) =
        (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) else 0) := by
      congr 1; unfold primePowerWeilTerm; split_ifs <;> simp [(weilBasisPair_conj_symm (t j) (t k) _).2]
    have hsc : star (c j) = starRingEnd ℂ (c j) := rfl; rw [hsym, hsc]; ring
  have h2 : (∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) * (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) else 0)) =
      ∑' n : ℕ, ∑ k : Fin N, ∑ j : Fin N, c k * starRingEnd ℂ (c j) * (if P (n + (B + 1)) then primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) else 0) := by
    simp_rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs_m _ j)]
    exact (Summable.tsum_finsetSum (s := Finset.univ) fun k _ => summable_sum fun j _ => hs_m k j).symm
  rw [h1, h2]; refine tsum_congr fun n => ?_; by_cases hp : P (n + (B + 1))
  · simp only [hp, ↓reduceIte]; unfold primePowerWeilTerm multiFreqGaussianConv; split_ifs with hss
    · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    · simp
  · simp [hp]

/-- **Theorem 6 (`GRH34.6` — All-Dimension Weil Prefix/Tail Split, Uniform `S_inf` Bound & Vanishing Tail):** -/
public theorem allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound :
    (∀ (B N : ℕ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ),
      weilGramPrimeMatrix N χZ α t = weilGramPrimePrefixMatrix B N χZ α t + weilGramPrimeTailMatrix B N χZ α t ∧
      (weilGramPrimePrefixMatrix B N χZ α t).IsHermitian ∧
      (weilGramPrimeTailMatrix B N χZ α t).IsHermitian ∧
      (∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeTailMatrix B N χZ α t).mulVec c =
        primePowerWeilTail B χZ (multiFreqGaussianConv Finset.univ α t c))) ∧
    (∀ {α Δt : ℝ}, 0 < α → 0 < Δt → ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ {B : ℕ}, 2 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      ∀ {N : ℕ} (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ c : Fin N → ℂ,
        ‖star c ⬝ᵥ (-weilGramPrimeTailMatrix B N χZ α t).mulVec c‖ ≤
          weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2)) ∧
    (∀ {α S_inf ε : ℝ}, 0 < α → 0 ≤ S_inf → 0 < ε →
      ∃ B₀ : ℕ, 2 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
        1 / 2 < α * Real.log (B : ℝ) ∧ weilTailChebyshevAbelBound α S_inf B < ε) := by
  have hsplit_all : ∀ (B N : ℕ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ),
      weilGramPrimeMatrix N χZ α t = weilGramPrimePrefixMatrix B N χZ α t + weilGramPrimeTailMatrix B N χZ α t ∧
      (weilGramPrimePrefixMatrix B N χZ α t).IsHermitian ∧
      (weilGramPrimeTailMatrix B N χZ α t).IsHermitian ∧
      (∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeTailMatrix B N χZ α t).mulVec c =
        primePowerWeilTail B χZ (multiFreqGaussianConv Finset.univ α t c)) := fun B N χZ hχ α hα t => by
    have hs_jk : ∀ j k : Fin N, Summable (fun n : ℕ => primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n) :=
      fun j k => Summable.of_norm (basisPair_summable_loc hα (t j) (t k) χZ hχ)
    have hdecomp : weilGramPrimeMatrix N χZ α t =
        weilGramPrimePrefixMatrix B N χZ α t + weilGramPrimeTailMatrix B N χZ α t := by
      ext j k; simp only [Matrix.add_apply, weilGramPrimeMatrix, weilGramPrimePrefixMatrix, weilGramPrimeTailMatrix,
        weilPrimeGramEntry, primePowerWeilSum, primePowerWeilTail, Matrix.of_apply]
      exact ((hs_jk j k).sum_add_tsum_nat_add (B + 1)).symm
    have hpref_herm : (weilGramPrimePrefixMatrix B N χZ α t).IsHermitian := by
      ext j k; simp only [Matrix.conjTranspose_apply, weilGramPrimePrefixMatrix, weilPrimeGramEntry, Matrix.of_apply]
      change starRingEnd ℂ (∑ n ∈ Finset.range (B + 1), _) = ∑ n ∈ Finset.range (B + 1), _
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ => weilTerm_conj_symm α χZ _ _ n
    have hft := filteredTail_split_and_quad (fun _ => True) B N χZ hχ hα t
    have heq_ft : weilGramFilteredTailMatrix (fun _ => True) B N χZ α t = weilGramPrimeTailMatrix B N χZ α t := by
      ext j k; simp [weilGramFilteredTailMatrix, weilGramPrimeTailMatrix, primePowerWeilTail]
    refine ⟨hdecomp, hpref_herm, heq_ft ▸ hft.2.1, fun c => ?_⟩
    rw [← heq_ft, hft.2.2.2 c]; simp [primePowerWeilTail]
  refine ⟨hsplit_all, ?_, ?_⟩
  · intro α Δt hα hΔ χZ hχ B hB hcond N t hsep c
    rw [Matrix.neg_mulVec, dotProduct_neg, norm_neg, (hsplit_all B N χZ hχ hα t).2.2.2 c]
    have htail_bd := ((multiFreqGaussianConv_l2_schur_bound hα t).2.2 χZ hχ hB hcond c).2
    have hS_le := (allDim_separatedGrid_gershgorin_and_uniform_schur (by positivity : 0 < 1 / (8 * α))
      hΔ t hsep).2.2.2 hα
    have habel_mono : weilTailChebyshevAbelBound α (schurRowBound α t) B ≤
        weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B := by
      unfold weilTailChebyshevAbelBound
      have hc1 : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      have hc2 : 0 ≤ 1 + 1 / (α * Real.log (B : ℝ) - 1 / 2) := by
        have hdp : 0 < α * Real.log (B : ℝ) - 1 / 2 := by linarith
        positivity
      have hfac : 0 ≤ (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α))) * (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) *
          Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1 (by positivity)) hc2) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hS_le hfac).trans_eq (by ring))
    exact htail_bd.trans (mul_le_mul_of_nonneg_right habel_mono (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro α S_inf ε hα hS hε
    set C : ℝ := (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) * (7 / 5)
    have hc1 : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hC_nn : 0 ≤ C := by positivity
    obtain ⟨B_exp, hB_exp⟩ := exists_nat_ge (Real.exp (3 / α))
    obtain ⟨B_eps, hB_eps⟩ := exists_nat_gt (C / ε)
    refine ⟨max 2 (max B_exp B_eps), le_max_left _ _, fun B hB => ?_⟩
    have hB2 : 2 ≤ B := le_trans (le_max_left _ _) hB
    have hBe1 : Real.exp (3 / α) ≤ (B : ℝ) := hB_exp.trans (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB))
    have hBe2 : C / ε < (B : ℝ) := hB_eps.trans_le (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by lia : 0 < B)
    have hlog3 : 3 / α ≤ Real.log (B : ℝ) := by rw [← Real.exp_le_exp, Real.exp_log hB_pos]; exact hBe1
    have halog : 3 ≤ α * Real.log (B : ℝ) := (div_le_iff₀ hα).mp hlog3 |>.trans_eq (by ring)
    have hcond : 1 / 2 < α * Real.log (B : ℝ) := by linarith
    have hdecay := (primePowerWeilTail_elem_and_chebyshev_abel_bounds hα (fun _ => 0) (fun _ => by simp) (fun _ => 0) hB2).2.2.2.2 1 (by convert hBe1 using 2; ring)
    rw [Real.rpow_one] at hdecay
    have hsq_le : Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2) ≤ (B : ℝ)⁻¹ :=
      (le_div_iff₀ hB_pos).mpr (by rw [mul_comm]; exact hdecay) |>.trans_eq (one_div (B : ℝ))
    have hbr_le : 1 + 1 / (α * Real.log (B : ℝ) - 1 / 2) ≤ 7 / 5 := by have h2 : 1 / (α * Real.log (B : ℝ) - 1 / 2) ≤ 2 / 5 := (div_le_iff₀ (by linarith)).mpr (by linarith); linarith
    have hbd : weilTailChebyshevAbelBound α S_inf B ≤ C * (B : ℝ)⁻¹ := by
      unfold weilTailChebyshevAbelBound
      have h1 : (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) * (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) ≤ C :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)
      exact (le_of_eq (by ring)).trans (mul_le_mul h1 hsq_le (by positivity) hC_nn)
    have hC_lt : C * (B : ℝ)⁻¹ < ε := by rw [← div_eq_mul_inv, div_lt_iff₀ hB_pos]; linarith [(div_lt_iff₀ hε).mp hBe2]
    exact ⟨hcond, lt_of_le_of_lt hbd hC_lt⟩

/-- **Theorem 7 (`GRH34.7` — Direct All-Dimension Rayleigh Margin Transfer into `GRH26` & `GRH5`):**
    1. Fixed-cutoff transfer across ALL `N : ℕ`: `W = A_arch - weilGramPrimeMatrix N χZ α t` is `PosDef`
       with strictly positive eigenvalues whenever `A_arch - W_prefix(B+1)` has Rayleigh floor `lmin` exceeding
       `weilTailChebyshevAbelBound α (gaborUniformSchurInf (1/(8α)) Δt) B`;
    2. **All-Dimension `lcmAnchorB b` Asymptotic Closure:** Given a uniform-cutoff margin `lmin > 0` across ALL
       `N : ℕ`, a single dimension-independent `b*` (`B = lcmAnchorB b*`) yields `PosDef` for ALL `N : ℕ`;
    3. **`GRH5` Weld:** Critical-line zero-sum match discharges `TrueWeilExplicitFormulaContract` &
       `WeilExplicitPositivityContract` alongside all-`N` `multiFreqZeroGramMatrix` `PosSemidef`. -/
public theorem allDim_weil_rayleigh_margin_transfer_to_posDef_and_grh5 :
    (∀ {N : ℕ} {α Δt lmin : ℝ}, 0 < α → 0 < Δt → 0 < lmin →
      ∀ (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ (A_arch : Matrix (Fin N) (Fin N) ℂ), A_arch.IsHermitian →
      ∀ {B : ℕ}, 2 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      (∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (A_arch - weilGramPrimePrefixMatrix B N χZ α t).mulVec c).re) →
      weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < lmin →
      let W := A_arch - weilGramPrimeMatrix N χZ α t
      ∃ hHerm : W.IsHermitian,
        (∀ c : Fin N → ℂ, (lmin - weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B) *
          (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W.mulVec c).re) ∧
        W.PosDef ∧ ∀ i : Fin N, 0 < hHerm.eigenvalues i) ∧
    (∀ {α Δt lmin : ℝ}, 0 < α → 0 < Δt → 0 < lmin →
      ∀ (t : ∀ N : ℕ, Fin N → ℝ), (∀ N : ℕ, ∀ j k : Fin N, j ≠ k → Δt ≤ |t N j - t N k|) →
      ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ (A_arch : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ), (∀ N : ℕ, (A_arch N).IsHermitian) →
      ∀ (b₀ : ℕ), 2 ≤ b₀ →
      (∀ b : ℕ, b₀ ≤ b → ∀ N : ℕ, ∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (A_arch N - weilGramPrimePrefixMatrix (lcmAnchorB b) N χZ α (t N)).mulVec c).re) →
      ∃ b_star : ℕ, b₀ ≤ b_star ∧
        ∀ N : ℕ,
          let W := A_arch N - weilGramPrimeMatrix N χZ α (t N)
          ∃ hHerm : W.IsHermitian, W.PosDef ∧ ∀ i : Fin N, 0 < hHerm.eigenvalues i) ∧
    (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ),
      (∀ k : ℕ, (ρ k).re = 1 / 2) →
      (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
        Q_weil f = ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) →
      TrueWeilExplicitFormulaContract Q_weil
        (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
      WeilExplicitPositivityContract Q_weil ∧
      (∀ (N : ℕ) (tN : Fin N → ℝ) (Z : Finset ℂ), (∀ z ∈ Z, z.re = 0) →
        (multiFreqZeroGramMatrix N α tN Z).PosSemidef)) := by
  have hfixed : ∀ {N : ℕ} {α Δt lmin : ℝ}, 0 < α → 0 < Δt → 0 < lmin →
      ∀ (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ (A_arch : Matrix (Fin N) (Fin N) ℂ), A_arch.IsHermitian →
      ∀ {B : ℕ}, 2 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      (∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (A_arch - weilGramPrimePrefixMatrix B N χZ α t).mulVec c).re) →
      weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < lmin →
      let W := A_arch - weilGramPrimeMatrix N χZ α t
      ∃ hHerm : W.IsHermitian,
        (∀ c : Fin N → ℂ, (lmin - weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B) *
          (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W.mulVec c).re) ∧
        W.PosDef ∧ ∀ i : Fin N, 0 < hHerm.eigenvalues i := by
    intro N α Δt lmin hα hΔ hlmin t hsep χZ hχ A_arch hA B hB hcond hpref hgap; dsimp only
    have hsplit := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 B N χZ hχ hα t
    have hW_eq : A_arch - weilGramPrimeMatrix N χZ α t = (A_arch - weilGramPrimePrefixMatrix B N χZ α t) + (-weilGramPrimeTailMatrix B N χZ α t) := by rw [hsplit.1]; abel
    have hHerm_sum : ((A_arch - weilGramPrimePrefixMatrix B N χZ α t) + (-weilGramPrimeTailMatrix B N χZ α t)).IsHermitian := by
      rw [← hW_eq]; exact hA.sub (hsplit.1 ▸ hsplit.2.1.add hsplit.2.2.1)
    have htail_bd := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.2.1 hα hΔ χZ hχ hB hcond t hsep
    have htrans := rayleigh_margin_transfer_from_lcmAnchor_prefix.2.2.1 (A_arch - weilGramPrimePrefixMatrix B N χZ α t) (-weilGramPrimeTailMatrix B N χZ α t)
      hHerm_sum hlmin hgap hpref htail_bd
    rw [hW_eq]; exact ⟨hHerm_sum, htrans⟩
  refine ⟨@hfixed, ?_, ?_⟩
  · intro α Δt lmin hα hΔ hlmin t hsep χZ hχ A_arch hA b₀ hb₀ hpref
    set S_inf : ℝ := gaborUniformSchurInf (1 / (8 * α)) Δt
    have hS_nn : 0 ≤ S_inf := by
      have ha' : 0 < 1 / (8 * α) := by positivity
      have hq1 : Real.exp (-(1 / (8 * α)) * Δt ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hΔ])
      unfold S_inf gaborUniformSchurInf; exact div_nonneg (by linarith [Real.exp_pos (-(1 / (8 * α)) * Δt ^ 2)]) (by linarith)
    obtain ⟨B₀, _, hB₀⟩ := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.2.2 hα hS_nn hlmin
    set b_star : ℕ := max b₀ B₀; have hb_ge0 : b₀ ≤ b_star := le_max_left _ _
    have hb_dvd : b_star ∣ lcmAnchorB b_star := Finset.dvd_lcm (s := Finset.Icc 1 b_star) (f := id)
      (Finset.mem_Icc.mpr ⟨(by norm_num : 1 ≤ 2).trans (hb₀.trans hb_ge0), le_rfl⟩)
    obtain ⟨hcond, htail_lt⟩ := hB₀ (lcmAnchorB b_star) ((le_max_right b₀ B₀).trans (Nat.le_of_dvd (Nat.lcmUpto_pos b_star) hb_dvd))
    refine ⟨b_star, hb_ge0, fun N => by
      obtain ⟨hHerm, _, hpd, heig⟩ := hfixed hα hΔ hlmin (t N) (hsep N) χZ hχ (A_arch N) (hA N)
        (hb₀.trans (hb_ge0.trans (Nat.le_of_dvd (Nat.lcmUpto_pos b_star) hb_dvd))) hcond (hpref b_star hb_ge0 N) htail_lt
      exact ⟨hHerm, hpd, heig⟩⟩
  · intro N_cut α hα t₀ ρ m Q_weil hcrit hid
    have hcon := rayleigh_margin_transfer_from_lcmAnchor_prefix.2.2.2 N_cut hα t₀ ρ m Q_weil hcrit hid
    exact ⟨hcon.1, hcon.2, fun N tN Z hZ => (multiFreqGaussian_fourier_conv_parseval_and_critical_psd Finset.univ hα tN (fun _ => 1)).2.2.2.2 N tN Z hZ |>.2⟩

-- ============================================================================
-- SECTION 3: GENERALIZED SQUARORIAL & `30^2 = 900` DFT PRIME-POWER BASIS BRIDGE
-- ============================================================================

/-- Primorial anchor `P_B = ∏_{p ≤ B prime} p` (`primorialAnchorB 5 = 30`). -/
public def primorialAnchorB (B : ℕ) : ℕ := _root_.primorial B

/-- Squarorial anchor `P_B^2` (`squarorialAnchorB 5 = 900`, `7 ↦ 44100`). -/
public def squarorialAnchorB (B : ℕ) : ℕ := (_root_.primorial B) ^ 2

/-- Discrete DFT harmonic `m ↦ exp(2π i m / d)`. -/
public noncomputable def dftHarmonicVector (d m : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (d : ℂ))

private lemma exp_two_pi_mul_I_sub_ne_one {A k : ℕ} (hk_pos : 0 < k) (hk_lt : k < A) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ)) ≠ 1 := fun heq => by
  have hA_pos : 0 < A := lt_trans hk_pos hk_lt
  rw [show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ)) =
    Complex.exp (((2 * Real.pi * (k : ℝ) / (A : ℝ) : ℝ) : ℂ) * Complex.I) from by congr 1; push_cast; ring, Complex.exp_ofReal_mul_I] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, Complex.one_re] at hre
  have hθ_pos : 0 < 2 * Real.pi * (k : ℝ) / (A : ℝ) := by positivity [Real.pi_pos]
  have hθ_lt : 2 * Real.pi * (k : ℝ) / (A : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (A : ℝ))]
    have hkA : (k : ℝ) < (A : ℝ) := by exact_mod_cast hk_lt
    nlinarith [Real.pi_pos]
  by_cases hpi : 2 * Real.pi * (k : ℝ) / (A : ℝ) ≤ Real.pi
  · linarith [Real.cos_zero ▸ Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨hθ_pos.le, hpi⟩) hθ_pos]
  · push Not at hpi; set φ : ℝ := 2 * Real.pi - 2 * Real.pi * (k : ℝ) / (A : ℝ)
    have hφ0 : 0 < φ := by dsimp only [φ]; linarith
    have hφpi : φ ≤ Real.pi := by dsimp only [φ]; linarith
    linarith [Real.cos_zero ▸ (Real.cos_two_pi_sub (2 * Real.pi * (k : ℝ) / (A : ℝ))) ▸
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨hφ0.le, hφpi⟩) hφ0]

private lemma dft_sum_zero_of_root {A : ℕ} {r : ℂ} (hrA : r ^ A = 1) (hr1 : r ≠ 1) :
    ∑ m ∈ Finset.range A, r ^ m = 0 :=
  (mul_eq_zero.mp ((geom_sum_mul r A).trans (sub_eq_zero.mpr hrA))).resolve_right (sub_ne_zero.mpr hr1)

/-- **Theorem 8 (`GRH34.8` — Generalized Primorial-Squarorial DFT Orthogonality & `30^2 = 900` Weil Bridge):**
    1. **Generalized Squarorial Family:** For EVERY `B : ℕ` and EVERY prime `p ≤ B`, BOTH `p` and `p ^ 2`
       divide `squarorialAnchorB B` and yield zero DFT leakage on `[0, squarorialAnchorB B)`;
    2. **Exact `L^2(ℤ/Aℤ)` Pairwise Harmonic Orthogonality & Equipartition:** For ANY `A ≥ 1` and ANY
       divisors `d₁, d₂ ≥ 2` of `A`, `∑_{m < A} φ d₁ m * conj(φ d₂ m) = if d₁ = d₂ then A else 0`,
       and every residue class `m % d = r` (`r < d`) in `Finset.range A` has exact size `A / d`;
    3. **Squarorial `30^2 = 900` Concrete Basis Bridge:** `squarorialAnchorB 5 = squarorial30Anchor = 900`,
       `lcmAnchorB 5 = 60 ∣ 900`, and exact equipartition `{450, 300, 180, 225, 100, 36}` on `{2, 3, 5, 4, 9, 25}`;
    4. **Direct `GRH26` / `GRH6` / `GRH2b` Weld:** `weilGramPrimeMatrix` bisects cleanly at `900` (`B = 899`)
       and `RiemannHypothesisTarget` / `GeneralizedRiemannHypothesisTarget` match `900`-bisected `limsup ≤ 1`. -/
public theorem generalized_squarorial_dft_orthogonality_and_900_weil_bridge :
    (∀ (B p : ℕ), p.Prime → p ≤ B →
      p ∣ squarorialAnchorB B ∧ p ^ 2 ∣ squarorialAnchorB B ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector p m = 0) ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector (p ^ 2) m = 0)) ∧
    (∀ {A d₁ d₂ : ℕ}, 1 ≤ A → 2 ≤ d₁ → 2 ≤ d₂ → d₁ ∣ A → d₂ ∣ A →
      ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₂ m) =
        if d₁ = d₂ then (A : ℂ) else 0) ∧
    (∀ {A d r : ℕ}, 1 ≤ d → d ∣ A → r < d →
      ((Finset.range A).filter (fun m => m % d = r)).card = A / d) ∧
    (squarorialAnchorB 2 = 4 ∧ squarorialAnchorB 3 = 36 ∧
      squarorialAnchorB 5 = squarorial30Anchor ∧ squarorial30Anchor = 900 ∧
      lcmAnchorB 5 ∣ squarorial30Anchor ∧
      ((Finset.range 900).filter (fun m => m % 2 = 0)).card = 450 ∧
      ((Finset.range 900).filter (fun m => m % 3 = 0)).card = 300 ∧
      ((Finset.range 900).filter (fun m => m % 5 = 0)).card = 180 ∧
      ((Finset.range 900).filter (fun m => m % 4 = 0)).card = 225 ∧
      ((Finset.range 900).filter (fun m => m % 9 = 0)).card = 100 ∧
      ((Finset.range 900).filter (fun m => m % 25 = 0)).card = 36) ∧
    ((∀ (N : ℕ) {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
        weilGramPrimeMatrix N χZ α t =
          weilGramPrimePrefixMatrix 899 N χZ α t + weilGramPrimeTailMatrix 899 N χZ α t) ∧
      (RiemannHypothesisTarget ↔
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1) ∧
      (GeneralizedRiemannHypothesisTarget ↔
        (∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1) ∧
        (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
          ∀ δ : ℝ, 0 < δ →
            limsup (fun n : ℕ =>
              ((‖primeLaguerrePrefixAnchor squarorial30Anchor (fun m => χ m) δ n +
                  primeLaguerreWaveAnchor squarorial30Anchor (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
              atTop ≤ 1))) := by
  have hdft_eq : ∀ d m : ℕ, dftHarmonicVector d m = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m := fun d m => by
    unfold dftHarmonicVector; rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hgen : ∀ (B p : ℕ), p.Prime → p ≤ B → p ∣ squarorialAnchorB B ∧ p ^ 2 ∣ squarorialAnchorB B ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector p m = 0) ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector (p ^ 2) m = 0) := fun B p hp hpB => by
    have hp_dvd_P : p ∣ _root_.primorial B := by unfold _root_.primorial; exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp⟩)
    have hp_dvd_S : p ∣ squarorialAnchorB B := dvd_trans hp_dvd_P (by unfold squarorialAnchorB; rw [sq]; exact dvd_mul_right _ _)
    have hp2_dvd_S : p ^ 2 ∣ squarorialAnchorB B := by unfold squarorialAnchorB; exact pow_dvd_pow_of_dvd hp_dvd_P 2
    simp_rw [hdft_eq]
    exact ⟨hp_dvd_S, hp2_dvd_S, (bisected_anchor_dft_orthogonality hp.two_le hp_dvd_S).2.2, (bisected_anchor_dft_orthogonality (by nlinarith [hp.two_le]) hp2_dvd_S).2.2⟩
  have hortho : ∀ {A d₁ d₂ : ℕ}, 1 ≤ A → 2 ≤ d₁ → 2 ≤ d₂ → d₁ ∣ A → d₂ ∣ A →
      ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₂ m) = if d₁ = d₂ then (A : ℂ) else 0 := by
    intro A d₁ d₂ hA hd1 hd2 h1d h2d; have hA_ne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hconj : ∀ m : ℕ, starRingEnd ℂ (dftHarmonicVector d₂ m) = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (d₂ : ℂ))) := fun m => by
      unfold dftHarmonicVector; rw [← Complex.exp_conj]; congr 1
      rw [map_div₀, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, Complex.conj_natCast, map_ofNat]; ring
    by_cases heq : d₁ = d₂
    · subst heq; simp only [↓reduceIte]
      have hs : ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₁ m) = ∑ _ ∈ Finset.range A, (1 : ℂ) :=
        Finset.sum_congr rfl fun m _ => by rw [hconj m]; unfold dftHarmonicVector; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hs]; simp
    · simp only [heq, ↓reduceIte]; set a₁ := A / d₁; set a₂ := A / d₂
      have ha1_mul : d₁ * a₁ = A := Nat.mul_div_cancel' h1d; have ha2_mul : d₂ * a₂ = A := Nat.mul_div_cancel' h2d
      have ha1_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd hA h1d) (by lia); have ha2_pos : 0 < a₂ := Nat.div_pos (Nat.le_of_dvd hA h2d) (by lia)
      have ha_ne : a₁ ≠ a₂ := fun ha => heq (Nat.eq_of_mul_eq_mul_right ha1_pos (ha1_mul.trans (ha2_mul.symm.trans (by rw [ha]))))
      have hd_eq : ∀ {d a : ℕ}, 2 ≤ d → d * a = A → (d : ℂ)⁻¹ = (a : ℂ) / (A : ℂ) := fun {d a} hd hda => by
        have hdn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia); have hmc : (d : ℂ) * (a : ℂ) = (A : ℂ) := by exact_mod_cast hda
        field_simp [hdn, hA_ne]; linear_combination -hmc
      have hroot : ∀ {k : ℕ}, 0 < k → k < A → ∑ m ∈ Finset.range A, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ))) ^ m = 0 := fun {k} hk1 hk2 => by
        have harg : (A : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hA_ne]
        exact dft_sum_zero_of_root (by rw [← Complex.exp_natCast_mul, harg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]) (exp_two_pi_mul_I_sub_ne_one hk1 hk2)
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have h0 := congrArg (starRingEnd ℂ) (hroot (by lia : 0 < a₂ - a₁) ((Nat.sub_le a₂ a₁).trans_lt (by nlinarith [ha2_mul, hd2, ha2_pos])))
        rw [map_sum, map_zero] at h0; simp only [map_pow] at h0
        refine (Finset.sum_congr rfl fun m _ => ?_).trans h0
        rw [hconj m]; unfold dftHarmonicVector; rw [← Complex.exp_add, ← map_pow (starRingEnd ℂ), ← Complex.exp_natCast_mul, ← Complex.exp_conj]; congr 1
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, map_ofNat]
        rw [div_eq_mul_inv, div_eq_mul_inv, hd_eq hd1 ha1_mul, hd_eq hd2 ha2_mul, Nat.cast_sub (le_of_lt hlt)]; ring
      · refine (Finset.sum_congr rfl fun m _ => ?_).trans (hroot (by lia : 0 < a₁ - a₂) ((Nat.sub_le a₁ a₂).trans_lt (by nlinarith [ha1_mul, hd1, ha1_pos])))
        rw [hconj m]; unfold dftHarmonicVector; rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1
        rw [div_eq_mul_inv, div_eq_mul_inv, hd_eq hd1 ha1_mul, hd_eq hd2 ha2_mul, Nat.cast_sub (le_of_lt hgt)]; ring
  have hequi : ∀ {A d r : ℕ}, 1 ≤ d → d ∣ A → r < d → ((Finset.range A).filter (fun m => m % d = r)).card = A / d := fun {A d r} hd hdvd hr => by
    rw [← Finset.card_range (A / d)]; refine Finset.card_nbij (fun m => m / d)
      (fun m hm => by rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact hm.1))))
      (fun a ha b hb hab => by rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hab; rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, hab, ha.2, hb.2])
      (fun q hq => by rw [Finset.mem_coe, Finset.mem_range] at hq; refine ⟨d * q + r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩), by dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]⟩; have hmul := Nat.mul_div_cancel' hdvd; have hq1 : q + 1 ≤ A / d := hq; nlinarith)
  have hconc : squarorialAnchorB 2 = 4 ∧ squarorialAnchorB 3 = 36 ∧ squarorialAnchorB 5 = squarorial30Anchor ∧ squarorial30Anchor = 900 ∧
      lcmAnchorB 5 ∣ squarorial30Anchor ∧ ((Finset.range 900).filter (fun m => m % 2 = 0)).card = 450 ∧ ((Finset.range 900).filter (fun m => m % 3 = 0)).card = 300 ∧
      ((Finset.range 900).filter (fun m => m % 5 = 0)).card = 180 ∧ ((Finset.range 900).filter (fun m => m % 4 = 0)).card = 225 ∧
      ((Finset.range 900).filter (fun m => m % 9 = 0)).card = 100 ∧ ((Finset.range 900).filter (fun m => m % 25 = 0)).card = 36 := by
    have hpr_lt : ∀ b ≤ 6, ∀ x ∈ (Finset.range b).filter Nat.Prime, x ∈ ({2, 3, 5} : Finset ℕ) := fun b hb x hx => by
      have hx' := Finset.mem_filter.mp hx; have h2 := hx'.2.two_le; have hne4 : x ≠ 4 := fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hx'.2)
      have hx_lt := Finset.mem_range.mp hx'.1; simp only [Finset.mem_insert, Finset.mem_singleton]; lia
    have hp2 : _root_.primorial 2 = 2 := by unfold _root_.primorial; rw [show (Finset.range 3).filter Nat.Prime = {2} from Finset.Subset.antisymm (fun x hx => by have := hpr_lt 3 (by norm_num) x hx; have := (Finset.mem_filter.mp hx).1; simp_all [Finset.mem_range]; lia) (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_two⟩), Finset.prod_singleton]
    have hp3 : _root_.primorial 3 = 6 := by unfold _root_.primorial; rw [show (Finset.range 4).filter Nat.Prime = {2, 3} from Finset.Subset.antisymm (fun x hx => by have := hpr_lt 4 (by norm_num) x hx; have := (Finset.mem_filter.mp hx).1; simp_all [Finset.mem_range]; lia) (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | h; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_two⟩; rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_three⟩), Finset.prod_pair (by norm_num)]; norm_num
    have hp5 : _root_.primorial 5 = 30 := by unfold _root_.primorial; rw [show (Finset.range 6).filter Nat.Prime = {2, 3, 5} from Finset.Subset.antisymm (hpr_lt 6 le_rfl) (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx'; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_two⟩; rcases Finset.mem_insert.mp hx' with rfl | hx''; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_three⟩; rw [Finset.mem_singleton.mp hx'']; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩), Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]; norm_num
    have hL5_dvd : lcmAnchorB 5 ∣ squarorial30Anchor := by
      unfold lcmAnchorB Nat.lcmUpto squarorial30Anchor; refine Finset.lcm_dvd fun x hx => ?_; have := Finset.mem_Icc.mp hx; rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by lia) with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨by unfold squarorialAnchorB; rw [hp2]; norm_num, by unfold squarorialAnchorB; rw [hp3]; norm_num, by unfold squarorialAnchorB squarorial30Anchor; rw [hp5]; norm_num, rfl, hL5_dvd,
      hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num),
      hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num)⟩
  refine ⟨hgen, @hortho, @hequi, hconc, fun N {α} hα t χZ hχ =>
    (allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 899 N χZ hχ hα t).1,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.1,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.2⟩

-- ============================================================================
-- SECTION 4: `GRH36` — CASCADE C NATIVE CHEBYSHEV, `GRH8` DEPTH SPLIT & WHEEL TAIL
-- ============================================================================

public noncomputable def weilGramDepth1TailMatrix (B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  weilGramFilteredTailMatrix Nat.Prime B N χZ α t
public noncomputable def weilGramDepthGe2TailMatrix (B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  weilGramFilteredTailMatrix (fun m => ¬ Nat.Prime m) B N χZ α t
public noncomputable def weilTailGrh8Depth1Bound (α A_norm : ℝ) (B : ℕ) : ℝ :=
  weilTailChebyshevAbelBoundWith (Real.log 4) 0 α A_norm B
public noncomputable def weilTailGrh8DepthGe2Bound (α A_norm : ℝ) (B : ℕ) : ℝ :=
  weilTailChebyshevAbelBoundWith (Real.log (B : ℝ) / Real.sqrt (B : ℝ)) 0 α A_norm B
public noncomputable def weilGramCoprimeTailMatrix (W B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  weilGramFilteredTailMatrix (fun m => Nat.Coprime m W) B N χZ α t
public noncomputable def weilGramWheelDivTailMatrix (W B N : ℕ) (χZ : ℕ → ℂ) (α : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  weilGramFilteredTailMatrix (fun m => ¬ Nat.Coprime m W) B N χZ α t
public noncomputable def weilTailElemWheelCoprimeBound (α Cg : ℝ) (W B : ℕ) : ℝ :=
  2 * Cg * (((W.totient : ℝ) + ((W.totient : ℝ) / (W : ℝ)) * ((B + 1 : ℝ) / (α * Real.log (B + 1 : ℝ) - 1 / 2 - 1 / Real.log (B + 1 : ℝ))))) *
    (Real.log (B + 1 : ℝ) / Real.sqrt (B + 1 : ℝ)) * Real.exp (-(α / 2) * (Real.log (B + 1 : ℝ)) ^ 2)
public noncomputable def weilTailWheelDivBound (α Cg : ℝ) (W B : ℕ) : ℝ :=
  (4 * Cg * (∑ p ∈ W.primeFactors, Real.log (p : ℝ))) / Real.sqrt (B + 1 : ℝ) * Real.exp (-(α / 2) * (Real.log (B + 1 : ℝ)) ^ 2)

private theorem gaborUniformSchurInf_pos {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) : 0 < gaborUniformSchurInf (1 / (8 * α)) Δt := by
  have hq1 : Real.exp (-(1 / (8 * α)) * Δt ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_pos hΔ))
  unfold gaborUniformSchurInf; exact div_pos (by linarith [Real.exp_pos (-(1 / (8 * α)) * Δt ^ 2)]) (by linarith)

private theorem multiFreq_schur_gauss_gb {N : ℕ} {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (t : Fin N → ℝ)
    (hsep : ∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) (c : Fin N → ℂ) (n : ℕ) :
    ‖multiFreqGaussianConv Finset.univ α t c (Real.log (n : ℝ))‖ ≤
      Real.sqrt (Real.pi / (2 * α)) * (gaborUniformSchurInf (1 / (8 * α)) Δt * ∑ j : Fin N, ‖c j‖ ^ 2) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
    ‖multiFreqGaussianConv Finset.univ α t c (-Real.log (n : ℝ))‖ ≤
      Real.sqrt (Real.pi / (2 * α)) * (gaborUniformSchurInf (1 / (8 * α)) Δt * ∑ j : Fin N, ‖c j‖ ^ 2) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) := by
  have hS := (allDim_separatedGrid_gershgorin_and_uniform_schur (by positivity : 0 < 1 / (8 * α)) hΔ t hsep).2.2.2 hα
  have hL2 := (multiFreqGaussianConv_l2_schur_bound hα t).2.1 c
  have hfac : ∀ y : ℝ, Real.sqrt (Real.pi / (2 * α)) * schurRowBound α t * Real.exp (-(α / 2) * y ^ 2) * ∑ j : Fin N, ‖c j‖ ^ 2 ≤
      Real.sqrt (Real.pi / (2 * α)) * (gaborUniformSchurInf (1 / (8 * α)) Δt * ∑ j : Fin N, ‖c j‖ ^ 2) * Real.exp (-(α / 2) * y ^ 2) := fun y =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)
  exact ⟨(hL2 _).trans (hfac _), (hL2 _).trans (by simpa [neg_sq] using hfac (-Real.log (n : ℝ)))⟩

private lemma weilTailWith_mul_normSq (C_up C_lo α S s : ℝ) (B : ℕ) :
    weilTailChebyshevAbelBoundWith C_up C_lo α (S * s) B = weilTailChebyshevAbelBoundWith C_up C_lo α S B * s := by unfold weilTailChebyshevAbelBoundWith; ring

private theorem log_div_sqrt_antitone_eight {B n : ℕ} (hB : 8 ≤ B) (hn : B ≤ n) : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ Real.log (B : ℝ) / Real.sqrt (B : ℝ) :=
  (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (8 : ℝ))
    (fun x hx => ((Real.continuousAt_log (by linarith [(Set.mem_Ici.mp hx : (8 : ℝ) ≤ x)])).div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.mpr (by linarith [(Set.mem_Ici.mp hx : (8 : ℝ) ≤ x)])).ne').continuousWithinAt)
    (fun x hx => let hp : 0 < x := by linarith [(by simpa [interior_Ici] using hx : (8 : ℝ) < x)]
      ((Real.hasDerivAt_log hp.ne').div ((hasDerivAt_id x).sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne').hasDerivWithinAt)
    fun x hx => by
      have hx8 : (8 : ℝ) < x := (by simpa [interior_Ici] using hx)
      have hp : 0 < x := (by linarith)
      have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hlog8 : 2 < Real.log x := (by rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9] : 2 < Real.log 8).trans_le (Real.log_le_log (by norm_num) hx8.le)
      simp only [id_eq]
      rw [show (x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2 = (2 - Real.log x) / (2 * Real.sqrt x ^ 3) by field_simp [hp.ne', hs0]; rw [Real.sq_sqrt hp.le]; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    (Set.mem_Ici.mpr (by exact_mod_cast hB)) (Set.mem_Ici.mpr (by exact_mod_cast hB.trans hn)) (by exact_mod_cast hn)

private lemma primePowerWeilTerm_tan_base {α : ℝ} (hα : 0 < α) (χZ : ℕ → ℂ) (hχ : ∀ n, ‖χZ n‖ ≤ 1) (g : ℝ → ℂ) {Cg : ℝ} (hCg : 0 ≤ Cg) {B n : ℕ} (hn : B + 1 ≤ n)
    (hgb : ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧ ‖g (-Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) :
    ‖primePowerWeilTerm χZ g n‖ ≤ 2 * Cg * ArithmeticFunction.vonMangoldt n *
      ((B + 1 : ℝ) ^ (α * Real.log (B + 1 : ℝ)) * Real.exp (-(α / 2) * (Real.log (B + 1 : ℝ)) ^ 2) * (n : ℝ) ^ (-(α * Real.log (B + 1 : ℝ) + 1 / 2))) := by
  have hgt := gauss_tan_rpow_le hα (by lia : 1 ≤ B + 1) hn; rw [show ((B + 1 : ℕ) : ℝ) = (B + 1 : ℝ) by push_cast; rfl] at hgt
  exact ((by simpa [div_eq_mul_inv, mul_assoc] using primePowerWeilTerm_gauss_bound α χZ hχ g hCg n hgb :
    ‖primePowerWeilTerm χZ g n‖ ≤ 2 * Cg * (ArithmeticFunction.vonMangoldt n * ((Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgt ArithmeticFunction.vonMangoldt_nonneg) (by linarith))).trans_eq (by ring)

private lemma isPrimePow_minFac_fact {n : ℕ} (hn : IsPrimePow n) : n.minFac.Prime ∧ 1 ≤ n.factorization n.minFac ∧ n.minFac ^ (n.factorization n.minFac) = n := by
  obtain ⟨q, m, hq, hm, rfl⟩ := (isPrimePow_nat_iff _).mp hn
  have hne : q ^ m ≠ 1 := Nat.ne_of_gt (hq.two_le.trans (Nat.le_self_pow hm.ne' q))
  have hmp : (q ^ m).minFac = q := (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hne) hq).mp ((Nat.minFac_prime hne).dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hfe : (q ^ m).factorization q = m := by rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
  exact ⟨by rw [hmp]; exact hq, by rw [hmp, hfe]; exact hm, by rw [hmp, hfe]⟩

private theorem wheelCoprime_tail_bound {α : ℝ} (hα : 0 < α) (χZ : ℕ → ℂ) (hχ : ∀ n, ‖χZ n‖ ≤ 1) (g : ℝ → ℂ) {W B : ℕ} (hW : 1 ≤ W) (hB : 2 ≤ B)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hgb : ∀ n ≥ B + 1, ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧ ‖g (-Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2))
    (hcond : 1 / 2 + 1 / Real.log (B + 1 : ℝ) < α * Real.log (B + 1 : ℝ)) :
    ‖∑' n : ℕ, if Nat.Coprime (n + (B + 1)) W then primePowerWeilTerm χZ g (n + (B + 1)) else 0‖ ≤ weilTailElemWheelCoprimeBound α Cg W B := by
  set u₀ : ℝ := Real.log (B + 1 : ℝ); have hB1_pos : (0 : ℝ) < (B + 1 : ℝ) := by positivity
  have hu₀_pos : 0 < u₀ := Real.log_pos (by exact_mod_cast (by lia : 1 < B + 1))
  set q₀ : ℝ := α * u₀ + 1 / 2 - 1 / u₀; have hq₀ : 1 < q₀ := by dsimp only [q₀]; linarith
  set C_k : ℝ := 2 * Cg * (u₀ * (B + 1 : ℝ) ^ (q₀ - 1 / 2) * Real.exp (-(α / 2) * u₀ ^ 2)); have hC_k_nn : 0 ≤ C_k := by positivity
  have hpt : ∀ n : ℕ, B + 1 ≤ n → ‖primePowerWeilTerm χZ g n‖ ≤ C_k * (n : ℝ) ^ (-q₀) := fun n hn => by
    have hn_ge : (B + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hB1_pos hn_ge; have hq_pos : 0 < Real.log (n : ℝ) / u₀ := div_pos (lt_of_lt_of_le hu₀_pos (Real.log_le_log hB1_pos hn_ge)) hu₀_pos
    have hlu : Real.log (n : ℝ) / u₀ ≤ Real.exp ((Real.log (n : ℝ) - u₀) / u₀) :=
      (Real.exp_log hq_pos).symm.trans_le (Real.exp_le_exp.mpr ((by field_simp [hu₀_pos.ne'] : Real.log (n : ℝ) / u₀ - 1 = (Real.log (n : ℝ) - u₀) / u₀) ▸ Real.log_le_sub_one_of_pos hq_pos))
    have hdiv : (n : ℝ) ^ (1 / u₀) * (B + 1 : ℝ) ^ (-(1 / u₀)) = Real.exp ((Real.log (n : ℝ) - u₀) / u₀) := by
      rw [Real.rpow_neg hB1_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hn_pos.le hB1_pos.le, Real.rpow_def_of_pos (div_pos hn_pos hB1_pos), ← Real.log_div hn_pos.ne' hB1_pos.ne']; congr 1; dsimp only [u₀]; ring
    have hr1 : ArithmeticFunction.vonMangoldt n ≤ u₀ * (B + 1 : ℝ) ^ (-(1 / u₀)) * (n : ℝ) ^ (1 / u₀) :=
      (ArithmeticFunction.vonMangoldt_le_log.trans ((div_mul_cancel₀ (Real.log (n : ℝ)) hu₀_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hlu hu₀_pos.le))).trans_eq (by rw [← hdiv]; ring)
    have hrB : (B + 1 : ℝ) ^ (-(1 / u₀)) * (B + 1 : ℝ) ^ (α * u₀) = (B + 1 : ℝ) ^ (q₀ - 1 / 2) := by rw [← Real.rpow_add hB1_pos]; congr 1; dsimp only [q₀]; ring
    have hrn : (n : ℝ) ^ (1 / u₀) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)) = (n : ℝ) ^ (-q₀) := by rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [q₀]; ring
    exact ((primePowerWeilTerm_tan_base hα χZ hχ g hCg hn (hgb n hn)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 (by linarith)) (by positivity))).trans_eq
      (by dsimp only [C_k]; rw [show 2 * Cg * (u₀ * (B + 1 : ℝ) ^ (-(1 / u₀)) * (n : ℝ) ^ (1 / u₀)) * ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2) * (n : ℝ) ^ (-(α * u₀ + 1 / 2))) = 2 * Cg * (u₀ * ((B + 1 : ℝ) ^ (-(1 / u₀)) * (B + 1 : ℝ) ^ (α * u₀)) * Real.exp (-(α / 2) * u₀ ^ 2) * ((n : ℝ) ^ (1 / u₀) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)))) by ring, hrB, hrn]; ring)
  have hblk : ∀ a : ℕ, 1 ≤ a → ∑ n ∈ Finset.Ico a (a + W), (if Nat.Coprime n W then (n : ℝ) ^ (-q₀) else 0) ≤ (W.totient : ℝ) * (a : ℝ) ^ (-q₀) := fun a ha => by
    rw [← Finset.sum_filter]; exact (Finset.sum_le_card_nsmul _ _ ((a : ℝ) ^ (-q₀)) fun n hn => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1) (by linarith)).trans_eq (by rw [show ((Finset.Ico a (a + W)).filter (fun n => Nat.Coprime n W)).card = W.totient by simpa only [Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient W a, nsmul_eq_mul])
  have hind : ∀ k : ℕ, ∑ n ∈ Finset.Ico (B + 1) (B + 1 + (k + 1) * W), (if Nat.Coprime n W then (n : ℝ) ^ (-q₀) else 0) ≤
      (W.totient : ℝ) * (B + 1 : ℝ) ^ (-q₀) + ((W.totient : ℝ) / (W : ℝ)) * ∑ m ∈ Finset.Ico (B + 2) (B + 2 + k * W), (m : ℝ) ^ (-q₀) := fun k => by
    induction k with
    | zero => simpa [Nat.cast_add, Nat.cast_one] using hblk (B + 1) (by lia)
    | succ k ih =>
      set a := B + 1 + (k + 1) * W; have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      rw [show B + 1 + (k + 2) * W = a + W by dsimp only [a]; ring, ← Finset.sum_Ico_consecutive _ (by lia : B + 1 ≤ a) (by lia : a ≤ a + W)]
      have hcmp : (W : ℝ) * (a : ℝ) ^ (-q₀) ≤ ∑ m ∈ Finset.Ico (B + 2 + k * W) (B + 2 + (k + 1) * W), (m : ℝ) ^ (-q₀) :=
        (le_of_eq (by rw [Nat.card_Ico, show B + 2 + (k + 1) * W - (B + 2 + k * W) = W by rw [add_mul, one_mul]; lia, nsmul_eq_mul])).trans (Finset.card_nsmul_le_sum _ _ _ fun m hm => Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; lia)) (Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hm).2; dsimp only [a]; rw [add_mul, one_mul] at this; lia)) (by linarith))
      have hlast : (W.totient : ℝ) * (a : ℝ) ^ (-q₀) ≤ ((W.totient : ℝ) / (W : ℝ)) * ∑ m ∈ Finset.Ico (B + 2 + k * W) (B + 2 + (k + 1) * W), (m : ℝ) ^ (-q₀) :=
        (le_of_eq (by field_simp [hW_pos.ne'])).trans (mul_le_mul_of_nonneg_left hcmp (by positivity))
      exact (add_le_add ih ((hblk a (by lia)).trans hlast)).trans_eq (by rw [add_assoc, ← mul_add, Finset.sum_Ico_consecutive _ (by lia : B + 2 ≤ B + 2 + k * W) (by nlinarith [hW])])
  have htel1 := rpow_tail_telescoping_bound (by lia : 1 ≤ B + 1) hq₀
  have hpart_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖if Nat.Coprime (k + (B + 1)) W then primePowerWeilTerm χZ g (k + (B + 1)) else 0‖ ≤ weilTailElemWheelCoprimeBound α Cg W B := fun M => by
    have hMW : M ≤ (M / W + 1) * W := by have := Nat.div_add_mod M W; have := Nat.mod_lt M hW; nlinarith
    have hs1 : ∑ k ∈ Finset.range M, ‖if Nat.Coprime (k + (B + 1)) W then primePowerWeilTerm χZ g (k + (B + 1)) else 0‖ ≤ ∑ k ∈ Finset.range ((M / W + 1) * W), if Nat.Coprime (k + (B + 1)) W then C_k * ((k + (B + 1) : ℕ) : ℝ) ^ (-q₀) else 0 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hMW)) fun _ _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun k _ => by split_ifs; exact hpt _ (by lia); simp)
    have hs2 : (∑ k ∈ Finset.range ((M / W + 1) * W), if Nat.Coprime (k + (B + 1)) W then C_k * ((k + (B + 1) : ℕ) : ℝ) ^ (-q₀) else 0) = C_k * ∑ n ∈ Finset.Ico (B + 1) (B + 1 + (M / W + 1) * W), (if Nat.Coprime n W then (n : ℝ) ^ (-q₀) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_nbij (fun k => k + (B + 1)) (fun k hk => Finset.mem_Ico.mpr ⟨by lia, by have := Finset.mem_range.mp hk; lia⟩) (fun _ _ _ _ h => by lia) (fun n hn => ⟨n - (B + 1), Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; lia), by have := Finset.mem_Ico.mp hn; lia⟩) (fun k _ => by split_ifs <;> simp)
    have htail_tail : ∑ m ∈ Finset.Ico (B + 2) (B + 2 + (M / W) * W), (m : ℝ) ^ (-q₀) ≤ (B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1) := by
      rw [(Finset.sum_nbij (fun i => i + (B + 2)) (fun i hi => Finset.mem_Ico.mpr ⟨by lia, by have := Finset.mem_range.mp hi; lia⟩) (fun _ _ _ _ h => by lia) (fun m hm => ⟨m - (B + 2), Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; lia), by have := Finset.mem_Ico.mp hm; lia⟩) (fun _ _ => rfl) : ∑ i ∈ Finset.range ((M / W) * W), ((i + ((B + 1) + 1) : ℕ) : ℝ) ^ (-q₀) = _).symm]
      exact ((htel1.1.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).trans htel1.2).trans_eq (by push_cast; rfl)
    have h1_eq : (B + 1 : ℝ) ^ (q₀ - 1 / 2) * ((W.totient : ℝ) * (B + 1 : ℝ) ^ (-q₀) + ((W.totient : ℝ) / (W : ℝ)) * ((B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1))) = ((W.totient : ℝ) + ((W.totient : ℝ) / (W : ℝ)) * ((B + 1 : ℝ) / (q₀ - 1))) / Real.sqrt (B + 1 : ℝ) := by
      rw [mul_add, mul_left_comm ((B + 1 : ℝ) ^ (q₀ - 1 / 2)), ← Real.rpow_add hB1_pos, show q₀ - 1 / 2 + -q₀ = -(1 / 2 : ℝ) by ring, mul_left_comm ((B + 1 : ℝ) ^ (q₀ - 1 / 2)), ← mul_div_assoc, ← Real.rpow_add hB1_pos, show q₀ - 1 / 2 + (1 - q₀) = 1 / 2 by ring, Real.rpow_neg hB1_pos.le, ← Real.sqrt_eq_rpow]
      have hs0 : Real.sqrt (B + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB1_pos).ne'; have hq0 : q₀ - 1 ≠ 0 := sub_ne_zero.mpr hq₀.ne'; field_simp [hs0, hq0]; rw [Real.sq_sqrt hB1_pos.le]
    refine (hs1.trans (hs2 ▸ mul_le_mul_of_nonneg_left ((hind (M / W)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_tail (div_nonneg (Nat.cast_nonneg W.totient) (Nat.cast_nonneg W))))) hC_k_nn)).trans_eq ?_
    unfold weilTailElemWheelCoprimeBound
    rw [show C_k * ((W.totient : ℝ) * (B + 1 : ℝ) ^ (-q₀) + ((W.totient : ℝ) / (W : ℝ)) * ((B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1))) = 2 * Cg * ((B + 1 : ℝ) ^ (q₀ - 1 / 2) * ((W.totient : ℝ) * (B + 1 : ℝ) ^ (-q₀) + ((W.totient : ℝ) / (W : ℝ)) * ((B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1)))) * u₀ * Real.exp (-(α / 2) * u₀ ^ 2) by dsimp only [C_k]; ring, h1_eq, show q₀ - 1 = α * u₀ - 1 / 2 - 1 / u₀ by dsimp only [q₀]; ring]; dsimp only [u₀]; ring
  exact (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_le)).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart_le)

private theorem wheelDiv_tail_bound {α : ℝ} (hα : 0 < α) (χZ : ℕ → ℂ) (hχ : ∀ n, ‖χZ n‖ ≤ 1) (g : ℝ → ℂ) {W B : ℕ} (hW : 1 ≤ W) (hB : 2 ≤ B)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hgb : ∀ n ≥ B + 1, ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧ ‖g (-Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2))
    (hcond : 1 / 2 + 1 / Real.log (B + 1 : ℝ) < α * Real.log (B + 1 : ℝ)) :
    ‖∑' n : ℕ, if ¬ Nat.Coprime (n + (B + 1)) W then primePowerWeilTerm χZ g (n + (B + 1)) else 0‖ ≤ weilTailWheelDivBound α Cg W B := by
  set u₀ : ℝ := Real.log (B + 1 : ℝ); have hB1_pos : (0 : ℝ) < (B + 1 : ℝ) := by positivity
  have hu₀_pos : 0 < u₀ := Real.log_pos (by exact_mod_cast (by lia : 1 < B + 1)); have hu₀_inv : 0 < 1 / u₀ := one_div_pos.mpr hu₀_pos
  set q₁ : ℝ := α * u₀ + 1 / 2; have hq₁ : 1 < q₁ := by dsimp only [q₁]; linarith
  let termB : ℕ × ℕ → ℝ := fun pj => 2 * Cg * Real.log (pj.1 : ℝ) * ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2)) * ((pj.1 : ℝ) ^ (-q₁)) ^ (Nat.log pj.1 B + 1 + pj.2)
  let φ : ℕ → ℕ × ℕ := fun k => ((k + (B + 1)).minFac, (k + (B + 1)).factorization (k + (B + 1)).minFac - (Nat.log (k + (B + 1)).minFac B + 1))
  have hpart_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖if ¬ Nat.Coprime (k + (B + 1)) W then primePowerWeilTerm χZ g (k + (B + 1)) else 0‖ ≤ weilTailWheelDivBound α Cg W B := fun M => by
    let S := (Finset.range M).filter (fun k => ¬ Nat.Coprime (k + (B + 1)) W ∧ IsPrimePow (k + (B + 1)))
    have hzero : ∑ k ∈ Finset.range M, ‖if ¬ Nat.Coprime (k + (B + 1)) W then primePowerWeilTerm χZ g (k + (B + 1)) else 0‖ = ∑ k ∈ S, ‖primePowerWeilTerm χZ g (k + (B + 1))‖ :=
      (Finset.sum_subset (Finset.filter_subset _ (Finset.range M)) fun k hk hns => by
        by_cases hnc : Nat.Coprime (k + (B + 1)) W; · simp [hnc]
        · have hnpp : ¬ IsPrimePow (k + (B + 1)) := fun h => hns (Finset.mem_filter.mpr ⟨hk, ⟨hnc, h⟩⟩)
          have h0 : ‖primePowerWeilTerm χZ g (k + (B + 1))‖ ≤ 0 := by have := primePowerWeilTerm_gauss_bound α χZ hχ g hCg (k + (B + 1)) (hgb _ (by lia)); rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp] at this; simpa using this
          simp [hnc, le_antisymm h0 (norm_nonneg _)]).symm.trans (Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2.1])
    have hmem : ∀ k ∈ S, (φ k).1 ∈ W.primeFactors ∧ (φ k).2 ∈ Finset.range (M + B + 1) ∧
        Nat.log (k + (B + 1)).minFac B + 1 ≤ (k + (B + 1)).factorization (k + (B + 1)).minFac ∧ ‖primePowerWeilTerm χZ g (k + (B + 1))‖ ≤ termB (φ k) := fun k hk => by
      obtain ⟨hkM, hnc, hpp⟩ := Finset.mem_filter.mp hk; obtain ⟨hp, he1, hpe⟩ := isPrimePow_minFac_fact hpp
      set p := (k + (B + 1)).minFac; set e := (k + (B + 1)).factorization p
      have hpd : p ∣ W := Classical.byContradiction fun hnd => hnc (by rw [← hpe]; exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left e)
      have hle : Nat.log p B + 1 ≤ e := Classical.byContradiction fun hlt => by have := (Nat.pow_le_pow_right hp.pos (by lia : e ≤ Nat.log p B)).trans (Nat.pow_log_le_self p (by lia)); lia
      have hltM : e - (Nat.log p B + 1) < M + B + 1 := by have h2e : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le e); have := Finset.mem_range.mp hkM; lia
      have hpow_r : ((k + (B + 1) : ℕ) : ℝ) ^ (-q₁) = ((p : ℝ) ^ (-q₁)) ^ (Nat.log p B + 1 + (e - (Nat.log p B + 1))) := by rw [← hpe, Nat.add_sub_cancel' hle, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      have hvm : ArithmeticFunction.vonMangoldt (k + (B + 1)) = Real.log (p : ℝ) := by rw [← hpe, ArithmeticFunction.vonMangoldt_apply_pow (by lia), ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hbase := primePowerWeilTerm_tan_base hα χZ hχ g hCg (by lia : B + 1 ≤ k + (B + 1)) (hgb _ (by lia))
      rw [hvm, show -(α * Real.log (B + 1 : ℝ) + 1 / 2) = -q₁ from rfl, hpow_r] at hbase
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by lia⟩, Finset.mem_range.mpr hltM, hle, hbase.trans_eq (by dsimp only [termB, φ, u₀, p, e]; ring)⟩
    have hinj : Set.InjOn φ S := fun k₁ hk₁ k₂ hk₂ heq => by
      have h1 := isPrimePow_minFac_fact (Finset.mem_filter.mp hk₁).2.2; have h2 := isPrimePow_minFac_fact (Finset.mem_filter.mp hk₂).2.2
      have hm1 := (hmem k₁ hk₁).2.2.1; have hm2 := (hmem k₂ hk₂).2.2.1; have hp_eq := congrArg Prod.fst heq; have he_sub := congrArg Prod.snd heq; dsimp only [φ] at hp_eq he_sub; rw [hp_eq] at he_sub hm1 h1
      exact Nat.add_right_cancel (h1.2.2.symm.trans (by rw [show (k₁ + (B + 1)).factorization (k₂ + (B + 1)).minFac = (k₂ + (B + 1)).factorization (k₂ + (B + 1)).minFac by lia]; exact h2.2.2))
    have hsum1 : ∑ k ∈ S, ‖primePowerWeilTerm χZ g (k + (B + 1))‖ ≤ ∑ pk ∈ W.primeFactors ×ˢ Finset.range (M + B + 1), termB pk :=
      (Finset.sum_le_sum fun k hk => (hmem k hk).2.2.2).trans <| (Finset.sum_image (f := termB) hinj).symm.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk => by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpk; exact Finset.mem_product.mpr ⟨(hmem k hk).1, (hmem k hk).2.1⟩)
        fun pk hpk _ => by have hp1 : 1 ≤ pk.1 := (Nat.prime_of_mem_primeFactors (Finset.mem_product.mp hpk).1).one_lt.le; dsimp only [termB]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hp1))) (by positivity)) (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
    have hsum2 : ∑ pk ∈ W.primeFactors ×ˢ Finset.range (M + B + 1), termB pk ≤ weilTailWheelDivBound α Cg W B := by
      rw [Finset.sum_product]; unfold weilTailWheelDivBound
      have hp_bd : ∀ p ∈ W.primeFactors, ∑ j ∈ Finset.range (M + B + 1), termB (p, j) ≤ 4 * Cg * Real.log (p : ℝ) / Real.sqrt (B + 1 : ℝ) * Real.exp (-(α / 2) * u₀ ^ 2) := fun p hpW => by
        have hp := Nat.prime_of_mem_primeFactors hpW; have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        set r : ℝ := (p : ℝ) ^ (-q₁); have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
        have hr_half : r ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p) (by linarith : -q₁ ≤ -1)).trans ((Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p) (by norm_num)).trans_eq (by rw [Real.rpow_neg_one, one_div]))
        have hgeom : ∑ j ∈ Finset.range (M + B + 1), r ^ j ≤ 2 := by have hg := geom_sum_mul r (M + B + 1); nlinarith [pow_nonneg hr_nn (M + B + 1)]
        have hm0 : r ^ (Nat.log p B + 1) ≤ (B + 1 : ℝ) ^ (-q₁) := by
          rw [show r ^ (Nat.log p B + 1) = ((p ^ (Nat.log p B + 1) : ℕ) : ℝ) ^ (-q₁) by dsimp only [r]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]]; exact Real.rpow_le_rpow_of_nonpos hB1_pos (by exact_mod_cast Nat.lt_pow_succ_log_self hp.one_lt B) (by linarith)
        have hfac_p : ∑ j ∈ Finset.range (M + B + 1), termB (p, j) = (2 * Cg * Real.log (p : ℝ) * ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2)) * r ^ (Nat.log p B + 1)) * ∑ j ∈ Finset.range (M + B + 1), r ^ j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [termB, r]; rw [pow_add]; ring
        have hpow_comb : (B + 1 : ℝ) ^ (α * u₀) * (B + 1 : ℝ) ^ (-q₁) = (Real.sqrt (B + 1 : ℝ))⁻¹ := by rw [← Real.rpow_add hB1_pos, show α * u₀ + -q₁ = -(1 / 2 : ℝ) by dsimp only [q₁]; ring, Real.rpow_neg hB1_pos.le, ← Real.sqrt_eq_rpow]
        have hmul : (2 * Cg * Real.log (p : ℝ) * ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2)) * (B + 1 : ℝ) ^ (-q₁)) * 2 = 4 * Cg * Real.log (p : ℝ) * ((B + 1 : ℝ) ^ (α * u₀) * (B + 1 : ℝ) ^ (-q₁)) * Real.exp (-(α / 2) * u₀ ^ 2) := by ring
        rw [hfac_p]; refine (mul_le_mul (mul_le_mul_of_nonneg_left hm0 (mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))) (by positivity))) hgeom (Finset.sum_nonneg fun _ _ => pow_nonneg hr_nn _) (by positivity)).trans_eq ?_; rw [hmul, hpow_comb, div_eq_mul_inv]; ring
      exact (Finset.sum_le_sum hp_bd).trans_eq (by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum])
    rw [hzero]; exact hsum1.trans hsum2
  exact (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_le)).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart_le)

private theorem nativeChebyshev_tail_unif {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1)
    {B : ℕ} (hB : 8 ≤ B) (hcond : 1 / 2 < α * Real.log (B : ℝ)) {N : ℕ} (t : Fin N → ℝ) (hsep : ∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) (c : Fin N → ℂ) :
    ‖star c ⬝ᵥ (-weilGramPrimeTailMatrix B N χZ α t).mulVec c‖ ≤ weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
    ‖star c ⬝ᵥ (-weilGramPrimeTailMatrix B N χZ α t).mulVec c‖ ≤ weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
    weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B ∧
    weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B := by
  rw [Matrix.neg_mulVec, dotProduct_neg, norm_neg, (allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 B N χZ hχ hα t).2.2.2 c]
  set S_inf := gaborUniformSchurInf (1 / (8 * α)) Δt; set n2 := ∑ j : Fin N, ‖c j‖ ^ 2; have hS_pos : 0 < S_inf := gaborUniformSchurInf_pos hα hΔ
  have hnat := nativeChebyshev_kummer_and_wheel30_weil_tail_bounds hα χZ hχ (multiFreqGaussianConv Finset.univ α t c) hB
    (mul_nonneg hS_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (fun n _ => multiFreq_schur_gauss_gb hα hΔ t hsep c n) hcond
  have hcmp := (nativeChebyshev_kummer_and_wheel30_weil_tail_bounds hα χZ hχ (fun _ => 0) hB hS_pos.le (fun n _ => ⟨by simp; positivity, by simp; positivity⟩) hcond).2.2.2.2 hS_pos
  exact ⟨hnat.2.2.1.trans_eq (weilTailWith_mul_normSq _ _ α S_inf n2 B), hnat.2.2.2.1.trans_eq (weilTailWith_mul_normSq _ _ α S_inf n2 B), hcmp.1, hcmp.2⟩

/-- **Theorem 8 (`GRH36.4` — All-Dimension Native Chebyshev (`#073` + `GRH8` & 30-Wheel) Rayleigh Margin Transfer):** -/
public theorem allDim_nativeChebyshev_weil_tail_and_rayleigh_transfer :
    (∀ {α Δt : ℝ}, 0 < α → 0 < Δt → ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ {B : ℕ}, 8 ≤ B → 1 / 2 < α * Real.log (B : ℝ) → ∀ {N : ℕ} (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ c : Fin N → ℂ,
        ‖star c ⬝ᵥ (-weilGramPrimeTailMatrix B N χZ α t).mulVec c‖ ≤ weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
        ‖star c ⬝ᵥ (-weilGramPrimeTailMatrix B N χZ α t).mulVec c‖ ≤ weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
        weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B ∧
        weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B) ∧
    (∀ {N : ℕ} {α Δt lmin : ℝ}, 0 < α → 0 < Δt → 0 < lmin →
      ∀ (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) → ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ (A_arch : Matrix (Fin N) (Fin N) ℂ), A_arch.IsHermitian → ∀ {B : ℕ}, 8 ≤ B → 1 / 2 < α * Real.log (B : ℝ) →
      (∀ c : Fin N → ℂ, lmin * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (A_arch - weilGramPrimePrefixMatrix B N χZ α t).mulVec c).re) →
      weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B < lmin →
      let W := A_arch - weilGramPrimeMatrix N χZ α t
      ∃ hHerm : W.IsHermitian, (∀ c : Fin N → ℂ, (lmin - weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B) *
        (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W.mulVec c).re) ∧ W.PosDef ∧ ∀ i : Fin N, 0 < hHerm.eigenvalues i) ∧
    (∀ {α Δt : ℝ}, 0 < α → 0 < Δt → 1 / 2 < α * Real.log (27720 : ℝ) →
      weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720 < weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720 ∧
      weilTailNativeKummerGrh8Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720 < weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720 ∧
      weilTailNativeWheel30Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720 < ((112 / 100 : ℝ) / (Real.log 4 + 4)) * weilTailChebyshevAbelBound α (gaborUniformSchurInf (1 / (8 * α)) Δt) 27720) := by
  refine ⟨@nativeChebyshev_tail_unif, fun {N α Δt lmin} hα hΔ hlmin t hsep χZ hχ A_arch hA {B} hB hcond hpref hgap => ?_, fun hα hΔ hcond => nativeChebyshev_27720_tail_improvement hα (gaborUniformSchurInf_pos hα hΔ) hcond⟩
  dsimp only; have hsplit := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 B N χZ hχ hα t
  have hW_eq : A_arch - weilGramPrimeMatrix N χZ α t = (A_arch - weilGramPrimePrefixMatrix B N χZ α t) + (-weilGramPrimeTailMatrix B N χZ α t) := by rw [hsplit.1]; abel
  have hHerm_sum : ((A_arch - weilGramPrimePrefixMatrix B N χZ α t) + (-weilGramPrimeTailMatrix B N χZ α t)).IsHermitian := by rw [← hW_eq]; exact hA.sub (hsplit.1 ▸ hsplit.2.1.add hsplit.2.2.1)
  rw [hW_eq]; exact ⟨hHerm_sum, rayleigh_margin_transfer_from_lcmAnchor_prefix.2.2.1 (A_arch - weilGramPrimePrefixMatrix B N χZ α t) (-weilGramPrimeTailMatrix B N χZ α t)
    hHerm_sum hlmin hgap hpref fun c => (nativeChebyshev_tail_unif hα hΔ χZ hχ hB hcond t hsep c).2.1⟩

/-- **Theorem 9 (`GRH36.5` — All-Dimension `GRH8` Depth-1/`≥ 2` & `W`-Wheel Coprime/Prime-Divisible Spectral Split):** -/
public theorem allDim_grh8_depth_split_and_wheel_tail_bridge :
    (∀ (B N : ℕ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ),
      weilGramPrimeTailMatrix B N χZ α t = weilGramDepth1TailMatrix B N χZ α t + weilGramDepthGe2TailMatrix B N χZ α t ∧
      (weilGramDepth1TailMatrix B N χZ α t).IsHermitian ∧ (weilGramDepthGe2TailMatrix B N χZ α t).IsHermitian) ∧
    (∀ {α Δt : ℝ}, 0 < α → 0 < Δt → ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) →
      ∀ {B : ℕ}, 8 ≤ B → 1 / 2 < α * Real.log (B : ℝ) → ∀ {N : ℕ} (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ c : Fin N → ℂ,
        ‖star c ⬝ᵥ (-weilGramDepth1TailMatrix B N χZ α t).mulVec c‖ ≤ weilTailGrh8Depth1Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
        ‖star c ⬝ᵥ (-weilGramDepthGe2TailMatrix B N χZ α t).mulVec c‖ ≤ weilTailGrh8DepthGe2Bound α (gaborUniformSchurInf (1 / (8 * α)) Δt) B * (∑ j : Fin N, ‖c j‖ ^ 2)) ∧
    (∀ (α A_norm : ℝ) (B : ℕ), weilTailGrh8Depth1Bound α A_norm B + weilTailGrh8DepthGe2Bound α A_norm B = weilTailNativeKummerGrh8Bound α A_norm B) ∧
    (∀ (W B N : ℕ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ),
      weilGramPrimeTailMatrix B N χZ α t = weilGramCoprimeTailMatrix W B N χZ α t + weilGramWheelDivTailMatrix W B N χZ α t ∧
      (weilGramCoprimeTailMatrix W B N χZ α t).IsHermitian ∧ (weilGramWheelDivTailMatrix W B N χZ α t).IsHermitian ∧
      weilGramCoprimeTailMatrix 900 B N χZ α t = weilGramCoprimeTailMatrix 30 B N χZ α t) ∧
    (∀ (α Cg : ℝ) (B : ℕ), weilTailElemWheelCoprimeBound α Cg 1 B = weilTailElemTangentBound α Cg B) ∧
    (∀ {α Δt : ℝ}, 0 < α → 0 < Δt → ∀ (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {W B : ℕ}, 1 ≤ W → 2 ≤ B →
      1 / 2 + 1 / Real.log (B + 1 : ℝ) < α * Real.log (B + 1 : ℝ) → ∀ {N : ℕ} (t : Fin N → ℝ), (∀ j k : Fin N, j ≠ k → Δt ≤ |t j - t k|) →
      ∀ c : Fin N → ℂ,
        ‖star c ⬝ᵥ (-weilGramCoprimeTailMatrix W B N χZ α t).mulVec c‖ ≤
          weilTailElemWheelCoprimeBound α (Real.sqrt (Real.pi / (2 * α)) * gaborUniformSchurInf (1 / (8 * α)) Δt) W B * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
        ‖star c ⬝ᵥ (-weilGramWheelDivTailMatrix W B N χZ α t).mulVec c‖ ≤
          weilTailWheelDivBound α (Real.sqrt (Real.pi / (2 * α)) * gaborUniformSchurInf (1 / (8 * α)) Δt) W B * (∑ j : Fin N, ‖c j‖ ^ 2)) ∧
    ((30 : ℕ).totient = 8 ∧ (210 : ℕ).totient = 48 ∧ (30 : ℕ).primeFactors = {2, 3, 5} ∧ (210 : ℕ).primeFactors = {2, 3, 5, 7}) := by
  refine ⟨fun B N χZ hχ {α} hα t => let h := filteredTail_split_and_quad Nat.Prime B N χZ hχ hα t; ⟨h.1, h.2.1, h.2.2.1⟩, ?_,
    fun α A_norm B => by unfold weilTailGrh8Depth1Bound weilTailGrh8DepthGe2Bound weilTailNativeKummerGrh8Bound weilTailChebyshevAbelBoundWith kummerGrh8PsiRatio; ring,
    fun W B N χZ hχ {α} hα t => let h := filteredTail_split_and_quad (fun m => Nat.Coprime m W) B N χZ hχ hα t
      ⟨h.1, h.2.1, h.2.2.1, by ext j k; simp only [weilGramCoprimeTailMatrix, weilGramFilteredTailMatrix, Matrix.of_apply]; exact tsum_congr fun n => by simp only [show (900 : ℕ) = 30 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by norm_num : 0 < 2)]; split_ifs <;> rfl⟩,
    fun α Cg B => by unfold weilTailElemWheelCoprimeBound weilTailElemTangentBound; simp, ?_, ?_⟩
  · intro α Δt hα hΔ χZ hχ B hB hcond N t hsep c
    set S_inf := gaborUniformSchurInf (1 / (8 * α)) Δt; set n2 := ∑ j : Fin N, ‖c j‖ ^ 2; set A_norm := S_inf * n2
    have hA_nn : 0 ≤ A_norm := mul_nonneg (gaborUniformSchurInf_pos hα hΔ).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hpt_f := fun n => primePowerWeilTerm_gauss_bound α χZ hχ _ (mul_nonneg (Real.sqrt_nonneg _) hA_nn) n (multiFreq_schur_gauss_gb hα hΔ t hsep c n)
    set f₁ : ℕ → ℝ := fun k => if k.Prime then ArithmeticFunction.vonMangoldt k else 0; set f₂ : ℕ → ℝ := fun k => if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0
    set T₁ : ℕ → ℂ := fun k => if k.Prime then primePowerWeilTerm χZ (multiFreqGaussianConv Finset.univ α t c) k else 0
    set T₂ : ℕ → ℂ := fun k => if ¬ k.Prime then primePowerWeilTerm χZ (multiFreqGaussianConv Finset.univ α t c) k else 0
    have hsum_d1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f₁ k = Real.log (primorialAnchor n : ℝ) := fun n => by
      have hC : ((∑ k ∈ Finset.Icc 1 n, f₁ k : ℝ) : ℂ) = thetaDepthOneChi (1 : DirichletCharacter ℂ 1) n := by
        rw [Complex.ofReal_sum]; simp_rw [show ∀ k, f₁ k = if k.Prime then ArithmeticFunction.vonMangoldt k else 0 from fun _ => rfl, apply_ite Complex.ofReal, Complex.ofReal_zero]
        rw [← Finset.sum_filter]; unfold thetaDepthOneChi; refine Finset.sum_congr rfl fun p hp => ?_; have hpr := (Finset.mem_filter.mp hp).2
        rw [Subsingleton.elim (p : ZMod 1) 1, map_one, one_mul, ArithmeticFunction.vonMangoldt_apply_prime hpr]
      exact Complex.ofReal_injective (hC.trans (log_primorialAnchor_eq_thetaChi_principal n).symm)
    have hsum_d2 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f₂ k = Real.log (lcmAnchor n : ℝ) - Real.log (primorialAnchor n : ℝ) := fun n => by
      have htot := Finset.sum_add_distrib (s := Finset.Icc 1 n) (f := f₂) (g := f₁)
      have hadd : ∑ k ∈ Finset.Icc 1 n, (f₂ k + f₁ k) = Real.log (lcmAnchor n : ℝ) := by rw [log_lcmAnchor_eq_sum_vonMangoldt]; exact Finset.sum_congr rfl fun k _ => by dsimp only [f₁, f₂]; by_cases hp : k.Prime <;> simp [hp]
      linarith [hsum_d1 n, htot]
    have hf1_nn : ∀ k, 0 ≤ f₁ k := fun k => by dsimp only [f₁]; split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
    have hf2_nn : ∀ k, 0 ≤ f₂ k := fun k => by dsimp only [f₂]; split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
    have hb1 := (nativeAbel_nonneg_seq_tail_bound hα hA_nn le_rfl (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) f₁ hf1_nn T₁ (B := B) (by lia) hcond
      (fun n _ => by dsimp only [f₁, T₁]; split_ifs <;> first | exact hpt_f n | simp) (fun n _ => by rw [hsum_d1]; exact log_lcmAnchor_kummer_grh8_upper_bound.1 n)
      (by rw [zero_mul]; exact Finset.sum_nonneg fun k _ => hf1_nn k)).2.2
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) / Real.sqrt (B : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ B))) (Real.sqrt_nonneg _)
    have hb2 := (nativeAbel_nonneg_seq_tail_bound hα hA_nn le_rfl hlogB_nn f₂ hf2_nn T₂ (B := B) (by lia) hcond (fun n _ => by dsimp only [f₂, T₂]; split_ifs <;> first | exact hpt_f n | simp)
      (fun n hn => by
        rw [hsum_d2 n]; have h8n := (psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv (1 : DirichletCharacter ℂ 1)).1 n (by lia)
        rw [← log_lcmAnchor_eq_psiChi_principal n, ← log_primorialAnchor_eq_thetaChi_principal n, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h8n
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 ≤ n)
        have hsn : Real.sqrt (n : ℝ) * Real.log (n : ℝ) = (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (n : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.mpr hn_pos).ne', mul_right_comm, Real.mul_self_sqrt hn_pos.le, mul_comm]
        exact ((le_abs_self _).trans h8n).trans (hsn ▸ mul_le_mul_of_nonneg_right (log_div_sqrt_antitone_eight hB hn) hn_pos.le))
      (by rw [zero_mul]; exact Finset.sum_nonneg fun k _ => hf2_nn k)).2.2
    dsimp only [weilGramDepth1TailMatrix, weilGramDepthGe2TailMatrix]
    rw [Matrix.neg_mulVec, dotProduct_neg, norm_neg, (filteredTail_split_and_quad Nat.Prime B N χZ hχ hα t).2.2.2 c,
      Matrix.neg_mulVec, dotProduct_neg, norm_neg, (filteredTail_split_and_quad (fun m => ¬ Nat.Prime m) B N χZ hχ hα t).2.2.2 c]
    refine ⟨?_, ?_⟩
    · refine (congrArg norm (tsum_congr fun n => ?_)).trans_le (hb1.trans_eq (weilTailWith_mul_normSq _ _ α S_inf n2 B)); dsimp only [T₁]; split_ifs <;> rfl
    · refine (congrArg norm (tsum_congr fun n => ?_)).trans_le (hb2.trans_eq (weilTailWith_mul_normSq _ _ α S_inf n2 B)); dsimp only [T₂]; split_ifs <;> rfl
  · intro α Δt hα hΔ χZ hχ W B hW hB hcond N t hsep c
    set S_inf := gaborUniformSchurInf (1 / (8 * α)) Δt; set n2 := ∑ j : Fin N, ‖c j‖ ^ 2; set Cg := Real.sqrt (Real.pi / (2 * α)) * (S_inf * n2)
    have hCg : 0 ≤ Cg := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (gaborUniformSchurInf_pos hα hΔ).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    dsimp only [weilGramCoprimeTailMatrix, weilGramWheelDivTailMatrix]
    rw [Matrix.neg_mulVec, dotProduct_neg, norm_neg, (filteredTail_split_and_quad (fun m => Nat.Coprime m W) B N χZ hχ hα t).2.2.2 c,
      Matrix.neg_mulVec, dotProduct_neg, norm_neg, (filteredTail_split_and_quad (fun m => ¬ Nat.Coprime m W) B N χZ hχ hα t).2.2.2 c]
    have h1_rhs : weilTailElemWheelCoprimeBound α Cg W B = weilTailElemWheelCoprimeBound α (Real.sqrt (Real.pi / (2 * α)) * S_inf) W B * n2 := by unfold weilTailElemWheelCoprimeBound; dsimp only [Cg]; ring
    have h2_rhs : weilTailWheelDivBound α Cg W B = weilTailWheelDivBound α (Real.sqrt (Real.pi / (2 * α)) * S_inf) W B * n2 := by unfold weilTailWheelDivBound; dsimp only [Cg]; ring
    refine ⟨?_, ?_⟩
    · refine (congrArg norm (tsum_congr fun n => ?_)).trans_le ((wheelCoprime_tail_bound hα χZ hχ _ hW hB hCg (fun n _ => multiFreq_schur_gauss_gb hα hΔ t hsep c n) hcond).trans_eq h1_rhs); split_ifs <;> rfl
    · refine (congrArg norm (tsum_congr fun n => ?_)).trans_le ((wheelDiv_tail_bound hα χZ hχ _ hW hB hCg (fun n _ => multiFreq_schur_gauss_gb hα hΔ t hsep c n) hcond).trans_eq h2_rhs); split_ifs <;> rfl
  · refine ⟨by rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 5)],
      by rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 7)], ?_, ?_⟩
    · ext p; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton, ne_eq]
      refine ⟨fun ⟨hp, hd, _⟩ => ?_, fun h => by rcases h with rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩⟩
      rcases hp.dvd_mul.mp (hd.trans (by norm_num : 30 ∣ 2 * (3 * 5))) with h2 | h35; exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      rcases hp.dvd_mul.mp h35 with h3 | h5; exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)); exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5))
    · ext p; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton, ne_eq]
      refine ⟨fun ⟨hp, hd, _⟩ => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩⟩
      rcases hp.dvd_mul.mp (hd.trans (by norm_num : 210 ∣ 2 * (3 * (5 * 7)))) with h2 | h357; exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      rcases hp.dvd_mul.mp h357 with h3 | h57; exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
      rcases hp.dvd_mul.mp h57 with h5 | h7; exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5))); exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7)))

end

#print axioms rhGuard25_gershgorin_nyquist_collapse_and_arch_exhaustion
#print axioms allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound
#print axioms allDim_weil_rayleigh_margin_transfer_to_posDef_and_grh5
#print axioms generalized_squarorial_dft_orthogonality_and_900_weil_bridge
#print axioms allDim_nativeChebyshev_weil_tail_and_rayleigh_transfer
#print axioms allDim_grh8_depth_split_and_wheel_tail_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
