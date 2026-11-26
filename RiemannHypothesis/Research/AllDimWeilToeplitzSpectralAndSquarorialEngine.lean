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
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_neg_half : (1 / 1.7 : ℝ) < Real.exp (-(1 / 2)) := by
    have h17 : (0 : ℝ) < 1.7 := by norm_num
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ h17 (Real.exp_pos (1 / 2))).mpr hexp_half
  have hln3 : (1 / 2 : ℝ) * 1 ^ 2 ≤ Real.log 3 := by
    have hexp_le : Real.exp ((1 / 2 : ℝ) * 1 ^ 2) ≤ Real.exp (Real.log 3) := by
      rw [Real.exp_log (by norm_num), show (1 / 2 : ℝ) * 1 ^ 2 = 1 / 2 by ring]; linarith
    exact Real.exp_le_exp.mp hexp_le
  have hgeom_neg : gaborGeomGershgorinMargin (1 / 2) 1 < 0 := by
    unfold gaborGeomGershgorinMargin
    have hq_rew : Real.exp (-(1 / 2 : ℝ) * 1 ^ 2) = Real.exp (-(1 / 2)) := by congr 1; ring
    have hq_lt1 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [hq_rew, sub_lt_zero, one_lt_div (by linarith)]; linarith
  have hm4_neg : gershgorinRowMargin ((gaborOverlapMatrix 4 (1 / 2) (fun j => (j : ℝ))).map Complex.ofReal) 1 < 0 := by
    unfold gershgorinRowMargin gaborOverlapMatrix
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
    have he10 : (Finset.univ.erase (1 : Fin 4) : Finset (Fin 4)) = {0, 2, 3} := by
      ext k; fin_cases k <;> simp
    have h02 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by simp
    have h23 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by simp
    rw [he10, Finset.sum_insert h02, Finset.sum_insert h23, Finset.sum_singleton]
    have habs : ∀ k : Fin 4, |Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - (k : ℝ)) ^ 2)| =
        Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - (k : ℝ)) ^ 2) := fun k => abs_of_pos (Real.exp_pos _)
    simp_rw [habs]
    have ht0 : Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((0 : Fin 4) : ℝ)) ^ 2) = Real.exp (-(1 / 2)) := by
      congr 1; norm_num
    have ht2 : Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((2 : Fin 4) : ℝ)) ^ 2) = Real.exp (-(1 / 2)) := by
      congr 1; norm_num
    have ht3 : 0 < Real.exp (-(1 / 2 : ℝ) * (((1 : Fin 4) : ℝ) - ((3 : Fin 4) : ℝ)) ^ 2) := Real.exp_pos _
    rw [ht0, ht2]; linarith
  have hboch_all : ∀ M : ℕ, 0 < gaborBochnerRayleighFloor (1 / 2) 1 ∧
      (gaborOverlapMatrix M (1 / 2) (fun j => (j : ℝ))).PosDef := fun M => by
    have hres := (allDim_gaborOverlap_bochner_posDef_and_rayleigh_floor (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.2.2
      (by norm_num : (0 : ℝ) < 1) M 0
    have ht_eq : (fun j : Fin M => (0 : ℝ) + (j : ℝ) * 1) = fun j : Fin M => (j : ℝ) :=
      funext fun j => by ring
    rw [ht_eq] at hres
    exact ⟨hres.1, hres.2.2.1⟩
  have hnyq : ∀ {α : ℝ}, 0 < α →
      (∀ {Δt : ℝ}, 0 < Δt →
        gaborBochnerRayleighFloor α Δt ≤ Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) ∧
      Tendsto (gaborBochnerRayleighFloor α) (𝓝[>] 0) (𝓝 0) := by
    intro α hα
    have hle : ∀ {Δt : ℝ}, 0 < Δt →
        gaborBochnerRayleighFloor α Δt ≤ Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt := by
      intro Δt hΔ
      set x : ℝ := Real.pi ^ 2 / (4 * α * Δt ^ 2)
      have hx_pos : 0 < x := by dsimp only [x]; positivity [Real.pi_pos]
      have hexp_neg : Real.exp (-x) ≤ 1 / x := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) hx_pos).mpr (by linarith [Real.add_one_le_exp x])
      have h1x : 1 / x = (4 * α * Δt ^ 2) / Real.pi ^ 2 := by dsimp only [x]; field_simp [Real.pi_pos.ne']
      unfold gaborBochnerRayleighFloor
      rw [show -Real.pi ^ 2 / (4 * α * Δt ^ 2) = -x by dsimp only [x]; ring]
      have hmul := mul_le_mul_of_nonneg_left hexp_neg (by positivity : 0 ≤ (1 / Δt) * Real.sqrt (Real.pi / α))
      rw [h1x] at hmul; refine hmul.trans_eq ?_; field_simp [Real.pi_pos.ne', hΔ.ne']
    refine ⟨hle, ?_⟩
    have hzero : Tendsto (fun Δt : ℝ => Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun Δt : ℝ => Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * Δt) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.sqrt (Real.pi / α) * (4 * α / Real.pi ^ 2) * 0)) :=
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
      simpa only [mul_zero] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with Δt hΔ
      unfold gaborBochnerRayleighFloor; positivity [Real.pi_pos, Set.mem_Ioi.mp hΔ]
    · filter_upwards [self_mem_nhdsWithin] with Δt hΔ
      exact hle (Set.mem_Ioi.mp hΔ)
  refine ⟨⟨hln3, hgeom_neg, hm4_neg, hboch_all⟩, @hnyq, fun {M} A_arch W_prime => ?_⟩
  have hneg_not_psd : ∀ c : Fin M → ℂ, (star c ⬝ᵥ (A_arch - W_prime).mulVec c).re < 0 →
      ¬ (A_arch - W_prime).PosSemidef := fun c hc hpsd => by
    have hge := Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg c)
    rw [Complex.zero_re] at hge; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨c, hA, hW⟩; exact hneg_not_psd c (by rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; linarith)
  · intro ⟨c, hA, hloss⟩; exact hneg_not_psd c (by
      unfold rayleighLossRatio at hloss; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
      linarith [(lt_div_iff₀ hA).mp hloss])
  · intro α Δt c_prime c hα hΔ hcp hc hA hW hΔ_lt
    have hc_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le_trans
        (Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle)
        (sq_nonneg _))))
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

private lemma basisPair_summable_loc {α : ℝ} (hα : 0 < α) (tj tk : ℝ)
    (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n‖) := by
  let u : ℂ := Complex.exp (-(((tj - tk : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)))
  let g₀ := shiftedGaussianConv ({()} : Finset Unit) α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1)
  have hbase := (primePowerWeilSum_summable_and_6fact_bisection ({()} : Finset Unit) hα ((tj + tk) / 2)
    (fun _ => 0) (fun _ => 1) χZ hχ).2.1
  have hrel : ∀ y : ℝ, weilBasisConvPair α tj tk y = u * g₀ y := fun y => by
    unfold weilBasisConvPair g₀ shiftedGaussianConv u
    simp only [Finset.sum_singleton, map_one, one_mul, sub_self, sub_zero]; ring
  refine (hbase.mul_left ‖u‖).congr fun n => ?_
  unfold primePowerWeilTerm; split_ifs with hss
  · rw [hrel (Real.log (n : ℝ)), hrel (-Real.log (n : ℝ))]
    dsimp only [g₀]
    have hfac : -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (χZ n * (u * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ))) +
          starRingEnd ℂ (χZ n) *
            (u * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) =
        u * (-((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (χZ n * shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (Real.log (n : ℝ)) +
           starRingEnd ℂ (χZ n) *
             shiftedGaussianConv {()} α ((tj + tk) / 2) (fun _ => 0) (fun _ => 1) (-Real.log (n : ℝ)))) := by ring
    simp only [hfac, norm_mul]
  · simp

private lemma weilBasisPair_conj_symm {α : ℝ} (tj tk y : ℝ) :
    starRingEnd ℂ (weilBasisConvPair α tj tk y) = weilBasisConvPair α tj tk (-y) ∧
    weilBasisConvPair α tk tj y = weilBasisConvPair α tj tk y := by
  refine ⟨?_, ?_⟩
  · unfold weilBasisConvPair
    simp only [map_mul, map_div₀, map_neg, map_pow, map_sub, map_ofNat, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  · unfold weilBasisConvPair; congr 2 <;> [congr 2; congr 1] <;> push_cast <;> ring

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
  have hterm_herm : ∀ (α : ℝ) (χZ : ℕ → ℂ) (tj tk : ℝ) (n : ℕ),
      starRingEnd ℂ (primePowerWeilTerm χZ (weilBasisConvPair α tk tj) n) =
        primePowerWeilTerm χZ (weilBasisConvPair α tj tk) n := fun α χZ tj tk n => by
    unfold primePowerWeilTerm; split_ifs with hss
    · rw [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, map_add, map_mul, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, (weilBasisPair_conj_symm tk tj _).1,
        (weilBasisPair_conj_symm tk tj _).1, neg_neg, (weilBasisPair_conj_symm tk tj _).2,
        (weilBasisPair_conj_symm tk tj _).2]
      ring
    · simp
  have hsplit_all : ∀ (B N : ℕ) (χZ : ℕ → ℂ), (∀ n : ℕ, ‖χZ n‖ ≤ 1) → ∀ {α : ℝ}, 0 < α → ∀ (t : Fin N → ℝ),
      weilGramPrimeMatrix N χZ α t = weilGramPrimePrefixMatrix B N χZ α t + weilGramPrimeTailMatrix B N χZ α t ∧
      (weilGramPrimePrefixMatrix B N χZ α t).IsHermitian ∧
      (weilGramPrimeTailMatrix B N χZ α t).IsHermitian ∧
      (∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeTailMatrix B N χZ α t).mulVec c =
        primePowerWeilTail B χZ (multiFreqGaussianConv Finset.univ α t c)) := by
    intro B N χZ hχ α hα t
    have hs_jk : ∀ j k : Fin N, Summable (fun n : ℕ => primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) n) :=
      fun j k => Summable.of_norm (basisPair_summable_loc hα (t j) (t k) χZ hχ)
    have hdecomp : weilGramPrimeMatrix N χZ α t =
        weilGramPrimePrefixMatrix B N χZ α t + weilGramPrimeTailMatrix B N χZ α t := by
      ext j k
      simp only [Matrix.add_apply, weilGramPrimeMatrix, weilGramPrimePrefixMatrix, weilGramPrimeTailMatrix,
        weilPrimeGramEntry, primePowerWeilSum, primePowerWeilTail, Matrix.of_apply]
      exact ((hs_jk j k).sum_add_tsum_nat_add (B + 1)).symm
    have hpref_herm : (weilGramPrimePrefixMatrix B N χZ α t).IsHermitian := by
      ext j k; simp only [Matrix.conjTranspose_apply, weilGramPrimePrefixMatrix, weilPrimeGramEntry, Matrix.of_apply]
      change starRingEnd ℂ (∑ n ∈ Finset.range (B + 1), _) = ∑ n ∈ Finset.range (B + 1), _
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ => hterm_herm α χZ (t j) (t k) n
    have htail_herm : (weilGramPrimeTailMatrix B N χZ α t).IsHermitian := by
      ext j k; simp only [Matrix.conjTranspose_apply, weilGramPrimeTailMatrix, primePowerWeilTail, Matrix.of_apply]
      change starRingEnd ℂ (∑' n : ℕ, _) = ∑' n : ℕ, _
      rw [Complex.conj_tsum]; exact tsum_congr fun n => hterm_herm α χZ (t j) (t k) (n + (B + 1))
    have hquad : ∀ c : Fin N → ℂ, star c ⬝ᵥ (weilGramPrimeTailMatrix B N χZ α t).mulVec c =
        primePowerWeilTail B χZ (multiFreqGaussianConv Finset.univ α t c) := by
      intro c
      have hs_tail : ∀ j k : Fin N, Summable (fun n : ℕ => c j * starRingEnd ℂ (c k) *
          primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1))) := fun j k =>
        ((summable_nat_add_iff (B + 1)).mpr (hs_jk j k)).mul_left _
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : (∑ k : Fin N, ∑ j : Fin N, star (c j) * (weilGramPrimeTailMatrix B N χZ α t j k * c k)) =
          ∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) *
            primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        unfold weilGramPrimeTailMatrix primePowerWeilTail; simp only [Matrix.of_apply]
        rw [← tsum_mul_right, ← tsum_mul_left]; refine tsum_congr fun n => ?_
        have hsymm : primePowerWeilTerm χZ (weilBasisConvPair α (t j) (t k)) (n + (B + 1)) =
            primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) := by
          unfold primePowerWeilTerm; split_ifs <;> simp [(weilBasisPair_conj_symm (t j) (t k) _).2]
        have hsc : star (c j) = starRingEnd ℂ (c j) := rfl
        rw [hsymm, hsc]; ring
      rw [h1]
      have h2 : (∑ k : Fin N, ∑ j : Fin N, ∑' n : ℕ, c k * starRingEnd ℂ (c j) *
            primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1))) =
          ∑' n : ℕ, ∑ k : Fin N, ∑ j : Fin N, c k * starRingEnd ℂ (c j) *
            primePowerWeilTerm χZ (weilBasisConvPair α (t k) (t j)) (n + (B + 1)) := by
        simp_rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs_tail _ j)]
        exact (Summable.tsum_finsetSum (s := Finset.univ) fun k _ => summable_sum fun j _ => hs_tail k j).symm
      rw [h2]; unfold primePowerWeilTail; refine tsum_congr fun n => ?_
      unfold primePowerWeilTerm multiFreqGaussianConv; split_ifs with hss
      · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      · simp
    exact ⟨hdecomp, hpref_herm, htail_herm, hquad⟩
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
        have : 0 < α * Real.log (B : ℝ) - 1 / 2 := by linarith
        positivity
      have hfac : 0 ≤ (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α))) *
          (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) * Real.sqrt (B : ℝ) *
          Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1 (by positivity)) hc2) (Real.sqrt_nonneg _))
          (Real.exp_pos _).le
      calc (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * schurRowBound α t) *
            (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) * Real.sqrt (B : ℝ) *
            Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)
          = ((Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α))) *
              (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) * Real.sqrt (B : ℝ) *
              Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)) * schurRowBound α t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS_le hfac
        _ = _ := by ring
    exact htail_bd.trans (mul_le_mul_of_nonneg_right habel_mono (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro α S_inf ε hα hS hε
    set C : ℝ := (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) * (7 / 5)
    have hC_nn : 0 ≤ C := by
      have hc1 : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      positivity
    obtain ⟨B_exp, hB_exp⟩ := exists_nat_ge (Real.exp (3 / α))
    obtain ⟨B_eps, hB_eps⟩ := exists_nat_gt (C / ε)
    refine ⟨max 2 (max B_exp B_eps), le_max_left _ _, fun B hB => ?_⟩
    have hB2 : 2 ≤ B := le_trans (le_max_left _ _) hB
    have hBe1 : Real.exp (3 / α) ≤ (B : ℝ) := hB_exp.trans (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB))
    have hBe2 : C / ε < (B : ℝ) := hB_eps.trans_le (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by lia : 0 < B)
    have hlog3 : 3 / α ≤ Real.log (B : ℝ) := by
      rw [← Real.exp_le_exp, Real.exp_log hB_pos]; exact hBe1
    have halog : 3 ≤ α * Real.log (B : ℝ) := (div_le_iff₀ hα).mp hlog3 |>.trans_eq (by ring)
    have hcond : 1 / 2 < α * Real.log (B : ℝ) := by linarith
    have hdecay := (primePowerWeilTail_elem_and_chebyshev_abel_bounds hα (fun _ => 0) (fun _ => by simp)
      (fun _ => 0) hB2).2.2.2.2 1 (by convert hBe1 using 2; ring)
    rw [Real.rpow_one] at hdecay
    have hsq_le : Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2) ≤ (B : ℝ)⁻¹ :=
      (le_div_iff₀ hB_pos).mpr (by rw [mul_comm]; exact hdecay) |>.trans_eq (one_div (B : ℝ))
    have hbr_le : 1 + 1 / (α * Real.log (B : ℝ) - 1 / 2) ≤ 7 / 5 := by
      have h1 : 5 / 2 ≤ α * Real.log (B : ℝ) - 1 / 2 := by linarith
      have h2 : 1 / (α * Real.log (B : ℝ) - 1 / 2) ≤ 2 / 5 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hbd : weilTailChebyshevAbelBound α S_inf B ≤ C * (B : ℝ)⁻¹ := by
      unfold weilTailChebyshevAbelBound
      have hL_nn : 0 ≤ (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) := by
        have hc1 : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
        positivity
      have h1 : (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) *
            (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) ≤ C := by
        dsimp only [C]; exact mul_le_mul_of_nonneg_left hbr_le hL_nn
      calc (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) *
            (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) * Real.sqrt (B : ℝ) *
            Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)
          = ((Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * S_inf) *
              (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2))) *
              (Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)) := by ring
        _ ≤ C * (B : ℝ)⁻¹ := mul_le_mul h1 hsq_le (by positivity) hC_nn
    have hC_lt : C * (B : ℝ)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hB_pos]
      have hC_lt2 : C < (B : ℝ) * ε := (div_lt_iff₀ hε).mp hBe2
      linarith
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
    intro N α Δt lmin hα hΔ hlmin t hsep χZ hχ A_arch hA B hB hcond hpref hgap
    dsimp only
    have hsplit := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 B N χZ hχ hα t
    have hW_eq : A_arch - weilGramPrimeMatrix N χZ α t =
        (A_arch - weilGramPrimePrefixMatrix B N χZ α t) + (-weilGramPrimeTailMatrix B N χZ α t) := by
      rw [hsplit.1]; abel
    have hHerm_sum : ((A_arch - weilGramPrimePrefixMatrix B N χZ α t) +
        (-weilGramPrimeTailMatrix B N χZ α t)).IsHermitian := by
      rw [← hW_eq]
      exact hA.sub (hsplit.1 ▸ hsplit.2.1.add hsplit.2.2.1)
    have htail_bd := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.2.1
      hα hΔ χZ hχ hB hcond t hsep
    have htrans := rayleigh_margin_transfer_from_lcmAnchor_prefix.2.2.1
      (A_arch - weilGramPrimePrefixMatrix B N χZ α t) (-weilGramPrimeTailMatrix B N χZ α t)
      hHerm_sum hlmin hgap hpref htail_bd
    rw [hW_eq]
    exact ⟨hHerm_sum, htrans⟩
  refine ⟨@hfixed, ?_, ?_⟩
  · intro α Δt lmin hα hΔ hlmin t hsep χZ hχ A_arch hA b₀ hb₀ hpref
    set S_inf : ℝ := gaborUniformSchurInf (1 / (8 * α)) Δt
    have hS_nn : 0 ≤ S_inf := by
      have ha' : 0 < 1 / (8 * α) := by positivity
      have hq1 : Real.exp (-(1 / (8 * α)) * Δt ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [ha', sq_pos_of_pos hΔ])
      unfold S_inf gaborUniformSchurInf
      exact div_nonneg (by linarith [Real.exp_pos (-(1 / (8 * α)) * Δt ^ 2)]) (by linarith)
    obtain ⟨B₀, _, hB₀⟩ := allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.2.2 hα hS_nn hlmin
    set b_star : ℕ := max b₀ B₀
    have hb_ge0 : b₀ ≤ b_star := le_max_left _ _
    have hb_dvd : b_star ∣ lcmAnchorB b_star := by
      unfold lcmAnchorB Nat.lcmUpto
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by lia, le_rfl⟩)
    have hL_ge : B₀ ≤ lcmAnchorB b_star :=
      (le_max_right b₀ B₀).trans (Nat.le_of_dvd (Nat.lcmUpto_pos b_star) hb_dvd)
    have hL_ge2 : 2 ≤ lcmAnchorB b_star := (by lia : 2 ≤ b₀).trans (hb_ge0.trans (Nat.le_of_dvd (Nat.lcmUpto_pos b_star) hb_dvd))
    obtain ⟨hcond, htail_lt⟩ := hB₀ (lcmAnchorB b_star) hL_ge
    refine ⟨b_star, hb_ge0, fun N => ?_⟩
    obtain ⟨hHerm, _, hpd, heig⟩ := hfixed hα hΔ hlmin (t N) (hsep N) χZ hχ (A_arch N) (hA N)
      hL_ge2 hcond (hpref b_star hb_ge0 N) htail_lt
    exact ⟨hHerm, hpd, heig⟩
  · intro N_cut α hα t₀ ρ m Q_weil hcrit hid
    have hcon := rayleigh_margin_transfer_from_lcmAnchor_prefix.2.2.2 N_cut hα t₀ ρ m Q_weil hcrit hid
    exact ⟨hcon.1, hcon.2, fun N tN Z hZ =>
      (multiFreqGaussian_fourier_conv_parseval_and_critical_psd Finset.univ hα tN (fun _ => 1)).2.2.2.2
        N tN Z hZ |>.2⟩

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
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ)) ≠ 1 := by
  intro heq
  have hA_pos : 0 < A := lt_trans hk_pos hk_lt
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (A : ℂ)) =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (A : ℝ) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, Complex.one_re] at hre
  have hθ_pos : 0 < 2 * Real.pi * (k : ℝ) / (A : ℝ) := by positivity [Real.pi_pos]
  have hθ_lt : 2 * Real.pi * (k : ℝ) / (A : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (A : ℝ))]
    have hkA : (k : ℝ) < (A : ℝ) := by exact_mod_cast hk_lt
    nlinarith [Real.pi_pos]
  by_cases hpi : 2 * Real.pi * (k : ℝ) / (A : ℝ) ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hθ_pos.le, hpi⟩) hθ_pos
    rw [Real.cos_zero] at hlt; linarith
  · push Not at hpi
    set φ : ℝ := 2 * Real.pi - 2 * Real.pi * (k : ℝ) / (A : ℝ)
    have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
    have hφ_le : φ ≤ Real.pi := by dsimp only [φ]; linarith
    have hcos_eq : Real.cos φ = Real.cos (2 * Real.pi * (k : ℝ) / (A : ℝ)) := by
      dsimp only [φ]; rw [Real.cos_two_pi_sub]
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hφ_pos.le, hφ_le⟩) hφ_pos
    rw [Real.cos_zero, hcos_eq] at hlt; linarith

private lemma dft_sum_zero_of_root {A : ℕ} {r : ℂ} (hrA : r ^ A = 1) (hr1 : r ≠ 1) :
    ∑ m ∈ Finset.range A, r ^ m = 0 := by
  have hgeom : ∀ N : ℕ, (r - 1) * ∑ m ∈ Finset.range N, r ^ m = r ^ N - 1 := fun N => by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hA := hgeom A; rw [hrA, sub_self] at hA
  exact (mul_eq_zero.mp hA).resolve_left (sub_ne_zero.mpr hr1)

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
  have hdft_eq : ∀ d m : ℕ, dftHarmonicVector d m =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))) ^ m := fun d m => by
    unfold dftHarmonicVector; rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hgen : ∀ (B p : ℕ), p.Prime → p ≤ B →
      p ∣ squarorialAnchorB B ∧ p ^ 2 ∣ squarorialAnchorB B ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector p m = 0) ∧
      (∑ m ∈ Finset.range (squarorialAnchorB B), dftHarmonicVector (p ^ 2) m = 0) := by
    intro B p hp hpB
    have hmem : p ∈ (Finset.range (B + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp⟩
    have hp_dvd_P : p ∣ _root_.primorial B := by unfold _root_.primorial; exact Finset.dvd_prod_of_mem _ hmem
    have hp_dvd_S : p ∣ squarorialAnchorB B :=
      dvd_trans hp_dvd_P (by unfold squarorialAnchorB; rw [sq]; exact dvd_mul_right _ _)
    have hp2_dvd_S : p ^ 2 ∣ squarorialAnchorB B := by unfold squarorialAnchorB; exact pow_dvd_pow_of_dvd hp_dvd_P 2
    have hp2_ge : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
    simp_rw [hdft_eq]
    exact ⟨hp_dvd_S, hp2_dvd_S,
      (bisected_anchor_dft_orthogonality hp.two_le hp_dvd_S).2.2,
      (bisected_anchor_dft_orthogonality hp2_ge hp2_dvd_S).2.2⟩
  have hortho : ∀ {A d₁ d₂ : ℕ}, 1 ≤ A → 2 ≤ d₁ → 2 ≤ d₂ → d₁ ∣ A → d₂ ∣ A →
      ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₂ m) =
        if d₁ = d₂ then (A : ℂ) else 0 := by
    intro A d₁ d₂ hA hd1 hd2 h1d h2d
    have hA_ne : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hd1_ne : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hd2_ne : (d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hconj : ∀ m : ℕ, starRingEnd ℂ (dftHarmonicVector d₂ m) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (d₂ : ℂ))) := fun m => by
      unfold dftHarmonicVector; rw [← Complex.exp_conj]; congr 1
      rw [map_div₀, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast, Complex.conj_natCast, map_ofNat]; ring
    by_cases heq : d₁ = d₂
    · subst heq; simp only [↓reduceIte]
      calc ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₁ m)
          = ∑ _ ∈ Finset.range A, (1 : ℂ) := Finset.sum_congr rfl fun m _ => by
              rw [hconj m]; unfold dftHarmonicVector; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        _ = (A : ℂ) := by simp
    · simp only [heq, ↓reduceIte]
      set a₁ : ℕ := A / d₁; set a₂ : ℕ := A / d₂
      have ha1_mul : d₁ * a₁ = A := Nat.mul_div_cancel' h1d
      have ha2_mul : d₂ * a₂ = A := Nat.mul_div_cancel' h2d
      have ha1_pos : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd hA h1d) (by lia)
      have ha2_pos : 0 < a₂ := Nat.div_pos (Nat.le_of_dvd hA h2d) (by lia)
      have ha1_lt : a₁ < A := by nlinarith
      have ha2_lt : a₂ < A := by nlinarith
      have ha_ne : a₁ ≠ a₂ := fun ha => heq (Nat.eq_of_mul_eq_mul_right ha1_pos (ha1_mul.trans (ha2_mul.symm.trans (by rw [ha]))))
      have hd1_eq : (d₁ : ℂ)⁻¹ = (a₁ : ℂ) / (A : ℂ) := by
        have : (d₁ : ℂ) * (a₁ : ℂ) = (A : ℂ) := by exact_mod_cast ha1_mul
        field_simp [hd1_ne, hA_ne]; linear_combination -this
      have hd2_eq : (d₂ : ℂ)⁻¹ = (a₂ : ℂ) / (A : ℂ) := by
        have : (d₂ : ℂ) * (a₂ : ℂ) = (A : ℂ) := by exact_mod_cast ha2_mul
        field_simp [hd2_ne, hA_ne]; linear_combination -this
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have hk_pos : 0 < a₂ - a₁ := by lia
        have hk_lt : a₂ - a₁ < A := by lia
        let r : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((a₂ - a₁ : ℕ) : ℂ) / (A : ℂ)))
        have hrA : r ^ A = 1 := by
          dsimp only [r]; rw [← Complex.exp_natCast_mul]
          have harg : (A : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I * ((a₂ - a₁ : ℕ) : ℂ) / (A : ℂ)) =
              -((((a₂ - a₁ : ℕ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by field_simp [hA_ne]
          rw [harg, Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
        have hr1 : r ≠ 1 := fun hr_eq => exp_two_pi_mul_I_sub_ne_one hk_pos hk_lt (by
          have := congrArg Inv.inv hr_eq; dsimp only [r] at this; rwa [← Complex.exp_neg, neg_neg, inv_one] at this)
        calc ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₂ m)
            = ∑ m ∈ Finset.range A, r ^ m := Finset.sum_congr rfl fun m _ => by
                rw [hconj m]; unfold dftHarmonicVector; dsimp only [r]
                rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1
                rw [div_eq_mul_inv, div_eq_mul_inv, hd1_eq, hd2_eq, Nat.cast_sub (le_of_lt hlt)]; ring
          _ = 0 := dft_sum_zero_of_root hrA hr1
      · have hk_pos : 0 < a₁ - a₂ := by lia
        have hk_lt : a₁ - a₂ < A := by lia
        let r : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a₁ - a₂ : ℕ) : ℂ) / (A : ℂ))
        have hrA : r ^ A = 1 := by
          dsimp only [r]; rw [← Complex.exp_natCast_mul]
          have harg : (A : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a₁ - a₂ : ℕ) : ℂ) / (A : ℂ)) =
              ((a₁ - a₂ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hA_ne]
          rw [harg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
        have hr1 : r ≠ 1 := exp_two_pi_mul_I_sub_ne_one hk_pos hk_lt
        calc ∑ m ∈ Finset.range A, dftHarmonicVector d₁ m * starRingEnd ℂ (dftHarmonicVector d₂ m)
            = ∑ m ∈ Finset.range A, r ^ m := Finset.sum_congr rfl fun m _ => by
                rw [hconj m]; unfold dftHarmonicVector; dsimp only [r]
                rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1
                rw [div_eq_mul_inv, div_eq_mul_inv, hd1_eq, hd2_eq, Nat.cast_sub (le_of_lt hgt)]; ring
          _ = 0 := dft_sum_zero_of_root hrA hr1
  have hequi : ∀ {A d r : ℕ}, 1 ≤ d → d ∣ A → r < d →
      ((Finset.range A).filter (fun m => m % d = r)).card = A / d := by
    intro A d r hd hdvd hr; rw [← Finset.card_range (A / d)]
    refine Finset.card_nbij (fun m => m / d) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdvd]; exact hm.1)))
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, hab, ha.2, hb.2]
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_range] at hq
      refine ⟨d * q + r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩), ?_⟩
      · have hmul : d * (A / d) = A := Nat.mul_div_cancel' hdvd
        have hq1 : q + 1 ≤ A / d := hq; nlinarith
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
  have hconc : squarorialAnchorB 2 = 4 ∧ squarorialAnchorB 3 = 36 ∧
      squarorialAnchorB 5 = squarorial30Anchor ∧ squarorial30Anchor = 900 ∧
      lcmAnchorB 5 ∣ squarorial30Anchor ∧
      ((Finset.range 900).filter (fun m => m % 2 = 0)).card = 450 ∧
      ((Finset.range 900).filter (fun m => m % 3 = 0)).card = 300 ∧
      ((Finset.range 900).filter (fun m => m % 5 = 0)).card = 180 ∧
      ((Finset.range 900).filter (fun m => m % 4 = 0)).card = 225 ∧
      ((Finset.range 900).filter (fun m => m % 9 = 0)).card = 100 ∧
      ((Finset.range 900).filter (fun m => m % 25 = 0)).card = 36 := by
    have hp2 : _root_.primorial 2 = 2 := by
      unfold _root_.primorial
      have hf : (Finset.range 3).filter Nat.Prime = {2} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hp⟩ => by have := hp.two_le; lia, fun hx => hx ▸ ⟨by norm_num, Nat.prime_two⟩⟩
      rw [hf, Finset.prod_singleton]
    have hp3 : _root_.primorial 3 = 6 := by
      unfold _root_.primorial
      have hf : (Finset.range 4).filter Nat.Prime = {2, 3} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hp⟩ => by have := hp.two_le; lia,
          fun h => h.elim (fun h2 => h2 ▸ ⟨by norm_num, Nat.prime_two⟩) (fun h3 => h3 ▸ ⟨by norm_num, Nat.prime_three⟩)⟩
      rw [hf, Finset.prod_pair (by norm_num)]; norm_num
    have hp5 : _root_.primorial 5 = 30 := by
      unfold _root_.primorial
      have hf : (Finset.range 6).filter Nat.Prime = {2, 3, 5} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hx, hp⟩; have h2 := hp.two_le
          have hne4 : x ≠ 4 := fun h4 => (by norm_num : ¬ Nat.Prime 4) (h4 ▸ hp)
          lia
        · rintro (rfl | rfl | rfl)
          · exact ⟨by norm_num, Nat.prime_two⟩
          · exact ⟨by norm_num, Nat.prime_three⟩
          · exact ⟨by norm_num, by norm_num⟩
      rw [hf, Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]; norm_num
    have hL5_dvd : lcmAnchorB 5 ∣ squarorial30Anchor := by
      unfold lcmAnchorB Nat.lcmUpto squarorial30Anchor
      refine Finset.lcm_dvd fun x hx => ?_
      have hx_b := Finset.mem_Icc.mp hx
      rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by lia) with rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ?_, rfl, hL5_dvd, hequi (by norm_num) (by norm_num) (by norm_num),
      hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num),
      hequi (by norm_num) (by norm_num) (by norm_num), hequi (by norm_num) (by norm_num) (by norm_num),
      hequi (by norm_num) (by norm_num) (by norm_num)⟩
    · unfold squarorialAnchorB; rw [hp2]; norm_num
    · unfold squarorialAnchorB; rw [hp3]; norm_num
    · unfold squarorialAnchorB squarorial30Anchor; rw [hp5]; norm_num
  refine ⟨hgen, @hortho, @hequi, hconc, fun N {α} hα t χZ hχ =>
    (allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound.1 899 N χZ hχ hα t).1,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.1,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.2⟩

end

#print axioms rhGuard25_gershgorin_nyquist_collapse_and_arch_exhaustion
#print axioms allDim_weilPrime_prefix_tail_splitting_and_uniform_tail_op_bound
#print axioms allDim_weil_rayleigh_margin_transfer_to_posDef_and_grh5
#print axioms generalized_squarorial_dft_orthogonality_and_900_weil_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
