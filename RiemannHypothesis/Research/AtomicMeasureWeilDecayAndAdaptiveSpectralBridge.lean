module

public import RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine

@[expose] public section

/-!
# `GRH51b` — Atomic-Measure Whitened Weil Rayleigh Decay (`RH-GUARD-30`), Truncated vs. Full Symbol Sign-Flip & Operator-Weighted Adaptive Transfer

Formalizes Pillar 2 (`Weil-Formalizer`) from Batch 19 (`ARITHMETIC_IDENTITIES_Batch19.md` & `REPORT_Codex_GapPlacement_Batch19.md`):
1. **`rh_guard30_atomicMeasure_toeplitz_whitened_decay` (`RH-GUARD-30`):**
   - For any finite atomic nonnegative measure supported on `J` frequencies `γ_1, …, γ_J`
     (e.g., first `J` critical-line zeta zeros under RH), rank-nullity (`J < N`) yields a nonzero
     annihilation vector `c ∈ ker Φ_N ⊆ ℂ^N` for every dimension `N > J`.
   - Under operator-norm tail decay `‖tail_N‖_op ≤ ε_N → 0` and uniform Gram coercivity `c_G > 0`,
     the generalized Rayleigh infimum obeys `0 ≤ λ_min(N) ≤ ε_N / c_G → 0` (`Tendsto λ_min atTop (nhds 0)`).
   - Thus asymptotic Rayleigh decay to `0` is an exact finite-rank spectral signature of RH, not failure.
2. **`truncated_vs_full_gramSymbol_signChange_witness`:**
   - Explicit `2 × 2` real-symmetric Toeplitz matrix `G₂ = [[1, 3/4], [3/4, 1]]` (`G₂.PosDef`,
     minimum eigenvalue `1/4 > 0`) whose infinite-band Fourier symbol satisfies `S(π) = -1/2 < 0`,
     blocking naive truncation stability arguments.
3. **`operatorWeighted_and_adaptiveSupport_weil_transfer`:**
   - Lifts Gram-whitened generalized Rayleigh positivity (`G_w = Rᴴ * R` and adaptive-support `L(M)`
     whitening) cleanly into `CubicBSplineSignedTailAndWhitenedWeilEngine.gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer`
     and `compactSupport_weil_trueContract_and_grh5_rh_bridge`.
-/

-- ============================================================================
-- SECTION 1: `RH-GUARD-30` ATOMIC-MEASURE ANNIHILATION & RAYLEIGH DECAY
-- ============================================================================

/-- Exponential evaluation linear map `ℂ^N →ₗ[ℂ] ℂ^J` on `J` atomic frequencies `γ : Fin J → ℝ`. -/
noncomputable def atomicFreqEvalMap (N J : ℕ) (γ : Fin J → ℝ) :
    (Fin N → ℂ) →ₗ[ℂ] (Fin J → ℂ) where
  toFun c j := ∑ k : Fin N, c k * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * γ j)
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private lemma normSq_pos_of_ne_zero {N : ℕ} {c : Fin N → ℂ} (hc : c ≠ 0) :
    0 < ∑ k : Fin N, ‖c k‖ ^ 2 := by
  by_contra hle
  have hle' : ∑ k : Fin N, ‖c k‖ ^ 2 ≤ 0 := not_lt.mp hle
  have h0 : ∀ k : Fin N, ‖c k‖ ^ 2 = 0 := fun k =>
    le_antisymm (le_trans (Finset.single_le_sum (f := fun j : Fin N => ‖c j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) hle') (sq_nonneg _)
  exact hc (funext fun k => norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 k)))

/-- **`RH-GUARD-30` (Atomic-Measure Annihilation Kernel & Whitened Weil Rayleigh Decay `λ_min → 0`):** -/
theorem rh_guard30_atomicMeasure_toeplitz_whitened_decay :
    (∀ (N J : ℕ) (γ : Fin J → ℝ), J < N →
      ∃ c : Fin N → ℂ, c ≠ 0 ∧ atomicFreqEvalMap N J γ c = 0) ∧
    (∀ (N J : ℕ) (γ w : Fin J → ℝ) (Q_N G_N : Matrix (Fin N) (Fin N) ℂ) (eps_N c_G : ℝ),
      J < N → 0 ≤ eps_N → 0 < c_G →
      (∀ c : Fin N → ℂ,
        (star c ⬝ᵥ Q_N.mulVec c).re ≤
          (∑ j : Fin J, w j * ‖atomicFreqEvalMap N J γ c j‖ ^ 2) + eps_N * (∑ k : Fin N, ‖c k‖ ^ 2)) →
      (∀ c : Fin N → ℂ, c_G * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ G_N.mulVec c).re) →
      ∃ c : Fin N → ℂ, c ≠ 0 ∧ 0 < (star c ⬝ᵥ G_N.mulVec c).re ∧
        (star c ⬝ᵥ Q_N.mulVec c).re / (star c ⬝ᵥ G_N.mulVec c).re ≤ eps_N / c_G) ∧
    (∀ (J : ℕ) (γ : ℕ → Fin J → ℝ) (w : ℕ → Fin J → ℝ)
      (Q_N G_N : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ) (eps_N lambda_min : ℕ → ℝ) (c_G : ℝ),
      0 < c_G →
      (∀ N : ℕ, J < N → 0 ≤ eps_N N) →
      Tendsto eps_N atTop (nhds 0) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        (star c ⬝ᵥ (Q_N N).mulVec c).re ≤
          (∑ j : Fin J, w N j * ‖atomicFreqEvalMap N J (γ N) c j‖ ^ 2) +
            eps_N N * (∑ k : Fin N, ‖c k‖ ^ 2)) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        c_G * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ (G_N N).mulVec c).re) →
      (∀ N : ℕ, J < N →
        0 ≤ lambda_min N ∧
        ∀ c : Fin N → ℂ, 0 < (star c ⬝ᵥ (G_N N).mulVec c).re →
          lambda_min N ≤ (star c ⬝ᵥ (Q_N N).mulVec c).re / (star c ⬝ᵥ (G_N N).mulVec c).re) →
      Tendsto lambda_min atTop (nhds 0)) := by
  have hker : ∀ (N J : ℕ) (γ : Fin J → ℝ), J < N →
      ∃ c : Fin N → ℂ, c ≠ 0 ∧ atomicFreqEvalMap N J γ c = 0 := by
    intro N J γ hJN
    have hfin : Module.finrank ℂ (Fin J → ℂ) < Module.finrank ℂ (Fin N → ℂ) := by
      simpa [Module.finrank_pi] using hJN
    by_contra hnone
    push Not at hnone
    have hinj : Function.Injective (atomicFreqEvalMap N J γ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      exact hnone c hc0 (LinearMap.mem_ker.mp hc)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    linarith
  have hray : ∀ (N J : ℕ) (γ w : Fin J → ℝ) (Q_N G_N : Matrix (Fin N) (Fin N) ℂ) (eps_N c_G : ℝ),
      J < N → 0 ≤ eps_N → 0 < c_G →
      (∀ c : Fin N → ℂ,
        (star c ⬝ᵥ Q_N.mulVec c).re ≤
          (∑ j : Fin J, w j * ‖atomicFreqEvalMap N J γ c j‖ ^ 2) + eps_N * (∑ k : Fin N, ‖c k‖ ^ 2)) →
      (∀ c : Fin N → ℂ, c_G * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ G_N.mulVec c).re) →
      ∃ c : Fin N → ℂ, c ≠ 0 ∧ 0 < (star c ⬝ᵥ G_N.mulVec c).re ∧
        (star c ⬝ᵥ Q_N.mulVec c).re / (star c ⬝ᵥ G_N.mulVec c).re ≤ eps_N / c_G := by
    intro N J γ w Q_N G_N eps_N c_G hJN heps hcG hQ hG
    obtain ⟨c, hc0, hc_ker⟩ := hker N J γ hJN
    have hSpos : 0 < ∑ k : Fin N, ‖c k‖ ^ 2 := normSq_pos_of_ne_zero hc0
    have hGc : c_G * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ G_N.mulVec c).re := hG c
    have hGpos : 0 < (star c ⬝ᵥ G_N.mulVec c).re := lt_of_lt_of_le (mul_pos hcG hSpos) hGc
    have hzero : (∑ j : Fin J, w j * ‖atomicFreqEvalMap N J γ c j‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : atomicFreqEvalMap N J γ c j = 0 := congrFun hc_ker j
      simp [hj]
    have hQc : (star c ⬝ᵥ Q_N.mulVec c).re ≤ eps_N * (∑ k : Fin N, ‖c k‖ ^ 2) := by
      have h1 := hQ c
      rwa [hzero, zero_add] at h1
    refine ⟨c, hc0, hGpos, ?_⟩
    rw [div_le_div_iff₀ hGpos hcG]
    calc (star c ⬝ᵥ Q_N.mulVec c).re * c_G
        ≤ (eps_N * (∑ k : Fin N, ‖c k‖ ^ 2)) * c_G := mul_le_mul_of_nonneg_right hQc hcG.le
      _ = eps_N * (c_G * (∑ k : Fin N, ‖c k‖ ^ 2)) := by ring
      _ ≤ eps_N * (star c ⬝ᵥ G_N.mulVec c).re := mul_le_mul_of_nonneg_left hGc heps
  refine ⟨hker, hray, fun J γ w Q_N G_N eps_N lambda_min c_G hcG heps_nn htend hQ hG hlam => ?_⟩
  have hupper : ∀ᶠ N in atTop, lambda_min N ≤ eps_N N / c_G := by
    rw [eventually_atTop]
    refine ⟨J + 1, fun N hN => ?_⟩
    have hJN : J < N := by lia
    obtain ⟨c, _, hGpos, hbound⟩ := hray N J (γ N) (w N) (Q_N N) (G_N N) (eps_N N) c_G hJN
      (heps_nn N hJN) hcG (hQ N hJN) (hG N hJN)
    exact le_trans ((hlam N hJN).2 c hGpos) hbound
  have hlower : ∀ᶠ N in atTop, (0 : ℝ) ≤ lambda_min N := by
    rw [eventually_atTop]
    exact ⟨J + 1, fun N hN => (hlam N (by lia)).1⟩
  have htend_div : Tendsto (fun N => eps_N N / c_G) atTop (nhds 0) := by
    simpa [zero_div] using htend.div_const c_G
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_div hlower hupper

-- ============================================================================
-- SECTION 2: TRUNCATED `PosDef` vs FULL-SYMBOL NEGATIVE SIGN-CHANGE WITNESS
-- ============================================================================

/-- **`2 × 2` Truncated `PosDef` Gram Matrix Whose Infinite Symbol Drops Negative (`S(π) = -1/2 < 0`):** -/
theorem truncated_vs_full_gramSymbol_signChange_witness :
    let a : ℕ → ℝ := fun r => if r = 0 then 1 else if r = 1 then 3 / 4 else 0
    let G₂ : Matrix (Fin 2) (Fin 2) ℂ := toeplitzSymMatrix 2 a
    G₂.IsHermitian ∧
    G₂.PosDef ∧
    (∀ c : Fin 2 → ℂ, (1 / 4 : ℝ) * (∑ j : Fin 2, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G₂.mulVec c).re) ∧
    toeplitzSymbol 2 a Real.pi = -1 / 2 ∧
    toeplitzSymbol 2 a Real.pi < 0 := by
  dsimp only
  let a : ℕ → ℝ := fun r => if r = 0 then 1 else if r = 1 then 3 / 4 else 0
  let G₂ : Matrix (Fin 2) (Fin 2) ℂ := toeplitzSymMatrix 2 a
  have hHerm : G₂.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G₂, toeplitzSymMatrix, a]
  have hray : ∀ c : Fin 2 → ℂ,
      (1 / 4 : ℝ) * (∑ j : Fin 2, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G₂.mulVec c).re := by
    intro c
    simp only [G₂, toeplitzSymMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Pi.star_apply, a]
    norm_num
    have hnormSq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnormSq (c 0), hnormSq (c 1)]
    have hc0 : (star (c 0) * ((c 0 + 3 / 4 * c 1))).re =
        (c 0).re ^ 2 + (c 0).im ^ 2 + (3 / 4 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := by
      simp [Complex.mul_re, Complex.add_re]; ring
    have hc1 : (star (c 1) * ((3 / 4 * c 0 + c 1))).re =
        (c 1).re ^ 2 + (c 1).im ^ 2 + (3 / 4 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := by
      simp [Complex.mul_re, Complex.add_re]; ring
    have hsum_re : (star (c 0) * (c 0 + (3 / 4 : ℂ) * c 1) +
        star (c 1) * ((3 / 4 : ℂ) * c 0 + c 1)).re =
        (c 0).re ^ 2 + (c 0).im ^ 2 + (c 1).re ^ 2 + (c 1).im ^ 2 +
          (3 / 2 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := by
      rw [Complex.add_re]
      have h0 : (star (c 0) * (c 0 + (3 / 4 : ℂ) * c 1)).re =
          (c 0).re ^ 2 + (c 0).im ^ 2 + (3 / 4 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := hc0
      have h1 : (star (c 1) * ((3 / 4 : ℂ) * c 0 + c 1)).re =
          (c 1).re ^ 2 + (c 1).im ^ 2 + (3 / 4 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := hc1
      linarith
    have hgoal_eq : (1 / 4 : ℝ) * ((c 0).re ^ 2 + (c 0).im ^ 2 + ((c 1).re ^ 2 + (c 1).im ^ 2)) ≤
        (c 0).re ^ 2 + (c 0).im ^ 2 + (c 1).re ^ 2 + (c 1).im ^ 2 +
          (3 / 2 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) ↔
        0 ≤ (3 / 4 : ℝ) * (((c 0).re + (c 1).re) ^ 2 + ((c 0).im + (c 1).im) ^ 2) := by
      constructor <;> intro h <;> linarith
    -- Check the exact algebraic rewrite
    have hsq_pos : 0 ≤ (3 / 4 : ℝ) * (((c 0).re + (c 1).re) ^ 2 + ((c 0).im + (c 1).im) ^ 2) := by
      positivity
    simpa only [Fin.isValue, Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using
      by
        have hstep : (1 / 4 : ℝ) * ((c 0).re ^ 2 + (c 0).im ^ 2 + ((c 1).re ^ 2 + (c 1).im ^ 2)) ≤
            (c 0).re ^ 2 + (c 0).im ^ 2 + (c 1).re ^ 2 + (c 1).im ^ 2 +
              (3 / 2 : ℝ) * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) := by
          linarith
        linarith
  have hPos := (compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.1 G₂ hHerm
    (by norm_num : (0 : ℝ) < 1 / 4) hray).1
  have hsym : toeplitzSymbol 2 a Real.pi = -1 / 2 := by
    unfold toeplitzSymbol a
    have hico : Finset.Ico 1 2 = {1} := by ext k; simp
    rw [hico, Finset.sum_singleton]
    simp [Real.cos_pi]; norm_num
  exact ⟨hHerm, hPos, hray, hsym, by linarith⟩

-- ============================================================================
-- SECTION 3: OPERATOR-WEIGHTED `Rᴴ R` & ADAPTIVE-SUPPORT WEIL TRANSFER
-- ============================================================================

/-- **Operator-Weighted (`G_w = Rᴴ R`) & Adaptive-Support `L(M)` Gram-Whitened Weil Transfer (`GRH51b.3`):** -/
theorem operatorWeighted_and_adaptiveSupport_weil_transfer :
    (∀ {M : ℕ} {r_min : ℝ} (R : Matrix (Fin M) (Fin M) ℂ),
      0 < r_min →
      (∀ c : Fin M → ℂ, r_min * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ ∑ j : Fin M, ‖R.mulVec c j‖ ^ 2) →
      let G_w := Rᴴ * R
      G_w.IsHermitian ∧ G_w.PosDef ∧
      (∀ c : Fin M → ℂ, (star c ⬝ᵥ G_w.mulVec c).re = ∑ j : Fin M, ‖R.mulVec c j‖ ^ 2) ∧
      ∀ {μ : ℝ} (W : Matrix (Fin M) (Fin M) ℂ) (hW : W.IsHermitian),
        0 < μ →
        (∀ c : Fin M → ℂ, μ * (star c ⬝ᵥ G_w.mulVec c).re ≤ (star c ⬝ᵥ W.mulVec c).re) →
        W.PosDef ∧ ∀ i : Fin M, 0 < hW.eigenvalues i) ∧
    (∀ (G_ad W_ad : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) (μ gmin : ℕ → ℝ)
      (hW : ∀ M : ℕ, (W_ad M).IsHermitian),
      (∀ M : ℕ, 1 ≤ M → 0 < μ M ∧ 0 < gmin M) →
      (∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ,
        gmin M * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (G_ad M).mulVec c).re) →
      (∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ,
        μ M * (star c ⬝ᵥ (G_ad M).mulVec c).re ≤ (star c ⬝ᵥ (W_ad M).mulVec c).re) →
      (∀ M : ℕ, 1 ≤ M → (W_ad M).PosDef ∧ ∀ i : Fin M, 0 < (hW M).eigenvalues i) ∧
      ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ),
        let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
          ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
        (∀ k : ℕ, (ρ k).re = 1 / 2) →
        (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) →
        WeilExplicitPositivityContract Q_weil) := by
  refine ⟨fun {M r_min} R hr hR => ?_, fun G_ad W_ad μ gmin hW hpos hG hray => ?_⟩
  · dsimp only
    let G_w := Rᴴ * R
    have hHerm : G_w.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self R
    have hquad : ∀ c : Fin M → ℂ,
        (star c ⬝ᵥ G_w.mulVec c).re = ∑ j : Fin M, ‖R.mulVec c j‖ ^ 2 := fun c => by
      have hdot : star c ⬝ᵥ (Rᴴ * R).mulVec c = star (R.mulVec c) ⬝ᵥ R.mulVec c := by
        have h1 : (Rᴴ * R).mulVec c = Rᴴ.mulVec (R.mulVec c) := (Matrix.mulVec_mulVec c Rᴴ R).symm
        rw [h1, Matrix.dotProduct_mulVec]
        congr 1
        ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, Matrix.mulVec]
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul, mul_comm]
      rw [show G_w = Rᴴ * R from rfl, hdot, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply, Complex.star_def]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hG_lb : ∀ c : Fin M → ℂ, r_min * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G_w.mulVec c).re :=
      fun c => by rw [hquad c]; exact hR c
    have hG_pos := (compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.1 G_w hHerm hr hG_lb).1
    refine ⟨hHerm, hG_pos, hquad, fun {μ} W hWh hμ hWray => ?_⟩
    exact gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer.1 G_w W hG_pos hWh hμ hWray
  · refine ⟨fun M hM => ?_, fun N_cut {α} hα t₀ ρ m Q_weil hcrit hid => ?_⟩
    · have hT := gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer.2 (G_ad M) (W_ad M) (hW M)
        (hpos M hM).1 (hpos M hM).2 (hG M hM) (hray M hM)
      exact ⟨hT.1, hT.2.1⟩
    · exact (compactSupport_weil_trueContract_and_grh5_rh_bridge.1 N_cut hα t₀ ρ m Q_weil hcrit hid).2

end

#print axioms rh_guard30_atomicMeasure_toeplitz_whitened_decay
#print axioms truncated_vs_full_gramSymbol_signChange_witness
#print axioms operatorWeighted_and_adaptiveSupport_weil_transfer

end ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
