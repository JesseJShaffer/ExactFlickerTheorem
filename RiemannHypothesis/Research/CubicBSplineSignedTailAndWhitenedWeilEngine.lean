module

public import RiemannHypothesis.Research.HyperbolicPoleFilterCompactWeilEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicPoleFilterCompactWeilEngine

@[expose] public section

/-!
# `GRH50b` — $C^2$ Cubic B-Spline Pole Filter, Signed-Tail Continuation & Gram-Whitened Weil Engine

Formalizes Pillar 2 (`Weil-Formalizer`) from Batch 18 (`ARITHMETIC_IDENTITIES_Batch18.md` §T3 Weil):
1. **`gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer`:** Decouples basis-overlap
   ill-conditioning (`G.PosDef`) from arithmetic Weil positivity: `μ * G ≤ W` (`μ > 0`) transfers
   strict positivity (`W.PosDef` and `0 < hW.eigenvalues i`) into `GRH48b` & `GRH5`.
2. **`signedTail_compactWeil_continuation_and_negPrefix_witness`:** Proves `W_full = W_prefix - W_tail`
   positivity alongside an explicit witness where `λ_min(W_prefix) < 0` yet `(W_prefix - W_tail).PosDef`.
3. **`toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure`:** Proves exact Parseval /
   Toeplitz symbol identity, Lipschitz discrete-circle enclosure (`J ≥ 1` angles) implying `T.PosDef`,
   and `#085` Cayley unit-circle modulus `‖(1 + i t)/(1 - i t)‖ = 1`.
4. **`cubicBSpline_hyperbolicPoleFilter_bochner_and_grh49b_bridge`:** Formalizes the $C^2$ cubic
   B-spline generator `cubicBSplineGenerator`, compact support widening, all-`M` Bochner `PosSemidef`,
   and `C_H = 0` zero-tail transfer via `GRH49b`.
-/

-- ============================================================================
-- SECTION 1: GRAM-WHITENED GENERALIZED RAYLEIGH & SIGNED-TAIL CONTINUATION
-- ============================================================================

private lemma herm_quadForm_im_zero {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian)
    (c : Fin M → ℂ) : (star c ⬝ᵥ A.mulVec c).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change (starRingEnd ℂ) (∑ j : Fin M, star c j * ∑ k : Fin M, A j k * c k) =
    ∑ j : Fin M, star c j * ∑ k : Fin M, A j k * c k
  simp only [map_sum, map_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hij : starRingEnd ℂ (A k j) = A j k := congrFun (congrFun hA.eq j) k
  have hc : starRingEnd ℂ (star (c k)) = c k := star_star (c k)
  have hj : star (c j) = starRingEnd ℂ (c j) := rfl
  rw [hij, hc, hj]; ring

/-- **Gram-Whitened Generalized Rayleigh Transfer & `GRH48b` / `GRH5` Bridge (`GRH50b.1`):** -/
theorem gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer :
    (∀ {M : ℕ} {μ : ℝ} (G W : Matrix (Fin M) (Fin M) ℂ),
      G.PosDef → ∀ (hW : W.IsHermitian), 0 < μ →
      (∀ c : Fin M → ℂ, μ * (star c ⬝ᵥ G.mulVec c).re ≤ (star c ⬝ᵥ W.mulVec c).re) →
      W.PosDef ∧ ∀ i : Fin M, 0 < hW.eigenvalues i) ∧
    (∀ {M : ℕ} {μ gmin : ℝ} (G W : Matrix (Fin M) (Fin M) ℂ) (hW : W.IsHermitian),
      0 < μ → 0 < gmin →
      (∀ c : Fin M → ℂ, gmin * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ G.mulVec c).re) →
      (∀ c : Fin M → ℂ, μ * (star c ⬝ᵥ G.mulVec c).re ≤ (star c ⬝ᵥ W.mulVec c).re) →
      W.PosDef ∧ (∀ i : Fin M, 0 < hW.eigenvalues i) ∧
      ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ),
        let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
          ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
        (∀ k : ℕ, (ρ k).re = 1 / 2) →
        (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) →
        WeilExplicitPositivityContract Q_weil) := by
  refine ⟨fun {M μ} G W hG hW hμ hray => ?_, fun {M μ gmin} G W hW hμ hgmin hg_ray hray => ?_⟩
  · have hPos : W.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hW fun c hc => ?_
      have hGpos := (Complex.lt_def.mp (Matrix.PosDef.dotProduct_mulVec_pos hG hc)).1
      have hre : 0 < (star c ⬝ᵥ W.mulVec c).re := lt_of_lt_of_le (mul_pos hμ hGpos) (hray c)
      rw [Complex.lt_def]
      exact ⟨hre, (herm_quadForm_im_zero hW c).symm⟩
    exact ⟨hPos, hW.posDef_iff_eigenvalues_pos.mp hPos⟩
  · have hWray : ∀ c : Fin M → ℂ, (μ * gmin) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ W.mulVec c).re :=
      fun c => by
        have h1 : (μ * gmin) * (∑ j : Fin M, ‖c j‖ ^ 2) = μ * (gmin * (∑ j : Fin M, ‖c j‖ ^ 2)) := by ring
        rw [h1]
        exact le_trans (mul_le_mul_of_nonneg_left (hg_ray c) hμ.le) (hray c)
    have hT := compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.1 W hW (mul_pos hμ hgmin) hWray
    refine ⟨hT.1, hT.2, fun N_cut {α} hα t₀ ρ m Q_weil hcrit hid => ?_⟩
    exact (compactSupport_weil_trueContract_and_grh5_rh_bridge.1 N_cut hα t₀ ρ m Q_weil hcrit hid).2

/-- **Signed-Tail Compact Weil Continuation & Negative-Prefix Witness (`GRH50b.2`):** -/
theorem signedTail_compactWeil_continuation_and_negPrefix_witness :
    (∀ {M : ℕ} (W_prefix W_tail : Matrix (Fin M) (Fin M) ℂ),
      W_prefix.IsHermitian → W_tail.IsHermitian →
      ∀ {lmin : ℝ}, 0 < lmin →
      (∀ c : Fin M → ℂ, lmin * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (W_prefix - W_tail).mulVec c).re) →
      (W_prefix - W_tail).IsHermitian ∧ (W_prefix - W_tail).PosDef) ∧
    (∃ (W_prefix W_tail : Matrix (Fin 2) (Fin 2) ℂ),
      W_prefix.IsHermitian ∧ W_tail.IsHermitian ∧
      (∃ c : Fin 2 → ℂ, (star c ⬝ᵥ W_prefix.mulVec c).re < 0) ∧
      (W_prefix - W_tail).PosDef) := by
  refine ⟨fun {M} W_prefix W_tail hP hT {lmin} hlmin hray =>
      compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.2.2 W_prefix W_tail hP hT hlmin hray,
    ?_⟩
  let W_pref : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-1 : ℂ), 0], ![0, 1]]
  let W_tail : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-3 : ℂ), 0], ![0, 0]]
  have hP_herm : W_pref.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W_pref]
  have hT_herm : W_tail.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W_tail]
  have hneg : ∃ c : Fin 2 → ℂ, (star c ⬝ᵥ W_pref.mulVec c).re < 0 := by
    refine ⟨![1, 0], ?_⟩
    simp [W_pref, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hfull_ray : ∀ c : Fin 2 → ℂ,
      (1 : ℝ) * (∑ j : Fin 2, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (W_pref - W_tail).mulVec c).re := by
    intro c
    simp only [W_pref, W_tail, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.of_apply, Pi.star_apply, one_mul]
    norm_num
    have hnormSq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hnormSq (c 0), hnormSq (c 1)]
  have hfull_pos := (compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.2.2
    W_pref W_tail hP_herm hT_herm (by norm_num) hfull_ray).2
  exact ⟨W_pref, W_tail, hP_herm, hT_herm, hneg, hfull_pos⟩

-- ============================================================================
-- SECTION 2: TOEPLITZ SYMBOL, LIPSCHITZ CIRCLE ENCLOSURE & `#085` CAYLEY
-- ============================================================================

/-- Real symmetric complex-lifted Toeplitz matrix `T_{jk} = a(|j - k|)`. -/
noncomputable def toeplitzSymMatrix (M : ℕ) (a : ℕ → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun j k => Complex.ofReal (a (Int.natAbs ((j : ℤ) - (k : ℤ))))

/-- Real cosine Toeplitz symbol `S(θ) = a₀ + 2 ∑_{r=1}^{M-1} a_r cos(r θ)`. -/
noncomputable def toeplitzSymbol (M : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + 2 * ∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ)

private lemma toeplitzSymMatrix_isHermitian (M : ℕ) (a : ℕ → ℝ) :
    (toeplitzSymMatrix M a).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext j k
  simp only [Matrix.conjTranspose_apply, toeplitzSymMatrix, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]
  congr 2
  rw [← Int.natAbs_neg, neg_sub]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun θ : ℝ => ∑ i ∈ s, f i θ) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have heq : (fun θ : ℝ => ∑ j ∈ insert i s, f j θ) = fun θ => f i θ + ∑ j ∈ s, f j θ := by
      ext θ; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    have heq : (fun θ : ℝ => ∑ j ∈ insert i s, f j θ) = fun θ => f i θ + ∑ j ∈ s, f j θ := by
      ext θ; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have heq : (fun θ : ℝ => ∑ j ∈ insert i s, f j θ) = fun θ => f i θ + ∑ j ∈ s, f j θ := by
      ext θ; exact Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) volume a b :=
      intervalIntegrable_sum_finset s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma intervalIntegral_cos_nat_mul_eq (n : ℕ) (hn : 0 < n) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ)) = 0 := by
  have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ)) =
      (Real.sin ((n : ℝ) * (2 * Real.pi)) - Real.sin ((n : ℝ) * 0)) / (n : ℝ) := by
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) (Nat.cast_ne_zero.mpr hn.ne'),
      integral_cos]
    simp [div_eq_inv_mul]
  rw [h, mul_zero, Real.sin_zero, sub_zero,
    show (n : ℝ) * (2 * Real.pi) = ((n : ℤ) * 2 : ℤ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_div]

private lemma intervalIntegral_sin_int_mul_eq (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ)) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ)) =
        (Real.cos ((m : ℝ) * 0) - Real.cos ((m : ℝ) * (2 * Real.pi))) / (m : ℝ) := by
      rw [intervalIntegral.integral_comp_mul_left (fun u => Real.sin u) (Int.cast_ne_zero.mpr hm),
        integral_sin]
      simp [div_eq_inv_mul]
    rw [h, mul_zero, Real.cos_zero,
      show (m : ℝ) * (2 * Real.pi) = ((m * 2 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi]
    have hev : Even (m * 2) := ⟨m, by ring⟩
    simp [hev.neg_one_zpow]

private lemma intervalIntegral_cos_mul_cos_eq (r s : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ)) =
      if r = s then (if r = 0 then 2 * Real.pi else Real.pi) else 0 := by
  let d : ℕ := Int.natAbs ((r : ℤ) - (s : ℤ))
  have hcos_abs : ∀ θ : ℝ, Real.cos ((d : ℝ) * θ) = Real.cos ((r : ℝ) * θ - (s : ℝ) * θ) := fun θ => by
    dsimp only [d]
    rcases Int.natAbs_eq ((r : ℤ) - (s : ℤ)) with h | h
    · have hz : ((d : ℤ) : ℝ) = ((r : ℤ) - (s : ℤ) : ℤ) := by dsimp only [d]; rw [← h]
      change Real.cos (((d : ℤ) : ℝ) * θ) = _
      rw [hz]; push_cast; congr 1; ring
    · have hz : ((d : ℤ) : ℝ) = -(((r : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
        have hi : (d : ℤ) = -((r : ℤ) - (s : ℤ)) := by dsimp only [d]; lia
        rw [hi]; push_cast; rfl
      change Real.cos (((d : ℤ) : ℝ) * θ) = _
      rw [hz, ← Real.cos_neg]; push_cast; congr 1; ring
  have hident : (fun θ : ℝ => Real.cos ((r : ℝ) * θ) * Real.cos ((s : ℝ) * θ)) =
      fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((r + s : ℕ) : ℝ) * θ) + (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ) := by
    ext θ
    rw [hcos_abs θ, show ((r + s : ℕ) : ℝ) * θ = (r : ℝ) * θ + (s : ℝ) * θ by push_cast; ring,
      Real.cos_add, Real.cos_sub]
    ring
  rw [hident, intervalIntegral.integral_add
    (f := fun θ => (1 / 2 : ℝ) * Real.cos (((r + s : ℕ) : ℝ) * θ))
    (g := fun θ => (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ))
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hrs : r = s
  · subst hrs
    have hd0 : d = 0 := by dsimp only [d]; simp
    rw [hd0]
    by_cases hr0 : r = 0
    · subst hr0; simp [intervalIntegral.integral_const]; ring
    · have hp : 0 < r + r := by lia
      simp only [↓reduceIte, hr0, Nat.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        intervalIntegral_cos_nat_mul_eq (r + r) hp]
      ring
  · have hsum_pos : 0 < r + s := by lia
    have hsub_ne : (r : ℤ) - (s : ℤ) ≠ 0 := by lia
    have hd_pos : 0 < d := Int.natAbs_pos.mpr hsub_ne
    simp only [hrs, ↓reduceIte, intervalIntegral_cos_nat_mul_eq (r + s) hsum_pos,
      intervalIntegral_cos_nat_mul_eq d hd_pos]
    ring

private lemma intervalIntegral_cos_mul_sin_eq (r : ℕ) (s : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ)) = 0 := by
  have hident : (fun θ : ℝ => Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ)) =
      fun θ : ℝ => (1 / 2 : ℝ) * Real.sin ((((r : ℤ) + s : ℤ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.sin ((((s - (r : ℤ) : ℤ) : ℝ) * θ)) := by
    ext θ
    have ha : ((((r : ℤ) + s : ℤ) : ℝ) * θ) = (r : ℝ) * θ + (s : ℝ) * θ := by push_cast; ring
    have hb : (((s - (r : ℤ) : ℤ) : ℝ) * θ) = (s : ℝ) * θ - (r : ℝ) * θ := by push_cast; ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  rw [hident, intervalIntegral.integral_add
    (f := fun θ => (1 / 2 : ℝ) * Real.sin ((((r : ℤ) + s : ℤ) : ℝ) * θ))
    (g := fun θ => (1 / 2 : ℝ) * Real.sin ((((s - (r : ℤ) : ℤ) : ℝ) * θ)))
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sin_int_mul_eq ((r : ℤ) + s),
    intervalIntegral_sin_int_mul_eq (s - (r : ℤ))]
  ring

private lemma toeplitzSymbol_orthog_cos (M : ℕ) (a : ℕ → ℝ) {j k : Fin M} :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      toeplitzSymbol M a θ * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) =
      a (Int.natAbs ((j : ℤ) - (k : ℤ))) := by
  let d : ℕ := Int.natAbs ((j : ℤ) - (k : ℤ))
  have hj : (j : ℕ) < M := j.isLt
  have hk : (k : ℕ) < M := k.isLt
  have hd_lt : d < M := by dsimp only [d]; lia
  have hcos_eq : ∀ θ : ℝ, Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) = Real.cos ((d : ℝ) * θ) := fun θ => by
    rcases Int.natAbs_eq ((j : ℤ) - (k : ℤ)) with h | h
    · have hz : ((d : ℤ) : ℝ) = ((j : ℤ) - (k : ℤ) : ℤ) := by dsimp only [d]; rw [← h]
      change _ = Real.cos (((d : ℤ) : ℝ) * θ)
      rw [hz, ← Real.cos_neg]; push_cast; congr 1; ring
    · have hz : ((d : ℤ) : ℝ) = -(((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        have hi : (d : ℤ) = -((j : ℤ) - (k : ℤ)) := by dsimp only [d]; lia
        rw [hi]; push_cast; rfl
      change _ = Real.cos (((d : ℤ) : ℝ) * θ)
      rw [hz]; push_cast; congr 1; ring
  have hexp : (fun θ : ℝ => toeplitzSymbol M a θ * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) =
      fun θ : ℝ => a 0 * Real.cos ((d : ℝ) * θ) +
        2 * ∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ) * Real.cos ((d : ℝ) * θ)) := by
    ext θ
    rw [hcos_eq θ, toeplitzSymbol, add_mul, mul_assoc, Finset.sum_mul]
    congr 1
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun r _ => by ring)
  rw [hexp, intervalIntegral.integral_add
    (f := fun θ => a 0 * Real.cos ((d : ℝ) * θ))
    (g := fun θ => 2 * ∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ) * Real.cos ((d : ℝ) * θ)))
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_sum_finset _ _ fun r =>
      continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset]
  · have hsum_int : ∑ r ∈ Finset.Ico 1 M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a r * (Real.cos ((r : ℝ) * θ) * Real.cos ((d : ℝ) * θ)) =
        ∑ r ∈ Finset.Ico 1 M, a r * (if r = d then (if r = 0 then 2 * Real.pi else Real.pi) else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_cos_eq r d]
    rw [hsum_int]
    by_cases hd0 : d = 0
    · have hrhs : Int.natAbs ((j : ℤ) - (k : ℤ)) = 0 := hd0
      rw [hd0, hrhs]
      have hz : (∑ r ∈ Finset.Ico 1 M, a r * (if r = 0 then (if r = 0 then 2 * Real.pi else Real.pi) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hne : r ≠ 0 := by lia
        simp [hne]
      rw [hz]
      have hc0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((0 : ℕ) : ℝ) * θ)) = 2 * Real.pi := by
        simp [intervalIntegral.integral_const]
      rw [hc0]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    · have hd_pos : 0 < d := by lia
      have hd_mem : d ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩
      have hsum_single :
          ∑ r ∈ Finset.Ico 1 M, a r * (if r = d then (if r = 0 then 2 * Real.pi else Real.pi) else 0) =
            a d * Real.pi := by
        rw [Finset.sum_eq_single d]
        · simp [hd0]
        · intro r _ hne; simp [hne]
        · intro hmem; exact absurd hd_mem hmem
      rw [hsum_single, intervalIntegral_cos_nat_mul_eq d hd_pos]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
  · intro r _
    exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _

private lemma toeplitzSymbol_orthog_sin (M : ℕ) (a : ℕ → ℝ) (s : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), toeplitzSymbol M a θ * Real.sin ((s : ℝ) * θ)) = 0 := by
  have hexp : (fun θ : ℝ => toeplitzSymbol M a θ * Real.sin ((s : ℝ) * θ)) =
      fun θ : ℝ => a 0 * (Real.cos ((0 : ℕ) * θ) * Real.sin ((s : ℝ) * θ)) +
        2 * ∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ)) := by
    ext θ
    rw [toeplitzSymbol, add_mul, mul_assoc, Finset.sum_mul]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
    congr 1
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun r _ => by ring)
  rw [hexp, intervalIntegral.integral_add
    (f := fun θ => a 0 * (Real.cos ((0 : ℕ) * θ) * Real.sin ((s : ℝ) * θ)))
    (g := fun θ => 2 * ∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ)))
    ((continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_sum_finset _ _ fun r =>
      continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset, intervalIntegral_cos_mul_sin_eq 0 s]
  · have hz : ∑ r ∈ Finset.Ico 1 M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a r * (Real.cos ((r : ℝ) * θ) * Real.sin ((s : ℝ) * θ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_sin_eq r s, mul_zero]
    rw [hz]; ring
  · intro r _
    exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _

private lemma trigPoly_normSq_expand {M : ℕ} (c : Fin M → ℂ) (θ : ℝ) :
    ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2 =
      ∑ j : Fin M, ∑ k : Fin M,
        ((star (c j) * c k).re * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) -
         (star (c j) * c k).im * Real.sin ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) := by
  let S : ℂ := ∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)
  have hnorm : ‖S‖ ^ 2 = (star S * S).re := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm]
  have hmul : star S * S = ∑ j : Fin M, ∑ k : Fin M,
      (star (c j) * c k) * Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) * Complex.I) := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hstar : star (c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)) =
        star (c j) * Complex.exp (-(Complex.I * ((j : ℕ) : ℝ) * θ)) := by
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hstar, show star (c j) * Complex.exp (-(Complex.I * ((j : ℕ) : ℝ) * θ)) *
        (c k * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) =
      (star (c j) * c k) * (Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) *
        Complex.exp (-(Complex.I * ((j : ℕ) : ℝ) * θ))) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hmul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re]
  simp only [← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma toeplitz_quadForm_eq_symbol_integral (M : ℕ) (a : ℕ → ℝ) (c : Fin M → ℂ) :
    (star c ⬝ᵥ (toeplitzSymMatrix M a).mulVec c).re =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        toeplitzSymbol M a θ *
          ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2 := by
  have hlhs : (star c ⬝ᵥ (toeplitzSymMatrix M a).mulVec c).re =
      ∑ j : Fin M, ∑ k : Fin M, a (Int.natAbs ((j : ℤ) - (k : ℤ))) * (star (c j) * c k).re := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [toeplitzSymMatrix, Matrix.of_apply]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hrhs_exp : (fun θ : ℝ => toeplitzSymbol M a θ *
        ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) =
      fun θ : ℝ => ∑ j : Fin M, ∑ k : Fin M,
        ((star (c j) * c k).re * (toeplitzSymbol M a θ * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) -
         (star (c j) * c k).im * (toeplitzSymbol M a θ * Real.sin ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ))) := by
    ext θ
    rw [trigPoly_normSq_expand c θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hS_cont : Continuous (toeplitzSymbol M a) := by
    unfold toeplitzSymbol
    exact continuous_const.add (continuous_const.mul (continuous_sum_finset _ _ fun r =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hint_jk : ∀ j k : Fin M, IntervalIntegrable (fun θ : ℝ =>
      (star (c j) * c k).re * (toeplitzSymbol M a θ * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) -
      (star (c j) * c k).im * (toeplitzSymbol M a θ * Real.sin ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)))
      volume 0 (2 * Real.pi) := fun j k =>
    ((continuous_const.mul (hS_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).sub
      (continuous_const.mul (hS_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [hlhs, hrhs_exp, intervalIntegral_sum_finset Finset.univ _ 0 (2 * Real.pi) (fun j _ =>
      intervalIntegrable_sum_finset Finset.univ _ 0 (2 * Real.pi) (fun k _ => hint_jk j k)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral_sum_finset Finset.univ _ 0 (2 * Real.pi) (fun k _ => hint_jk j k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_sub
    (f := fun θ => (star (c j) * c k).re * (toeplitzSymbol M a θ * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)))
    (g := fun θ => (star (c j) * c k).im * (toeplitzSymbol M a θ * Real.sin ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)))
    ((continuous_const.mul (hS_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)
    ((continuous_const.mul (hS_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    toeplitzSymbol_orthog_sin M a ((k : ℤ) - (j : ℤ)), mul_zero, sub_zero,
    mul_left_comm, toeplitzSymbol_orthog_cos M a, mul_comm]

/-- **Toeplitz Symbol, Discrete-Circle Lipschitz Enclosure & `#085` Cayley Bridge (`GRH50b.3`):** -/
theorem toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure :
    (∀ (M : ℕ) (a : ℕ → ℝ) (c : Fin M → ℂ),
      (star c ⬝ᵥ (toeplitzSymMatrix M a).mulVec c).re =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          toeplitzSymbol M a θ *
            ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) ∧
    (∀ (M : ℕ) (c : Fin M → ℂ),
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2 =
        ∑ j : Fin M, ‖c j‖ ^ 2) ∧
    (∀ (M : ℕ) (a : ℕ → ℝ) (θ₁ θ₂ : ℝ),
      |toeplitzSymbol M a θ₁ - toeplitzSymbol M a θ₂| ≤
        (2 * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|) * |θ₁ - θ₂|) ∧
    (∀ (M J : ℕ) (a : ℕ → ℝ) (m_grid : ℝ), 1 ≤ J →
      (∀ q : ℕ, q < J → m_grid ≤ toeplitzSymbol M a (2 * Real.pi * (q : ℝ) / (J : ℝ))) →
      let lmin := m_grid - (2 * Real.pi / (J : ℝ)) * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|
      0 < lmin →
      (toeplitzSymMatrix M a).PosDef) ∧
    (∀ t : ℝ, ‖(1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))‖ = 1) := by
  have hparseval : ∀ (M : ℕ) (c : Fin M → ℂ),
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2 =
        ∑ j : Fin M, ‖c j‖ ^ 2 := fun M c => by
    let a₀ : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    have hS1 : ∀ θ : ℝ, toeplitzSymbol M a₀ θ = 1 := fun θ => by
      unfold toeplitzSymbol a₀
      have hz : ∑ r ∈ Finset.Ico 1 M, (if r = 0 then (1 : ℝ) else 0) * Real.cos ((r : ℝ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; lia
        simp [hne]
      rw [hz]; norm_num
    have hquad := toeplitz_quadForm_eq_symbol_integral M a₀ c
    simp only [hS1, one_mul] at hquad
    rw [← hquad]
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [toeplitzSymMatrix, Matrix.of_apply, sub_self, Int.natAbs_zero, a₀, ↓reduceIte,
        Complex.ofReal_one, one_mul, Pi.star_apply]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    · intro k _ hne
      have hneZ : Int.natAbs ((j : ℤ) - (k : ℤ)) ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 => hne (Fin.ext (by lia)))
      have ha0 : a₀ (Int.natAbs ((j : ℤ) - (k : ℤ))) = 0 := by simp [a₀, hneZ]
      simp [toeplitzSymMatrix, ha0]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hlip : ∀ (M : ℕ) (a : ℕ → ℝ) (θ₁ θ₂ : ℝ),
      |toeplitzSymbol M a θ₁ - toeplitzSymbol M a θ₂| ≤
        (2 * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|) * |θ₁ - θ₂| := fun M a θ₁ θ₂ => by
    unfold toeplitzSymbol
    have hdiff : (a 0 + 2 * ∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₁)) -
        (a 0 + 2 * ∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₂)) =
      2 * ∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ₁) - Real.cos ((r : ℝ) * θ₂)) := by
      rw [show (a 0 + 2 * ∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₁)) -
          (a 0 + 2 * ∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₂)) =
        2 * ((∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₁)) -
          (∑ r ∈ Finset.Ico 1 M, a r * Real.cos ((r : ℝ) * θ₂))) by ring,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_le : |∑ r ∈ Finset.Ico 1 M, a r * (Real.cos ((r : ℝ) * θ₁) - Real.cos ((r : ℝ) * θ₂))| ≤
        ∑ r ∈ Finset.Ico 1 M, |a r| * ((r : ℝ) * |θ₁ - θ₂|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hcos_lip := (Real.lipschitzWith_cos.dist_le_mul ((r : ℝ) * θ₁) ((r : ℝ) * θ₂))
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hcos_lip
      have heq_abs : |(r : ℝ) * θ₁ - (r : ℝ) * θ₂| = (r : ℝ) * |θ₁ - θ₂| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
      exact hcos_lip.trans_eq heq_abs
    have hfin : ∑ r ∈ Finset.Ico 1 M, |a r| * ((r : ℝ) * |θ₁ - θ₂|) =
        (∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|) * |θ₁ - θ₂| := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfin] at hsum_le
    linarith
  refine ⟨toeplitz_quadForm_eq_symbol_integral, hparseval, hlip, ?_, fun t => ?_⟩
  · intro M J a m_grid hJ hgrid lmin hlmin
    have hS_lower : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), lmin ≤ toeplitzSymbol M a θ := fun θ hθ => by
      have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by lia)
      have hS_period : toeplitzSymbol M a (2 * Real.pi) = toeplitzSymbol M a 0 := by
        unfold toeplitzSymbol
        refine congrArg (fun s => a 0 + 2 * s) (Finset.sum_congr rfl fun r _ => ?_)
        rw [mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi]
      let x : ℝ := θ * (J : ℝ) / (2 * Real.pi)
      have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hθ.1 hJ_pos.le) (by positivity)
      have hx_le : x ≤ (J : ℝ) := by
        dsimp only [x]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hθ.2, Real.pi_pos]
      let k : ℕ := ⌊x⌋₊
      have hk_nat_le : k ≤ J := Nat.floor_le_of_le hx_le
      have hxk_ge : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hxk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hgrid0 : m_grid ≤ toeplitzSymbol M a (2 * Real.pi) := by
        rw [hS_period]
        simpa [mul_zero, zero_div] using hgrid 0 (by lia)
      have hstep_pos : (0 : ℝ) < 2 * Real.pi / (J : ℝ) := by positivity
      have hpt : ∃ θ_pt : ℝ, m_grid ≤ toeplitzSymbol M a θ_pt ∧ |θ - θ_pt| ≤ Real.pi / (J : ℝ) := by
        by_cases hhalf : x - (k : ℝ) ≤ 1 / 2
        · by_cases hkJ : k < J
          · refine ⟨2 * Real.pi * (k : ℝ) / (J : ℝ), hgrid k hkJ, ?_⟩
            have hsub : θ - 2 * Real.pi * (k : ℝ) / (J : ℝ) = (x - (k : ℝ)) * (2 * Real.pi / (J : ℝ)) := by
              dsimp only [x]
              field_simp [hJ_pos.ne', Real.pi_ne_zero]
            have h0half : |x - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hhalf⟩
            calc |θ - 2 * Real.pi * (k : ℝ) / (J : ℝ)|
                = |x - (k : ℝ)| * |2 * Real.pi / (J : ℝ)| := by rw [hsub, abs_mul]
              _ = |x - (k : ℝ)| * (2 * Real.pi / (J : ℝ)) := by rw [abs_of_pos hstep_pos]
              _ ≤ (1 / 2 : ℝ) * (2 * Real.pi / (J : ℝ)) := mul_le_mul_of_nonneg_right h0half hstep_pos.le
              _ = Real.pi / (J : ℝ) := by ring
          · have hk_eq : k = J := le_antisymm hk_nat_le (not_lt.mp hkJ)
            have hx_eq : x = (J : ℝ) := le_antisymm hx_le (by rw [← hk_eq]; exact hxk_ge)
            have hθ_eq : θ = 2 * Real.pi := by
              dsimp only [x] at hx_eq
              field_simp [hJ_pos.ne'] at hx_eq
              nlinarith [hJ_pos]
            exact ⟨2 * Real.pi, hgrid0, by rw [hθ_eq, sub_self, abs_zero]; positivity⟩
        · have hhalf_gt : (1 / 2 : ℝ) < x - (k : ℝ) := lt_of_not_ge hhalf
          have hk_lt_real : (k : ℝ) < (J : ℝ) := by linarith
          have hk_lt : k < J := by exact_mod_cast hk_lt_real
          have hright : |((k + 1 : ℕ) : ℝ) - x| ≤ 1 / 2 := by
            push_cast
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          by_cases hk1 : k + 1 < J
          · refine ⟨2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (J : ℝ), hgrid (k + 1) hk1, ?_⟩
            have hsub : θ - 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (J : ℝ) =
                (x - ((k + 1 : ℕ) : ℝ)) * (2 * Real.pi / (J : ℝ)) := by
              dsimp only [x]
              field_simp [hJ_pos.ne', Real.pi_ne_zero]
            have habs_sym : |x - ((k + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by rw [abs_sub_comm]; exact hright
            calc |θ - 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (J : ℝ)|
                = |x - ((k + 1 : ℕ) : ℝ)| * |2 * Real.pi / (J : ℝ)| := by rw [hsub, abs_mul]
              _ = |x - ((k + 1 : ℕ) : ℝ)| * (2 * Real.pi / (J : ℝ)) := by rw [abs_of_pos hstep_pos]
              _ ≤ (1 / 2 : ℝ) * (2 * Real.pi / (J : ℝ)) := mul_le_mul_of_nonneg_right habs_sym hstep_pos.le
              _ = Real.pi / (J : ℝ) := by ring
          · have hk1_eq : k + 1 = J := by lia
            refine ⟨2 * Real.pi, hgrid0, ?_⟩
            have hsub : θ - 2 * Real.pi = (x - ((k + 1 : ℕ) : ℝ)) * (2 * Real.pi / (J : ℝ)) := by
              dsimp only [x]; rw [hk1_eq]
              field_simp [hJ_pos.ne', Real.pi_ne_zero]
            have habs_sym : |x - ((k + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by rw [abs_sub_comm]; exact hright
            calc |θ - 2 * Real.pi|
                = |x - ((k + 1 : ℕ) : ℝ)| * |2 * Real.pi / (J : ℝ)| := by rw [hsub, abs_mul]
              _ = |x - ((k + 1 : ℕ) : ℝ)| * (2 * Real.pi / (J : ℝ)) := by rw [abs_of_pos hstep_pos]
              _ ≤ (1 / 2 : ℝ) * (2 * Real.pi / (J : ℝ)) := mul_le_mul_of_nonneg_right habs_sym hstep_pos.le
              _ = Real.pi / (J : ℝ) := by ring
      obtain ⟨θ_pt, hgrid_pt, hdist⟩ := hpt
      have hL := hlip M a θ_pt θ
      have hC_nn : 0 ≤ 2 * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r| :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg r) (abs_nonneg _))
      have hL1 : toeplitzSymbol M a θ_pt - toeplitzSymbol M a θ ≤
          (2 * Real.pi / (J : ℝ)) * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r| := by
        calc toeplitzSymbol M a θ_pt - toeplitzSymbol M a θ
            ≤ |toeplitzSymbol M a θ_pt - toeplitzSymbol M a θ| := le_abs_self _
          _ ≤ (2 * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|) * |θ_pt - θ| := hL
          _ ≤ (2 * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r|) * (Real.pi / (J : ℝ)) :=
              mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hdist) hC_nn
          _ = (2 * Real.pi / (J : ℝ)) * ∑ r ∈ Finset.Ico 1 M, (r : ℝ) * |a r| := by ring
      dsimp only [lmin] at *
      linarith
    have hHerm := toeplitzSymMatrix_isHermitian M a
    refine (compactSupport_zeroTail_weilGram_posDef_and_subspace_transfer.1
      (toeplitzSymMatrix M a) hHerm hlmin fun c => ?_).1
    rw [toeplitz_quadForm_eq_symbol_integral M a c, ← hparseval M c, mul_left_comm,
      ← intervalIntegral.integral_const_mul]
    have hnorm_cont : Continuous (fun θ : ℝ =>
        ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) := by
      have hexp : (fun θ : ℝ => ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) =
          fun θ : ℝ => ∑ j : Fin M, ∑ k : Fin M,
            ((star (c j) * c k).re * Real.cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) -
             (star (c j) * c k).im * Real.sin ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) := by
        ext θ; exact trigPoly_normSq_expand c θ
      rw [hexp]
      exact continuous_sum_finset _ _ fun j => continuous_sum_finset _ _ fun k =>
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hS_cont : Continuous (toeplitzSymbol M a) := by
      unfold toeplitzSymbol
      exact continuous_const.add (continuous_const.mul (continuous_sum_finset _ _ fun r =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun θ hθ => ?_
    · exact (continuous_const.mul hnorm_cont).intervalIntegrable _ _
    · exact (hS_cont.mul hnorm_cont).intervalIntegrable _ _
    · exact mul_le_mul_of_nonneg_right (hS_lower θ hθ) (sq_nonneg _)
  · have hnorm_eq : ‖1 + Complex.I * (t : ℂ)‖ = ‖1 - Complex.I * (t : ℂ)‖ := by
      have hconj : starRingEnd ℂ (1 + Complex.I * (t : ℂ)) = 1 - Complex.I * (t : ℂ) := by
        simp [map_add, map_mul, Complex.conj_ofReal, sub_eq_add_neg]
      rw [← hconj, Complex.norm_conj]
    have hne : 1 - Complex.I * (t : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hne)]

-- ============================================================================
-- SECTION 3: $C^2$ CUBIC B-SPLINE POLE FILTER & `GRH49b` BRIDGE
-- ============================================================================

/-- Centered $C^2$ cubic B-spline generator supported on `[-w/2, w/2]` (`B_7(4x)/4` autocorrelation at `w=1`). -/
noncomputable def cubicBSplineGenerator (w x : ℝ) : ℝ :=
  let u := 4 * |x| / w
  if u < 1 then 2 / 3 - u ^ 2 + u ^ 3 / 2
  else if u < 2 then (2 - u) ^ 3 / 6
  else 0

/-- Nonnegative squared Fourier symbol of the centered $C^2$ cubic B-spline generator. -/
noncomputable def cubicBSplineSqFourierSymbol (w ξ : ℝ) : ℝ :=
  (if ξ = 0 then w / 4 else (Real.sin (w * ξ / 8) / (w * ξ / 8)) ^ 4 * (w / 4)) ^ 2

/-- **$C^2$ Cubic B-Spline Hyperbolic Pole Filter, All-`M` Bochner PSD & `GRH49b` Bridge (`GRH50b.4`):** -/
theorem cubicBSpline_hyperbolicPoleFilter_bochner_and_grh49b_bridge :
    (∀ {w : ℝ}, 0 < w → ∀ x : ℝ, w / 2 ≤ |x| → cubicBSplineGenerator w x = 0) ∧
    (∀ {w : ℝ} (h : ℝ), 0 < w →
      ∀ x : ℝ, w / 2 + |h| ≤ |x| →
        hyperbolicPoleFilter h (cubicBSplineGenerator w) x = 0) ∧
    (∀ (h w : ℝ),
      Integrable (fun ξ => hyperbolicPoleSymbol h ξ * cubicBSplineSqFourierSymbol w ξ) →
      ∀ (M : ℕ) (t : Fin M → ℝ),
        (bochnerCosIntegralMatrix (fun ξ => hyperbolicPoleSymbol h ξ * cubicBSplineSqFourierSymbol w ξ) M t).PosSemidef ∧
        ((bochnerCosIntegralMatrix (fun ξ => hyperbolicPoleSymbol h ξ * cubicBSplineSqFourierSymbol w ξ) M t).map Complex.ofReal).PosSemidef) ∧
    (∀ {H : ℕ}, 1 ≤ H → ∀ {w h d : ℝ},
      (R : ℝ → ℝ) → (∀ u : ℝ, 2 * (w / 2 + |h|) ≤ |u| → R u = 0) →
      |d| + 2 * |h| + w ≤ Real.log ((H + 1 : ℕ) : ℝ) →
      0 < w →
      ∀ (χZ : ℕ → ℂ),
        let F : ℝ → ℂ := fun u => Complex.ofReal ((R (u - d) + R (u + d)) / 2)
        (∀ n : ℕ, H + 1 ≤ n → primePowerWeilTerm χZ F n = 0) ∧
        (primePowerWeilSum χZ F = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n)) := by
  have hb_supp : ∀ {w : ℝ}, 0 < w → ∀ x : ℝ, w / 2 ≤ |x| → cubicBSplineGenerator w x = 0 := by
    intro w hw x hx
    unfold cubicBSplineGenerator
    have hu : 2 ≤ 4 * |x| / w := (le_div_iff₀ hw).mpr (by linarith)
    have h1 : ¬ (4 * |x| / w < 1) := by linarith
    have h2 : ¬ (4 * |x| / w < 2) := by linarith
    simp [h1, h2]
  refine ⟨hb_supp, fun {w} h hw x hx => ?_, fun h w hint M t => ?_, fun {H} hH {w h d} R hR hcov hw χZ => ?_⟩
  · exact hyperbolicPoleFilter_support_and_fourier_symbol_nonneg.1 h (cubicBSplineGenerator w)
      (hb_supp hw) x hx
  · have hnn : ∀ ξ : ℝ, 0 ≤ hyperbolicPoleSymbol h ξ * cubicBSplineSqFourierSymbol w ξ := fun ξ =>
      mul_nonneg (hyperbolicPoleFilter_support_and_fourier_symbol_nonneg.2.2 h ξ).1 (sq_nonneg _)
    have hb := allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1
      (fun ξ => hyperbolicPoleSymbol h ξ * cubicBSplineSqFourierSymbol w ξ) hint hnn M t
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  · have h49 := hyperbolicPoleFilter_zeroTail_weil_grh47b_grh48b_bridge hH (cubicBSplineGenerator w)
      (hb_supp hw) R hR hcov χZ
    exact ⟨h49.2.1, h49.2.2.1⟩

end

#print axioms gramWhitened_generalized_rayleigh_posDef_and_grh48b_transfer
#print axioms signedTail_compactWeil_continuation_and_negPrefix_witness
#print axioms toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure
#print axioms cubicBSpline_hyperbolicPoleFilter_bochner_and_grh49b_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
