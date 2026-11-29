module

public import RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
public import RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
public import RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.WaveZeroPvenDipoleAndWheelBackboneEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicPoleFilterCompactWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge

@[expose] public section

private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) {β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (f : ι → ℝ → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-!
# `GRH52b` — Co-Scaled `Ω(M^{-5})` / `O(M^{-5})` Gram Conditioning, Inverse-Sobolev Invariance & Signed Horizon Transfer

Proves three universal Stage 10 theorems grounded in `GRH50b` & `GRH51b`:
1. `coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning` (`RH-GUARD-31` generalized first):
   - Exact Toeplitz symbol `S_w(θ) = w * b_φ * (2 cosh(w/2) - 2 cos θ)^2`;
   - Exact discrete second-difference representation via Parseval on `Fin (M + 2)`;
   - Universal `Ω(M^{-5})` lower Rayleigh bound (`b_φ * L^5 / (16 * M^5) ≤ λ_min(G_M)`) and
     universal `O(M^{-5})` upper Rayleigh witness on `p_j = ((j+1)(M-j))^2`, plus `M = 128` receipt.
2. `inverseSobolev_fixedWidth_guard30_invariance`:
   - Symmetric metric congruence preserves strict positivity and bounds Rayleigh quotients within
     `[c_lo, c_hi]` while inheriting `RH-GUARD-30` collapse `λ_min → 0` under fixed atomic support.
3. `signedPencil_zeroTail_horizon_and_kFree_restoration_transfer`:
   - Zero-tail truncation invariance (`H ≤ H'`) for `C^2` cubic B-spline signed pencils and
     Pven-wheel `k`-free Euler-factor restoration (`W_2, W_3, W_5, W_7`).
-/

noncomputable section

-- ============================================================================
-- SECTION 1: COSCALED POLE-FILTERED TOEPLITZ SYMBOL & HYPERBOLIC BOUNDS
-- ============================================================================

/-- Toeplitz autocorrelation coefficients for the co-scaled second-difference operator
    `(Δ_w c)_j = ext(c)_{j-1} - 2 cosh(w/2) ext(c)_j + ext(c)_{j+1}` scaled by `w * b_φ`. -/
def coscaledToeplitzCoeffs (w b_phi : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then w * b_phi * (4 * (Real.cosh (w / 2)) ^ 2 + 2)
  else if r = 1 then -(4 * w * b_phi * Real.cosh (w / 2))
  else if r = 2 then w * b_phi
  else 0

/-- Exact Fourier symbol `w * b_φ * (2 cosh(w/2) - 2 cos θ)^2` matching `coscaledToeplitzCoeffs`. -/
def coscaledPoleSymbol (w b_phi θ : ℝ) : ℝ :=
  w * b_phi * (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2

private lemma toeplitzSymbol_coscaled_eq {M : ℕ} (hM : 3 ≤ M) (w b_phi θ : ℝ) :
    toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi) θ = coscaledPoleSymbol w b_phi θ := by
  unfold toeplitzSymbol coscaledPoleSymbol
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 M := fun r hr => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Ico]
    rcases hr with rfl | rfl <;> lia
  have hsum : ∑ r ∈ Finset.Ico 1 M, coscaledToeplitzCoeffs w b_phi r * Real.cos ((r : ℝ) * θ) =
      coscaledToeplitzCoeffs w b_phi 1 * Real.cos θ +
      coscaledToeplitzCoeffs w b_phi 2 * Real.cos (2 * θ) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]; norm_num
    · intro r hr hrnot
      simp only [Finset.mem_Ico] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
      have hr0 : r ≠ 0 := by lia
      simp [coscaledToeplitzCoeffs, hr0, hrnot.1, hrnot.2]
  rw [hsum, Real.cos_two_mul]
  simp only [coscaledToeplitzCoeffs, ↓reduceIte, (by norm_num : (1 : ℕ) ≠ 0),
    (by norm_num : (2 : ℕ) ≠ 0), (by norm_num : (2 : ℕ) ≠ 1)]
  ring

private lemma sinh_ge_self_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  let h : ℝ → ℝ := fun t => Real.sinh t - t
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact fun t _ => ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt h (Real.cosh t - 1) t := (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [h, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma sq_half_le_cosh_sub_one {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_cosh.sub continuous_const).sub ((continuous_pow 2).div_const 2)).continuousOn
    · intro t _
      exact (((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (Real.sinh t - 0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
        ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub ((hasDerivAt_pow 2 t).div_const 2)
      rw [hd.deriv]
      have hpow : t ^ (2 - 1 : ℕ) = t := by norm_num
      simp only [Nat.cast_ofNat, sub_zero, hpow]
      linarith [sinh_ge_self_nonneg ht.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [g, Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  linarith

private lemma cosh_sub_one_le_sq_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  have hcosh_le2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ 2 := fun t ht => by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) Real.continuous_cosh.continuousOn
      (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(Real.hasDerivAt_cosh x).deriv]
        exact Real.sinh_nonneg_iff.mpr (by rw [interior_Icc] at hx; exact hx.1.le))
    have hle := hmono (Set.mem_Icc.mpr ht) (Set.right_mem_Icc.mpr zero_le_one) ht.2
    have hc1 : Real.cosh 1 ≤ 2 := by
      rw [Real.cosh_eq]
      have he_ub : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_inv : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact hle.trans hc1
  have hsinh_le : ∀ t ∈ Set.Icc (0 : ℝ) u, Real.sinh t ≤ 2 * t := fun t ht => by
    let f : ℝ → ℝ := fun x => 2 * x - Real.sinh x
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      · intro x _
        exact (((hasDerivAt_id' x).const_mul 2).sub (Real.hasDerivAt_sinh x)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hd : HasDerivAt f (2 * 1 - Real.cosh x) x :=
          ((hasDerivAt_id' x).const_mul 2).sub (Real.hasDerivAt_sinh x)
        rw [hd.deriv]
        have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hu1⟩
        linarith [hcosh_le2 x hx1]
    have hf0 := hmono (Set.left_mem_Icc.mpr hu0) (Set.mem_Icc.mpr ht) ht.1
    simp only [f, mul_zero, Real.sinh_zero, sub_self] at hf0
    linarith
  let g : ℝ → ℝ := fun t => t ^ 2 - (Real.cosh t - 1)
  have hmono_g : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact ((continuous_pow 2).sub (Real.continuous_cosh.sub continuous_const)).continuousOn
    · intro t _
      exact ((hasDerivAt_pow 2 t).sub ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (((2 : ℕ) : ℝ) * t ^ (2 - 1) - (Real.sinh t - 0)) t :=
        (hasDerivAt_pow 2 t).sub ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1))
      rw [hd.deriv]
      have hpow : t ^ (2 - 1 : ℕ) = t := by norm_num
      simp only [Nat.cast_ofNat, sub_zero, hpow]
      linarith [hsinh_le t ⟨ht.1.le, ht.2.le⟩]
  have hg0 := hmono_g (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.cosh_zero, sub_self] at hg0
  linarith

-- ============================================================================
-- SECTION 2: PARSEVAL SECOND-DIFFERENCE FORM & QUARTIC TEST VECTOR `O(M^-5)`
-- ============================================================================

/-- Zero-extended sequence on `ℤ` matching `c : Fin M → ℂ` on `[0, M)`. -/
def extZeroFin {M : ℕ} (c : Fin M → ℂ) (j : ℤ) : ℂ :=
  if h : 0 ≤ j ∧ j < (M : ℤ) then c ⟨j.toNat, by lia⟩ else 0

private lemma extZeroFin_of_mem {M : ℕ} (c : Fin M → ℂ) {j : ℤ} (h : 0 ≤ j ∧ j < (M : ℤ)) :
    extZeroFin c j = c ⟨j.toNat, by lia⟩ := by
  unfold extZeroFin; split_ifs; rfl

private lemma extZeroFin_of_not_mem {M : ℕ} (c : Fin M → ℂ) {j : ℤ} (h : ¬ (0 ≤ j ∧ j < (M : ℤ))) :
    extZeroFin c j = 0 := by
  unfold extZeroFin; split_ifs; rfl

private lemma extZeroFin_shift_poly {M : ℕ} (c : Fin M → ℂ) (s : ℕ) (hs : s ≤ 2) (θ : ℝ) :
    ∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - (s : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) =
      Complex.exp (Complex.I * (s : ℝ) * θ) *
        ∑ m : Fin M, c m * Complex.exp (Complex.I * ((m : ℕ) : ℝ) * θ) := by
  have hs_split : ∑ k : Fin (M + 2),
        extZeroFin c ((k : ℤ) - (s : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 2) => s ≤ (k : ℕ) ∧ (k : ℕ) < M + s),
        extZeroFin c ((k : ℤ) - (s : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · have hneg : ¬ (0 ≤ (k : ℤ) - (s : ℤ) ∧ (k : ℤ) - (s : ℤ) < (M : ℤ)) := by lia
      rw [extZeroFin_of_not_mem c hneg, zero_mul]
  rw [hs_split, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ => ⟨(m : ℕ) + s, by lia⟩) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; lia, by dsimp; lia⟩
  · intro m₁ _ m₂ _ heq; exact Fin.ext (by have h := congrArg Fin.val heq; dsimp at h; lia)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨(k : ℕ) - s, by lia⟩, Finset.mem_univ _, Fin.ext (by dsimp; lia)⟩
  · intro m _
    have hc : extZeroFin c ((((⟨(m : ℕ) + s, by lia⟩ : Fin (M + 2)) : ℤ) - (s : ℤ))) = c m := by
      rw [extZeroFin_of_mem c ⟨by dsimp; lia, by dsimp; lia⟩]
      exact congrArg c (Fin.ext (by dsimp; lia))
    have hexp : Complex.exp (Complex.I * (((⟨(m : ℕ) + s, by lia⟩ : Fin (M + 2)) : ℕ) : ℝ) * θ) =
        Complex.exp (Complex.I * (s : ℝ) * θ) *
          Complex.exp (Complex.I * ((m : ℕ) : ℝ) * θ) := by
      rw [← Complex.exp_add]; congr 1; dsimp; push_cast; ring
    rw [hc, hexp]; ring

private lemma coscaled_secondDiff_parseval {M : ℕ} (hM : 3 ≤ M) (w b_phi : ℝ) (c : Fin M → ℂ) :
    (star c ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec c).re =
      w * b_phi * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin c (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin c j + extZeroFin c (j + 1)‖ ^ 2 := by
  let d : Fin (M + 2) → ℂ := fun k =>
    extZeroFin c ((k : ℤ) - 2) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin c ((k : ℤ) - 1) +
      extZeroFin c (k : ℤ)
  have hd_sum : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin c (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin c j + extZeroFin c (j + 1)‖ ^ 2 =
      ∑ k : Fin (M + 2), ‖d k‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun k _ => (k : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_Icc]; lia
    · intro _ _ _ _ heq; exact Fin.ext (by lia)
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨⟨(j + 1).toNat, by lia⟩, Finset.mem_univ _, ?_⟩
      change ((j + 1).toNat : ℤ) - 1 = j
      lia
    · intro k _
      dsimp only [d]
      congr 2
      have h1 : ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 := by ring
      have h2 : ((k : ℤ) - 1) + 1 = (k : ℤ) := by ring
      rw [h1, h2]
  have hpoly : ∀ θ : ℝ,
      ∑ k : Fin (M + 2), d k * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) =
        (Complex.exp (Complex.I * (2 : ℝ) * θ) -
          (2 * Real.cosh (w / 2) : ℂ) * Complex.exp (Complex.I * θ) + 1) *
        ∑ m : Fin M, c m * Complex.exp (Complex.I * ((m : ℕ) : ℝ) * θ) := fun θ => by
    have hsplit_d : ∑ k : Fin (M + 2), d k * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) =
        (∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - 2) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) -
        (2 * Real.cosh (w / 2) : ℂ) *
          (∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - 1) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) +
        (∑ k : Fin (M + 2), extZeroFin c (k : ℤ) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) := by
      simp only [d, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hs2 := extZeroFin_shift_poly c 2 (by norm_num) θ
    have hs1 := extZeroFin_shift_poly c 1 (by norm_num) θ
    have hs0 := extZeroFin_shift_poly c 0 (by norm_num) θ
    rw [hsplit_d]
    have hrew2 : (∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - 2) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) =
        ∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - ((2 : ℕ) : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) := rfl
    have hrew1 : (∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - 1) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) =
        ∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - ((1 : ℕ) : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) := rfl
    have hrew0 : (∑ k : Fin (M + 2), extZeroFin c (k : ℤ) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ)) =
        ∑ k : Fin (M + 2), extZeroFin c ((k : ℤ) - ((0 : ℕ) : ℤ)) * Complex.exp (Complex.I * ((k : ℕ) : ℝ) * θ) := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hrew2, hrew1, hrew0, hs2, hs1, hs0]
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
    ring
  have hnorm_trig : ∀ θ : ℝ,
      ‖Complex.exp (Complex.I * (2 : ℝ) * θ) -
          (2 * Real.cosh (w / 2) : ℂ) * Complex.exp (Complex.I * θ) + 1‖ ^ 2 =
        (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2 := fun θ => by
    have hfac : Complex.exp (Complex.I * (2 : ℝ) * θ) -
          (2 * Real.cosh (w / 2) : ℂ) * Complex.exp (Complex.I * θ) + 1 =
        Complex.exp (Complex.I * θ) *
          ((Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) -
            (2 * Real.cosh (w / 2) : ℂ)) := by
      rw [mul_sub, mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h2t : Complex.I * θ + Complex.I * θ = Complex.I * (2 : ℝ) * θ := by push_cast; ring
      rw [h2t]; ring
    have hcos_id : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
      have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) = Complex.cos θ - Complex.sin θ * Complex.I := by
        rw [show -(Complex.I * (θ : ℂ)) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2]
      push_cast; ring
    have he1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [show Complex.I * θ = ((θ : ℂ) * Complex.I) by ring]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [hfac, norm_mul, he1, one_mul, hcos_id]
    have hsubR : ((2 * Real.cos θ : ℝ) : ℂ) - ((2 * Real.cosh (w / 2) : ℝ) : ℂ) =
        (((2 * Real.cos θ - 2 * Real.cosh (w / 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [show (2 * Real.cosh (w / 2) : ℂ) = ((2 * Real.cosh (w / 2) : ℝ) : ℂ) by push_cast; ring,
      hsubR, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hparseval_d := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.2.1 (M + 2) d
  have hquad_c := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.1 M (coscaledToeplitzCoeffs w b_phi) c
  rw [hd_sum, ← hparseval_d, hquad_c]
  conv_lhs => rw [← intervalIntegral.integral_const_mul]
  conv_rhs => rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [toeplitzSymbol_coscaled_eq hM, coscaledPoleSymbol, hpoly θ, norm_mul, mul_pow, hnorm_trig θ]
  ring

private lemma quartic_vector_bounds {M : ℕ} (hM : 6 ≤ M) (L b_phi : ℝ) (hL : 0 < L)
    (hb : 0 ≤ b_phi) (hLM : L / (M : ℝ) ≤ 2) :
    let w := L / (M : ℝ)
    let p : Fin M → ℂ := fun j => ((((j + 1 : ℕ) * (M - j) : ℕ) : ℂ)) ^ 2
    (M : ℝ) ^ 9 / 78732 ≤ ∑ j : Fin M, ‖p j‖ ^ 2 ∧
    (star p ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec p).re ≤
      (b_phi * (78732 * L * (1024 + L ^ 4 / 2)) / (M : ℝ) ^ 5) * ∑ j : Fin M, ‖p j‖ ^ 2 := by
  dsimp only
  set w : ℝ := L / (M : ℝ)
  set p : Fin M → ℂ := fun j => ((((j + 1 : ℕ) * (M - j) : ℕ) : ℂ)) ^ 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hw0 : 0 ≤ w := div_nonneg hL.le hM_pos.le
  have hw_half1 : w / 2 ≤ 1 := by dsimp only [w]; linarith
  have hnorm_p : ∀ j : Fin M, ‖p j‖ ^ 2 = ((((j + 1 : ℕ) * (M - j) : ℕ) : ℝ) ^ 2) ^ 2 := fun j => by
    have hre : p j = ((((((j + 1 : ℕ) * (M - j) : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)) := by
      dsimp only [p]; push_cast; ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_sum_lb : (M : ℝ) ^ 9 / 78732 ≤ ∑ j : Fin M, ‖p j‖ ^ 2 := by
    let f_inj : Fin (M / 6) → Fin M := fun t => ⟨M / 3 + (t : ℕ), by lia⟩
    have hf_inj : Function.Injective f_inj := fun t₁ t₂ heq =>
      Fin.ext (by have := congrArg Fin.val heq; dsimp only [f_inj] at this; lia)
    have hsub_sum : ∑ t : Fin (M / 6), ‖p (f_inj t)‖ ^ 2 ≤ ∑ j : Fin M, ‖p j‖ ^ 2 := by
      have himg : ∑ j ∈ Finset.univ.image f_inj, ‖p j‖ ^ 2 = ∑ t : Fin (M / 6), ‖p (f_inj t)‖ ^ 2 :=
        Finset.sum_image fun x _ y _ h => hf_inj h
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ _ => Finset.mem_univ _)
        (fun _ _ _ => sq_nonneg _)
    have hterm_lb : ∀ t : Fin (M / 6), (M : ℝ) ^ 8 / 6561 ≤ ‖p (f_inj t)‖ ^ 2 := fun t => by
      rw [hnorm_p]
      have ha_ge : (M : ℝ) / 3 ≤ ((M / 3 + (t : ℕ) + 1 : ℕ) : ℝ) := by
        have hnat : M ≤ 3 * (M / 3 + (t : ℕ) + 1) := by lia
        have : (M : ℝ) ≤ 3 * ((M / 3 + (t : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hb_ge : (M : ℝ) / 3 ≤ ((M - (M / 3 + (t : ℕ)) : ℕ) : ℝ) := by
        have hnat : M ≤ 3 * (M - (M / 3 + (t : ℕ))) := by lia
        have : (M : ℝ) ≤ 3 * ((M - (M / 3 + (t : ℕ)) : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hprod : (M : ℝ) ^ 2 / 9 ≤ (((M / 3 + (t : ℕ) + 1 : ℕ) * (M - (M / 3 + (t : ℕ))) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul ha_ge hb_ge (by positivity) (by positivity)).trans_eq' (by ring)
      have hsq : (M : ℝ) ^ 4 / 81 ≤ (((M / 3 + (t : ℕ) + 1 : ℕ) * (M - (M / 3 + (t : ℕ))) : ℕ) : ℝ) ^ 2 := by
        calc (M : ℝ) ^ 4 / 81 = ((M : ℝ) ^ 2 / 9) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 2
      calc (M : ℝ) ^ 8 / 6561 = ((M : ℝ) ^ 4 / 81) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hsq 2
    have hcard_lb : (M : ℝ) / 12 ≤ ((M / 6 : ℕ) : ℝ) := by
      have hnat : M ≤ 12 * (M / 6) := by lia
      have hcast : (M : ℝ) ≤ 12 * ((M / 6 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hslice_sum : (M : ℝ) ^ 9 / 78732 ≤ ∑ t : Fin (M / 6), ‖p (f_inj t)‖ ^ 2 := by
      have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm_lb t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      calc (M : ℝ) ^ 9 / 78732 = ((M : ℝ) / 12) * ((M : ℝ) ^ 8 / 6561) := by ring
        _ ≤ ((M / 6 : ℕ) : ℝ) * ((M : ℝ) ^ 8 / 6561) := mul_le_mul_of_nonneg_right hcard_lb (by positivity)
        _ ≤ _ := hs
    exact hslice_sum.trans hsub_sum
  have hnorm_ub : ∀ j : Fin M, ‖p j‖ ^ 2 ≤ (M : ℝ) ^ 8 := fun j => by
    rw [hnorm_p]
    have ha : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : (j : ℕ) + 1 ≤ M)
    have hbM : ((M - (j : ℕ) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.sub_le M j)
    have hprod : ((((j : ℕ) + 1) * (M - (j : ℕ)) : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      calc ((((j : ℕ) + 1) * (M - (j : ℕ)) : ℕ) : ℝ)
          = (((j : ℕ) + 1 : ℕ) : ℝ) * ((M - (j : ℕ) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (M : ℝ) * (M : ℝ) := mul_le_mul ha hbM (by positivity) (by positivity)
        _ = (M : ℝ) ^ 2 := by ring
    have hsq : ((((j : ℕ) + 1) * (M - (j : ℕ)) : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by
      calc _ ≤ ((M : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
        _ = (M : ℝ) ^ 4 := by ring
    calc _ ≤ ((M : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
      _ = (M : ℝ) ^ 8 := by ring
  have hre_p : ∀ (t : ℕ) (ht : t < M),
      extZeroFin p (t : ℤ) = (((((t + 1 : ℝ) * ((M : ℝ) - (t : ℝ))) ^ 2 : ℝ) : ℂ)) := fun t ht => by
    rw [extZeroFin_of_mem p ⟨by lia, by lia⟩]
    dsimp only [p]
    have htn : (t : ℤ).toNat = t := by lia
    have hR : ((((t + 1 : ℕ) * (M - t) : ℕ) : ℝ) ^ 2) = (((t : ℝ) + 1) * ((M : ℝ) - (t : ℝ))) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub ht.le]
    have hC : (((((t + 1 : ℕ) * (M - t) : ℕ) : ℂ)) ^ 2) =
        (((((t + 1 : ℕ) * (M - t) : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [htn, hC, hR]
  have hdiff2_bd : ∀ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
      ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 ≤ 256 * (M : ℝ) ^ 4 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    by_cases hj_in : 1 ≤ j ∧ j ≤ (M : ℤ) - 2
    · set t : ℕ := j.toNat
      have ht1 : 1 ≤ t := by lia
      have htM : t + 1 < M := by lia
      have hm1 : extZeroFin p (j - 1) =
          ((((((t - 1 : ℕ) : ℝ) + 1) * ((M : ℝ) - ((t - 1 : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ) := by
        rw [show j - 1 = ((t - 1 : ℕ) : ℤ) by lia]; exact hre_p (t - 1) (by lia)
      have h0 : extZeroFin p j =
          (((((t : ℝ) + 1) * ((M : ℝ) - (t : ℝ))) ^ 2 : ℝ) : ℂ) := by
        rw [show j = (t : ℤ) by lia]; exact hre_p t (by lia)
      have hp1 : extZeroFin p (j + 1) =
          ((((((t + 1 : ℕ) : ℝ) + 1) * ((M : ℝ) - ((t + 1 : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ) := by
        rw [show j + 1 = ((t + 1 : ℕ) : ℤ) by lia]; exact hre_p (t + 1) htM
      let a : ℝ := (t : ℝ) * ((M : ℝ) - ((t : ℝ) - 1))
      let b : ℝ := ((t : ℝ) + 1) * ((M : ℝ) - (t : ℝ))
      let c : ℝ := ((t : ℝ) + 2) * ((M : ℝ) - ((t : ℝ) + 1))
      have ha_eq : (((((t - 1 : ℕ) : ℝ) + 1) * ((M : ℝ) - ((t - 1 : ℕ) : ℝ))) ^ 2) = a ^ 2 := by
        have hts : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
        rw [hts]; dsimp only [a]; ring
      have hc_eq : (((((t + 1 : ℕ) : ℝ) + 1) * ((M : ℝ) - ((t + 1 : ℕ) : ℝ))) ^ 2) = c ^ 2 := by
        push_cast; dsimp only [c]; ring
      have hcomb : extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1) =
          (((a ^ 2 - 2 * b ^ 2 + c ^ 2 : ℝ) : ℂ)) := by
        rw [hm1, h0, hp1, ha_eq, hc_eq]
        change ((a ^ 2 : ℝ) : ℂ) - 2 * ((b ^ 2 : ℝ) : ℂ) + ((c ^ 2 : ℝ) : ℂ) =
          (((a ^ 2 - 2 * b ^ 2 + c ^ 2 : ℝ) : ℂ))
        push_cast; ring
      have hid : a ^ 2 - 2 * b ^ 2 + c ^ 2 = (a - b) ^ 2 + (c - b) ^ 2 + 2 * b * (a - 2 * b + c) := by ring
      have hab : a - b = 2 * (t : ℝ) - (M : ℝ) := by dsimp only [a, b]; ring
      have hcb : c - b = (M : ℝ) - 2 * (t : ℝ) - 2 := by dsimp only [c, b]; ring
      have habc : a - 2 * b + c = -2 := by dsimp only [a, b, c]; ring
      have ht_le_M : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : t ≤ M)
      have ht_nn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      have hab_sq : (a - b) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [hab]
        exact sq_le_sq' (by linarith) (by linarith)
      have hcb_sq : (c - b) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
        rw [hcb]
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : 2 ≤ M)
        calc ((M : ℝ) - 2 * (t : ℝ) - 2) ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          _ = 4 * (M : ℝ) ^ 2 := by ring
      have hb_nn : 0 ≤ b := mul_nonneg (by linarith) (by linarith)
      have hb_ub : b ≤ (M : ℝ) ^ 2 := by
        have ht1M : (t : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by lia : t + 1 ≤ M)
        have hMt : (M : ℝ) - (t : ℝ) ≤ (M : ℝ) := by linarith
        calc b = ((t : ℝ) + 1) * ((M : ℝ) - (t : ℝ)) := rfl
          _ ≤ (M : ℝ) * (M : ℝ) := mul_le_mul ht1M hMt (by linarith) (by linarith)
          _ = (M : ℝ) ^ 2 := by ring
      have htri : |a ^ 2 - 2 * b ^ 2 + c ^ 2| ≤ 16 * (M : ℝ) ^ 2 := by
        rw [hid, habc, abs_le]; constructor <;> linarith [sq_nonneg (a - b), sq_nonneg (c - b)]
      rw [hcomb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc (a ^ 2 - 2 * b ^ 2 + c ^ 2) ^ 2 = |a ^ 2 - 2 * b ^ 2 + c ^ 2| ^ 2 := (sq_abs _).symm
        _ ≤ (16 * (M : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
        _ = 256 * (M : ℝ) ^ 4 := by ring
    · have hbd_k : ∀ (k : ℤ), k < 0 ∨ (M : ℤ) ≤ k ∨ k = 0 ∨ k = 1 ∨ k = (M : ℤ) - 2 ∨ k = (M : ℤ) - 1 →
          ‖extZeroFin p k‖ ≤ 4 * (M : ℝ) ^ 2 := fun k hk => by
        rcases hk with hk0 | hkM | rfl | rfl | rfl | rfl
        · have hn : ¬ (0 ≤ k ∧ k < (M : ℤ)) := by lia
          rw [extZeroFin_of_not_mem p hn, norm_zero]
          positivity
        · have hn : ¬ (0 ≤ k ∧ k < (M : ℤ)) := by lia
          rw [extZeroFin_of_not_mem p hn, norm_zero]
          positivity
        · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hre_p 0 (by lia), Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [Nat.cast_zero, zero_add, sub_zero, one_mul]; nlinarith
        · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, hre_p 1 (by lia), Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [Nat.cast_one]
          have hM6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hsq : ((M : ℝ) - 1) ^ 2 ≤ (M : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          calc ((1 + 1) * ((M : ℝ) - 1)) ^ 2 = 4 * ((M : ℝ) - 1) ^ 2 := by ring
            _ ≤ 4 * (M : ℝ) ^ 2 := by linarith
        · rw [show (M : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) by lia, hre_p (M - 2) (by lia), Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsub2 : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by rw [Nat.cast_sub (by lia), Nat.cast_ofNat]
          have hM6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hsq : ((M : ℝ) - 1) ^ 2 ≤ (M : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          rw [hsub2, show (((M : ℝ) - 2 + 1) * ((M : ℝ) - ((M : ℝ) - 2))) ^ 2 = 4 * ((M : ℝ) - 1) ^ 2 by ring]
          linarith
        · rw [show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by lia, hre_p (M - 1) (by lia), Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsub1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
          rw [hsub1, show (((M : ℝ) - 1 + 1) * ((M : ℝ) - ((M : ℝ) - 1))) ^ 2 = (M : ℝ) ^ 2 by ring]
          nlinarith
      have hc1 : j - 1 < 0 ∨ (M : ℤ) ≤ j - 1 ∨ j - 1 = 0 ∨ j - 1 = 1 ∨
          j - 1 = (M : ℤ) - 2 ∨ j - 1 = (M : ℤ) - 1 := by lia
      have hc2 : j < 0 ∨ (M : ℤ) ≤ j ∨ j = 0 ∨ j = 1 ∨ j = (M : ℤ) - 2 ∨ j = (M : ℤ) - 1 := by lia
      have hc3 : j + 1 < 0 ∨ (M : ℤ) ≤ j + 1 ∨ j + 1 = 0 ∨ j + 1 = 1 ∨
          j + 1 = (M : ℤ) - 2 ∨ j + 1 = (M : ℤ) - 1 := by lia
      have htri : ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ≤
          16 * (M : ℝ) ^ 2 := by
        have h12 : ‖extZeroFin p (j - 1) - 2 * extZeroFin p j‖ ≤
            ‖extZeroFin p (j - 1)‖ + 2 * ‖extZeroFin p j‖ := by
          calc _ ≤ ‖extZeroFin p (j - 1)‖ + ‖2 * extZeroFin p j‖ := norm_sub_le _ _
            _ = ‖extZeroFin p (j - 1)‖ + 2 * ‖extZeroFin p j‖ := by
                rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (by norm_num)]
        calc ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖
            ≤ ‖extZeroFin p (j - 1) - 2 * extZeroFin p j‖ + ‖extZeroFin p (j + 1)‖ := norm_add_le _ _
          _ ≤ ‖extZeroFin p (j - 1)‖ + 2 * ‖extZeroFin p j‖ + ‖extZeroFin p (j + 1)‖ := by linarith
          _ ≤ 4 * (M : ℝ) ^ 2 + 2 * (4 * (M : ℝ) ^ 2) + 4 * (M : ℝ) ^ 2 := by
              linarith [hbd_k (j - 1) hc1, hbd_k j hc2, hbd_k (j + 1) hc3]
          _ = 16 * (M : ℝ) ^ 2 := by ring
      calc ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2
          ≤ (16 * (M : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = 256 * (M : ℝ) ^ 4 := by ring
  have hcos_ub : (2 * Real.cosh (w / 2) - 2) ^ 2 ≤ L ^ 4 / (4 * (M : ℝ) ^ 4) := by
    have h01 := cosh_sub_one_le_sq_of_le_one (by linarith [hw0] : 0 ≤ w / 2) hw_half1
    have h1 : 0 ≤ 2 * Real.cosh (w / 2) - 2 := by
      have := Real.one_le_cosh (w / 2); linarith
    have h2 : 2 * Real.cosh (w / 2) - 2 ≤ w ^ 2 / 2 := by
      calc 2 * Real.cosh (w / 2) - 2 = 2 * (Real.cosh (w / 2) - 1) := by ring
        _ ≤ 2 * (w / 2) ^ 2 := by linarith
        _ = w ^ 2 / 2 := by ring
    calc (2 * Real.cosh (w / 2) - 2) ^ 2 ≤ (w ^ 2 / 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = L ^ 4 / (4 * (M : ℝ) ^ 4) := by dsimp only [w]; ring
  have hnorm_ext : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin p j‖ ^ 2 = ∑ j : Fin M, ‖p j‖ ^ 2 := by
    have hsplit : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin p j‖ ^ 2 =
        ∑ j ∈ (Finset.Icc (-1 : ℤ) (M : ℤ)).filter (fun j => 0 ≤ j ∧ j < (M : ℤ)), ‖extZeroFin p j‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj_in
      · rfl
      · rw [extZeroFin_of_not_mem p hj_in, norm_zero, zero_pow (by norm_num)]
    rw [hsplit]
    refine Finset.sum_bij (fun j hj => ⟨j.toNat, by simp only [Finset.mem_filter] at hj; lia⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter] at hj₁ hj₂
      have hval := congrArg Fin.val heq
      dsimp at hval; lia
    · intro m _
      exact ⟨(m : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia, by lia⟩,
        Fin.ext rfl⟩
    · intro j hj
      simp only [Finset.mem_filter] at hj
      rw [extZeroFin_of_mem p hj.2]
  have hnorm_sum_ub : ∑ j : Fin M, ‖p j‖ ^ 2 ≤ (M : ℝ) ^ 9 := by
    calc ∑ j : Fin M, ‖p j‖ ^ 2 ≤ ∑ _ : Fin M, (M : ℝ) ^ 8 := Finset.sum_le_sum fun j _ => hnorm_ub j
      _ = (M : ℝ) * (M : ℝ) ^ 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (M : ℝ) ^ 9 := by ring
  have hparseval := coscaled_secondDiff_parseval (by lia : 3 ≤ M) w b_phi p
  have hterm_split : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin p (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 ≤
      2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 +
      2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin p j‖ ^ 2 := by
    have hpwise : ∀ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin p (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 ≤
          2 * ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 +
          2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ‖extZeroFin p j‖ ^ 2 := fun j _ => by
      let u := extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)
      let v := ((2 * Real.cosh (w / 2) - 2 : ℝ) : ℂ) * extZeroFin p j
      have heq : extZeroFin p (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin p j + extZeroFin p (j + 1) =
          u - v := by
        dsimp only [u, v]; push_cast; ring
      have hnv : ‖v‖ ^ 2 = (2 * Real.cosh (w / 2) - 2) ^ 2 * ‖extZeroFin p j‖ ^ 2 := by
        dsimp only [v]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have htri2 : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
        have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [sq_nonneg (‖u‖ - ‖v‖)]
      rw [heq]; linarith
    calc _ ≤ ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
          (2 * ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 +
            2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ‖extZeroFin p j‖ ^ 2) := Finset.sum_le_sum hpwise
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_d2_ub : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin p (j - 1) - 2 * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 ≤ 512 * (M : ℝ) ^ 5 := by
    have hcardZ : ((Finset.Icc (-1 : ℤ) (M : ℤ)).card : ℤ) = (M : ℤ) + 2 := by
      rw [Int.card_Icc]; lia
    have hcard : ((Finset.Icc (-1 : ℤ) (M : ℤ)).card : ℝ) = (M : ℝ) + 2 := by
      exact_mod_cast hcardZ
    have hM2 : (M : ℝ) + 2 ≤ 2 * (M : ℝ) := by
      have : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    calc _ ≤ ∑ _ ∈ Finset.Icc (-1 : ℤ) (M : ℤ), 256 * (M : ℝ) ^ 4 := Finset.sum_le_sum hdiff2_bd
      _ = ((M : ℝ) + 2) * (256 * (M : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ (2 * (M : ℝ)) * (256 * (M : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ = 512 * (M : ℝ) ^ 5 := by ring
  have hsecond_ub : 2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin p j‖ ^ 2 ≤
      L ^ 4 / 2 * (M : ℝ) ^ 5 := by
    rw [hnorm_ext]
    calc 2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ∑ j : Fin M, ‖p j‖ ^ 2
        ≤ 2 * (L ^ 4 / (4 * (M : ℝ) ^ 4)) * (M : ℝ) ^ 9 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcos_ub (by norm_num)) hnorm_sum_ub (by positivity) (by positivity)
      _ = L ^ 4 / 2 * (M : ℝ) ^ 5 := by field_simp [hM_pos.ne']; ring
  have htotal : (star p ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec p).re ≤
      w * b_phi * (1024 + L ^ 4 / 2) * (M : ℝ) ^ 5 := by
    rw [hparseval]
    have hsum_comb : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
          ‖extZeroFin p (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2 ≤
        (1024 + L ^ 4 / 2) * (M : ℝ) ^ 5 := by linarith
    calc w * b_phi * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
          ‖extZeroFin p (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin p j + extZeroFin p (j + 1)‖ ^ 2
        ≤ w * b_phi * ((1024 + L ^ 4 / 2) * (M : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hsum_comb (by positivity)
      _ = w * b_phi * (1024 + L ^ 4 / 2) * (M : ℝ) ^ 5 := by ring
  refine ⟨hnorm_sum_lb, ?_⟩
  calc (star p ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec p).re
      ≤ (b_phi * (78732 * L * (1024 + L ^ 4 / 2)) / (M : ℝ) ^ 5) * ((M : ℝ) ^ 9 / 78732) := by
          refine htotal.trans_eq ?_
          dsimp only [w]; field_simp [hM_pos.ne']
    _ ≤ (b_phi * (78732 * L * (1024 + L ^ 4 / 2)) / (M : ℝ) ^ 5) * ∑ j : Fin M, ‖p j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sum_lb (by positivity)

-- ============================================================================
-- SECTION 3: `GRH52b` FLAGSHIP THEOREMS (M^-5 CONDITIONING, GUARD-30 INVARIANCE, HORIZON)
-- ============================================================================

/-- **Co-Scaled Pole-Filtered Gram Symbol, Exact Second-Difference Parseval,
    Universal `Ω(M^{-5})` / `O(M^{-5})` Bounds & `M = 128` Receipt (`GRH52b.1` / `RH-GUARD-31`):** -/
theorem coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning :
    (∀ {M : ℕ}, 3 ≤ M → ∀ (w b_phi θ : ℝ),
      toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi) θ = coscaledPoleSymbol w b_phi θ) ∧
    (∀ {M : ℕ}, 3 ≤ M → ∀ (w b_phi : ℝ) (c : Fin M → ℂ),
      (star c ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec c).re =
        w * b_phi * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
          ‖extZeroFin c (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin c j + extZeroFin c (j + 1)‖ ^ 2) ∧
    (∀ {M : ℕ}, 3 ≤ M → ∀ {L b_phi : ℝ}, 0 < L → 0 ≤ b_phi →
      let w := L / (M : ℝ)
      ∀ (c : Fin M → ℂ),
        (b_phi * L ^ 5 / (16 * (M : ℝ) ^ 5)) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
          (star c ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec c).re) ∧
    (∀ {M : ℕ}, 6 ≤ M → ∀ {L b_phi : ℝ}, 0 < L → 0 ≤ b_phi → L / (M : ℝ) ≤ 2 →
      let w := L / (M : ℝ)
      let p : Fin M → ℂ := fun j => ((((j + 1 : ℕ) * (M - j) : ℕ) : ℂ)) ^ 2
      p ≠ 0 ∧
      (star p ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec p).re ≤
        (b_phi * (78732 * L * (1024 + L ^ 4 / 2)) / (M : ℝ) ^ 5) * ∑ j : Fin M, ‖p j‖ ^ 2) ∧
    ((128 : ℕ) ^ 5 = 34359738368) := by
  refine ⟨fun hM => toeplitzSymbol_coscaled_eq hM,
    fun hM => coscaled_secondDiff_parseval hM,
    fun {M} hM {L b_phi} hL hb c => ?_,
    fun {M} hM {L b_phi} hL hb hLM => ?_,
    by norm_num⟩
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    set w := L / (M : ℝ)
    have hcos_lb : (L ^ 2 / (4 * (M : ℝ) ^ 2)) ≤ 2 * Real.cosh (w / 2) - 2 := by
      have h1 := sq_half_le_cosh_sub_one (by positivity : 0 ≤ w / 2)
      calc L ^ 2 / (4 * (M : ℝ) ^ 2) = 2 * ((w / 2) ^ 2 / 2) := by dsimp only [w]; ring
        _ ≤ 2 * (Real.cosh (w / 2) - 1) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 * Real.cosh (w / 2) - 2 := by ring
    have hS_lb : ∀ θ : ℝ, b_phi * L ^ 5 / (16 * (M : ℝ) ^ 5) ≤
        toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi) θ := fun θ => by
      rw [toeplitzSymbol_coscaled_eq hM, coscaledPoleSymbol]
      have h1 : 2 * Real.cosh (w / 2) - 2 ≤ 2 * Real.cosh (w / 2) - 2 * Real.cos θ := by
        linarith [Real.cos_le_one θ]
      have hsq : (L ^ 2 / (4 * (M : ℝ) ^ 2)) ^ 2 ≤ (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hcos_lb.trans h1) 2
      calc b_phi * L ^ 5 / (16 * (M : ℝ) ^ 5)
          = w * b_phi * (L ^ 2 / (4 * (M : ℝ) ^ 2)) ^ 2 := by dsimp only [w]; ring
        _ ≤ w * b_phi * (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have hquad := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.1 M (coscaledToeplitzCoeffs w b_phi) c
    have hpar := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.2.1 M c
    rw [hquad, ← hpar]
    have hnorm_cont : Continuous (fun θ : ℝ => ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) :=
      ((continuous_sum_fin _ _ fun j _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).norm).pow 2
    have hS_cont : Continuous (toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi)) := by
      unfold toeplitzSymbol
      exact continuous_const.add (continuous_const.mul (continuous_sum_fin _ _ fun r _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    rw [← mul_assoc, mul_comm (b_phi * L ^ 5 / (16 * (M : ℝ) ^ 5)) (1 / (2 * Real.pi)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_const.mul hnorm_cont).intervalIntegrable _ _)
      ((hS_cont.mul hnorm_cont).intervalIntegrable _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (hS_lb θ) (sq_nonneg _)
  · dsimp only
    obtain ⟨hlb, hub⟩ := quartic_vector_bounds hM L b_phi hL hb hLM
    have hne : (fun j : Fin M => ((((j + 1 : ℕ) * (M - j) : ℕ) : ℂ)) ^ 2) ≠ 0 := by
      intro h0
      have h0j : ∑ j : Fin M, ‖((((j + 1 : ℕ) * (M - j) : ℕ) : ℂ)) ^ 2‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := congrFun h0 j
        dsimp only [Pi.zero_apply] at hj
        rw [hj, norm_zero, zero_pow (by norm_num)]
      linarith [show (0 : ℝ) < (M : ℝ) ^ 9 / 78732 by positivity]
    exact ⟨hne, hub⟩

/-- **Inverse-Sobolev Metric Equivalence & Fixed-Width `RH-GUARD-30` Invariance (`GRH52b.2`):** -/
theorem inverseSobolev_fixedWidth_guard30_invariance :
    (∀ (N : ℕ) (U A : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ),
      star c ⬝ᵥ (Uᴴ * A * U).mulVec c = star (U.mulVec c) ⬝ᵥ A.mulVec (U.mulVec c)) ∧
    (∀ (N : ℕ) (Q D_mat : Matrix (Fin N) (Fin N) ℂ) (c_lo eps : ℝ),
      0 < c_lo → 0 ≤ eps →
      (∀ v : Fin N → ℂ, c_lo * (∑ j : Fin N, ‖v j‖ ^ 2) ≤ (star v ⬝ᵥ D_mat.mulVec v).re) →
      (∀ v : Fin N → ℂ, (star v ⬝ᵥ Q.mulVec v).re ≤ eps * (∑ j : Fin N, ‖v j‖ ^ 2)) →
      ∀ v : Fin N → ℂ, v ≠ 0 →
        0 < (star v ⬝ᵥ D_mat.mulVec v).re ∧
        (star v ⬝ᵥ Q.mulVec v).re / (star v ⬝ᵥ D_mat.mulVec v).re ≤ eps / c_lo) ∧
    (∀ (J : ℕ) (γ w : (N : ℕ) → Fin J → ℝ) (Q_N D_N : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ)
      (eps_N lambda_min : ℕ → ℝ) (c_D : ℝ),
      0 < c_D → (∀ N : ℕ, J < N → 0 ≤ eps_N N) → Tendsto eps_N atTop (nhds 0) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        (star c ⬝ᵥ (Q_N N).mulVec c).re ≤
          (∑ j : Fin J, w N j * ‖atomicFreqEvalMap N J (γ N) c j‖ ^ 2) +
          eps_N N * (∑ k : Fin N, ‖c k‖ ^ 2)) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        c_D * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ (D_N N).mulVec c).re) →
      (∀ N : ℕ, J < N → 0 ≤ lambda_min N ∧
        ∀ c : Fin N → ℂ, 0 < (star c ⬝ᵥ (D_N N).mulVec c).re →
          lambda_min N ≤ (star c ⬝ᵥ (Q_N N).mulVec c).re / (star c ⬝ᵥ (D_N N).mulVec c).re) →
      Tendsto lambda_min atTop (nhds 0)) := by
  refine ⟨fun N U A c => ?_, fun N Q D_mat c_lo eps hc_lo heps hD hQ v hv => ?_,
    fun J γ w Q_N D_N eps_N lambda_min c_D hcD heps htend hQ hD hlam =>
      rh_guard30_atomicMeasure_toeplitz_whitened_decay.2.2 J γ w Q_N D_N eps_N lambda_min c_D
        hcD heps htend hQ hD hlam⟩
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  · have hv_pos : 0 < ∑ j : Fin N, ‖v j‖ ^ 2 := by
      rcases Function.ne_iff.mp hv with ⟨j₀, hj₀⟩
      have hj0_pos : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
      exact lt_of_lt_of_le hj0_pos (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
    have hD_lo := hD v
    have hD_pos : 0 < (star v ⬝ᵥ D_mat.mulVec v).re := lt_of_lt_of_le (mul_pos hc_lo hv_pos) hD_lo
    refine ⟨hD_pos, ?_⟩
    rw [div_le_div_iff₀ hD_pos hc_lo]
    calc (star v ⬝ᵥ Q.mulVec v).re * c_lo
        ≤ (eps * ∑ j : Fin N, ‖v j‖ ^ 2) * c_lo := mul_le_mul_of_nonneg_right (hQ v) hc_lo.le
      _ = eps * (c_lo * ∑ j : Fin N, ‖v j‖ ^ 2) := by ring
      _ ≤ eps * (star v ⬝ᵥ D_mat.mulVec v).re := mul_le_mul_of_nonneg_left hD_lo heps

/-- **Signed-Pencil Zero-Tail Horizon Monotonicity & Pven-Wheel `k`-Free Restoration (`GRH52b.3`):** -/
theorem signedPencil_zeroTail_horizon_and_kFree_restoration_transfer :
    (∀ {H H' : ℕ}, 1 ≤ H → H ≤ H' → ∀ {w h d : ℝ} (R : ℝ → ℝ),
      (∀ u : ℝ, 2 * (w / 2 + |h|) ≤ |u| → R u = 0) →
      |d| + 2 * |h| + w ≤ Real.log ((H + 1 : ℕ) : ℝ) →
      0 < w →
      ∀ (χZ : ℕ → ℂ),
        let F : ℝ → ℂ := fun u => Complex.ofReal ((R (u - d) + R (u + d)) / 2)
        primePowerWeilSum χZ F = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n ∧
        ∑ n ∈ ppFinset H', primePowerWeilTerm χZ F n = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n) ∧
    (∀ (P : Finset ℕ), (∀ p ∈ P, 2 ≤ p) →
      ∀ {s L_val H_factor : ℂ}, (1 / 2 : ℝ) ≤ s.re → s ≠ (1 / 2 : ℂ) →
      L_val = H_factor * pvenWheelSquareBackbone P s →
      pvenWheelSquareBackbone P s ≠ 0 ∧ (L_val = 0 ↔ H_factor = 0)) ∧
    ((∏ p ∈ ({2} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 3 / 4 ∧
     (∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 2 / 3 ∧
     (∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 16 / 25 ∧
     (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - (1 : ℚ) / (p : ℚ) ^ 2)) = 768 / 1225 ∧
     (719 < 720 ∧ 887 < 900 ∧ 27701 < 27720 ∧ 360337 < 360360 ∧ 12252197 < 12252240)) := by
  refine ⟨fun {H H'} hH hHH' {w h d} R hR hcov hw χZ => ?_,
    pvenWheelSquareBackbone_nonzero_and_zero_isolation.2.1,
    ⟨pvenWheelSquareBackbone_nonzero_and_zero_isolation.2.2.1.1,
     pvenWheelSquareBackbone_nonzero_and_zero_isolation.2.2.1.2.1,
     pvenWheelSquareBackbone_nonzero_and_zero_isolation.2.2.1.2.2.1,
     pvenWheelSquareBackbone_nonzero_and_zero_isolation.2.2.1.2.2.2,
     by norm_num⟩⟩
  have h1 := cubicBSpline_hyperbolicPoleFilter_bochner_and_grh49b_bridge.2.2.2 hH R hR hcov hw χZ
  have hcov' : |d| + 2 * |h| + w ≤ Real.log ((H' + 1 : ℕ) : ℝ) :=
    hcov.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hHH'))
  have h2 := cubicBSpline_hyperbolicPoleFilter_bochner_and_grh49b_bridge.2.2.2 (by lia : 1 ≤ H') R hR hcov' hw χZ
  exact ⟨h1.2, h2.2.symm.trans h1.2⟩

end

end

#print axioms coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning
#print axioms inverseSobolev_fixedWidth_guard30_invariance
#print axioms signedPencil_zeroTail_horizon_and_kFree_restoration_transfer

end ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
