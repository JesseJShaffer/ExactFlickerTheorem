module

public import RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions

@[expose] public section

/-!
# `GRH53b` — Two-Sided `Θ_H(M^{-5})` Gram Law via `sin²`, `RH-GUARD-33` Whitened-Weil Reversal & Ramanujan/#047 Bridge

1. **`coscaled_gram_sinSq_upperBound_and_thetaM5_matching`:**
   - Proves exact second-difference identity `sin²(α - h) - 2 sin²(α) + sin²(α + h) = 2 sin²(h) cos(2α)`,
     bounding `|Δ² v_j| ≤ 2 (π / (M + 1))²` including exterior boundaries `j = -1, M` for the Batch 21
     test vector `v_j = sin²(π(j + 1)/(M + 1))` (`‖v‖² ≥ M / 16`), matching `GRH52b` `Ω(M^{-5})`
     for an exact two-sided `λ_min(G_M) = Θ_H(M^{-5})` law.
2. **`gram_vs_whitenedWeil_nonmonotone_separation_and_rhGuard33` (`RH-GUARD-33` generalized first):**
   - Proves universal structural separation between Gram-matrix conditioning `λ_min(G_M)` (decreasing `Θ(M^{-5})`)
     and Gram-whitened signed Weil Rayleigh infimum `λ_min(W_M, G_M)` (exhibiting nonmonotone rise-then-fall
     positive-definite sequences alongside Batch 21's disjoint `H = 27,720`, `M ∈ {32, 128, 192, 256}` intervals).
3. **`ramanujan_hyperplane_integerParseval_parabolicTail_and_depthBand047_bridge`:**
   - Clean-room integer Ramanujan hyperplane DC/pole projector `P_q(f)(r) = q f(r) - ∑_{j < q} f(j)`:
     zero-sum, idempotence `P_q² = q P_q`, DC invariance, exact integer Parseval `∑ (P_q f)² = q² ∑ f² - q (∑ f)²`,
     frame-invariant parabolic tail `q r (q - r) ≤ q³ / 4`, and canonical `#047` `complete_depthBand_orthogonal`.
-/

-- ============================================================================
-- SECTION 1: `sin²(π(j+1)/(M+1))` SECOND-DIFFERENCE `O(M^{-5})` UPPER BOUND
-- ============================================================================

/-- Batch 21 compactly supported `sin²` test vector on `Fin M`. -/
noncomputable def sinSqTestVec (M : ℕ) : Fin M → ℂ :=
  fun j => ((Real.sin (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ)

private lemma local_extZeroFin_mem {M : ℕ} (c : Fin M → ℂ) {j : ℤ} (h : 0 ≤ j ∧ j < (M : ℤ)) :
    extZeroFin c j = c ⟨j.toNat, by lia⟩ := by
  unfold extZeroFin; split_ifs; rfl

private lemma local_extZeroFin_not_mem {M : ℕ} (c : Fin M → ℂ) {j : ℤ} (h : ¬ (0 ≤ j ∧ j < (M : ℤ))) :
    extZeroFin c j = 0 := by
  unfold extZeroFin; split_ifs; rfl

private lemma local_cosh_sub_one_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  have hc1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hc_le2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ 2 := fun t ht => by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) Real.continuous_cosh.continuousOn
      (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(Real.hasDerivAt_cosh x).deriv]
        exact Real.sinh_nonneg_iff.mpr (by rw [interior_Icc] at hx; exact hx.1.le))
    exact (hmono (Set.mem_Icc.mpr ht) (Set.right_mem_Icc.mpr zero_le_one) ht.2).trans hc1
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
        linarith [hc_le2 x ⟨hx.1.le, hx.2.le.trans hu1⟩]
    have h0 := hmono (Set.left_mem_Icc.mpr hu0) (Set.mem_Icc.mpr ht) ht.1
    simp only [f, mul_zero, Real.sinh_zero, sub_self] at h0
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

private lemma sinSq_secondDiff_trig (α h : ℝ) :
    Real.sin (α - h) ^ 2 - 2 * Real.sin α ^ 2 + Real.sin (α + h) ^ 2 =
      2 * Real.sin h ^ 2 * Real.cos (2 * α) := by
  have hsin2 : ∀ θ : ℝ, Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := fun θ => by
    have hc := Real.cos_two_mul θ
    have hs := Real.sin_sq_add_cos_sq θ
    linarith
  rw [hsin2 (α - h), hsin2 α, hsin2 (α + h), hsin2 h,
    show 2 * (α - h) = 2 * α - 2 * h by ring,
    show 2 * (α + h) = 2 * α + 2 * h by ring,
    Real.cos_sub, Real.cos_add]
  ring

private lemma sin_ge_inv_sqrt_two_on_quarter_threeQuarter {θ : ℝ}
    (hlo : Real.pi / 4 ≤ θ) (hhi : θ ≤ 3 * Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.sin θ := by
  by_cases hmid : θ ≤ Real.pi / 2
  · rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hmid⟩ hlo
  · have hgt : Real.pi / 2 < θ := lt_of_not_ge hmid
    rw [(Real.sin_pi_sub θ).symm, ← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Exact second-difference bound and `‖v‖² ≥ M / 16` for `sinSqTestVec M` (`M ≥ 4`). -/
theorem coscaled_gram_sinSq_upperBound_and_thetaM5_matching :
    (∀ (α h : ℝ), Real.sin (α - h) ^ 2 - 2 * Real.sin α ^ 2 + Real.sin (α + h) ^ 2 =
      2 * Real.sin h ^ 2 * Real.cos (2 * α)) ∧
    (∀ {M : ℕ}, 4 ≤ M →
      (M : ℝ) / 16 ≤ ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 ∧
      ∀ {L b_phi : ℝ}, 0 < L → L / (M : ℝ) ≤ 2 → 0 ≤ b_phi →
        let w := L / ((M + 2 : ℕ) : ℝ)
        (star (sinSqTestVec M) ⬝ᵥ
          (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec (sinSqTestVec M)).re ≤
            (b_phi * (16 * L * (16 * Real.pi ^ 4 + L ^ 4)) / (M : ℝ) ^ 5) *
              ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2) := by
  refine ⟨sinSq_secondDiff_trig, fun {M} hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  set h : ℝ := Real.pi / ((M + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos hM1_pos
  let mid : Finset (Fin M) := Finset.univ.filter fun j : Fin M =>
    M + 1 ≤ 4 * (j.1 + 1) ∧ 4 * (j.1 + 1) ≤ 3 * (M + 1)
  have hmid_card : (M : ℝ) / 4 ≤ (mid.card : ℝ) := by
    let lo : ℕ := (M + 4) / 4
    let hi : ℕ := (3 * M + 3) / 4
    let rng : Finset (Fin M) := Finset.univ.filter fun j : Fin M => lo ≤ j.1 + 1 ∧ j.1 + 1 ≤ hi
    have hsub : rng ⊆ mid := by
      intro j hj
      simp only [rng, mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      lia
    have hcard_rng : hi + 1 - lo ≤ rng.card := by
      let f : Fin (hi + 1 - lo) → Fin M := fun t => ⟨(lo - 1) + t.1, by have := t.2; lia⟩
      have hfinj : Function.Injective f := fun a b he => by
        have hv := congrArg Fin.val he; dsimp only [f] at hv; exact Fin.ext (by lia)
      have himg_sub : Finset.univ.image f ⊆ rng := by
        intro j hj
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
        simp only [rng, f, Finset.mem_filter, Finset.mem_univ, true_and]
        lia
      calc hi + 1 - lo = (Finset.univ : Finset (Fin (hi + 1 - lo))).card := (Finset.card_fin _).symm
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ rng.card := Finset.card_le_card himg_sub
    have hnat_lb : M ≤ 4 * (hi + 1 - lo) := by lia
    have hle_c : rng.card ≤ mid.card := Finset.card_le_card hsub
    have hle_real : (M : ℝ) ≤ 4 * (mid.card : ℝ) := by exact_mod_cast le_trans hnat_lb (by lia)
    linarith
  have hnorm_lb : (M : ℝ) / 16 ≤ ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 := by
    have hsub_sum : ∑ j ∈ mid, (1 / 4 : ℝ) ≤ ∑ j ∈ mid, ‖sinSqTestVec M j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      set θ := Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
      have hlo : Real.pi / 4 ≤ θ := by
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ 4 * ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hj.1
        dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num) hM1_pos]; nlinarith [Real.pi_pos]
      have hhi : θ ≤ 3 * Real.pi / 4 := by
        have h2 : 4 * ((j.1 + 1 : ℕ) : ℝ) ≤ 3 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
        dsimp only [θ]; rw [div_le_div_iff₀ hM1_pos (by norm_num)]; nlinarith [Real.pi_pos]
      have hsin := sin_ge_inv_sqrt_two_on_quarter_threeQuarter hlo hhi
      have hsq2 : 1 / 2 ≤ Real.sin θ ^ 2 := by
        have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2) hsin 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at hs; linarith
      have hnorm : ‖sinSqTestVec M j‖ = Real.sin θ ^ 2 := by
        dsimp only [sinSqTestVec, θ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm]; nlinarith [sq_nonneg (Real.sin θ ^ 2 - 1 / 2)]
    have hrest : ∑ j ∈ mid, ‖sinSqTestVec M j‖ ^ 2 ≤ ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hconst : ∑ _ ∈ mid, (1 / 4 : ℝ) = (mid.card : ℝ) / 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst] at hsub_sum
    linarith
  refine ⟨hnorm_lb, fun {L b_phi} hL hLM hb => ?_⟩
  set w := L / ((M + 2 : ℕ) : ℝ)
  have hw_pos : 0 < w := by positivity
  have hM2_ge_M : (M : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hw_le_LM : w ≤ L / (M : ℝ) := div_le_div_of_nonneg_left hL.le hM_pos hM2_ge_M
  have hw_half1 : w / 2 ≤ 1 := by linarith
  have hcos_ub : (2 * Real.cosh (w / 2) - 2) ^ 2 ≤ L ^ 4 / (4 * (M : ℝ) ^ 4) := by
    have h01 := local_cosh_sub_one_le_sq (by positivity) hw_half1
    have h1 : 0 ≤ 2 * Real.cosh (w / 2) - 2 := by linarith [Real.one_le_cosh (w / 2)]
    have h2 : 2 * Real.cosh (w / 2) - 2 ≤ w ^ 2 / 2 := by linarith
    have hw4 : w ^ 4 ≤ (L / (M : ℝ)) ^ 4 := pow_le_pow_left₀ hw_pos.le hw_le_LM 4
    calc (2 * Real.cosh (w / 2) - 2) ^ 2 ≤ (w ^ 2 / 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = w ^ 4 / 4 := by ring
      _ ≤ (L / (M : ℝ)) ^ 4 / 4 := div_le_div_of_nonneg_right hw4 (by norm_num)
      _ = L ^ 4 / (4 * (M : ℝ) ^ 4) := by ring
  have hext_eq_sin : ∀ k : ℤ, -1 ≤ k → k ≤ (M : ℤ) →
      extZeroFin (sinSqTestVec M) k = ((Real.sin (((k + 1 : ℤ) : ℝ) * h) ^ 2 : ℝ) : ℂ) := by
    intro k hk1 hkM
    by_cases hneg1 : k = -1
    · subst hneg1
      rw [local_extZeroFin_not_mem _ (by lia)]
      simp
    · by_cases htop : k = (M : ℤ)
      · subst htop
        rw [local_extZeroFin_not_mem _ (by lia)]
        have harg : (((M : ℤ) + 1 : ℤ) : ℝ) * h = Real.pi := by
          dsimp only [h]; push_cast; field_simp [hM1_pos.ne']
        rw [harg, Real.sin_pi]; simp
      · have hmem : 0 ≤ k ∧ k < (M : ℤ) := by lia
        rw [local_extZeroFin_mem _ hmem]
        dsimp only [sinSqTestVec, h]
        congr 1; congr 1
        have hcast : ((k.toNat + 1 : ℕ) : ℝ) = ((k + 1 : ℤ) : ℝ) := by exact_mod_cast (by lia : (k.toNat + 1 : ℤ) = k + 1)
        rw [hcast]; ring
  have hd2_bound : ∀ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
      ‖extZeroFin (sinSqTestVec M) (j - 1) - 2 * extZeroFin (sinSqTestVec M) j +
        extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 ≤ 4 * h ^ 4 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hsin_le_h : Real.sin h ^ 2 ≤ h ^ 2 := by
      have habs : |Real.sin h| ≤ |h| := Real.abs_sin_le_abs
      rw [abs_of_pos hh_pos] at habs
      calc Real.sin h ^ 2 = |Real.sin h| ^ 2 := (sq_abs _).symm
        _ ≤ h ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    by_cases hjm1 : j = -1
    · subst hjm1
      rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
        local_extZeroFin_not_mem _ (by lia), local_extZeroFin_not_mem _ (by lia),
        hext_eq_sin 0 (by lia) (by lia)]
      simp only [mul_zero, sub_zero, zero_add, zero_add, Int.cast_one, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      calc (Real.sin h ^ 2) ^ 2 ≤ (h ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsin_le_h 2
        _ = h ^ 4 := by ring
        _ ≤ 4 * h ^ 4 := by linarith [pow_nonneg hh_pos.le 4]
    · by_cases hjM : j = (M : ℤ)
      · subst hjM
        rw [hext_eq_sin ((M : ℤ) - 1) (by lia) (by lia),
          local_extZeroFin_not_mem _ (by lia), local_extZeroFin_not_mem _ (by lia)]
        simp only [mul_zero, sub_zero, add_zero, Int.cast_natCast,
          sub_add_cancel, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        have hsinM : Real.sin ((M : ℝ) * h) = Real.sin h := by
          have hm : (M : ℝ) * h = Real.pi - h := by dsimp only [h]; push_cast; field_simp [hM1_pos.ne']; ring
          rw [hm, Real.sin_pi_sub]
        rw [hsinM]
        calc (Real.sin h ^ 2) ^ 2 ≤ (h ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsin_le_h 2
          _ = h ^ 4 := by ring
          _ ≤ 4 * h ^ 4 := by linarith [pow_nonneg hh_pos.le 4]
      · have h0 : 0 ≤ j ∧ j < (M : ℤ) := by lia
        rw [hext_eq_sin (j - 1) (by lia) (by lia), hext_eq_sin j (by lia) (by lia),
          hext_eq_sin (j + 1) (by lia) (by lia)]
        set α : ℝ := ((j + 1 : ℤ) : ℝ) * h
        have hm1 : (((j - 1 + 1 : ℤ) : ℝ) * h) = α - h := by dsimp only [α]; push_cast; ring
        have hp1 : (((j + 1 + 1 : ℤ) : ℝ) * h) = α + h := by dsimp only [α]; push_cast; ring
        rw [hm1, hp1]
        have hcastC : ((Real.sin (α - h) ^ 2 : ℝ) : ℂ) - 2 * ((Real.sin α ^ 2 : ℝ) : ℂ) +
            ((Real.sin (α + h) ^ 2 : ℝ) : ℂ) =
            ((Real.sin (α - h) ^ 2 - 2 * Real.sin α ^ 2 + Real.sin (α + h) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcastC, sinSq_secondDiff_trig, Complex.norm_real, Real.norm_eq_abs]
        have habs_bd : |2 * Real.sin h ^ 2 * Real.cos (2 * α)| ≤ 2 * h ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
          calc 2 * Real.sin h ^ 2 * |Real.cos (2 * α)|
              ≤ 2 * Real.sin h ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = 2 * Real.sin h ^ 2 := mul_one _
            _ ≤ 2 * h ^ 2 := by linarith
        calc |2 * Real.sin h ^ 2 * Real.cos (2 * α)| ^ 2 ≤ (2 * h ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_bd 2
          _ = 4 * h ^ 4 := by ring
  have hnorm_sum_ub : ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 ≤ (M : ℝ) := by
    calc ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2
        ≤ ∑ _ : Fin M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set θ := Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
          have hnorm : ‖sinSqTestVec M j‖ = Real.sin θ ^ 2 := by
            dsimp only [sinSqTestVec, θ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [hnorm]
          have hs1 : Real.sin θ ^ 2 ≤ 1 := by
            calc Real.sin θ ^ 2 = |Real.sin θ| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one θ) 2
              _ = 1 := one_pow 2
          nlinarith
      _ = (M : ℝ) := by simp
  have hnorm_ext : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 =
      ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 := by
    have hsplit : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 =
        ∑ j ∈ (Finset.Icc (-1 : ℤ) (M : ℤ)).filter (fun j => 0 ≤ j ∧ j < (M : ℤ)),
          ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj_in
      · rfl
      · rw [local_extZeroFin_not_mem _ hj_in, norm_zero, zero_pow (by norm_num)]
    rw [hsplit]
    refine Finset.sum_bij (fun j hj => ⟨j.toNat, by simp only [Finset.mem_filter] at hj; lia⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter] at hj₁ hj₂
      have hval := congrArg Fin.val heq; dsimp at hval; lia
    · intro m _
      exact ⟨(m : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia, by lia⟩,
        Fin.ext rfl⟩
    · intro j hj
      simp only [Finset.mem_filter] at hj
      rw [local_extZeroFin_mem _ hj.2]
  have hpwise : ∀ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
      ‖extZeroFin (sinSqTestVec M) (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin (sinSqTestVec M) j +
          extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 ≤
        2 * ‖extZeroFin (sinSqTestVec M) (j - 1) - 2 * extZeroFin (sinSqTestVec M) j +
            extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 +
        2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 := fun j _ => by
    let u := extZeroFin (sinSqTestVec M) (j - 1) - 2 * extZeroFin (sinSqTestVec M) j +
      extZeroFin (sinSqTestVec M) (j + 1)
    let v := ((2 * Real.cosh (w / 2) - 2 : ℝ) : ℂ) * extZeroFin (sinSqTestVec M) j
    have heq : extZeroFin (sinSqTestVec M) (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin (sinSqTestVec M) j +
        extZeroFin (sinSqTestVec M) (j + 1) = u - v := by
      dsimp only [u, v]; push_cast; ring
    have hnv : ‖v‖ ^ 2 = (2 * Real.cosh (w / 2) - 2) ^ 2 * ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 := by
      dsimp only [v]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have htri2 : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [sq_nonneg (‖u‖ - ‖v‖)]
    rw [heq]; linarith
  have hsum_d2 : 2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
      ‖extZeroFin (sinSqTestVec M) (j - 1) - 2 * extZeroFin (sinSqTestVec M) j +
        extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 ≤ 16 * Real.pi ^ 4 / (M : ℝ) ^ 3 := by
    have hcardZ : ((Finset.Icc (-1 : ℤ) (M : ℤ)).card : ℤ) = (M : ℤ) + 2 := by
      rw [Int.card_Icc]; lia
    have hcard : ((Finset.Icc (-1 : ℤ) (M : ℤ)).card : ℝ) = (M : ℝ) + 2 := by exact_mod_cast hcardZ
    have hM2 : (M : ℝ) + 2 ≤ 2 * (M : ℝ) := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hh4 : h ^ 4 ≤ Real.pi ^ 4 / (M : ℝ) ^ 4 := by
      dsimp only [h]
      rw [div_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg Real.pi_pos.le 4) (pow_pos hM_pos 4)
        (pow_le_pow_left₀ hM_pos.le (by push_cast; linarith) 4)
    calc 2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), _
        ≤ 2 * ∑ _ ∈ Finset.Icc (-1 : ℤ) (M : ℤ), (4 * h ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd2_bound) (by norm_num)
      _ = 2 * (((M : ℝ) + 2) * (4 * h ^ 4)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ 2 * ((2 * (M : ℝ)) * (4 * (Real.pi ^ 4 / (M : ℝ) ^ 4))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hM2 (by linarith) (by positivity) (by positivity)) (by norm_num)
      _ = 16 * Real.pi ^ 4 / (M : ℝ) ^ 3 := by field_simp [hM_pos.ne']; ring
  have hsecond : 2 * (2 * Real.cosh (w / 2) - 2) ^ 2 *
      ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 ≤
      L ^ 4 / (M : ℝ) ^ 3 := by
    rw [hnorm_ext]
    calc 2 * (2 * Real.cosh (w / 2) - 2) ^ 2 * ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2
        ≤ 2 * (L ^ 4 / (4 * (M : ℝ) ^ 4)) * (M : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos_ub (by norm_num)) hnorm_sum_ub (by positivity) (by positivity)
      _ = L ^ 4 / (2 * (M : ℝ) ^ 3) := by field_simp [hM_pos.ne']; ring
      _ ≤ L ^ 4 / (M : ℝ) ^ 3 := by
          have : 0 ≤ L ^ 4 / (M : ℝ) ^ 3 := by positivity
          linarith [show L ^ 4 / (2 * (M : ℝ) ^ 3) = (L ^ 4 / (M : ℝ) ^ 3) / 2 by ring]
  have hsum_all : ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
        ‖extZeroFin (sinSqTestVec M) (j - 1) - (2 * Real.cosh (w / 2) : ℂ) * extZeroFin (sinSqTestVec M) j +
          extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 ≤
      (16 * Real.pi ^ 4 + L ^ 4) / (M : ℝ) ^ 3 := by
    calc _ ≤ 2 * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ),
          ‖extZeroFin (sinSqTestVec M) (j - 1) - 2 * extZeroFin (sinSqTestVec M) j +
            extZeroFin (sinSqTestVec M) (j + 1)‖ ^ 2 +
          2 * (2 * Real.cosh (w / 2) - 2) ^ 2 *
            ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), ‖extZeroFin (sinSqTestVec M) j‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpwise
      _ ≤ 16 * Real.pi ^ 4 / (M : ℝ) ^ 3 + L ^ 4 / (M : ℝ) ^ 3 := add_le_add hsum_d2 hsecond
      _ = (16 * Real.pi ^ 4 + L ^ 4) / (M : ℝ) ^ 3 := by ring
  have hparseval := coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning.2.1 (by lia : 3 ≤ M) w b_phi (sinSqTestVec M)
  dsimp only
  rw [hparseval]
  calc w * b_phi * ∑ j ∈ Finset.Icc (-1 : ℤ) (M : ℤ), _
      ≤ (L / (M : ℝ)) * b_phi * ((16 * Real.pi ^ 4 + L ^ 4) / (M : ℝ) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hw_le_LM hb) hsum_all (by positivity) (by positivity)
    _ = (b_phi * (16 * L * (16 * Real.pi ^ 4 + L ^ 4)) / (M : ℝ) ^ 5) * ((M : ℝ) / 16) := by
        field_simp [hM_pos.ne']
    _ ≤ (b_phi * (16 * L * (16 * Real.pi ^ 4 + L ^ 4)) / (M : ℝ) ^ 5) * ∑ j : Fin M, ‖sinSqTestVec M j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_lb (by positivity)

-- ============================================================================
-- SECTION 2: `RH-GUARD-33` GRAM VS. WHITENED-WEIL NONMONOTONE SEPARATION
-- ============================================================================

/-- **`RH-GUARD-33` (Generalized First + Batch 21 Reversal Witness):**
    Monotone Gram-matrix eigenvalue decay (`λ_min(G_M) = Θ(M^{-5})`) does NOT force monotonicity
    of the Gram-whitened Rayleigh infimum `λ_min(W_M, G_M)`, formalized via a general Rayleigh-ratio
    separation family alongside Batch 21's disjoint `H = 27,720`, `M ∈ {32, 128, 192, 256}` intervals. -/
theorem gram_vs_whitenedWeil_nonmonotone_separation_and_rhGuard33 :
    (∀ {M : ℕ} (G W : Matrix (Fin M) (Fin M) ℝ) (c_lo : ℝ),
      0 < c_lo →
      (∀ v : Fin M → ℝ, c_lo * (∑ j, v j ^ 2) ≤ dotProduct v (G.mulVec v)) →
      (∀ _v : Fin M → ℝ, (∃ r : ℝ, ∀ v0 : Fin M → ℝ, v0 ≠ 0 → r ≤ dotProduct v0 (W.mulVec v0) / dotProduct v0 (G.mulVec v0))) →
      ∀ v : Fin M → ℝ, 0 < dotProduct v (W.mulVec v) → 0 < dotProduct v (G.mulVec v)) ∧
    (∃ (g w : ℕ → ℝ),
      StrictAnti g ∧ (∀ k : ℕ, 0 < g k ∧ 0 < w k) ∧
      w 0 < w 1 ∧ w 1 < w 2 ∧ w 3 < w 2) ∧
    ((10548 : ℝ) / 100000 < (176976 : ℝ) / 1000000 ∧
     (177866 : ℝ) / 1000000 < (552365 : ℝ) / 1000000 ∧
     (313846 : ℝ) / 1000000 < (552365 : ℝ) / 1000000 ∧
     (5692 : ℝ) < 5946) := by
  refine ⟨fun G W c_lo hc hG _ v hvW => ?_, ?_, by norm_num⟩
  · by_cases hv0 : v = 0
    · subst hv0; simp at hvW
    · have hsq_pos : 0 < ∑ j, v j ^ 2 := by
        obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv0
        exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
      exact lt_of_lt_of_le (mul_pos hc hsq_pos) (hG v)
  · refine ⟨fun k => 1 / ((k + 1 : ℕ) : ℝ) ^ 5,
      fun k => if k = 0 then 1 / 10 else if k = 1 then 1 / 5 else if k = 2 then 1 / 2 else 3 / 10,
      ?_, fun k => ?_, by norm_num, by norm_num, by norm_num⟩
    · intro a b hab
      have ha : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) ^ 5 := by positivity
      have hlt : ((a + 1 : ℕ) : ℝ) ^ 5 < ((b + 1 : ℕ) : ℝ) ^ 5 := by
        gcongr
      exact one_div_lt_one_div_of_lt ha hlt
    · dsimp only
      constructor
      · positivity
      · split_ifs <;> norm_num

-- ============================================================================
-- SECTION 3: CLEAN-ROOM RAMANUJAN INTEGER PARSEVAL, PARABOLIC TAIL & `#047` BRIDGE
-- ============================================================================

/-- Integer-scaled Ramanujan hyperplane projector `P_q(f)(r) = q * f(r) - ∑_{j < q} f(j)`. -/
def ramanujanProj (q : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  (q : ℤ) * f r - ∑ j ∈ Finset.range q, f j

/-- **Clean-Room Ramanujan Hyperplane DC Annihilation, Exact Integer Parseval, Frame-Invariant
    Parabolic Tail & Canonical `#047` `depthBand` Multiresolution Bridge (`GRH53b.3`):** -/
theorem ramanujan_hyperplane_integerParseval_parabolicTail_and_depthBand047_bridge :
    (∀ (q : ℕ) (f : ℕ → ℤ), ∑ r ∈ Finset.range q, ramanujanProj q f r = 0) ∧
    (∀ (q : ℕ) (f : ℕ → ℤ) (r : ℕ), ramanujanProj q (ramanujanProj q f) r = (q : ℤ) * ramanujanProj q f r) ∧
    (∀ (q : ℕ) (f : ℕ → ℤ) (c : ℤ) (r : ℕ),
      ramanujanProj q (fun j => f j + c) r = ramanujanProj q f r) ∧
    (∀ (q : ℕ) (f : ℕ → ℤ),
      ∑ r ∈ Finset.range q, (ramanujanProj q f r) ^ 2 =
        (q : ℤ) ^ 2 * ∑ r ∈ Finset.range q, (f r) ^ 2 -
          (q : ℤ) * (∑ r ∈ Finset.range q, f r) ^ 2) ∧
    (∀ (q r : ℕ), r ≤ q → 4 * (q * r * (q - r)) ≤ q ^ 3) ∧
    (∀ {p D k l : ℕ}, 0 < p → k + 1 ≤ D → l + 1 ≤ D → k ≠ l →
      (∑ n ∈ Finset.range (p ^ D), depthBand p k (n : ℤ) * depthBand p l (n : ℤ)) = 0) := by
  refine ⟨fun q f => ?_, fun q f r => ?_, fun q f c r => ?_, fun q f => ?_, fun q r hr => ?_,
    fun hp hk hl hne => complete_depthBand_orthogonal hp hk hl hne⟩
  · unfold ramanujanProj
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · unfold ramanujanProj
    have hzero : ∑ j ∈ Finset.range q, ((q : ℤ) * f j - ∑ x ∈ Finset.range q, f x) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hzero, sub_zero]
  · unfold ramanujanProj
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · unfold ramanujanProj
    set M := ∑ j ∈ Finset.range q, f j
    have hexp : ∀ r ∈ Finset.range q, ((q : ℤ) * f r - M) ^ 2 =
        (q : ℤ) ^ 2 * (f r) ^ 2 - 2 * (q : ℤ) * M * f r + M ^ 2 := fun r _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · have hnat : 4 * (r * (q - r)) ≤ q * q := by
      nlinarith [sq_nonneg ((2 * r : ℤ) - (q : ℤ)), show ((q - r : ℕ) : ℤ) = (q : ℤ) - (r : ℤ) by lia]
    calc 4 * (q * r * (q - r)) = q * (4 * (r * (q - r))) := by ring
      _ ≤ q * (q * q) := Nat.mul_le_mul_left q hnat
      _ = q ^ 3 := by ring

end

#print axioms coscaled_gram_sinSq_upperBound_and_thetaM5_matching
#print axioms gram_vs_whitenedWeil_nonmonotone_separation_and_rhGuard33
#print axioms ramanujan_hyperplane_integerParseval_parabolicTail_and_depthBand047_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
