module

public import RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GrenanderSzegoAsymptoticLimitEngine

open Complex MeasureTheory Filter Set Topology Metric Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.Research.AtomicMeasureWeilDecayAndAdaptiveSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine

@[expose] public section

/-!
# `GRH60a.5` — Asymptotic Grenander–Szegő Limit (`λ_min(T_N(f)) → inf f`) & Unified `RH-GUARD-30`/`31`/`36`

Upgrades `GRH54b`'s Rayleigh sandwich with modulated Dirichlet kernel test vectors `v_N(j) = exp(-I j θ₁)`
to prove `Tendsto (toeplitzRayleighInf f) atTop (𝓝 (sInf (f '' Icc (-π) π)))`, unified with
`RH-GUARD-30` atomic-measure kernel collapse, `RH-GUARD-31` `O(M^{-5})` co-scaled decay, and
`RH-GUARD-36` constant-`κ` diagonal-scaling collapse.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITION
-- ============================================================================

/-- Exact finite-dimension Rayleigh infimum of `toeplitzMatrix f N` over nonzero vectors `c : Fin N → ℂ`. -/
noncomputable def toeplitzRayleighInf (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ c : Fin N → ℂ, c ≠ 0 ∧
    r = (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re / (∑ j : Fin N, ‖c j‖ ^ 2) }

-- ============================================================================
-- SECTION 2: ASYMPTOTIC GRENANDER-SZEGŐ LIMIT & UNIFIED RH-GUARD-30/31/36
-- ============================================================================

private lemma norm_exp_I_sub_one_sq (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
  have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
    rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h1 := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    exact h1
  have hpy : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  rw [hcos, hsin]
  linear_combination (4 * Real.sin (t / 2) ^ 2) * hpy

private lemma dirichlet_kernel_tail_bound (N : ℕ) (t : ℝ) (s_min : ℝ) (hs_pos : 0 < s_min)
    (hsin : s_min ≤ |Real.sin (t / 2)|) :
    ‖∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))‖ ^ 2 ≤ (s_min ^ 2)⁻¹ := by
  let r : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hr_norm : ‖r‖ = 1 := by
    dsimp only [r]; rw [mul_comm Complex.I (t : ℂ)]; exact Complex.norm_exp_ofReal_mul_I t
  have hsum_eq : (∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))) * (r - 1) = r ^ N - 1 := by
    have hpow : (∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))) = ∑ j ∈ Finset.range N, r ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [r]; rw [← Complex.exp_natCast_mul]; congr 1; ring
    rw [hpow, geom_sum_mul]
  have hprod_le : ‖∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))‖ ^ 2 * (4 * Real.sin (t / 2) ^ 2) ≤ 4 := by
    have hnorm : ‖∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))‖ * ‖r - 1‖ ≤ 2 := by
      rw [← norm_mul, hsum_eq]
      calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hr_norm, one_pow, norm_one]; norm_num
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    rw [mul_pow, norm_exp_I_sub_one_sq] at hsq
    linarith
  have hsin_sq : 4 * s_min ^ 2 ≤ 4 * Real.sin (t / 2) ^ 2 := by
    have hsq_sin : s_min ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hs_pos]; exact hsin)
    linarith
  have h4s_pos : 0 < 4 * s_min ^ 2 := by positivity
  calc ‖∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * (t : ℂ))‖ ^ 2
      ≤ 4 / (4 * Real.sin (t / 2) ^ 2) := (le_div_iff₀ (lt_of_lt_of_le h4s_pos hsin_sq)).mpr hprod_le
    _ ≤ 4 / (4 * s_min ^ 2) := div_le_div_of_nonneg_left (by norm_num) h4s_pos hsin_sq
    _ = (s_min ^ 2)⁻¹ := by field_simp [hs_pos.ne']

private lemma sin_abs_lower_bound_on_annulus {a c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_half : c₁ ≤ Real.pi / 2)
    (hc₂ : c₂ < Real.pi) (ha1 : c₁ ≤ |a|) (ha2 : |a| ≤ c₂) :
    min (Real.sin c₁) (Real.sin (Real.pi - c₂)) ≤ |Real.sin a| := by
  have ha_pos : 0 < |a| := lt_of_lt_of_le hc₁ ha1
  have ha_lt_pi : |a| < Real.pi := lt_of_le_of_lt ha2 hc₂
  have hsin_abs : |Real.sin a| = Real.sin |a| := by
    rcases le_total 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [abs_of_nonneg ha0]))]
    · rw [abs_of_nonpos ha0, ← abs_neg (Real.sin a), ← Real.sin_neg a,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ha0) (by linarith [abs_of_nonpos ha0]))]
  rw [hsin_abs]
  rcases le_total |a| (Real.pi / 2) with hpi2 | hpi2
  · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 ha1)
  · have hsub_le : Real.pi - |a| ≤ Real.pi / 2 := by linarith
    rw [← Real.sin_pi_sub |a|]
    exact (min_le_right _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hsub_le (by linarith))

/-- **`GRH60a.5` (Asymptotic Grenander–Szegő Limit `λ_min(T_N(f)) → inf f`):**
    Upgrades `GRH54b`'s sandwich with modulated Dirichlet test vectors `v_N(j) = exp(-I j θ₁)`:
    1. For any continuous `f` on `[-π, π]`, any `θ₀ ∈ [-π, π]`, and any `ε > 0`,
       `∃ N₀ ≥ 1, ∀ N ≥ N₀, ∃ v ≠ 0, Re(vᴴ T_N(f) v) / ‖v‖^2 ≤ f θ₀ + ε`;
    2. Exact convergence `Tendsto (toeplitzRayleighInf f) atTop (𝓝 (sInf (f '' Icc (-π) π)))`,
       paired with `GRH54b`'s lower floor `inf f ≤ toeplitzRayleighInf f N`. -/
theorem grenanderSzego_asymptotic_limit_and_dirichlet_test :
    (∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) →
      ∀ θ₀ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ v : Fin N → ℂ, v ≠ 0 ∧
            (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re / (∑ j : Fin N, ‖v j‖ ^ 2) ≤ f θ₀ + ε) ∧
    (∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) →
      let m := sInf (f '' Set.Icc (-Real.pi) Real.pi)
      (∀ N : ℕ, 1 ≤ N → m ≤ toeplitzRayleighInf f N) ∧
      Tendsto (toeplitzRayleighInf f) atTop (𝓝 m)) := by
  have hdir : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) →
      ∀ θ₀ ∈ Set.Icc (-Real.pi) Real.pi, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ v : Fin N → ℂ, v ≠ 0 ∧
            (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re / (∑ j : Fin N, ‖v j‖ ^ 2) ≤ f θ₀ + ε := by
    intro f hf θ₀ hθ₀ ε hε
    have hcont_at₀ := hf θ₀ hθ₀
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousWithinAt_iff.mp hcont_at₀ (ε / 3) (by linarith)
    let η : ℝ := min (δ₀ / 2) (Real.pi / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith [Real.pi_pos])
    let θ₁ : ℝ := if θ₀ = -Real.pi then -Real.pi + η else if θ₀ = Real.pi then Real.pi - η else θ₀
    have hθ₁_ioo : θ₁ ∈ Set.Ioo (-Real.pi) Real.pi := by
      dsimp only [θ₁]
      split_ifs with h1 h2
      · exact ⟨by linarith, by linarith [Real.pi_pos, min_le_right (δ₀ / 2) (Real.pi / 2)]⟩
      · exact ⟨by linarith [Real.pi_pos, min_le_right (δ₀ / 2) (Real.pi / 2)], by linarith⟩
      · exact ⟨lt_of_le_of_ne hθ₀.1 (Ne.symm h1), lt_of_le_of_ne hθ₀.2 h2⟩
    have hθ₁_f : f θ₁ ≤ f θ₀ + ε / 3 := by
      have hdist : dist θ₁ θ₀ < δ₀ := by
        dsimp only [θ₁]
        split_ifs with h1 h2
        · rw [h1, Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos hη_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
        · rw [h2, Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
        · rw [dist_self]; exact hδ₀
      have hlt := hball₀ (Ioo_subset_Icc_self hθ₁_ioo) hdist
      rw [Real.dist_eq] at hlt
      linarith [le_abs_self (f θ₁ - f θ₀)]
    have hcont₁ : ContinuousAt f θ₁ :=
      hf.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioo (-Real.pi) Real.pi, Ioo_subset_Icc_self, isOpen_Ioo, hθ₁_ioo⟩)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont₁ (ε / 3) (by linarith)
    let δ : ℝ := min (δ₁ / 2) (min ((θ₁ + Real.pi) / 2) ((Real.pi - θ₁) / 2))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hθ₁_ioo.1]) (by linarith [hθ₁_ioo.2]))
    have hδ_le1 : δ ≤ (θ₁ + Real.pi) / 2 :=
      (min_le_right (δ₁ / 2) (min ((θ₁ + Real.pi) / 2) ((Real.pi - θ₁) / 2))).trans (min_le_left _ _)
    have hδ_le2 : δ ≤ (Real.pi - θ₁) / 2 :=
      (min_le_right (δ₁ / 2) (min ((θ₁ + Real.pi) / 2) ((Real.pi - θ₁) / 2))).trans (min_le_right _ _)
    have hlo_gt : -Real.pi < θ₁ - δ := by linarith [hθ₁_ioo.1]
    have hhi_lt : θ₁ + δ < Real.pi := by linarith [hθ₁_ioo.2]
    have hmid_le : ∀ θ ∈ Set.Icc (θ₁ - δ) (θ₁ + δ), f θ ≤ f θ₀ + 2 * ε / 3 := fun θ hθ => by
      have hdist : dist θ θ₁ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have hδ_le : δ ≤ δ₁ / 2 := min_le_left _ _
        exact ⟨by linarith [hθ.1, half_lt_self hδ₁], by linarith [hθ.2, half_lt_self hδ₁]⟩
      have hlt := hball₁ hdist
      rw [Real.dist_eq] at hlt
      linarith [le_abs_self (f θ - f θ₁)]
    let c₁ : ℝ := δ / 2
    let c₂ : ℝ := (Real.pi + |θ₁|) / 2
    have hc₁_pos : 0 < c₁ := by positivity
    have hc₁_half : c₁ ≤ Real.pi / 2 := by dsimp only [c₁]; linarith
    have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity [Real.pi_pos]
    have hc₂_lt : c₂ < Real.pi := by
      have habs : |θ₁| < Real.pi := abs_lt.mpr hθ₁_ioo
      dsimp only [c₂]; linarith
    let s_min : ℝ := min (Real.sin c₁) (Real.sin (Real.pi - c₂))
    have hs_pos : 0 < s_min := lt_min
      (Real.sin_pos_of_pos_of_lt_pi hc₁_pos (hc₁_half.trans_lt (by linarith [Real.pi_pos])))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hc₂_pos]))
    obtain ⟨M_f, hM_f⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
    let D_f : ℝ := max (M_f - (f θ₀ + 2 * ε / 3)) 0
    have hDf_nn : 0 ≤ D_f := le_max_right _ _
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos (by linarith : 0 < ε / 3) (by positivity : 0 < D_f / s_min ^ 2 + 1))
    refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 N₀) hN
    let v : Fin N → ℂ := fun j => Complex.exp (-Complex.I * (j.1 : ℂ) * (θ₁ : ℂ))
    have hv_norm : ∀ j : Fin N, ‖v j‖ = 1 := fun j => by
      dsimp only [v]
      rw [show -Complex.I * (j.1 : ℂ) * (θ₁ : ℂ) = (((-(j.1 : ℝ) * θ₁ : ℝ) : ℂ)) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hv_sum : ∑ j : Fin N, ‖v j‖ ^ 2 = (N : ℝ) := by simp [hv_norm]
    have hv_ne : v ≠ 0 := fun h0 => by
      have h0j : ∑ j : Fin N, ‖v j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by simp [congrFun h0 j]
      rw [hv_sum] at h0j
      exact absurd h0j (Nat.cast_pos.mpr hN1).ne'
    have hquad := allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.1 hf N v
    have hpar := allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.1
      (continuousOn_const : ContinuousOn (fun _ : ℝ => f θ₀ + 2 * ε / 3) (Set.Icc (-Real.pi) Real.pi)) N v
    have hT_const : (star v ⬝ᵥ (toeplitzMatrix (fun _ : ℝ => f θ₀ + 2 * ε / 3) N).mulVec v).re =
        (f θ₀ + 2 * ε / 3) * (N : ℝ) := by
      have h2 := allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
        (continuousOn_const : ContinuousOn (fun _ : ℝ => f θ₀ + 2 * ε / 3) (Set.Icc (-Real.pi) Real.pi))
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) N v
      rw [hv_sum] at h2; exact le_antisymm h2.2 h2.1
    let K : ℝ → ℝ := fun θ => ‖∑ j : Fin N, v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2
    have hK_eq : ∀ θ : ℝ, K θ = ‖∑ j : Fin N, Complex.exp (Complex.I * (j.1 : ℂ) * ((θ - θ₁ : ℝ) : ℂ))‖ ^ 2 := fun θ => by
      dsimp only [K, v]; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hK_cont : Continuous K := by dsimp only [K]; fun_prop
    have hK_bd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, (θ ≤ θ₁ - δ ∨ θ₁ + δ ≤ θ) → K θ ≤ (s_min ^ 2)⁻¹ :=
      fun θ hθ hside => by
        rw [hK_eq θ]
        refine dirichlet_kernel_tail_bound N (θ - θ₁) s_min hs_pos (sin_abs_lower_bound_on_annulus hc₁_pos hc₁_half hc₂_lt ?_ ?_)
        · rcases hside with h1 | h2
          · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, le_div_iff₀ (two_pos : (0 : ℝ) < 2)]
            calc c₁ * 2 = δ := by dsimp only [c₁]; ring
              _ ≤ θ₁ - θ := by linarith
              _ ≤ |θ - θ₁| := by linarith [neg_le_abs (θ - θ₁)]
          · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, le_div_iff₀ (two_pos : (0 : ℝ) < 2)]
            calc c₁ * 2 = δ := by dsimp only [c₁]; ring
              _ ≤ θ - θ₁ := by linarith
              _ ≤ |θ - θ₁| := le_abs_self _
        · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
          calc |θ - θ₁| ≤ |θ| + |θ₁| := abs_sub θ θ₁
            _ ≤ Real.pi + |θ₁| := by linarith [abs_le.mpr hθ]
            _ = c₂ * 2 := by dsimp only [c₂]; ring
    have hdiff_int : (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re - (f θ₀ + 2 * ε / 3) * (N : ℝ) =
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (f θ - (f θ₀ + 2 * ε / 3)) * K θ := by
      have h1_int : IntervalIntegrable (fun θ => f θ * ‖∑ j : Fin N, v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2)
          volume (-Real.pi) Real.pi :=
        (ContinuousOn.mul hf hK_cont.continuousOn).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      have h2_int : IntervalIntegrable (fun θ => (f θ₀ + 2 * ε / 3) * ‖∑ j : Fin N, v j * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ))‖ ^ 2)
          volume (-Real.pi) Real.pi :=
        (continuousOn_const.mul hK_cont.continuousOn).intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
      rw [hquad, ← hT_const, hpar, ← mul_sub, ← intervalIntegral.integral_sub h1_int h2_int]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_; dsimp only [K]; ring
    let g : ℝ → ℝ := fun θ => (f θ - (f θ₀ + 2 * ε / 3)) * K θ
    have hg_int : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → IntervalIntegrable g volume a b := fun a b ha hab hb =>
      ((hf.sub continuousOn_const).mul hK_cont.continuousOn).mono (Set.Icc_subset_Icc ha hb) |>.intervalIntegrable_of_Icc hab
    have hg_split : ∫ θ in (-Real.pi)..Real.pi, g θ =
        (∫ θ in (-Real.pi)..(θ₁ - δ), g θ) + (∫ θ in (θ₁ - δ)..(θ₁ + δ), g θ) +
          (∫ θ in (θ₁ + δ)..Real.pi, g θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) (θ₁ - δ) le_rfl hlo_gt.le (by linarith))
            (hg_int (θ₁ - δ) Real.pi hlo_gt.le (by linarith) le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals (hg_int (θ₁ - δ) (θ₁ + δ) hlo_gt.le (by linarith) hhi_lt.le)
            (hg_int (θ₁ + δ) Real.pi (by linarith) hhi_lt.le le_rfl)]
      ring
    have hg_mid : ∫ θ in (θ₁ - δ)..(θ₁ + δ), g θ ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := θ₁ - δ) (b := θ₁ + δ)]
      refine intervalIntegral.integral_mono_on (by linarith) (hg_int _ _ hlo_gt.le (by linarith) hhi_lt.le)
        intervalIntegrable_const fun θ hθ =>
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmid_le θ hθ)) (sq_nonneg _)
    have hg_left : ∫ θ in (-Real.pi)..(θ₁ - δ), g θ ≤ ((θ₁ - δ) - (-Real.pi)) * (D_f * (s_min ^ 2)⁻¹) := by
      have hbd : ∀ θ ∈ Set.Icc (-Real.pi) (θ₁ - δ), g θ ≤ D_f * (s_min ^ 2)⁻¹ := fun θ hθ => by
        have hθ_full : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨hθ.1, hθ.2.trans (by linarith)⟩
        exact mul_le_mul (by linarith [hM_f ⟨θ, hθ_full, rfl⟩, le_max_left (M_f - (f θ₀ + 2 * ε / 3)) 0])
          (hK_bd θ hθ_full (Or.inl hθ.2)) (sq_nonneg _) hDf_nn
      exact (intervalIntegral.integral_mono_on hlo_gt.le (hg_int _ _ le_rfl hlo_gt.le (by linarith))
        intervalIntegrable_const hbd).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hg_right : ∫ θ in (θ₁ + δ)..Real.pi, g θ ≤ (Real.pi - (θ₁ + δ)) * (D_f * (s_min ^ 2)⁻¹) := by
      have hbd : ∀ θ ∈ Set.Icc (θ₁ + δ) Real.pi, g θ ≤ D_f * (s_min ^ 2)⁻¹ := fun θ hθ => by
        have hθ_full : θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨(by linarith : -Real.pi ≤ θ₁ + δ).trans hθ.1, hθ.2⟩
        exact mul_le_mul (by linarith [hM_f ⟨θ, hθ_full, rfl⟩, le_max_left (M_f - (f θ₀ + 2 * ε / 3)) 0])
          (hK_bd θ hθ_full (Or.inr hθ.1)) (sq_nonneg _) hDf_nn
      exact (intervalIntegral.integral_mono_on hhi_lt.le (hg_int _ _ (by linarith) hhi_lt.le le_rfl)
        intervalIntegrable_const hbd).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have htotal : ∫ θ in (-Real.pi)..Real.pi, g θ ≤ (2 * Real.pi) * (D_f * (s_min ^ 2)⁻¹) := by
      rw [hg_split]
      have hlen : ((θ₁ - δ) - (-Real.pi)) + (Real.pi - (θ₁ + δ)) ≤ 2 * Real.pi := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlen (mul_nonneg hDf_nn (inv_nonneg.mpr (sq_nonneg s_min)))
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hray_sub : (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re / (∑ j : Fin N, ‖v j‖ ^ 2) - (f θ₀ + 2 * ε / 3) ≤
        (D_f * (s_min ^ 2)⁻¹) / (N : ℝ) := by
      have hnum_le : (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re - (f θ₀ + 2 * ε / 3) * (N : ℝ) ≤
          D_f * (s_min ^ 2)⁻¹ := by
        rw [hdiff_int]
        have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
        calc (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ
            ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (D_f * (s_min ^ 2)⁻¹)) :=
              mul_le_mul_of_nonneg_left htotal (by positivity)
          _ = D_f * (s_min ^ 2)⁻¹ := by field_simp [hpi2.ne']
      calc (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re / (∑ j : Fin N, ‖v j‖ ^ 2) - (f θ₀ + 2 * ε / 3)
          = ((star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re - (f θ₀ + 2 * ε / 3) * (N : ℝ)) / (N : ℝ) := by
            rw [hv_sum]; field_simp [hN_pos.ne']
        _ ≤ (D_f * (s_min ^ 2)⁻¹) / (N : ℝ) := div_le_div_of_nonneg_right hnum_le hN_pos.le
    have htail_eps : (D_f * (s_min ^ 2)⁻¹) / (N : ℝ) ≤ ε / 3 := by
      have h1N : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) / ((N₀ : ℕ) + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)
      have hbd1 : (1 : ℝ) / ((N₀ : ℕ) + 1 : ℝ) < (ε / 3) / (D_f / s_min ^ 2 + 1) := hN₀
      have hD_lt : D_f * (s_min ^ 2)⁻¹ < D_f / s_min ^ 2 + 1 := by rw [div_eq_mul_inv]; linarith
      calc (D_f * (s_min ^ 2)⁻¹) / (N : ℝ) = (D_f * (s_min ^ 2)⁻¹) * (1 / (N : ℝ)) := by ring
        _ ≤ (D_f / s_min ^ 2 + 1) * (1 / ((N₀ : ℕ) + 1 : ℝ)) :=
            mul_le_mul hD_lt.le h1N (by positivity) (by positivity)
        _ ≤ (D_f / s_min ^ 2 + 1) * ((ε / 3) / (D_f / s_min ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hbd1.le (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : 0 < D_f / s_min ^ 2 + 1).ne']
    refine ⟨v, hv_ne, by linarith⟩
  refine ⟨@hdir, fun {f} hf => ?_⟩
  dsimp only
  set m := sInf (f '' Set.Icc (-Real.pi) Real.pi)
  have hcomp := isCompact_Icc.image_of_continuousOn hf
  have hbdd_lo : BddBelow (f '' Set.Icc (-Real.pi) Real.pi) := hcomp.bddBelow
  have hbdd_hi : BddAbove (f '' Set.Icc (-Real.pi) Real.pi) := hcomp.bddAbove
  have hm_le : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, m ≤ f θ := fun θ hθ => csInf_le hbdd_lo ⟨θ, hθ, rfl⟩
  have hM_ge : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ ≤ sSup (f '' Set.Icc (-Real.pi) Real.pi) :=
    fun θ hθ => le_csSup hbdd_hi ⟨θ, hθ, rfl⟩
  have hray_lo : ∀ N : ℕ, 1 ≤ N → m ≤ toeplitzRayleighInf f N := fun N hN => by
    unfold toeplitzRayleighInf
    let e : Fin N → ℂ := fun _ => 1
    have he_ne : e ≠ 0 := fun h0 => by have := congrFun h0 ⟨0, hN⟩; simp [e] at this
    refine le_csInf ⟨_, e, he_ne, rfl⟩ ?_
    rintro _ ⟨c, hc0, rfl⟩
    have hSpos : 0 < ∑ j : Fin N, ‖c j‖ ^ 2 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ j₀))
    exact (le_div_iff₀ hSpos).mpr (allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
      hf hm_le hM_ge N c).1
  refine ⟨hray_lo, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hne_im : (f '' Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨f 0, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
  obtain ⟨y', ⟨θ₀', hθ₀', rfl⟩, hy'_lt⟩ := exists_lt_of_csInf_lt hne_im (by linarith : m < m + ε / 2)
  obtain ⟨N₀, hN₀_1, hN₀⟩ := hdir hf θ₀' hθ₀' (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀_1 hN
  obtain ⟨v, hv_ne, hv_le⟩ := hN₀ N hN
  have hinf_le : toeplitzRayleighInf f N ≤
      (star v ⬝ᵥ (toeplitzMatrix f N).mulVec v).re / (∑ j : Fin N, ‖v j‖ ^ 2) := by
    have hb_lo : BddBelow { r : ℝ | ∃ c : Fin N → ℂ, c ≠ 0 ∧
        r = (star c ⬝ᵥ (toeplitzMatrix f N).mulVec c).re / (∑ j : Fin N, ‖c j‖ ^ 2) } := by
      refine ⟨m, ?_⟩
      rintro _ ⟨c, hc0, rfl⟩
      have hSpos : 0 < ∑ j : Fin N, ‖c j‖ ^ 2 := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ j₀))
      exact (le_div_iff₀ hSpos).mpr (allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
        hf hm_le hM_ge N c).1
    unfold toeplitzRayleighInf
    exact csInf_le hb_lo ⟨v, hv_ne, rfl⟩
  have hm_lo := hray_lo N hN1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **`GRH60a.5b` (Unified `RH-GUARD-30` / `RH-GUARD-31` / `RH-GUARD-36` Spectral Collapse Theorem):**
    1. **`RH-GUARD-30` (Finite-Rank Atomic Collapse):** Any `J`-atomic measure under uniformly coercive
       `G_N` (`c_G > 0`) and decaying residual `ε_N → 0` forces `λ_min → 0`;
    2. **`RH-GUARD-31` + Grenander–Szegő Zero-Floor Collapse:** Any continuous symbol `f` with `inf f = 0`
       forces `toeplitzRayleighInf f → 0` (matching `GRH52b`'s `O(M^{-5})` co-scaled conditioning);
    3. **`RH-GUARD-36` (Positive-Floor `invSobolevSymbol` vs. Diagonal `w_N → 0` Collapse):** Unscaled
       `toeplitzRayleighInf (invSobolevSymbol ρ s)` converges to `inf ≥ ((1+ρ)^2)⁻¹ ^ s > 0`, whereas
       diagonal-scaled `w_N • T_N` collapses `λ_min → 0` despite constant condition ratio `((1+ρ)/(1-ρ))^{2s}`. -/
theorem unified_rhGuard30_31_36_spectral_collapse :
    (∀ (J : ℕ) (γ : ℕ → Fin J → ℝ) (w : ℕ → Fin J → ℝ)
      (Q_N G_N : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ) (eps_N lambda_min : ℕ → ℝ) (c_G : ℝ),
      0 < c_G → (∀ N : ℕ, J < N → 0 ≤ eps_N N) → Tendsto eps_N atTop (nhds 0) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        (star c ⬝ᵥ (Q_N N).mulVec c).re ≤
          (∑ j : Fin J, w N j * ‖atomicFreqEvalMap N J (γ N) c j‖ ^ 2) +
            eps_N N * (∑ k : Fin N, ‖c k‖ ^ 2)) →
      (∀ N : ℕ, J < N → ∀ c : Fin N → ℂ,
        c_G * (∑ k : Fin N, ‖c k‖ ^ 2) ≤ (star c ⬝ᵥ (G_N N).mulVec c).re) →
      (∀ N : ℕ, J < N → 0 ≤ lambda_min N ∧
        ∀ c : Fin N → ℂ, 0 < (star c ⬝ᵥ (G_N N).mulVec c).re →
          lambda_min N ≤ (star c ⬝ᵥ (Q_N N).mulVec c).re / (star c ⬝ᵥ (G_N N).mulVec c).re) →
      Tendsto lambda_min atTop (nhds 0)) ∧
    (∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-Real.pi) Real.pi) →
      sInf (f '' Set.Icc (-Real.pi) Real.pi) = 0 →
      Tendsto (toeplitzRayleighInf f) atTop (𝓝 0)) ∧
    (∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ (s : ℕ),
      0 < ((1 + ρ) ^ 2)⁻¹ ^ s ∧
      Tendsto (toeplitzRayleighInf (invSobolevSymbol ρ s)) atTop
        (𝓝 (sInf (invSobolevSymbol ρ s '' Set.Icc (-Real.pi) Real.pi))) ∧
      ((1 + ρ) ^ 2)⁻¹ ^ s ≤ sInf (invSobolevSymbol ρ s '' Set.Icc (-Real.pi) Real.pi)) ∧
    (∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ (s : ℕ) (w_N : ℕ → ℝ),
      (∀ N : ℕ, 0 < w_N N) → Tendsto w_N atTop (𝓝 0) →
      ∀ N : ℕ, 1 ≤ N →
        let D_diag := (w_N N : ℂ) • toeplitzMatrix (invSobolevSymbol ρ s) N
        ∀ c : Fin N → ℂ,
          w_N N * ((1 + ρ) ^ 2)⁻¹ ^ s * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ D_diag.mulVec c).re ∧
          (star c ⬝ᵥ D_diag.mulVec c).re ≤ w_N N * ((1 - ρ) ^ 2)⁻¹ ^ s * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
          Tendsto (fun M => w_N M * ((1 - ρ) ^ 2)⁻¹ ^ s) atTop (𝓝 0)) := by
  refine ⟨rh_guard30_atomicMeasure_toeplitz_whitened_decay.2.2,
    fun {f} hf h0 => h0 ▸ (grenanderSzego_asymptotic_limit_and_dirichlet_test.2 hf).2,
    fun {ρ} _ hρ1 s => ?_, fun {ρ} hρ0 hρ1 s w_N hw_pos hw_tend N _ c => ?_⟩
  · have hpos : 0 < ((1 + ρ) ^ 2)⁻¹ ^ s := by positivity
    have hcont : ContinuousOn (invSobolevSymbol ρ s) (Set.Icc (-Real.pi) Real.pi) :=
      (Continuous.pow (Continuous.inv₀ (by fun_prop) fun θ => by
        have hcos := Real.cos_le_one θ
        have h1 : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by nlinarith
        exact (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hρ1)) h1).ne') s).continuousOn
    have hle : ((1 + ρ) ^ 2)⁻¹ ^ s ≤ sInf (invSobolevSymbol ρ s '' Set.Icc (-Real.pi) Real.pi) := by
      refine le_csInf ⟨invSobolevSymbol ρ s 0, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩ ?_
      rintro _ ⟨θ, _, rfl⟩
      have hcos_lo := Real.neg_one_le_cos θ
      have hcos_hi := Real.cos_le_one θ
      have hhi : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≤ (1 + ρ) ^ 2 := by nlinarith
      have hlo : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by nlinarith
      have hlo_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (lt_of_lt_of_le hlo_pos hlo) hhi) s
    exact ⟨hpos, (grenanderSzego_asymptotic_limit_and_dirichlet_test.2 hcont).2, hle⟩
  · have hb := boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone.2.1
      hρ0 hρ1 (hw_pos N) s N c
    refine ⟨by nlinarith [hb.1], by nlinarith [hb.2.1], ?_⟩
    simpa only [zero_mul] using hw_tend.mul_const (((1 - ρ) ^ 2)⁻¹ ^ s)

end

#print axioms grenanderSzego_asymptotic_limit_and_dirichlet_test
#print axioms unified_rhGuard30_31_36_spectral_collapse

end ExactFlickerTheorem.RiemannHypothesis.Research.GrenanderSzegoAsymptoticLimitEngine
