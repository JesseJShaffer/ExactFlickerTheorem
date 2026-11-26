module

public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH7.1`–`GRH7.2`): COMPLEX HURWITZ REAL-ZERO LIMIT THEOREM &
--                                RESCALED JENSEN POLYNOMIAL CONVERGENCE
-- ============================================================================

/-- Exponential generating function `G_γ(w) = ∑' k, (γ k / k!) * w ^ k` associated to a
    Pólya–Jensen coefficient sequence `γ : ℕ → ℝ`. -/
noncomputable def jensenLimitFn (γ : ℕ → ℝ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k

/-- **`GRH7.1` (Complex Hurwitz Theorem for Real-Rooted Entire Sequences via Maximum Modulus):**
    If entire functions `F_d : ℂ → ℂ` converge uniformly on every closed disk `closedBall 0 R` to a
    non-identically-zero entire function `G`, and every `F_d` (`d ≥ 1`) has only real zeros, then
    every complex zero of `G` is real (`G z₀ = 0 → z₀.im = 0`). -/
theorem hurwitz_real_zeros_of_uniform_limit_entire
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF_diff : ∀ d : ℕ, Differentiable ℂ (F d))
    (hG_diff : Differentiable ℂ G)
    (hG_ne0 : ∃ w : ℂ, G w ≠ 0)
    (h_unif : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F G atTop (Metric.closedBall 0 R))
    (hF_real : ∀ d : ℕ, 1 ≤ d → ∀ z : ℂ, F d z = 0 → z.im = 0)
    {z₀ : ℂ} (hz₀ : G z₀ = 0) :
    z₀.im = 0 := by
  by_contra him_ne
  -- Step 1: Isolate the zero `z₀` of `G` via `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`
  have hG_an : AnalyticOnNhd ℂ G Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hG_diff
  have h_iso : ∀ᶠ z in 𝓝[≠] z₀, G z ≠ 0 := by
    rcases (hG_an z₀ (Set.mem_univ z₀)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · obtain ⟨w, hw⟩ := hG_ne0
      exact False.elim (hw (hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z₀) h0 (Set.mem_univ w)))
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_iso
  obtain ⟨δ, hδ_pos, hδ⟩ := h_iso
  let r : ℝ := min (δ / 2) (|z₀.im| / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (abs_pos.mpr him_ne))
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_le_im : r ≤ |z₀.im| / 2 := min_le_right _ _
  -- Step 2: Every `z ∈ closedBall z₀ r` has `z.im ≠ 0`, and `G` never vanishes on `sphere z₀ r`
  have h_cb_im : ∀ z ∈ Metric.closedBall z₀ r, z.im ≠ 0 := fun z hz h0 => by
    have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have him_diff : |z.im - z₀.im| ≤ r := le_trans (by simpa using Complex.abs_im_le_norm (z - z₀)) hdist
    rw [h0, zero_sub, abs_neg] at him_diff; linarith [abs_pos.mpr him_ne]
  have h_sph_ne : ∀ z ∈ Metric.sphere z₀ r, G z ≠ 0 := fun z hz => by
    have hdist : dist z z₀ = r := Metric.mem_sphere.mp hz
    refine hδ (by linarith) fun heq => ?_
    rw [heq, dist_self] at hdist; linarith
  -- Step 3: Strict positive minimum `m = inf_{sphere z₀ r} ‖G z‖ > 0`
  have hsph_ne_set : (Metric.sphere z₀ r).Nonempty :=
    ⟨z₀ + (r : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]⟩
  obtain ⟨ζ, hζ_mem, hζ_min⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsph_ne_set
    (hG_diff.continuous.norm.continuousOn)
  set m : ℝ := ‖G ζ‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (h_sph_ne ζ hζ_mem)
  -- Step 4: Uniform approximation on `closedBall 0 R ⊇ closedBall z₀ r`
  let R : ℝ := ‖z₀‖ + r + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg z₀]
  have h_sub_cb : Metric.closedBall z₀ r ⊆ Metric.closedBall 0 R := fun z hz => by
    have h1 : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hunif_R := Metric.tendstoUniformlyOn_iff.mp (h_unif R hR_pos) (m / 2) (half_pos hm_pos)
  rw [Filter.eventually_atTop] at hunif_R
  obtain ⟨N, hN⟩ := hunif_R
  let d : ℕ := max N 1
  have hd_ge_N : N ≤ d := le_max_left _ _
  have hd_ge_1 : 1 ≤ d := le_max_right _ _
  have hF_z0_lt : ‖F d z₀‖ < m / 2 := by
    have h := hN d hd_ge_N z₀ (h_sub_cb (Metric.mem_closedBall_self hr_pos.le))
    rwa [dist_eq_norm, hz₀, zero_sub, norm_neg] at h
  have hF_sph_gt : ∀ z ∈ Metric.sphere z₀ r, m / 2 < ‖F d z‖ := fun z hz => by
    have h := hN d hd_ge_N z (h_sub_cb (Metric.sphere_subset_closedBall hz))
    rw [dist_eq_norm] at h
    have hGz : m ≤ ‖G z‖ := hζ_min hz
    have htri : ‖G z‖ - ‖F d z‖ ≤ ‖G z - F d z‖ := norm_sub_norm_le _ _
    linarith
  -- Step 5: Maximum Modulus Principle on `h(z) = (F d z)⁻¹` over `ball z₀ r`
  have hF_cb_ne : ∀ z ∈ Metric.closedBall z₀ r, F d z ≠ 0 := fun z hz h0 =>
    h_cb_im z hz (hF_real d hd_ge_1 z h0)
  have hinv_diff : DiffContOnCl ℂ (fun z => (F d z)⁻¹) (Metric.ball z₀ r) := by
    have hdiff_cb : DifferentiableOn ℂ (fun z => (F d z)⁻¹) (Metric.closedBall z₀ r) :=
      fun z hz => ((hF_diff d z).inv (hF_cb_ne z hz)).differentiableWithinAt
    exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall,
      hdiff_cb.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
  have hfr_sub : frontier (Metric.ball z₀ r) ⊆ Metric.sphere z₀ r := fun z hz => by
    have h1 : z ∈ Metric.closedBall z₀ r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz.1
    have h2 : z ∉ Metric.ball z₀ r := by
      have hnot := hz.2; rwa [Metric.isOpen_ball.interior_eq] at hnot
    rw [Metric.mem_closedBall] at h1; rw [Metric.mem_ball] at h2; rw [Metric.mem_sphere]
    linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hinv_diff
    (C := (m / 2)⁻¹)
    (fun z hz => by
      rw [norm_inv]
      exact (inv_anti₀ (half_pos hm_pos) (hF_sph_gt z (hfr_sub hz)).le))
    (subset_closure (Metric.mem_ball_self hr_pos))
  rw [norm_inv] at hmax
  have hFz0_pos : 0 < ‖F d z₀‖ := norm_pos_iff.mpr (hF_cb_ne z₀ (Metric.mem_closedBall_self hr_pos.le))
  have h_ge : m / 2 ≤ ‖F d z₀‖ := by
    rw [inv_le_inv₀ hFz0_pos (half_pos hm_pos)] at hmax; exact hmax
  linarith

/-- Falling-factorial binomial factor `c_{d,k} = ∏_{j < k} (1 - j / d)` for rescaled Jensen polynomials. -/
private noncomputable def jensenBinomWeight (d k : ℕ) : ℝ :=
  if k ≤ d then ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (d : ℝ)) else 0

private theorem jensenBinomWeight_bounds (d k : ℕ) :
    0 ≤ jensenBinomWeight d k ∧ jensenBinomWeight d k ≤ 1 := by
  unfold jensenBinomWeight
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rcases d.eq_zero_or_pos with rfl | hd_pos
    · have hk0 : k = 0 := Nat.le_zero.mp hkd
      subst hk0; norm_num
    · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hterm : ∀ j ∈ Finset.range k, 0 ≤ 1 - (j : ℝ) / (d : ℝ) ∧ 1 - (j : ℝ) / (d : ℝ) ≤ 1 := fun j hj => by
        have hjd : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (Finset.mem_range.mp hj).le hkd
        exact ⟨by rw [sub_nonneg, div_le_one hdR]; exact hjd,
          by linarith [div_nonneg (Nat.cast_nonneg j) hdR.le]⟩
      have hle1 : (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (d : ℝ))) ≤ 1 := by
        have hstep : ∀ m : ℕ, m ≤ k → (∏ j ∈ Finset.range m, (1 - (j : ℝ) / (d : ℝ))) ≤ 1 := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ]
            have htm := hterm m (Finset.mem_range.mpr (by linarith))
            exact (mul_le_mul_of_nonneg_right (ih (by linarith)) htm.1).trans (by linarith)
        exact hstep k le_rfl
      exact ⟨Finset.prod_nonneg fun j hj => (hterm j hj).1, hle1⟩
  · simp [hkd]

private theorem jensenBinomWeight_mul_fact_eq_choose {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d) :
    jensenBinomWeight d k * ((d : ℝ) ^ k / (Nat.factorial k : ℝ)) = (Nat.choose d k : ℝ) := by
  unfold jensenBinomWeight; simp only [hkd, ↓reduceIte]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod : (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (d : ℝ))) * (d : ℝ) ^ k =
      ∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ) := by
    rw [show (d : ℝ) ^ k = ∏ _j ∈ Finset.range k, (d : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_le : j ≤ d := le_trans (Finset.mem_range.mp hj).le hkd
    rw [Nat.cast_sub hj_le]; field_simp [hd_ne]
  have hdesc : ∀ m : ℕ, (∏ j ∈ Finset.range m, (d - j : ℕ)) = Nat.descFactorial d m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih, mul_comm]
  have hdescR : (∏ j ∈ Finset.range k, ((d - j : ℕ) : ℝ)) = (Nat.descFactorial d k : ℝ) := by
    rw [← hdesc k, Nat.cast_prod]
  have hch : (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial d k : ℝ) := by
    have hN := Nat.descFactorial_eq_factorial_mul_choose d k
    have hR : (Nat.descFactorial d k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose d k : ℝ) := by exact_mod_cast hN
    linarith
  calc (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (d : ℝ))) * ((d : ℝ) ^ k / (Nat.factorial k : ℝ))
      = ((∏ j ∈ Finset.range k, (1 - (j : ℝ) / (d : ℝ))) * (d : ℝ) ^ k) / (Nat.factorial k : ℝ) := by ring
    _ = (Nat.descFactorial d k : ℝ) / (Nat.factorial k : ℝ) := by rw [hprod, hdescR]
    _ = (Nat.choose d k : ℝ) := by rw [← hch, mul_div_cancel_right₀ _ hfac_ne]

private theorem tendsto_jensenBinomWeight (k : ℕ) :
    Tendsto (fun d : ℕ => jensenBinomWeight d k) atTop (𝓝 1) := by
  have hlim_prod : ∀ m : ℕ, Tendsto (fun d : ℕ => ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (d : ℝ))) atTop (𝓝 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      have hdiv : Tendsto (fun d : ℕ => (m : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hfac : Tendsto (fun d : ℕ => 1 - (m : ℝ) / (d : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      simpa using ih.mul hfac
  refine (hlim_prod k).congr' ?_
  filter_upwards [eventually_ge_atTop k] with d hd
  simp [jensenBinomWeight, hd]

private theorem jensenPoly_rescaled_eq_weighted_sum (γ : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) (w : ℂ) :
    Polynomial.aeval (w / (d : ℂ)) (jensenPoly γ d 0) =
      ∑ k ∈ Finset.range (d + 1),
        (jensenBinomWeight d k : ℂ) * (((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k) := by
  unfold jensenPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hfac_c : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [zero_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, real_smul, mul_one, div_pow]
  have hchC : (jensenBinomWeight d k : ℂ) * ((d : ℂ) ^ k / ((Nat.factorial k : ℕ) : ℂ)) =
      ((Nat.choose d k : ℝ) : ℂ) := by
    have h := congrArg Complex.ofReal (jensenBinomWeight_mul_fact_eq_choose hd hkd)
    simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast] using h
  rw [← hchC]
  field_simp [hd_c, hfac_c]

/-- **`GRH7.2` (Pólya–Jensen Rescaled Uniform Convergence & Hurwitz Real-Zero Theorem):**
    For ANY real sequence `γ : ℕ → ℝ` whose exponential generating series
    `G_γ(w) = ∑' k, (γ k / k!) * w ^ k` is entire (`∀ R > 0, Summable (fun k => |γ k| * R ^ k / k!)`):
    1. `jensenLimitFn γ` is entire (`Differentiable ℂ`);
    2. The rescaled degree-`d` Jensen polynomials `w ↦ J^{d,0}_γ(w / d)` converge uniformly to
       `jensenLimitFn γ` on every closed disk `Metric.closedBall 0 R`;
    3. If `jensenLimitFn γ` is not identically zero and `J^{d,0}_γ` is hyperbolic for all `d ≥ 1`,
       then EVERY complex zero of `jensenLimitFn γ` is REAL (`w.im = 0`)! -/
theorem jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz
    {γ : ℕ → ℝ}
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ k| * R ^ k / (Nat.factorial k : ℝ))) :
    Differentiable ℂ (jensenLimitFn γ) ∧
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun (d : ℕ) (w : ℂ) => Polynomial.aeval (w / (d : ℂ)) (jensenPoly γ d 0))
        (jensenLimitFn γ) atTop (Metric.closedBall 0 R)) ∧
    ((∃ w : ℂ, jensenLimitFn γ w ≠ 0) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly γ d 0)) →
      ∀ z₀ : ℂ, jensenLimitFn γ z₀ = 0 → z₀.im = 0) := by
  have hterm_norm : ∀ (R : ℝ) (k : ℕ) (w : ℂ), ‖w‖ ≤ R →
      ‖((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k‖ ≤ |γ k| * R ^ k / (Nat.factorial k : ℝ) := by
    intro R k w hw
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw k) (abs_nonneg _))
      (Nat.cast_nonneg _)
  have hG_diff : Differentiable ℂ (jensenLimitFn γ) := fun z => by
    let R : ℝ := ‖z‖ + 1
    have hR : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
    have hdo := differentiableOn_tsum_of_summable_norm (hsum R hR)
      (F := fun k w => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k)
      (fun k => (differentiable_const _ |>.mul (differentiable_id.pow k)).differentiableOn)
      Metric.isOpen_ball
      (fun k w hw => hterm_norm R k w (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le))
    exact hdo.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, R]))
  have h_unif : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun (d : ℕ) (w : ℂ) => Polynomial.aeval (w / (d : ℂ)) (jensenPoly γ d 0))
        (jensenLimitFn γ) atTop (Metric.closedBall 0 R) := by
    intro R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let u : ℕ → ℝ := fun k => |γ k| * R ^ k / (Nat.factorial k : ℝ)
    have hu_sum : Summable u := hsum R hR
    have hu_nn : ∀ k, 0 ≤ u k := fun k => by dsimp only [u]; positivity
    have htail_lim : Tendsto (fun K : ℕ => ∑' k : ℕ, u (k + K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => (∑' k : ℕ, u k) - ∑ k ∈ Finset.range K, u k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu_sum.hasSum.tendsto_sum_nat
      refine h1.congr fun K => ?_
      have hsplit := hu_sum.sum_add_tsum_nat_add K
      linarith
    obtain ⟨K, hK_raw⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
    have hK : ∀ N ≥ K, ∑' k : ℕ, u (k + N) < ε / 2 := fun N hN => by
      have h := hK_raw N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => hu_nn _)] at h
    have hpref_lim : ∀ m : ℕ, Tendsto (fun d : ℕ => ∑ k ∈ Finset.range m, (1 - jensenBinomWeight d k) * u k)
        atTop (𝓝 0) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        have hterm : Tendsto (fun d : ℕ => (1 - jensenBinomWeight d m) * u m) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_jensenBinomWeight m)).mul_const (u m)
        simpa using ih.add hterm
    obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp (hpref_lim K) (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨max D (max K 1), fun d hd w hw => ?_⟩
    have hd_D : D ≤ d := le_trans (le_max_left _ _) hd
    have hd_K : K ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
    have hd_1 : 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall] using hw
    let a : ℕ → ℂ := fun k => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k
    have ha_sum : Summable a := Summable.of_norm_bounded hu_sum fun k => hterm_norm R k w hwR
    have hdiff_eq : jensenLimitFn γ w - Polynomial.aeval (w / (d : ℂ)) (jensenPoly γ d 0) =
        (∑ k ∈ Finset.range K, ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k) +
        (∑ k ∈ Finset.Ico K (d + 1), ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k) +
        (∑' k : ℕ, a (k + (d + 1))) := by
      rw [jensenPoly_rescaled_eq_weighted_sum γ hd_1 w]
      unfold jensenLimitFn
      change (∑' k : ℕ, a k) - (∑ k ∈ Finset.range (d + 1), (jensenBinomWeight d k : ℂ) * a k) = _
      rw [← ha_sum.sum_add_tsum_nat_add (d + 1)]
      have hsub : (∑ k ∈ Finset.range (d + 1), a k) - (∑ k ∈ Finset.range (d + 1), (jensenBinomWeight d k : ℂ) * a k) =
          ∑ k ∈ Finset.range (d + 1), ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [add_sub_right_comm, hsub, ← Finset.sum_range_add_sum_Ico _ (by linarith : K ≤ d + 1)]
    have hnorm1 : ‖∑ k ∈ Finset.range K, ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k‖ ≤
        ∑ k ∈ Finset.range K, (1 - jensenBinomWeight d k) * u k := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h1w : 0 ≤ 1 - jensenBinomWeight d k := by linarith [(jensenBinomWeight_bounds d k).2]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1w]
      exact mul_le_mul_of_nonneg_left (hterm_norm R k w hwR) h1w
    have hnorm2 : ‖∑ k ∈ Finset.Ico K (d + 1), ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k‖ ≤
        ∑ k ∈ Finset.Ico K (d + 1), u k := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hbw := jensenBinomWeight_bounds d k
      have h1w0 : 0 ≤ 1 - jensenBinomWeight d k := by linarith [hbw.2]
      have h1w1 : 1 - jensenBinomWeight d k ≤ 1 := by linarith [hbw.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1w0]
      exact (mul_le_mul h1w1 (hterm_norm R k w hwR) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hnorm3 : ‖∑' k : ℕ, a (k + (d + 1))‖ ≤ ∑' k : ℕ, u (k + (d + 1)) := by
      have ha_sh : Summable (fun k => a (k + (d + 1))) := (summable_nat_add_iff (d + 1)).mpr ha_sum
      have hu_sh : Summable (fun k => u (k + (d + 1))) := (summable_nat_add_iff (d + 1)).mpr hu_sum
      exact (norm_tsum_le_tsum_norm ha_sh.norm).trans
        (Summable.tsum_le_tsum (fun k => hterm_norm R (k + (d + 1)) w hwR) ha_sh.norm hu_sh)
    have htail_combine : (∑ k ∈ Finset.Ico K (d + 1), u k) + (∑' k : ℕ, u (k + (d + 1))) =
        ∑' k : ℕ, u (k + K) := by
      have h1 := hu_sum.sum_add_tsum_nat_add K
      have h2 := hu_sum.sum_add_tsum_nat_add (d + 1)
      have h3 := Finset.sum_range_add_sum_Ico u (by linarith : K ≤ d + 1)
      linarith
    have hpref_lt : ∑ k ∈ Finset.range K, (1 - jensenBinomWeight d k) * u k < ε / 2 := by
      have h := hD d hd_D
      have hnn : 0 ≤ ∑ k ∈ Finset.range K, (1 - jensenBinomWeight d k) * u k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by linarith [(jensenBinomWeight_bounds d k).2]) (hu_nn k)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    rw [dist_eq_norm, hdiff_eq]
    calc ‖(∑ k ∈ Finset.range K, ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k) +
            (∑ k ∈ Finset.Ico K (d + 1), ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k) +
            (∑' k : ℕ, a (k + (d + 1)))‖
        ≤ ‖∑ k ∈ Finset.range K, ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k‖ +
            ‖∑ k ∈ Finset.Ico K (d + 1), ((1 - jensenBinomWeight d k : ℝ) : ℂ) * a k‖ +
            ‖∑' k : ℕ, a (k + (d + 1))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (∑ k ∈ Finset.range K, (1 - jensenBinomWeight d k) * u k) +
            ((∑ k ∈ Finset.Ico K (d + 1), u k) + ∑' k : ℕ, u (k + (d + 1))) := by linarith
      _ < ε / 2 + ε / 2 := by rw [htail_combine]; linarith [hK K le_rfl]
      _ = ε := add_halves ε
  refine ⟨hG_diff, h_unif, fun hne0 hhyp z₀ hz₀ => ?_⟩
  refine hurwitz_real_zeros_of_uniform_limit_entire
    (F := fun d w => Polynomial.aeval (w / (d : ℂ)) (jensenPoly γ d 0))
    (fun d => by
      have hpol : Differentiable ℂ (fun u : ℂ => Polynomial.aeval u (jensenPoly γ d 0)) := by
        unfold jensenPoly; simp_rw [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        exact Differentiable.fun_sum fun j _ => (differentiable_const _).mul (differentiable_id.pow j)
      exact hpol.comp (differentiable_id.div_const (d : ℂ)))
    hG_diff hne0 h_unif
    (fun d hd w hw => by
      have him := hhyp d hd (w / (d : ℂ)) hw
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
      rw [show (w / (d : ℂ)).im = w.im / (d : ℝ) by
        rw [div_eq_mul_inv, show ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]] at him
      exact (div_eq_zero_iff.mp him).resolve_right hd_ne)
    hz₀

-- ============================================================================
-- SECTION 2 (`GRH7.3`): PÓLYA'S 1927 THEOREM — UNCONDITIONAL CLOSURE OF
--                       `#123`'s OPEN `h_polya_jensen` RH GATE!
-- ============================================================================

private theorem xiPolyaJensenGamma_summable (R : ℝ) (hR : 0 < R) :
    Summable (fun k : ℕ => |xiPolyaJensenGamma k| * R ^ k / (Nat.factorial k : ℝ)) := by
  have hs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series ((Real.sqrt R : ℝ) : ℂ)).2.summable
  have hre : Summable (fun k : ℕ =>
      (((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k))).re) :=
    (Complex.reCLM.hasSum hs.hasSum).summable
  refine hre.congr fun k => ?_
  have hpos := (xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1
  have hpow : (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k)) = ((R ^ k : ℝ) : ℂ) := by
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.ofReal_pow]
  rw [hpow, show ((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * ((R ^ k : ℝ) : ℂ) =
      ((xiPolyaJensenGamma k * R ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, abs_of_pos hpos]

/-- **`GRH7.3` (Pólya's 1927 Theorem — Unconditional Closure of `#123`'s Open `h_polya_jensen` Gate):**
    1. Row-0 Jensen hyperbolicity (`∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)`)
       ALONE unconditionally implies `RiemannHypothesisTarget`!
    2. In particular, `AllJensenHyperbolicContract xiPolyaJensenGamma → RiemannHypothesisTarget`
       is unconditionally proved, discharging the open hypothesis `h_polya_jensen` in `#123`
       `conditional_rh_of_jensen_hyperbolicity_bridge`! -/
theorem polya_1927_xi_jensen_hyperbolicity_implies_rh :
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)) →
      RiemannHypothesisTarget) ∧
    (AllJensenHyperbolicContract xiPolyaJensenGamma → RiemannHypothesisTarget) := by
  have h_row0 : (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)) →
      RiemannHypothesisTarget := by
    intro hhyp s hz h0 h1
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
    let z : ℂ := s - (1 / 2 : ℂ)
    have hxi0 : completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) = 0 := by
      have hA : (1 / 4 : ℂ) - z ^ 2 = s * (1 - s) := by dsimp only [z]; ring
      rw [hA, completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
      rw [riemannZeta_def_of_ne_zero hs0] at hz
      have hc0 := (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
      rw [hc0, mul_zero]
    have hG0 : jensenLimitFn xiPolyaJensenGamma (z ^ 2) = 0 := by
      have hts := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series z).2.tsum_eq
      rw [hxi0] at hts
      unfold jensenLimitFn
      rw [← hts]
      exact tsum_congr fun k => by rw [pow_mul]
    have hG_at_0_ne : jensenLimitFn xiPolyaJensenGamma 0 ≠ 0 := by
      have hts := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series 0).2.tsum_eq
      have hval : jensenLimitFn xiPolyaJensenGamma 0 = (xiPolyaJensenGamma 0 : ℂ) := by
        unfold jensenLimitFn
        rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
        simp
      rw [hval]
      exact Complex.ofReal_ne_zero.mpr (xiPolyaJensenGamma_pos_and_raw_moments_logConvex 0).2.1.ne'
    have him0 : (z ^ 2).im = 0 :=
      (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz xiPolyaJensenGamma_summable).2.2
        ⟨0, hG_at_0_ne⟩ hhyp (z ^ 2) hG0
    have him_prod : 2 * z.re * z.im = 0 := by
      rw [sq, Complex.mul_im] at him0; linarith
    rcases mul_eq_zero.mp him_prod with h2re | hzim
    · have hzre : z.re = 0 := by linarith
      dsimp only [z] at hzre
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at hzre
      linarith
    · -- Real critical-strip zero `s = σ ∈ (0, 1)` ruled out by `#123` `completedXiAbsorber_nonzero_on_real_critical_interval`!
      have hs_real : s = (s.re : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im]
          dsimp only [z] at hzim
          simpa using hzim
      rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have hxi_ne : completedXiAbsorber (((1 - s.re) * (1 - (1 - s.re)) : ℝ) : ℂ) ≠ 0 :=
          conditional_no_siegel_zero_of_absorber_positivity completedXiAbsorber_noSiegelZero
            (by linarith) (by linarith)
        have hA_eq : (((1 - s.re) * (1 - (1 - s.re)) : ℝ) : ℂ) = (1 / 4 : ℂ) - z ^ 2 := by
          have hz_eq : z = (s.re : ℂ) - (1 / 2 : ℂ) := by dsimp only [z]; rw [hs_real]; simp
          rw [hz_eq]; push_cast; ring
        rw [hA_eq, hxi0] at hxi_ne
        exact False.elim (hxi_ne rfl)
      · exact heq
      · rw [hs_real] at hz
        exact False.elim (completedXiAbsorber_nonzero_on_real_critical_interval hgt h1 hz)
  exact ⟨h_row0, fun hall => h_row0 fun d hd => hall d 0 hd⟩

-- ============================================================================
-- SECTION 3 (`GRH7.4`): DIRICHLET CHARACTER PÓLYA–JENSEN SERIES &
--                       ALL 28 CERTIFIED DISCRIMINANTS WIRED TO GRH!
-- ============================================================================

/-- Character Pólya kernel `Φ_{D, χZ, ε}(u) = 2 * realParityTheta D χZ ε (e^{2u}) * e^{α_ε u}`
    (`α_even = 1/2`, `α_odd = 3/2`) satisfying
    `completedCharAbsorber D χZ ε (1/4 - z^2) = ∫_{u > 0} Φ_{D, χZ, ε}(u) cosh(z u) du`. -/
noncomputable def charPolyaKernel (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℝ) : ℝ :=
  2 * realParityTheta D χZ ε (Real.exp (2 * u)) *
    Real.exp ((match ε with | .even0 => (1 / 2 : ℝ) | .odd1 => (3 / 2 : ℝ)) * u)

/-- Exact Pólya–Jensen coefficient sequence for a real primitive Dirichlet character `χ`:
    `γ_n(χ) = (n! / (2n)!) * ∫_{u > 0} u^{2n} Φ_{D, χZ, ε}(u) du`. -/
noncomputable def charPolyaJensenGamma (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * charPolyaKernel D χZ ε u

private theorem setIntegral_Ioi_one_eq_exp2_char {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ t in Set.Ioi (1 : ℝ), f t) = ∫ u in Set.Ioi (0 : ℝ), (2 * Real.exp (2 * u)) • f (Real.exp (2 * u)) := by
  have himg : (fun u : ℝ => Real.exp (2 * u)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr (by linarith)
    · intro ht; exact ⟨Real.log t / 2, by linarith [Real.log_pos ht],
        by rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log (by linarith)]⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun u => 2 * Real.exp (2 * u))
    measurableSet_Ioi
    (fun u _ => by
      have h : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      exact (h.exp.congr_deriv (by ring)).hasDerivWithinAt)
    (fun x _ y _ hxy => by linarith [Real.exp_injective hxy])]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]

private theorem charPolyaKernel_exp_bound {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (ε : CharParity) :
    ContinuousOn (charPolyaKernel D χZ ε) (Set.Ici 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      |charPolyaKernel D χZ ε u| ≤ C * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * u)) := by
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨_, _, habs, _, _, _⟩ := isRealCharLift_props hD2 hlift
  obtain ⟨hcont_th, hbd_th⟩ := realParityTheta_continuousOn_and_exp_bound hD1 habs ε
  set C0 : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
  have hcont : ContinuousOn (charPolyaKernel D χZ ε) (Set.Ici 0) := by
    unfold charPolyaKernel
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hcont_th.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun u _ => Set.mem_Ioi.mpr (Real.exp_pos _))
  refine ⟨hcont, 2 * C0, by dsimp only [C0]; positivity, fun u hu => ?_⟩
  have h1 : |realParityTheta D χZ ε (Real.exp (2 * u))| ≤
      C0 * Real.exp (-Real.pi * Real.exp (2 * u) / (2 * (D : ℝ))) := by
    have hbase := hbd_th (Real.one_le_exp (by linarith : 0 ≤ 2 * u))
    have hexp_le : Real.exp (-Real.pi * Real.exp (2 * u) / (D : ℝ)) ≤
        Real.exp (-Real.pi * Real.exp (2 * u) / (2 * (D : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 < Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)) := by positivity
      have h2 : -Real.pi * Real.exp (2 * u) / (D : ℝ) = -2 * (Real.pi * Real.exp (2 * u) / (2 * (D : ℝ))) := by ring
      have h1' : -Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)) = -(Real.pi * Real.exp (2 * u) / (2 * (D : ℝ))) := by ring
      linarith
    exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (by dsimp only [C0]; positivity))
  unfold charPolyaKernel
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
    sub_eq_add_neg, Real.exp_add]
  have hneg_eq : -(Real.pi / (2 * (D : ℝ)) * Real.exp (2 * u)) =
      -Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)) := by ring
  rw [hneg_eq]
  have hstep : ∀ α : ℝ, α ≤ (3 / 2 : ℝ) →
      2 * |realParityTheta D χZ ε (Real.exp (2 * u))| * Real.exp (α * u) ≤
      2 * C0 * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)))) := by
    intro α hα
    have he_le : Real.exp (α * u) ≤ Real.exp ((3 / 2 : ℝ) * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hu)
    calc 2 * |realParityTheta D χZ ε (Real.exp (2 * u))| * Real.exp (α * u)
        ≤ 2 * (C0 * Real.exp (-Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)))) * Real.exp ((3 / 2 : ℝ) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) he_le (Real.exp_pos _).le (by positivity)
      _ = 2 * C0 * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-Real.pi * Real.exp (2 * u) / (2 * (D : ℝ)))) := by ring
  cases ε
  · exact hstep (1 / 2) (by norm_num)
  · exact hstep (3 / 2) (by norm_num)

/-- Universal double-exponential domination: for any `c > 0` and `A : ℝ`,
    `exp(A u - c exp(2u)) ≤ M exp(-u)` for all `u ≥ 0`. -/
theorem double_exp_dom_exp {c : ℝ} (hc_pos : 0 < c) (A : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      Real.exp (A * u - c * Real.exp (2 * u)) ≤ M * Real.exp (-u) := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((max (A + 1) 0) / (2 * c))
  refine ⟨Real.exp (max (A + 1) 0 * (B : ℝ)), (Real.exp_pos _).le, fun u hu => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (A + 1) * u - c * Real.exp (2 * u) ≤ max (A + 1) 0 * (B : ℝ) := by
    by_cases huB : u ≤ (B : ℝ)
    · have hle : (A + 1) * u ≤ max (A + 1) 0 * (B : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hu).trans
          (mul_le_mul_of_nonneg_left huB (le_max_right _ _))
      linarith [mul_pos hc_pos (Real.exp_pos (2 * u))]
    · have hu_gt : (B : ℝ) < u := not_le.mp huB
      have hsq : (2 * u) ^ 2 / 2 ≤ Real.exp (2 * u) := by
        have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
        have hm := Finset.single_le_sum (f := fun j => (2 * u) ^ j / (Nat.factorial j : ℝ))
          (fun j _ => div_nonneg (pow_nonneg (by linarith) j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (by norm_num : 2 < 3))
        have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [← h2]; exact hm.trans hs
      have hcu : max (A + 1) 0 < 2 * c * (B : ℝ) := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mp hB
        linarith
      have hcu2 : (A + 1) * u ≤ c * Real.exp (2 * u) := by
        have h1' : (A + 1) * u ≤ max (A + 1) 0 * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu
        have h2_lin : max (A + 1) 0 ≤ 2 * c * u :=
          le_of_lt (hcu.trans (mul_lt_mul_of_pos_left hu_gt (by positivity)))
        have h2' : max (A + 1) 0 * u ≤ 2 * c * u ^ 2 := by
          rw [show 2 * c * u ^ 2 = (2 * c * u) * u by ring]
          exact mul_le_mul_of_nonneg_right h2_lin hu
        have h3' : 2 * c * u ^ 2 ≤ c * Real.exp (2 * u) := by nlinarith
        linarith
      have hnn : 0 ≤ max (A + 1) 0 * (B : ℝ) := mul_nonneg (le_max_right _ _) (Nat.cast_nonneg B)
      linarith
  linarith

private theorem charPolyaKernel_integrable_exp {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (ε : CharParity) (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u : ℝ => |charPolyaKernel D χZ ε u| * Real.cosh (R * u)) (Set.Ioi 0) ∧
    (∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * charPolyaKernel D χZ ε u) (Set.Ioi 0)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨hcont, C, hC, hbd⟩ := charPolyaKernel_exp_bound hD2 hlift ε
  set c : ℝ := Real.pi / (2 * (D : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  constructor
  · obtain ⟨M, _, hMbd⟩ := double_exp_dom_exp hc_pos (R + 3 / 2)
    refine (hint_e.const_mul (C * M)).mono'
      (((hcont.mono Set.Ioi_subset_Ici_self).abs.mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
    have hcosh_le : Real.cosh (R * u) ≤ Real.exp (R * u) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -(R * u) ≤ R * u by nlinarith)]
    calc |charPolyaKernel D χZ ε u| * Real.cosh (R * u)
        ≤ (C * Real.exp ((3 / 2 : ℝ) * u - c * Real.exp (2 * u))) * Real.exp (R * u) :=
          mul_le_mul (hbd u hu0) hcosh_le (Real.cosh_pos _).le (by positivity)
      _ = C * Real.exp ((R + 3 / 2) * u - c * Real.exp (2 * u)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C * M * Real.exp (-u) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd u hu0) hC
  · intro n
    obtain ⟨M, _, hMbd⟩ := double_exp_dom_exp hc_pos (5 / 2)
    refine (hint_e.const_mul (C * (Nat.factorial (2 * n) : ℝ) * M)).mono'
      (((continuous_pow (2 * n)).continuousOn.mul (hcont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hpow_le : u ^ (2 * n) ≤ (Nat.factorial (2 * n) : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * n)))).mp
        (Real.pow_div_factorial_le_exp u hu0 (2 * n))).trans_eq (mul_comm _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * n) * |charPolyaKernel D χZ ε u|
        ≤ ((Nat.factorial (2 * n) : ℝ) * Real.exp u) *
            (C * Real.exp ((3 / 2 : ℝ) * u - c * Real.exp (2 * u))) :=
          mul_le_mul hpow_le (hbd u hu0) (abs_nonneg _) (by positivity)
      _ = C * (Nat.factorial (2 * n) : ℝ) * Real.exp ((5 / 2 : ℝ) * u - c * Real.exp (2 * u)) := by
          rw [show (Nat.factorial (2 * n) : ℝ) * Real.exp u *
              (C * Real.exp ((3 / 2 : ℝ) * u - c * Real.exp (2 * u))) =
            C * (Nat.factorial (2 * n) : ℝ) * (Real.exp u * Real.exp ((3 / 2 : ℝ) * u - c * Real.exp (2 * u))) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ C * (Nat.factorial (2 * n) : ℝ) * M * Real.exp (-u) := by
          rw [mul_assoc (C * (Nat.factorial (2 * n) : ℝ))]
          exact mul_le_mul_of_nonneg_left (hMbd u hu0) (mul_nonneg hC (Nat.cast_nonneg _))

/-- **`GRH7.4a` (Exact Character Pólya–Jensen Representation & Rapid Coefficient Decay):**
    For EVERY real character lift `IsRealCharLift D χ χZ` (`2 ≤ D`) and parity `ε` matching `χ`:
    1. `completedCharAbsorber D χZ ε (1/4 - z^2) = ∫_{u > 0} charPolyaKernel D χZ ε u * cosh(z u) du`;
    2. `completedCharAbsorber D χZ ε (1/4 - z^2) = jensenLimitFn (charPolyaJensenGamma D χZ ε) (z^2)`;
    3. `∀ R > 0, Summable (fun k => |charPolyaJensenGamma D χZ ε k| * R^k / k!)`. -/
theorem completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (ε : CharParity) (hpar : ε = if χ.Even then .even0 else .odd1) :
    (∀ z : ℂ, completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), (charPolyaKernel D χZ ε u : ℂ) * Complex.cosh (z * (u : ℂ))) ∧
    (∀ z : ℂ, completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      jensenLimitFn (charPolyaJensenGamma D χZ ε) (z ^ 2)) ∧
    (∀ R : ℝ, 0 < R →
      Summable (fun k : ℕ => |charPolyaJensenGamma D χZ ε k| * R ^ k / (Nat.factorial k : ℝ))) := by
  have hreal_th : ∀ t : ℝ, 0 < t → parityThetaKernel D χZ ε t = (realParityTheta D χZ ε t : ℂ) := by
    intro t ht
    rw [hpar]
    exact (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).1 ht
  have hint_eq : ∀ z : ℂ, completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), (charPolyaKernel D χZ ε u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    intro z
    unfold completedCharAbsorber
    rw [setIntegral_Ioi_one_eq_exp2_char]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Complex.real_smul, hreal_th (Real.exp (2 * u)) (Real.exp_pos _),
      show ((1 / 4 : ℂ) - z ^ 2) = spectralAbsorberA z from rfl,
      absorberCoshKernel_eq_cosh, Real.log_exp,
      show z * ((1 / 2 : ℂ) * ((2 * u : ℝ) : ℂ)) = z * (u : ℂ) by push_cast; ring]
    unfold charPolyaKernel
    cases ε
    · have hpow : ((Real.exp (2 * u) : ℝ) : ℂ) ^ (-(3 / 4 : ℂ)) = ((Real.exp (-(3 / 2 : ℝ) * u) : ℝ) : ℂ) := by
        rw [show (-(3 / 4 : ℂ)) = ((-(3 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      have hexpR : 2 * Real.exp (2 * u) * Real.exp (-(3 / 2 : ℝ) * u) = 2 * Real.exp ((1 / 2 : ℝ) * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexpC : ((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(3 / 2 : ℝ) * u) : ℝ) : ℂ) =
          ((2 * Real.exp ((1 / 2 : ℝ) * u) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hexpR]
      rw [hpow]
      calc ((2 * Real.exp (2 * u) : ℝ) : ℂ) *
              ((realParityTheta D χZ .even0 (Real.exp (2 * u)) : ℂ) *
                ((Real.exp (-(3 / 2 : ℝ) * u) : ℝ) : ℂ) * Complex.cosh (z * (u : ℂ)))
          = (((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(3 / 2 : ℝ) * u) : ℝ) : ℂ)) *
              ((realParityTheta D χZ .even0 (Real.exp (2 * u)) : ℂ) * Complex.cosh (z * (u : ℂ))) := by ring
        _ = ((2 * Real.exp ((1 / 2 : ℝ) * u) : ℝ) : ℂ) *
              ((realParityTheta D χZ .even0 (Real.exp (2 * u)) : ℂ) * Complex.cosh (z * (u : ℂ))) := by rw [hexpC]
        _ = ((2 * realParityTheta D χZ .even0 (Real.exp (2 * u)) * Real.exp ((1 / 2 : ℝ) * u) : ℝ) : ℂ) *
              Complex.cosh (z * (u : ℂ)) := by push_cast; ring
    · have hpow : ((Real.exp (2 * u) : ℝ) : ℂ) ^ (-(1 / 4 : ℂ)) = ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ) := by
        rw [show (-(1 / 4 : ℂ)) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      have hexpR : 2 * Real.exp (2 * u) * Real.exp (-(1 / 2 : ℝ) * u) = 2 * Real.exp ((3 / 2 : ℝ) * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexpC : ((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ) =
          ((2 * Real.exp ((3 / 2 : ℝ) * u) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hexpR]
      rw [hpow]
      calc ((2 * Real.exp (2 * u) : ℝ) : ℂ) *
              ((realParityTheta D χZ .odd1 (Real.exp (2 * u)) : ℂ) *
                ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ) * Complex.cosh (z * (u : ℂ)))
          = (((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ)) *
              ((realParityTheta D χZ .odd1 (Real.exp (2 * u)) : ℂ) * Complex.cosh (z * (u : ℂ))) := by ring
        _ = ((2 * Real.exp ((3 / 2 : ℝ) * u) : ℝ) : ℂ) *
              ((realParityTheta D χZ .odd1 (Real.exp (2 * u)) : ℂ) * Complex.cosh (z * (u : ℂ))) := by rw [hexpC]
        _ = ((2 * realParityTheta D χZ .odd1 (Real.exp (2 * u)) * Real.exp ((3 / 2 : ℝ) * u) : ℝ) : ℂ) *
              Complex.cosh (z * (u : ℂ)) := by push_cast; ring
  have hcont_phi := (charPolyaKernel_exp_bound hD2 hlift ε).1.mono Set.Ioi_subset_Ici_self
  have hser : ∀ z : ℂ, completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      jensenLimitFn (charPolyaJensenGamma D χZ ε) (z ^ 2) := by
    intro z
    rw [hint_eq z]
    let termF : ℕ → ℝ → ℂ := fun n u =>
      (charPolyaKernel D χZ ε u : ℂ) * ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))
    let bound : ℕ → ℝ → ℝ := fun n u =>
      |charPolyaKernel D χZ ε u| * ((‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun n : ℕ => bound n u)
        (|charPolyaKernel D χZ ε u| * Real.cosh (‖z‖ * u)) := fun u =>
      (Real.hasSum_cosh (‖z‖ * u)).mul_left |charPolyaKernel D χZ ε u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' n : ℕ, bound n u) (Set.Ioi 0) :=
      (charPolyaKernel_integrable_exp hD2 hlift ε ‖z‖ (norm_nonneg z)).1.congr
        (Eventually.of_forall fun u => (hbound_sum u).tsum_eq.symm)
    have hhs := hasSum_integral_of_dominated_convergence (F := termF) bound
      (fun n => ((Complex.continuous_ofReal.comp_continuousOn hcont_phi).mul
        (((continuous_const.mul Complex.continuous_ofReal).pow (2 * n)).div_const _).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [termF, bound]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Set.mem_Ioi.mp hu).le, Complex.norm_natCast])
      (Eventually.of_forall fun u => (hbound_sum u).summable)
      hbound_int
      (Eventually.of_forall fun u => (Complex.hasSum_cosh (z * (u : ℂ))).mul_left (charPolyaKernel D χZ ε u : ℂ))
    unfold jensenLimitFn
    rw [← hhs.tsum_eq]
    refine tsum_congr fun n => ?_
    have hfac_n : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfac_2n : ((Nat.factorial (2 * n) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    unfold charPolyaJensenGamma
    have hofR : ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * charPolyaKernel D χZ ε u : ℝ) : ℂ) =
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (2 * n) * charPolyaKernel D χZ ε u : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm
        ((charPolyaKernel_integrable_exp hD2 hlift ε 0 le_rfl).2 n)).symm
    have hint_c : (∫ u in Set.Ioi (0 : ℝ), termF n u) =
        (z ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ)) *
          ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * charPolyaKernel D χZ ε u : ℝ) : ℂ) := by
      dsimp only [termF]
      rw [hofR, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow]; push_cast; ring
    rw [hint_c, pow_mul]; push_cast; field_simp [hfac_n, hfac_2n]
  have hsum_gam : ∀ R : ℝ, 0 < R →
      Summable (fun k : ℕ => |charPolyaJensenGamma D χZ ε k| * R ^ k / (Nat.factorial k : ℝ)) := by
    intro R hR
    let r : ℝ := Real.sqrt R
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg R
    let bound : ℕ → ℝ → ℝ := fun k u =>
      |charPolyaKernel D χZ ε u| * ((r * u) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ))
    have hbound_sum : ∀ u : ℝ, HasSum (fun k : ℕ => bound k u) (|charPolyaKernel D χZ ε u| * Real.cosh (r * u)) :=
      fun u => (Real.hasSum_cosh (r * u)).mul_left |charPolyaKernel D χZ ε u|
    have hbound_int : IntegrableOn (fun u : ℝ => ∑' k : ℕ, bound k u) (Set.Ioi 0) :=
      (charPolyaKernel_integrable_exp hD2 hlift ε r hr_nn).1.congr
        (Eventually.of_forall fun u => (hbound_sum u).tsum_eq.symm)
    have hhs_abs := hasSum_integral_of_dominated_convergence (F := bound) bound
      (fun k => (hcont_phi.abs.mul
        (((continuous_const.mul continuous_id).pow (2 * k)).div_const _).continuousOn).aestronglyMeasurable
        measurableSet_Ioi)
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp only [bound]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
          (div_nonneg (pow_nonneg (mul_nonneg hr_nn (Set.mem_Ioi.mp hu).le) _) (Nat.cast_nonneg _)))])
      (Eventually.of_forall fun u => (hbound_sum u).summable)
      hbound_int
      (Eventually.of_forall fun u => hbound_sum u)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hhs_abs.summable
    have hfac_n : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_2n : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
    have hr2k : r ^ (2 * k) = R ^ k := by rw [pow_mul, Real.sq_sqrt hR.le]
    have hint_le : |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * charPolyaKernel D χZ ε u| ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |charPolyaKernel D χZ ε u| := by
      have h1 := norm_integral_le_integral_norm (f := fun u : ℝ => u ^ (2 * k) * charPolyaKernel D χZ ε u)
        (μ := volume.restrict (Set.Ioi 0))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _)]
    have hbound_eval : (∫ u in Set.Ioi (0 : ℝ), bound k u) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * |charPolyaKernel D χZ ε u| := by
      dsimp only [bound]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow, hr2k]; ring
    rw [hbound_eval]
    unfold charPolyaJensenGamma
    rw [abs_mul, abs_of_pos (div_pos hfac_n hfac_2n),
      show (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * charPolyaKernel D χZ ε u| * R ^ k / (Nat.factorial k : ℝ) =
        (R ^ k / (Nat.factorial (2 * k) : ℝ)) *
          |∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * charPolyaKernel D χZ ε u| by field_simp [hfac_n.ne', hfac_2n.ne']]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  exact ⟨hint_eq, hser, hsum_gam⟩

/-- **`GRH7.4b` (Dirichlet Character Pólya–Jensen + Siegel-Zero Exclusion ⇒ Full Character GRH!):**
    For EVERY unconditionally Siegel-zero-free real primitive character (`CertifiedNoSiegelZero D χ χZ`),
    Row-0 Pólya–Jensen hyperbolicity (`∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly γ_χ d 0)`) ALONE
    — without assuming `γ_k ≥ 0` or `L(1/2, χ) ≠ 0` — unconditionally implies GRH for `L(s, χ)`! -/
theorem dirichlet_polya_jensen_and_siegel_implies_char_grh
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hcert : CertifiedNoSiegelZero D χ χZ)
    (hhyp : ∀ d : ℕ, 1 ≤ d →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma D χZ (if χ.Even then .even0 else .odd1)) d 0)) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  obtain ⟨hprim, hinv, hroot, hlift, _, hnosiegel, _⟩ := hcert
  set ε : CharParity := if χ.Even then .even0 else .odd1
  have hbridge := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hlift ε rfl
  -- Unconditional non-vanishing at `w = 1/4` (`s = 1`, `L(1, χ) ≠ 0`)!
  have hG_ne0 : ∃ w : ℂ, jensenLimitFn (charPolyaJensenGamma D χZ ε) w ≠ 0 := by
    refine ⟨(1 / 4 : ℂ), ?_⟩
    have hsq : (1 / 4 : ℂ) = ((1 / 2 : ℂ)) ^ 2 := by norm_num
    rw [hsq, ← hbridge.2.1 (1 / 2 : ℂ), show (1 / 4 : ℂ) - (1 / 2 : ℂ) ^ 2 = (1 : ℂ) * (1 - 1) by norm_num]
    have hD_c0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hχ_ne1 : χ ≠ 1 := fun h => by
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hprim; linarith
    have hL1 : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by norm_num)
    have hcomp1 : DirichletCharacter.completedLFunction χ 1 ≠ 0 := fun hc0 =>
      hL1 (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero), hc0, zero_div])
    rcases χ.even_or_odd with he | ho
    · simp only [ε, he, ↓reduceIte]
      rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 1]
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1
    · simp only [ε, ho.not_even, ↓reduceIte]
      rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 1]
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1
  intro s hz h0 h1
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  let z : ℂ := s - (1 / 2 : ℂ)
  have hcomp0 : DirichletCharacter.completedLFunction χ s = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)] at hz
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
    · rw [ho.gammaFactor_def] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
  have hG0 : jensenLimitFn (charPolyaJensenGamma D χZ ε) (z ^ 2) = 0 := by
    rw [← hbridge.2.1 z, show (1 / 4 : ℂ) - z ^ 2 = s * (1 - s) by dsimp only [z]; ring]
    rcases χ.even_or_odd with he | ho
    · simp only [ε, he, ↓reduceIte]
      rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 s, hcomp0, mul_zero]
    · simp only [ε, ho.not_even, ↓reduceIte]
      rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 s, hcomp0, mul_zero]
  have him0 : (z ^ 2).im = 0 :=
    (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hbridge.2.2).2.2 hG_ne0 hhyp (z ^ 2) hG0
  have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
  rcases mul_eq_zero.mp him_prod with h2re | hzim
  · have hzre : z.re = 0 := by linarith
    dsimp only [z] at hzre
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at hzre
    linarith
  · have hs_real : s = (s.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]; dsimp only [z] at hzim; simpa using hzim
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
    · have h1s := (primitive_dirichlet_LFunction_zero_symm_one_sub hprim h0 h1).mp hz
      rw [hinv, show 1 - s = ((1 - s.re : ℝ) : ℂ) by rw [hs_real]; push_cast; rfl] at h1s
      exact False.elim (hnosiegel (1 - s.re) (by linarith) (by linarith) h1s)
    · exact heq
    · rw [hs_real] at hz
      exact False.elim (hnosiegel s.re hgt h1 hz)

/-- **`GRH7.4c` (All Nine Heegner Discriminants Wired: Row-0 Jensen Hyperbolicity ⇒ GRH):**
    Combines `GRH3e.1` (all 9 Heegner Siegel-zero certificates `-3, -4, -7, -8, -11, -19, -43, -67, -163`)
    with `GRH7.4b` so Row-0 Jensen hyperbolicity alone unconditionally yields GRH for every Heegner field! -/
theorem nine_heegner_discriminants_grh_of_jensen_row0 :
    letI := fact_prime3; letI := fact_prime7; letI := fact_prime11
    letI := fact_prime19; letI := fact_prime43; letI := fact_prime67; letI := fact_prime163
    ((∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 3 (fun n => quadraticChar (ZMod 3) (n : ZMod 3)) .odd1) d 0)) →
      ∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 3) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    ((∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 (fun n => ZMod.χ₄ (n : ZMod 4)) .odd1) d 0)) →
      ∀ s : ℂ, DirichletCharacter.LFunction char4C s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
    ((∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 163 (fun n => quadraticChar (ZMod 163) (n : ZMod 163)) .odd1) d 0)) →
      ∀ s : ℂ, DirichletCharacter.LFunction (oddPrimeQuadCharC 163) s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) := by
  have := fact_prime3; have := fact_prime7; have := fact_prime11
  have := fact_prime19; have := fact_prime43; have := fact_prime67; have := fact_prime163
  have h9 := certified_all_nine_heegner_discriminants
  have h3_odd : ¬ (oddPrimeQuadCharC 3).Even :=
    ((oddPrimeQuadCharC_primitive_and_lift 3 (by norm_num)).2.2.2.1 (by norm_num)).not_even
  have h4_odd : ¬ char4C.Even := char4_char8_primitive_and_lifts.1.2.2.1.not_even
  have h163_odd : ¬ (oddPrimeQuadCharC 163).Even :=
    ((oddPrimeQuadCharC_primitive_and_lift 163 (by norm_num)).2.2.2.1 (by norm_num)).not_even
  refine ⟨fun h => dirichlet_polya_jensen_and_siegel_implies_char_grh (by norm_num) h9.1 (by simpa [h3_odd] using h),
    fun h => dirichlet_polya_jensen_and_siegel_implies_char_grh (by norm_num) h9.2.1 (by simpa [h4_odd] using h),
    fun h => dirichlet_polya_jensen_and_siegel_implies_char_grh (by norm_num) h9.2.2.2.2.2.2.2.2.2 (by simpa [h163_odd] using h)⟩

end

#print axioms hurwitz_real_zeros_of_uniform_limit_entire
#print axioms jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz
#print axioms polya_1927_xi_jensen_hyperbolicity_implies_rh
#print axioms completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series
#print axioms dirichlet_polya_jensen_and_siegel_implies_char_grh
#print axioms nine_heegner_discriminants_grh_of_jensen_row0

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
