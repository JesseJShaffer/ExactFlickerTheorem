module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators

/-!
# Weight-1 Complex Gamma Anchor Engine (`0 < Re(A)`, `CGA-GUARD-A1` / `CGA-GUARD-A3`)

Reusable analytic engine for complex-parameter Mellin/Gamma anchors across the right half-plane
`{A : ℂ | 0 < A.re}`:
- Exact right-half-plane reciprocal power laws `(1 / A) ^ s = A ^ (-s)` and `(1 / A) ^ (1 - s) = A ^ (s - 1)`.
- Separated polar anchor `weightOneLambdaAnchor W c s A` (simple poles at `s = 0, 1`) and cleared
  entire anchor `weightOneXiAnchor W c s A` (`s(s - 1) Λ(s; A)`), obeying exact `(s, A) ↔ (1 - s, 1 / A)`
  functional duality.
- Real-ray invariance (`weightOneXiAnchor_real_ray_gt_one`), parametric holomorphy on `{0 < A.re}`,
  Analytic-Identity-Theorem lift (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) to all
  complex `0 < A.re`, `HasDerivAt ... 0 A` (`∂_A ≡ 0`), and global entirety in `s`.
-/

theorem rightHalfPlane_mem_slitPlane {A : ℂ} (hA : 0 < A.re) : A ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hA)

theorem rightHalfPlane_ne_zero {A : ℂ} (hA : 0 < A.re) : A ≠ 0 :=
  Complex.slitPlane_ne_zero (rightHalfPlane_mem_slitPlane hA)

theorem rightHalfPlane_inv_re_pos {A : ℂ} (hA : 0 < A.re) : 0 < (1 / A).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hA (Complex.normSq_pos.mpr (rightHalfPlane_ne_zero hA))

/-- Exact right-half-plane reciprocal power law `(1 / A) ^ s = A ^ (-s)` (`CGA-GUARD-A3`). -/
theorem rightHalfPlane_inv_cpow {A : ℂ} (hA : 0 < A.re) (s : ℂ) :
    (1 / A) ^ s = A ^ (-s) := by
  rw [one_div, Complex.inv_cpow A s (Complex.slitPlane_arg_ne_pi (rightHalfPlane_mem_slitPlane hA)),
    Complex.cpow_neg]

/-- Exact pole normalization `(1 / A) ^ (1 - s) = A ^ (s - 1)` (`CGA-GUARD-A3`). -/
theorem rightHalfPlane_inv_cpow_one_sub {A : ℂ} (hA : 0 < A.re) (s : ℂ) :
    (1 / A) ^ (1 - s) = A ^ (s - 1) := by
  rw [rightHalfPlane_inv_cpow hA, show -(1 - s) = s - 1 by ring]

theorem isOpen_re_pos : IsOpen {A : ℂ | 0 < A.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_re_pos : IsPreconnected {A : ℂ | 0 < A.re} :=
  (show Convex ℝ {A : ℂ | 0 < A.re} from fun A hA B hB a b ha hb hab => by
    change 0 < A.re at hA
    change 0 < B.re at hB
    change 0 < (a • A + b • B).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith).isPreconnected

theorem frequently_real_gt_one_nhdsWithin_one :
    ∃ᶠ A in 𝓝[≠] (1 : ℂ), (∃ a : ℝ, 1 < a ∧ A = (a : ℂ)) := by
  have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      exact (Complex.continuous_ofReal.tendsto 1).comp h1
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re, add_eq_left, one_div, inv_eq_zero] at hre
      exact (Nat.cast_add_one_pos n).ne' hre
  exact ht.frequently ((Filter.Eventually.of_forall fun (n : ℕ) =>
    (⟨1 + 1 / ((n : ℝ) + 1), lt_add_of_pos_right 1 (by positivity), rfl⟩ :
      ∃ a : ℝ, 1 < a ∧ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = (a : ℂ))).frequently)

/-- Summability of `n ^ d * exp (-z₀ * n)` for `0 < z₀`. -/
theorem summable_nat_pow_exp_neg_lin_engine (d : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    Summable (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-z₀ * (n : ℝ))) := by
  have hnorm : ‖Real.exp (-z₀)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one d hnorm
  refine hs.congr fun n => ?_
  rw [← Real.exp_natCast_mul, mul_comm (n : ℝ) (-z₀)]

/-- Un-multiplied weight-1 complex Gamma anchor `Λ(s; A)` (pole `-c(A^s/s + A^{s-1}/(1-s))`, `CGA-GUARD-A3`). -/
noncomputable def weightOneLambdaAnchor (W : ℂ → ℂ) (c s A : ℂ) : ℂ :=
  A ^ s * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) * W (A * (y : ℂ))) +
  A ^ (s - 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / A)) -
  c * (A ^ s / s + A ^ (s - 1) / (1 - s))

/-- Entire `s(s - 1)`-cleared weight-1 complex Gamma anchor `Ξ(s; A)` (`CGA-GUARD-A3`). -/
noncomputable def weightOneXiAnchor (W : ℂ → ℂ) (c s A : ℂ) : ℂ :=
  s * (s - 1) *
    (A ^ s * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) * W (A * (y : ℂ))) +
     A ^ (s - 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / A))) +
  c * ((1 - s) * A ^ s + s * A ^ (s - 1))

theorem weightOneXiAnchor_eq_mul_lambda (W : ℂ → ℂ) (c : ℂ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (A : ℂ) :
    weightOneXiAnchor W c s A = s * (s - 1) * weightOneLambdaAnchor W c s A := by
  unfold weightOneXiAnchor weightOneLambdaAnchor
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]; ring

theorem weightOneXiAnchor_duality (W : ℂ → ℂ) (c s : ℂ) {A : ℂ} (hA : 0 < A.re) :
    weightOneXiAnchor W c (1 - s) (1 / A) = weightOneXiAnchor W c s A := by
  unfold weightOneXiAnchor
  have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
  rw [rightHalfPlane_inv_cpow hA (1 - s), show -(1 - s) = s - 1 by ring,
    show (1 - s) - 1 = -s by ring, rightHalfPlane_inv_cpow hA (-s), neg_neg, sub_sub_cancel]
  have hmul : ∀ y : ℝ, (1 / A) * (y : ℂ) = (y : ℂ) / A := fun y => by rw [one_div_mul_eq_div]
  have hdiv : ∀ y : ℝ, (y : ℂ) / (1 / A) = A * (y : ℂ) := fun y => by field_simp [hAne]
  simp_rw [hmul, hdiv]; ring

theorem weightOneLambdaAnchor_duality (W : ℂ → ℂ) (c s : ℂ) {A : ℂ} (hA : 0 < A.re) :
    weightOneLambdaAnchor W c (1 - s) (1 / A) = weightOneLambdaAnchor W c s A := by
  unfold weightOneLambdaAnchor
  have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
  rw [rightHalfPlane_inv_cpow hA (1 - s), show -(1 - s) = s - 1 by ring,
    show (1 - s) - 1 = -s by ring, rightHalfPlane_inv_cpow hA (-s), neg_neg, sub_sub_cancel]
  have hmul : ∀ y : ℝ, (1 / A) * (y : ℂ) = (y : ℂ) / A := fun y => by rw [one_div_mul_eq_div]
  have hdiv : ∀ y : ℝ, (y : ℂ) / (1 / A) = A * (y : ℂ) := fun y => by field_simp [hAne]
  simp_rw [hmul, hdiv]; ring

/-- Helper: `y ^ R * exp (-α * y)` is integrable on `(1, ∞)` (`0 < α`). -/
theorem integrableOn_rpow_exp_neg_Ioi (R : ℝ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : ℝ => y ^ R * Real.exp (-α * y)) (Set.Ioi 1) := by
  have heq : (fun y : ℝ => y ^ R * Real.exp (-α * y)) =
      (fun y : ℝ => Real.exp (-α * y) * y ^ R) := funext fun y => mul_comm _ _
  have hdom : (fun y : ℝ => Real.exp (-α * y) * y ^ R) =O[atTop]
      (fun y : ℝ => Real.exp (-(α / 2) * y)) := by
    obtain ⟨M, hM⟩ := (isLittleO_exp_neg_mul_rpow_atTop (show 0 < α / 2 by linarith) (-R)).isBigO.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with y hy hy0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(α / 2) * y) ≤ M * y ^ (-R) := by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hy0 _)] using hy
    have h2 : Real.exp (-(α / 2) * y) * y ^ R ≤ M := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hy0 R).le
      rw [mul_assoc, ← Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero, mul_one] at hm; exact hm
    calc Real.exp (-α * y) * y ^ R
        = (Real.exp (-(α / 2) * y) * y ^ R) * Real.exp (-(α / 2) * y) := by
            rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ M * Real.exp (-(α / 2) * y) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  rw [heq]
  have hint_exp : IntegrableOn (fun y : ℝ => Real.exp (-(α / 2) * y)) (Set.Ioi 1) :=
    integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) 1
  have hcont : ContinuousOn (fun y : ℝ => Real.exp (-α * y) * y ^ R) (Set.Ioi 1) :=
    ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [Set.mem_Ioi.mp hy]))
  obtain ⟨M, hM⟩ := hdom.bound
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hM
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left 1 T)).symm]
  refine IntegrableOn.union ?_ ?_
  · exact ((ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const continuousOn_id fun y hy =>
        Or.inl (show id y ≠ 0 by dsimp only [id]; linarith [hy.1]))).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · refine (hint_exp.mono_set (Set.Ioi_subset_Ioi (le_max_left 1 T)) |>.const_mul M).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi (le_max_left 1 T))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hT y ((le_max_right 1 T).trans (le_of_lt hy))

theorem subst_Ioi_exp_eq_and_int (g : ℝ → ℂ) :
    (IntegrableOn g (Set.Ioi 1) ↔
      IntegrableOn (fun u : ℝ => Real.exp u • g (Real.exp u)) (Set.Ioi 0)) ∧
    (∫ y in Set.Ioi (1 : ℝ), g y) = ∫ u in Set.Ioi (0 : ℝ), Real.exp u • g (Real.exp u) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ Real.one_lt_exp_iff.mpr hu,
      fun hy => ⟨Real.log y, Real.log_pos hy, Real.exp_log (by linarith)⟩⟩
  have h1 : IntegrableOn g (Set.Ioi 1) ↔ IntegrableOn (fun u => Real.exp u • g (Real.exp u)) (Set.Ioi 0) := by
    rw [← himg]
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := Real.exp) (f' := Real.exp) (g := g)
      measurableSet_Ioi (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn
    refine hiff.trans ?_
    exact integrableOn_congr_fun (fun u _ => by rw [abs_of_pos (Real.exp_pos u)]) measurableSet_Ioi
  have h2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := Real.exp) (f' := Real.exp) (g := g)
    measurableSet_Ioi (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun x _ y _ hxy => Real.exp_injective hxy)
  rw [himg] at h2; rw [h2]
  exact ⟨h1, setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [abs_of_pos (Real.exp_pos u)]⟩

theorem subst_Ioi_shift_real (v : ℝ) (f : ℝ → ℂ) :
    (IntegrableOn (fun u : ℝ => f (v + u)) (Set.Ioi 0) ↔ IntegrableOn f (Set.Ioi v)) ∧
    (∫ u in Set.Ioi (0 : ℝ), f (v + u)) = ∫ w in Set.Ioi v, f w := by
  have himg : (fun u : ℝ => v + u) '' Set.Ioi (0 : ℝ) = Set.Ioi v := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, hw⟩ => by linarith, fun hw => ⟨w - v, by linarith, by ring⟩⟩
  have h1 : IntegrableOn f (Set.Ioi v) ↔ IntegrableOn (fun u => f (v + u)) (Set.Ioi 0) := by
    rw [← himg]
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun u : ℝ => v + u) (f' := fun _ => (1 : ℝ)) (g := f)
      measurableSet_Ioi (fun u _ => ((hasDerivAt_id u).const_add v).hasDerivWithinAt)
      (fun x _ y _ hxy => by linarith)
    refine hiff.trans ?_
    exact integrableOn_congr_fun (fun u _ => by rw [abs_one, one_smul]) measurableSet_Ioi
  have h2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := fun u : ℝ => v + u) (f' := fun _ => (1 : ℝ)) (g := f)
    measurableSet_Ioi (fun u _ => ((hasDerivAt_id u).const_add v).hasDerivWithinAt)
    (fun x _ y _ hxy => by linarith)
  rw [himg] at h2; rw [h2]
  exact ⟨h1.symm, setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [abs_one, one_smul]⟩

theorem integrable_W_branch {W W' : ℂ → ℂ}
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re))
    {A : ℂ} (hA : 0 < A.re) (w : ℂ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ w * W (A * (y : ℂ))) (Set.Ioi 1) := by
  obtain ⟨M, α, hM, hα, hbd⟩ := hdec A.re hA
  have hdom : IntegrableOn (fun y : ℝ => M * (y ^ w.re * Real.exp (-(α * A.re) * y))) (Set.Ioi 1) :=
    (integrableOn_rpow_exp_neg_Ioi w.re (mul_pos hα hA)).const_mul M
  have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ w * W (A * (y : ℂ))) (Set.Ioi 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun y hy => ?_
      exact Complex.continuousAt_ofReal_cpow_const y w (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp hy])))
    · have hW_cont : ContinuousOn W {z : ℂ | 0 < z.re} :=
        fun z hz => (hhol z hz).continuousAt.continuousWithinAt
      refine hW_cont.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun y hy => ?_
      change 0 < (A * (y : ℂ)).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hA (by linarith [Set.mem_Ioi.mp hy])
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy1 : 1 < y := Set.mem_Ioi.mp hy
  have hy0 : 0 < y := by linarith
  have hre : A.re ≤ (A * (y : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact le_mul_of_one_le_right hA.le hy1.le
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  have hWy := (hbd _ hre).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hWy
  calc y ^ w.re * ‖W (A * (y : ℂ))‖
      ≤ y ^ w.re * (M * Real.exp (-α * (A.re * y))) :=
        mul_le_mul_of_nonneg_left hWy (Real.rpow_pos_of_pos hy0 _).le
    _ = M * (y ^ w.re * Real.exp (-(α * A.re) * y)) := by ring_nf

private theorem weightOneXiAnchor_real_ray_gt_one
    (W W' : ℂ → ℂ) (c : ℂ)
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re))
    (hinv : ∀ t : ℝ, 0 < t → W (1 / (t : ℂ)) = (t : ℂ) * W (t : ℂ) + c * ((t : ℂ) - 1))
    (s : ℂ) {a : ℝ} (ha : 1 < a) :
    weightOneXiAnchor W c s (a : ℂ) = weightOneXiAnchor W c s 1 := by
  have ha0 : 0 < a := by linarith
  have hainv0 : 0 < a⁻¹ := inv_pos.mpr ha0
  set v : ℝ := Real.log a
  have hv_pos : 0 < v := Real.log_pos ha
  have hbranch_subst : ∀ {r : ℝ} (hr : 0 < r) (w : ℂ),
      (r : ℂ) ^ (w + 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ w * W ((r : ℂ) * (y : ℂ))) =
      ∫ t in Set.Ioi (Real.log r), Complex.exp ((w + 1) * (t : ℂ)) * W (Real.exp t) := fun {r} hr w => by
    obtain ⟨_, hEq_u⟩ := subst_Ioi_exp_eq_and_int (fun y : ℝ => (y : ℂ) ^ w * W ((r : ℂ) * (y : ℂ)))
    rw [hEq_u, ← integral_const_mul]
    have hcongr_u : (∫ u in Set.Ioi (0 : ℝ), (r : ℂ) ^ (w + 1) * (Real.exp u •
        ((Real.exp u : ℂ) ^ w * W ((r : ℂ) * (Real.exp u : ℂ))))) =
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) *
          W (Real.exp (Real.log r + u)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hcp_r : (r : ℂ) ^ (w + 1) = Complex.exp ((w + 1) * (Real.log r : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hrc, ← Complex.ofReal_log hr.le, mul_comm]
      have hcp_u : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w = Complex.exp ((w + 1) * (u : ℂ)) := by
        have heu : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
        rw [Complex.cpow_def_of_ne_zero heu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; ring
      have hre_arg : (r : ℂ) * (Real.exp u : ℂ) = (Real.exp (Real.log r + u) : ℂ) := by
        rw [Real.exp_add, Real.exp_log hr]; push_cast; rfl
      calc (r : ℂ) ^ (w + 1) * (Real.exp u • ((Real.exp u : ℂ) ^ w * W ((r : ℂ) * (Real.exp u : ℂ))))
          = (r : ℂ) ^ (w + 1) * ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w) * W ((r : ℂ) * (Real.exp u : ℂ)) := by
              rw [Complex.real_smul]; ring
        _ = Complex.exp ((w + 1) * (Real.log r : ℂ)) * Complex.exp ((w + 1) * (u : ℂ)) *
              W (Real.exp (Real.log r + u)) := by rw [hcp_r, hcp_u, hre_arg]
        _ = Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) * W (Real.exp (Real.log r + u)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcongr_u, (subst_Ioi_shift_real (Real.log r) (fun t => Complex.exp ((w + 1) * (t : ℂ)) * W (Real.exp t))).2]
  have hF_cont : ∀ z : ℂ, Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ)) * W (Real.exp t)) := fun z =>
    Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      (continuous_iff_continuousAt.mpr fun t =>
        ((hhol _ (by simpa only [Complex.ofReal_re] using Real.exp_pos t)).continuousAt).comp
          (g := W) (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt)
  have hF_int : ∀ (w : ℂ) {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun t : ℝ => Complex.exp ((w + 1) * (t : ℂ)) * W (Real.exp t)) (Set.Ioi (Real.log r)) := by
    intro w r hr
    have hI := integrable_W_branch hhol hdec (by simp [hr] : 0 < ((r : ℂ)).re) w
    obtain ⟨hInt_u, _⟩ := subst_Ioi_exp_eq_and_int (fun y : ℝ => (y : ℂ) ^ w * W ((r : ℂ) * (y : ℂ)))
    have hInt_u' := hInt_u.mp hI
    have hInt_sh : IntegrableOn (fun u : ℝ => Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) *
        W (Real.exp (Real.log r + u))) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun (hInt_u'.const_mul ((r : ℂ) ^ (w + 1))) (fun u _ => ?_) measurableSet_Ioi
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hcp_r : (r : ℂ) ^ (w + 1) = Complex.exp ((w + 1) * (Real.log r : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hrc, ← Complex.ofReal_log hr.le, mul_comm]
      have hcp_u : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w = Complex.exp ((w + 1) * (u : ℂ)) := by
        have heu : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
        rw [Complex.cpow_def_of_ne_zero heu, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; ring
      have hre_arg : (r : ℂ) * (Real.exp u : ℂ) = (Real.exp (Real.log r + u) : ℂ) := by
        rw [Real.exp_add, Real.exp_log hr]; push_cast; rfl
      calc (r : ℂ) ^ (w + 1) * (Real.exp u • ((Real.exp u : ℂ) ^ w * W ((r : ℂ) * (Real.exp u : ℂ))))
          = (r : ℂ) ^ (w + 1) * ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ w) * W ((r : ℂ) * (Real.exp u : ℂ)) := by
              rw [Complex.real_smul]; ring
        _ = Complex.exp ((w + 1) * (Real.log r : ℂ)) * Complex.exp ((w + 1) * (u : ℂ)) *
              W (Real.exp (Real.log r + u)) := by rw [hcp_r, hcp_u, hre_arg]
        _ = Complex.exp ((w + 1) * ((Real.log r + u : ℝ) : ℂ)) * W (Real.exp (Real.log r + u)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    exact (subst_Ioi_shift_real (Real.log r) _).1.mp hInt_sh
  have h1_eq : (a : ℂ) ^ s * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) * W ((a : ℂ) * (y : ℂ))) =
      ∫ t in Set.Ioi v, Complex.exp (s * (t : ℂ)) * W (Real.exp t) := by
    simpa [sub_add_cancel] using hbranch_subst ha0 (s - 1)
  have h2_eq : (a : ℂ) ^ (s - 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / (a : ℂ))) =
      ∫ t in Set.Ioi (-v), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t) := by
    have hcp : (a : ℂ) ^ (s - 1) = ((a⁻¹ : ℝ) : ℂ) ^ (-s + 1) := by
      have ha_re : 0 < ((a : ℂ)).re := by simp [ha0]
      rw [show (a⁻¹ : ℝ) = (1 / a : ℝ) from by rw [one_div], Complex.ofReal_div,
        Complex.ofReal_one, rightHalfPlane_inv_cpow ha_re]; congr 1; ring
    have hlog : Real.log (a⁻¹) = -v := Real.log_inv a
    have hdiv_mul : ∀ y : ℝ, (y : ℂ) / (a : ℂ) = ((a⁻¹ : ℝ) : ℂ) * (y : ℂ) := fun y => by
      rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
    simp_rw [hcp, hdiv_mul]
    simpa [hlog, sub_eq_add_neg, add_comm] using hbranch_subst hainv0 (-s)
  have h1_one : (1 : ℂ) ^ s * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) * W ((1 : ℂ) * (y : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (s * (t : ℂ)) * W (Real.exp t) := by
    simpa [Real.log_one, sub_add_cancel] using hbranch_subst zero_lt_one (s - 1)
  have h2_one : (1 : ℂ) ^ (s - 1) * (∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / (1 : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t) := by
    have hdiv1 : ∀ y : ℝ, (y : ℂ) / (1 : ℂ) = (1 : ℂ) * (y : ℂ) := fun y => by simp
    simp_rw [hdiv1]
    simpa [Real.log_one, sub_eq_add_neg, add_comm] using hbranch_subst zero_lt_one (-s)
  have hint_pos_s : IntegrableOn (fun t : ℝ => Complex.exp (s * (t : ℂ)) * W (Real.exp t)) (Set.Ioi 0) := by
    simpa [Real.log_one, sub_add_cancel] using hF_int (s - 1) zero_lt_one
  have hint_pos_1ms : IntegrableOn (fun t : ℝ => Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) (Set.Ioi 0) := by
    simpa [Real.log_one, sub_eq_add_neg, add_comm] using hF_int (-s) zero_lt_one
  have hsplit_top : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (s * (t : ℂ)) * W (Real.exp t)) =
      (∫ t in (0 : ℝ)..v, Complex.exp (s * (t : ℂ)) * W (Real.exp t)) +
      (∫ t in Set.Ioi v, Complex.exp (s * (t : ℂ)) * W (Real.exp t)) := by
    have hIoc : IntegrableOn (fun t : ℝ => Complex.exp (s * (t : ℂ)) * W (Real.exp t)) (Set.Ioc 0 v) :=
      (hF_cont s).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun t : ℝ => Complex.exp (s * (t : ℂ)) * W (Real.exp t)) (Set.Ioi v) := by
      simpa [v, sub_add_cancel] using hF_int (s - 1) ha0
    rw [← (Set.Ioc_union_Ioi_eq_Ioi hv_pos.le),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi,
      intervalIntegral.integral_of_le hv_pos.le]
  have hsplit_bot : (∫ t in Set.Ioi (-v), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) =
      (∫ t in (-v)..(0 : ℝ), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) +
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) := by
    have hIoc : IntegrableOn (fun t : ℝ => Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) (Set.Ioc (-v) 0) :=
      (hF_cont (1 - s)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← (Set.Ioc_union_Ioi_eq_Ioi (by linarith : -v ≤ 0)),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hint_pos_1ms,
      intervalIntegral.integral_of_le (by linarith : -v ≤ 0)]
  have hflip : (∫ t in (-v)..(0 : ℝ), Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t)) =
      (∫ u in (0 : ℝ)..v, Complex.exp (s * (u : ℂ)) * W (Real.exp u)) +
      c * ∫ u in (0 : ℝ)..v, (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ))) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v)
      (fun t : ℝ => Complex.exp ((1 - s) * (t : ℂ)) * W (Real.exp t))
    rw [neg_zero] at hneg
    rw [← hneg]
    have hinv_congr : ∀ u : ℝ, Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) * W (Real.exp (-u)) =
        Complex.exp (s * (u : ℂ)) * W (Real.exp u) +
          c * (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ))) := fun u => by
      have ht := hinv (Real.exp u) (Real.exp_pos u)
      have hexp_inv : (Real.exp (-u) : ℂ) = 1 / (Real.exp u : ℂ) := by
        rw [Real.exp_neg, one_div]; push_cast; rfl
      rw [hexp_inv, ht]
      have h1 : Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) * (Real.exp u : ℂ) = Complex.exp (s * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) = Complex.exp ((s - 1) * (u : ℂ)) := by
        congr 1; push_cast; ring
      calc Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) * ((Real.exp u : ℂ) * W (Real.exp u) + c * ((Real.exp u : ℂ) - 1))
          = (Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) * (Real.exp u : ℂ)) * W (Real.exp u) +
              c * ((Complex.exp ((1 - s) * ((-u : ℝ) : ℂ)) * (Real.exp u : ℂ)) -
                Complex.exp ((1 - s) * ((-u : ℝ) : ℂ))) := by ring
        _ = Complex.exp (s * (u : ℂ)) * W (Real.exp u) +
              c * (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ))) := by rw [h1, h2]
    simp_rw [hinv_congr]
    have hadd := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := v)
      (f := fun u : ℝ => Complex.exp (s * (u : ℂ)) * W (Real.exp u))
      (g := fun u : ℝ => c * (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ))))
      ((hF_cont s).intervalIntegrable _ _)
      ((continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _)
    rw [hadd, intervalIntegral.integral_const_mul]
  have hftc_pole : s * (s - 1) * (c * ∫ u in (0 : ℝ)..v, (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ)))) =
      c * ((s - 1) * ((a : ℂ) ^ s - 1) - s * ((a : ℂ) ^ (s - 1) - 1)) := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · by_cases hs1 : s = 1
      · subst hs1; simp
      · have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) v,
            HasDerivAt (fun t : ℝ => Complex.exp (s * (t : ℂ)) / s - Complex.exp ((s - 1) * (t : ℂ)) / (s - 1))
              (Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ))) u := fun u _ => by
          have d1 : HasDerivAt (fun t : ℝ => Complex.exp (s * (t : ℂ)) / s) (Complex.exp (s * (u : ℂ))) u := by
            have h1 := ((hasDerivAt_id' u).ofReal_comp.const_mul s).cexp.div_const s
            refine h1.congr_deriv ?_; simp [hs0]
          have d2 : HasDerivAt (fun t : ℝ => Complex.exp ((s - 1) * (t : ℂ)) / (s - 1))
              (Complex.exp ((s - 1) * (u : ℂ))) u := by
            have h2 := ((hasDerivAt_id' u).ofReal_comp.const_mul (s - 1)).cexp.div_const (s - 1)
            refine h2.congr_deriv ?_; simp [hs1_ne]
          exact d1.sub d2
        have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (s * (u : ℂ)) - Complex.exp ((s - 1) * (u : ℂ)))
            volume 0 v :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have ha_s : Complex.exp (s * (v : ℂ)) = (a : ℂ) ^ s := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
            ← Complex.ofReal_log ha0.le, mul_comm]
        have ha_s1 : Complex.exp ((s - 1) * (v : ℂ)) = (a : ℂ) ^ (s - 1) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
            ← Complex.ofReal_log ha0.le, mul_comm]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ha_s, ha_s1]
        field_simp [hs0, hs1_ne]; ring
  unfold weightOneXiAnchor
  rw [h1_eq, h2_eq, h1_one, h2_one, hsplit_top, hsplit_bot, hflip]
  simp only [Complex.one_cpow, mul_one]
  linear_combination hftc_pole

theorem differentiableAt_int_W_mul
    (W W' : ℂ → ℂ)
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re))
    (w : ℂ) {A₀ : ℂ} (hA₀ : 0 < A₀.re) :
    DifferentiableAt ℂ (fun A : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ w * W (A * (y : ℂ))) A₀ := by
  set r : ℝ := A₀.re / 2
  have hr : 0 < r := half_pos hA₀
  have hball_re : ∀ A ∈ Metric.ball A₀ r, r ≤ A.re := fun A hA => by
    have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (A - A₀))
      (by simpa [Metric.mem_ball, dist_eq_norm] using hA))
    rw [Complex.sub_re] at hd; dsimp only [r] at hd ⊢; linarith
  obtain ⟨M, α, hM, hα, hbd⟩ := hdec r hr
  let bound : ℝ → ℝ := fun y => M * (y ^ (w.re + 1) * Real.exp (-(α * r) * y))
  have hbd_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_rpow_exp_neg_Ioi (w.re + 1) (mul_pos hα hr)).const_mul M
  have hFm : ∀ᶠ A in 𝓝 A₀, AEStronglyMeasurable
      (fun y : ℝ => (y : ℂ) ^ w * W (A * (y : ℂ))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds A₀ hr) fun A hA =>
      (integrable_W_branch hhol hdec (lt_of_lt_of_le hr (hball_re A hA)) w).aestronglyMeasurable
  have hF0 : Integrable (fun y : ℝ => (y : ℂ) ^ w * W (A₀ * (y : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    integrable_W_branch hhol hdec hA₀ w
  have hW_diff : DifferentiableOn ℂ W {z : ℂ | 0 < z.re} :=
    fun z hz => (hhol z hz).differentiableAt.differentiableWithinAt
  have hW'_cont : ContinuousOn W' {z : ℂ | 0 < z.re} :=
    ((hW_diff.deriv isOpen_re_pos).continuousOn).congr fun z hz => (hhol z hz).deriv.symm
  have hF'm : AEStronglyMeasurable
      (fun y : ℝ => (y : ℂ) ^ w * (W' (A₀ * (y : ℂ)) * (y : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ w * (W' (A₀ * (y : ℂ)) * (y : ℂ)))
        (Set.Ioi 1) := by
      refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ Complex.continuous_ofReal.continuousOn)
      · refine continuousOn_of_forall_continuousAt fun y hy => ?_
        exact Complex.continuousAt_ofReal_cpow_const y w (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp hy])))
      · refine hW'_cont.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) ?_
        intro y hy
        change 0 < (A₀ * (y : ℂ)).re
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_pos hA₀ (by linarith [Set.mem_Ioi.mp hy])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_bd : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ A ∈ Metric.ball A₀ r,
      ‖(y : ℂ) ^ w * (W' (A * (y : ℂ)) * (y : ℂ))‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy A hA
    have hy1 : 1 < y := Set.mem_Ioi.mp hy
    have hy0 : 0 < y := by linarith
    have hre : r ≤ (A * (y : ℂ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact le_trans (hball_re A hA) (le_mul_of_one_le_right (le_trans hr.le (hball_re A hA)) hy1.le)
    have hWy := (hbd _ hre).2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hWy
    have hWy' : ‖W' (A * (y : ℂ))‖ ≤ M * Real.exp (-(α * r) * y) := by
      refine hWy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
      have h1 : α * r * y ≤ α * A.re * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hball_re A hA) hα.le) hy0.le
      linarith
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy0]
    calc y ^ w.re * (‖W' (A * (y : ℂ))‖ * y)
        = (y ^ w.re * y) * ‖W' (A * (y : ℂ))‖ := by ring
      _ = y ^ (w.re + 1) * ‖W' (A * (y : ℂ))‖ := by rw [← Real.rpow_add_one hy0.ne']
      _ ≤ y ^ (w.re + 1) * (M * Real.exp (-(α * r) * y)) := mul_le_mul_of_nonneg_left hWy' (by positivity)
      _ = bound y := by dsimp only [bound]; ring
  have hdiff : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ A ∈ Metric.ball A₀ r,
      HasDerivAt (fun A' : ℂ => (y : ℂ) ^ w * W (A' * (y : ℂ)))
        ((y : ℂ) ^ w * (W' (A * (y : ℂ)) * (y : ℂ))) A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy A hA
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have hre : 0 < (A * (y : ℂ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos (lt_of_lt_of_le hr (hball_re A hA)) hy0
    have hA_d : HasDerivAt (fun A' : ℂ => A' * (y : ℂ)) (y : ℂ) A := by
      simpa using (hasDerivAt_id A).mul_const (y : ℂ)
    exact ((hhol _ hre).comp A hA_d).const_mul ((y : ℂ) ^ w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds A₀ hr)
    hFm hF0 hF'm hF'_bd hbd_int hdiff).2.differentiableAt

theorem differentiable_int_cpow_mul_W_one
    (W W' : ℂ → ℂ)
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re)) :
    Differentiable ℂ (fun w : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ w * W ((1 : ℂ) * (y : ℂ))) := by
  intro w₀
  obtain ⟨M, α, hM, hα, hbd⟩ := hdec 1 zero_lt_one
  let bound : ℝ → ℝ := fun y => M * (y ^ (w₀.re + 2) * Real.exp (-α * y))
  have hbd_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_rpow_exp_neg_Ioi (w₀.re + 2) hα).const_mul M
  have hFm : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
      (fun y : ℝ => (y : ℂ) ^ w * W ((1 : ℂ) * (y : ℂ))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Filter.Eventually.of_forall fun w =>
      (integrable_W_branch hhol hdec (by norm_num : 0 < (1 : ℂ).re) w).aestronglyMeasurable
  have hF0 : Integrable (fun y : ℝ => (y : ℂ) ^ w₀ * W ((1 : ℂ) * (y : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    integrable_W_branch hhol hdec (by norm_num : 0 < (1 : ℂ).re) w₀
  have hF'm : AEStronglyMeasurable
      (fun y : ℝ => (y : ℂ) ^ w₀ * Complex.log (y : ℂ) * W ((1 : ℂ) * (y : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn
        (fun y : ℝ => (y : ℂ) ^ w₀ * Complex.log (y : ℂ) * W ((1 : ℂ) * (y : ℂ))) (Set.Ioi 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · refine continuousOn_of_forall_continuousAt fun y hy => ?_
        exact Complex.continuousAt_ofReal_cpow_const y w₀ (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp hy])))
      · refine ContinuousOn.congr
          (Complex.continuous_ofReal.continuousOn.comp
            (Real.continuousOn_log.mono fun y (hy : y ∈ Set.Ioi (1 : ℝ)) =>
              ne_of_gt (by linarith [Set.mem_Ioi.mp hy]))
            fun _ _ => Set.mem_univ _)
          fun y (hy : y ∈ Set.Ioi (1 : ℝ)) => (Complex.ofReal_log (by linarith [Set.mem_Ioi.mp hy])).symm
      · have hW_cont : ContinuousOn W {z : ℂ | 0 < z.re} :=
          fun z hz => (hhol z hz).continuousAt.continuousWithinAt
        refine hW_cont.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun y hy => ?_
        change 0 < ((1 : ℂ) * (y : ℂ)).re
        simp; linarith [Set.mem_Ioi.mp hy]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_bd : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ w ∈ Metric.ball w₀ 1,
      ‖(y : ℂ) ^ w * Complex.log (y : ℂ) * W ((1 : ℂ) * (y : ℂ))‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy w hw
    have hy1 : 1 < y := Set.mem_Ioi.mp hy
    have hy0 : 0 < y := by linarith
    have hw_re : w.re ≤ w₀.re + 1 := by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (w - w₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hw))
      rw [Complex.sub_re] at hd; linarith
    have hlog_le : ‖Complex.log (y : ℂ)‖ ≤ y := by
      rw [← Complex.ofReal_log hy0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1.le)]
      exact (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hW_bd : ‖W ((1 : ℂ) * (y : ℂ))‖ ≤ M * Real.exp (-α * y) := by
      simpa only [one_mul, Complex.ofReal_re] using (hbd ((1 : ℂ) * (y : ℂ)) (by simp; linarith)).1
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    calc y ^ w.re * ‖Complex.log (y : ℂ)‖ * ‖W ((1 : ℂ) * (y : ℂ))‖
        ≤ y ^ w.re * y * (M * Real.exp (-α * y)) := by gcongr
      _ = M * (y ^ (w.re + 1) * Real.exp (-α * y)) := by rw [← Real.rpow_add_one hy0.ne']; ring
      _ ≤ bound y := by
        dsimp only [bound]
        have hpow : y ^ (w.re + 1) ≤ y ^ (w₀.re + 2) :=
          Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hM
  have hdiff : ∀ᵐ (y : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ w ∈ Metric.ball w₀ 1,
      HasDerivAt (fun w' : ℂ => (y : ℂ) ^ w' * W ((1 : ℂ) * (y : ℂ)))
        ((y : ℂ) ^ w * Complex.log (y : ℂ) * W ((1 : ℂ) * (y : ℂ))) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy w _
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    simp only [one_mul]
    exact ((HasDerivAt.const_cpow (hasDerivAt_id' w) (Or.inl hyc)).mul_const (W (y : ℂ))).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ zero_lt_one)
    hFm hF0 hF'm hF'_bd hbd_int hdiff).2.differentiableAt

theorem differentiable_int_cpow_mul_W
    (W W' : ℂ → ℂ)
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re)) :
    Differentiable ℂ (fun s : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) * W (1 * (y : ℂ))) ∧
    Differentiable ℂ (fun s : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / 1)) := by
  have hgen := differentiable_int_cpow_mul_W_one W W' hhol hdec
  refine ⟨hgen.comp (differentiable_id.sub (differentiable_const 1)), ?_⟩
  have hdiv1 : ∀ y : ℝ, (y : ℂ) / 1 = (1 : ℂ) * (y : ℂ) := fun y => by simp
  simp_rw [hdiv1]
  exact hgen.comp differentiable_neg

/-- **Universal Weight-1 Complex Gamma Anchor Theorem (`0 < A.re`):**
    Proves global holomorphy on `{0 < A.re}`, Analytic-Identity-Theorem lift of real-ray
    invariance to all complex `0 < A.re`, exact `HasDerivAt ... 0 A` (`∂_A ≡ 0`), and
    entirety in `s`. -/
theorem weightOneXiAnchor_invariance_and_deriv_zero
    (W W' : ℂ → ℂ) (c : ℂ)
    (hhol : ∀ z : ℂ, 0 < z.re → HasDerivAt W (W' z) z)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ∀ z : ℂ, δ ≤ z.re → ‖W z‖ ≤ M * Real.exp (-α * z.re) ∧ ‖W' z‖ ≤ M * Real.exp (-α * z.re))
    (hinv : ∀ t : ℝ, 0 < t → W (1 / (t : ℂ)) = (t : ℂ) * W (t : ℂ) + c * ((t : ℂ) - 1)) :
    (∀ s : ℂ, DifferentiableOn ℂ (weightOneXiAnchor W c s) {A : ℂ | 0 < A.re}) ∧
    (∀ s A : ℂ, 0 < A.re → weightOneXiAnchor W c s A = weightOneXiAnchor W c s 1) ∧
    (∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => weightOneXiAnchor W c s A') 0 A) ∧
    (∀ s A : ℂ, s ≠ 0 → s ≠ 1 → 0 < A.re →
      weightOneLambdaAnchor W c s A = weightOneLambdaAnchor W c s 1 ∧
      HasDerivAt (fun A' => weightOneLambdaAnchor W c s A') 0 A) ∧
    Differentiable ℂ (fun s : ℂ => weightOneXiAnchor W c s 1) := by
  have hdiff_A : ∀ s : ℂ, DifferentiableOn ℂ (weightOneXiAnchor W c s) {A : ℂ | 0 < A.re} := by
    intro s A hA
    refine DifferentiableAt.differentiableWithinAt ?_
    have hAs : A ∈ Complex.slitPlane := rightHalfPlane_mem_slitPlane hA
    have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
    have hAs1 : DifferentiableAt ℂ (fun z : ℂ => z ^ s) A := (differentiableAt_id).cpow_const hAs
    have hAs2 : DifferentiableAt ℂ (fun z : ℂ => z ^ (s - 1)) A := (differentiableAt_id).cpow_const hAs
    have hup := differentiableAt_int_W_mul W W' hhol hdec (s - 1) hA
    have hlow_comp := (differentiableAt_int_W_mul W W' hhol hdec (-s) (rightHalfPlane_inv_re_pos hA)).comp A
      ((differentiableAt_const (1 : ℂ)).div differentiableAt_id hAne)
    have hlow : DifferentiableAt ℂ
        (fun z : ℂ => ∫ y in Set.Ioi (1 : ℝ), (y : ℂ) ^ (-s) * W ((y : ℂ) / z)) A := by
      refine hlow_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [one_div_mul_eq_div]
    unfold weightOneXiAnchor
    exact ((differentiableAt_const _).mul ((hAs1.mul hup).add (hAs2.mul hlow))).add
      ((differentiableAt_const c).mul (((differentiableAt_const _).mul hAs1).add
        ((differentiableAt_const _).mul hAs2)))
  have heq_const : ∀ s A : ℂ, 0 < A.re → weightOneXiAnchor W c s A = weightOneXiAnchor W c s 1 := by
    intro s A hA
    have han : AnalyticOnNhd ℂ (weightOneXiAnchor W c s) {z : ℂ | 0 < z.re} :=
      (hdiff_A s).analyticOnNhd isOpen_re_pos
    have han_c : AnalyticOnNhd ℂ (fun _ : ℂ => weightOneXiAnchor W c s 1) {z : ℂ | 0 < z.re} :=
      analyticOnNhd_const
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), weightOneXiAnchor W c s z = weightOneXiAnchor W c s 1 :=
      frequently_real_gt_one_nhdsWithin_one.mono fun z ⟨a, ha1, heq⟩ =>
        heq ▸ weightOneXiAnchor_real_ray_gt_one W W' c hhol hdec hinv s ha1
    exact han.eqOn_of_preconnected_of_frequently_eq han_c isPreconnected_re_pos
      (by norm_num : (0 : ℝ) < (1 : ℂ).re) hfreq hA
  have hderiv0 : ∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => weightOneXiAnchor W c s A') 0 A := by
    intro s A hA
    have hev : (fun A' => weightOneXiAnchor W c s A') =ᶠ[𝓝 A] (fun _ => weightOneXiAnchor W c s 1) :=
      (isOpen_re_pos.eventually_mem hA).mono fun A' hA' => heq_const s A' hA'
    exact (hasDerivAt_const A (weightOneXiAnchor W c s 1)).congr_of_eventuallyEq hev
  have hlam : ∀ s A : ℂ, s ≠ 0 → s ≠ 1 → 0 < A.re →
      weightOneLambdaAnchor W c s A = weightOneLambdaAnchor W c s 1 ∧
      HasDerivAt (fun A' => weightOneLambdaAnchor W c s A') 0 A := by
    intro s A hs0 hs1 hA
    have hprod_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hL_eq : ∀ z : ℂ, weightOneLambdaAnchor W c s z = (s * (s - 1))⁻¹ * weightOneXiAnchor W c s z := fun z => by
      rw [weightOneXiAnchor_eq_mul_lambda W c hs0 hs1 z, inv_mul_cancel_left₀ hprod_ne]
    refine ⟨?_, ?_⟩
    · rw [hL_eq A, hL_eq 1, heq_const s A hA]
    · have h0 := ((hderiv0 s A hA).const_mul (s * (s - 1))⁻¹).congr_deriv (mul_zero _)
      simpa only [← hL_eq] using h0
  have hent_s : Differentiable ℂ (fun s : ℂ => weightOneXiAnchor W c s 1) := by
    have hints := differentiable_int_cpow_mul_W W W' hhol hdec
    unfold weightOneXiAnchor
    intro s
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) ^ z) s := by
      simp only [Complex.one_cpow]; exact differentiableAt_const 1
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) ^ (z - 1)) s := by
      simp only [Complex.one_cpow]; exact differentiableAt_const 1
    have hlin : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))
    refine (hlin.mul ((h1.mul (hints.1 s)).add (h2.mul (hints.2 s)))).add ?_
    exact (differentiableAt_const c).mul
      ((((differentiableAt_const 1).sub differentiableAt_id).mul h1).add (differentiableAt_id.mul h2))
  exact ⟨hdiff_A, heq_const, hderiv0, hlam, hent_s⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine
