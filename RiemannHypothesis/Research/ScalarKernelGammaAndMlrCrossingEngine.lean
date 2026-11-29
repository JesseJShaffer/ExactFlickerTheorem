module

public import RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

@[expose] public section

/-!
# Scalar Kernel Gamma-Weight, Strict MLR & Ratio Antitonicity Engine (`GRH50a` Base)
Core analytic engine for `ScalarKernelPointToRayPropagationAndJKRecurrence`:
`scalarKernelF`, `tonelli_conv_Ioi`, `setIntegral_Ioi_pos_of_sub`, strict MLR, ratio antitonicity,
`x^{-2}` decay, small-`x` exceedance, and unique crossing `x_m` (`GRH50a.1`). -/

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine

open MeasureTheory Filter Set Topology
open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

noncomputable def scalarKernelF (k : ℕ) (x : ℝ) : ℝ := iterErfcR k (Real.sqrt x)

lemma sqrt_mul_exp_half {x t : ℝ} (hx : 0 ≤ x) : Real.sqrt (x * Real.exp t) = Real.sqrt x * Real.exp (t / 2) := by
  have he : Real.exp t = (Real.exp (t / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [Real.sqrt_mul hx, he, Real.sqrt_sq (Real.exp_pos _).le]

lemma scalarKernelF_step {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    scalarKernelF (k + 1) x = ∫ t in Set.Ioi (0 : ℝ), scalarKernelF k (x * Real.exp t) := by
  unfold scalarKernelF
  rw [show iterErfcR (k + 1) (Real.sqrt x) = ∫ t in Set.Ioi (0 : ℝ), iterErfcR k (Real.sqrt x * Real.exp (t / 2)) from rfl]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [sqrt_mul_exp_half hx]

lemma scalarKernelF_nonneg {k : ℕ} {x : ℝ} (hx : 0 < x) : 0 ≤ scalarKernelF k x :=
  (iterErfcR_nonneg_cont_exp_bound_and_logStep k).1 (Real.sqrt x) (Real.sqrt_pos.mpr hx)

lemma scalarKernelF_continuousOn {k : ℕ} : ContinuousOn (scalarKernelF k) (Set.Ioi 0) :=
  (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.1.comp
    Real.continuous_sqrt.continuousOn (fun _ hx => Real.sqrt_pos.mpr hx)

lemma integrableOn_exp_neg_mul_sq {a r : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ => Real.exp (-a * z ^ 2)) (Set.Ioi r) := by
  have hIoi0 : IntegrableOn (fun z : ℝ => Real.exp (-a * z ^ 2)) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (Real.exp a)).mono'
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z _ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (z - 1 / 2)])
  by_cases hr : 0 ≤ r
  · exact hIoi0.mono_set (Set.Ioi_subset_Ioi hr)
  · have hIoc : IntegrableOn (fun z : ℝ => Real.exp (-a * z ^ 2)) (Set.Ioc r 0) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact (hIoc.union hIoi0).mono_set fun z hz => by
      by_cases hz0 : z ≤ 0; exact Or.inl ⟨Set.mem_Ioi.mp hz, hz0⟩; exact Or.inr (lt_of_not_ge hz0)

lemma setIntegral_Ioi_pos_of_sub {g : ℝ → ℝ} {a b c η : ℝ}
    (hg_int : IntegrableOn g (Set.Ioi a)) (hg_nn : ∀ x ∈ Set.Ioi a, 0 ≤ g x)
    (hab : a ≤ b) (hbc : b < c) (hη : 0 < η) (hlo : ∀ x ∈ Set.Ioc b c, η ≤ g x) :
    0 < ∫ x in Set.Ioi a, g x := by
  have hIoc_sub : Set.Ioc b c ⊆ Set.Ioi a := fun _ hx => lt_of_le_of_lt hab hx.1
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hg_int.mono_set hIoc_sub)
    measurableSet_Ioc hlo
  have h2 := setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)
    (Eventually.of_forall fun _ hx => hIoc_sub hx)
  have hconst : (∫ _ in Set.Ioc b c, η) = (c - b) * η := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hbc.le]
  linarith [mul_pos (sub_pos.mpr hbc) hη]

private lemma integrableOn_rpow_nat_mul_exp {k : ℕ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-x * t)) (Set.Ioi 0) := by
  let C : ℝ := (2 / x) ^ k * (Nat.factorial k : ℝ)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul C).mono'
    ((continuous_id.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le)]
  have h1 : ((x / 2) * t) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((x / 2) * t) :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp ((x / 2) * t) (by positivity) k)).trans_eq (mul_comm _ _)
  have h2 : t ^ k ≤ C * Real.exp ((x / 2) * t) := by
    have hmul : (2 / x) ^ k * ((x / 2) * t) ^ k = t ^ k := by rw [← mul_pow]; congr 1; field_simp [hx.ne']
    calc t ^ k = (2 / x) ^ k * ((x / 2) * t) ^ k := hmul.symm
      _ ≤ C * Real.exp ((x / 2) * t) := by
          dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc t ^ k * Real.exp (-x * t) ≤ (C * Real.exp ((x / 2) * t)) * Real.exp (-x * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = C * Real.exp (-(x / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma erfcR_eq_shift (a : ℝ) :
    erfcR a = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) := by
  unfold erfcR
  have hsub : (fun y : ℝ => a + y) '' Set.Ioi 0 = Set.Ioi a := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨_, _, he⟩ => by linarith, fun ht => ⟨t - a, by linarith, by ring⟩⟩
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := fun y : ℝ => a + y) (f' := fun _ => (1 : ℝ)) (g := fun t : ℝ => Real.exp (-(t ^ 2))) measurableSet_Ioi
    (fun y _ => ((hasDerivAt_id y).const_add a).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)
  rw [hsub] at himg
  have hrew : (∫ x in Set.Ioi (0 : ℝ), |(1 : ℝ)| • Real.exp (-((a + x) ^ 2))) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp
  rw [himg, hrew]

private lemma scalarKernelF_0_shift_le {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    scalarKernelF 0 (x * Real.exp s) ≤ Real.exp (-x * s) * scalarKernelF 0 x := by
  unfold scalarKernelF iterErfcR
  rw [erfcR_eq_shift (Real.sqrt (x * Real.exp s)), erfcR_eq_shift (Real.sqrt x)]
  have hpi : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  have hx1_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hx2_sq : (Real.sqrt (x * Real.exp s)) ^ 2 = x * Real.exp s := Real.sq_sqrt (mul_pos hx (Real.exp_pos s)).le
  have ha_le : Real.sqrt x ≤ Real.sqrt (x * Real.exp s) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hx.le (Real.one_le_exp hs))
  have hexp_s : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-((Real.sqrt x + y) ^ 2))) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp (-x) * Real.exp 1)).mono'
      (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hx1_sq, sq_nonneg (y - 1 / 2), mul_nonneg (Real.sqrt_nonneg x) (Set.mem_Ioi.mp hy).le])
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt (x * Real.exp s) + y) ^ 2)) ≤
      Real.exp (-x * s) * Real.exp (-((Real.sqrt x + y) ^ 2)) := fun y hy => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      nlinarith [hx1_sq, hx2_sq, mul_le_mul_of_nonneg_right ha_le (Set.mem_Ioi.mp hy).le,
        show x + x * s ≤ x * Real.exp s by nlinarith])
  have hint2 : IntegrableOn (fun y : ℝ => Real.exp (-((Real.sqrt (x * Real.exp s) + y) ^ 2))) (Set.Ioi 0) :=
    (hint1.const_mul (Real.exp (-x * s))).mono'
      (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt y hy)
  have hmono : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt (x * Real.exp s) + y) ^ 2))) ≤
      Real.exp (-x * s) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt x + y) ^ 2)) := by
    rw [← integral_const_mul]; exact setIntegral_mono_on hint2 (hint1.const_mul _) measurableSet_Ioi hpt
  calc (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt (x * Real.exp s) + y) ^ 2))
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-x * s) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt x + y) ^ 2))) :=
        mul_le_mul_of_nonneg_left hmono hpi.le
    _ = Real.exp (-x * s) * ((2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((Real.sqrt x + y) ^ 2))) := by ring

lemma scalarKernelF_integrableOn {k : ℕ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => scalarKernelF k (x * Real.exp t)) (Set.Ioi 0) := by
  have hbd : ∀ t ∈ Set.Ioi (0 : ℝ), ‖scalarKernelF k (x * Real.exp t)‖ ≤
      ((2 / Real.sqrt Real.pi) * Real.exp 1 / (Real.sqrt x) ^ (2 * k)) * Real.exp (-x * t) := fun t ht => by
    have hxet : 0 < x * Real.exp t := mul_pos hx (Real.exp_pos t)
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarKernelF_nonneg hxet)]
    have hraw := (iterErfcR_nonneg_cont_exp_bound_and_logStep k).2.2.1
      (Real.sqrt (x * Real.exp t)) (Real.sqrt_pos.mpr hxet)
    have hpow_ge : (Real.sqrt x) ^ (2 * k) ≤ (Real.sqrt (x * Real.exp t)) ^ (2 * k) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg x)
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right hx.le (Real.one_le_exp (Set.mem_Ioi.mp ht).le))) _
    have hsq : (Real.sqrt (x * Real.exp t)) ^ 2 = x * Real.exp t := Real.sq_sqrt hxet.le
    have hexp_sq : x * t ≤ x * Real.exp t := by nlinarith [Real.add_one_le_exp t]
    exact hraw.trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
      (pow_pos (Real.sqrt_pos.mpr hx) _) hpow_ge) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => scalarKernelF k (x * Real.exp t))
      (volume.restrict (Set.Ioi 0)) :=
    (scalarKernelF_continuousOn.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
      (fun t _ => mul_pos hx (Real.exp_pos t))).aestronglyMeasurable measurableSet_Ioi
  exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).const_mul _).mono' hmeas
    ((ae_restrict_mem measurableSet_Ioi).mono hbd)

private lemma scalarKernelF_shift_le (k : ℕ) {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    scalarKernelF k (x * Real.exp s) ≤ Real.exp (-x * s) * scalarKernelF k x := by
  induction k generalizing x with
  | zero => exact scalarKernelF_0_shift_le hx hs
  | succ k ih =>
    rw [scalarKernelF_step (mul_pos hx (Real.exp_pos s)).le, scalarKernelF_step hx.le, ← integral_const_mul]
    refine setIntegral_mono_on (scalarKernelF_integrableOn (mul_pos hx (Real.exp_pos s)))
      ((scalarKernelF_integrableOn hx).const_mul (Real.exp (-x * s))) measurableSet_Ioi fun t ht => ?_
    have hxet : 0 < x * Real.exp t := mul_pos hx (Real.exp_pos t)
    rw [show x * Real.exp s * Real.exp t = x * Real.exp t * Real.exp s by ring]
    have hexp_le : Real.exp (-(x * Real.exp t) * s) ≤ Real.exp (-x * s) :=
      Real.exp_le_exp.mpr (by nlinarith [le_mul_of_one_le_right hx.le (Real.one_le_exp (Set.mem_Ioi.mp ht).le)])
    exact (ih hxet).trans (mul_le_mul_of_nonneg_right hexp_le (scalarKernelF_nonneg hxet))

lemma scalarKernelF_antitone (k : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    scalarKernelF k x₂ ≤ scalarKernelF k x₁ := by
  induction k generalizing x₁ x₂ with
  | zero =>
    unfold scalarKernelF iterErfcR erfcR
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_set
      (by simpa [neg_one_mul] using integrableOn_exp_neg_mul_sq one_pos (r := Real.sqrt x₁))
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hz => lt_of_le_of_lt (Real.sqrt_le_sqrt hle) hz)
  | succ k ih =>
    have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
    rw [scalarKernelF_step hx₂.le, scalarKernelF_step hx₁.le]
    refine setIntegral_mono_on (scalarKernelF_integrableOn hx₂) (scalarKernelF_integrableOn hx₁)
      measurableSet_Ioi fun t _ => ih (mul_pos hx₁ (Real.exp_pos t))
        (mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le)

lemma scalarKernelF_pos {k : ℕ} {x : ℝ} (hx : 0 < x) : 0 < scalarKernelF k x := by
  induction k generalizing x with
  | zero =>
    unfold scalarKernelF iterErfcR erfcR
    refine mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)) ?_
    exact setIntegral_Ioi_pos_of_sub
      (by simpa [neg_one_mul] using integrableOn_exp_neg_mul_sq one_pos (r := Real.sqrt x))
      (fun _ _ => (Real.exp_pos _).le) le_rfl (lt_add_one _) (Real.exp_pos (-((Real.sqrt x + 1) ^ 2)))
      fun t ht => Real.exp_le_exp.mpr (by
        have hsq : t ^ 2 ≤ (Real.sqrt x + 1) ^ 2 :=
          pow_le_pow_left₀ (le_trans (Real.sqrt_nonneg x) ht.1.le) ht.2 2
        linarith)
  | succ k ih =>
    rw [scalarKernelF_step hx.le]
    exact setIntegral_Ioi_pos_of_sub (scalarKernelF_integrableOn hx)
      (fun t _ => scalarKernelF_nonneg (mul_pos hx (Real.exp_pos t)))
      le_rfl zero_lt_one (ih (mul_pos hx (Real.exp_pos 1)))
      fun t ht => scalarKernelF_antitone k (mul_pos hx (Real.exp_pos t))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx.le)

lemma tonelli_conv_Ioi (f : ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hf_int : Integrable ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ => f p.1 p.2)) (volume.prod volume)) :
    (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f u t) =
      ∫ s in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) s, f u (s - u) := by
  let S_prod : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let T_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  let F : ℝ × ℝ → ℝ := S_prod.indicator (fun p : ℝ × ℝ => f p.1 p.2)
  let G : ℝ × ℝ → ℝ := T_tri.indicator (fun p : ℝ × ℝ => f p.1 (p.2 - p.1))
  let F2 : ℝ → ℝ → ℝ := fun u t => F (u, t)
  let G2 : ℝ → ℝ → ℝ := fun u s => G (u, s)
  have hS_meas : MeasurableSet S_prod := measurableSet_Ioi.prod measurableSet_Ioi
  have hT_meas : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS_meas).mpr (hf_cont.aestronglyMeasurable hS_meas)
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 (p.2 - p.1)) T_tri :=
    hf_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).continuousOn
      (fun p hp => ⟨hp.1, sub_pos.mpr hp.2⟩)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hT_meas).mpr (hG_cont.aestronglyMeasurable hT_meas)
  have hFG_eq : ∀ u t : ℝ, F (u, t) = G (u, t + u) := fun u t => by
    by_cases h1 : (u, t) ∈ S_prod
    · have h2 : (u, t + u) ∈ T_tri := ⟨h1.1, by linarith [Set.mem_Ioi.mp h1.2]⟩
      dsimp only [F, G]; rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
    · have h2 : (u, t + u) ∉ T_tri := fun h => h1 ⟨h.1, Set.mem_Ioi.mpr (by linarith [h.2])⟩
      dsimp only [F, G]; rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hF2_eq : Function.uncurry F2 = F := by ext ⟨_, _⟩; rfl
  have hG2_eq : Function.uncurry G2 = G := by ext ⟨_, _⟩; rfl
  have hF2_prod : Integrable (Function.uncurry F2) (volume.prod volume) := hF2_eq.symm ▸ hf_int
  have hG2_prod : Integrable (Function.uncurry G2) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff (hG2_eq.symm ▸ hG_meas)]
    have hFs := (MeasureTheory.integrable_prod_iff (hF2_eq.symm ▸ hF_meas)).mp hF2_prod
    refine ⟨hFs.1.mono fun u hu => (hu.comp_sub_right u).congr (Eventually.of_forall fun s => ?_), ?_⟩
    · dsimp only [Function.uncurry, F2, G2]; rw [hFG_eq u (s - u)]; simp
    · refine hFs.2.congr (Eventually.of_forall fun u => ?_)
      dsimp only [Function.uncurry, F2, G2]
      rw [← MeasureTheory.integral_add_right_eq_self (fun t : ℝ => ‖G (u, t)‖) u]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hFG_eq u t])
  have hleft : (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f u t) = ∫ u : ℝ, ∫ t : ℝ, F2 u t := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ), (∫ t in Set.Ioi (0 : ℝ), f u t) = ∫ t : ℝ, F2 u t := fun u hu => by
      have hind : (Set.Ioi (0 : ℝ)).indicator (f u) = fun t : ℝ => F2 u t := by
        ext t; by_cases ht : 0 < t <;> simp [F2, F, S_prod, ht, Set.mem_Ioi.mp hu]
      rw [← hind, integral_indicator measurableSet_Ioi]
    have houter : (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => ∫ t : ℝ, F2 u t) = fun u : ℝ => ∫ t : ℝ, F2 u t := by
      ext u; dsimp only [Set.indicator, Set.mem_Ioi]; split_ifs with hu
      · rfl
      · have hz : ∀ t : ℝ, F2 u t = 0 := fun t => Set.indicator_of_notMem (fun (h : (u, t) ∈ S_prod) => hu h.1) _
        rw [integral_congr_ae (Eventually.of_forall hz), integral_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_indicator measurableSet_Ioi, houter]
  have hmid : (∫ t : ℝ, ∫ u : ℝ, F2 u t) = ∫ t : ℝ, ∫ s : ℝ, G2 t s := by
    refine (MeasureTheory.integral_integral_swap hF2_prod).symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    dsimp only [F2, G2]; rw [← MeasureTheory.integral_add_right_eq_self (fun s : ℝ => G (u, s)) u]
    exact integral_congr_ae (Eventually.of_forall fun t => hFG_eq u t)
  have hright : (∫ s : ℝ, ∫ u : ℝ, G2 u s) = ∫ s in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) s, f u (s - u) := by
    have houter : (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => ∫ u : ℝ, G2 u s) = fun s : ℝ => ∫ u : ℝ, G2 u s := by
      ext s; dsimp only [Set.indicator, Set.mem_Ioi]; split_ifs with hs
      · rfl
      · have hz : ∀ u : ℝ, G2 u s = 0 := fun u => Set.indicator_of_notMem (fun (h : (u, s) ∈ T_tri) => hs (lt_trans h.1 h.2)) _
        rw [integral_congr_ae (Eventually.of_forall hz), integral_zero]
    rw [← houter, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hind : (fun u : ℝ => G2 u s) = (Set.Ioo (0 : ℝ) s).indicator (fun u : ℝ => f u (s - u)) := by
      ext u; dsimp only [G2, G, T_tri, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioo]; rfl
    rw [hind, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact hleft.trans ((MeasureTheory.integral_integral_swap hF2_prod).trans
    (hmid.trans ((MeasureTheory.integral_integral_swap hG2_prod).trans hright)))

private lemma scalarKernelF_gamma_integrableOn {k : ℕ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ k * scalarKernelF 0 (x * Real.exp t)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ k * scalarKernelF 0 (x * Real.exp t))
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_id.pow k).continuousOn.mul
      (scalarKernelF_continuousOn.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
        (fun t _ => mul_pos hx (Real.exp_pos t)))).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_rpow_nat_mul_exp (k := k) hx).const_mul (scalarKernelF 0 x)).mono' hmeas
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _)
    (scalarKernelF_nonneg (mul_pos hx (Real.exp_pos t))))]
  calc t ^ k * scalarKernelF 0 (x * Real.exp t)
      ≤ t ^ k * (Real.exp (-x * t) * scalarKernelF 0 x) :=
        mul_le_mul_of_nonneg_left (scalarKernelF_0_shift_le hx ht0) (pow_nonneg ht0 _)
    _ = scalarKernelF 0 x * (t ^ k * Real.exp (-x * t)) := by ring

private lemma scalarKernelF_gamma_integral (k : ℕ) {x : ℝ} (hx : 0 < x) :
    scalarKernelF (k + 1) x = (1 / (Nat.factorial k : ℝ)) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, scalarKernelF_step hx.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  | succ k ih =>
    rw [scalarKernelF_step hx.le]
    have hrew : (∫ u in Set.Ioi (0 : ℝ), scalarKernelF (k + 1) (x * Real.exp u)) =
        (1 / (Nat.factorial k : ℝ)) * ∫ u in Set.Ioi (0 : ℝ),
          ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp (u + t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [ih (mul_pos hx (Real.exp_pos u))]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp only [Real.exp_add, mul_assoc]
    rw [hrew]
    let f : ℝ → ℝ → ℝ := fun u t => t ^ k * scalarKernelF 0 (x * Real.exp (u + t))
    let S_prod : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
    have hS_meas : MeasurableSet S_prod := measurableSet_Ioi.prod measurableSet_Ioi
    have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S_prod :=
      (continuous_snd.pow k).continuousOn.mul
        (scalarKernelF_continuousOn.comp
          (continuousOn_const.mul (Real.continuous_exp.comp (continuous_fst.add continuous_snd)).continuousOn)
          (fun _ _ => mul_pos hx (Real.exp_pos _)))
    have hg1 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ => Real.exp (-x * u)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).integrable_indicator measurableSet_Ioi
    have hg2 : Integrable ((Set.Ioi (0 : ℝ)).indicator
        fun t : ℝ => scalarKernelF 0 x * (t ^ k * Real.exp (-x * t))) :=
      IntegrableOn.integrable_indicator
        ((integrableOn_rpow_nat_mul_exp (k := k) hx).const_mul (scalarKernelF 0 x)) measurableSet_Ioi
    have hf_int : Integrable (S_prod.indicator (fun p : ℝ × ℝ => f p.1 p.2)) (volume.prod volume) := by
      refine (hg1.mul_prod hg2).mono ((aestronglyMeasurable_indicator_iff hS_meas).mpr
        (hf_cont.aestronglyMeasurable hS_meas)) (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ S_prod
      · have hp1 : 0 < p.1 := Set.mem_Ioi.mp hp.1
        have hp2 : 0 < p.2 := Set.mem_Ioi.mp hp.2
        have hnn : 0 ≤ f p.1 p.2 :=
          mul_nonneg (pow_nonneg hp2.le _) (scalarKernelF_nonneg (mul_pos hx (Real.exp_pos _)))
        have h1 : Real.exp (-x * p.1) * (scalarKernelF 0 x * (p.2 ^ k * Real.exp (-x * p.2))) =
            scalarKernelF 0 x * (p.2 ^ k * Real.exp (-x * (p.1 + p.2))) := by
          rw [show -x * (p.1 + p.2) = -x * p.1 + -x * p.2 by ring, Real.exp_add]; ring
        have hbd : f p.1 p.2 ≤ scalarKernelF 0 x * (p.2 ^ k * Real.exp (-x * (p.1 + p.2))) := by
          calc p.2 ^ k * scalarKernelF 0 (x * Real.exp (p.1 + p.2))
              ≤ p.2 ^ k * (Real.exp (-x * (p.1 + p.2)) * scalarKernelF 0 x) :=
                mul_le_mul_of_nonneg_left (scalarKernelF_0_shift_le hx (add_pos hp1 hp2).le) (pow_nonneg hp2.le _)
            _ = scalarKernelF 0 x * (p.2 ^ k * Real.exp (-x * (p.1 + p.2))) := by ring
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
          Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (scalarKernelF_pos (k := 0) hx).le
            (mul_nonneg (pow_nonneg hp2.le _) (Real.exp_pos _).le))), h1]
        exact hbd
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    rw [tonelli_conv_Ioi f hf_cont hf_int]
    have hinner : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ u in Set.Ioc (0 : ℝ) s, f u (s - u)) =
          (s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * scalarKernelF 0 (x * Real.exp s) := fun s hs => by
      have hs0 : 0 < s := Set.mem_Ioi.mp hs
      have hpull : (∫ u in Set.Ioc (0 : ℝ) s, (s - u) ^ k * scalarKernelF 0 (x * Real.exp s)) =
          scalarKernelF 0 (x * Real.exp s) * ∫ u in Set.Ioc (0 : ℝ) s, (s - u) ^ k := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by ring
      have hftc : (∫ u in Set.Ioc (0 : ℝ) s, (s - u) ^ k) = s ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
        rw [← intervalIntegral.integral_of_le hs0.le]
        have hd : ∀ u ∈ Set.uIcc 0 s,
            HasDerivAt (fun z : ℝ => -((s - z) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) ((s - u) ^ k) u := fun u _ => by
          have hpow := (((hasDerivAt_id u).const_sub s).pow (k + 1)).neg.div_const ((k + 1 : ℕ) : ℝ)
          refine hpow.congr_deriv ?_
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [Nat.add_sub_cancel]; field_simp [hk1]; rfl
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 s)]
        rw [sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, sub_zero]; ring
      have hrew_f : (∫ u in Set.Ioc (0 : ℝ) s, f u (s - u)) =
          ∫ u in Set.Ioc (0 : ℝ) s, (s - u) ^ k * scalarKernelF 0 (x * Real.exp s) :=
        setIntegral_congr_fun measurableSet_Ioc fun u _ => by
          dsimp only [f]; rw [show u + (s - u) = s by ring]
      exact hrew_f.trans (hpull.trans (by rw [hftc, mul_comm]))
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hpull : (∫ s in Set.Ioi (0 : ℝ), (s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * scalarKernelF 0 (x * Real.exp s)) =
        (1 / ((k + 1 : ℕ) : ℝ)) * ∫ s in Set.Ioi (0 : ℝ), s ^ (k + 1) * scalarKernelF 0 (x * Real.exp s) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    rw [hfac, hpull, ← mul_assoc]; congr 1; field_simp [hk_ne, hfac_ne]

private lemma erfcR_scaling_pos {a r : ℝ} (ha : 0 < a) :
    erfcR (Real.sqrt a * r) = (2 / Real.sqrt Real.pi) * Real.sqrt a *
      ∫ z in Set.Ioi r, Real.exp (-a * z ^ 2) := by
  unfold erfcR
  have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsub : (fun z : ℝ => Real.sqrt a * z) '' Set.Ioi r = Set.Ioi (Real.sqrt a * r) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨fun ⟨z, hz, hze⟩ => hze ▸ mul_lt_mul_of_pos_left hz (Real.sqrt_pos.mpr ha), fun ht => ?_⟩
    exact ⟨t / Real.sqrt a, (lt_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr (by linarith), mul_div_cancel₀ t hsq⟩
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi r) (f := fun z : ℝ => Real.sqrt a * z) (f' := fun _ => Real.sqrt a)
    (g := fun t : ℝ => Real.exp (-(t ^ 2))) measurableSet_Ioi
    (fun z _ => (((hasDerivAt_id z).const_mul (Real.sqrt a)).congr_deriv (by ring)).hasDerivWithinAt)
    (fun _ _ _ _ hxy => mul_left_cancel₀ hsq hxy)
  rw [hsub] at himg
  have hrew : (∫ x in Set.Ioi r, |Real.sqrt a| • Real.exp (-((Real.sqrt a * x) ^ 2))) =
      Real.sqrt a * ∫ z in Set.Ioi r, Real.exp (-a * z ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [smul_eq_mul, abs_of_pos (Real.sqrt_pos.mpr ha), mul_pow, Real.sq_sqrt ha.le, neg_mul]
  rw [himg, hrew]; ring

private lemma scalarKernelF_0_strictMLR {x₁ x₂ s t : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (_hs : 0 ≤ s) (hst : s < t) :
    scalarKernelF 0 (x₂ * Real.exp t) * scalarKernelF 0 (x₁ * Real.exp s) <
      scalarKernelF 0 (x₂ * Real.exp s) * scalarKernelF 0 (x₁ * Real.exp t) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  let r₁ : ℝ := Real.exp (s / 2); let r₂ : ℝ := Real.exp (t / 2)
  have hr₁ : 0 < r₁ := Real.exp_pos _; have hr₁₂ : r₁ < r₂ := Real.exp_lt_exp.mpr (by linarith)
  have hrew : ∀ (a v : ℝ), 0 < a → scalarKernelF 0 (a * Real.exp v) =
      ((2 / Real.sqrt Real.pi) * Real.sqrt a) * ∫ z in Set.Ioi (Real.exp (v / 2)), Real.exp (-a * z ^ 2) := by
    intro a v ha; unfold scalarKernelF iterErfcR; rw [sqrt_mul_exp_half ha.le, erfcR_scaling_pos ha]
  rw [hrew x₂ t hx₂, hrew x₁ s hx₁, hrew x₂ s hx₂, hrew x₁ t hx₁]
  let P : ℝ := ((2 / Real.sqrt Real.pi) * Real.sqrt x₂) * ((2 / Real.sqrt Real.pi) * Real.sqrt x₁)
  have hP : 0 < P := by positivity
  suffices hG : (∫ z in Set.Ioi r₂, Real.exp (-x₂ * z ^ 2)) * (∫ z in Set.Ioi r₁, Real.exp (-x₁ * z ^ 2)) <
      (∫ z in Set.Ioi r₁, Real.exp (-x₂ * z ^ 2)) * (∫ z in Set.Ioi r₂, Real.exp (-x₁ * z ^ 2)) by
    nlinarith [hG, hP]
  let A₁ := ∫ z in Set.Ioi r₂, Real.exp (-x₁ * z ^ 2)
  let A₂ := ∫ z in Set.Ioi r₂, Real.exp (-x₂ * z ^ 2)
  let B₁ := ∫ z in Set.Ioc r₁ r₂, Real.exp (-x₁ * z ^ 2)
  let B₂ := ∫ z in Set.Ioc r₁ r₂, Real.exp (-x₂ * z ^ 2)
  have hsplit : ∀ a : ℝ, 0 < a →
      (∫ z in Set.Ioi r₁, Real.exp (-a * z ^ 2)) =
        (∫ z in Set.Ioc r₁ r₂, Real.exp (-a * z ^ 2)) + ∫ z in Set.Ioi r₂, Real.exp (-a * z ^ 2) := fun a ha => by
    have hint := integrableOn_exp_neg_mul_sq ha (r := r₁)
    have hdisj : Disjoint (Set.Ioc r₁ r₂) (Set.Ioi r₂) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hunion : Set.Ioc r₁ r₂ ∪ Set.Ioi r₂ = Set.Ioi r₁ := Set.Ioc_union_Ioi_eq_Ioi hr₁₂.le
    rw [← hunion] at hint
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  rw [hsplit x₁ hx₁, hsplit x₂ hx₂]
  change A₂ * (B₁ + A₁) < (B₂ + A₂) * A₁
  let c : ℝ := Real.exp ((x₂ - x₁) * r₂ ^ 2)
  have hB_le : B₁ ≤ c * B₂ := by
    dsimp only [B₁, B₂]; rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_exp_neg_mul_sq hx₁ (r := r₁)).mono_set Set.Ioc_subset_Ioi_self)
      (((integrableOn_exp_neg_mul_sq hx₂ (r := r₁)).mono_set Set.Ioc_subset_Ioi_self).const_mul c)
      measurableSet_Ioc fun z hz => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (le_trans hr₁.le hz.1.le) hz.2 2, hx₁₂])
  have hB₂_pos : 0 < B₂ := by
    have hmono : (∫ _ in Set.Ioc r₁ r₂, Real.exp (-x₂ * r₂ ^ 2)) ≤ B₂ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((integrableOn_exp_neg_mul_sq hx₂ (r := r₁)).mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun z hz => Real.exp_le_exp.mpr (by
          nlinarith [pow_le_pow_left₀ (le_trans hr₁.le hz.1.le) hz.2 2])
    have hconst : (∫ _ in Set.Ioc r₁ r₂, Real.exp (-x₂ * r₂ ^ 2)) = (r₂ - r₁) * Real.exp (-x₂ * r₂ ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr₁₂.le]
    linarith [mul_pos (sub_pos.mpr hr₁₂) (Real.exp_pos (-x₂ * r₂ ^ 2))]
  have hA_lt : c * A₂ < A₁ := by
    have hint1 := integrableOn_exp_neg_mul_sq hx₁ (r := r₂)
    have hint2 := (integrableOn_exp_neg_mul_sq hx₂ (r := r₂)).const_mul c
    have hsub_pt : ∀ z ∈ Set.Ioi r₂, 0 ≤ Real.exp (-x₁ * z ^ 2) - c * Real.exp (-x₂ * z ^ 2) := fun z hz => by
      rw [sub_nonneg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le (Set.mem_Ioi.mp hz).le 2, hx₁₂])
    have hpos := setIntegral_Ioi_pos_of_sub (hint1.sub hint2) hsub_pt (by linarith : r₂ ≤ r₂ + 1)
      (by linarith : r₂ + 1 < r₂ + 2)
      (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(x₂ - x₁) < 0)))
        (Real.exp_pos (-x₁ * (r₂ + 2) ^ 2)))
      fun z hz => by
        have hdiff_sq : r₂ ^ 2 + 1 ≤ z ^ 2 := by nlinarith [hz.1, Real.exp_pos (t / 2)]
        have hc_z : c * Real.exp (-x₂ * z ^ 2) ≤ Real.exp (-(x₂ - x₁)) * Real.exp (-x₁ * z ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hdiff_sq, hx₁₂])
        have hdiff_le : Real.exp (-x₁ * (r₂ + 2) ^ 2) ≤ Real.exp (-x₁ * z ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (by linarith [hz.1, Real.exp_pos (t / 2)]) hz.2 2])
        calc (1 - Real.exp (-(x₂ - x₁))) * Real.exp (-x₁ * (r₂ + 2) ^ 2)
            ≤ (1 - Real.exp (-(x₂ - x₁))) * Real.exp (-x₁ * z ^ 2) :=
              mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx₁₂])))
          _ ≤ Real.exp (-x₁ * z ^ 2) - c * Real.exp (-x₂ * z ^ 2) := by linarith
    have hgap : (∫ z in Set.Ioi r₂, ((fun w => Real.exp (-x₁ * w ^ 2)) - fun w => c * Real.exp (-x₂ * w ^ 2)) z) =
        A₁ - c * A₂ := by
      dsimp only [Pi.sub_apply]
      rw [integral_sub hint1 hint2, integral_const_mul]
    linarith [hgap, hpos]
  have hA₂_nn : 0 ≤ A₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right hB_le hA₂_nn, mul_lt_mul_of_pos_left hA_lt hB₂_pos]

lemma scalarKernelF_ratio_strictAntitone {m : ℕ} (hm : 1 ≤ m) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    scalarKernelF (m + 2) x₂ / scalarKernelF m x₂ <
      scalarKernelF (m + 2) x₁ / scalarKernelF m x₁ := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  let k : ℕ := m - 1
  have hm_eq : m = k + 1 := by lia
  rw [show m + 2 = k + 3 by lia, hm_eq,
    scalarKernelF_gamma_integral k hx₁, scalarKernelF_gamma_integral k hx₂,
    scalarKernelF_gamma_integral (k + 2) hx₁, scalarKernelF_gamma_integral (k + 2) hx₂]
  let μ₁ : ℝ → ℝ := fun t => t ^ k * scalarKernelF 0 (x₁ * Real.exp t)
  let μ₂ : ℝ → ℝ := fun t => t ^ k * scalarKernelF 0 (x₂ * Real.exp t)
  let I₁ : ℝ := ∫ t in Set.Ioi (0 : ℝ), μ₁ t
  let I₂ : ℝ := ∫ t in Set.Ioi (0 : ℝ), μ₂ t
  let J₁ : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * scalarKernelF 0 (x₁ * Real.exp t)
  let J₂ : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * scalarKernelF 0 (x₂ * Real.exp t)
  have hI₁_int : IntegrableOn μ₁ (Set.Ioi 0) := scalarKernelF_gamma_integrableOn hx₁
  have hI₂_int : IntegrableOn μ₂ (Set.Ioi 0) := scalarKernelF_gamma_integrableOn hx₂
  have hJ₁_int : IntegrableOn (fun t : ℝ => t ^ (k + 2) * scalarKernelF 0 (x₁ * Real.exp t)) (Set.Ioi 0) :=
    scalarKernelF_gamma_integrableOn hx₁
  have hJ₂_int : IntegrableOn (fun t : ℝ => t ^ (k + 2) * scalarKernelF 0 (x₂ * Real.exp t)) (Set.Ioi 0) :=
    scalarKernelF_gamma_integrableOn hx₂
  have hI₁_pos : 0 < I₁ := by
    have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
    have hmul : I₁ = (Nat.factorial k : ℝ) * scalarKernelF (k + 1) x₁ := by
      dsimp only [I₁, μ₁]; rw [scalarKernelF_gamma_integral k hx₁]; field_simp [hfac.ne']
    rw [hmul]; exact mul_pos hfac (scalarKernelF_pos hx₁)
  have hI₂_pos : 0 < I₂ := by
    have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
    have hmul : I₂ = (Nat.factorial k : ℝ) * scalarKernelF (k + 1) x₂ := by
      dsimp only [I₂, μ₂]; rw [scalarKernelF_gamma_integral k hx₂]; field_simp [hfac.ne']
    rw [hmul]; exact mul_pos hfac (scalarKernelF_pos hx₂)
  have hfac_rel : (Nat.factorial (k + 2) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk12_pos : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by positivity
  suffices hcheb : J₂ * I₁ < J₁ * I₂ by
    have hrat1 : ((1 / (Nat.factorial (k + 2) : ℝ)) * J₂) / ((1 / (Nat.factorial k : ℝ)) * I₂) =
        J₂ / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * I₂) := by
      rw [hfac_rel]; field_simp [hk12_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have hrat2 : ((1 / (Nat.factorial (k + 2) : ℝ)) * J₁) / ((1 / (Nat.factorial k : ℝ)) * I₁) =
        J₁ / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * I₁) := by
      rw [hfac_rel]; field_simp [hk12_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    rw [hrat1, hrat2, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcheb, hk12_pos]
  let c : ℝ := I₂ / I₁
  let r : ℝ → ℝ := fun t => scalarKernelF 0 (x₂ * Real.exp t) / scalarKernelF 0 (x₁ * Real.exp t)
  have hr_anti : StrictAntiOn r (Set.Ici 0) := fun s hs t _ hst => by
    dsimp only [r]
    rw [div_lt_div_iff₀ (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos t)))
      (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos s)))]
    exact scalarKernelF_0_strictMLR hx₁ hx₁₂ (Set.mem_Ici.mp hs) hst
  have hr_cont : ContinuousOn r (Set.Ici 0) :=
    (scalarKernelF_continuousOn.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
      (fun t _ => mul_pos hx₂ (Real.exp_pos t))).div
      (scalarKernelF_continuousOn.comp (continuousOn_const.mul Real.continuous_exp.continuousOn)
        (fun t _ => mul_pos hx₁ (Real.exp_pos t)))
      (fun t _ => (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos t))).ne')
  have hI_diff_eq : (∫ t in Set.Ioi (0 : ℝ), μ₂ t - c * μ₁ t) = 0 := by
    rw [integral_sub hI₂_int (hI₁_int.const_mul c), integral_const_mul]
    dsimp only [c, I₁, I₂]; rw [div_mul_cancel₀ _ hI₁_pos.ne', sub_self]
  have hμ_eq : ∀ t : ℝ, μ₂ t - c * μ₁ t = t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (r t - c) := fun t => by
    have hne := (scalarKernelF_pos (k := 0) (mul_pos hx₁ (Real.exp_pos t))).ne'
    dsimp only [μ₂, μ₁, r]
    calc t ^ k * scalarKernelF 0 (x₂ * Real.exp t) - c * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t))
        = t ^ k * (scalarKernelF 0 (x₁ * Real.exp t) * (scalarKernelF 0 (x₂ * Real.exp t) / scalarKernelF 0 (x₁ * Real.exp t))) -
            c * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t)) := by rw [mul_div_cancel₀ _ hne]
      _ = t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (scalarKernelF 0 (x₂ * Real.exp t) / scalarKernelF 0 (x₁ * Real.exp t) - c) := by ring
  have h_exists_above : ∃ t₁ : ℝ, 0 < t₁ ∧ c < r t₁ := by
    by_contra hnone; push Not at hnone
    have hpos := setIntegral_Ioi_pos_of_sub ((hI₁_int.const_mul c).sub hI₂_int)
      (fun t ht => by
        dsimp only [Pi.sub_apply]
        rw [show c * μ₁ t - μ₂ t = -(μ₂ t - c * μ₁ t) by ring, hμ_eq t]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos t))))
          (sub_nonpos.mpr (hnone t ht))))
      zero_le_one (by norm_num : (1 : ℝ) < 2)
      (mul_pos (sub_pos.mpr (hr_anti (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)))
        (mul_pos (pow_pos (one_pos : (0 : ℝ) < 1) k) (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos 2)))))
      fun t ht => by
        have hrt : r t < r 1 := hr_anti (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
          (Set.mem_Ici.mpr (by linarith [ht.1] : (0 : ℝ) ≤ t)) ht.1
        have hr12 : r 1 < r (1 / 2) := hr_anti (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
        have hrc : r (1 / 2) - r 1 ≤ c - r t := by linarith [hnone (1 / 2) (by norm_num)]
        have hF_ant := scalarKernelF_antitone 0 (mul_pos hx₁ (Real.exp_pos t))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx₁.le)
        dsimp only [Pi.sub_apply]
        rw [show c * μ₁ t - μ₂ t = -(μ₂ t - c * μ₁ t) by ring, hμ_eq t]
        calc (r (1 / 2) - r 1) * ((1 : ℝ) ^ k * scalarKernelF 0 (x₁ * Real.exp 2))
            ≤ (c - r t) * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t)) :=
              mul_le_mul hrc (mul_le_mul (pow_le_pow_left₀ zero_le_one ht.1.le k) hF_ant
                (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos 2))) (pow_nonneg (by linarith [ht.1]) _))
                (mul_nonneg (by norm_num) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos 2)))) (by linarith [hr12])
          _ = -(t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (r t - c)) := by ring
    have hpos_eq : (∫ t in Set.Ioi (0 : ℝ), ((fun x => c * μ₁ x) - μ₂) t) = c * I₁ - I₂ := by
      dsimp only [Pi.sub_apply]; rw [integral_sub (hI₁_int.const_mul c) hI₂_int, integral_const_mul]
    have hdiff_eq : (∫ t in Set.Ioi (0 : ℝ), μ₂ t - c * μ₁ t) = I₂ - c * I₁ := by
      rw [integral_sub hI₂_int (hI₁_int.const_mul c), integral_const_mul]
    linarith
  have h_exists_below : ∃ t₂ : ℝ, 0 < t₂ ∧ r t₂ < c := by
    by_contra hnone; push Not at hnone
    have hpos := setIntegral_Ioi_pos_of_sub (hI₂_int.sub (hI₁_int.const_mul c))
      (fun t ht => by
        dsimp only [Pi.sub_apply]; rw [hμ_eq t]
        exact mul_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _)
          (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos t)))) (sub_nonneg.mpr (hnone t ht)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (mul_pos (sub_pos.mpr (hr_anti (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)))
        (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k) (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos 1)))))
      fun t ht => by
        have hrt : r 1 ≤ r t := hr_anti.antitoneOn (Set.mem_Ici.mpr (by linarith [ht.1] : (0 : ℝ) ≤ t))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) ht.2
        have hr12 : r 2 < r 1 := hr_anti (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)
        have hrc : r 1 - r 2 ≤ r t - c := by linarith [hnone 2 (by norm_num)]
        have hF_ant := scalarKernelF_antitone 0 (mul_pos hx₁ (Real.exp_pos t))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx₁.le)
        dsimp only [Pi.sub_apply]; rw [hμ_eq t]
        calc (r 1 - r 2) * ((1 / 2 : ℝ) ^ k * scalarKernelF 0 (x₁ * Real.exp 1))
            ≤ (r t - c) * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t)) :=
              mul_le_mul hrc (mul_le_mul (pow_le_pow_left₀ (by norm_num) ht.1.le k) hF_ant
                (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos 1))) (pow_nonneg (by linarith [ht.1]) _))
                (mul_nonneg (pow_nonneg (by norm_num) _) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos 1))))
                (by linarith [hr12])
          _ = t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (r t - c) := by ring
    have hpos_eq : (∫ t in Set.Ioi (0 : ℝ), (μ₂ - fun x => c * μ₁ x) t) = I₂ - c * I₁ := by
      dsimp only [Pi.sub_apply]; rw [integral_sub hI₂_int (hI₁_int.const_mul c), integral_const_mul]
    have hI_zero : I₂ - c * I₁ = 0 := by dsimp only [c]; rw [div_mul_cancel₀ _ hI₁_pos.ne', sub_self]
    linarith [hpos, hpos_eq, hI_zero]
  obtain ⟨t₁, ht₁_pos, ht₁_gt⟩ := h_exists_above; obtain ⟨t₂, ht₂_pos, ht₂_lt⟩ := h_exists_below
  have ht₁₂ : t₁ < t₂ := by by_contra hge; linarith [hr_anti.antitoneOn ht₂_pos.le ht₁_pos.le (not_lt.mp hge)]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' ht₁₂.le
    (hr_cont.mono fun t ht => (lt_of_lt_of_le ht₁_pos ht.1).le) (⟨ht₂_lt.le, ht₁_gt.le⟩ : c ∈ Set.Icc (r t₂) (r t₁))
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht₁_pos ht₀_mem.1
  have hrew : (fun t : ℝ => -((t ^ 2 - t₀ ^ 2) * (μ₂ t - c * μ₁ t))) =
      fun t : ℝ => (c * (t ^ (k + 2) * scalarKernelF 0 (x₁ * Real.exp t)) -
        t ^ (k + 2) * scalarKernelF 0 (x₂ * Real.exp t)) + t₀ ^ 2 * (μ₂ t - c * μ₁ t) := by ext t; dsimp only [μ₁, μ₂]; ring
  have hprod_int : IntegrableOn (fun t : ℝ => -((t ^ 2 - t₀ ^ 2) * (μ₂ t - c * μ₁ t))) (Set.Ioi 0) :=
    hrew ▸ ((hJ₁_int.const_mul c).sub hJ₂_int).add ((hI₂_int.sub (hI₁_int.const_mul c)).const_mul (t₀ ^ 2))
  have hprod_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ -((t ^ 2 - t₀ ^ 2) * (μ₂ t - c * μ₁ t)) := fun t ht => by
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le; rw [hμ_eq t]
    by_cases hle : t ≤ t₀
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_nonneg (mul_nonneg (pow_nonneg ht0 _)
        (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos t)))) (sub_nonneg.mpr (ht₀_eq ▸ hr_anti.antitoneOn ht0 ht₀_pos.le hle))))
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pow_nonneg ht0 _) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos t))))
        (sub_nonpos.mpr (ht₀_eq ▸ hr_anti.antitoneOn ht₀_pos.le ht0 (lt_of_not_ge hle).le))))
  have hrc0 : 0 < c - r (t₀ + 1) := by rw [← ht₀_eq]; exact sub_pos.mpr (hr_anti ht₀_pos.le (Set.mem_Ici.mpr (by linarith [ht₀_pos])) (by linarith))
  have hpos := setIntegral_Ioi_pos_of_sub hprod_int hprod_nn (by linarith [ht₀_pos] : 0 ≤ t₀ + 1) (by linarith : t₀ + 1 < t₀ + 2)
    (mul_pos (mul_pos (pow_pos (by linarith [ht₀_pos] : (0 : ℝ) < t₀ + 1) k) (scalarKernelF_pos (mul_pos hx₁ (Real.exp_pos (t₀ + 2))))) hrc0)
    fun t ht => by
      have hF_ant := scalarKernelF_antitone 0 (mul_pos hx₁ (Real.exp_pos t)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx₁.le)
      have hrt : r t ≤ r (t₀ + 1) := hr_anti.antitoneOn (Set.mem_Ici.mpr (by linarith [ht₀_pos] : (0 : ℝ) ≤ t₀ + 1))
        (Set.mem_Ici.mpr (by linarith [ht.1, ht₀_pos] : (0 : ℝ) ≤ t)) ht.1.le
      rw [hμ_eq t]
      calc (t₀ + 1) ^ k * scalarKernelF 0 (x₁ * Real.exp (t₀ + 2)) * (c - r (t₀ + 1))
          = 1 * ((t₀ + 1) ^ k * scalarKernelF 0 (x₁ * Real.exp (t₀ + 2)) * (c - r (t₀ + 1))) := by ring
        _ ≤ (t ^ 2 - t₀ ^ 2) * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (c - r t)) :=
            mul_le_mul (by nlinarith [ht.1, ht₀_pos]) (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by linarith [ht₀_pos]) ht.1.le k) hF_ant
              (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos (t₀ + 2)))) (pow_nonneg (by linarith [ht.1, ht₀_pos]) _))
              (by linarith [hrt]) hrc0.le (mul_nonneg (pow_nonneg (by linarith [ht.1, ht₀_pos]) _) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos t)))))
              (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht₀_pos]) _) (scalarKernelF_nonneg (mul_pos hx₁ (Real.exp_pos (t₀ + 2))))) hrc0.le)
              (by nlinarith [ht.1, ht₀_pos])
        _ = -((t ^ 2 - t₀ ^ 2) * (t ^ k * scalarKernelF 0 (x₁ * Real.exp t) * (r t - c))) := by ring
  have hval : (∫ t in Set.Ioi (0 : ℝ), -((t ^ 2 - t₀ ^ 2) * (μ₂ t - c * μ₁ t))) = c * J₁ - J₂ := by
    have h1 := integral_add ((hJ₁_int.const_mul c).sub hJ₂_int) ((hI₂_int.sub (hI₁_int.const_mul c)).const_mul (t₀ ^ 2))
    have h2 : (∫ t in Set.Ioi (0 : ℝ), c * (t ^ (k + 2) * scalarKernelF 0 (x₁ * Real.exp t)) -
          t ^ (k + 2) * scalarKernelF 0 (x₂ * Real.exp t)) = c * J₁ - J₂ := by rw [integral_sub (hJ₁_int.const_mul c) hJ₂_int, integral_const_mul]
    dsimp only [Pi.sub_apply] at h1
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => congrFun hrew t), h1, h2, integral_const_mul, hI_diff_eq, mul_zero, add_zero]
  exact (lt_div_iff₀ hI₁_pos).mp (by dsimp only [c] at hpos hval; linarith [show I₂ / I₁ * J₁ = J₁ * I₂ / I₁ by ring])

private lemma scalarKernelF_step_le_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    scalarKernelF (k + 1) x ≤ (1 / x) * scalarKernelF k x := by
  rw [scalarKernelF_step hx.le]
  have hintR : IntegrableOn (fun t : ℝ => Real.exp (-x * t) * scalarKernelF k x) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mul_const _
  have hmono := setIntegral_mono_on (scalarKernelF_integrableOn hx) hintR measurableSet_Ioi
    fun t ht => scalarKernelF_shift_le k hx (Set.mem_Ioi.mp ht).le
  have heval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * scalarKernelF k x) = (1 / x) * scalarKernelF k x := by
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0, mul_zero, Real.exp_zero]
    field_simp [hx.ne']
  linarith

lemma scalarKernelF_sq_decay (m : ℕ) {x : ℝ} (hx : 0 < x) :
    scalarKernelF (m + 2) x ≤ (1 / x ^ 2) * scalarKernelF m x := by
  have h1 := scalarKernelF_step_le_inv (m + 1) hx
  have h2 := scalarKernelF_step_le_inv m hx
  have hmul : (1 / x) * scalarKernelF (m + 1) x ≤ (1 / x) * ((1 / x) * scalarKernelF m x) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith [show (1 / x) * ((1 / x) * scalarKernelF m x) = (1 / x ^ 2) * scalarKernelF m x by field_simp [hx.ne']]

private lemma scalarKernelF_small_x_ratio_gt_4 {m : ℕ} (hm : 1 ≤ m) :
    ∃ x : ℝ, 0 < x ∧ 4 * scalarKernelF m x < scalarKernelF (m + 2) x := by
  let k : ℕ := m - 1
  have hm_eq : m = k + 1 := by lia
  let C : ℝ := 4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  let T : ℝ := Real.sqrt (2 * C) + 1
  have hT : 1 ≤ T := by linarith [Real.sqrt_nonneg (2 * C)]
  have hC_lt_T2 : 0 < T ^ 2 - C := by
    have hsq : (Real.sqrt (2 * C)) ^ 2 = 2 * C := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * C)]
  let C₀ : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1
  let M_head : ℝ := C * C₀ * (T ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
  have hF1 : 0 < scalarKernelF 0 1 := scalarKernelF_pos one_pos
  let K : ℝ := (M_head + 1) / ((T ^ 2 - C) * T ^ k * scalarKernelF 0 1) + 1
  have hK : 1 ≤ K := by
    have hden : 0 < (T ^ 2 - C) * T ^ k * scalarKernelF 0 1 := by positivity
    have hC0 : 0 ≤ C₀ := by positivity
    linarith [div_nonneg (by positivity : 0 ≤ M_head + 1) hden.le]
  let x : ℝ := Real.exp (-(T + K))
  have hx : 0 < x := Real.exp_pos _
  refine ⟨x, hx, ?_⟩
  rw [show m + 2 = k + 3 by lia, hm_eq,
    scalarKernelF_gamma_integral k hx, scalarKernelF_gamma_integral (k + 2) hx]
  have hfac_rel : (Nat.factorial (k + 2) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk_fac : 0 < (Nat.factorial k : ℝ) := by positivity
  have hk12 : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by positivity
  suffices hint_cmp :
      C * ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t) <
        ∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * scalarKernelF 0 (x * Real.exp t) by
    rw [hfac_rel]
    have hmul : C * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ))) =
        4 * (1 / (Nat.factorial k : ℝ)) := by dsimp only [C]; field_simp [hk12.ne', hk_fac.ne']
    calc 4 * ((1 / (Nat.factorial k : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t))
        = (4 * (1 / (Nat.factorial k : ℝ))) * ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t) := by ring
      _ = (C * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ)))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t) := by rw [← hmul]
      _ = (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ))) *
            (C * ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t)) := by ring
      _ < (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * (Nat.factorial k : ℝ))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * scalarKernelF 0 (x * Real.exp t) :=
            mul_lt_mul_of_pos_left hint_cmp (by positivity)
  let g : ℝ → ℝ := fun t => (t ^ 2 - C) * (t ^ k * scalarKernelF 0 (x * Real.exp t))
  have hg_eq : g = fun t => t ^ (k + 2) * scalarKernelF 0 (x * Real.exp t) -
      C * (t ^ k * scalarKernelF 0 (x * Real.exp t)) := by ext t; dsimp only [g]; ring
  have hint_k := scalarKernelF_gamma_integrableOn (k := k) hx
  have hint_k2 := scalarKernelF_gamma_integrableOn (k := k + 2) hx
  have hg_int : IntegrableOn g (Set.Ioi 0) := hg_eq ▸ hint_k2.sub (hint_k.const_mul C)
  have hhead_le : C * ∫ t in Set.Ioc (0 : ℝ) T, t ^ k * scalarKernelF 0 (x * Real.exp t) ≤ M_head := by
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) T, t ^ k * scalarKernelF 0 (x * Real.exp t) ≤ C₀ * t ^ k := fun t ht => by
      have hF_bd := (iterErfcR_nonneg_cont_exp_bound_and_logStep 0).2.2.1
        (Real.sqrt (x * Real.exp t)) (Real.sqrt_pos.mpr (mul_pos hx (Real.exp_pos t)))
      have hF_le_C0 : scalarKernelF 0 (x * Real.exp t) ≤ C₀ := by
        rw [mul_zero, pow_zero, div_one] at hF_bd
        exact hF_bd.trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
      rw [mul_comm C₀]; exact mul_le_mul_of_nonneg_left hF_le_C0 (pow_nonneg ht.1.le _)
    have hmono := setIntegral_mono_on (hint_k.mono_set Set.Ioc_subset_Ioi_self)
      ((continuous_const.mul (continuous_id.pow k)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc hpt
    have hpow_int : (∫ t in Set.Ioc (0 : ℝ) T, C₀ * t ^ k) = C₀ * (T ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero]
      push_cast; rfl
    linarith [mul_le_mul_of_nonneg_left (hmono.trans_eq hpow_int) hC.le,
      show C * (C₀ * (T ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) = M_head by dsimp only [M_head]; ring]
  have hhead_full : -(C * ∫ t in Set.Ioc (0 : ℝ) T, t ^ k * scalarKernelF 0 (x * Real.exp t)) ≤
      ∫ t in Set.Ioc (0 : ℝ) T, g t := by
    rw [hg_eq, integral_sub (hint_k2.mono_set Set.Ioc_subset_Ioi_self)
      ((hint_k.mono_set Set.Ioc_subset_Ioi_self).const_mul C), integral_const_mul]
    have hnn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) T, t ^ (k + 2) * scalarKernelF 0 (x * Real.exp t) :=
      setIntegral_nonneg measurableSet_Ioc fun t ht =>
        mul_nonneg (pow_nonneg ht.1.le _) (scalarKernelF_nonneg (mul_pos hx (Real.exp_pos t)))
    linarith
  have htail_ge : M_head + 1 ≤ ∫ t in Set.Ioi T, g t := by
    let δ : ℝ := (T ^ 2 - C) * T ^ k * scalarKernelF 0 1
    have hδ : 0 < δ := by positivity
    have h1 : (∫ _ in Set.Ioc T (T + K), δ) ≤ ∫ t in Set.Ioc T (T + K), g t := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hg_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))))
        measurableSet_Ioc fun t ht => ?_
      have hxe_le : x * Real.exp t ≤ 1 := by
        rw [show x * Real.exp t = Real.exp (t - (T + K)) by dsimp only [x]; rw [← Real.exp_add]; congr 1; ring,
          Real.exp_le_one_iff]; linarith [ht.2]
      calc δ = (T ^ 2 - C) * (T ^ k * scalarKernelF 0 1) := by dsimp only [δ]; ring
        _ ≤ (t ^ 2 - C) * (t ^ k * scalarKernelF 0 (x * Real.exp t)) :=
            mul_le_mul (by nlinarith [ht.1, hT]) (mul_le_mul (pow_le_pow_left₀ (by linarith) ht.1.le k)
              (scalarKernelF_antitone 0 (mul_pos hx (Real.exp_pos t)) hxe_le) hF1.le (pow_nonneg (by linarith [ht.1, hT]) _))
              (mul_nonneg (pow_nonneg (by linarith [hT]) _) hF1.le) (by nlinarith [ht.1, hT, hC_lt_T2])
    have h2 : (∫ t in Set.Ioc T (T + K), g t) ≤ ∫ t in Set.Ioi T, g t :=
      setIntegral_mono_set (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (by nlinarith [Set.mem_Ioi.mp ht]) (mul_nonneg (pow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
            (scalarKernelF_nonneg (mul_pos hx (Real.exp_pos t)))))
        (Eventually.of_forall fun _ (h : _ ∈ Set.Ioc T (T + K)) => h.1)
    have hconst : (∫ _ in Set.Ioc T (T + K), δ) = K * δ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    have hKδ : M_head + 1 ≤ K * δ := by
      calc M_head + 1 = ((M_head + 1) / δ) * δ := by field_simp [hδ.ne']
        _ ≤ K * δ := mul_le_mul_of_nonneg_right (by dsimp only [K, δ]; linarith) hδ.le
    linarith
  have hsplit_g : (∫ t in Set.Ioi (0 : ℝ), g t) =
      (∫ t in Set.Ioc (0 : ℝ) T, g t) + ∫ t in Set.Ioi T, g t := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    have hunion : Set.Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by linarith)
    rw [← hunion] at hg_int
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.subset_union_left) (hg_int.mono_set Set.subset_union_right)]
  have hgt_0 : 0 < ∫ t in Set.Ioi (0 : ℝ), g t := by linarith
  rw [hg_eq, integral_sub hint_k2 (hint_k.const_mul C), integral_const_mul] at hgt_0
  linarith

/-- **Gamma-Weight Representation, Strict MLR, Ratio Antitonicity & Unique Crossing `x_m` (`GRH50a.1`):** -/
theorem scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing :
    (∀ (k : ℕ) {x : ℝ}, 0 < x →
      scalarKernelF (k + 1) x = (1 / (Nat.factorial k : ℝ)) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ k * scalarKernelF 0 (x * Real.exp t)) ∧
    (∀ {x₁ x₂ s t : ℝ}, 0 < x₁ → x₁ < x₂ → 0 ≤ s → s < t →
      scalarKernelF 0 (x₂ * Real.exp t) * scalarKernelF 0 (x₁ * Real.exp s) <
        scalarKernelF 0 (x₂ * Real.exp s) * scalarKernelF 0 (x₁ * Real.exp t)) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {x₁ x₂ : ℝ}, 0 < x₁ → x₁ < x₂ →
      scalarKernelF (m + 2) x₂ / scalarKernelF m x₂ <
        scalarKernelF (m + 2) x₁ / scalarKernelF m x₁) ∧
    (∀ (m : ℕ) {x : ℝ}, 0 < x → scalarKernelF (m + 2) x ≤ (1 / x ^ 2) * scalarKernelF m x) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∃! x_m : ℝ, 0 < x_m ∧ scalarKernelF (m + 2) x_m = 4 * scalarKernelF m x_m) := by
  refine ⟨fun k _ hx => scalarKernelF_gamma_integral k hx,
    fun hx₁ hx₁₂ hs hst => scalarKernelF_0_strictMLR hx₁ hx₁₂ hs hst,
    fun hm _ _ hx₁ hx₁₂ => scalarKernelF_ratio_strictAntitone hm hx₁ hx₁₂,
    fun m _ hx => scalarKernelF_sq_decay m hx,
    fun {m} hm => ?_⟩
  obtain ⟨x_lo, hx_lo_pos, hx_lo_gt⟩ := scalarKernelF_small_x_ratio_gt_4 hm
  let x_hi : ℝ := max 1 (x_lo + 1)
  have hx_hi_1 : 1 ≤ x_hi := le_max_left 1 (x_lo + 1)
  have hx_lo_lt_hi : x_lo < x_hi := lt_of_lt_of_le (by linarith) (le_max_right 1 (x_lo + 1))
  have hx_hi_pos : 0 < x_hi := by linarith
  have hx_hi_le : scalarKernelF (m + 2) x_hi < 4 * scalarKernelF m x_hi := by
    have hdec := scalarKernelF_sq_decay m hx_hi_pos
    have hsq1 : (1 / x_hi ^ 2) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx_hi_1) (by positivity)
    have hFm : 0 < scalarKernelF m x_hi := scalarKernelF_pos hx_hi_pos
    nlinarith [mul_le_mul_of_nonneg_right hsq1 hFm.le]
  let diff : ℝ → ℝ := fun x => scalarKernelF (m + 2) x - 4 * scalarKernelF m x
  have hdiff_cont : ContinuousOn diff (Set.Icc x_lo x_hi) :=
    (scalarKernelF_continuousOn.sub (continuousOn_const.mul scalarKernelF_continuousOn)).mono
      fun _ hx => lt_of_lt_of_le hx_lo_pos hx.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (diff x_hi) (diff x_lo) :=
    ⟨by dsimp only [diff]; linarith, by dsimp only [diff]; linarith⟩
  obtain ⟨x_m, hx_m_mem, hx_m_eq⟩ := intermediate_value_Icc' hx_lo_lt_hi.le hdiff_cont h0_mem
  have hx_m_pos : 0 < x_m := lt_of_lt_of_le hx_lo_pos hx_m_mem.1
  have hxm_eq : scalarKernelF (m + 2) x_m = 4 * scalarKernelF m x_m := by
    dsimp only [diff] at hx_m_eq; linarith
  refine ⟨x_m, ⟨hx_m_pos, hxm_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq⟩
  rcases lt_trichotomy y x_m with hlt | rfl | hgt
  · have hrat := scalarKernelF_ratio_strictAntitone hm hy_pos hlt
    rw [hxm_eq, hy_eq, mul_div_cancel_right₀ _ (scalarKernelF_pos hx_m_pos).ne',
      mul_div_cancel_right₀ _ (scalarKernelF_pos hy_pos).ne'] at hrat
    linarith
  · rfl
  · have hrat := scalarKernelF_ratio_strictAntitone hm hx_m_pos hgt
    rw [hxm_eq, hy_eq, mul_div_cancel_right₀ _ (scalarKernelF_pos hx_m_pos).ne',
      mul_div_cancel_right₀ _ (scalarKernelF_pos hy_pos).ne'] at hrat
    linarith

#print axioms scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing

end ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
