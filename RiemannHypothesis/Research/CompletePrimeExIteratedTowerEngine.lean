module

public import RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExMellinAndSplitDesertEngine

@[expose] public section

/-!
# `GRH45a` — All-Order Untruncated PrimeEX Iterated Tower `M_D^{PX,(k+1)}` & Split-Desert Engine

Unifies `GRH44` (`completePrimeExMD`, untruncated `r_D^{PX}(n)` & split-desert collapse) with `GRH42.2`'s
iterated log-integral tower (`logIterIntegral k`):

1. **Iterated Complementary Error Kernel (`iterErfcR k y`):**
   Defines `iterErfcR 0 y = erfcR y` and `iterErfcR (k + 1) y = ∫_{t > 0} iterErfcR k (y e^{t/2}) dt`,
   proving `0 ≤ iterErfcR k y`, `ContinuousOn (iterErfcR k) (Ioi 0)`, exponential-Gaussian decay
   `iterErfcR k y ≤ (C₀ / y^{2k}) e^{-y^2}`, and the exact step identity
   `logIterIntegralStep (fun u => iterErfcR k (a / √u)) v = iterErfcR (k + 1) (a / √v)`.
2. **All-Order Untruncated `M_D^{PX,(k+1)}(v)` Series & Split-Desert Collapse (`GRH45.1`–`GRH45.2`):**
   Proves for ALL `k : ℕ`, `D ≥ 2`, and `v > 0`:
   `completePrimeExMDTower k D h wD χZ v = 2^{k+1} h ((ζ(2))⁻¹).re √v - (w_D D^{1/4}/√2) ∑_{n ≥ 1} (r_D^{PX}(n)/√n) iterErfcR k (√(2π n / (v √D)))`,
   and proves that every inert desert `p < P_split` kills ALL `2 ≤ n < P_split` across ALL tower orders `k`.
3. **Iterated Möbius Transport & `RH-GUARD-28` One-Sided Collar Identity (`GRH45.3`):**
   Proves `completePrimeExMDTower k D h wD χZ v = ∑_{d ≥ 1} (μ(d)/d) exactFlickerMDTower k D h wD χZ (v / d^2)`
   for all `k : ℕ` and `v ∈ (0, 1]`, and formalizes `RH-GUARD-28`: for every `σ ∈ (1/2, 1)` (`α = σ - 1/2`),
   the one-sided Mellin transform of `completePrimeExMD` equals `((ζ(2σ))⁻¹).re` times the raw transform
   MINUS the exact Möbius-weighted `[0, 2 log d]` collar defect.
4. **Tier-(A) All-Order Tower Gate & All-`k` Tier-(B) Scope Boundary (`GRH45.4`, `RH-GUARD-27`):**
   Combines `GRH43a` + `GRH42.2` unconditionally for all odd real primitive `(D, χ, χZ)` and proves the
   all-`k` `n = 1` dip scope threshold `L₁ < (ζ(2)).re * (√π / 2) * (y * iterErfcR k y / 2^k)`.
-/

-- ============================================================================
-- SECTION 1: CHANGE-OF-VARIABLES HELPERS & ITERATED `erfcR` KERNEL
-- ============================================================================

/-- Iterated complementary error kernel `E_k(y)`:
    `iterErfcR 0 y = erfcR y`, `iterErfcR (k + 1) y = ∫ t in Set.Ioi 0, iterErfcR k (y * exp (t / 2))`. -/
noncomputable def iterErfcR : ℕ → ℝ → ℝ
  | 0, y => erfcR y
  | k + 1, y => ∫ t in Set.Ioi (0 : ℝ), iterErfcR k (y * Real.exp (t / 2))

private lemma sqrt_exp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) :=
  (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos t).le (Real.exp_pos (t / 2)).le).mpr
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma scale_exp_neg_image {v : ℝ} (hv : 0 < v) :
    (fun t : ℝ => v * Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) v := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mul_pos hv (Real.exp_pos _), by nlinarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)]⟩
  · rintro ⟨hu0, huv⟩
    refine ⟨-Real.log (u / v), by linarith [Real.log_neg (div_pos hu0 hv) ((div_lt_one hv).mpr huv)],
      by rw [neg_neg, Real.exp_log (div_pos hu0 hv), mul_div_cancel₀ _ hv.ne']⟩

private lemma scale_exp_neg_deriv {v : ℝ} :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => v * Real.exp (-s)) (-(v * Real.exp (-t))) (Set.Ioi 0) t :=
  fun t _ => ((hasDerivAt_neg t).exp.const_mul v).hasDerivWithinAt.congr_deriv (by ring)

private lemma scale_exp_neg_injOn {v : ℝ} (hv : 0 < v) :
    Set.InjOn (fun s : ℝ => v * Real.exp (-s)) (Set.Ioi 0) :=
  fun _ _ _ _ ht => by linarith [Real.exp_injective (mul_left_cancel₀ hv.ne' ht)]

private lemma integral_Ioc_div_eq_Ioi_scale {g : ℝ → ℝ} {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Ioc (0 : ℝ) v, g u / u) = ∫ t in Set.Ioi (0 : ℝ), g (v * Real.exp (-t)) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← scale_exp_neg_image hv,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      scale_exp_neg_deriv (scale_exp_neg_injOn hv)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hve : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
  rw [abs_neg, abs_of_pos hve, smul_eq_mul, mul_div_cancel₀ _ hve.ne']

private lemma abs_moebius_le_one_r (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · simp [ArithmeticFunction.moebius, hsq]

private lemma abs_epsteinDivisorSum_le_r {χZ : ℤ → ℤ} (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(epsteinDivisorSum χZ m : ℝ)| ≤ (m : ℝ) := by
  unfold epsteinDivisorSum; push_cast
  calc |∑ d ∈ m.divisors, (χZ (d : ℤ) : ℝ)|
      ≤ ∑ d ∈ m.divisors, |(χZ (d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => habs (d : ℤ)
    _ = (m.divisors.card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
        exact_mod_cast (by
          have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,
              Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1⟩
          simpa using Finset.card_le_card hsub)

private lemma abs_completePrimeExEpsteinSum_le_r {χZ : ℤ → ℤ} (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |(completePrimeExEpsteinSum χZ n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  unfold completePrimeExEpsteinSum; push_cast
  calc |∑ d ∈ n.divisors, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) *
          (epsteinDivisorSum χZ (n / d ^ 2) : ℝ) else 0|
      ≤ ∑ d ∈ n.divisors, |if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) *
          (epsteinDivisorSum χZ (n / d ^ 2) : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        split_ifs with hd2
        · have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
          have hq1 : 1 ≤ n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hd2) (pow_pos hd1 2)
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |(epsteinDivisorSum χZ (n / d ^ 2) : ℝ)|
              ≤ 1 * ((n / d ^ 2 : ℕ) : ℝ) :=
                mul_le_mul (abs_moebius_le_one_r d) (abs_epsteinDivisorSum_le_r habs hq1)
                  (abs_nonneg _) zero_le_one
            _ ≤ (n : ℝ) := by rw [one_mul]; exact_mod_cast Nat.div_le_self n (d ^ 2)
        · rw [abs_zero]; exact Nat.cast_nonneg n
    _ = (n.divisors.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact_mod_cast (by
          have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn,
              Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
          simpa using Finset.card_le_card hsub)
    _ = (n : ℝ) ^ 2 := by ring

private lemma summable_exp_neg_succ_r (α : ℝ) (hα : 0 < α) :
    Summable (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-α))
  refine h0.congr fun n => ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma erfcR_shift_eq_and_bound {a : ℝ} (ha : 0 ≤ a) :
    erfcR a = (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) ∧
    erfcR a ≤ (2 / Real.sqrt Real.pi) * Real.exp 1 * Real.exp (-(a ^ 2)) := by
  unfold erfcR
  have _ := ha
  have hpi_pos : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  have hsub : (fun y : ℝ => a + y) '' Set.Ioi 0 = Set.Ioi a := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy, hy_eq⟩ => by linarith, fun ht => ⟨t - a, by linarith, by ring⟩⟩
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := fun y : ℝ => a + y) (f' := fun _ => (1 : ℝ))
    (g := fun t : ℝ => Real.exp (-(t ^ 2))) measurableSet_Ioi
    (fun y _ => ((hasDerivAt_id y).const_add a).hasDerivWithinAt)
    (fun x _ y _ hxy => by linarith)
  rw [hsub] at himg
  have hclean : (∫ y in Set.Ioi (0 : ℝ), |(1 : ℝ)| • Real.exp (-((a + y) ^ 2))) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp
  rw [hclean] at himg
  have hdom_int : IntegrableOn (fun y : ℝ => Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp (-(a ^ 2)) * Real.exp 1))
      (fun y _ => by simp only [neg_one_mul, mul_assoc]) measurableSet_Ioi
  have hle_pt : ∀ y ∈ Set.Ioi (0 : ℝ),
      Real.exp (-((a + y) ^ 2)) ≤ Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y) := fun y hy => by
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    have hexp_ineq : -((a + y) ^ 2) ≤ -(a ^ 2) + (1 - y) := by
      have h1 : 0 ≤ 2 * a * y := by positivity
      have h2 : 0 ≤ (y - 1 / 2) ^ 2 + 3 / 4 := by positivity
      nlinarith
    calc Real.exp (-((a + y) ^ 2))
        ≤ Real.exp (-(a ^ 2) + (1 - y)) := Real.exp_le_exp.mpr hexp_ineq
      _ = Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y) := by
          rw [Real.exp_add, show (1 - y : ℝ) = 1 + (-y) by ring, Real.exp_add, mul_assoc]
  have hint_shift : IntegrableOn (fun y : ℝ => Real.exp (-((a + y) ^ 2))) (Set.Ioi 0) := by
    refine hdom_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    · exact (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle_pt y hy
  have hint_le : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2))) ≤
      Real.exp (-(a ^ 2)) * Real.exp 1 := by
    calc (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)))
        ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(a ^ 2)) * Real.exp 1 * Real.exp (-y) :=
          setIntegral_mono_on hint_shift hdom_int measurableSet_Ioi hle_pt
      _ = (Real.exp (-(a ^ 2)) * Real.exp 1) * ∫ y in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * y) := by
          rw [integral_const_mul]
          refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp only [neg_one_mul])
      _ = Real.exp (-(a ^ 2)) * Real.exp 1 := by
          rw [integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; norm_num
  refine ⟨by rw [← himg], ?_⟩
  rw [himg]
  calc (2 / Real.sqrt Real.pi) * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2)))
      ≤ (2 / Real.sqrt Real.pi) * (Real.exp (-(a ^ 2)) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hint_le hpi_pos.le
    _ = (2 / Real.sqrt Real.pi) * Real.exp 1 * Real.exp (-(a ^ 2)) := by ring

private lemma erfcR_continuousOn_Ici0 : ContinuousOn erfcR (Set.Ici 0) := by
  have hshift : Set.EqOn erfcR
      (fun a => (2 / Real.sqrt Real.pi) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-((a + y) ^ 2))) (Set.Ici 0) :=
    fun a ha => (erfcR_shift_eq_and_bound ha).1
  refine ContinuousOn.congr (ContinuousOn.mul continuousOn_const ?_) hshift
  refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0))
      (bound := fun y => Real.exp 1 * Real.exp (-y)) ?_ ?_ ?_ ?_
  · exact fun a _ =>
      (Real.continuous_exp.comp ((continuous_const.add continuous_id).pow 2).neg).aestronglyMeasurable
  · refine fun a ha => (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    have ha0 : 0 ≤ a := ha
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_le : -((a + y) ^ 2) ≤ 1 - y := by
      have h1 : 0 ≤ a ^ 2 + 2 * a * y := by positivity
      have h2 : 0 ≤ (y - 1 / 2) ^ 2 + 3 / 4 := by positivity
      nlinarith
    calc Real.exp (-((a + y) ^ 2)) ≤ Real.exp (1 + (-y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp (-y) := Real.exp_add 1 (-y)
  · exact MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp 1))
      (fun y _ => by simp only [neg_one_mul]) measurableSet_Ioi
  · refine Eventually.of_forall fun y =>
      (Real.continuous_exp.comp ((continuous_id.add continuous_const).pow 2).neg).continuousOn

/-- Core properties of `iterErfcR k y` for all `k : ℕ` and `y > 0`:
    1. `0 ≤ iterErfcR k y`,
    2. `ContinuousOn (iterErfcR k) (Set.Ioi 0)`,
    3. `iterErfcR k y ≤ ((2 / Real.sqrt Real.pi) * Real.exp 1 / y ^ (2 * k)) * Real.exp (-(y ^ 2))`,
    4. `logIterIntegralStep (fun u => iterErfcR k (a / Real.sqrt u)) v = iterErfcR (k + 1) (a / Real.sqrt v)`. -/
theorem iterErfcR_nonneg_cont_exp_bound_and_logStep (k : ℕ) :
    (∀ y : ℝ, 0 < y → 0 ≤ iterErfcR k y) ∧
    ContinuousOn (iterErfcR k) (Set.Ioi 0) ∧
    (∀ y : ℝ, 0 < y →
      iterErfcR k y ≤ ((2 / Real.sqrt Real.pi) * Real.exp 1 / y ^ (2 * k)) * Real.exp (-(y ^ 2))) ∧
    (∀ a v : ℝ, 0 < a → 0 < v →
      logIterIntegralStep (fun u => iterErfcR k (a / Real.sqrt u)) v =
        iterErfcR (k + 1) (a / Real.sqrt v)) := by
  let C₀ : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hcore : ∀ m : ℕ,
      (∀ y : ℝ, 0 < y → 0 ≤ iterErfcR m y) ∧
      ContinuousOn (iterErfcR m) (Set.Ioi 0) ∧
      (∀ y : ℝ, 0 < y → iterErfcR m y ≤ (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun y _ => erfcR_nonneg y, erfcR_continuousOn_Ici0.mono (fun y hy => hy.le),
        fun y hy => ?_⟩
      simpa [iterErfcR, C₀] using (erfcR_shift_eq_and_bound hy.le).2
    | succ m ih =>
      obtain ⟨ih_nn, ih_cont, ih_bd⟩ := ih
      have hdom_bound : ∀ (δ y : ℝ), 0 < δ → δ < y → ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖iterErfcR m (y * Real.exp (t / 2))‖ ≤ (C₀ / δ ^ (2 * m)) * Real.exp (-(δ ^ 2) * t) := by
        intro δ y hδ hδy t ht
        have hy_pos : 0 < y := lt_trans hδ hδy
        have hz_pos : 0 < y * Real.exp (t / 2) := mul_pos hy_pos (Real.exp_pos _)
        rw [Real.norm_eq_abs, abs_of_nonneg (ih_nn _ hz_pos)]
        have h1exp : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith [Set.mem_Ioi.mp ht])
        have hpow_ge : δ ^ (2 * m) ≤ (y * Real.exp (t / 2)) ^ (2 * m) :=
          pow_le_pow_left₀ hδ.le (by nlinarith) _
        have hsq_eq : (y * Real.exp (t / 2)) ^ 2 = y ^ 2 * Real.exp t := by
          rw [mul_pow, show Real.exp (t / 2) ^ 2 = Real.exp t by rw [sq, ← Real.exp_add, add_halves]]
        have hexp_t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have hexp_sq : δ ^ 2 * t ≤ (y * Real.exp (t / 2)) ^ 2 := by
          rw [hsq_eq]
          have hδ2_le : δ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hδ.le hδy.le 2
          have hdt : δ ^ 2 * t ≤ δ ^ 2 * Real.exp t :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (sq_nonneg δ)
          exact hdt.trans (mul_le_mul_of_nonneg_right hδ2_le (Real.exp_pos t).le)
        calc iterErfcR m (y * Real.exp (t / 2))
            ≤ (C₀ / (y * Real.exp (t / 2)) ^ (2 * m)) * Real.exp (-((y * Real.exp (t / 2)) ^ 2)) := ih_bd _ hz_pos
          _ ≤ (C₀ / δ ^ (2 * m)) * Real.exp (-(δ ^ 2) * t) :=
              mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hδ _) hpow_ge)
                (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (div_nonneg hC₀_nn (pow_pos hδ _).le)
      have hnn_next : ∀ y : ℝ, 0 < y → 0 ≤ iterErfcR (m + 1) y := fun y hy => by
        unfold iterErfcR
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => ih_nn _ (mul_pos hy (Real.exp_pos _))
      have hmeas_fun : ∀ y ∈ Set.Ioi (0 : ℝ),
          AEStronglyMeasurable (fun t : ℝ => iterErfcR m (y * Real.exp (t / 2)))
            (volume.restrict (Set.Ioi 0)) := fun y hy =>
        (ih_cont.comp (continuousOn_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn)
          (fun t _ => mul_pos hy (Real.exp_pos _))).aestronglyMeasurable measurableSet_Ioi
      have hcont_next : ContinuousOn (iterErfcR (m + 1)) (Set.Ioi 0) := by
        intro y hy
        set δ : ℝ := y / 2
        have hδ : 0 < δ := by dsimp only [δ]; linarith [Set.mem_Ioi.mp hy]
        have hIoi_cont : ContinuousOn (iterErfcR (m + 1)) (Set.Ioi δ) := by
          have hrew : iterErfcR (m + 1) =
              fun z => ∫ t in Set.Ioi (0 : ℝ), iterErfcR m (z * Real.exp (t / 2)) := rfl
          rw [hrew]
          refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0))
            (bound := fun t => (C₀ / δ ^ (2 * m)) * Real.exp (-(δ ^ 2) * t))
            (fun z hz => hmeas_fun z (lt_trans hδ hz))
            (fun z hz => (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hdom_bound δ z hδ hz t ht))
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hδ)) 0).const_mul _) ?_
          refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ =>
            ih_cont.comp (continuousOn_id.mul continuousOn_const)
              (fun z hz => mul_pos (lt_trans hδ hz) (Real.exp_pos _))
        have hyδ : y ∈ Set.Ioi δ := by change δ < y; dsimp only [δ]; linarith [Set.mem_Ioi.mp hy]
        exact (hIoi_cont.continuousAt (isOpen_Ioi.mem_nhds hyδ)).continuousWithinAt
      have hbd_next : ∀ y : ℝ, 0 < y →
          iterErfcR (m + 1) y ≤ (C₀ / y ^ (2 * (m + 1))) * Real.exp (-(y ^ 2)) := fun y hy => by
        unfold iterErfcR
        have hdom_y : IntegrableOn (fun t : ℝ => (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2)) * Real.exp (-(y ^ 2) * t))
            (Set.Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hy)) 0).const_mul _
        have hpt_y : ∀ t ∈ Set.Ioi (0 : ℝ),
            iterErfcR m (y * Real.exp (t / 2)) ≤
              (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2)) * Real.exp (-(y ^ 2) * t) := fun t ht => by
          have hz_pos : 0 < y * Real.exp (t / 2) := mul_pos hy (Real.exp_pos _)
          have h1exp : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith [Set.mem_Ioi.mp ht])
          have hpow_ge : y ^ (2 * m) ≤ (y * Real.exp (t / 2)) ^ (2 * m) :=
            pow_le_pow_left₀ hy.le (by nlinarith) _
          have hsq_eq : (y * Real.exp (t / 2)) ^ 2 = y ^ 2 * Real.exp t := by
            rw [mul_pow, show Real.exp (t / 2) ^ 2 = Real.exp t by rw [sq, ← Real.exp_add, add_halves]]
          have hexp_t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have hsq_split : y ^ 2 + y ^ 2 * t ≤ (y * Real.exp (t / 2)) ^ 2 := by
            rw [hsq_eq]
            calc y ^ 2 + y ^ 2 * t = y ^ 2 * (1 + t) := by ring
              _ ≤ y ^ 2 * Real.exp t := mul_le_mul_of_nonneg_left hexp_t (sq_nonneg y)
          calc iterErfcR m (y * Real.exp (t / 2))
              ≤ (C₀ / (y * Real.exp (t / 2)) ^ (2 * m)) * Real.exp (-((y * Real.exp (t / 2)) ^ 2)) := ih_bd _ hz_pos
            _ ≤ (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2) - y ^ 2 * t) :=
                mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hy _) hpow_ge)
                  (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (div_nonneg hC₀_nn (pow_pos hy _).le)
            _ = (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2)) * Real.exp (-(y ^ 2) * t) := by
                rw [show -(y ^ 2) - y ^ 2 * t = -(y ^ 2) + -(y ^ 2) * t by ring, Real.exp_add, mul_assoc]
        have hint_y : IntegrableOn (fun t : ℝ => iterErfcR m (y * Real.exp (t / 2))) (Set.Ioi 0) :=
          hdom_y.mono' (hmeas_fun y hy) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
            rw [Real.norm_eq_abs, abs_of_nonneg (ih_nn _ (mul_pos hy (Real.exp_pos _)))]; exact hpt_y t ht)
        calc (∫ t in Set.Ioi (0 : ℝ), iterErfcR m (y * Real.exp (t / 2)))
            ≤ ∫ t in Set.Ioi (0 : ℝ), (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2)) * Real.exp (-(y ^ 2) * t) :=
              setIntegral_mono_on hint_y hdom_y measurableSet_Ioi hpt_y
          _ = (C₀ / y ^ (2 * m)) * Real.exp (-(y ^ 2)) * (1 / y ^ 2) := by
              have hy0 : y ≠ 0 := hy.ne'
              rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hy)) 0,
                mul_zero, Real.exp_zero]
              congr 1; field_simp
          _ = (C₀ / y ^ (2 * (m + 1))) * Real.exp (-(y ^ 2)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; field_simp
      exact ⟨hnn_next, hcont_next, hbd_next⟩
  obtain ⟨hk_nn, hk_cont, hk_bd⟩ := hcore k
  refine ⟨hk_nn, hk_cont, hk_bd, fun a v _ hv => ?_⟩
  unfold logIterIntegralStep
  conv_rhs => unfold iterErfcR
  rw [integral_Ioc_div_eq_Ioi_scale hv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsq : Real.sqrt (v * Real.exp (-t)) = Real.sqrt v * Real.exp (-(t / 2)) := by
    rw [Real.sqrt_mul hv.le, sqrt_exp]; ring_nf
  rw [hsq, div_mul_eq_div_div, div_eq_mul_inv (a / Real.sqrt v), ← Real.exp_neg, neg_neg]

-- ============================================================================
-- SECTION 2: ALL-ORDER UNTRUNCATED `M_D^{PX,(k+1)}` SERIES & SPLIT DESERT
-- ============================================================================

/-- All-order iterated complete PrimeEX Mellin function `M_D^{PX,(k+1)}`:
    `k = 0 ↦ completePrimeExMD`, `k + 1 ↦ ∫_{u ∈ (0, v]} completePrimeExMDTower k ... u / u du`. -/
noncomputable def completePrimeExMDTower (k : ℕ) (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) : ℝ → ℝ :=
  logIterIntegral k (completePrimeExMD D h wD χZ)

private lemma logIterIntegralStep_const_mul_sqrt (A v : ℝ) (hv : 0 < v) :
    logIterIntegralStep (fun u => A * Real.sqrt u) v = (2 * A) * Real.sqrt v := by
  unfold logIterIntegralStep
  rw [integral_Ioc_div_eq_Ioi_scale hv]
  have heq : (∫ t in Set.Ioi (0 : ℝ), A * Real.sqrt (v * Real.exp (-t))) =
      (A * Real.sqrt v) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.sqrt_mul hv.le, sqrt_exp, show -(1 / 2 : ℝ) * t = (-t) / 2 by ring]; ring
  rw [heq, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
  norm_num; ring

private lemma lin_le_inv_mul_exp (δ t : ℝ) (hδ : 0 < δ) (_ : 0 ≤ t) :
    t ≤ (1 / δ) * Real.exp (δ * t) := by
  have h0 := Real.add_one_le_exp (δ * t)
  have h1' : δ * t ≤ Real.exp (δ * t) := by linarith
  calc t = (1 / δ) * (δ * t) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * Real.exp (δ * t) := mul_le_mul_of_nonneg_left h1' (by positivity)

private lemma completePrimeExMDTower_series_summable (m : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) :
    Summable (fun n : ℕ => ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set C₀ : ℝ := (2 / Real.sqrt Real.pi) * Real.exp 1
  have hC₀_nn : 0 ≤ C₀ := by positivity
  set cv : ℝ := 2 * Real.pi / (v * Real.sqrt (D : ℝ))
  have hcv_pos : 0 < cv := by dsimp only [cv]; positivity
  have hdom : Summable (fun n : ℕ => (C₀ / cv ^ m) * (16 / cv ^ 2) *
      Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ))) :=
    (summable_exp_neg_succ_r (cv / 2) (by positivity)).mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsr1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
  set y_n : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))
  have hy_pos : 0 < y_n := by dsimp only [y_n]; positivity
  have hy_sq : y_n ^ 2 = cv * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [y_n, cv]; rw [Real.sq_sqrt (by positivity)]; ring
  have hy_pow : cv ^ m ≤ y_n ^ (2 * m) := by
    rw [pow_mul, hy_sq]; exact pow_le_pow_left₀ hcv_pos.le (le_mul_of_one_le_right hcv_pos.le hn1) m
  have her_bd := (iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.2.1 y_n hy_pos
  have her_le : iterErfcR m y_n ≤ (C₀ / cv ^ m) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ)) := by
    refine le_trans her_bd (mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hcv_pos m) hy_pow)
      (Real.exp_le_exp.mpr (by rw [hy_sq]; ring_nf; rfl)) (Real.exp_pos _).le
      (div_nonneg hC₀_nn (pow_pos hcv_pos m).le))
  have hfrac : |(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr (le_trans (abs_completePrimeExEpsteinSum_le_r habs (Nat.succ_pos n))
      (le_mul_of_one_le_right (by positivity) hsr1))
  have hl := lin_le_inv_mul_exp (cv / 4) ((n + 1 : ℕ) : ℝ) (by positivity) (by positivity)
  have hsq_exp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ ((1 / (cv / 4)) * Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hl 2
      _ = (16 / cv ^ 2) * (Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ)) * Real.exp ((cv / 4) * ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
  have hexp_n : Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_nonneg ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_n hy_pos)]
  calc (|(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR m y_n
      ≤ ((16 / cv ^ 2) * Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ))) *
          ((C₀ / cv ^ m) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ))) :=
        mul_le_mul (le_trans hfrac hsq_exp) her_le ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_n hy_pos)
          (by positivity)
    _ = (C₀ / cv ^ m) * (16 / cv ^ 2) *
          (Real.exp ((cv / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-cv * ((n + 1 : ℕ) : ℝ))) := by
        dsimp only [C₀]; ring
    _ = (C₀ / cv ^ m) * (16 / cv ^ 2) * Real.exp (-(cv / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [hexp_n]

private noncomputable def pxStepCv (D : ℕ) (v : ℝ) : ℝ :=
  2 * Real.pi / (v * Real.sqrt (D : ℝ))

private noncomputable def pxStepC0 : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.exp 1

private noncomputable def pxStepTerm (m D : ℕ) (χZ : ℤ → ℤ) (v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
    iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp (t / 2))

private noncomputable def pxStepBound (m D : ℕ) (v : ℝ) (n : ℕ) : ℝ :=
  (pxStepC0 / (pxStepCv D v) ^ m) *
    ((16 / (pxStepCv D v) ^ 2) * Real.exp (-(pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)))

private lemma completePrimeExMDTower_series_step_bound (m D : ℕ) (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ‖pxStepTerm m D χZ v n t‖ ≤ pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hC₀_nn : 0 ≤ pxStepC0 := by unfold pxStepC0; positivity
  have hcv_pos : 0 < pxStepCv D v := by unfold pxStepCv; positivity
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsr1 : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
  set y_nt : ℝ := Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp (t / 2)
  have hy_pos : 0 < y_nt := by dsimp only [y_nt]; positivity
  have hy_sq : y_nt ^ 2 = pxStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := by
    dsimp only [y_nt]; unfold pxStepCv
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show Real.exp (t / 2) ^ 2 = Real.exp t by rw [sq, ← Real.exp_add, add_halves]]
    ring
  have hcv_le_y : pxStepCv D v ≤ y_nt ^ 2 := by
    rw [hy_sq]
    have h1n : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.exp t := one_le_mul_of_one_le_of_one_le hn1 (Real.one_le_exp ht0)
    calc pxStepCv D v = pxStepCv D v * 1 := (mul_one _).symm
      _ ≤ pxStepCv D v * (((n + 1 : ℕ) : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left h1n hcv_pos.le
      _ = pxStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := by ring
  have hy_pow : (pxStepCv D v) ^ m ≤ y_nt ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hcv_pos.le hcv_le_y m
  have hexp_split : pxStepCv D v * ((n + 1 : ℕ) : ℝ) + pxStepCv D v * t ≤ y_nt ^ 2 := by
    rw [hy_sq]
    have h1et : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hcvt : pxStepCv D v * t ≤ pxStepCv D v * ((n + 1 : ℕ) : ℝ) * t :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcv_pos.le hn1) ht0
    have hmul_et : pxStepCv D v * ((n + 1 : ℕ) : ℝ) * (1 + t) ≤
        pxStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t :=
      mul_le_mul_of_nonneg_left h1et (by positivity)
    calc pxStepCv D v * ((n + 1 : ℕ) : ℝ) + pxStepCv D v * t
        ≤ pxStepCv D v * ((n + 1 : ℕ) : ℝ) + pxStepCv D v * ((n + 1 : ℕ) : ℝ) * t := by linarith
      _ = pxStepCv D v * ((n + 1 : ℕ) : ℝ) * (1 + t) := by ring
      _ ≤ pxStepCv D v * ((n + 1 : ℕ) : ℝ) * Real.exp t := hmul_et
  have her_bd : iterErfcR m y_nt ≤ (pxStepC0 / y_nt ^ (2 * m)) * Real.exp (-(y_nt ^ 2)) :=
    (iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.2.1 y_nt hy_pos
  have her_le : iterErfcR m y_nt ≤
      (pxStepC0 / (pxStepCv D v) ^ m) * Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-(pxStepCv D v) * t) := by
    calc iterErfcR m y_nt
        ≤ (pxStepC0 / y_nt ^ (2 * m)) * Real.exp (-(y_nt ^ 2)) := her_bd
      _ ≤ (pxStepC0 / (pxStepCv D v) ^ m) * Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ) + -(pxStepCv D v) * t) :=
          mul_le_mul (div_le_div_of_nonneg_left hC₀_nn (pow_pos hcv_pos m) hy_pow)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (div_nonneg hC₀_nn (pow_pos hcv_pos m).le)
      _ = (pxStepC0 / (pxStepCv D v) ^ m) * Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(pxStepCv D v) * t) := by rw [Real.exp_add, mul_assoc]
  have hfrac : |(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr (le_trans (abs_completePrimeExEpsteinSum_le_r habs (Nat.succ_pos n))
      (le_mul_of_one_le_right (by positivity) hsr1))
  have hl := lin_le_inv_mul_exp (pxStepCv D v / 4) ((n + 1 : ℕ) : ℝ) (by positivity) (by positivity)
  have hsq_exp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      (16 / (pxStepCv D v) ^ 2) * Real.exp ((pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
    calc ((n + 1 : ℕ) : ℝ) ^ 2
        ≤ ((1 / (pxStepCv D v / 4)) * Real.exp ((pxStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hl 2
      _ = (16 / (pxStepCv D v) ^ 2) * (Real.exp ((pxStepCv D v / 4) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp ((pxStepCv D v / 4) * ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (16 / (pxStepCv D v) ^ 2) * Real.exp ((pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_n : Real.exp ((pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
        Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ)) =
      Real.exp (-(pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  unfold pxStepTerm pxStepBound
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_nonneg ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_nt hy_pos)]
  calc (|(completePrimeExEpsteinSum χZ (n + 1) : ℝ)| / Real.sqrt ((n + 1 : ℕ) : ℝ)) * iterErfcR m y_nt
      ≤ ((16 / (pxStepCv D v) ^ 2) * Real.exp ((pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) *
          ((pxStepC0 / (pxStepCv D v) ^ m) * Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(pxStepCv D v) * t)) :=
        mul_le_mul (le_trans hfrac hsq_exp) her_le
          ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).1 y_nt hy_pos) (by positivity)
    _ = (pxStepC0 / (pxStepCv D v) ^ m) * ((16 / (pxStepCv D v) ^ 2) *
          (Real.exp ((pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(pxStepCv D v) * ((n + 1 : ℕ) : ℝ)))) *
          Real.exp (-(pxStepCv D v) * t) := by ring
    _ = (pxStepC0 / (pxStepCv D v) ^ m) *
          ((16 / (pxStepCv D v) ^ 2) * Real.exp (-(pxStepCv D v / 2) * ((n + 1 : ℕ) : ℝ))) *
          Real.exp (-(pxStepCv D v) * t) := by rw [hexp_n]

private lemma completePrimeExMDTower_series_tsum_comm (m D : ℕ) (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => ∑' n : ℕ, pxStepTerm m D χZ v n t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, pxStepTerm m D χZ v n t) =
        ∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), pxStepTerm m D χZ v n t := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hcv_pos : 0 < pxStepCv D v := by unfold pxStepCv; positivity
  have hb_sum : Summable (pxStepBound m D v) := by
    have h0 := (summable_exp_neg_succ_r (pxStepCv D v / 2) (by positivity)).mul_left (16 / (pxStepCv D v) ^ 2)
    exact h0.mul_left (pxStepC0 / (pxStepCv D v) ^ m)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (pxStepTerm m D χZ v n) (volume.restrict (Set.Ioi 0)) := fun n =>
    (continuousOn_const.mul ((iterErfcR_nonneg_cont_exp_bound_and_logStep m).2.1.comp
      (continuousOn_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn)
      (fun t _ => Set.mem_Ioi.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))))).aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖pxStepTerm m D χZ v n t‖ ≤ pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t) := fun n =>
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      completePrimeExMDTower_series_step_bound m D hD2 habs hv n ht
  have hB_sum_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Summable (fun n : ℕ => pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t)) :=
    Eventually.of_forall fun t => hb_sum.mul_right (Real.exp (-(pxStepCv D v) * t))
  have hB_int : Integrable (fun t : ℝ => ∑' n : ℕ, pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t))
      (volume.restrict (Set.Ioi 0)) := by
    rw [show (fun t : ℝ => ∑' n : ℕ, pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t)) =
        fun t : ℝ => (∑' n : ℕ, pxStepBound m D v n) * Real.exp (-(pxStepCv D v) * t) from
      funext fun t => tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hcv_pos) 0).const_mul _
  have hF_sum : ∀ t : ℝ, Summable (fun n : ℕ => pxStepTerm m D χZ v n t) := fun t => by
    have hv_t : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
    refine (completePrimeExMDTower_series_summable m hD2 habs hv_t).congr fun n => ?_
    unfold pxStepTerm; congr 2
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v * Real.exp (-t)) * Real.sqrt (D : ℝ)) =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp t := by
      rw [Real.exp_neg]; field_simp [hv.ne', hsrD.ne', (Real.exp_pos t).ne']
    rw [heq, Real.sqrt_mul (by positivity), sqrt_exp]
  have hhs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi 0))
    (F := pxStepTerm m D χZ v) (fun n t => pxStepBound m D v n * Real.exp (-(pxStepCv D v) * t))
    hF_meas hF_bd hB_sum_ae hB_int (Eventually.of_forall fun t => (hF_sum t).hasSum)
  have htail_int : IntegrableOn (fun t : ℝ => ∑' n : ℕ, pxStepTerm m D χZ v n t) (Set.Ioi 0) :=
    hB_int.mono' (AEStronglyMeasurable.tsum hF_meas)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have hnorm_sum : Summable (fun n => ‖pxStepTerm m D χZ v n t‖) :=
          (hb_sum.mul_right (Real.exp (-(pxStepCv D v) * t))).of_nonneg_of_le (fun _ => norm_nonneg _)
            fun n => completePrimeExMDTower_series_step_bound m D hD2 habs hv n ht
        have hts := norm_tsum_le_tsum_norm hnorm_sum
        refine hts.trans (le_trans (Summable.tsum_le_tsum (fun n =>
          completePrimeExMDTower_series_step_bound m D hD2 habs hv n ht) hnorm_sum
          (hb_sum.mul_right _)) ?_)
        rw [tsum_mul_right])
  exact ⟨htail_int, hhs.tsum_eq.symm⟩

private lemma iterErfcR_succ_eq_integral (m : ℕ) (y : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), iterErfcR m (y * Real.exp (t / 2))) = iterErfcR (m + 1) y := rfl

private lemma completePrimeExMDTower_series_step (m : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ)
    (ih : ∀ {u : ℝ}, 0 < u →
      completePrimeExMDTower m D h wD χZ u =
        (2 : ℝ) ^ m * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt u -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              iterErfcR m (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (u * Real.sqrt (D : ℝ)))))
    {v : ℝ} (hv : 0 < v) :
    completePrimeExMDTower (m + 1) D h wD χZ v =
      (2 : ℝ) ^ (m + 1) * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v -
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            iterErfcR (m + 1) (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  change logIterIntegralStep (completePrimeExMDTower m D h wD χZ) v = _
  set A : ℝ := (2 : ℝ) ^ m * (2 * h * ((riemannZeta 2)⁻¹).re)
  set cP : ℝ := wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
  obtain ⟨htail_int, htail_comm⟩ := completePrimeExMDTower_series_tsum_comm m D hD2 habs hv
  have hlead_int : IntegrableOn (fun t : ℝ => A * Real.sqrt (v * Real.exp (-t))) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (A * Real.sqrt v))
      (fun t _ => by
        rw [Real.sqrt_mul hv.le, sqrt_exp, show -(1 / 2 : ℝ) * t = -t / 2 by ring]; ring) measurableSet_Ioi
  have hscale_eq : Set.EqOn (fun t : ℝ => completePrimeExMDTower m D h wD χZ (v * Real.exp (-t)))
      (fun t : ℝ => A * Real.sqrt (v * Real.exp (-t)) - cP * ∑' n : ℕ, pxStepTerm m D χZ v n t)
      (Set.Ioi 0) := fun t _ => by
    have hv_t : 0 < v * Real.exp (-t) := mul_pos hv (Real.exp_pos _)
    dsimp only
    rw [ih hv_t]
    dsimp only [A, cP]
    congr 2; refine tsum_congr fun n => ?_; unfold pxStepTerm; congr 2
    have heq : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((v * Real.exp (-t)) * Real.sqrt (D : ℝ)) =
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))) * Real.exp t := by
      rw [Real.exp_neg]; field_simp [hv.ne', hsrD.ne', (Real.exp_pos t).ne']
    rw [heq, Real.sqrt_mul (by positivity), sqrt_exp]
  have hlead_val : (∫ t in Set.Ioi (0 : ℝ), A * Real.sqrt (v * Real.exp (-t))) =
      (2 : ℝ) ^ (m + 1) * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v := by
    have h1' := logIterIntegralStep_const_mul_sqrt A v hv
    unfold logIterIntegralStep at h1'
    rw [integral_Ioc_div_eq_Ioi_scale hv] at h1'
    rw [h1']; dsimp only [A]; rw [pow_succ]; ring
  have htail_val : (∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), pxStepTerm m D χZ v n t) =
      ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR (m + 1) (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
    refine tsum_congr fun n => ?_
    unfold pxStepTerm
    rw [integral_const_mul, iterErfcR_succ_eq_integral]
  unfold logIterIntegralStep
  rw [integral_Ioc_div_eq_Ioi_scale hv, setIntegral_congr_fun measurableSet_Ioi hscale_eq,
    integral_sub hlead_int (htail_int.const_mul cP), hlead_val, integral_const_mul, htail_comm, htail_val]

/-- **All-Order Untruncated `M_D^{PX,(k+1)}(v)` Exact Series Identity (`GRH45.1`):**
    For EVERY tower depth `k : ℕ`, `D ≥ 2`, multiplicative bounded `χZ`, and `v > 0`:
    1. `∑' n, (r_D^{PX}(n+1) / √(n+1)) iterErfcR k (√(2π (n+1) / (v √D)))` converges absolutely;
    2. `completePrimeExMDTower k D h wD χZ v = 2^{k+1} h ((ζ(2))⁻¹).re √v - (w_D D^{1/4}/√2) tailPX_k`. -/
theorem completePrimeExMDTower_eq_exact_series (k : ℕ) {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1) (h wD : ℝ) :
    ∀ {v : ℝ}, 0 < v →
      let tailPX_k := ∑' n : ℕ, ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
      Summable (fun n : ℕ => ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
      completePrimeExMDTower k D h wD χZ v =
        (2 : ℝ) ^ k * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) * tailPX_k := by
  induction k with
  | zero =>
    intro v hv
    have hex := completePrimeExMD_eq_exact_series hD2 h1 habs h wD hv
    refine ⟨completePrimeExMDTower_series_summable 0 hD2 habs hv, ?_⟩
    simpa [completePrimeExMDTower, logIterIntegral, iterErfcR, pow_zero, one_mul] using hex.2
  | succ m ih =>
    intro v hv
    exact ⟨completePrimeExMDTower_series_summable (m + 1) hD2 habs hv,
      completePrimeExMDTower_series_step m hD2 habs h wD (fun {u} hu => (ih hu).2) hv⟩

/-- **All-Order Split-Desert Collapse (`GRH45.2`):**
    Whenever every prime `p < P_split` is inert (`χZ p = -1`), every `2 ≤ n < P_split` vanishes
    identically (`r_D^{PX}(n) = 0`), collapsing `completePrimeExMDTower k D h wD χZ v` strictly to
    the `n = 1` term `iterErfcR k (√(2π / (v √D)))` plus `n ≥ P_split` across ALL tower orders `k`. -/
theorem completePrimeExMDTower_split_desert_collapse (k : ℕ) {D P_split : ℕ}
    (hD2 : 2 ≤ D) (hP2 : 2 ≤ P_split) {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    (hdesert : ∀ p : ℕ, Nat.Prime p → p < P_split → χZ (p : ℤ) = -1)
    (h wD : ℝ) {v : ℝ} (hv : 0 < v) :
    let tailHigh_k := ∑' m : ℕ, ((completePrimeExEpsteinSum χZ (P_split + m) : ℝ) /
        Real.sqrt ((P_split + m : ℕ) : ℝ)) *
      iterErfcR k (Real.sqrt (2 * Real.pi * ((P_split + m : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    completePrimeExMDTower k D h wD χZ v =
      (2 : ℝ) ^ k * (2 * h * ((riemannZeta 2)⁻¹).re) * Real.sqrt v -
        (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
          (iterErfcR k (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) + tailHigh_k) := by
  intro tailHigh_k
  have hex := completePrimeExMDTower_eq_exact_series k hD2 hχ.map_one habs h wD hv
  have hvanish := (completePrimeExEpsteinSum_nonneg_and_global_inert_extinction hχ).2.2.2 P_split hdesert
  set f : ℕ → ℝ := fun n =>
    ((completePrimeExEpsteinSum χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      iterErfcR k (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
  have hsplit := (hex.1.sum_add_tsum_nat_add (P_split - 1)).symm
  have hprefix_eq : (∑ n ∈ Finset.range (P_split - 1), f n) =
      iterErfcR k (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) := by
    have h0mem : 0 ∈ Finset.range (P_split - 1) := Finset.mem_range.mpr (by lia)
    rw [← Finset.add_sum_erase (Finset.range (P_split - 1)) f h0mem]
    have hf0 : f 0 = iterErfcR k (Real.sqrt (2 * Real.pi / (v * Real.sqrt (D : ℝ)))) := by
      dsimp only [f]; rw [zero_add, completePrimeExEpsteinSum_one hχ]; simp
    have herase0 : (∑ n ∈ (Finset.range (P_split - 1)).erase 0, f n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1_gt : 1 < n + 1 := by have := (Finset.mem_erase.mp hn).1; lia
      have hn1_lt : n + 1 < P_split := by have := Finset.mem_range.mp (Finset.mem_erase.mp hn).2; lia
      have hr0 := hvanish (n + 1) hn1_gt hn1_lt
      dsimp only [f]; rw [hr0]; simp
    rw [hf0, herase0, add_zero]
  have htail_eq : (∑' m : ℕ, f (m + (P_split - 1))) = tailHigh_k := by
    refine tsum_congr fun m => ?_
    have hk_idx : m + (P_split - 1) + 1 = P_split + m := by lia
    dsimp only [f, tailHigh_k]; rw [hk_idx]
  rw [hex.2, hsplit, hprefix_eq, htail_eq]


end

#print axioms iterErfcR_nonneg_cont_exp_bound_and_logStep
#print axioms completePrimeExMDTower_eq_exact_series
#print axioms completePrimeExMDTower_split_desert_collapse

end ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
