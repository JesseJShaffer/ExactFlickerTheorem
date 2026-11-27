module

public import RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaLogMomentAsymptoticEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence

@[expose] public section

/-!
# `GRH51a` Asymptotic Core — Gamma(`1/2, 1`) Log-Moment & Euler–Mascheroni $e^{-\gamma}$ Crossing Law

1. Defines `eulerGammaConst := -(∫ u in Set.Ioi 0, Real.log u * Real.exp (-u))` (`> -1`).
2. Proves the exact Gamma(`1/2, 1`) log-moment representation of `scalarKernelF k x` (`k : ℕ`, `x > 0`).
3. Proves via tilted-Gamma dominated convergence that `-log (x_m) - 2√((m+1)(m+2)) → eulerGammaConst`
   and `log (D_max(m+2) / D_max(m)) → 8`.
-/

/-- Intrinsic Euler–Mascheroni constant `γ = -∫_0^∞ (log u) exp(-u) du`. -/
noncomputable def eulerGammaConst : ℝ :=
  -(∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u))

/-- Unique point-to-ray crossing `x_m > 0` satisfying `F_{m+2}(x_m) = 4 F_m(x_m)` (`m ≥ 1`). -/
noncomputable def crossingX (m : ℕ) (hm : 1 ≤ m) : ℝ :=
  (scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing.2.2.2.2 hm).choose

lemma crossingX_spec {m : ℕ} (hm : 1 ≤ m) :
    0 < crossingX m hm ∧ scalarKernelF (m + 2) (crossingX m hm) = 4 * scalarKernelF m (crossingX m hm) :=
  (scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing.2.2.2.2 hm).choose_spec.1

/-- Tilted-Gamma crossing scaling sequence `b_m = 2 √((m + 1)(m + 2))`. -/
noncomputable def crossingBm (m : ℕ) : ℝ :=
  2 * Real.sqrt (((m + 1 : ℕ) * (m + 2 : ℕ) : ℝ))

lemma neg_log_le_four_rpow {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
  have hneg : |Real.log u| = -Real.log u := abs_of_nonpos (Real.log_nonpos hu.le hu1)
  have h1 : -(1 / 4 : ℝ) * Real.log u = Real.log (u ^ (-(1 / 4 : ℝ))) := (Real.log_rpow hu _).symm
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-(1 / 4 : ℝ)))
  linarith

private lemma neg_log_le_eight_rpow {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| ≤ 8 * u ^ (-(1 / 8 : ℝ)) := by
  have hneg : |Real.log u| = -Real.log u := abs_of_nonpos (Real.log_nonpos hu.le hu1)
  have h1 : -(1 / 8 : ℝ) * Real.log u = Real.log (u ^ (-(1 / 8 : ℝ))) := (Real.log_rpow hu _).symm
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-(1 / 8 : ℝ)))
  linarith

private lemma log_pow_exp_le_half {r : ℕ} (hr : r ≤ 2) {u : ℝ} (hu : 1 ≤ u) :
    |Real.log u| ^ r * Real.exp (-u) ≤ 16 * Real.exp (-(1 / 2 : ℝ) * u) := by
  have hlog : |Real.log u| ≤ u := by
    rw [abs_of_nonneg (Real.log_nonneg hu)]
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hu)]
  have hexp_u : u ≤ 2 * Real.exp ((1 / 2 : ℝ) * u) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * u)]
  have hu_sq : u ^ r ≤ 16 * Real.exp ((1 / 2 : ℝ) * u) := by
    have hr0 : r = 0 ∨ r = 1 ∨ r = 2 := by lia
    rcases hr0 with rfl | rfl | rfl
    · simp; linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) * u)]
    · simp; linarith
    · have hlin : (1 / 4 : ℝ) * u ≤ Real.exp ((1 / 4 : ℝ) * u) := by
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * u)]
      have hpow2 : ((1 / 4 : ℝ) * u) ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      have hexp2 : Real.exp ((1 / 4 : ℝ) * u) ^ 2 = Real.exp ((1 / 2 : ℝ) * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
  have h1 : |Real.log u| ^ r ≤ 16 * Real.exp ((1 / 2 : ℝ) * u) :=
    (pow_le_pow_left₀ (abs_nonneg _) hlog r).trans hu_sq
  calc |Real.log u| ^ r * Real.exp (-u)
      ≤ (16 * Real.exp ((1 / 2 : ℝ) * u)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 16 * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_abs_log_pow_mul_exp_neg (r : ℕ) (hr : r ≤ 2) :
    IntegrableOn (fun u : ℝ => |Real.log u| ^ r * Real.exp (-u)) (Set.Ioi 0) := by
  have hIoc : IntegrableOn (fun u : ℝ => |Real.log u| ^ r * Real.exp (-u)) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun u : ℝ => (16 : ℝ) * u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 16)
    refine hrpow.mono' ?_ ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
    · exact (((continuous_abs.measurable.comp Real.measurable_log).pow_const r).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    · have hu0 : 0 < u := hu.1
      have hu1 : u ≤ 1 := hu.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
      have hlog : |Real.log u| ≤ 4 * u ^ (-(1 / 4 : ℝ)) := neg_log_le_four_rpow hu0 hu1
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hur : |Real.log u| ^ r ≤ 16 * u ^ (-(1 / 2 : ℝ)) := by
        have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := by positivity
        have hr0 : r = 0 ∨ r = 1 ∨ r = 2 := by lia
        rcases hr0 with rfl | rfl | rfl
        · have h12 : 1 ≤ u ^ (-(1 / 2 : ℝ)) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by norm_num)
          simp; linarith
        · have hle : u ^ (-(1 / 4 : ℝ)) ≤ u ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
          simp; linarith
        · have hsq : (4 * u ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * u ^ (-(1 / 2 : ℝ)) := by
            rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, ← Real.rpow_two, ← Real.rpow_mul hu0.le]; norm_num
          nlinarith [pow_le_pow_left₀ (abs_nonneg _) hlog 2]
      calc |Real.log u| ^ r * Real.exp (-u) ≤ |Real.log u| ^ r * 1 :=
            mul_le_mul_of_nonneg_left he1 (pow_nonneg (abs_nonneg _) _)
        _ ≤ 16 * u ^ (-(1 / 2 : ℝ)) := by linarith
  have hIoi : IntegrableOn (fun u : ℝ => |Real.log u| ^ r * Real.exp (-u)) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun u : ℝ => (16 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
      ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).1.mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul 16
    refine hexp.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    · exact (((continuous_abs.measurable.comp Real.measurable_log).pow_const r).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
      exact log_pow_exp_le_half hr (Set.mem_Ioi.mp hu).le
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact hIoc.union hIoi

private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  refine (integrableOn_abs_log_pow_mul_exp_neg 1 (by norm_num)).mono' ?_
    ((ae_restrict_mem measurableSet_Ioi).mono fun u _ => ?_)
  · exact (Real.measurable_log.mul (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  · simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma eulerGammaConst_gt_neg_one : -1 < eulerGammaConst := by
  unfold eulerGammaConst
  have hIoc_nonpos : ∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u) ≤ 0 :=
    MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun u hu =>
      mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hu.1.le hu.2) (Real.exp_pos _).le
  have hIoc_int : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioc 0 1) :=
    integrableOn_log_mul_exp_neg.mono_set Set.Ioc_subset_Ioi_self
  have hIoi1_int : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 1) :=
    integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hunion : ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) =
      (∫ u in Set.Ioc (0 : ℝ) 1, Real.log u * Real.exp (-u)) +
      (∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u)) := by
    rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi1_int,
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ => -z * Real.exp (-z)) ((u - 1) * Real.exp (-u)) u := fun u => by
    have h1 := ((hasDerivAt_id u).neg).mul ((hasDerivAt_id u).neg.exp)
    refine h1.congr_deriv ?_; simp; ring
  have hlim : Tendsto (fun z : ℝ => -z * Real.exp (-z)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ z in atTop, |-z * Real.exp (-z)| ≤ 2 * Real.exp (-(1 / 2 : ℝ) * z) := by
      rw [eventually_atTop]
      refine ⟨1, fun z hz => ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_pos (Real.exp_pos _)]
      have hz2 : z ≤ 2 * Real.exp ((1 / 2 : ℝ) * z) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * z)]
      calc z * Real.exp (-z) ≤ (2 * Real.exp ((1 / 2 : ℝ) * z)) * Real.exp (-z) :=
            mul_le_mul_of_nonneg_right hz2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * z) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlim0 : Tendsto (fun z : ℝ => (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * z)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id)).const_mul 2
    exact squeeze_zero_norm' hbd hlim0
  have hint_ub : IntegrableOn (fun u : ℝ => (u - 1) * Real.exp (-u)) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun u : ℝ => (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
      ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).1.mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul 2
    refine hexp.mono' ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu1 : 1 < u := Set.mem_Ioi.mp hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    have hu2 : u - 1 ≤ 2 * Real.exp ((1 / 2 : ℝ) * u) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * u)]
    calc (u - 1) * Real.exp (-u) ≤ (2 * Real.exp ((1 / 2 : ℝ) * u)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hval_ub : ∫ u in Set.Ioi (1 : ℝ), (u - 1) * Real.exp (-u) = Real.exp (-1) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (1 : ℝ)) (fun u _ => hder u) hint_ub hlim
    simpa using h
  have hIoi1_le : ∫ u in Set.Ioi (1 : ℝ), Real.log u * Real.exp (-u) ≤ Real.exp (-1) := by
    rw [← hval_ub]
    refine setIntegral_mono_on hIoi1_int hint_ub measurableSet_Ioi fun u hu =>
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hu)) (Real.exp_pos _).le
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma erfcR_sqrt_eq_gammaHalf {x : ℝ} (hx : 0 < x) :
    erfcR (Real.sqrt x) = (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) := by
  unfold erfcR
  have himg : (fun y : ℝ => y ^ 2) '' Set.Ioi (Real.sqrt x) = Set.Ioi x := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hx, hy]) hy
      rwa [Real.sq_sqrt hx.le] at hsq
    · intro hu
      refine ⟨Real.sqrt u, Real.sqrt_lt_sqrt hx.le hu, Real.sq_sqrt (lt_trans hx hu).le⟩
  have hder : ∀ y ∈ Set.Ioi (Real.sqrt x), HasDerivWithinAt (fun z : ℝ => z ^ 2) (2 * y) (Set.Ioi (Real.sqrt x)) y :=
    fun y _ => ((hasDerivAt_pow 2 y).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun y : ℝ => y ^ 2) (Set.Ioi (Real.sqrt x)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hp1 : 0 ≤ y₁ := (lt_trans (Real.sqrt_pos.mpr hx) hy₁).le
    have hp2 : 0 ≤ y₂ := (lt_trans (Real.sqrt_pos.mpr hx) hy₂).le
    nlinarith [sq_nonneg (y₁ - y₂)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj
    (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))
  rw [himg] at hchg
  rw [hchg]
  have hrew : (∫ y in Set.Ioi (Real.sqrt x), |2 * y| • ((y ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2)))) =
      2 * ∫ y in Set.Ioi (Real.sqrt x), Real.exp (-(y ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := lt_trans (Real.sqrt_pos.mpr hx) hy
    rw [smul_eq_mul, abs_of_pos (by linarith)]
    have hrp : (y ^ 2) ^ (-(1 / 2 : ℝ)) = y⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hy0.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hrp]; field_simp [hy0.ne']
  rw [hrew]; ring

private lemma integrableOn_gammaHalf_log_pow {k : ℕ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k) (Set.Ioi x) := by
  have hlog : ∀ u ∈ Set.Ioi x, 0 ≤ Real.log (u / x) ∧ Real.log (u / x) ≤ u / x := fun u hu => by
    have hux : 1 < u / x := (one_lt_div hx).mpr (Set.mem_Ioi.mp hu)
    exact ⟨Real.log_nonneg hux.le, (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩
  let C : ℝ := x ^ (-(1 / 2 : ℝ)) * (2 / x) ^ k * (Nat.factorial k : ℝ)
  refine ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).1.mono_set
      (Set.Ioi_subset_Ioi hx.le)).const_mul C |>.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
  · exact ((continuousOn_id.rpow_const fun _ hu => Or.inl (lt_trans hx (Set.mem_Ioi.mp hu)).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn |>.mul
        ((Real.continuousOn_log.comp (continuousOn_id.div_const x) fun _ hu =>
          (div_pos (lt_trans hx (Set.mem_Ioi.mp hu)) hx).ne').pow k)).aestronglyMeasurable measurableSet_Ioi
  · have hu0 : 0 < u := lt_trans hx (Set.mem_Ioi.mp hu)
    have hl := hlog u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
      (pow_nonneg hl.1 _))]
    have hfac : ((1 / 2 : ℝ) * u) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * u) (by positivity) k)).trans_eq (mul_comm _ _)
    have hpow : (Real.log (u / x)) ^ k ≤ (2 / x) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u) := by
      have h1 : (Real.log (u / x)) ^ k ≤ (u / x) ^ k := pow_le_pow_left₀ hl.1 hl.2 k
      have h2 : (u / x) ^ k = (2 / x) ^ k * ((1 / 2 : ℝ) * u) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hx.ne']
      calc (Real.log (u / x)) ^ k ≤ (2 / x) ^ k * ((1 / 2 : ℝ) * u) ^ k := h1.trans_eq h2
        _ ≤ (2 / x) ^ k * ((Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (2 / x) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u) := by ring
    have hrle : u ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx (Set.mem_Ioi.mp hu).le (by norm_num)
    calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k
        ≤ x ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * ((2 / x) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrle (Real.exp_pos _).le) hpow
            (pow_nonneg hl.1 _) (by positivity)
      _ = C * Real.exp (-(1 / 2 : ℝ) * u) := by
          dsimp only [C]
          have he : Real.exp (-u) * Real.exp ((1 / 2 : ℝ) * u) = Real.exp (-(1 / 2 : ℝ) * u) := by
            rw [← Real.exp_add]; congr 1; ring
          calc x ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * ((2 / x) ^ k * (Nat.factorial k : ℝ) * Real.exp ((1 / 2 : ℝ) * u))
              = x ^ (-(1 / 2 : ℝ)) * (2 / x) ^ k * (Nat.factorial k : ℝ) * (Real.exp (-u) * Real.exp ((1 / 2 : ℝ) * u)) := by ring
            _ = x ^ (-(1 / 2 : ℝ)) * (2 / x) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / 2 : ℝ) * u) := by rw [he]

lemma scalarKernelF_eq_gammaLogMoment (k : ℕ) {x : ℝ} (hx : 0 < x) :
    scalarKernelF k x = (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
      ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k := by
  cases k with
  | zero =>
    unfold scalarKernelF ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine.iterErfcR
    rw [erfcR_sqrt_eq_gammaHalf hx, Nat.factorial_zero, Nat.cast_one, one_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp
  | succ m =>
    rw [scalarKernelF_gammaIntegral_mlr_ratioAntitone_and_uniqueCrossing.1 m hx]
    have hinner_eq : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ m * scalarKernelF 0 (x * Real.exp t) =
        (1 / Real.sqrt Real.pi) *
          ∫ u in Set.Ioi (x * Real.exp t), t ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) := fun t _ => by
      unfold scalarKernelF ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine.iterErfcR
      rw [erfcR_sqrt_eq_gammaHalf (mul_pos hx (Real.exp_pos t)), mul_left_comm]
      congr 1
      rw [← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_eq, integral_const_mul]
    let S_tup : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ x * Real.exp p.1 < p.2}
    have hS_meas : MeasurableSet S_tup :=
      measurableSet_lt measurable_const measurable_fst |>.inter
        (measurableSet_lt (measurable_const.mul (Real.continuous_exp.comp continuous_fst).measurable) measurable_snd)
    let G : ℝ × ℝ → ℝ := S_tup.indicator fun p => p.1 ^ m * (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-p.2))
    let G2 : ℝ → ℝ → ℝ := fun t u => G (t, u)
    have hG_int : Integrable G (volume.prod volume) := by
      have hg1 : Integrable ((Set.Ioi (0 : ℝ)).indicator fun t : ℝ => t ^ m * Real.exp (-(x / 4) * t)) := by
        have hint1 : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(x / 4) * t)) (Set.Ioi 0) := by
          let C1 : ℝ := (8 / x) ^ m * (Nat.factorial m : ℝ)
          refine ((integrableOn_and_integral_exp_neg_Ioi (by positivity : 0 < x / 8)).1.const_mul C1).mono' ?_
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
          · exact ((continuous_id.pow m).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          · have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le)]
            have hf1 := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
              (Real.pow_div_factorial_le_exp ((x / 8) * t) (by positivity) m)).trans_eq (mul_comm _ _)
            have hpow : t ^ m = (8 / x) ^ m * ((x / 8) * t) ^ m := by
              rw [← mul_pow]; congr 1; field_simp [hx.ne']
            have hexp_t : Real.exp ((x / 8) * t) * Real.exp (-(x / 4) * t) = Real.exp (-(x / 8) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc t ^ m * Real.exp (-(x / 4) * t)
                = ((8 / x) ^ m * ((x / 8) * t) ^ m) * Real.exp (-(x / 4) * t) := by rw [hpow]
              _ ≤ ((8 / x) ^ m * ((Nat.factorial m : ℝ) * Real.exp ((x / 8) * t))) * Real.exp (-(x / 4) * t) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 (by positivity)) (Real.exp_pos _).le
              _ = C1 * Real.exp (-(x / 8) * t) := by
                    dsimp only [C1]; rw [mul_assoc, mul_assoc, hexp_t, ← mul_assoc]
        exact hint1.integrable_indicator measurableSet_Ioi
      have hg2_on : IntegrableOn (fun u : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi x) :=
        ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).1.mono_set
          (Set.Ioi_subset_Ioi hx.le)).const_mul (x ^ (-(1 / 2 : ℝ)))
      have hg2 : Integrable ((Set.Ioi x).indicator fun u : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * u)) :=
        hg2_on.integrable_indicator measurableSet_Ioi
      refine (hg1.mul_prod hg2).mono ?_ (ae_of_all _ fun p => ?_)
      · refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ hS_meas)
        exact (measurable_fst.pow_const m).mul
          ((measurable_snd.pow_const (-(1 / 2 : ℝ))).mul (Real.continuous_exp.comp continuous_snd.neg).measurable)
      · by_cases hp : p ∈ S_tup
        · have hp1 : 0 < p.1 := hp.1
          have hex_lt : x < p.2 := lt_of_le_of_lt (le_mul_of_one_le_right hx.le (Real.one_le_exp hp1.le)) hp.2
          have hp2 : 0 < p.2 := lt_trans hx hex_lt
          have hnn : 0 ≤ p.1 ^ m * (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-p.2)) :=
            mul_nonneg (pow_nonneg hp1.le _) (mul_nonneg (Real.rpow_nonneg hp2.le _) (Real.exp_pos _).le)
          have hrle : p.2 ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hx hex_lt.le (by norm_num)
          have hexp_half : Real.exp (-(1 / 2 : ℝ) * p.2) ≤ Real.exp (-(x / 4) * p.1) := by
            apply Real.exp_le_exp.mpr
            have h1p : x * (1 + p.1) ≤ x * Real.exp p.1 :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp p.1]) hx.le
            have hxp : x * p.1 ≤ p.2 := by nlinarith [hx, hp1, h1p, hp.2]
            linarith
          have hexp_split : Real.exp (-p.2) = Real.exp (-(1 / 2 : ℝ) * p.2) * Real.exp (-(1 / 2 : ℝ) * p.2) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp only [G]
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp1, Set.indicator_of_mem hex_lt,
            Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp1.le _) (Real.exp_pos _).le)
              (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le))]
          calc p.1 ^ m * (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-p.2))
              ≤ p.1 ^ m * (x ^ (-(1 / 2 : ℝ)) * (Real.exp (-(1 / 2 : ℝ) * p.2) * Real.exp (-(1 / 2 : ℝ) * p.2))) := by
                  rw [hexp_split]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrle (by positivity)) (pow_nonneg hp1.le _)
            _ ≤ p.1 ^ m * (x ^ (-(1 / 2 : ℝ)) * (Real.exp (-(x / 4) * p.1) * Real.exp (-(1 / 2 : ℝ) * p.2))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le)
                    (Real.rpow_nonneg hx.le _)) (pow_nonneg hp1.le _)
            _ = (p.1 ^ m * Real.exp (-(x / 4) * p.1)) * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * p.2)) := by ring
        · dsimp only [G]; rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
    have hswap := MeasureTheory.integral_integral_swap (show Integrable (Function.uncurry G2) _ from hG_int)
    have hlhs : (∫ t : ℝ, ∫ u : ℝ, G2 t u) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (x * Real.exp t), t ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) := by
      have hrow : ∀ t : ℝ, (∫ u : ℝ, G2 t u) =
          (Set.Ioi (0 : ℝ)).indicator (fun t => ∫ u in Set.Ioi (x * Real.exp t), t ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) t := by
        intro t; by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht]
          have hind : (fun u => G2 t u) = (Set.Ioi (x * Real.exp t)).indicator
              (fun u => t ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) := by
            ext u; dsimp only [G2, G]; by_cases hu : x * Real.exp t < u <;> simp [S_tup, ht, hu]
          rw [hind, integral_indicator measurableSet_Ioi]
        · rw [Set.indicator_of_notMem ht]
          exact integral_eq_zero_of_ae (Eventually.of_forall fun u =>
            Set.indicator_of_notMem (fun (h : (t, u) ∈ S_tup) => ht h.1) _)
      simp_rw [hrow, integral_indicator measurableSet_Ioi]
    have hrhs : (∫ u : ℝ, ∫ t : ℝ, G2 t u) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ (m + 1) := by
      have hcol : ∀ u : ℝ, (∫ t : ℝ, G2 t u) =
          (Set.Ioi x).indicator (fun u => (1 / ((m + 1 : ℕ) : ℝ)) *
            (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ (m + 1))) u := by
        intro u; by_cases hu : x < u
        · rw [Set.indicator_of_mem hu]
          have hlog_pos : 0 < Real.log (u / x) := Real.log_pos ((one_lt_div hx).mpr hu)
          have hind : (fun t => G2 t u) = (Set.Ioo (0 : ℝ) (Real.log (u / x))).indicator
              (fun t => t ^ m * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) := by
            ext t; dsimp only [G2, G]
            have hlt_iff : x * Real.exp t < u ↔ t < Real.log (u / x) := by
              rw [mul_comm, ← lt_div_iff₀ hx, ← Real.lt_log_iff_exp_lt (div_pos (lt_trans hx hu) hx)]
            by_cases ht : 0 < t ∧ t < Real.log (u / x)
            · have hmem : (t, u) ∈ S_tup := ⟨ht.1, hlt_iff.mpr ht.2⟩
              simp [hmem, ht]
            · have hnmem : (t, u) ∉ S_tup := fun h => ht ⟨h.1, hlt_iff.mp h.2⟩
              simp [hnmem, ht]
          rw [hind, integral_indicator measurableSet_Ioo,
            MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hlog_pos.le, intervalIntegral.integral_mul_const,
            integral_pow]
          push_cast; ring
        · rw [Set.indicator_of_notMem hu]
          exact integral_eq_zero_of_ae (Eventually.of_forall fun t =>
            Set.indicator_of_notMem (fun (h : (t, u) ∈ S_tup) =>
              hu (lt_of_le_of_lt (le_mul_of_one_le_right hx.le (Real.one_le_exp h.1.le)) h.2)) _)
      simp_rw [hcol, integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [← hlhs, hswap, hrhs]
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hfac]; field_simp [hm1, hfm, hpi]

lemma crossingBm_ge (m : ℕ) : 2 * (m : ℝ) + 2 < crossingBm m := by
  unfold crossingBm
  have h1 : (2 * (m : ℝ) + 2) ^ 2 < (2 * Real.sqrt (((m + 1 : ℕ) * (m + 2 : ℕ) : ℝ))) ^ 2 := by
    have hsq : (Real.sqrt (((m + 1 : ℕ) * (m + 2 : ℕ) : ℝ))) ^ 2 = ((m + 1 : ℕ) * (m + 2 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq]
    push_cast; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1

noncomputable def tiltedMomentIntegrand (A : ℝ) (m r : ℕ) (u : ℝ) : ℝ :=
  (Set.Ioi (Real.exp (-A))).indicator
    (fun u => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ r) u

lemma tiltedGammaMoment_tendsto (c : ℝ) (r : ℕ) (hr : r ≤ 2) :
    Tendsto (fun m : ℕ => ∫ u in Set.Ioi (0 : ℝ), tiltedMomentIntegrand (crossingBm m + c) m r u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ r)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * |c| + 4)
  have hN0_ineq : ∀ k : ℕ, let n := k + N₀; (4 : ℝ) * (n : ℝ) ≤ 3 * (crossingBm n + c) ∧ 1 ≤ crossingBm n + c := fun k => by
    dsimp only
    have hbm := crossingBm_ge (k + N₀)
    have hkn : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ k
    have h1 : 4 * |c| + 4 < ((k + N₀ : ℕ) : ℝ) := lt_of_lt_of_le hN₀ hkn
    have h2 : -c ≤ |c| := neg_le_abs c
    exact ⟨by linarith, by linarith⟩
  have hshift : Tendsto (fun k : ℕ =>
      ∫ u in Set.Ioi (0 : ℝ), tiltedMomentIntegrand (crossingBm (k + N₀) + c) (k + N₀) r u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ r)) := by
    let dom : ℝ → ℝ := fun u =>
      if u ≤ 1 then 64 * u ^ (-(3 / 4 : ℝ)) else 64 * Real.exp (-(1 / 4 : ℝ) * u)
    have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
      have h1 : IntegrableOn dom (Set.Ioc 0 1) := by
        have hrp : IntegrableOn (fun u : ℝ => (64 : ℝ) * u ^ (-(3 / 4 : ℝ))) (Set.Ioc 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul 64)
        exact hrp.congr_fun (fun u hu => by dsimp only [dom]; simp [hu.2]) measurableSet_Ioc
      have h2 : IntegrableOn dom (Set.Ioi 1) := by
        have hexp : IntegrableOn (fun u : ℝ => (64 : ℝ) * Real.exp (-(1 / 4 : ℝ) * u)) (Set.Ioi 1) :=
          ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 4)).1.mono_set
            (Set.Ioi_subset_Ioi zero_le_one)).const_mul 64
        exact hexp.congr_fun (fun u hu => by dsimp only [dom]; simp [not_le.mpr (Set.mem_Ioi.mp hu)]) measurableSet_Ioi
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact h1.union h2
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro k
      set n := k + N₀
      set A := crossingBm n + c
      refine (Measurable.indicator ?_ measurableSet_Ioi).aestronglyMeasurable
      exact (((measurable_id.pow_const (-(1 / 2 : ℝ))).mul (Real.continuous_exp.comp continuous_neg).measurable).mul
        ((measurable_const.add (Real.measurable_log.div_const A)).pow_const n)).mul (Real.measurable_log.pow_const r)
    · intro k
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      set n := k + N₀
      set A := crossingBm n + c
      have hA_pos : 0 < A := by linarith [(hN0_ineq k).2]
      have hnA : (n : ℝ) / A ≤ 3 / 4 := (div_le_iff₀ hA_pos).mpr (by linarith [(hN0_ineq k).1])
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      unfold tiltedMomentIntegrand
      by_cases hmem : Real.exp (-A) < u
      · rw [Set.indicator_of_mem hmem]
        have h1log_pos : 0 ≤ 1 + Real.log u / A := by
          have hl : -A < Real.log u := (Real.lt_log_iff_exp_lt hu0).mpr hmem
          have := div_le_div_of_nonneg_right hl.le hA_pos.le
          rw [neg_div, div_self hA_pos.ne'] at this
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg h1log_pos _), abs_pow]
        by_cases hu1 : u ≤ 1
        · dsimp only [dom]; simp only [hu1, ↓reduceIte]
          have hlog_le : 1 + Real.log u / A ≤ 1 := by
            have := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hu0.le hu1) hA_pos.le
            linarith
          have hpow_le : (1 + Real.log u / A) ^ n ≤ 1 := pow_le_one₀ h1log_pos hlog_le
          have hr_le : |Real.log u| ^ r ≤ 64 * u ^ (-(1 / 4 : ℝ)) := by
            have h1 := neg_log_le_four_rpow hu0 hu1
            have hnn4 : 0 ≤ u ^ (-(1 / 4 : ℝ)) := by positivity
            have hr0 : r = 0 ∨ r = 1 ∨ r = 2 := by lia
            rcases hr0 with rfl | rfl | rfl
            · have : 1 ≤ u ^ (-(1 / 4 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by norm_num)
              simp; linarith
            · simp; linarith
            · have hle8 : |Real.log u| ≤ 8 * u ^ (-(1 / 8 : ℝ)) := neg_log_le_eight_rpow hu0 hu1
              have h2 := pow_le_pow_left₀ (abs_nonneg _) hle8 2
              have heq : (8 * u ^ (-(1 / 8 : ℝ))) ^ 2 = 64 * u ^ (-(1 / 4 : ℝ)) := by
                rw [mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num, ← Real.rpow_two, ← Real.rpow_mul hu0.le]; norm_num
              linarith
          have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hurpow : u ^ (-(1 / 2 : ℝ)) * (64 * u ^ (-(1 / 4 : ℝ))) = 64 * u ^ (-(3 / 4 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hu0]; norm_num
          calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ n * |Real.log u| ^ r
              ≤ u ^ (-(1 / 2 : ℝ)) * 1 * 1 * (64 * u ^ (-(1 / 4 : ℝ))) := by gcongr
            _ = 64 * u ^ (-(3 / 4 : ℝ)) := by rw [mul_one, mul_one]; exact hurpow
        · dsimp only [dom]; simp only [hu1, ↓reduceIte]
          have hu1' : 1 < u := lt_of_not_ge hu1
          have h1e : (1 + Real.log u / A) ^ n ≤ u ^ (3 / 4 : ℝ) := by
            have h1 : 1 + Real.log u / A ≤ Real.exp (Real.log u / A) := by
              linarith [Real.add_one_le_exp (Real.log u / A)]
            have h2 := pow_le_pow_left₀ h1log_pos h1 n
            rw [← Real.exp_natCast_mul] at h2
            have h3 : (n : ℝ) * (Real.log u / A) ≤ (3 / 4 : ℝ) * Real.log u := by
              calc (n : ℝ) * (Real.log u / A) = ((n : ℝ) / A) * Real.log u := by ring
                _ ≤ (3 / 4 : ℝ) * Real.log u := mul_le_mul_of_nonneg_right hnA (Real.log_nonneg hu1'.le)
            calc (1 + Real.log u / A) ^ n ≤ Real.exp ((n : ℝ) * (Real.log u / A)) := h2
              _ ≤ Real.exp ((3 / 4 : ℝ) * Real.log u) := Real.exp_le_exp.mpr h3
              _ = u ^ (3 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hu0, mul_comm]
          have hcomb : u ^ (-(1 / 2 : ℝ)) * (1 + Real.log u / A) ^ n ≤ u ^ (1 / 4 : ℝ) := by
            calc u ^ (-(1 / 2 : ℝ)) * (1 + Real.log u / A) ^ n
                ≤ u ^ (-(1 / 2 : ℝ)) * u ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1e (Real.rpow_nonneg hu0.le _)
              _ = u ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
          have hlog_u : |Real.log u| ^ r ≤ u ^ 2 := by
            have h1 : |Real.log u| ≤ u := by
              rw [abs_of_nonneg (Real.log_nonneg hu1'.le)]
              linarith [Real.log_le_sub_one_of_pos hu0]
            calc |Real.log u| ^ r ≤ u ^ r := pow_le_pow_left₀ (abs_nonneg _) h1 r
              _ ≤ u ^ 2 := pow_le_pow_right₀ hu1'.le hr
          have hu_rpow : u ^ (1 / 4 : ℝ) * u ^ 2 ≤ 64 * Real.exp ((3 / 4 : ℝ) * u) := by
            have hub : u ^ (1 / 4 : ℝ) ≤ u := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num : (1 / 4 : ℝ) ≤ 1)
            have hlin : (1 / 4 : ℝ) * u ≤ Real.exp ((1 / 4 : ℝ) * u) := by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * u)]
            have h3 : ((1 / 4 : ℝ) * u) ^ 3 ≤ Real.exp ((1 / 4 : ℝ) * u) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
            have he3 : Real.exp ((1 / 4 : ℝ) * u) ^ 3 = Real.exp ((3 / 4 : ℝ) * u) := by
              rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * ((1 / 4 : ℝ) * u) = (3 / 4 : ℝ) * u by push_cast; ring]
            have hlu : u ^ (1 / 4 : ℝ) * u ^ 2 ≤ u ^ 3 := by nlinarith
            nlinarith [h3, he3]
          calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ n * |Real.log u| ^ r
              = (u ^ (-(1 / 2 : ℝ)) * (1 + Real.log u / A) ^ n) * |Real.log u| ^ r * Real.exp (-u) := by ring
            _ ≤ u ^ (1 / 4 : ℝ) * u ^ 2 * Real.exp (-u) := by gcongr
            _ ≤ (64 * Real.exp ((3 / 4 : ℝ) * u)) * Real.exp (-u) := mul_le_mul_of_nonneg_right hu_rpow (Real.exp_pos _).le
            _ = 64 * Real.exp (-(1 / 4 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        dsimp only [dom]; split_ifs <;> positivity [Real.rpow_nonneg hu0.le (-(3 / 4 : ℝ)), Real.exp_pos (-(1 / 4 : ℝ) * u)]
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hA_top : Tendsto (fun k : ℕ => crossingBm (k + N₀) + c) atTop atTop := by
        refine tendsto_atTop_mono (fun k : ℕ =>
          show 2 * ((k + N₀ : ℕ) : ℝ) + 2 + c ≤ crossingBm (k + N₀) + c by linarith [crossingBm_ge (k + N₀)]) ?_
        have hlin : (fun k : ℕ => 2 * ((k + N₀ : ℕ) : ℝ) + 2 + c) =
            (fun k : ℕ => 2 * (k : ℝ) + (2 * (N₀ : ℝ) + 2 + c)) := by
          ext k; push_cast; ring
        rw [hlin]
        exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      have hratio : Tendsto (fun k : ℕ => ((k + N₀ : ℕ) : ℝ) / (crossingBm (k + N₀) + c)) atTop (𝓝 (1 / 2 : ℝ)) := by
        have hstep : Tendsto (fun n : ℕ => (n : ℝ) / (crossingBm n + c)) atTop (𝓝 (1 / 2 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
            have hs : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2) =
                (1 + 1 / (n : ℝ)) * (1 + 2 / (n : ℝ)) := by
              rw [eventually_atTop]; refine ⟨1, fun n hn => ?_⟩
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
              field_simp [hn0]
            refine Tendsto.congr' (hs.mono fun _ h => h.symm) ?_
            have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
            have ht1 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add ht0
            have ht2 : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 1) := by
              have h20 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
                simpa [div_eq_mul_inv] using ht0.const_mul 2
              simpa using tendsto_const_nhds.add h20
            simpa using ht1.mul ht2
          have hsq : Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ)) atTop (𝓝 1) := by
            have hs : ∀ᶠ n : ℕ in atTop, Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ) =
                Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2) / (n : ℝ) ^ 2) := by
              rw [eventually_atTop]; refine ⟨1, fun n hn => ?_⟩
              have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn0.le]
            refine Tendsto.congr' (hs.mono fun _ h => h.symm) ?_
            have hc := (Real.continuous_sqrt.tendsto 1).comp h1
            simpa [Function.comp_def, Real.sqrt_one] using hc
          have hden : Tendsto (fun n : ℕ => (crossingBm n + c) / (n : ℝ)) atTop (𝓝 2) := by
            have hc0 : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
              have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul c
              simpa [div_eq_mul_inv] using h
            have hrew : ∀ n : ℕ, (crossingBm n + c) / (n : ℝ) =
                2 * (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (n : ℝ)) + c / (n : ℝ) := fun n => by
              unfold crossingBm; push_cast; ring
            simp_rw [hrew]
            simpa using (tendsto_const_nhds.mul hsq).add hc0
          have hinv := hden.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
          refine (hinv.congr' (eventually_atTop.mpr ⟨1, fun n _ => inv_div _ _⟩)).trans_eq (by norm_num)
        exact hstep.comp (tendsto_add_atTop_nat N₀)
      have hlog_lim : Tendsto (fun k : ℕ =>
          ((k + N₀ : ℕ) : ℝ) * Real.log (1 + Real.log u / (crossingBm (k + N₀) + c))) atTop
            (𝓝 ((1 / 2 : ℝ) * Real.log u)) := by
        have hy0 : Tendsto (fun k : ℕ => Real.log u / (crossingBm (k + N₀) + c)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hA_top
        have hderiv : HasDerivAt (fun y : ℝ => Real.log (1 + y)) 1 0 := by
          simpa using ((hasDerivAt_id 0).const_add 1).log (by norm_num)
        have hd_slope : Tendsto (fun y : ℝ => Real.log (1 + y) / y) (𝓝[≠] 0) (𝓝 1) := by
          refine hderiv.tendsto_slope_zero.congr fun y => ?_
          simp [div_eq_inv_mul]
        have hy_lim : Tendsto (fun k : ℕ =>
            (crossingBm (k + N₀) + c) * Real.log (1 + Real.log u / (crossingBm (k + N₀) + c))) atTop
              (𝓝 (Real.log u)) := by
          by_cases hlu : Real.log u = 0
          · simp [hlu]
          · have hmem : ∀ᶠ k in atTop, Real.log u / (crossingBm (k + N₀) + c) ≠ 0 :=
              (hA_top.eventually_gt_atTop 0).mono fun k hk => div_ne_zero hlu hk.ne'
            have hcomp := (hd_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hy0, hmem⟩)).const_mul (Real.log u)
            rw [mul_one] at hcomp
            refine hcomp.congr' ((hA_top.eventually_gt_atTop 0).mono fun k hk => ?_)
            dsimp only [Function.comp_def]
            field_simp [hlu, hk.ne']
        refine (hratio.mul hy_lim).congr (fun k => ?_)
        have hAk : crossingBm (k + N₀) + c ≠ 0 := by linarith [(hN0_ineq k).2]
        field_simp [hAk]
      have hexp_lim : Tendsto (fun k : ℕ =>
          (1 + Real.log u / (crossingBm (k + N₀) + c)) ^ (k + N₀)) atTop (𝓝 (u ^ (1 / 2 : ℝ))) := by
        have hev : ∀ᶠ k in atTop,
            (1 + Real.log u / (crossingBm (k + N₀) + c)) ^ (k + N₀) =
              Real.exp (((k + N₀ : ℕ) : ℝ) * Real.log (1 + Real.log u / (crossingBm (k + N₀) + c))) := by
          refine (hA_top.eventually_gt_atTop (|Real.log u|)).mono fun k hk => ?_
          have hpos : 0 < 1 + Real.log u / (crossingBm (k + N₀) + c) := by
            have hA0 : 0 < crossingBm (k + N₀) + c := lt_of_le_of_lt (abs_nonneg _) hk
            have := abs_div (Real.log u) (crossingBm (k + N₀) + c)
            rw [abs_of_pos hA0] at this
            have hlt1 : |Real.log u / (crossingBm (k + N₀) + c)| < 1 := by rw [this, div_lt_one hA0]; exact hk
            linarith [(abs_lt.mp hlt1).1]
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
        refine (Real.continuous_exp.tendsto _ |>.comp hlog_lim).congr' (hev.mono fun _ h => h.symm) |>.trans_eq ?_
        rw [Real.rpow_def_of_pos hu0, mul_comm]
      have hind_lim : ∀ᶠ k in atTop,
          tiltedMomentIntegrand (crossingBm (k + N₀) + c) (k + N₀) r u =
            u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / (crossingBm (k + N₀) + c)) ^ (k + N₀) *
              (Real.log u) ^ r := by
        refine (hA_top.eventually_gt_atTop (-Real.log u)).mono fun k hk => ?_
        have hmem : Real.exp (-(crossingBm (k + N₀) + c)) < u := by
          rw [← Real.lt_log_iff_exp_lt hu0]; linarith
        exact Set.indicator_of_mem hmem _
      have hfin : Tendsto (fun k : ℕ =>
          u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / (crossingBm (k + N₀) + c)) ^ (k + N₀) *
            (Real.log u) ^ r) atTop (𝓝 (Real.exp (-u) * (Real.log u) ^ r)) := by
        have hmul := (hexp_lim.const_mul (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))).mul_const ((Real.log u) ^ r)
        refine (hmul.congr (fun _ => by ring)).trans_eq (congrArg 𝓝 ?_)
        have hsq_eq : u ^ (-(1 / 2 : ℝ)) * u ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hu0]; norm_num
        calc (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * u ^ (1 / 2 : ℝ) * Real.log u ^ r
            = (u ^ (-(1 / 2 : ℝ)) * u ^ (1 / 2 : ℝ)) * (Real.exp (-u) * Real.log u ^ r) := by ring
          _ = Real.exp (-u) * Real.log u ^ r := by rw [hsq_eq, one_mul]
      exact hfin.congr' (hind_lim.mono fun _ h => h.symm)
  exact (Filter.tendsto_add_atTop_iff_nat N₀).mp hshift

lemma moment_integrable_of_tilted {A : ℝ} (hA : 0 < A) (m r : ℕ) (hr : r ≤ 2) :
    IntegrableOn (tiltedMomentIntegrand A m r) (Set.Ioi 0) := by
  have hx : 0 < Real.exp (-A) := Real.exp_pos (-A)
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ m)
      (Set.Ioi (Real.exp (-A))) := integrableOn_gammaHalf_log_pow hx
  have h2 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ (m + 2))
      (Set.Ioi (Real.exp (-A))) := integrableOn_gammaHalf_log_pow hx
  have hdom_Ioi : IntegrableOn (fun u : ℝ => (4 * (1 + A ^ 2) / A ^ m) *
      (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ m +
       u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / Real.exp (-A))) ^ (m + 2)))
      (Set.Ioi (Real.exp (-A))) := (h1.add h2).const_mul _
  have hIoi : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * (Real.log u) ^ r)
      (Set.Ioi (Real.exp (-A))) := by
    refine hdom_Ioi.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    · refine (((continuousOn_id.rpow_const fun _ hu => Or.inl (lt_trans hx (Set.mem_Ioi.mp hu)).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn |>.mul
        ((continuousOn_const.add ((Real.continuousOn_log.mono fun _ hu => (lt_trans hx (Set.mem_Ioi.mp hu)).ne').div_const A)).pow m)).mul
        ((Real.continuousOn_log.mono fun _ hu => (lt_trans hx (Set.mem_Ioi.mp hu)).ne').pow r)).aestronglyMeasurable
        measurableSet_Ioi
    · have hu0 : 0 < u := lt_trans hx (Set.mem_Ioi.mp hu)
      have hL_nn : 0 ≤ Real.log (u / Real.exp (-A)) :=
        Real.log_nonneg ((one_lt_div hx).mpr (Set.mem_Ioi.mp hu)).le
      have hL_eq : Real.log (u / Real.exp (-A)) = A * (1 + Real.log u / A) := by
        rw [Real.log_div hu0.ne' hx.ne', Real.log_exp]; field_simp [hA.ne']; ring
      have hlog_bd : |Real.log u| ≤ Real.log (u / Real.exp (-A)) + A := by
        have : Real.log u = Real.log (u / Real.exp (-A)) - A := by
          rw [Real.log_div hu0.ne' hx.ne', Real.log_exp]; ring
        rw [this]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hL_nn, abs_of_pos hA])
      have hr_bd : |Real.log u| ^ r ≤ 4 * (1 + A ^ 2) * (1 + Real.log (u / Real.exp (-A)) ^ 2) := by
        have hr0 : r = 0 ∨ r = 1 ∨ r = 2 := by lia
        rcases hr0 with rfl | rfl | rfl
        · simp; nlinarith [sq_nonneg A, sq_nonneg (Real.log (u / Real.exp (-A)))]
        · simp
          nlinarith [sq_nonneg (A - 1), sq_nonneg (Real.log (u / Real.exp (-A)) - 1), hlog_bd]
        · have h2 := pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2
          nlinarith [sq_nonneg (Real.log (u / Real.exp (-A)) - A), sq_nonneg (A * Real.log (u / Real.exp (-A)) - 1)]
      have h1_pos : 0 ≤ 1 + Real.log u / A := by
        have := div_nonneg hL_nn hA.le
        rwa [hL_eq, mul_div_cancel_left₀ _ hA.ne'] at this
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg h1_pos _), abs_pow]
      have hpow_m : (1 + Real.log u / A) ^ m = (1 / A ^ m) * Real.log (u / Real.exp (-A)) ^ m := by
        rw [hL_eq, mul_pow]; field_simp [hA.ne']
      calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (1 + Real.log u / A) ^ m * |Real.log u| ^ r
          = (1 / A ^ m) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * Real.log (u / Real.exp (-A)) ^ m) * |Real.log u| ^ r := by
              rw [hpow_m]; ring
        _ ≤ (1 / A ^ m) * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * Real.log (u / Real.exp (-A)) ^ m) *
              (4 * (1 + A ^ 2) * (1 + Real.log (u / Real.exp (-A)) ^ 2)) := by gcongr
        _ = (4 * (1 + A ^ 2) / A ^ m) *
              (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * Real.log (u / Real.exp (-A)) ^ m +
               u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * Real.log (u / Real.exp (-A)) ^ (m + 2)) := by
              rw [pow_add]; ring
  exact (hIoi.integrable_indicator measurableSet_Ioi).integrableOn

/-- **Exact Gamma(`1/2, 1`) Log-Moment & Tilted Dominated-Convergence Core (`GRH51a` Base):** -/
theorem scalarKernelF_gammaLogMoment_and_tilted_tendsto :
    (-1 < eulerGammaConst) ∧
    (∀ (k : ℕ) {x : ℝ}, 0 < x →
      scalarKernelF k x = (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
        ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k) ∧
    (∀ (c : ℝ) (r : ℕ), r ≤ 2 →
      Tendsto (fun m : ℕ => ∫ u in Set.Ioi (0 : ℝ), tiltedMomentIntegrand (crossingBm m + c) m r u)
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (Real.log u) ^ r))) :=
  ⟨eulerGammaConst_gt_neg_one, fun k _ hx => scalarKernelF_eq_gammaLogMoment k hx, tiltedGammaMoment_tendsto⟩

end

#print axioms scalarKernelF_gammaLogMoment_and_tilted_tendsto

end ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaLogMomentAsymptoticEngine
