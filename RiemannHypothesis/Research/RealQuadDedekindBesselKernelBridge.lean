module

public import RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers

@[expose] public section

/-!
# `GRH25.1` — Universal Real Quadratic Dedekind Bessel Series Identity & Continuity

Proves `dedekindQuadKernel_even_eq_bessel_and_cont`: for EVERY real character lift
`(D, χ, χZ)` (`D ≥ 2`, `IsRealCharLift D χ χZ`),
  `dedekindQuadKernel D χZ .even0 u = 4 e^{u/2} ∑_{k ≥ 1} quadDivisorSum χZ k * besselKernelF0(2 π k e^u / √D)`,
and the kernel is globally continuous on `ℝ`.
-/

-- ============================================================================
-- SECTION 1: UNIFORM THETA & POLYA DOMINATING ENVELOPES
-- ============================================================================

private noncomputable def dedekindBoundQ (D : ℕ) (n : ℕ) (w : ℝ) : ℝ :=
  4 * Real.exp (w / 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ))

private noncomputable def dedekindProdBound (D : ℕ) (u : ℝ) (p : ℕ × ℕ) (v : ℝ) : ℝ :=
  ‖polyaTerm p.1 v‖ * dedekindBoundQ D p.2 (u - v)

private theorem polyaTerm_continuous (m : ℕ) : Continuous (polyaTerm m) := by
  unfold polyaTerm
  exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
    (((continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2)).sub
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))))).mul
    (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) |>.neg))

private theorem dedekindBoundQ_continuous (D : ℕ) (n : ℕ) : Continuous (dedekindBoundQ D n) := by
  unfold dedekindBoundQ
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
    (Real.continuous_exp.comp ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).div_const (D : ℝ)))

private theorem polyaTerm_norm_le (v : ℝ) (m : ℕ) :
    ‖polyaTerm m v‖ ≤
      8 * Real.exp (v / 2) * (Real.pi * Real.exp (2 * v)) ^ 2 *
        (((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(Real.pi * Real.exp (2 * v)) * ((m + 1 : ℕ) : ℝ) ^ 2)) +
      12 * Real.exp (v / 2) * (Real.pi * Real.exp (2 * v)) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi * Real.exp (2 * v)) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  unfold polyaTerm
  set t : ℝ := Real.pi * Real.exp (2 * v)
  set x : ℝ := t * ((m + 1 : ℕ) : ℝ) ^ 2
  have hx_eq : Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) = x := by dsimp only [x, t]; ring
  rw [hx_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (v / 2)), abs_of_pos (Real.exp_pos _)]
  have habs : |4 * x ^ 2 - 6 * x| ≤ 4 * x ^ 2 + 6 * x :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs (Real.exp_pos (-x)).le)
    (by positivity : 0 ≤ 2 * Real.exp (v / 2))
  have h2 : 2 * Real.exp (v / 2) * |4 * x ^ 2 - 6 * x| * Real.exp (-x) ≤
      2 * Real.exp (v / 2) * (4 * x ^ 2 + 6 * x) * Real.exp (-x) := by linarith
  refine h2.trans_eq ?_; dsimp only [x, t]; ring

private theorem polya_abs_sum_bd (v : ℝ) :
    Summable (fun m : ℕ => ‖polyaTerm m v‖) ∧
    (0 ≤ v → (∑' m : ℕ, ‖polyaTerm m v‖) ≤ 200000 * Real.exp (v / 2 - (Real.pi / 2) * Real.exp (2 * v))) ∧
    (v ≤ 0 → (∑' m : ℕ, ‖polyaTerm m v‖) ≤ 1000 * Real.exp (-6 * v)) := by
  set t : ℝ := Real.pi * Real.exp (2 * v)
  have ht0 : 0 < t := by positivity
  have hsm : Summable (fun m : ℕ => ‖polyaTerm m v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (polyaTerm_norm_le v)
      (((summable_nat_pow_exp_neg_sq ht0 4).mul_left (8 * Real.exp (v / 2) * t ^ 2)).add
        ((summable_nat_pow_exp_neg_sq ht0 2).mul_left (12 * Real.exp (v / 2) * t)))
  refine ⟨hsm, fun hv => ?_, fun hv => ?_⟩
  · have ht1 : 1 ≤ t := by nlinarith [Real.two_le_pi, Real.one_le_exp (by linarith : 0 ≤ 2 * v)]
    have ht2 : 0 < t / 2 := by linarith
    have hs4 := sum_pow_even_exp_neg_sq_le 4 ht2
    have hs2 := sum_pow_even_exp_neg_sq_le 2 ht2
    have hdom := ((summable_nat_pow_exp_neg_sq ht2 4).mul_left (8 * Real.exp (v / 2) * t ^ 2 * Real.exp (-t / 2))).add
      ((summable_nat_pow_exp_neg_sq ht2 2).mul_left (12 * Real.exp (v / 2) * t * Real.exp (-t / 2)))
    have hsum_le : (∑' m : ℕ, ‖polyaTerm m v‖) ≤
        8 * Real.exp (v / 2) * t ^ 2 * Real.exp (-t / 2) *
          (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ) ^ 2)) +
        12 * Real.exp (v / 2) * t * Real.exp (-t / 2) *
          (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      refine (hsm.tsum_le_tsum (fun m => ?_) hdom).trans_eq ?_
      · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        have hexp_spl : Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
            Real.exp (-t / 2) * Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hbase := polyaTerm_norm_le v m
        have ha : 8 * Real.exp (v / 2) * t ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
            8 * Real.exp (v / 2) * t ^ 2 * Real.exp (-t / 2) * (((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
          have hm := mul_le_mul_of_nonneg_left hexp_spl (by positivity : 0 ≤ 8 * Real.exp (v / 2) * t ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 4)
          linarith
        have hb : 12 * Real.exp (v / 2) * t * (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
            12 * Real.exp (v / 2) * t * Real.exp (-t / 2) * (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(t / 2) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
          have hm := mul_le_mul_of_nonneg_left hexp_spl (by positivity : 0 ≤ 12 * Real.exp (v / 2) * t * ((m + 1 : ℕ) : ℝ) ^ 2)
          linarith
        exact hbase.trans (add_le_add ha hb)
      · rw [Summable.tsum_add ((summable_nat_pow_exp_neg_sq ht2 4).mul_left _)
          ((summable_nat_pow_exp_neg_sq ht2 2).mul_left _), tsum_mul_left, tsum_mul_left]
    have h1 : 8 * t ^ 2 * (((Nat.factorial 4 : ℝ) * 2 ^ 5) / (t / 2) ^ 5) ≤ 196608 := by
      rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], show (t / 2) ^ 5 = t ^ 5 / 32 by ring,
        show 8 * t ^ 2 * (24 * 2 ^ 5 / (t ^ 5 / 32)) = 196608 / t ^ 3 by field_simp; ring]
      exact div_le_self (by norm_num) (one_le_pow₀ ht1)
    have h2 : 12 * t * (((Nat.factorial 2 : ℝ) * 2 ^ 3) / (t / 2) ^ 3) ≤ 1536 := by
      rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial], show (t / 2) ^ 3 = t ^ 3 / 8 by ring,
        show 12 * t * (2 * 2 ^ 3 / (t ^ 3 / 8)) = 1536 / t ^ 2 by field_simp; ring]
      exact div_le_self (by norm_num) (one_le_pow₀ ht1)
    have h4' := (mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ 8 * Real.exp (v / 2) * t ^ 2 * Real.exp (-t / 2))).trans
      (by calc 8 * Real.exp (v / 2) * t ^ 2 * Real.exp (-t / 2) * (((Nat.factorial 4 : ℝ) * 2 ^ (4 + 1)) / (t / 2) ^ (4 + 1))
          = Real.exp (v / 2) * Real.exp (-t / 2) * (8 * t ^ 2 * (((Nat.factorial 4 : ℝ) * 2 ^ 5) / (t / 2) ^ 5)) := by ring
        _ ≤ Real.exp (v / 2) * Real.exp (-t / 2) * 196608 := mul_le_mul_of_nonneg_left h1 (by positivity))
    have h2' := (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 12 * Real.exp (v / 2) * t * Real.exp (-t / 2))).trans
      (by calc 12 * Real.exp (v / 2) * t * Real.exp (-t / 2) * (((Nat.factorial 2 : ℝ) * 2 ^ (2 + 1)) / (t / 2) ^ (2 + 1))
          = Real.exp (v / 2) * Real.exp (-t / 2) * (12 * t * (((Nat.factorial 2 : ℝ) * 2 ^ 3) / (t / 2) ^ 3)) := by ring
        _ ≤ Real.exp (v / 2) * Real.exp (-t / 2) * 1536 := mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcomb := (hsum_le.trans (add_le_add h4' h2'))
    rw [show Real.exp (v / 2) * Real.exp (-t / 2) = Real.exp (v / 2 - (Real.pi / 2) * Real.exp (2 * v)) by
      rw [← Real.exp_add]; congr 1; dsimp only [t]; ring] at hcomb
    linarith [Real.exp_pos (v / 2 - (Real.pi / 2) * Real.exp (2 * v))]
  · have hs4 := sum_pow_even_exp_neg_sq_le 4 ht0
    have hs2 := sum_pow_even_exp_neg_sq_le 2 ht0
    have hdom := ((summable_nat_pow_exp_neg_sq ht0 4).mul_left (8 * Real.exp (v / 2) * t ^ 2)).add
      ((summable_nat_pow_exp_neg_sq ht0 2).mul_left (12 * Real.exp (v / 2) * t))
    have hsum_le : (∑' m : ℕ, ‖polyaTerm m v‖) ≤
        8 * Real.exp (v / 2) * t ^ 2 * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) +
        12 * Real.exp (v / 2) * t * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      refine (hsm.tsum_le_tsum (polyaTerm_norm_le v) hdom).trans_eq ?_
      rw [Summable.tsum_add ((summable_nat_pow_exp_neg_sq ht0 4).mul_left _)
        ((summable_nat_pow_exp_neg_sq ht0 2).mul_left _), tsum_mul_left, tsum_mul_left]
    have hpi3 : (8 : ℝ) ≤ Real.pi ^ 3 := by
      simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.two_le_pi 3
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.two_le_pi 2
    have h1 : 8 * t ^ 2 * (((Nat.factorial 4 : ℝ) * 2 ^ 5) / t ^ 5) ≤ 768 * Real.exp (-6 * v) := by
      rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial],
        show 8 * t ^ 2 * (24 * 2 ^ 5 / t ^ 5) = (6144 / Real.pi ^ 3) * Real.exp (-6 * v) by
          dsimp only [t]; rw [show Real.exp (-6 * v) = (Real.exp (2 * v) ^ 3)⁻¹ by
            rw [show -6 * v = -((3 : ℕ) : ℝ) * (2 * v) by ring, neg_mul, Real.exp_neg, Real.exp_natCast_mul]]
          field_simp; ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith)) (Real.exp_pos _).le
    have h2 : 12 * t * (((Nat.factorial 2 : ℝ) * 2 ^ 3) / t ^ 3) ≤ 48 * Real.exp (-6 * v) := by
      rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial],
        show 12 * t * (2 * 2 ^ 3 / t ^ 3) = (192 / Real.pi ^ 2) * Real.exp (-4 * v) by
          dsimp only [t]; rw [show Real.exp (-4 * v) = (Real.exp (2 * v) ^ 2)⁻¹ by
            rw [show -4 * v = -((2 : ℕ) : ℝ) * (2 * v) by ring, neg_mul, Real.exp_neg, Real.exp_natCast_mul]]
          field_simp; ring]
      exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (by positivity)
    have hv1 : Real.exp (v / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4' := (mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ 8 * Real.exp (v / 2) * t ^ 2)).trans
      (by calc 8 * Real.exp (v / 2) * t ^ 2 * (((Nat.factorial 4 : ℝ) * 2 ^ (4 + 1)) / t ^ (4 + 1))
          = Real.exp (v / 2) * (8 * t ^ 2 * (((Nat.factorial 4 : ℝ) * 2 ^ 5) / t ^ 5)) := by ring
        _ ≤ 1 * (768 * Real.exp (-6 * v)) := mul_le_mul hv1 h1 (by positivity) (by positivity))
    have h2' := (mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 12 * Real.exp (v / 2) * t)).trans
      (by calc 12 * Real.exp (v / 2) * t * (((Nat.factorial 2 : ℝ) * 2 ^ (2 + 1)) / t ^ (2 + 1))
          = Real.exp (v / 2) * (12 * t * (((Nat.factorial 2 : ℝ) * 2 ^ 3) / t ^ 3)) := by ring
        _ ≤ 1 * (48 * Real.exp (-6 * v)) := mul_le_mul hv1 h2 (by positivity) (by positivity))
    have hcomb := hsum_le.trans (add_le_add h4' h2')
    linarith [Real.exp_pos (-6 * v)]

private theorem evenTheta_abs_sum_bd {D : ℕ} (hD2 : 2 ≤ D) (w : ℝ) :
    Summable (fun n => dedekindBoundQ D n w) ∧
    (0 ≤ w → (∑' n : ℕ, dedekindBoundQ D n w) ≤
      8 * (D : ℝ) * Real.exp (w / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * w))) ∧
    (w ≤ 0 → (∑' n : ℕ, dedekindBoundQ D n w) ≤ 4 * (D : ℝ) * Real.exp (-2 * w)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  set t : ℝ := Real.pi * Real.exp (2 * w) / (D : ℝ)
  have ht0 : 0 < t := by positivity
  have hsm : Summable (fun n => dedekindBoundQ D n w) := by
    refine ((summable_nat_pow_exp_neg_sq ht0 0).mul_left (4 * Real.exp (w / 2))).congr fun n => ?_
    unfold dedekindBoundQ; simp only [pow_zero, one_mul]; congr 2; dsimp only [t]; ring
  refine ⟨hsm, fun hw => ?_, fun hw => ?_⟩
  · have ht2 : 0 < t / 2 := by positivity
    have hs0 := sum_pow_even_exp_neg_sq_le 0 ht2
    have hsum_le : (∑' n : ℕ, dedekindBoundQ D n w) ≤ 4 * Real.exp (w / 2) * Real.exp (-t / 2) *
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 0 * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      refine (hsm.tsum_le_tsum (fun n => ?_) ((summable_nat_pow_exp_neg_sq ht2 0).mul_left _)).trans_eq
        (by rw [tsum_mul_left])
      unfold dedekindBoundQ; simp only [pow_zero, one_mul]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      have heq_e : -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ) = -t * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [t]; ring
      have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ)) ≤
          Real.exp (-t / 2) * Real.exp (-(t / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [heq_e, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [Real.exp_pos (w / 2)]
    have h0_val : ((Nat.factorial 0 : ℝ) * 2 ^ 1 / (t / 2) ^ 1) ≤ 2 * (D : ℝ) := by
      rw [Nat.factorial_zero, Nat.cast_one, pow_one, pow_one, one_mul, div_div_eq_mul_div, div_le_iff₀ ht0]
      have hexp1 : 1 ≤ Real.exp (2 * w) := Real.one_le_exp (by linarith)
      rw [show 2 * (D : ℝ) * t = 2 * Real.pi * Real.exp (2 * w) by dsimp only [t]; field_simp]
      calc (2 : ℝ) * 2 ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
        _ ≤ 2 * Real.pi * Real.exp (2 * w) := le_mul_of_one_le_right (by positivity) hexp1
    have hce : Real.exp (w / 2) * Real.exp (-t / 2) = Real.exp (w / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * w)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
    have hmul := hsum_le.trans (mul_le_mul_of_nonneg_left (hs0.trans h0_val) (by positivity))
    calc (∑' n, dedekindBoundQ D n w) ≤ 4 * Real.exp (w / 2) * Real.exp (-t / 2) * (2 * (D : ℝ)) := hmul
      _ = 8 * (D : ℝ) * (Real.exp (w / 2) * Real.exp (-t / 2)) := by ring
      _ = _ := by rw [hce]
  · have hs0 : (∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ))) ≤ 2 / t := by
      have hs := sum_pow_even_exp_neg_sq_le 0 ht0
      simp only [zero_add, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one] at hs
      have hceq : (∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) / (D : ℝ))) =
          ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := tsum_congr fun n => by congr 1; dsimp only [t]; ring
      rw [hceq]; exact hs
    have hsum_le : (∑' n : ℕ, dedekindBoundQ D n w) ≤ 4 * Real.exp (w / 2) * (2 / t) := by
      unfold dedekindBoundQ; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hs0 (by positivity)
    have hw1 : Real.exp (w / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2t : 2 / t ≤ (D : ℝ) * Real.exp (-2 * w) := by
      dsimp only [t]
      rw [show -2 * w = -(2 * w) by ring, Real.exp_neg, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 2 * (D : ℝ) ≤ Real.pi * (D : ℝ) := by nlinarith [Real.two_le_pi]
        _ = (D : ℝ) * (Real.exp (2 * w))⁻¹ * (Real.pi * Real.exp (2 * w)) := by
          rw [mul_assoc, mul_left_comm (Real.exp (2 * w))⁻¹, inv_mul_cancel₀ (Real.exp_pos _).ne']; ring
    have hmul := mul_le_mul (by linarith : 4 * Real.exp (w / 2) ≤ 4) h2t (by positivity) (by positivity)
    linarith

private noncomputable def dedekindMall (D : ℕ) (u Mp Mn : ℝ) : ℝ :=
  (200000 * 8 : ℝ) * (D : ℝ) * Real.exp (2 * |u|) * Mp +
  (1000 * 8 : ℝ) * (D : ℝ) * Real.exp (-6 * u + |u|) * Mn +
  (1000 * 4 : ℝ) * (D : ℝ) * Real.exp (7 * |u| - 2 * u)

private theorem dedekind_prod_bound_pointwise {D : ℕ} (hD2 : 2 ≤ D) (u Mp Mn v : ℝ)
    (hdom_p : ∀ x : ℝ, 0 ≤ x → Real.exp ((7 / 2 : ℝ) * x - (Real.pi / 2) * Real.exp (2 * x)) ≤ Mp * Real.exp (-x))
    (hdom_n : ∀ x : ℝ, 0 ≤ x → Real.exp ((13 / 2 : ℝ) * x - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * x)) ≤ Mn * Real.exp (-x))
    (hMp : 0 ≤ Mp) (hMn : 0 ≤ Mn) :
    (∑' m : ℕ, ‖polyaTerm m v‖) * (∑' n : ℕ, dedekindBoundQ D n (u - v)) ≤
      dedekindMall D u Mp Mn * Real.exp (-1 * |v|) := by
  unfold dedekindMall
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hp_bd := polya_abs_sum_bd v
  have hq_bd := evenTheta_abs_sum_bd hD2 (u - v)
  have hq_nn : 0 ≤ ∑' n : ℕ, dedekindBoundQ D n (u - v) := tsum_nonneg fun _ => by unfold dedekindBoundQ; positivity
  rcases le_total 0 v with hv | hv
  · have hq_uv : (∑' n : ℕ, dedekindBoundQ D n (u - v)) ≤ 8 * (D : ℝ) * Real.exp (2 * |u| + 2 * v) := by
      rcases le_total 0 (u - v) with huv | huv
      · have h2 : Real.exp ((u - v) / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v))) ≤ Real.exp (2 * |u| + 2 * v) := by
          have hsub : 0 ≤ (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v)) := by positivity
          exact Real.exp_le_exp.mpr (by linarith [le_abs_self u, huv, hv])
        exact (hq_bd.2.1 huv).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      · have h2 : Real.exp (-2 * (u - v)) ≤ Real.exp (2 * |u| + 2 * v) := Real.exp_le_exp.mpr (by linarith [neg_le_abs u])
        exact (hq_bd.2.2 huv).trans (mul_le_mul_of_nonneg_left h2 (by positivity) |>.trans (by nlinarith [Real.exp_pos (2 * |u| + 2 * v)]))
    have hcomb : (∑' m : ℕ, ‖polyaTerm m v‖) * (∑' n : ℕ, dedekindBoundQ D n (u - v)) ≤
        (200000 * 8 * (D : ℝ) * Real.exp (2 * |u|)) * Real.exp ((7 / 2 : ℝ) * v - (Real.pi / 2) * Real.exp (2 * v)) := by
      have hmul := mul_le_mul (hp_bd.2.1 hv) hq_uv hq_nn (by positivity)
      have hrew : (200000 * Real.exp (v / 2 - (Real.pi / 2) * Real.exp (2 * v))) * (8 * (D : ℝ) * Real.exp (2 * |u| + 2 * v)) =
          (200000 * 8 * (D : ℝ) * Real.exp (2 * |u|)) * Real.exp ((5 / 2 : ℝ) * v - (Real.pi / 2) * Real.exp (2 * v)) := by
        rw [Real.exp_add (2 * |u|) (2 * v)]
        rw [show (200000 * Real.exp (v / 2 - (Real.pi / 2) * Real.exp (2 * v))) *
            (8 * (D : ℝ) * (Real.exp (2 * |u|) * Real.exp (2 * v))) =
            (200000 * 8 * (D : ℝ) * Real.exp (2 * |u|)) *
              (Real.exp (v / 2 - (Real.pi / 2) * Real.exp (2 * v)) * Real.exp (2 * v)) by ring]
        rw [← Real.exp_add]; congr 2; ring
      have hexp57 : Real.exp ((5 / 2 : ℝ) * v - (Real.pi / 2) * Real.exp (2 * v)) ≤
          Real.exp ((7 / 2 : ℝ) * v - (Real.pi / 2) * Real.exp (2 * v)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (hmul.trans_eq hrew).trans (mul_le_mul_of_nonneg_left hexp57 (by positivity))
    have hm1 := hcomb.trans (mul_le_mul_of_nonneg_left (hdom_p v hv) (by positivity : 0 ≤ 200000 * 8 * (D : ℝ) * Real.exp (2 * |u|)))
    have hre_lhs : (200000 * 8 * (D : ℝ) * Real.exp (2 * |u|)) * (Mp * Real.exp (-v)) =
        (200000 * 8 * (D : ℝ) * Real.exp (2 * |u|) * Mp) * Real.exp (-1 * |v|) := by
      rw [abs_of_nonneg hv, show (-1 * v : ℝ) = -v by ring]; ring
    rw [hre_lhs] at hm1
    refine hm1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-1 * |v|)).le)
    linarith [show 0 ≤ 1000 * 8 * (D : ℝ) * Real.exp (-6 * u + |u|) * Mn by positivity,
      show 0 ≤ 1000 * 4 * (D : ℝ) * Real.exp (7 * |u| - 2 * u) by positivity]
  · rcases le_total 0 (u - v) with huv | huv
    · have hprod : (∑' m : ℕ, ‖polyaTerm m v‖) * (∑' n : ℕ, dedekindBoundQ D n (u - v)) ≤
          (1000 * 8 * (D : ℝ) * Real.exp (-6 * u)) * (Mn * Real.exp (-(u - v))) := by
        have hm1 := mul_le_mul (hp_bd.2.2 hv) (hq_bd.2.1 huv) hq_nn (by positivity)
        have hre : (1000 * Real.exp (-6 * v)) *
              (8 * (D : ℝ) * Real.exp ((u - v) / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v)))) =
            (1000 * 8 * (D : ℝ) * Real.exp (-6 * u)) *
              Real.exp ((13 / 2 : ℝ) * (u - v) - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v))) := by
          rw [show (1000 * Real.exp (-6 * v)) *
                (8 * (D : ℝ) * Real.exp ((u - v) / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v)))) =
              (1000 * 8 * (D : ℝ)) * (Real.exp (-6 * v) *
                Real.exp ((u - v) / 2 - (Real.pi / (2 * (D : ℝ))) * Real.exp (2 * (u - v)))) by ring,
            ← Real.exp_add, mul_assoc (1000 * 8 * (D : ℝ)), ← Real.exp_add]
          congr 2; ring
        rw [hre] at hm1
        exact hm1.trans (mul_le_mul_of_nonneg_left (hdom_n (u - v) huv) (by positivity))
      refine hprod.trans ?_
      have hexp_v : Real.exp (-6 * u) * Real.exp (-(u - v)) ≤ Real.exp (-6 * u + |u|) * Real.exp (-1 * |v|) := by
        rw [abs_of_nonpos hv, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [neg_le_abs u])
      have hm2 : (1000 * 8 * (D : ℝ) * Real.exp (-6 * u)) * (Mn * Real.exp (-(u - v))) ≤
          (1000 * 8 * (D : ℝ) * Real.exp (-6 * u + |u|) * Mn) * Real.exp (-1 * |v|) := by
        rw [show (1000 * 8 * (D : ℝ) * Real.exp (-6 * u)) * (Mn * Real.exp (-(u - v))) =
            (1000 * 8 * (D : ℝ) * Mn) * (Real.exp (-6 * u) * Real.exp (-(u - v))) by ring,
          show (1000 * 8 * (D : ℝ) * Real.exp (-6 * u + |u|) * Mn) * Real.exp (-1 * |v|) =
            (1000 * 8 * (D : ℝ) * Mn) * (Real.exp (-6 * u + |u|) * Real.exp (-1 * |v|)) by ring]
        exact mul_le_mul_of_nonneg_left hexp_v (by positivity)
      refine hm2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-1 * |v|)).le)
      linarith [show 0 ≤ 200000 * 8 * (D : ℝ) * Real.exp (2 * |u|) * Mp by positivity,
        show 0 ≤ 1000 * 4 * (D : ℝ) * Real.exp (7 * |u| - 2 * u) by positivity]
    · have hv_ge : -|u| ≤ v := by linarith [neg_abs_le u]
      have hprod : (∑' m : ℕ, ‖polyaTerm m v‖) * (∑' n : ℕ, dedekindBoundQ D n (u - v)) ≤
          (1000 * 4 * (D : ℝ) * Real.exp (7 * |u| - 2 * u)) * Real.exp (-1 * |v|) := by
        rw [abs_of_nonpos hv]
        have hexp_le : Real.exp (-6 * v) * Real.exp (-2 * (u - v)) ≤ Real.exp (7 * |u| - 2 * u) * Real.exp (-1 * (-v)) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hm1 := mul_le_mul (hp_bd.2.2 hv) (hq_bd.2.2 huv) hq_nn (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1000 * 4 * (D : ℝ))
        nlinarith [Real.exp_pos (-1 * (-v))]
      refine hprod.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-1 * |v|)).le)
      linarith [show 0 ≤ 200000 * 8 * (D : ℝ) * Real.exp (2 * |u|) * Mp by positivity,
        show 0 ≤ 1000 * 8 * (D : ℝ) * Real.exp (-6 * u + |u|) * Mn by positivity]

private theorem dedekind_prod_bound_meas {D : ℕ} (u : ℝ) :
    Measurable (fun v : ℝ => ∑' p : ℕ × ℕ, dedekindProdBound D u p v) :=
  Measurable.tsum fun p =>
    ((polyaTerm_continuous p.1).norm.mul ((dedekindBoundQ_continuous D p.2).comp (continuous_const.sub continuous_id))).measurable

private theorem dedekind_prod_bound_tsum_eq {D : ℕ} (hD2 : 2 ≤ D) (u v : ℝ) :
    (∑' p : ℕ × ℕ, dedekindProdBound D u p v) =
      (∑' m : ℕ, ‖polyaTerm m v‖) * (∑' n : ℕ, dedekindBoundQ D n (u - v)) := by
  have hp := (polya_abs_sum_bd v).1
  have hq := (evenTheta_abs_sum_bd hD2 (u - v)).1
  exact (hp.tsum_mul_tsum hq (hp.mul_of_nonneg hq (fun _ => norm_nonneg _)
    (fun _ => by unfold dedekindBoundQ; positivity))).symm

private theorem dedekind_prod_bound_integrable {D : ℕ} (hD2 : 2 ≤ D) (u : ℝ) :
    Integrable (fun v : ℝ => ∑' p : ℕ × ℕ, dedekindProdBound D u p v) volume := by
  obtain ⟨Mp, hMp, hdom_p⟩ := double_exp_dom_exp (c := Real.pi / 2) (by positivity) (7 / 2)
  obtain ⟨Mn, hMn, hdom_n⟩ := double_exp_dom_exp (c := Real.pi / (2 * (D : ℝ))) (by positivity) (13 / 2)
  refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1)).const_mul (dedekindMall D u Mp Mn)).mono'
    (dedekind_prod_bound_meas u).aestronglyMeasurable ?_
  filter_upwards with v
  have hnn : 0 ≤ ∑' p : ℕ × ℕ, dedekindProdBound D u p v :=
    tsum_nonneg fun p => mul_nonneg (norm_nonneg _) (by unfold dedekindBoundQ; positivity)
  rw [Real.norm_of_nonneg hnn, dedekind_prod_bound_tsum_eq hD2 u v]
  exact dedekind_prod_bound_pointwise hD2 u Mp Mn v hdom_p hdom_n hMp hMn

-- ============================================================================
-- SECTION 2: EXACT GLOBAL SERIES IDENTITY & CONTINUITY
-- ============================================================================

/-- **Exact Global Real Quadratic Dedekind Kernel Identity & Continuity:**
    For EVERY real character lift `(D, χ, χZ)` with `2 ≤ D`,
      `dedekindQuadKernel D χZ .even0 u = 4 e^{u/2} ∑_{k ≥ 1} quadDivisorSum χZ k * besselKernelF0(2 π k e^u / √D)`,
    and the kernel is globally continuous on `ℝ`. -/
theorem dedekindQuadKernel_even_eq_bessel_and_cont {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hlift : IsRealCharLift D χ χZ) :
    (∀ u : ℝ, dedekindQuadKernel D χZ .even0 u = 4 * Real.exp (u / 2) *
      ∑' k : ℕ, quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ))) ∧
    Continuous (dedekindQuadKernel D χZ .even0) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hsqD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have hqdiv := quadDivisorSum_props hprops.2.1 hprops.2.2.1
  have hid : ∀ u : ℝ, dedekindQuadKernel D χZ .even0 u = 4 * Real.exp (u / 2) *
      ∑' k : ℕ, quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ)) := fun u => by
    unfold dedekindQuadKernel
    let chiT : ℕ → ℝ → ℝ := fun n w => (χZ (n + 1 : ℕ) : ℝ) * dedekindBoundQ D n w
    let term : ℕ × ℕ → ℝ → ℝ := fun p v => polyaTerm p.1 v * chiT p.2 (u - v)
    have hsm_c : ∀ w : ℝ, Summable (fun n : ℕ => ‖chiT n w‖) := fun w =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        have hqn : 0 ≤ dedekindBoundQ D n w := by unfold dedekindBoundQ; positivity
        rw [Real.norm_eq_abs]; dsimp only [chiT]; rw [abs_mul, abs_of_nonneg hqn]
        exact mul_le_of_le_one_left hqn (hprops.2.2.1 _)) (evenTheta_abs_sum_bd hD2 w).1
    have hchi_eq : ∀ w : ℝ, charPolyaKernel D χZ .even0 w = ∑' n : ℕ, chiT n w := fun w => by
      unfold charPolyaKernel realParityTheta; dsimp only [chiT, dedekindBoundQ]
      rw [show (1 / 2 : ℝ) * w = w / 2 by ring, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun n => by ring
    have hbd_sum : ∀ v : ℝ, Summable (fun p : ℕ × ℕ => dedekindProdBound D u p v) := fun v =>
      (polya_abs_sum_bd v).1.mul_of_nonneg (evenTheta_abs_sum_bd hD2 (u - v)).1
        (fun _ => norm_nonneg _) (fun _ => by unfold dedekindBoundQ; positivity)
    have hbd_le : ∀ p v, ‖term p v‖ ≤ dedekindProdBound D u p v := fun p v => by
      have hqn : 0 ≤ dedekindBoundQ D p.2 (u - v) := by unfold dedekindBoundQ; positivity
      dsimp only [term, dedekindProdBound, chiT]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (polyaTerm p.1 v), abs_mul, abs_of_nonneg hqn]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hqn (hprops.2.2.1 _)) (norm_nonneg _)
    have hprod_sum : ∀ v : ℝ, HasSum (fun p : ℕ × ℕ => term p v)
        (polyaKernelPhi v * charPolyaKernel D χZ .even0 (u - v)) := fun v => by
      have hts := tsum_mul_tsum_of_summable_norm (polya_abs_sum_bd v).1 (hsm_c (u - v))
      have hs := ((hbd_sum v).of_norm_bounded (hbd_le · v)).hasSum
      rw [← hts] at hs; unfold polyaKernelPhi; rwa [← hchi_eq (u - v)] at hs
    have hcont_p := polyaTerm_continuous
    have hcont_c : ∀ n : ℕ, Continuous (fun v : ℝ => chiT n (u - v)) := fun n =>
      continuous_const.mul ((dedekindBoundQ_continuous D n).comp (continuous_const.sub continuous_id))
    have hhs := hasSum_integral_of_dominated_convergence (F := term) (dedekindProdBound D u)
      (fun p => ((hcont_p p.1).mul (hcont_c p.2)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall (hbd_le p))
      (Filter.Eventually.of_forall hbd_sum) (dedekind_prod_bound_integrable hD2 u) (Filter.Eventually.of_forall hprod_sum)
    have hint_p : ∀ p : ℕ × ℕ, ∫ v : ℝ, term p v =
        (χZ (p.2 + 1 : ℕ) : ℝ) * (8 * Real.exp (u / 2) *
          besselKernelF0 (2 * Real.pi * ((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ))) := fun ⟨m, n⟩ => by
      have heq_f : (fun v : ℝ => term (m, n) v) = fun v : ℝ => (χZ (n + 1 : ℕ) : ℝ) *
          (polyaTerm ((m + 1) - 1) v * (4 * Real.exp ((u - v) / 2) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) / (D : ℝ)))) := by
        ext v; dsimp only [term, chiT, dedekindBoundQ]; rw [Nat.add_sub_cancel]; ring
      rw [heq_f, integral_const_mul, single_even_dedekind_conv hD2 (Nat.succ_pos m) (Nat.succ_pos n) u]
    set z₀ : ℝ := 2 * Real.pi * Real.exp u / Real.sqrt (D : ℝ)
    have hz₀ : 0 < z₀ := by positivity
    set Kbd : ℝ := z₀ ^ 2 * besselK0 z₀ + z₀ * (-besselK0Deriv1 z₀)
    have hKbd : 0 ≤ Kbd := by have hp0 := besselK0_pos_and_derivs hz₀; dsimp only [Kbd]; nlinarith
    have hC2 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(z₀ / 2) * ((n + 1 : ℕ) : ℝ)) ≤ 2 / (z₀ / 2) ^ 2 := fun n => by
      simpa [Nat.factorial] using pow_mul_exp_neg_le_const 2 (a := z₀ / 2) (by positivity) (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))
    have hgeo : Summable (fun m : ℕ => Real.exp (-(z₀ / 2) * (m : ℝ))) := by
      refine (summable_geometric_of_lt_one (r := Real.exp (-(z₀ / 2))) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).congr fun m => ?_
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hsm_int : Summable (fun p : ℕ × ℕ => ‖∫ v : ℝ, term p v‖) := by
      set C0 : ℝ := 8 * Real.exp (u / 2) * Kbd * (2 / (z₀ / 2) ^ 2) * (2 / (z₀ / 2) ^ 2) * Real.exp z₀
      have hdom := (hgeo.mul_of_nonneg hgeo (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left C0
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_) hdom
      rw [hint_p (m, n), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.exp (u / 2))]
      rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ) =
          (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * z₀ by dsimp only [z₀]; ring]
      have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
      have hfb := besselKernelF0_scale_abs_le hk1 hz₀
      have hexp_mn : Real.exp (-(((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) - 1) * z₀) ≤
          Real.exp z₀ * Real.exp (-(z₀ / 2) * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(z₀ / 2) * ((n + 1 : ℕ) : ℝ)) *
            Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnat : ((m : ℝ) + (n : ℝ)) + ((m : ℝ) + 1) + ((n : ℝ) + 1) - 2 ≤ 2 * (((m : ℝ) + 1) * ((n : ℝ) + 1) - 1) := by
          nlinarith [show (0 : ℝ) ≤ m by positivity, show (0 : ℝ) ≤ n by positivity]
        have hm_le2 := mul_le_mul_of_nonneg_left hnat (by positivity : 0 ≤ z₀ / 2)
        push_cast; linarith
      have hm_le : (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) - 1) * z₀) ≤
          (2 / (z₀ / 2) ^ 2) * (2 / (z₀ / 2) ^ 2) * Real.exp z₀ *
            (Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ))) := by
        calc (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 * Real.exp (-(((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) - 1) * z₀)
            ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) *
                (Real.exp z₀ * Real.exp (-(z₀ / 2) * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(z₀ / 2) * ((n + 1 : ℕ) : ℝ)) *
                  Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ))) := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hexp_mn (by positivity)
          _ = (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(z₀ / 2) * ((m + 1 : ℕ) : ℝ))) *
                (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(z₀ / 2) * ((n + 1 : ℕ) : ℝ))) *
                Real.exp z₀ * (Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ))) := by ring
          _ ≤ (2 / (z₀ / 2) ^ 2) * (2 / (z₀ / 2) ^ 2) * Real.exp z₀ *
                (Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul (hC2 m) (hC2 n) (by positivity) (by positivity)) (Real.exp_pos _).le
      have hnonneg : 0 ≤ 8 * Real.exp (u / 2) * |besselKernelF0 ((((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * z₀)| := by positivity
      have hstep1 := mul_le_mul (hprops.2.2.1 (n + 1 : ℕ)) (mul_le_mul_of_nonneg_left hfb (by positivity)) hnonneg (by norm_num)
      have hstep2 : 1 * (8 * Real.exp (u / 2) * ((((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 2 *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) - 1) * z₀) * Kbd)) ≤
          C0 * (Real.exp (-(z₀ / 2) * (m : ℝ)) * Real.exp (-(z₀ / 2) * (n : ℝ))) := by
        have hm3 := mul_le_mul_of_nonneg_left hm_le (by positivity : 0 ≤ 8 * Real.exp (u / 2) * Kbd)
        dsimp only [C0]; linarith
      exact hstep1.trans hstep2
    rw [← hhs.tsum_eq, tsum_prod_eq_tsum_divisors_real' hsm_int]
    have hdiv_eq : (∑' k : ℕ, ∑ d ∈ (k + 1).divisors, ∫ v : ℝ, term (d - 1, (k + 1) / d - 1) v) =
        ∑' k : ℕ, 8 * Real.exp (u / 2) *
          (quadDivisorSum χZ (k + 1) * besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ))) := by
      refine tsum_congr fun k => ?_
      have hterm_d : ∀ d ∈ (k + 1).divisors, ∫ v : ℝ, term (d - 1, (k + 1) / d - 1) v =
          (χZ (((k + 1) / d : ℕ) : ℤ) : ℝ) * (8 * Real.exp (u / 2) *
            besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ))) := fun d hd => by
        have hd0 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos k)
        have hq0 : 1 ≤ (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.mem_divisors.mp hd).1) hd0
        rw [hint_p (d - 1, (k + 1) / d - 1), Nat.sub_add_cancel hd0, Nat.sub_add_cancel hq0]
        congr 2
        have hmul_r : (d : ℝ) * (((k + 1) / d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        rw [mul_assoc (2 * Real.pi) (d : ℝ), hmul_r]
      rw [Finset.sum_congr rfl hterm_d, ← Finset.sum_mul]
      have hq_bij : (∑ d ∈ (k + 1).divisors, (χZ (((k + 1) / d : ℕ) : ℤ) : ℝ)) = quadDivisorSum χZ (k + 1) := by
        unfold quadDivisorSum
        refine Finset.sum_bij (fun d _ => (k + 1) / d) (fun d hd => Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩) ?_ ?_ (fun _ _ => rfl)
        · intro a ha b hb hab
          have ha' := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
          have hb' := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
          have hq0 : 0 < (k + 1) / a := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.mem_divisors.mp ha).1)
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (Nat.succ_pos k))
          rw [← hab] at hb'; exact Nat.eq_of_mul_eq_mul_right hq0 (ha'.trans hb'.symm)
        · intro b hb
          refine ⟨(k + 1) / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, (Nat.mem_divisors.mp hb).2⟩, ?_⟩
          exact Nat.div_div_self (Nat.mem_divisors.mp hb).1 (Nat.succ_ne_zero k)
      rw [hq_bij]; ring
    rw [hdiv_eq, tsum_mul_left]; ring
  have hcont : Continuous (dedekindQuadKernel D χZ .even0) := by
    rw [funext hid, continuous_iff_continuousAt]
    intro u₀
    set z_lo : ℝ := 2 * Real.pi * Real.exp (u₀ - 1) / Real.sqrt (D : ℝ)
    have hz_lo : 0 < z_lo := by positivity
    set Kbd : ℝ := z_lo ^ 2 * besselK0 z_lo + z_lo * (-besselK0Deriv1 z_lo)
    have hKbd : 0 ≤ Kbd := by have hp := besselK0_pos_and_derivs hz_lo; dsimp only [Kbd]; nlinarith
    set C3 : ℝ := ((Nat.factorial 3 : ℝ) / (z_lo / 2) ^ 3) * ((Real.exp (u₀ + 1) / Real.exp (u₀ - 1)) ^ 2 * Kbd * Real.exp (z_lo / 2))
    let f : ℕ → Set.Icc (u₀ - 1) (u₀ + 1) → ℝ := fun k u =>
      quadDivisorSum χZ (k + 1) * besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (u : ℝ) / Real.sqrt (D : ℝ))
    have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k =>
      continuous_const.mul (continuous_iff_continuousAt.mpr fun u => ContinuousAt.comp
        (besselKernelF0_derivs_and_pos_bounds.1 (by positivity)).1.continuousAt
        (((continuous_const.mul (Real.continuous_exp.comp continuous_subtype_val)).div_const _).continuousAt))
    have hgeo : Summable (fun k : ℕ => C3 * (Real.exp (-z_lo / 2)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C3
    have hf_bd : ∀ k (u : Set.Icc (u₀ - 1) (u₀ + 1)), ‖f k u‖ ≤ C3 * (Real.exp (-z_lo / 2)) ^ k := fun k u => by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul]
      set z_u : ℝ := 2 * Real.pi * Real.exp (u : ℝ) / Real.sqrt (D : ℝ)
      have hzu_ge : z_lo ≤ z_u := by dsimp only [z_lo, z_u]; gcongr; exact u.2.1
      have ha : 1 ≤ ((k + 1 : ℕ) : ℝ) * (z_u / z_lo) := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        nlinarith [(one_le_div hz_lo).mpr hzu_ge]
      rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (u : ℝ) / Real.sqrt (D : ℝ) =
          (((k + 1 : ℕ) : ℝ) * (z_u / z_lo)) * z_lo by dsimp only [z_u, z_lo]; field_simp]
      have hfb := besselKernelF0_scale_abs_le ha hz_lo
      have hzu_hi : z_u / z_lo ≤ Real.exp (u₀ + 1) / Real.exp (u₀ - 1) := by
        dsimp only [z_u, z_lo]
        rw [show (2 * Real.pi * Real.exp (u : ℝ) / Real.sqrt (D : ℝ)) / (2 * Real.pi * Real.exp (u₀ - 1) / Real.sqrt (D : ℝ)) =
            Real.exp (u : ℝ) / Real.exp (u₀ - 1) by field_simp]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr u.2.2) (Real.exp_pos _).le
      have hexp_diff : Real.exp (-((((k + 1 : ℕ) : ℝ) * (z_u / z_lo)) - 1) * z_lo) ≤ Real.exp (-(k : ℝ) * z_lo) := by
        refine Real.exp_le_exp.mpr ?_
        have hzz : (1 : ℝ) ≤ z_u / z_lo := (one_le_div hz_lo).mpr hzu_ge
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hkr : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (z_u / z_lo) - 1 := by push_cast; nlinarith
        nlinarith [hz_lo]
      have hpow3 := pow_mul_exp_neg_le_const 3 (a := z_lo / 2) (by positivity) (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))
      have hexp_split : Real.exp (-(k : ℝ) * z_lo) = Real.exp (z_lo / 2) * Real.exp (-(z_lo / 2) * ((k + 1 : ℕ) : ℝ)) * (Real.exp (-z_lo / 2)) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      calc |quadDivisorSum χZ (k + 1)| * |besselKernelF0 ((((k + 1 : ℕ) : ℝ) * (z_u / z_lo)) * z_lo)|
          ≤ ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) * (z_u / z_lo)) ^ 2 * Real.exp (-((((k + 1 : ℕ) : ℝ) * (z_u / z_lo)) - 1) * z_lo) * Kbd) :=
            mul_le_mul (hqdiv.2 (k + 1)) hfb (abs_nonneg _) (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) * (Real.exp (u₀ + 1) / Real.exp (u₀ - 1))) ^ 2 * Real.exp (-(k : ℝ) * z_lo) * Kbd) := by gcongr
        _ = (((k + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(z_lo / 2) * ((k + 1 : ℕ) : ℝ))) *
              ((Real.exp (u₀ + 1) / Real.exp (u₀ - 1)) ^ 2 * Kbd * Real.exp (z_lo / 2)) * (Real.exp (-z_lo / 2)) ^ k := by
            rw [mul_pow, hexp_split]; ring
        _ ≤ C3 * (Real.exp (-z_lo / 2)) ^ k := by
            dsimp only [C3]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow3 (by positivity)) (by positivity)
    have hcont_on : ContinuousOn (fun u : ℝ => ∑' k : ℕ, quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp u / Real.sqrt (D : ℝ))) (Set.Icc (u₀ - 1) (u₀ + 1)) :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_tsum hf_cont hgeo hf_bd)
    exact (Continuous.continuousAt (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2)))).mul
      (hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
  exact ⟨hid, hcont⟩

end

#print axioms dedekindQuadKernel_even_eq_bessel_and_cont

end ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge
