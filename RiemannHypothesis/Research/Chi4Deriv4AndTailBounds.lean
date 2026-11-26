module

public import RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
public import RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
public import RiemannHypothesis.Research.DirichletCharTuranBoxEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Deriv4AndTailBounds

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope

@[expose] public section

-- ============================================================================
-- `χ_{-4}` DERIVATIVE CHAIN, SIMPSON ERROR (`N = 60, B = 1.8`), TAIL & SPLIT
-- ============================================================================

/-- Certified 4th-derivative envelope constants `M_4(k)` for `u^{2k} * chi4Phi u` on `[0, 1.8]`. -/
def chi4M4 (k : ℕ) : ℝ :=
  match k with | 0 => 9500 | 1 => 42000 | 2 => 185000 | _ => 800000

private noncomputable def chi4PolySeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, 4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
    P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

private theorem chi4PolySeries_summable_and_ball {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) (u₀ : ℝ) :
    (∀ u : ℝ, Summable (fun n : ℕ =>
      4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))) ∧
    ∃ (c₀ M : ℝ), 0 < c₀ ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (u : ℝ), u ∈ Metric.ball u₀ 1 →
        ‖4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
          P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            M * Real.exp (-c₀ * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have hpt : ∀ (n : ℕ) (u : ℝ),
      ‖4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (4 * Real.exp ((3 / 2 : ℝ) * u) * (4 / (Real.pi * Real.exp (2 * u))) * C *
          (2 + (2 : ℝ) ^ (d + 1) * (Nat.factorial (d + 1) : ℝ))) *
          Real.exp (-(Real.pi / 8 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n u
    set x := Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (4 / (Real.pi * Real.exp (2 * u))) * x := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have heq : (4 / (Real.pi * Real.exp (2 * u))) * x = ((n + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [x]; field_simp [Real.pi_pos.ne', (Real.exp_pos (2 * u)).ne']
      rw [heq]; exact hsq
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hx1 : (x + x ^ (d + 1)) * Real.exp (-(x / 2)) ≤ 2 + (2 : ℝ) ^ (d + 1) * (Nat.factorial (d + 1) : ℝ) := by
      rw [add_mul]
      have ha := pow_mul_exp_neg_half_fact 1 hx; simp only [pow_one, Nat.factorial, Nat.cast_one, mul_one] at ha
      linarith [ha, pow_mul_exp_neg_half_fact (d + 1) hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 4 * |(chi4Z ((n + 1 : ℕ) : ℤ) : ℝ)| * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * |P x| * Real.exp (-x)
        ≤ 4 * 1 * ((4 / (Real.pi * Real.exp (2 * u))) * x) * Real.exp ((3 / 2 : ℝ) * u) * (C * (1 + x ^ d)) * Real.exp (-x) := by
          gcongr; exact hχ_abs _; exact hP x hx
      _ = 4 * Real.exp ((3 / 2 : ℝ) * u) * (4 / (Real.pi * Real.exp (2 * u))) * C *
            ((x + x ^ (d + 1)) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit, pow_succ]; ring
      _ ≤ 4 * Real.exp ((3 / 2 : ℝ) * u) * (4 / (Real.pi * Real.exp (2 * u))) * C *
            (2 + (2 : ℝ) ^ (d + 1) * (Nat.factorial (d + 1) : ℝ)) * Real.exp (-(x / 2)) := by gcongr
      _ = (4 * Real.exp ((3 / 2 : ℝ) * u) * (4 / (Real.pi * Real.exp (2 * u))) * C *
            (2 + (2 : ℝ) ^ (d + 1) * (Nat.factorial (d + 1) : ℝ))) *
            Real.exp (-(Real.pi / 8 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [x]; congr 2; ring
  constructor
  · intro u
    exact Summable.of_norm_bounded
      ((summable_exp_neg_sq (c := Real.pi / 8 * Real.exp (2 * u)) (by positivity)).mul_left _) (fun n => hpt n u)
  · refine ⟨Real.pi / 8 * Real.exp (2 * (u₀ - 1)),
      4 * Real.exp ((3 / 2 : ℝ) * (u₀ + 1)) * (4 / (Real.pi * Real.exp (2 * (u₀ - 1)))) * C *
        (2 + (2 : ℝ) ^ (d + 1) * (Nat.factorial (d + 1) : ℝ)), by positivity, by positivity, fun n u hu => ?_⟩
    have hdist : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : u₀ - 1 ≤ u := by linarith [(abs_lt.mp hdist).1]
    have hu_hi : u ≤ u₀ + 1 := by linarith [(abs_lt.mp hdist).2]
    refine (hpt n u).trans ?_
    have he1 : Real.exp ((3 / 2 : ℝ) * u) ≤ Real.exp ((3 / 2 : ℝ) * (u₀ + 1)) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (u₀ - 1)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have hinv : 4 / (Real.pi * Real.exp (2 * u)) ≤ 4 / (Real.pi * Real.exp (2 * (u₀ - 1))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left he2 Real.pi_pos.le)
    have he3 : Real.exp (-(Real.pi / 8 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi / 8 * Real.exp (2 * (u₀ - 1))) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      have hpe : Real.pi / 8 * Real.exp (2 * (u₀ - 1)) ≤ Real.pi / 8 * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_left he2 (by positivity)
      nlinarith
    gcongr

private theorem hasDerivAt_chi4PolySeries {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (chi4PolySeries P)
      (chi4PolySeries (fun x => (3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (chi4PolySeries_summable_and_ball hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, _, hbd⟩ := (chi4PolySeries_summable_and_ball hC₂ hQ_bd u₀).2
  have hterm : ∀ (n : ℕ) (u : ℝ),
      HasDerivAt
        (fun t : ℝ => 4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * t) *
          P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) *
          Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))))
        (4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
          Q (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) u := fun n u => by
    set a : ℝ := Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2
    set c : ℝ := 4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ)
    have hx : HasDerivAt (fun t => a * Real.exp (2 * t)) (2 * (a * Real.exp (2 * u))) u :=
      (((hasDerivAt_id u).const_mul 2).exp.const_mul a).congr_deriv (by simp only [id_eq]; ring)
    have he1 : HasDerivAt (fun t => c * Real.exp ((3 / 2 : ℝ) * t)) (c * ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * u))) u :=
      (((hasDerivAt_id u).const_mul (3 / 2 : ℝ)).exp.const_mul c).congr_deriv (by simp only [id_eq]; ring)
    have hPx : HasDerivAt (fun t => P (a * Real.exp (2 * t)))
        (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u := (hP_deriv _).comp u hx
    have hex : HasDerivAt (fun t => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u := hx.neg.exp
    refine ((he1.mul hPx).mul hex).congr_deriv ?_
    dsimp only [Q, a, c, Pi.mul_apply]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq hc₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun n u _ => hterm n u) hbd (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

private theorem chi4Phi_eq_chi4PolySeries (u : ℝ) : chi4Phi u = chi4PolySeries (fun _ => 1) u := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  change charPolyaKernel 4 chi4Z .odd1 u = _
  rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi4Z 1 = 1 from rfl) .odd1 u]
  have hS := (chi4PolySeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    zero_le_one (fun _ _ => by norm_num) u).1 u
  unfold chi4PolySeries
  rw [hS.tsum_eq_zero_add]
  have h0 : 4 * (chi4Z ((0 + 1 : ℕ) : ℤ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * 1 *
      Real.exp (-(Real.pi / 4 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) = charT0 4 .odd1 u := by
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; unfold charT0 charAlpha charXVar; push_cast; ring
  rw [h0, mul_add, mul_one, add_right_inj]
  unfold charRSeries; rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold charT0 charAlpha charRTerm charWeight charAShift charXVar; simp only [polyaEPoly]
  have hexp : Real.exp (-(Real.pi / (4 : ℝ) * Real.exp (2 * u))) *
      Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi / (4 : ℝ) * Real.exp (2 * u)))) =
      Real.exp (-(Real.pi / 4 * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [show k + 1 + 1 = k + 2 from rfl]; simp only [Nat.cast_ofNat]
  linear_combination
    4 * (chi4Z ((k + 2 : ℕ) : ℤ) : ℝ) * ((k + 2 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * hexp

private theorem abs_chi4PolySeries_le {P : ℝ → ℝ} {A0 A1 : ℝ} (_hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP_poly : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d))
    (hbd0 : ∀ x : ℝ, 0 ≤ x → x * |P x| * Real.exp (-x) ≤ A0)
    (hbd1 : ∀ x : ℝ, 0 ≤ x → x * |P x| * Real.exp (-(4 / 5 * x)) ≤ A1)
    {u : ℝ} (hu : 0 ≤ u) :
    |chi4PolySeries P u| ≤ (51 / 10 : ℝ) * A0 + (51 / 10 : ℝ) * (9 / 100 : ℝ) * A1 := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hS := (chi4PolySeries_summable_and_ball hC hP_poly u).1 u
  have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have h16pi : 16 / Real.pi ≤ 51 / 10 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have he32 : Real.exp ((3 / 2 : ℝ) * u) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have hx0_ge : (785 / 1000 : ℝ) ≤ Real.pi / 4 * Real.exp (2 * u) := by
    nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  unfold chi4PolySeries
  rw [← hS.sum_add_tsum_nat_add 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hz1 : chi4Z ((1 + 1 : ℕ) : ℤ) = 0 := rfl
  have hz3 : chi4Z ((3 + 1 : ℕ) : ℤ) = 0 := rfl
  simp only [hz1, hz3, Int.cast_zero, mul_zero, zero_mul, add_zero]
  have ht0 : |4 * (chi4Z ((0 + 1 : ℕ) : ℤ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤ (51 / 10 : ℝ) * A0 := by
    set x0 := Real.pi / 4 * Real.exp (2 * u)
    have hx0 : 0 ≤ x0 := by dsimp only [x0]; positivity
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; push_cast; simp only [mul_one, one_pow]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h4e : 4 * Real.exp ((3 / 2 : ℝ) * u) ≤ (51 / 10 : ℝ) * x0 := by
      have h1 : 4 * Real.exp (2 * u) = (16 / Real.pi) * x0 := by
        dsimp only [x0]; field_simp [Real.pi_pos.ne']; ring
      nlinarith [Real.pi_pos]
    calc 4 * Real.exp ((3 / 2 : ℝ) * u) * |P x0| * Real.exp (-x0)
        ≤ ((51 / 10 : ℝ) * x0) * |P x0| * Real.exp (-x0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4e (abs_nonneg _)) (Real.exp_pos _).le
      _ = (51 / 10 : ℝ) * (x0 * |P x0| * Real.exp (-x0)) := by ring
      _ ≤ (51 / 10 : ℝ) * A0 := mul_le_mul_of_nonneg_left (hbd0 x0 hx0) (by norm_num)
  have hterm_k : ∀ k : ℕ, 1 ≤ k →
      |4 * (chi4Z (k : ℤ) : ℝ) * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * A1 * ((1 / (k : ℝ)) * Real.exp (-((1 / 5 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) := fun k hk1 => by
    set xk := Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hxk : 0 ≤ xk := by dsimp only [xk]; positivity
    have hsplit : Real.exp (-xk) = Real.exp (-(4 / 5 * xk)) * Real.exp (-(1 / 5 * xk)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_tail : Real.exp (-(1 / 5 * xk)) ≤ Real.exp (-((1 / 5 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_; dsimp only [xk]
      have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _; nlinarith
    have h4e : 4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤ (51 / 10 : ℝ) * (1 / (k : ℝ)) * xk := by
      have h1 : 4 * (k : ℝ) * Real.exp (2 * u) = (16 / Real.pi) * (1 / (k : ℝ)) * xk := by
        dsimp only [xk]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
      have h2 : 4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤ 4 * (k : ℝ) * Real.exp (2 * u) := by nlinarith [hk_pos]
      have h3 : (16 / Real.pi) * (1 / (k : ℝ)) * xk ≤ (51 / 10 : ℝ) * (1 / (k : ℝ)) * xk := by
        have hnn : 0 ≤ (1 / (k : ℝ)) * xk := by positivity
        nlinarith [h16pi]
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hk_pos, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hχ_k : 4 * |(chi4Z (k : ℤ) : ℝ)| * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤
        4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) := by
      have h1 : 4 * |(chi4Z (k : ℤ) : ℝ)| ≤ 4 := by linarith [hχ_abs (k : ℤ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk_pos.le) (Real.exp_pos _).le
    calc 4 * |(chi4Z (k : ℤ) : ℝ)| * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * |P xk| * Real.exp (-xk)
        ≤ (4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u)) * |P xk| * Real.exp (-xk) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ_k (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ ((51 / 10 : ℝ) * (1 / (k : ℝ)) * xk) * |P xk| * (Real.exp (-(4 / 5 * xk)) * Real.exp (-(1 / 5 * xk))) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4e (abs_nonneg _)) (by positivity)
      _ = (51 / 10 : ℝ) * (xk * |P xk| * Real.exp (-(4 / 5 * xk))) * ((1 / (k : ℝ)) * Real.exp (-(1 / 5 * xk))) := by ring
      _ ≤ (51 / 10 : ℝ) * A1 * ((1 / (k : ℝ)) * Real.exp (-((1 / 5 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) := by
          gcongr; exact hbd1 xk hxk
  have ht2 : |4 * (chi4Z ((2 + 1 : ℕ) : ℤ) : ℝ) * ((2 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * (83 / 1000 : ℝ) * A1 := by
    have h := hterm_k 3 (by norm_num)
    have he3 : Real.exp (-((1 / 5 : ℝ) * (3 : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ 249 / 1000 := by
      have h1 : Real.exp (-((1 / 5 : ℝ) * (3 : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ Real.exp (-(1413 / 1000 : ℝ)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 : (1000 / 249 : ℝ) ≤ Real.exp (1413 / 1000 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1413 / 1000) 8
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs; linarith
      exact h1.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num))
    push_cast at h ⊢
    exact h.trans (by nlinarith)
  have htail4 : |∑' m : ℕ, 4 * (chi4Z ((m + 4 + 1 : ℕ) : ℤ) : ℝ) * ((m + 4 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * (7 / 1000 : ℝ) * A1 := by
    have hq : Summable (fun m : ℕ => ((51 / 10 : ℝ) * A1 * (1 / 5) * (1 / 40)) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖4 * (chi4Z ((m + 4 + 1 : ℕ) : ℤ) : ℝ) * ((m + 4 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        ((51 / 10 : ℝ) * A1 * (1 / 5) * (1 / 40)) * (1 / 4 : ℝ) ^ m := fun m => by
      rw [Real.norm_eq_abs, show m + 4 + 1 = m + 5 from rfl]
      have h := hterm_k (m + 5) (by linarith)
      have h5 : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 5 ≤ m + 5)
      have hinv5 : 1 / ((m + 5 : ℕ) : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      have hexp_m : Real.exp (-((1 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ (1 / 40 : ℝ) * (1 / 4 : ℝ) ^ m := by
        have hsq : 25 + 10 * (m : ℝ) ≤ ((m + 5 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-((1 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤
            Real.exp (-(39 / 10 : ℝ)) * (Real.exp (-(3 / 2 : ℝ))) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have ha : Real.exp (-(39 / 10 : ℝ)) ≤ 1 / 40 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 10) 10
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs
          have hge : (40 : ℝ) ≤ Real.exp (39 / 10 : ℝ) := by linarith
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
        have hb : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 6
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs
          have hge : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by linarith
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by norm_num))
      have hprod : (1 / ((m + 5 : ℕ) : ℝ)) * Real.exp (-((1 / 5 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤
          (1 / 5 : ℝ) * ((1 / 40 : ℝ) * (1 / 4 : ℝ) ^ m) :=
        mul_le_mul hinv5 hexp_m (Real.exp_pos _).le (by norm_num)
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 10) hA1)
      linarith
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; nlinarith [hA1]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht0 ht2)) htail4).trans (by linarith))

private noncomputable def chi4P1 (x : ℝ) : ℝ := 3 / 2 - 2 * x
private noncomputable def chi4P2 (x : ℝ) : ℝ := 9 / 4 - 10 * x + 4 * x ^ 2
private noncomputable def chi4P3 (x : ℝ) : ℝ := 27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3
private noncomputable def chi4P4 (x : ℝ) : ℝ := 81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4

private theorem chi4_deriv4_bounds :
    (∀ u : ℝ, HasDerivAt chi4Phi (chi4PolySeries chi4P1 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4PolySeries chi4P1) (chi4PolySeries chi4P2 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4PolySeries chi4P2) (chi4PolySeries chi4P3 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4PolySeries chi4P3) (chi4PolySeries chi4P4 u) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (18 / 10), |chi4Phi u| ≤ 21 / 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (18 / 10), |chi4PolySeries chi4P1 u| ≤ 95 / 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (18 / 10), |chi4PolySeries chi4P2 u| ≤ 685 / 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (18 / 10), |chi4PolySeries chi4P3 u| ≤ 704) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (18 / 10), |chi4PolySeries chi4P4 u| ≤ 9362) := by
  have hpoly_bd : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ^ d ≤ 1 + x ^ (d + 1) := fun d x hx => by
    rcases le_or_gt x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx (d + 1)])
    · rw [pow_succ]; nlinarith [pow_nonneg hx d]
  have hxpow : ∀ (d : ℕ) (c x : ℝ), 1 ≤ d → 0 < c → 0 ≤ x →
      x ^ d * Real.exp (-(c * x)) ≤ ((d : ℝ) / (c * (2718 / 1000 : ℝ))) ^ d := fun d c x hd hc hx =>
    pow_mul_exp_neg_le_max d hd hc hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [show chi4Phi = chi4PolySeries (fun _ => 1) from funext chi4Phi_eq_chi4PolySeries]
    have h := hasDerivAt_chi4PolySeries (P := fun _ => (1 : ℝ)) (P' := fun _ => 0) (C₁ := 1) (C₂ := 4) (d₁ := 0) (d₂ := 1)
      zero_le_one (by norm_num) (fun x => hasDerivAt_const x (1 : ℝ))
      (fun _ _ => by norm_num) (fun x hx => by rw [abs_le]; constructor <;> linarith) u
    exact h.congr_deriv (by congr 1; ext x; unfold chi4P1; ring)
  · intro u
    have h := hasDerivAt_chi4PolySeries (P := chi4P1) (P' := fun _ => -2) (C₁ := 4) (C₂ := 20) (d₁ := 1) (d₂ := 2)
      (by norm_num) (by norm_num)
      (fun x => ((hasDerivAt_const x (3 / 2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp))
      (fun x hx => by unfold chi4P1; rw [abs_le]; constructor <;> linarith)
      (fun x hx => by unfold chi4P1; rw [abs_le]; constructor <;> nlinarith) u
    exact h.congr_deriv (by congr 1; ext x; unfold chi4P1 chi4P2; ring)
  · intro u
    have h := hasDerivAt_chi4PolySeries (P := chi4P2) (P' := fun x => -10 + 8 * x) (C₁ := 20) (C₂ := 100) (d₁ := 2) (d₂ := 3)
      (by norm_num) (by norm_num)
      (fun x => (((hasDerivAt_const x (9 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul 10)).add
        ((hasDerivAt_pow 2 x).const_mul 4)).congr_deriv (by simp; ring))
      (fun x hx => by unfold chi4P2; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by
        unfold chi4P2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]) u
    exact h.congr_deriv (by congr 1; ext x; unfold chi4P2 chi4P3; ring)
  · intro u
    have h := hasDerivAt_chi4PolySeries (P := chi4P3) (P' := fun x => -(79 / 2 : ℝ) + 84 * x - 24 * x ^ 2)
      (C₁ := 100) (C₂ := 700) (d₁ := 3) (d₂ := 4) (by norm_num) (by norm_num)
      (fun x => ((((hasDerivAt_const x (27 / 8 : ℝ)).sub ((hasDerivAt_id x).const_mul (79 / 2))).add
        ((hasDerivAt_pow 2 x).const_mul 42)).sub ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by simp; ring))
      (fun x hx => by
        unfold chi4P3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by
        unfold chi4P3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]) u
    exact h.congr_deriv (by congr 1; ext x; unfold chi4P3 chi4P4; ring)
  · intro u hu; rw [chi4Phi_eq_chi4PolySeries]
    refine (abs_chi4PolySeries_le (A0 := 37 / 100) (A1 := 46 / 100) (C := 1) (d := 0)
      (by norm_num) (by norm_num) zero_le_one (fun _ _ => by norm_num)
      (fun x hx => by rw [abs_one, mul_one]; have := hxpow 1 1 x le_rfl one_pos hx; norm_num at this; linarith)
      (fun x hx => by rw [abs_one, mul_one]; have := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; norm_num at this; linarith) hu.1).trans (by norm_num)
  · intro u hu
    refine (abs_chi4PolySeries_le (A0 := 164 / 100) (A1 := 239 / 100) (C := 4) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by unfold chi4P1; rw [abs_le]; constructor <;> linarith)
      (fun x hx => by
        unfold chi4P1
        have htri : |3 / 2 - 2 * x| ≤ 3 / 2 + 2 * x := by rw [abs_le]; constructor <;> linarith
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx; norm_num at h1 h2
        calc x * |3 / 2 - 2 * x| * Real.exp (-x) ≤ x * (3 / 2 + 2 * x) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 3 / 2 * (x * Real.exp (-x)) + 2 * (x ^ 2 * Real.exp (-x)) := by ring
          _ ≤ 164 / 100 := by linarith)
      (fun x hx => by
        unfold chi4P1
        have htri : |3 / 2 - 2 * x| ≤ 3 / 2 + 2 * x := by rw [abs_le]; constructor <;> linarith
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2
        calc x * |3 / 2 - 2 * x| * Real.exp (-(4 / 5 * x)) ≤ x * (3 / 2 + 2 * x) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 3 / 2 * (x * Real.exp (-(4 / 5 * x))) + 2 * (x ^ 2 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 239 / 100 := by linarith) hu.1).trans (by norm_num)
  · intro u hu
    refine (abs_chi4PolySeries_le (A0 := 1163 / 100) (A1 := 2001 / 100) (C := 20) (d := 2)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by unfold chi4P2; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by
        unfold chi4P2
        have htri : |9 / 4 - 10 * x + 4 * x ^ 2| ≤ 9 / 4 + 10 * x + 4 * x ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3
        calc x * |9 / 4 - 10 * x + 4 * x ^ 2| * Real.exp (-x) ≤ x * (9 / 4 + 10 * x + 4 * x ^ 2) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 9 / 4 * (x * Real.exp (-x)) + 10 * (x ^ 2 * Real.exp (-x)) + 4 * (x ^ 3 * Real.exp (-x)) := by ring
          _ ≤ 1163 / 100 := by linarith)
      (fun x hx => by
        unfold chi4P2
        have htri : |9 / 4 - 10 * x + 4 * x ^ 2| ≤ 9 / 4 + 10 * x + 4 * x ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3
        calc x * |9 / 4 - 10 * x + 4 * x ^ 2| * Real.exp (-(4 / 5 * x)) ≤ x * (9 / 4 + 10 * x + 4 * x ^ 2) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 9 / 4 * (x * Real.exp (-(4 / 5 * x))) + 10 * (x ^ 2 * Real.exp (-(4 / 5 * x))) + 4 * (x ^ 3 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 2001 / 100 := by linarith) hu.1).trans (by norm_num)
  · intro u hu
    refine (abs_chi4PolySeries_le (A0 := 1167 / 10) (A1 := 2369 / 10) (C := 100) (d := 3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by unfold chi4P3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by
        unfold chi4P3
        have htri : |27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3| ≤ 27 / 8 + 79 / 2 * x + 42 * x ^ 2 + 8 * x ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; have h4 := hxpow 4 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3 h4
        calc x * |27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3| * Real.exp (-x)
            ≤ x * (27 / 8 + 79 / 2 * x + 42 * x ^ 2 + 8 * x ^ 3) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 27 / 8 * (x * Real.exp (-x)) + 79 / 2 * (x ^ 2 * Real.exp (-x)) +
                42 * (x ^ 3 * Real.exp (-x)) + 8 * (x ^ 4 * Real.exp (-x)) := by ring
          _ ≤ 1167 / 10 := by linarith)
      (fun x hx => by
        unfold chi4P3
        have htri : |27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3| ≤ 27 / 8 + 79 / 2 * x + 42 * x ^ 2 + 8 * x ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; have h4 := hxpow 4 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3 h4
        calc x * |27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3| * Real.exp (-(4 / 5 * x))
            ≤ x * (27 / 8 + 79 / 2 * x + 42 * x ^ 2 + 8 * x ^ 3) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 27 / 8 * (x * Real.exp (-(4 / 5 * x))) + 79 / 2 * (x ^ 2 * Real.exp (-(4 / 5 * x))) +
                42 * (x ^ 3 * Real.exp (-(4 / 5 * x))) + 8 * (x ^ 4 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 2369 / 10 := by linarith) hu.1).trans (by norm_num)
  · intro u hu
    refine (abs_chi4PolySeries_le (A0 := 1510) (A1 := 3617) (C := 700) (d := 4)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by unfold chi4P4; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4])
      (fun x hx => by
        unfold chi4P4
        have htri : |81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4| ≤
            81 / 16 + 145 * x + 310 * x ^ 2 + 144 * x ^ 3 + 16 * x ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; have h4 := hxpow 4 1 x (by norm_num) one_pos hx
        have h5 := hxpow 5 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3 h4 h5
        calc x * |81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4| * Real.exp (-x)
            ≤ x * (81 / 16 + 145 * x + 310 * x ^ 2 + 144 * x ^ 3 + 16 * x ^ 4) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 81 / 16 * (x * Real.exp (-x)) + 145 * (x ^ 2 * Real.exp (-x)) + 310 * (x ^ 3 * Real.exp (-x)) +
                144 * (x ^ 4 * Real.exp (-x)) + 16 * (x ^ 5 * Real.exp (-x)) := by ring
          _ ≤ 1510 := by linarith)
      (fun x hx => by
        unfold chi4P4
        have htri : |81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4| ≤
            81 / 16 + 145 * x + 310 * x ^ 2 + 144 * x ^ 3 + 16 * x ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; have h4 := hxpow 4 (4 / 5) x (by norm_num) (by norm_num) hx
        have h5 := hxpow 5 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3 h4 h5
        calc x * |81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4| * Real.exp (-(4 / 5 * x))
            ≤ x * (81 / 16 + 145 * x + 310 * x ^ 2 + 144 * x ^ 3 + 16 * x ^ 4) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hx) (Real.exp_pos _).le
          _ = 81 / 16 * (x * Real.exp (-(4 / 5 * x))) + 145 * (x ^ 2 * Real.exp (-(4 / 5 * x))) +
                310 * (x ^ 3 * Real.exp (-(4 / 5 * x))) + 144 * (x ^ 4 * Real.exp (-(4 / 5 * x))) +
                16 * (x ^ 5 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 3617 := by linarith) hu.1).trans (by norm_num)

/-- Certified Simpson error bounds (`N = 60`, `B = 1.8`, `h = 0.015`) and tail bounds (`u ≥ 1.8`) for `χ_{-4}` (`k = 0..3`). -/
theorem chi4_simpson_error_and_tail_bounds (k : ℕ) (hk : k ≤ 3) :
    IntegrableOn (fun u => u ^ (2 * k) * chi4Phi u) (Set.Ioi 0) ∧
    |(∫ u in (0 : ℝ)..(18 / 10 : ℝ), u ^ (2 * k) * chi4Phi u) -
      compositeSimpson (fun u => u ^ (2 * k) * chi4Phi u) (18 / 10) 60| ≤
      chi4M4 k * (18 / 10) * ((18 / 10 : ℝ) / (2 * (60 : ℝ))) ^ 4 / 180 ∧
    0 ≤ (∫ u in Set.Ioi (18 / 10 : ℝ), u ^ (2 * k) * chi4Phi u) ∧
    (∫ u in Set.Ioi (18 / 10 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ 100000 / (P12 : ℝ) := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
  have hdb := chi4_deriv4_bounds
  have hphi_pos : ∀ u : ℝ, 0 ≤ u → 0 ≤ chi4Phi u := fun u hu =>
    ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 hlift
      (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
      (fun _ ht => chi4_one_add_R_pos_all ht)).1 u (by linarith)).1.le
  have hphi_ub_all : ∀ u : ℝ, 0 ≤ u → chi4Phi u ≤ 8 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) := fun u hu => by
    change charPolyaKernel 4 chi4Z .odd1 u ≤ _
    rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi4Z 1 = 1 from rfl) .odd1 u]
    have hR0 : |charRSeries 4 chi4Z .odd1 0 u| ≤ 1 / 10 := (chi4_logDeriv2_bounds hu).2.2.1
    have h1R : 1 + charRSeries 4 chi4Z .odd1 0 u ≤ 2 := by linarith [(abs_le.mp hR0).2]
    unfold charT0 charAlpha
    calc 4 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) * (1 + charRSeries 4 chi4Z .odd1 0 u)
        ≤ 4 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) * 2 :=
          mul_le_mul_of_nonneg_left h1R (by positivity)
      _ = 8 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) := by ring
  have hint_k : IntegrableOn (fun u => u ^ (2 * k) * chi4Phi u) (Set.Ioi 0) := by
    obtain ⟨K, hK, hKbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 4) (5 / 2 : ℝ)
    have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    have hcont : ContinuousOn (fun u : ℝ => u ^ (2 * k) * chi4Phi u) (Set.Ioi 0) :=
      (continuous_pow (2 * k)).continuousOn.mul (continuousOn_of_forall_continuousAt fun u _ => (hdb.1 u).continuousAt)
    refine (hint_e.const_mul (8 * (Nat.factorial (2 * k) : ℝ) * K)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 _) (hphi_pos u hu0))]
    have hpow : u ^ (2 * k) ≤ (Nat.factorial (2 * k) : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))).mp (Real.pow_div_factorial_le_exp u hu0 (2 * k))).trans_eq (mul_comm _ _)
    have hexp_c : Real.exp u * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) =
        Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
      unfold charXVar; simp only [Nat.cast_ofNat]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc u ^ (2 * k) * chi4Phi u
        ≤ ((Nat.factorial (2 * k) : ℝ) * Real.exp u) * (8 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u)) :=
          mul_le_mul hpow (hphi_ub_all u hu0) (hphi_pos u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
          linear_combination 8 * (Nat.factorial (2 * k) : ℝ) * hexp_c
      _ ≤ 8 * (Nat.factorial (2 * k) : ℝ) * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hKbd u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) * K * Real.exp (-u) := by ring
  have hsimp := uPow_simpson_error_of_deriv4 (B := 18 / 10) (C0 := 21 / 10) (C1 := 95 / 10) (C2 := 685 / 10)
    (C3 := 704) (C4 := 9362) (N := 60) (k := k) (M4 := chi4M4 k)
    (by norm_num) (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
    hdb.2.2.2.2.1 hdb.2.2.2.2.2.1 hdb.2.2.2.2.2.2.1 hdb.2.2.2.2.2.2.2.1 hdb.2.2.2.2.2.2.2.2
    (by rcases k with _ | _ | _ | _ | k <;> (unfold leibnizM4 chi4M4; norm_num))
  have htail_nn : 0 ≤ ∫ u in Set.Ioi (18 / 10 : ℝ), u ^ (2 * k) * chi4Phi u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) (hphi_pos u (by linarith [Set.mem_Ioi.mp hu]))
  have htail_le : (∫ u in Set.Ioi (18 / 10 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ 100000 / (P12 : ℝ) := by
    have he36 : (3648 / 100 : ℝ) ≤ Real.exp (18 / 5 : ℝ) := by
      have hsq : Real.exp (18 / 5 : ℝ) = (Real.exp (9 / 5 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]; exact (by norm_num : (3648 / 100 : ℝ) ≤ (604 / 100) ^ 2).trans (pow_le_pow_left₀ (by norm_num) exp_9div5_ge 2)
    have hdom_tail : ∀ u ∈ Set.Ioi (18 / 10 : ℝ),
        u ^ (2 * k) * chi4Phi u ≤ (4200 * Real.exp (-28)) * Real.exp (-49 * (u - 18 / 10)) := fun u hu => by
      have hu_ge : (18 / 10 : ℝ) ≤ u := (Set.mem_Ioi.mp hu).le
      set t := u - 18 / 10
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have hu_eq : u = 18 / 10 + t := by dsimp only [t]; ring
      have hu_le : u ≤ (18 / 10 : ℝ) * Real.exp t := by have := Real.add_one_le_exp t; nlinarith
      have hpow_le : u ^ (2 * k) ≤ 35 * Real.exp (6 * t) := by
        have h1 : u ^ (2 * k) ≤ ((18 / 10 : ℝ) * Real.exp t) ^ (2 * k) := pow_le_pow_left₀ (by linarith) hu_le (2 * k)
        have h2 : ((18 / 10 : ℝ) * Real.exp t) ^ (2 * k) = (18 / 10 : ℝ) ^ (2 * k) * Real.exp ((2 * k : ℕ) * t) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
        have h3 : (18 / 10 : ℝ) ^ (2 * k) ≤ 35 := by
          rcases k with _ | _ | _ | _ | k <;> first | (norm_num; done) | linarith
        have h2k6 : ((2 * k : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by linarith : 2 * k ≤ 6)
        have h4 : Real.exp ((2 * k : ℕ) * t) ≤ Real.exp (6 * t) := Real.exp_le_exp.mpr (by nlinarith)
        calc u ^ (2 * k) ≤ (18 / 10 : ℝ) ^ (2 * k) * Real.exp ((2 * k : ℕ) * t) := h2 ▸ h1
          _ ≤ 35 * Real.exp (6 * t) := mul_le_mul h3 h4 (Real.exp_pos _).le (by norm_num)
      have he32_le : Real.exp ((3 / 2 : ℝ) * u) ≤ 15 * Real.exp ((3 / 2 : ℝ) * t) := by
        rw [hu_eq, mul_add, Real.exp_add]
        have he27 : Real.exp ((3 / 2 : ℝ) * (18 / 10)) ≤ 15 := by
          have hbd := Real.exp_bound (x := (9 / 10 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 6) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hbd
          have h1 := (abs_le.mp hbd).2; rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)] at h1; norm_num at h1
          have hcube : Real.exp ((3 / 2 : ℝ) * (18 / 10)) = (Real.exp (9 / 10 : ℝ)) ^ 3 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
          rw [hcube]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (9 / 10) ≤ 246 / 100) 3).trans (by norm_num)
        exact mul_le_mul_of_nonneg_right he27 (Real.exp_pos _).le
      have hx_ge : 28 + 57 * t ≤ charXVar 4 u := by
        unfold charXVar; rw [hu_eq, mul_add, Real.exp_add]
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : (285 / 10 : ℝ) ≤ Real.pi / 4 * Real.exp (18 / 5 : ℝ) := by nlinarith [Real.pi_gt_d4, he36]
        have h3 : Real.pi / (4 : ℕ) * (Real.exp (2 * (18 / 10 : ℝ)) * Real.exp (2 * t)) =
            (Real.pi / 4 * Real.exp (18 / 5 : ℝ)) * Real.exp (2 * t) := by norm_num; ring
        rw [h3]; nlinarith
      have hex_le : Real.exp (-charXVar 4 u) ≤ Real.exp (-28) * Real.exp (-57 * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc u ^ (2 * k) * chi4Phi u
          ≤ (35 * Real.exp (6 * t)) * (8 * (15 * Real.exp ((3 / 2 : ℝ) * t)) * (Real.exp (-28) * Real.exp (-57 * t))) :=
            mul_le_mul hpow_le ((hphi_ub_all u (by linarith)).trans (mul_le_mul (mul_le_mul_of_nonneg_left he32_le (by norm_num))
              hex_le (Real.exp_pos _).le (by positivity))) (hphi_pos u (by linarith)) (by positivity)
        _ = (4200 * Real.exp (-28)) * Real.exp (-(99 / 2 : ℝ) * t) := by
            have : Real.exp (6 * t) * Real.exp ((3 / 2 : ℝ) * t) * Real.exp (-57 * t) = Real.exp (-(99 / 2 : ℝ) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linear_combination 4200 * Real.exp (-28) * this
        _ ≤ (4200 * Real.exp (-28)) * Real.exp (-49 * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hint_dom : IntegrableOn (fun u : ℝ => (4200 * Real.exp (-28)) * Real.exp (-49 * (u - 18 / 10))) (Set.Ioi (18 / 10)) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := (-49 : ℝ)) (by norm_num) (18 / 10 : ℝ)).const_mul
        ((4200 * Real.exp (-28)) * Real.exp (49 * (18 / 10)))
      exact IntegrableOn.congr_fun h1 (fun u _ => by rw [mul_assoc (4200 * Real.exp (-28)), ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have heval : (∫ u in Set.Ioi (18 / 10 : ℝ), (4200 * Real.exp (-28)) * Real.exp (-49 * (u - 18 / 10))) =
        (4200 * Real.exp (-28)) / 49 := by
      have hcongr : Set.EqOn (fun u : ℝ => (4200 * Real.exp (-28)) * Real.exp (-49 * (u - 18 / 10)))
          (fun u : ℝ => ((4200 * Real.exp (-28)) * Real.exp (49 * (18 / 10))) * Real.exp (-49 * u)) (Set.Ioi (18 / 10)) :=
        fun u _ => by dsimp only; rw [mul_assoc (4200 * Real.exp (-28)), ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-49 : ℝ) < 0) (18 / 10 : ℝ)]
      have hcan : Real.exp (49 * (18 / 10)) * Real.exp (-49 * (18 / 10)) = 1 := by rw [← Real.exp_add]; norm_num
      have h1 : (4200 * Real.exp (-28) * Real.exp (49 * (18 / 10))) * (-Real.exp (-49 * (18 / 10)) / -49) =
          (4200 * Real.exp (-28)) * (Real.exp (49 * (18 / 10)) * Real.exp (-49 * (18 / 10))) / 49 := by ring
      rw [h1, hcan, mul_one]
    have hle := setIntegral_mono_on (hint_k.mono_set (Set.Ioi_subset_Ioi (by norm_num))) hint_dom measurableSet_Ioi hdom_tail
    rw [heval] at hle
    have he28 : Real.exp (-28) ≤ (1000 / 2718 : ℝ) ^ 28 := exp_neg_le_pow 28 (by norm_num)
    have hnum : (4200 * (1000 / 2718 : ℝ) ^ 28) / 49 ≤ 100000 / (P12 : ℝ) := by unfold P12; norm_num
    exact hle.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he28 (by norm_num)) (by norm_num)).trans hnum)
  exact ⟨hint_k, hsimp, htail_nn, htail_le⟩

/-- Pointwise inner series split for `χ_{-4}`: `n = 1, 3, 5` exact + `n ≥ 7` tail `≤ 1 / P12`. -/
theorem chi4_inner_series_split {u : ℝ} (hu : 0 ≤ u) :
    ∃ r : ℝ, |r| ≤ 1 / (P12 : ℝ) ∧
      chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
        (Real.exp (-charXVar 4 u) - 3 * Real.exp (-(9 * charXVar 4 u)) +
          5 * Real.exp (-(25 * charXVar 4 u)) + r) := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hS := (chi4PolySeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    zero_le_one (fun _ _ => by norm_num) u).1 u
  have hS_in : Summable (fun n : ℕ =>
      (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))) := by
    have h1 := hS.mul_left (1 / (4 * Real.exp ((3 / 2 : ℝ) * u)))
    refine h1.congr fun n => ?_
    unfold charXVar; simp only [Nat.cast_ofNat]
    have hexp : Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 4 * Real.exp (2 * u)) := by ring
    rw [hexp]; field_simp [(Real.exp_pos ((3 / 2 : ℝ) * u)).ne']
  have hphi_eq : chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
      ∑' n : ℕ, (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u)) := by
    rw [chi4Phi_eq_chi4PolySeries]; unfold chi4PolySeries; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold charXVar; simp only [Nat.cast_ofNat]
    have hexp : Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 4 * Real.exp (2 * u)) := by ring
    rw [hexp]; ring
  rw [← hS_in.sum_add_tsum_nat_add 6] at hphi_eq
  set r := ∑' m : ℕ, (chi4Z ((m + 6 + 1 : ℕ) : ℤ) : ℝ) * ((m + 6 + 1 : ℕ) : ℝ) *
    Real.exp (-(((m + 6 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
  refine ⟨r, ?_, ?_⟩
  · have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
    have hx_ge : (785 / 1000 : ℝ) ≤ charXVar 4 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    have hq : Summable (fun m : ℕ => (3 * (1000 / 2718 : ℝ) ^ 33) * (1 / 1000 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖(chi4Z ((m + 6 + 1 : ℕ) : ℤ) : ℝ) * ((m + 6 + 1 : ℕ) : ℝ) *
        Real.exp (-(((m + 6 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))‖ ≤
        (3 * (1000 / 2718 : ℝ) ^ 33) * (1 / 1000 : ℝ) ^ m := fun m => by
      set k := m + 7
      set z := (k : ℝ) ^ 2 * charXVar 4 u
      have hk7 : (7 : ℝ) ≤ (k : ℝ) := by dsimp only [k]; exact_mod_cast (by linarith : 7 ≤ m + 7)
      have hz0 : 0 ≤ z := by dsimp only [z]; positivity
      have hk_le_z : (k : ℝ) ≤ z := by dsimp only [z]; nlinarith
      have hsplit : Real.exp (-z) = Real.exp (-(1 / 8 * z)) * Real.exp (-(7 / 8 * z)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpk : z * Real.exp (-(1 / 8 * z)) ≤ 3 := by
        have h := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hz0
        norm_num at h; linarith
      have htail_e : Real.exp (-(7 / 8 * z)) ≤ (1000 / 2718 : ℝ) ^ 33 * (1 / 1000 : ℝ) ^ m := by
        have hsq : 49 + 14 * (m : ℝ) ≤ (k : ℝ) ^ 2 := by dsimp only [k]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hz_lb : 33 + 8 * (m : ℝ) ≤ 7 / 8 * z := by dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-(7 / 8 * z)) ≤ Real.exp (-33) * (Real.exp (-8)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have ha : Real.exp (-33) ≤ (1000 / 2718 : ℝ) ^ 33 := exp_neg_le_pow 33 le_rfl
        have hb : Real.exp (-8) ≤ 1 / 1000 := (exp_neg_le_pow 8 le_rfl).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 6 + 1)), abs_of_pos (Real.exp_pos _)]
      have hχ := hχ_abs ((m + 6 + 1 : ℕ) : ℤ)
      calc |(chi4Z ((m + 6 + 1 : ℕ) : ℤ) : ℝ)| * ((m + 6 + 1 : ℕ) : ℝ) * Real.exp (-(((m + 6 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
          ≤ 1 * (k : ℝ) * Real.exp (-z) := by
            dsimp only [k, z]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ (Nat.cast_nonneg _)) (Real.exp_pos _).le
        _ ≤ (z * Real.exp (-(1 / 8 * z))) * Real.exp (-(7 / 8 * z)) := by rw [one_mul, hsplit, mul_assoc]; gcongr
        _ ≤ 3 * ((1000 / 2718 : ℝ) ^ 33 * (1 / 1000 : ℝ) ^ m) := mul_le_mul hpk htail_e (Real.exp_pos _).le (by norm_num)
        _ = (3 * (1000 / 2718 : ℝ) ^ 33) * (1 / 1000 : ℝ) ^ m := by ring
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; unfold P12; norm_num
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((1 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((2 + 1 : ℕ) : ℤ) = -1 from rfl, show chi4Z ((3 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((4 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((5 + 1 : ℕ) : ℤ) = 0 from rfl]
    push_cast; ring_nf

end

#print axioms chi4_simpson_error_and_tail_bounds
#print axioms chi4_inner_series_split

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Deriv4AndTailBounds
