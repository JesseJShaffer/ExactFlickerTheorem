module

public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine
public import RiemannHypothesis.Research.Chi4Deriv4AndTailBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: 100%-EXPONENT `C^4` DERIVATIVE ENVELOPE FOR `chi4Phi` ON `[0, ∞)`
-- ============================================================================

noncomputable def chi4WSeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, 4 * (chi4Z ((n + 1 : ℕ) : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
    P (Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

noncomputable def chi4WP1 (x : ℝ) : ℝ := 3 / 2 - 2 * x
noncomputable def chi4WP2 (x : ℝ) : ℝ := 9 / 4 - 10 * x + 4 * x ^ 2
noncomputable def chi4WP3 (x : ℝ) : ℝ := 27 / 8 - 79 / 2 * x + 42 * x ^ 2 - 8 * x ^ 3
noncomputable def chi4WP4 (x : ℝ) : ℝ := 81 / 16 - 145 * x + 310 * x ^ 2 - 144 * x ^ 3 + 16 * x ^ 4

private theorem chi4WSeries_summable_and_ball {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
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

private theorem hasDerivAt_chi4WSeries {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (chi4WSeries P)
      (chi4WSeries (fun x => (3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (3 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (chi4WSeries_summable_and_ball hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, _, hbd⟩ := (chi4WSeries_summable_and_ball hC₂ hQ_bd u₀).2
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

private theorem chi4Phi_eq_chi4WSeries (u : ℝ) : chi4Phi u = chi4WSeries (fun _ => 1) u := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  change charPolyaKernel 4 chi4Z .odd1 u = _
  rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi4Z 1 = 1 from rfl) .odd1 u]
  have hS := (chi4WSeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    zero_le_one (fun _ _ => by norm_num) u).1 u
  unfold chi4WSeries; rw [hS.tsum_eq_zero_add]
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

/-- **100%-Exponent Bound on `chi4WSeries P u`:** keeps full `e^{-x(u)}` on `k = 1` and pulls
    `e^{-5 x(u)}` cleanly out of the entire `k ≥ 3` tail! -/
private theorem abs_chi4WSeries_exp_split {P : ℝ → ℝ} {A_tail : ℝ} (hAt : 0 ≤ A_tail)
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP_poly : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d))
    (hbd_tail : ∀ z : ℝ, 0 ≤ z → z * |P z| * Real.exp (-(1 / 4 * z)) ≤ A_tail)
    {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi / 4 * Real.exp (2 * u)
    |chi4WSeries P u| ≤ 4 * Real.exp ((3 / 2 : ℝ) * u) * |P x| * Real.exp (-x) +
      (47 / 100 : ℝ) * A_tail * Real.exp (-(5 * x)) := by
  dsimp only
  set x := Real.pi / 4 * Real.exp (2 * u)
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hS := (chi4WSeries_summable_and_ball hC hP_poly u).1 u
  have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have h16pi : 16 / Real.pi ≤ 51 / 10 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have he32 : Real.exp ((3 / 2 : ℝ) * u) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have hx0_ge : (785 / 1000 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  unfold chi4WSeries
  rw [← hS.sum_add_tsum_nat_add 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hz1 : chi4Z ((1 + 1 : ℕ) : ℤ) = 0 := rfl
  have hz3 : chi4Z ((3 + 1 : ℕ) : ℤ) = 0 := rfl
  simp only [hz1, hz3, Int.cast_zero, mul_zero, zero_mul, add_zero]
  have ht0 : |4 * (chi4Z ((0 + 1 : ℕ) : ℤ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| =
      4 * Real.exp ((3 / 2 : ℝ) * u) * |P x| * Real.exp (-x) := by
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; push_cast; simp only [mul_one, one_pow]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hterm_k : ∀ k : ℕ, 3 ≤ k →
      |4 * (chi4Z (k : ℤ) : ℝ) * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * A_tail * Real.exp (-(5 * x)) *
        ((1 / (k : ℝ)) * Real.exp (-((7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) := fun k hk3 => by
    set xk := Real.pi / 4 * (k : ℝ) ^ 2 * Real.exp (2 * u)
    have hxk_eq : xk = (k : ℝ) ^ 2 * x := by dsimp only [xk, x]; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hxk_nn : 0 ≤ xk := by dsimp only [xk]; positivity
    have h4e : 4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤ (51 / 10 : ℝ) * (1 / (k : ℝ)) * xk := by
      have h1 : 4 * (k : ℝ) * Real.exp (2 * u) = (16 / Real.pi) * (1 / (k : ℝ)) * xk := by
        dsimp only [xk]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
      have h2 : 4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤ 4 * (k : ℝ) * Real.exp (2 * u) := by nlinarith [hk_pos]
      have h3 : (16 / Real.pi) * (1 / (k : ℝ)) * xk ≤ (51 / 10 : ℝ) * (1 / (k : ℝ)) * xk := by
        nlinarith [h16pi, show (0 : ℝ) ≤ (1 / (k : ℝ)) * xk by positivity]
      linarith
    have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hsplit_e : Real.exp (-xk) ≤ Real.exp (-(5 * x)) * Real.exp (-(1 / 4 * xk)) *
        Real.exp (-((7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk9 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h59 : 5 * x ≤ (5 / 9 : ℝ) * (k : ℝ) ^ 2 * x := by nlinarith
      have h736 : (7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ) ≤ (7 / 36 : ℝ) * (k : ℝ) ^ 2 * x := by nlinarith [hk9]
      rw [hxk_eq]; linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hk_pos, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hχ_k : 4 * |(chi4Z (k : ℤ) : ℝ)| * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) ≤
        4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hχ_abs (k : ℤ)]) hk_pos.le) (Real.exp_pos _).le
    calc 4 * |(chi4Z (k : ℤ) : ℝ)| * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u) * |P xk| * Real.exp (-xk)
        ≤ (4 * (k : ℝ) * Real.exp ((3 / 2 : ℝ) * u)) * |P xk| * Real.exp (-xk) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ_k (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ ((51 / 10 : ℝ) * (1 / (k : ℝ)) * xk) * |P xk| *
            (Real.exp (-(5 * x)) * Real.exp (-(1 / 4 * xk)) * Real.exp (-((7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4e (abs_nonneg _)) hsplit_e (Real.exp_pos _).le (by positivity)
      _ = (51 / 10 : ℝ) * (xk * |P xk| * Real.exp (-(1 / 4 * xk))) * Real.exp (-(5 * x)) *
            ((1 / (k : ℝ)) * Real.exp (-((7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) := by ring
      _ ≤ (51 / 10 : ℝ) * A_tail * Real.exp (-(5 * x)) *
            ((1 / (k : ℝ)) * Real.exp (-((7 / 36 : ℝ) * (k : ℝ) ^ 2 * (785 / 1000 : ℝ)))) := by
          gcongr; exact hbd_tail xk hxk_nn
  have ht2 : |4 * (chi4Z ((2 + 1 : ℕ) : ℤ) : ℝ) * ((2 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * (85 / 1000 : ℝ) * A_tail * Real.exp (-(5 * x)) := by
    have h := hterm_k 3 le_rfl
    have he3 : Real.exp (-((7 / 36 : ℝ) * (3 : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ 255 / 1000 := by
      have h1 : Real.exp (-((7 / 36 : ℝ) * (3 : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ Real.exp (-(1373 / 1000 : ℝ)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 : (1000 / 255 : ℝ) ≤ Real.exp (1373 / 1000 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1373 / 1000) 8
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs; linarith
      exact h1.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num))
    have h13 : (1 / (3 : ℝ)) * Real.exp (-((7 / 36 : ℝ) * (3 : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ 85 / 1000 := by linarith
    push_cast at h ⊢
    refine h.trans ((mul_le_mul_of_nonneg_left h13
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 10) hAt) (Real.exp_pos (-(5 * x))).le)).trans_eq (by ring))
  have htail4 : |∑' m : ℕ, 4 * (chi4Z ((m + 4 + 1 : ℕ) : ℤ) : ℝ) * ((m + 4 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
      P (Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (51 / 10 : ℝ) * (7 / 1000 : ℝ) * A_tail * Real.exp (-(5 * x)) := by
    have hq : Summable (fun m : ℕ => ((51 / 10 : ℝ) * A_tail * Real.exp (-(5 * x)) * (1 / 5) * (1 / 40)) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖4 * (chi4Z ((m + 4 + 1 : ℕ) : ℤ) : ℝ) * ((m + 4 + 1 : ℕ) : ℝ) * Real.exp ((3 / 2 : ℝ) * u) *
        P (Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 4 * ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        ((51 / 10 : ℝ) * A_tail * Real.exp (-(5 * x)) * (1 / 5) * (1 / 40)) * (1 / 4 : ℝ) ^ m := fun m => by
      rw [Real.norm_eq_abs, show m + 4 + 1 = m + 5 from rfl]
      have h := hterm_k (m + 5) (by linarith)
      have h5 : (5 : ℝ) ≤ ((m + 5 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 5 ≤ m + 5)
      have hinv5 : 1 / ((m + 5 : ℕ) : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      have hexp_m : Real.exp (-((7 / 36 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤ (1 / 40 : ℝ) * (1 / 4 : ℝ) ^ m := by
        have hsq : 25 + 10 * (m : ℝ) ≤ ((m + 5 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-((7 / 36 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤
            Real.exp (-(38 / 10 : ℝ)) * (Real.exp (-(15 / 10 : ℝ))) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have ha : Real.exp (-(38 / 10 : ℝ)) ≤ 1 / 40 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 38 / 10) 10
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs; rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) (by linarith : (40 : ℝ) ≤ Real.exp (38 / 10))).trans (by norm_num)
        have hb : Real.exp (-(15 / 10 : ℝ)) ≤ 1 / 4 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 10) 6
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs; rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ Real.exp (15 / 10))).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by norm_num))
      have hprod : (1 / ((m + 5 : ℕ) : ℝ)) * Real.exp (-((7 / 36 : ℝ) * ((m + 5 : ℕ) : ℝ) ^ 2 * (785 / 1000 : ℝ))) ≤
          (1 / 5 : ℝ) * ((1 / 40 : ℝ) * (1 / 4 : ℝ) ^ m) := mul_le_mul hinv5 hexp_m (Real.exp_pos _).le (by norm_num)
      refine h.trans ((mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 10) hAt) (Real.exp_pos _).le)).trans_eq (by ring))
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    nlinarith [hAt, Real.exp_pos (-(5 * x))]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (le_of_eq ht0) ht2)) htail4).trans (by
    nlinarith [hAt, Real.exp_pos (-(5 * x))]))

/-- **Exact 4-Derivative Chain & 100%-Exponent Pointwise Envelopes for `chi4Phi` on `[0, ∞)`:**
    Preserves `100%` of `e^{-x(u)}` on every derivative `j = 0, 1, 2, 3, 4`! -/
theorem chi4_deriv4_exp_envelope :
    (∀ u : ℝ, HasDerivAt chi4Phi (chi4WSeries chi4WP1 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4WSeries chi4WP1) (chi4WSeries chi4WP2 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4WSeries chi4WP2) (chi4WSeries chi4WP3 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi4WSeries chi4WP3) (chi4WSeries chi4WP4 u) u) ∧
    (∀ u : ℝ, 0 ≤ u → |chi4Phi u| ≤ 4 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      1 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi4WSeries chi4WP1 u| ≤
      6 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      8 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      10 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi4WSeries chi4WP2 u| ≤
      9 * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      40 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      16 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      220 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi4WSeries chi4WP3 u| ≤
      (27 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      158 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      168 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      32 * (Real.pi / 4) ^ 3 * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      6500 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi4WSeries chi4WP4 u| ≤
      (81 / 4 : ℝ) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      580 * (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      1240 * (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      576 * (Real.pi / 4) ^ 3 * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      64 * (Real.pi / 4) ^ 4 * Real.exp ((19 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) +
      260000 * Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u)))) := by
  have hpoly_bd : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ^ d ≤ 1 + x ^ (d + 1) := fun d x hx => by
    rcases le_or_gt x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx (d + 1)])
    · rw [pow_succ]; nlinarith [pow_nonneg hx d]
  have hx4 : ∀ (d : ℕ) (x : ℝ), 1 ≤ d → 0 ≤ x →
      x ^ d * Real.exp (-(1 / 4 * x)) ≤ ((d : ℝ) / ((1 / 4 : ℝ) * (2718 / 1000 : ℝ))) ^ d := fun d x hd hx =>
    pow_mul_exp_neg_le_max d hd (by norm_num) hx
  have he_comb : ∀ (d : ℕ) (u : ℝ),
      Real.exp ((3 / 2 : ℝ) * u) * ((Real.pi / 4 * Real.exp (2 * u)) ^ d) * Real.exp (-(Real.pi / 4 * Real.exp (2 * u))) =
        (Real.pi / 4) ^ d * Real.exp (((3 / 2 : ℝ) + 2 * (d : ℝ)) * u - (Real.pi / 4) * Real.exp (2 * u)) := fun d u => by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have h1 : Real.exp ((3 / 2 : ℝ) * u) * Real.exp ((d : ℕ) * (2 * u)) * Real.exp (-(Real.pi / 4 * Real.exp (2 * u))) =
        Real.exp (((3 / 2 : ℝ) + 2 * (d : ℝ)) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (Real.pi / 4) ^ d * h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rw [show chi4Phi = chi4WSeries (fun _ => 1) from funext chi4Phi_eq_chi4WSeries]
    exact (hasDerivAt_chi4WSeries (P := fun _ => (1 : ℝ)) (P' := fun _ => 0) (C₁ := 1) (C₂ := 4) (d₁ := 0) (d₂ := 1)
      zero_le_one (by norm_num) (fun x => hasDerivAt_const x (1 : ℝ)) (fun _ _ => by norm_num)
      (fun x hx => by rw [abs_le]; constructor <;> linarith) u).congr_deriv (by congr 1; ext x; unfold chi4WP1; ring)
  · intro u
    exact (hasDerivAt_chi4WSeries (P := chi4WP1) (P' := fun _ => -2) (C₁ := 4) (C₂ := 20) (d₁ := 1) (d₂ := 2)
      (by norm_num) (by norm_num) (fun x => ((hasDerivAt_const x (3 / 2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp))
      (fun x hx => by unfold chi4WP1; rw [abs_le]; constructor <;> linarith)
      (fun x hx => by unfold chi4WP1; rw [abs_le]; constructor <;> nlinarith) u).congr_deriv (by congr 1; ext x; unfold chi4WP1 chi4WP2; ring)
  · intro u
    exact (hasDerivAt_chi4WSeries (P := chi4WP2) (P' := fun x => -10 + 8 * x) (C₁ := 20) (C₂ := 100) (d₁ := 2) (d₂ := 3)
      (by norm_num) (by norm_num)
      (fun x => (((hasDerivAt_const x (9 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul 10)).add ((hasDerivAt_pow 2 x).const_mul 4)).congr_deriv (by simp; ring))
      (fun x hx => by unfold chi4WP2; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by unfold chi4WP2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]) u).congr_deriv (by congr 1; ext x; unfold chi4WP2 chi4WP3; ring)
  · intro u
    exact (hasDerivAt_chi4WSeries (P := chi4WP3) (P' := fun x => -(79 / 2 : ℝ) + 84 * x - 24 * x ^ 2)
      (C₁ := 100) (C₂ := 700) (d₁ := 3) (d₂ := 4) (by norm_num) (by norm_num)
      (fun x => ((((hasDerivAt_const x (27 / 8 : ℝ)).sub ((hasDerivAt_id x).const_mul (79 / 2))).add ((hasDerivAt_pow 2 x).const_mul 42)).sub ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by simp; ring))
      (fun x hx => by unfold chi4WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by unfold chi4WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]) u).congr_deriv (by congr 1; ext x; unfold chi4WP3 chi4WP4; ring)
  · intro u hu; rw [chi4Phi_eq_chi4WSeries]
    have h := abs_chi4WSeries_exp_split (P := fun _ => (1 : ℝ)) (A_tail := 3 / 2) (C := 1) (d := 0)
      (by norm_num) zero_le_one (fun _ _ => by norm_num)
      (fun z hz => by rw [abs_one, mul_one]; have := hx4 1 z le_rfl hz; norm_num at this; linarith) hu
    dsimp only at h
    have h0 := he_comb 0 u; norm_num at h0
    rw [abs_one, mul_one, mul_assoc, h0] at h
    have h5 : Real.exp (-(5 * (Real.pi / 4 * Real.exp (2 * u)))) = Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) := by congr 1; ring
    rw [h5] at h; nlinarith [Real.exp_pos (-(5 * (Real.pi / 4) * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi4WSeries_exp_split (P := chi4WP1) (A_tail := 20) (C := 4) (d := 1)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi4WP1; rw [abs_le]; constructor <;> linarith)
      (fun z hz => by
        unfold chi4WP1; have ht : |3 / 2 - 2 * z| ≤ 3 / 2 + 2 * z := by rw [abs_le]; constructor <;> linarith
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; norm_num at h1 h2
        calc z * |3 / 2 - 2 * z| * Real.exp (-(1 / 4 * z)) ≤ z * (3 / 2 + 2 * z) * Real.exp (-(1 / 4 * z)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos _).le
          _ = 3 / 2 * (z * Real.exp (-(1 / 4 * z))) + 2 * (z ^ 2 * Real.exp (-(1 / 4 * z))) := by ring
          _ ≤ 20 := by linarith) hu
    dsimp only at h
    set x := Real.pi / 4 * Real.exp (2 * u)
    have ht : |chi4WP1 x| ≤ 3 / 2 + 2 * x := by unfold chi4WP1; rw [abs_le]; constructor <;> linarith [show 0 ≤ x by dsimp only [x]; positivity]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; norm_num at h0 h1
    have h5 : Real.exp (-(5 * x)) = Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((3 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; rw [h5] at h; nlinarith [h0, h1, Real.exp_pos (-(5 * (Real.pi / 4) * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi4WSeries_exp_split (P := chi4WP2) (A_tail := 450) (C := 20) (d := 2)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi4WP2; rw [abs_le]; constructor <;> nlinarith)
      (fun z hz => by
        unfold chi4WP2; have ht : |9 / 4 - 10 * z + 4 * z ^ 2| ≤ 9 / 4 + 10 * z + 4 * z ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz; norm_num at h1 h2 h3
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le; linarith) hu
    dsimp only at h; set x := Real.pi / 4 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi4WP2 x| ≤ 9 / 4 + 10 * x + 4 * x ^ 2 := by unfold chi4WP2; rw [abs_le]; constructor <;> nlinarith
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; norm_num at h0 h1 h2
    have h5 : Real.exp (-(5 * x)) = Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((3 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; rw [h5] at h; nlinarith [h0, h1, h2, Real.exp_pos (-(5 * (Real.pi / 4) * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi4WSeries_exp_split (P := chi4WP3) (A_tail := 13600) (C := 100) (d := 3)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi4WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun z hz => by
        unfold chi4WP3; have ht : |27 / 8 - 79 / 2 * z + 42 * z ^ 2 - 8 * z ^ 3| ≤ 27 / 8 + 79 / 2 * z + 42 * z ^ 2 + 8 * z ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hz 2, pow_nonneg hz 3]
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz; have h4 := hx4 4 z (by norm_num) hz
        norm_num at h1 h2 h3 h4
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le
        have hex : z * (27 / 8 + 79 / 2 * z + 42 * z ^ 2 + 8 * z ^ 3) * Real.exp (-(1 / 4 * z)) =
            27 / 8 * (z * Real.exp (-(1 / 4 * z))) + 79 / 2 * (z ^ 2 * Real.exp (-(1 / 4 * z))) +
            42 * (z ^ 3 * Real.exp (-(1 / 4 * z))) + 8 * (z ^ 4 * Real.exp (-(1 / 4 * z))) := by ring
        linarith) hu
    dsimp only at h; set x := Real.pi / 4 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi4WP3 x| ≤ 27 / 8 + 79 / 2 * x + 42 * x ^ 2 + 8 * x ^ 3 := by
      unfold chi4WP3; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx_nn 2, pow_nonneg hx_nn 3]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; have h3 := he_comb 3 u; norm_num at h0 h1 h2 h3
    have h5 : Real.exp (-(5 * x)) = Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((3 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; rw [h5] at h; nlinarith [h0, h1, h2, h3, Real.exp_pos (-(5 * (Real.pi / 4) * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi4WSeries_exp_split (P := chi4WP4) (A_tail := 550000) (C := 700) (d := 4)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi4WP4; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4])
      (fun z hz => by
        unfold chi4WP4; have ht : |81 / 16 - 145 * z + 310 * z ^ 2 - 144 * z ^ 3 + 16 * z ^ 4| ≤
            81 / 16 + 145 * z + 310 * z ^ 2 + 144 * z ^ 3 + 16 * z ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hz 2, pow_nonneg hz 3, pow_nonneg hz 4]
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz
        have h4 := hx4 4 z (by norm_num) hz; have h5 := hx4 5 z (by norm_num) hz; norm_num at h1 h2 h3 h4 h5
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le
        have hex : z * (81 / 16 + 145 * z + 310 * z ^ 2 + 144 * z ^ 3 + 16 * z ^ 4) * Real.exp (-(1 / 4 * z)) =
            81 / 16 * (z * Real.exp (-(1 / 4 * z))) + 145 * (z ^ 2 * Real.exp (-(1 / 4 * z))) +
            310 * (z ^ 3 * Real.exp (-(1 / 4 * z))) + 144 * (z ^ 4 * Real.exp (-(1 / 4 * z))) +
            16 * (z ^ 5 * Real.exp (-(1 / 4 * z))) := by ring
        linarith) hu
    dsimp only at h; set x := Real.pi / 4 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi4WP4 x| ≤ 81 / 16 + 145 * x + 310 * x ^ 2 + 144 * x ^ 3 + 16 * x ^ 4 := by
      unfold chi4WP4; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx_nn 2, pow_nonneg hx_nn 3, pow_nonneg hx_nn 4]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; have h3 := he_comb 3 u; have h4 := he_comb 4 u
    norm_num at h0 h1 h2 h3 h4
    have h5 : Real.exp (-(5 * x)) = Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((3 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; rw [h5] at h; nlinarith [h0, h1, h2, h3, h4, Real.exp_pos (-(5 * (Real.pi / 4) * Real.exp (2 * u)))]

-- ============================================================================
-- SECTION 2: TANGENT-LINE DOUBLE-EXP PEAK BOUND, GENERAL LEIBNIZ 4-RULE,
--            TWO-SIDED `[0, A]`/`[B, ∞)` TAILS & `P36` INNER SERIES SPLIT
-- ============================================================================

/-- **Zero-Calculus Tangent-Line Peak Bound for `u^m * exp(b u - α e^{2u})` (`m ≥ 0`):**
    Uses `exp(2u) ≥ exp(2u0) * (1 + 2(u - u0))` and `pow_mul_exp_neg_le_max` uniformly for all `u ≥ 0`. -/
theorem pow_mul_exp_double_exp_tangent_bound {m : ℕ} {b α u0 e2Lo lam pref : ℝ}
    (hα : 0 < α) (hlam : 0 < lam)
    (he2 : e2Lo ≤ Real.exp (2 * u0))
    (hlam_le : lam ≤ 2 * α * e2Lo - b)
    (hpref : Real.exp (-(α * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ pref)
    {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (b * u - α * Real.exp (2 * u)) ≤
      pref * ((m : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ m := by
  have htan : Real.exp (2 * u0) * (1 + 2 * (u - u0)) ≤ Real.exp (2 * u) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (u - u0))) (Real.exp_pos (2 * u0)).le
    rw [← Real.exp_add, show 2 * u0 + 2 * (u - u0) = 2 * u by ring] at h; linarith
  have hexp_le : Real.exp (b * u - α * Real.exp (2 * u)) ≤
      Real.exp (-(α * Real.exp (2 * u0) * (1 - 2 * u0))) * Real.exp (-(lam * u)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left htan hα.le
    have h2 := mul_le_mul_of_nonneg_right (by nlinarith : (2 * α * e2Lo - b) ≤ 2 * α * Real.exp (2 * u0) - b) hu
    have h3 := mul_le_mul_of_nonneg_right hlam_le hu
    linarith
  have hpk : u ^ m * Real.exp (-(lam * u)) ≤ ((m : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    · exact pow_mul_exp_neg_le_max m hm hlam hu
  calc u ^ m * Real.exp (b * u - α * Real.exp (2 * u))
      ≤ u ^ m * (Real.exp (-(α * Real.exp (2 * u0) * (1 - 2 * u0))) * Real.exp (-(lam * u))) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hu m)
    _ = Real.exp (-(α * Real.exp (2 * u0) * (1 - 2 * u0))) * (u ^ m * Real.exp (-(lam * u))) := by ring
    _ ≤ pref * ((m : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ m :=
        mul_le_mul hpref hpk (mul_nonneg (pow_nonneg hu m) (Real.exp_pos _).le) ((Real.exp_pos _).le.trans hpref)

/-- **Universal Leibniz 4th-Derivative Simpson Error for `(u/c)^{2k} * f0 u` on `[A, B]` (`k ≥ 2`):**
    Takes ANY pointwise bound `M4` on the 5-term Leibniz sum of `((u/c)^{2k} * f0 u)^{(4)}`. -/
theorem scaled_uPow_simpsonAB_error_ge2 {f0 f1 f2 f3 f4 : ℝ → ℝ} {c A B M4 : ℝ} {N k : ℕ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAB : A ≤ B) (hN : 1 ≤ N) (hk : 2 ≤ k)
    (hd1 : ∀ u ∈ Set.Icc A B, HasDerivAt f0 (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc A B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc A B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc A B, HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc A B,
      let m := 2 * k
      ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |f0 u| +
      4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |f1 u| +
      6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |f2 u| +
      4 * (m : ℝ) * u ^ (m - 1) * |f3 u| +
      u ^ m * |f4 u| ≤ c ^ m * M4) :
    |(∫ u in A..B, (u / c) ^ (2 * k) * f0 u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * f0 u) A B N| ≤
      M4 * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
  set m := 2 * k
  have hm4 : 4 ≤ m := by dsimp only [m]; linarith
  have hc_m : 0 < c ^ m := pow_pos hc m
  have hpow_d : ∀ (r : ℕ) (u : ℝ), 1 ≤ r →
      HasDerivAt (fun t : ℝ => t ^ r) ((r : ℝ) * u ^ (r - 1)) u := fun r u _ => hasDerivAt_pow r u
  let q0 : ℝ → ℝ := fun u => u ^ m
  let q1 : ℝ → ℝ := fun u => (m : ℝ) * u ^ (m - 1)
  let q2 : ℝ → ℝ := fun u => ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2)
  let q3 : ℝ → ℝ := fun u => ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3)
  let q4 : ℝ → ℝ := fun u => ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4)
  have hq1 : ∀ u : ℝ, HasDerivAt q0 (q1 u) u := fun u => hpow_d m u (by linarith)
  have hq2 : ∀ u : ℝ, HasDerivAt q1 (q2 u) u := fun u => by
    refine ((hpow_d (m - 1) u (Nat.le_sub_of_add_le (by linarith))).const_mul (m : ℝ)).congr_deriv ?_
    dsimp only [q2]; rw [Nat.sub_sub]; push_cast; ring
  have hq3 : ∀ u : ℝ, HasDerivAt q2 (q3 u) u := fun u => by
    refine ((hpow_d (m - 2) u (Nat.le_sub_of_add_le (by linarith))).const_mul ((m * (m - 1) : ℕ) : ℝ)).congr_deriv ?_
    dsimp only [q3]; rw [Nat.sub_sub]; push_cast; ring
  have hq4 : ∀ u : ℝ, HasDerivAt q3 (q4 u) u := fun u => by
    refine ((hpow_d (m - 3) u (Nat.le_sub_of_add_le (by linarith))).const_mul ((m * (m - 1) * (m - 2) : ℕ) : ℝ)).congr_deriv ?_
    dsimp only [q4]; rw [Nat.sub_sub]; push_cast; ring
  let g0 : ℝ → ℝ := fun u => q0 u * f0 u
  let g1 : ℝ → ℝ := fun u => q1 u * f0 u + q0 u * f1 u
  let g2 : ℝ → ℝ := fun u => q2 u * f0 u + 2 * q1 u * f1 u + q0 u * f2 u
  let g3 : ℝ → ℝ := fun u => q3 u * f0 u + 3 * q2 u * f1 u + 3 * q1 u * f2 u + q0 u * f3 u
  let g4 : ℝ → ℝ := fun u => q4 u * f0 u + 4 * q3 u * f1 u + 6 * q2 u * f2 u + 4 * q1 u * f3 u + q0 u * f4 u
  have hdg1 : ∀ u ∈ Set.Icc A B, HasDerivAt g0 (g1 u) u := fun u hu => (hq1 u).mul (hd1 u hu)
  have hdg2 : ∀ u ∈ Set.Icc A B, HasDerivAt g1 (g2 u) u := fun u hu =>
    (((hq2 u).mul (hd1 u hu)).add ((hq1 u).mul (hd2 u hu))).congr_deriv (by dsimp only [g2]; ring)
  have hdg3 : ∀ u ∈ Set.Icc A B, HasDerivAt g2 (g3 u) u := fun u hu =>
    ((((hq3 u).mul (hd1 u hu)).add (((hq2 u).const_mul 2).mul (hd2 u hu))).add
      ((hq1 u).mul (hd3 u hu))).congr_deriv (by dsimp only [g3]; ring)
  have hdg4 : ∀ u ∈ Set.Icc A B, HasDerivAt g3 (g4 u) u := fun u hu =>
    (((((hq4 u).mul (hd1 u hu)).add (((hq3 u).const_mul 3).mul (hd2 u hu))).add
      (((hq2 u).const_mul 3).mul (hd3 u hu))).add ((hq1 u).mul (hd4 u hu))).congr_deriv (by dsimp only [g4]; ring)
  have hrew : (fun u => (u / c) ^ m * f0 u) = (fun u => (1 / c ^ m) * g0 u) := by
    ext u; dsimp only [g0, q0]; rw [div_pow]; ring
  rw [hrew]
  refine composite_simpsonAB_error_bound (f1 := fun u => (1 / c ^ m) * g1 u)
    (f2 := fun u => (1 / c ^ m) * g2 u) (f3 := fun u => (1 / c ^ m) * g3 u)
    (f4 := fun u => (1 / c ^ m) * g4 u) hAB hN
    (fun u hu => (hdg1 u hu).const_mul _) (fun u hu => (hdg2 u hu).const_mul _)
    (fun u hu => (hdg3 u hu).const_mul _) (fun u hu => (hdg4 u hu).const_mul _) fun u hu => ?_
  have hu0 : 0 ≤ u := hA.trans hu.1
  rw [abs_mul, abs_of_pos (div_pos one_pos hc_m), one_div_mul_eq_div, div_le_iff₀ hc_m]
  have htri : |g4 u| ≤ q4 u * |f0 u| + 4 * q3 u * |f1 u| + 6 * q2 u * |f2 u| + 4 * q1 u * |f3 u| + q0 u * |f4 u| := by
    dsimp only [g4]
    have hq_nn : 0 ≤ q0 u ∧ 0 ≤ q1 u ∧ 0 ≤ q2 u ∧ 0 ≤ q3 u ∧ 0 ≤ q4 u := by
      dsimp only [q0, q1, q2, q3, q4]; exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg hq_nn.2.2.2.2]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hq_nn.2.2.2.1]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hq_nn.2.2.1]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hq_nn.2.1]
    · rw [abs_mul, abs_of_nonneg hq_nn.1]
  have hbd := hbd4 u hu; dsimp only [m, q0, q1, q2, q3, q4] at htri hbd ⊢
  linarith

/-- **Universal `k = 1` Simpson Error for `(u/c)^2 * f0 u` on `[A, B]`** (3-term Leibniz). -/
theorem scaled_uPow_simpsonAB_error_k1 {f0 f1 f2 f3 f4 : ℝ → ℝ} {c A B M4 : ℝ} {N : ℕ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAB : A ≤ B) (hN : 1 ≤ N)
    (hd1 : ∀ u ∈ Set.Icc A B, HasDerivAt f0 (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc A B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc A B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc A B, HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc A B, 12 * |f2 u| + 8 * u * |f3 u| + u ^ 2 * |f4 u| ≤ c ^ 2 * M4) :
    |(∫ u in A..B, (u / c) ^ 2 * f0 u) -
      compositeSimpsonAB (fun u => (u / c) ^ 2 * f0 u) A B N| ≤
      M4 * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  let g0 : ℝ → ℝ := fun u => u ^ 2 * f0 u
  let g1 : ℝ → ℝ := fun u => 2 * u * f0 u + u ^ 2 * f1 u
  let g2 : ℝ → ℝ := fun u => 2 * f0 u + 4 * u * f1 u + u ^ 2 * f2 u
  let g3 : ℝ → ℝ := fun u => 6 * f1 u + 6 * u * f2 u + u ^ 2 * f3 u
  let g4 : ℝ → ℝ := fun u => 12 * f2 u + 8 * u * f3 u + u ^ 2 * f4 u
  have hrew : (fun u => (u / c) ^ 2 * f0 u) = (fun u => (1 / c ^ 2) * g0 u) := by
    ext u; dsimp only [g0]; rw [div_pow]; ring
  rw [hrew]
  refine composite_simpsonAB_error_bound (f1 := fun u => (1 / c ^ 2) * g1 u)
    (f2 := fun u => (1 / c ^ 2) * g2 u) (f3 := fun u => (1 / c ^ 2) * g3 u)
    (f4 := fun u => (1 / c ^ 2) * g4 u) hAB hN
    (fun u hu => (((hasDerivAt_pow 2 u).mul (hd1 u hu)).congr_deriv (by dsimp only [g1]; ring)).const_mul _)
    (fun u hu => ((((hasDerivAt_id u).const_mul 2).mul (hd1 u hu)).add
      ((hasDerivAt_pow 2 u).mul (hd2 u hu))).congr_deriv (by dsimp only [g2]; simp only [id_eq]; ring) |>.const_mul _)
    (fun u hu => (((((hd1 u hu).const_mul 2).add (((hasDerivAt_id u).const_mul 4).mul (hd2 u hu))).add
      ((hasDerivAt_pow 2 u).mul (hd3 u hu)))).congr_deriv (by dsimp only [g3]; simp only [id_eq]; ring) |>.const_mul _)
    (fun u hu => (((((hd2 u hu).const_mul 6).add (((hasDerivAt_id u).const_mul 6).mul (hd3 u hu))).add
      ((hasDerivAt_pow 2 u).mul (hd4 u hu)))).congr_deriv (by dsimp only [g4]; simp only [id_eq]; ring) |>.const_mul _)
    fun u hu => ?_
  have hu0 : 0 ≤ u := hA.trans hu.1
  rw [abs_mul, abs_of_pos (div_pos one_pos hc2), one_div_mul_eq_div, div_le_iff₀ hc2]
  have htri : |g4 u| ≤ 12 * |f2 u| + 8 * u * |f3 u| + u ^ 2 * |f4 u| := by
    dsimp only [g4]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hu0]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  linarith [hbd4 u hu]

/-- **Universal 3-Way Integral Split `(0, ∞) = [0, A] ∪ [A, B] ∪ (B, ∞)` and Left/Right Tail Bounds
    for `(u / c)^{2k} * chi4Phi u`:**
    Applies to ANY `k : ℕ`, `c > 0`, `0 ≤ A < B`! -/
theorem chi4_scaled_window_tails {c A B xB e15B rate : ℝ} {k : ℕ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAB : A < B)
    (hxB : xB ≤ (Real.pi / 4) * Real.exp (2 * B))
    (he15B : Real.exp ((3 / 2 : ℝ) * B) ≤ e15B)
    (hrate_pos : 0 < rate)
    (hrate_le : rate ≤ 2 * xB - 3 / 2 - ((2 * k : ℕ) : ℝ) / B) :
    let f : ℝ → ℝ := fun u => (u / c) ^ (2 * k) * chi4Phi u
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..A, f u) + (∫ u in A..B, f u) + ∫ u in Set.Ioi B, f u ∧
    0 ≤ (∫ u in (0 : ℝ)..A, f u) ∧
    (∫ u in (0 : ℝ)..A, f u) ≤ (21 / 10 : ℝ) * c * (A / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ∧
    0 ≤ (∫ u in Set.Ioi B, f u) ∧
    (∫ u in Set.Ioi B, f u) ≤ 8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB) / rate := by
  dsimp only
  let f : ℝ → ℝ := fun u => (u / c) ^ (2 * k) * chi4Phi u
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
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
        ≤ 4 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) * 2 := mul_le_mul_of_nonneg_left h1R (by positivity)
      _ = 8 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) := by ring
  have hdb := chi4_deriv4_exp_envelope
  have hphi_cont : Continuous chi4Phi := continuous_iff_continuousAt.mpr fun u => (hdb.1 u).continuousAt
  have hf_cont : Continuous f := ((continuous_id.div_const c).pow (2 * k)).mul hphi_cont
  have hint_f : IntegrableOn f (Set.Ioi 0) := by
    obtain ⟨K, _, hKbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 4) (5 / 2 : ℝ)
    have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    refine (hint_e.const_mul (8 * (Nat.factorial (2 * k) : ℝ) * K / c ^ (2 * k))).mono'
      (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (div_nonneg hu0 hc.le) _) (hphi_pos u hu0))]
    have hpow : u ^ (2 * k) ≤ (Nat.factorial (2 * k) : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))).mp (Real.pow_div_factorial_le_exp u hu0 (2 * k))).trans_eq (mul_comm _ _)
    have hexp_c : Real.exp u * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u) =
        Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
      unfold charXVar; simp only [Nat.cast_ofNat]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [div_pow]
    calc u ^ (2 * k) / c ^ (2 * k) * chi4Phi u
        ≤ ((Nat.factorial (2 * k) : ℝ) * Real.exp u / c ^ (2 * k)) * (8 * Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-charXVar 4 u)) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow (pow_nonneg hc.le _)) (hphi_ub_all u hu0) (hphi_pos u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
          linear_combination 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * hexp_c
      _ ≤ 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * (K * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hKbd u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) * K / c ^ (2 * k) * Real.exp (-u) := by ring
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..A, f u) + (∫ u in A..B, f u) + ∫ u in Set.Ioi B, f u := by
    rw [integral_Ioi_split_at (hA.trans hAB.le) hint_f,
      ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 A) (hf_cont.intervalIntegrable A B)]
  have hL_nn : 0 ≤ ∫ u in (0 : ℝ)..A, f u :=
    intervalIntegral.integral_nonneg hA fun u hu => mul_nonneg (pow_nonneg (div_nonneg hu.1 hc.le) _) (hphi_pos u hu.1)
  have hL_ub : (∫ u in (0 : ℝ)..A, f u) ≤ (21 / 10 : ℝ) * c * (A / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    have hphi_le21 : ∀ u : ℝ, 0 ≤ u → chi4Phi u ≤ 21 / 10 := fun u hu => by
      have he1 := hdb.2.2.2.2.1 u hu
      have h1 : Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ 51 / 100 := by
        have hx : (Real.pi / 4) * Real.exp (2 * u) ≥ (3 / 2 : ℝ) * u + 7 / 10 := by
          have h1e : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
          nlinarith [Real.pi_gt_d4]
        have hle : Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ Real.exp (-(7 / 10 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h7 : (100 / 51 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 6
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs; linarith
        exact hle.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h7).trans (by norm_num))
      have h2 : Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ 3 / 100 := by
        have hge : (39 / 10 : ℝ) ≤ 5 * (Real.pi / 4) * Real.exp (2 * u) := by
          nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
        have hle : Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ Real.exp (-(39 / 10 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h39 : (100 / 3 : ℝ) ≤ Real.exp (39 / 10 : ℝ) := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 10) 10
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs; linarith
        exact hle.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h39).trans (by norm_num))
      have := (abs_le.mp he1).2; linarith
    have hint_p : IntervalIntegrable (fun u : ℝ => (21 / 10 : ℝ) * (u / c) ^ (2 * k)) volume 0 A :=
      (((continuous_id.div_const c).pow (2 * k)).const_mul (21 / 10 : ℝ)).intervalIntegrable 0 A
    have hmono := intervalIntegral.integral_mono_on hA (hf_cont.intervalIntegrable 0 A) hint_p fun u hu => by
      dsimp only [f]; rw [mul_comm (21 / 10 : ℝ)]; exact mul_le_mul_of_nonneg_left (hphi_le21 u hu.1) (pow_nonneg (div_nonneg hu.1 hc.le) _)
    refine hmono.trans_eq ?_
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) A,
        HasDerivAt (fun t : ℝ => (21 / 10 : ℝ) * c * (t / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          ((21 / 10 : ℝ) * (u / c) ^ (2 * k)) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) u := by simpa using (hasDerivAt_id u).div_const c
      have h2 := ((h1.pow (2 * k + 1)).const_mul ((21 / 10 : ℝ) * c)).div_const ((2 * k + 1 : ℕ) : ℝ)
      refine h2.congr_deriv ?_
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc.ne', hne]; push_cast; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_p
    rw [hftc]; simp [zero_div, zero_pow (Nat.succ_ne_zero _)]
  have hB_pos : 0 < B := lt_of_le_of_lt hA hAB
  have hR_nn : 0 ≤ ∫ u in Set.Ioi B, f u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (div_nonneg (by linarith [Set.mem_Ioi.mp hu]) hc.le) _) (hphi_pos u (by linarith [Set.mem_Ioi.mp hu]))
  have hR_ub : (∫ u in Set.Ioi B, f u) ≤ 8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB) / rate := by
    have hdom_tail : ∀ u ∈ Set.Ioi B,
        f u ≤ (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (-rate * (u - B)) := fun u hu => by
      have hu_ge : B ≤ u := (Set.mem_Ioi.mp hu).le
      set t := u - B
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have hu_eq : u = B + t := by dsimp only [t]; ring
      have hu_le : u ≤ B * Real.exp (t / B) := by
        have h := Real.add_one_le_exp (t / B)
        have hmul := mul_le_mul_of_nonneg_left h hB_pos.le
        rw [mul_add, mul_one, mul_div_cancel₀ _ hB_pos.ne'] at hmul; linarith
      have hpow_le : (u / c) ^ (2 * k) ≤ (B / c) ^ (2 * k) * Real.exp (((2 * k : ℕ) : ℝ) / B * t) := by
        have h1 : u / c ≤ (B / c) * Real.exp (t / B) := by
          rw [div_le_iff₀ hc, mul_comm (B / c), mul_div_assoc', div_mul_cancel₀ _ hc.ne']; linarith
        have h2 := pow_le_pow_left₀ (div_nonneg (by linarith) hc.le) h1 (2 * k)
        rw [mul_pow, ← Real.exp_natCast_mul] at h2
        refine h2.trans_eq (congrArg ((B / c) ^ (2 * k) * Real.exp ·) ?_); ring
      have he32 : Real.exp ((3 / 2 : ℝ) * u) ≤ e15B * Real.exp ((3 / 2 : ℝ) * t) := by
        rw [hu_eq, mul_add, Real.exp_add]; exact mul_le_mul_of_nonneg_right he15B (Real.exp_pos _).le
      have he15B_nn : 0 ≤ e15B := (Real.exp_pos _).le.trans he15B
      have hx_ge : xB + 2 * xB * t ≤ charXVar 4 u := by
        unfold charXVar; simp only [Nat.cast_ofNat]; rw [hu_eq, mul_add, Real.exp_add]
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : Real.pi / 4 * (Real.exp (2 * B) * Real.exp (2 * t)) = (Real.pi / 4 * Real.exp (2 * B)) * Real.exp (2 * t) := by ring
        have hm1 := mul_le_mul_of_nonneg_right hxB (by linarith : 0 ≤ 1 + 2 * t)
        have hm2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 4 * Real.exp (2 * B))
        rw [h2]; linarith
      have hex_le : Real.exp (-charXVar 4 u) ≤ Real.exp (-xB) * Real.exp (-(2 * xB) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [f]
      calc (u / c) ^ (2 * k) * chi4Phi u
          ≤ ((B / c) ^ (2 * k) * Real.exp (((2 * k : ℕ) : ℝ) / B * t)) *
              (8 * (e15B * Real.exp ((3 / 2 : ℝ) * t)) * (Real.exp (-xB) * Real.exp (-(2 * xB) * t))) :=
            mul_le_mul hpow_le ((hphi_ub_all u (by linarith)).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left he32 (by norm_num)) hex_le (Real.exp_pos _).le (by positivity)))
              (hphi_pos u (by linarith)) (by positivity)
        _ = (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) *
              Real.exp ((((2 * k : ℕ) : ℝ) / B + 3 / 2 - 2 * xB) * t) := by
            have hec : Real.exp (((2 * k : ℕ) : ℝ) / B * t) * Real.exp ((3 / 2 : ℝ) * t) * Real.exp (-(2 * xB) * t) =
                Real.exp ((((2 * k : ℕ) : ℝ) / B + 3 / 2 - 2 * xB) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linear_combination (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * hec
        _ ≤ (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (-rate * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hB_pos.le hc.le) _))
                he15B_nn) (Real.exp_pos _).le)
    have hint_dom : IntegrableOn (fun u : ℝ => (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (-rate * (u - B))) (Set.Ioi B) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := -rate) (by linarith) B).const_mul
        ((8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (rate * B))
      exact IntegrableOn.congr_fun h1 (fun u _ => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have heval : (∫ u in Set.Ioi B, (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (-rate * (u - B))) =
        (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) / rate := by
      have hcongr : Set.EqOn (fun u : ℝ => (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (-rate * (u - B)))
          (fun u : ℝ => ((8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * Real.exp (rate * B)) * Real.exp (-rate * u)) (Set.Ioi B) :=
        fun u _ => by dsimp only; symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_exp_mul_Ioi (by linarith) B]
      have hcan : Real.exp (rate * B) * Real.exp (-rate * B) = 1 := by rw [← Real.exp_add]; simp
      have h1 : (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB) * Real.exp (rate * B)) * (-Real.exp (-rate * B) / -rate) =
          (8 * (B / c) ^ (2 * k) * e15B * Real.exp (-xB)) * (Real.exp (rate * B) * Real.exp (-rate * B)) / rate := by ring
      rw [h1, hcan, mul_one]
    exact (setIntegral_mono_on (hint_f.mono_set (Set.Ioi_subset_Ioi (hA.trans hAB.le))) hint_dom measurableSet_Ioi hdom_tail).trans_eq heval
  exact ⟨hint_f, hsplit, hL_nn, hL_ub, hR_nn, hR_ub⟩

/-- **Exact `P = 10^{36}` Inner Series Split for `χ_{-4}`:** `n = 1, 3, 5, 7, 9` exact + `n ≥ 11` tail `≤ 1 / P36` for ALL `u ≥ 0`. -/
theorem chi4_inner_series_split36 {u : ℝ} (hu : 0 ≤ u) :
    ∃ r : ℝ, |r| ≤ 1 / (P36 : ℝ) ∧
      chi4Phi u = 4 * Real.exp ((3 / 2 : ℝ) * u) *
        (Real.exp (-charXVar 4 u) - 3 * Real.exp (-(9 * charXVar 4 u)) +
          5 * Real.exp (-(25 * charXVar 4 u)) - 7 * Real.exp (-(49 * charXVar 4 u)) +
          9 * Real.exp (-(81 * charXVar 4 u)) + r) := by
  have hlift : IsRealCharLift 4 char4C chi4Z := certified_all_nine_heegner_discriminants.2.1.2.2.2.1
  have hS := (chi4WSeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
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
    rw [chi4Phi_eq_chi4WSeries]; unfold chi4WSeries; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold charXVar; simp only [Nat.cast_ofNat]
    have hexp : Real.pi / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / 4 * Real.exp (2 * u)) := by ring
    rw [hexp]; ring
  rw [← hS_in.sum_add_tsum_nat_add 10] at hphi_eq
  set r := ∑' m : ℕ, (chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ) * ((m + 10 + 1 : ℕ) : ℝ) *
    Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
  refine ⟨r, ?_, ?_⟩
  · have hχ_abs : ∀ m : ℤ, |(chi4Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
    have hx_ge : (785 / 1000 : ℝ) ≤ charXVar 4 u := by
      unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    have hq : Summable (fun m : ℕ => (5 * (1000 / 2718 : ℝ) ^ 87) * (1 / 10000 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖(chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ) * ((m + 10 + 1 : ℕ) : ℝ) *
        Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))‖ ≤
        (5 * (1000 / 2718 : ℝ) ^ 87) * (1 / 10000 : ℝ) ^ m := fun m => by
      set k := m + 11
      set z := (k : ℝ) ^ 2 * charXVar 4 u
      have hk11 : (11 : ℝ) ≤ (k : ℝ) := by dsimp only [k]; exact_mod_cast (by linarith : 11 ≤ m + 11)
      have hz0 : 0 ≤ z := by dsimp only [z]; positivity
      have hk_le_z : (k : ℝ) ≤ z := by dsimp only [z]; nlinarith
      have hsplit : Real.exp (-z) = Real.exp (-(1 / 12 * z)) * Real.exp (-(11 / 12 * z)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpk : z * Real.exp (-(1 / 12 * z)) ≤ 5 := by
        have h := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 12) hz0
        norm_num at h; linarith
      have htail_e : Real.exp (-(11 / 12 * z)) ≤ (1000 / 2718 : ℝ) ^ 87 * (1 / 10000 : ℝ) ^ m := by
        have hsq : 121 + 22 * (m : ℝ) ≤ (k : ℝ) ^ 2 := by dsimp only [k]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hz_lb : 87 + 15 * (m : ℝ) ≤ 11 / 12 * z := by dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-(11 / 12 * z)) ≤ Real.exp (-87) * (Real.exp (-15)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have ha : Real.exp (-87) ≤ (1000 / 2718 : ℝ) ^ 87 := exp_neg_le_pow 87 le_rfl
        have hb : Real.exp (-15) ≤ 1 / 10000 := by
          refine (exp_neg_le_pow 15 le_rfl).trans ?_
          have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000 := by norm_num
          rw [show (15 : ℕ) = 5 * 3 from rfl, pow_mul]
          exact (pow_le_pow_left₀ (by positivity) h5 3).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 10 + 1)), abs_of_pos (Real.exp_pos _)]
      have hχ := hχ_abs ((m + 10 + 1 : ℕ) : ℤ)
      calc |(chi4Z ((m + 10 + 1 : ℕ) : ℤ) : ℝ)| * ((m + 10 + 1 : ℕ) : ℝ) * Real.exp (-(((m + 10 + 1 : ℕ) : ℝ) ^ 2 * charXVar 4 u))
          ≤ 1 * (k : ℝ) * Real.exp (-z) := by
            dsimp only [k, z]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ (Nat.cast_nonneg _)) (Real.exp_pos _).le
        _ ≤ (z * Real.exp (-(1 / 12 * z))) * Real.exp (-(11 / 12 * z)) := by rw [one_mul, hsplit, mul_assoc]; gcongr
        _ ≤ 5 * ((1000 / 2718 : ℝ) ^ 87 * (1 / 10000 : ℝ) ^ m) := mul_le_mul hpk htail_e (Real.exp_pos _).le (by norm_num)
        _ = (5 * (1000 / 2718 : ℝ) ^ 87) * (1 / 10000 : ℝ) ^ m := by ring
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h5 : (1000 / 2718 : ℝ) ^ 5 ≤ 68 / 10000 := by norm_num
    have h25 : (68 / 10000 : ℝ) ^ 5 ≤ 15 / 10 ^ 12 := by norm_num
    have h87 : (1000 / 2718 : ℝ) ^ 87 ≤ (15 / 10 ^ 12 : ℝ) ^ 3 * (68 / 10000 : ℝ) ^ 2 * (14 / 100 : ℝ) := by
      rw [show (87 : ℕ) = 5 * (5 * 3 + 2) + 2 from rfl, pow_add, pow_mul]
      have h1 : ((1000 / 2718 : ℝ) ^ 5) ^ (5 * 3 + 2) ≤ (68 / 10000 : ℝ) ^ (5 * 3 + 2) :=
        pow_le_pow_left₀ (by positivity) h5 _
      have h2 : (68 / 10000 : ℝ) ^ (5 * 3 + 2) ≤ (15 / 10 ^ 12 : ℝ) ^ 3 * (68 / 10000 : ℝ) ^ 2 := by
        rw [pow_add, pow_mul]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h25 3) (by positivity)
      have h3 : (1000 / 2718 : ℝ) ^ 2 ≤ 14 / 100 := by norm_num
      exact mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
    unfold P36; nlinarith
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show chi4Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((1 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((2 + 1 : ℕ) : ℤ) = -1 from rfl, show chi4Z ((3 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((4 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((5 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((6 + 1 : ℕ) : ℤ) = -1 from rfl, show chi4Z ((7 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi4Z ((8 + 1 : ℕ) : ℤ) = 1 from rfl, show chi4Z ((9 + 1 : ℕ) : ℤ) = 0 from rfl]
    push_cast; ring_nf

end

#print axioms chi4_deriv4_exp_envelope
#print axioms pow_mul_exp_double_exp_tangent_bound
#print axioms scaled_uPow_simpsonAB_error_ge2
#print axioms scaled_uPow_simpsonAB_error_k1
#print axioms chi4_scaled_window_tails
#print axioms chi4_inner_series_split36

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
