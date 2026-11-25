module

public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine
public import RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
public import RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope

@[expose] public section

-- ============================================================================
-- SECTION 1: 100%-EXPONENT `C^4` DERIVATIVE ENVELOPE FOR `chi12Phi` ON `[0, ∞)`
-- ============================================================================

noncomputable def chi12WSeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, 4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
    P (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

noncomputable def chi12WP1 (x : ℝ) : ℝ := 1 / 2 - 2 * x
noncomputable def chi12WP2 (x : ℝ) : ℝ := 1 / 4 - 6 * x + 4 * x ^ 2
noncomputable def chi12WP3 (x : ℝ) : ℝ := 1 / 8 - 31 / 2 * x + 30 * x ^ 2 - 8 * x ^ 3
noncomputable def chi12WP4 (x : ℝ) : ℝ := 1 / 16 - 39 * x + 166 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4

private theorem chi12WSeries_summable_and_ball {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) (u₀ : ℝ) :
    (∀ u : ℝ, Summable (fun n : ℕ =>
      4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
        P (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))) ∧
    ∃ (c₀ M : ℝ), 0 < c₀ ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (u : ℝ), u ∈ Metric.ball u₀ 1 →
        ‖4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
          P (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            M * Real.exp (-c₀ * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := certified_noSiegelZero_d12.2.2.2.1
  have hχ_abs : ∀ m : ℤ, |(chi12Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have hpt : ∀ (n : ℕ) (u : ℝ),
      ‖4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
        P (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (4 * Real.exp ((1 / 2 : ℝ) * u) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
          Real.exp (-(Real.pi / 24 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n u
    set x := Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hx1 : (1 + x ^ d) * Real.exp (-(x / 2)) ≤ 1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
      rw [add_mul, one_mul]
      have h0 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [h0, pow_mul_exp_neg_half_fact d hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 4 * |(chi12Z ((n + 1 : ℕ) : ℤ) : ℝ)| * Real.exp ((1 / 2 : ℝ) * u) * |P x| * Real.exp (-x)
        ≤ 4 * 1 * Real.exp ((1 / 2 : ℝ) * u) * (C * (1 + x ^ d)) * Real.exp (-x) := by
          gcongr; exact hχ_abs _; exact hP x hx
      _ = 4 * Real.exp ((1 / 2 : ℝ) * u) * C * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ 4 * Real.exp ((1 / 2 : ℝ) * u) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)) * Real.exp (-(x / 2)) := by gcongr
      _ = (4 * Real.exp ((1 / 2 : ℝ) * u) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi / 24 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [x]; congr 2; ring
  constructor
  · intro u
    exact Summable.of_norm_bounded
      ((summable_exp_neg_sq (c := Real.pi / 24 * Real.exp (2 * u)) (by positivity)).mul_left _) (fun n => hpt n u)
  · refine ⟨Real.pi / 24 * Real.exp (2 * (u₀ - 1)),
      4 * Real.exp ((1 / 2 : ℝ) * (u₀ + 1)) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)), by positivity, by positivity, fun n u hu => ?_⟩
    have hdist : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : u₀ - 1 ≤ u := by linarith [(abs_lt.mp hdist).1]
    have hu_hi : u ≤ u₀ + 1 := by linarith [(abs_lt.mp hdist).2]
    refine (hpt n u).trans ?_
    have he1 : Real.exp ((1 / 2 : ℝ) * u) ≤ Real.exp ((1 / 2 : ℝ) * (u₀ + 1)) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (u₀ - 1)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (-(Real.pi / 24 * Real.exp (2 * u)) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi / 24 * Real.exp (2 * (u₀ - 1))) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      have hpe : Real.pi / 24 * Real.exp (2 * (u₀ - 1)) ≤ Real.pi / 24 * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_left he2 (by positivity)
      nlinarith
    gcongr

private theorem hasDerivAt_chi12WSeries {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (chi12WSeries P)
      (chi12WSeries (fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (chi12WSeries_summable_and_ball hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, _, hbd⟩ := (chi12WSeries_summable_and_ball hC₂ hQ_bd u₀).2
  have hterm : ∀ (n : ℕ) (u : ℝ),
      HasDerivAt
        (fun t : ℝ => 4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * t) *
          P (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) *
          Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))))
        (4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
          Q (Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) u := fun n u => by
    set a : ℝ := Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2
    set c : ℝ := 4 * (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ)
    have hx : HasDerivAt (fun t => a * Real.exp (2 * t)) (2 * (a * Real.exp (2 * u))) u :=
      (((hasDerivAt_id u).const_mul 2).exp.const_mul a).congr_deriv (by simp only [id_eq]; ring)
    have he1 : HasDerivAt (fun t => c * Real.exp ((1 / 2 : ℝ) * t)) (c * ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) * u))) u :=
      (((hasDerivAt_id u).const_mul (1 / 2 : ℝ)).exp.const_mul c).congr_deriv (by simp only [id_eq]; ring)
    have hPx : HasDerivAt (fun t => P (a * Real.exp (2 * t)))
        (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u := (hP_deriv _).comp u hx
    have hex : HasDerivAt (fun t => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u := hx.neg.exp
    refine ((he1.mul hPx).mul hex).congr_deriv ?_
    dsimp only [Q, a, c, Pi.mul_apply]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq hc₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun n u _ => hterm n u) hbd (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

private theorem chi12Phi_eq_chi12WSeries (u : ℝ) : chi12Phi u = chi12WSeries (fun _ => 1) u := by
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := certified_noSiegelZero_d12.2.2.2.1
  change charPolyaKernel 12 chi12Z .even0 u = _
  rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi12Z 1 = 1 from rfl) .even0 u]
  have hS := (chi12WSeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    zero_le_one (fun _ _ => by norm_num) u).1 u
  unfold chi12WSeries; rw [hS.tsum_eq_zero_add]
  have h0 : 4 * (chi12Z ((0 + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) * 1 *
      Real.exp (-(Real.pi / 12 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) = charT0 12 .even0 u := by
    rw [show chi12Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; unfold charT0 charAlpha charXVar; push_cast; ring_nf
  rw [h0, mul_add, mul_one, add_right_inj]
  unfold charRSeries; rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold charT0 charAlpha charRTerm charWeight charAShift charXVar; simp only [polyaEPoly]
  have hexp : Real.exp (-(Real.pi / (12 : ℝ) * Real.exp (2 * u))) *
      Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi / (12 : ℝ) * Real.exp (2 * u)))) =
      Real.exp (-(Real.pi / 12 * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [show k + 1 + 1 = k + 2 from rfl]; simp only [Nat.cast_ofNat]
  linear_combination 4 * (chi12Z ((k + 2 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) * hexp

/-- **100%-Exponent Bound on `chi12WSeries P u`:** keeps full `e^{-x(u)}` on `k = 1` and pulls
    `e^{-12 x(u)} = e^{-π e^{2u}}` cleanly out of the entire `k ≥ 5` tail! -/
private theorem abs_chi12WSeries_exp_split {P : ℝ → ℝ} {A_tail : ℝ} (hAt : 0 ≤ A_tail)
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP_poly : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d))
    (hbd_tail : ∀ z : ℝ, 0 ≤ z → z * |P z| * Real.exp (-(1 / 4 * z)) ≤ A_tail)
    {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi / 12 * Real.exp (2 * u)
    |chi12WSeries P u| ≤ 4 * Real.exp ((1 / 2 : ℝ) * u) * |P x| * Real.exp (-x) +
      (15 / 100 : ℝ) * A_tail * Real.exp (-(Real.pi * Real.exp (2 * u))) := by
  dsimp only
  set x := Real.pi / 12 * Real.exp (2 * u)
  have h12x : 12 * x = Real.pi * Real.exp (2 * u) := by dsimp only [x]; ring
  rw [← h12x]
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := certified_noSiegelZero_d12.2.2.2.1
  have hS := (chi12WSeries_summable_and_ball hC hP_poly u).1 u
  have hχ_abs : ∀ m : ℤ, |(chi12Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have h48pi : 48 / Real.pi ≤ 153 / 10 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have he12 : Real.exp ((1 / 2 : ℝ) * u) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have hx0_ge : (2617 / 10000 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  unfold chi12WSeries
  rw [← hS.sum_add_tsum_nat_add 6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hz1 : chi12Z ((1 + 1 : ℕ) : ℤ) = 0 := rfl
  have hz2 : chi12Z ((2 + 1 : ℕ) : ℤ) = 0 := rfl
  have hz3 : chi12Z ((3 + 1 : ℕ) : ℤ) = 0 := rfl
  have hz5 : chi12Z ((5 + 1 : ℕ) : ℤ) = 0 := rfl
  simp only [hz1, hz2, hz3, hz5, Int.cast_zero, mul_zero, zero_mul, add_zero]
  have ht0 : |4 * (chi12Z ((0 + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
      P (Real.pi / 12 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 12 * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| =
      4 * Real.exp ((1 / 2 : ℝ) * u) * |P x| * Real.exp (-x) := by
    rw [show chi12Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl]; push_cast; simp only [mul_one, one_pow]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hterm_k : ∀ k : ℕ, 5 ≤ k →
      |4 * (chi12Z (k : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
        P (Real.pi / 12 * (k : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 12 * (k : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (153 / 10 : ℝ) * A_tail * Real.exp (-(12 * x)) *
        ((1 / (k : ℝ) ^ 2) * Real.exp (-((27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ)))) := fun k hk5 => by
    set xk := Real.pi / 12 * (k : ℝ) ^ 2 * Real.exp (2 * u)
    have hxk_eq : xk = (k : ℝ) ^ 2 * x := by dsimp only [xk, x]; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hxk_nn : 0 ≤ xk := by dsimp only [xk]; positivity
    have h4e : 4 * Real.exp ((1 / 2 : ℝ) * u) ≤ (153 / 10 : ℝ) * (1 / (k : ℝ) ^ 2) * xk := by
      have h1 : 4 * Real.exp (2 * u) = (48 / Real.pi) * (1 / (k : ℝ) ^ 2) * xk := by
        dsimp only [xk]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
      have h2 : 4 * Real.exp ((1 / 2 : ℝ) * u) ≤ 4 * Real.exp (2 * u) := by linarith
      have h3 : (48 / Real.pi) * (1 / (k : ℝ) ^ 2) * xk ≤ (153 / 10 : ℝ) * (1 / (k : ℝ) ^ 2) * xk := by
        nlinarith [h48pi, show (0 : ℝ) ≤ (1 / (k : ℝ) ^ 2) * xk by positivity]
      linarith
    have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hsplit_e : Real.exp (-xk) ≤ Real.exp (-(12 * x)) * Real.exp (-(1 / 4 * xk)) *
        Real.exp (-((27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk25 : (25 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h1225 : 12 * x ≤ (12 / 25 : ℝ) * (k : ℝ) ^ 2 * x := by nlinarith
      have h27 : (27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ) ≤ (27 / 100 : ℝ) * (k : ℝ) ^ 2 * x := by nlinarith [hk25]
      rw [hxk_eq]; linarith
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hχ_k : 4 * |(chi12Z (k : ℤ) : ℝ)| * Real.exp ((1 / 2 : ℝ) * u) ≤ 4 * Real.exp ((1 / 2 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right (by linarith [hχ_abs (k : ℤ)]) (Real.exp_pos _).le
    calc 4 * |(chi12Z (k : ℤ) : ℝ)| * Real.exp ((1 / 2 : ℝ) * u) * |P xk| * Real.exp (-xk)
        ≤ (4 * Real.exp ((1 / 2 : ℝ) * u)) * |P xk| * Real.exp (-xk) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ_k (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ ((153 / 10 : ℝ) * (1 / (k : ℝ) ^ 2) * xk) * |P xk| *
            (Real.exp (-(12 * x)) * Real.exp (-(1 / 4 * xk)) * Real.exp (-((27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4e (abs_nonneg _)) hsplit_e (Real.exp_pos _).le (by positivity)
      _ = (153 / 10 : ℝ) * (xk * |P xk| * Real.exp (-(1 / 4 * xk))) * Real.exp (-(12 * x)) *
            ((1 / (k : ℝ) ^ 2) * Real.exp (-((27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ)))) := by ring
      _ ≤ (153 / 10 : ℝ) * A_tail * Real.exp (-(12 * x)) *
            ((1 / (k : ℝ) ^ 2) * Real.exp (-((27 / 100 : ℝ) * (k : ℝ) ^ 2 * (2617 / 10000 : ℝ)))) := by
          gcongr; exact hbd_tail xk hxk_nn
  have ht4 : |4 * (chi12Z ((4 + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
      P (Real.pi / 12 * ((4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 12 * ((4 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (153 / 10 : ℝ) * (72 / 10000 : ℝ) * A_tail * Real.exp (-(12 * x)) := by
    have h := hterm_k 5 le_rfl
    have he5 : Real.exp (-((27 / 100 : ℝ) * (5 : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤ 18 / 100 := by
      have h1 : Real.exp (-((27 / 100 : ℝ) * (5 : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤ Real.exp (-(176 / 100 : ℝ)) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 : (100 / 18 : ℝ) ≤ Real.exp (176 / 100 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 176 / 100) 8
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs; linarith
      exact h1.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num))
    have h125 : (1 / (5 : ℝ) ^ 2) * Real.exp (-((27 / 100 : ℝ) * (5 : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤ 72 / 10000 := by linarith
    push_cast at h ⊢
    refine h.trans ((mul_le_mul_of_nonneg_left h125
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 153 / 10) hAt) (Real.exp_pos (-(12 * x))).le)).trans_eq (by ring))
  have htail6 : |∑' m : ℕ, 4 * (chi12Z ((m + 6 + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
      P (Real.pi / 12 * ((m + 6 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi / 12 * ((m + 6 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (153 / 10 : ℝ) * (18 / 10000 : ℝ) * A_tail * Real.exp (-(12 * x)) := by
    have hq : Summable (fun m : ℕ => ((153 / 10 : ℝ) * A_tail * Real.exp (-(12 * x)) * (1 / 49) * (1 / 25)) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖4 * (chi12Z ((m + 6 + 1 : ℕ) : ℤ) : ℝ) * Real.exp ((1 / 2 : ℝ) * u) *
        P (Real.pi / 12 * ((m + 6 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi / 12 * ((m + 6 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        ((153 / 10 : ℝ) * A_tail * Real.exp (-(12 * x)) * (1 / 49) * (1 / 25)) * (1 / 2 : ℝ) ^ m := fun m => by
      rw [Real.norm_eq_abs, show m + 6 + 1 = m + 7 from rfl]
      have h := hterm_k (m + 7) (by linarith)
      have h49 : (49 : ℝ) ≤ ((m + 7 : ℕ) : ℝ) ^ 2 := by
        have h7 : (7 : ℝ) ≤ ((m + 7 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 7 ≤ m + 7)
        nlinarith
      have hinv49 : 1 / ((m + 7 : ℕ) : ℝ) ^ 2 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) h49
      have hexp_m : Real.exp (-((27 / 100 : ℝ) * ((m + 7 : ℕ) : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤ (1 / 25 : ℝ) * (1 / 2 : ℝ) ^ m := by
        have hsq : 49 + 14 * (m : ℝ) ≤ ((m + 7 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-((27 / 100 : ℝ) * ((m + 7 : ℕ) : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤
            Real.exp (-(34 / 10 : ℝ)) * (Real.exp (-(9 / 10 : ℝ))) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have ha : Real.exp (-(34 / 10 : ℝ)) ≤ 1 / 25 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 34 / 10) 10
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs; rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) (by linarith : (25 : ℝ) ≤ Real.exp (34 / 10))).trans (by norm_num)
        have hb : Real.exp (-(9 / 10 : ℝ)) ≤ 1 / 2 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs; rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) (by linarith : (2 : ℝ) ≤ Real.exp (9 / 10))).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by norm_num))
      have hprod : (1 / ((m + 7 : ℕ) : ℝ) ^ 2) * Real.exp (-((27 / 100 : ℝ) * ((m + 7 : ℕ) : ℝ) ^ 2 * (2617 / 10000 : ℝ))) ≤
          (1 / 49 : ℝ) * ((1 / 25 : ℝ) * (1 / 2 : ℝ) ^ m) := mul_le_mul hinv49 hexp_m (Real.exp_pos _).le (by norm_num)
      refine h.trans ((mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 153 / 10) hAt) (Real.exp_pos _).le)).trans_eq (by ring))
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    nlinarith [hAt, Real.exp_pos (-(12 * x))]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (le_of_eq ht0) ht4)) htail6).trans (by
    nlinarith [hAt, Real.exp_pos (-(12 * x))]))

/-- **Exact 4-Derivative Chain & 100%-Exponent Pointwise Envelopes for `chi12Phi` on `[0, ∞)`:**
    Preserves `100%` of `e^{-x(u)}` on every derivative `j = 0, 1, 2, 3, 4` with `-π e^{2u}` tail! -/
theorem chi12_deriv4_exp_envelope :
    (∀ u : ℝ, HasDerivAt chi12Phi (chi12WSeries chi12WP1 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi12WSeries chi12WP1) (chi12WSeries chi12WP2 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi12WSeries chi12WP2) (chi12WSeries chi12WP3 u) u) ∧
    (∀ u : ℝ, HasDerivAt (chi12WSeries chi12WP3) (chi12WSeries chi12WP4 u) u) ∧
    (∀ u : ℝ, 0 ≤ u → |chi12Phi u| ≤ 4 * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      1 * Real.exp (-(Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi12WSeries chi12WP1 u| ≤
      2 * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      8 * (Real.pi / 12) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      4 * Real.exp (-(Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi12WSeries chi12WP2 u| ≤
      1 * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      24 * (Real.pi / 12) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      16 * (Real.pi / 12) ^ 2 * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      70 * Real.exp (-(Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi12WSeries chi12WP3 u| ≤
      1 * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      62 * (Real.pi / 12) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      120 * (Real.pi / 12) ^ 2 * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      32 * (Real.pi / 12) ^ 3 * Real.exp ((13 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      2000 * Real.exp (-(Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |chi12WSeries chi12WP4 u| ≤
      1 * Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      156 * (Real.pi / 12) * Real.exp ((5 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      664 * (Real.pi / 12) ^ 2 * Real.exp ((9 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      448 * (Real.pi / 12) ^ 3 * Real.exp ((13 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      64 * (Real.pi / 12) ^ 4 * Real.exp ((17 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) +
      80000 * Real.exp (-(Real.pi * Real.exp (2 * u)))) := by
  have hpoly_bd : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ^ d ≤ 1 + x ^ (d + 1) := fun d x hx => by
    rcases le_or_gt x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx (d + 1)])
    · rw [pow_succ]; nlinarith [pow_nonneg hx d]
  have hx4 : ∀ (d : ℕ) (x : ℝ), 1 ≤ d → 0 ≤ x →
      x ^ d * Real.exp (-(1 / 4 * x)) ≤ ((d : ℝ) / ((1 / 4 : ℝ) * (2718 / 1000 : ℝ))) ^ d := fun d x hd hx =>
    pow_mul_exp_neg_le_max d hd (by norm_num) hx
  have he_comb : ∀ (d : ℕ) (u : ℝ),
      Real.exp ((1 / 2 : ℝ) * u) * ((Real.pi / 12 * Real.exp (2 * u)) ^ d) * Real.exp (-(Real.pi / 12 * Real.exp (2 * u))) =
        (Real.pi / 12) ^ d * Real.exp (((1 / 2 : ℝ) + 2 * (d : ℝ)) * u - (Real.pi / 12) * Real.exp (2 * u)) := fun d u => by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have h1 : Real.exp ((1 / 2 : ℝ) * u) * Real.exp ((d : ℕ) * (2 * u)) * Real.exp (-(Real.pi / 12 * Real.exp (2 * u))) =
        Real.exp (((1 / 2 : ℝ) + 2 * (d : ℝ)) * u - (Real.pi / 12) * Real.exp (2 * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (Real.pi / 12) ^ d * h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rw [show chi12Phi = chi12WSeries (fun _ => 1) from funext chi12Phi_eq_chi12WSeries]
    exact (hasDerivAt_chi12WSeries (P := fun _ => (1 : ℝ)) (P' := fun _ => 0) (C₁ := 1) (C₂ := 4) (d₁ := 0) (d₂ := 1)
      zero_le_one (by norm_num) (fun x => hasDerivAt_const x (1 : ℝ)) (fun _ _ => by norm_num)
      (fun x hx => by rw [abs_le]; constructor <;> linarith) u).congr_deriv (by congr 1; ext x; unfold chi12WP1; ring)
  · intro u
    exact (hasDerivAt_chi12WSeries (P := chi12WP1) (P' := fun _ => -2) (C₁ := 4) (C₂ := 20) (d₁ := 1) (d₂ := 2)
      (by norm_num) (by norm_num) (fun x => ((hasDerivAt_const x (1 / 2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp))
      (fun x hx => by unfold chi12WP1; rw [abs_le]; constructor <;> linarith)
      (fun x hx => by unfold chi12WP1; rw [abs_le]; constructor <;> nlinarith) u).congr_deriv (by congr 1; ext x; unfold chi12WP1 chi12WP2; ring)
  · intro u
    exact (hasDerivAt_chi12WSeries (P := chi12WP2) (P' := fun x => -6 + 8 * x) (C₁ := 20) (C₂ := 100) (d₁ := 2) (d₂ := 3)
      (by norm_num) (by norm_num)
      (fun x => (((hasDerivAt_const x (1 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul 6)).add ((hasDerivAt_pow 2 x).const_mul 4)).congr_deriv (by simp; ring))
      (fun x hx => by unfold chi12WP2; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by unfold chi12WP2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]) u).congr_deriv (by congr 1; ext x; unfold chi12WP2 chi12WP3; ring)
  · intro u
    exact (hasDerivAt_chi12WSeries (P := chi12WP3) (P' := fun x => -(31 / 2 : ℝ) + 60 * x - 24 * x ^ 2)
      (C₁ := 100) (C₂ := 700) (d₁ := 3) (d₂ := 4) (by norm_num) (by norm_num)
      (fun x => ((((hasDerivAt_const x (1 / 8 : ℝ)).sub ((hasDerivAt_id x).const_mul (31 / 2))).add ((hasDerivAt_pow 2 x).const_mul 30)).sub ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by simp; ring))
      (fun x hx => by unfold chi12WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by unfold chi12WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]) u).congr_deriv (by congr 1; ext x; unfold chi12WP3 chi12WP4; ring)
  · intro u hu; rw [chi12Phi_eq_chi12WSeries]
    have h := abs_chi12WSeries_exp_split (P := fun _ => (1 : ℝ)) (A_tail := 2) (C := 1) (d := 0)
      (by norm_num) zero_le_one (fun _ _ => by norm_num)
      (fun z hz => by rw [abs_one, mul_one]; have := hx4 1 z le_rfl hz; norm_num at this; linarith) hu
    dsimp only at h
    have h0 := he_comb 0 u; norm_num at h0
    rw [abs_one, mul_one, mul_assoc, h0] at h
    nlinarith [Real.exp_pos (-(Real.pi * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi12WSeries_exp_split (P := chi12WP1) (A_tail := 20) (C := 4) (d := 1)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi12WP1; rw [abs_le]; constructor <;> linarith)
      (fun z hz => by
        unfold chi12WP1; have ht : |1 / 2 - 2 * z| ≤ 1 / 2 + 2 * z := by rw [abs_le]; constructor <;> linarith
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; norm_num at h1 h2
        calc z * |1 / 2 - 2 * z| * Real.exp (-(1 / 4 * z)) ≤ z * (1 / 2 + 2 * z) * Real.exp (-(1 / 4 * z)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos _).le
          _ = 1 / 2 * (z * Real.exp (-(1 / 4 * z))) + 2 * (z ^ 2 * Real.exp (-(1 / 4 * z))) := by ring
          _ ≤ 20 := by linarith) hu
    dsimp only at h
    set x := Real.pi / 12 * Real.exp (2 * u)
    have ht : |chi12WP1 x| ≤ 1 / 2 + 2 * x := by unfold chi12WP1; rw [abs_le]; constructor <;> linarith [show 0 ≤ x by dsimp only [x]; positivity]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; norm_num at h0 h1
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((1 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; nlinarith [h0, h1, Real.exp_pos (-(Real.pi * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi12WSeries_exp_split (P := chi12WP2) (A_tail := 420) (C := 20) (d := 2)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi12WP2; rw [abs_le]; constructor <;> nlinarith)
      (fun z hz => by
        unfold chi12WP2; have ht : |1 / 4 - 6 * z + 4 * z ^ 2| ≤ 1 / 4 + 6 * z + 4 * z ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz; norm_num at h1 h2 h3
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le; linarith) hu
    dsimp only at h; set x := Real.pi / 12 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi12WP2 x| ≤ 1 / 4 + 6 * x + 4 * x ^ 2 := by unfold chi12WP2; rw [abs_le]; constructor <;> nlinarith
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; norm_num at h0 h1 h2
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((1 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; nlinarith [h0, h1, h2, Real.exp_pos (-(Real.pi * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi12WSeries_exp_split (P := chi12WP3) (A_tail := 13000) (C := 100) (d := 3)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi12WP3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun z hz => by
        unfold chi12WP3; have ht : |1 / 8 - 31 / 2 * z + 30 * z ^ 2 - 8 * z ^ 3| ≤ 1 / 8 + 31 / 2 * z + 30 * z ^ 2 + 8 * z ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hz 2, pow_nonneg hz 3]
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz; have h4 := hx4 4 z (by norm_num) hz
        norm_num at h1 h2 h3 h4
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le
        have hex : z * (1 / 8 + 31 / 2 * z + 30 * z ^ 2 + 8 * z ^ 3) * Real.exp (-(1 / 4 * z)) =
            1 / 8 * (z * Real.exp (-(1 / 4 * z))) + 31 / 2 * (z ^ 2 * Real.exp (-(1 / 4 * z))) +
            30 * (z ^ 3 * Real.exp (-(1 / 4 * z))) + 8 * (z ^ 4 * Real.exp (-(1 / 4 * z))) := by ring
        linarith) hu
    dsimp only at h; set x := Real.pi / 12 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi12WP3 x| ≤ 1 / 4 + 31 / 2 * x + 30 * x ^ 2 + 8 * x ^ 3 := by
      unfold chi12WP3; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx_nn 2, pow_nonneg hx_nn 3]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; have h3 := he_comb 3 u; norm_num at h0 h1 h2 h3
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((1 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; nlinarith [h0, h1, h2, h3, Real.exp_pos (-(Real.pi * Real.exp (2 * u)))]
  · intro u hu
    have h := abs_chi12WSeries_exp_split (P := chi12WP4) (A_tail := 520000) (C := 700) (d := 4)
      (by norm_num) (by norm_num) (fun x hx => by unfold chi12WP4; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4])
      (fun z hz => by
        unfold chi12WP4; have ht : |1 / 16 - 39 * z + 166 * z ^ 2 - 112 * z ^ 3 + 16 * z ^ 4| ≤
            1 / 16 + 39 * z + 166 * z ^ 2 + 112 * z ^ 3 + 16 * z ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hz 2, pow_nonneg hz 3, pow_nonneg hz 4]
        have h1 := hx4 1 z le_rfl hz; have h2 := hx4 2 z (by norm_num) hz; have h3 := hx4 3 z (by norm_num) hz
        have h4 := hx4 4 z (by norm_num) hz; have h5 := hx4 5 z (by norm_num) hz; norm_num at h1 h2 h3 h4 h5
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hz) (Real.exp_pos (-(1 / 4 * z))).le
        have hex : z * (1 / 16 + 39 * z + 166 * z ^ 2 + 112 * z ^ 3 + 16 * z ^ 4) * Real.exp (-(1 / 4 * z)) =
            1 / 16 * (z * Real.exp (-(1 / 4 * z))) + 39 * (z ^ 2 * Real.exp (-(1 / 4 * z))) +
            166 * (z ^ 3 * Real.exp (-(1 / 4 * z))) + 112 * (z ^ 4 * Real.exp (-(1 / 4 * z))) +
            16 * (z ^ 5 * Real.exp (-(1 / 4 * z))) := by ring
        linarith) hu
    dsimp only at h; set x := Real.pi / 12 * Real.exp (2 * u); have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have ht : |chi12WP4 x| ≤ 1 / 4 + 39 * x + 166 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4 := by
      unfold chi12WP4; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx_nn 2, pow_nonneg hx_nn 3, pow_nonneg hx_nn 4]
    have h0 := he_comb 0 u; have h1 := he_comb 1 u; have h2 := he_comb 2 u; have h3 := he_comb 3 u; have h4 := he_comb 4 u
    norm_num at h0 h1 h2 h3 h4
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((1 / 2 : ℝ) * u))) (Real.exp_pos (-x)).le
    dsimp only [x] at hm; nlinarith [h0, h1, h2, h3, h4, Real.exp_pos (-(Real.pi * Real.exp (2 * u)))]

-- ============================================================================
-- SECTION 2: `k = 0` SIMPSON ERROR, TWO-SIDED WINDOW TAILS & RELATIVE 6-TERM SPLIT
-- ============================================================================

/-- **Universal `k = 0` Simpson Error for `(u/c)^0 * f0 u` on `[A, B]`.** -/
theorem scaled_uPow_simpsonAB_error_k0 {f0 f1 f2 f3 f4 : ℝ → ℝ} {c A B M4 : ℝ} {N : ℕ}
    (hAB : A ≤ B) (hN : 1 ≤ N)
    (hd1 : ∀ u ∈ Set.Icc A B, HasDerivAt f0 (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc A B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc A B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc A B, HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc A B, |f4 u| ≤ M4) :
    |(∫ u in A..B, (u / c) ^ 0 * f0 u) -
      compositeSimpsonAB (fun u => (u / c) ^ 0 * f0 u) A B N| ≤
      M4 * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
  have hrew : (fun u : ℝ => (u / c) ^ 0 * f0 u) = f0 := by ext u; simp
  rw [hrew]
  exact composite_simpsonAB_error_bound hAB hN hd1 hd2 hd3 hd4 hbd4

/-- **Universal 3-Way Integral Split `(0, ∞) = [0, A] ∪ [A, B] ∪ (B, ∞)` and Left/Right Tail Bounds
    for `(u / c)^{2k} * chi12Phi u`.** -/
theorem chi12_scaled_window_tails {c A B xB e05B rate : ℝ} {k : ℕ}
    (hc : 0 < c) (hA : 0 ≤ A) (hAB : A < B)
    (hxB : xB ≤ (Real.pi / 12) * Real.exp (2 * B))
    (he05B : Real.exp ((1 / 2 : ℝ) * B) ≤ e05B)
    (hrate_pos : 0 < rate)
    (hrate_le : rate ≤ 2 * xB - 1 / 2 - ((2 * k : ℕ) : ℝ) / B) :
    let f : ℝ → ℝ := fun u => (u / c) ^ (2 * k) * chi12Phi u
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..A, f u) + (∫ u in A..B, f u) + ∫ u in Set.Ioi B, f u ∧
    0 ≤ (∫ u in (0 : ℝ)..A, f u) ∧
    (∫ u in (0 : ℝ)..A, f u) ≤ 4 * c * (A / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ∧
    0 ≤ (∫ u in Set.Ioi B, f u) ∧
    (∫ u in Set.Ioi B, f u) ≤ 8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB) / rate := by
  dsimp only
  let f : ℝ → ℝ := fun u => (u / c) ^ (2 * k) * chi12Phi u
  have h12c := certified_noSiegelZero_d12
  have h12p := char12EvenC_primitive_and_lift
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := h12c.2.2.2.1
  have hphi_pos : ∀ u : ℝ, 0 ≤ u → 0 ≤ chi12Phi u := fun u hu =>
    ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 hlift
      (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl)
      (fun _ ht => chi12_one_add_R_pos_all ht)).1 u (by linarith)).1.le
  have hphi_ub_all : ∀ u : ℝ, 0 ≤ u → chi12Phi u ≤ 8 * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u) := fun u hu => by
    change charPolyaKernel 12 chi12Z .even0 u ≤ _
    rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi12Z 1 = 1 from rfl) .even0 u]
    have hR0 : |charRSeries 12 chi12Z .even0 0 u| ≤ 1 / 50 := (chi12_logDeriv2_bounds hu).2.2.1
    have h1R : 1 + charRSeries 12 chi12Z .even0 0 u ≤ 2 := by linarith [(abs_le.mp hR0).2]
    unfold charT0 charAlpha
    calc 4 * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u) * (1 + charRSeries 12 chi12Z .even0 0 u)
        ≤ 4 * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u) * 2 := mul_le_mul_of_nonneg_left h1R (by positivity)
      _ = 8 * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u) := by ring
  have hdb := chi12_deriv4_exp_envelope
  have hphi_cont : Continuous chi12Phi := continuous_iff_continuousAt.mpr fun u => (hdb.1 u).continuousAt
  have hf_cont : Continuous f := ((continuous_id.div_const c).pow (2 * k)).mul hphi_cont
  have hint_f : IntegrableOn f (Set.Ioi 0) := by
    obtain ⟨K, _, hKbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 12) (3 / 2 : ℝ)
    have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    refine (hint_e.const_mul (8 * (Nat.factorial (2 * k) : ℝ) * K / c ^ (2 * k))).mono'
      (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (div_nonneg hu0 hc.le) _) (hphi_pos u hu0))]
    have hpow : u ^ (2 * k) ≤ (Nat.factorial (2 * k) : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))).mp (Real.pow_div_factorial_le_exp u hu0 (2 * k))).trans_eq (mul_comm _ _)
    have hexp_c : Real.exp u * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u) =
        Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) := by
      unfold charXVar; simp only [Nat.cast_ofNat]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [div_pow]
    calc u ^ (2 * k) / c ^ (2 * k) * chi12Phi u
        ≤ ((Nat.factorial (2 * k) : ℝ) * Real.exp u / c ^ (2 * k)) * (8 * Real.exp ((1 / 2 : ℝ) * u) * Real.exp (-charXVar 12 u)) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow (pow_nonneg hc.le _)) (hphi_ub_all u hu0) (hphi_pos u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) := by
          linear_combination 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * hexp_c
      _ ≤ 8 * (Nat.factorial (2 * k) : ℝ) / c ^ (2 * k) * (K * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hKbd u hu0) (by positivity)
      _ = 8 * (Nat.factorial (2 * k) : ℝ) * K / c ^ (2 * k) * Real.exp (-u) := by ring
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), f u) = (∫ u in (0 : ℝ)..A, f u) + (∫ u in A..B, f u) + ∫ u in Set.Ioi B, f u := by
    rw [integral_Ioi_split_at (hA.trans hAB.le) hint_f,
      ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 A) (hf_cont.intervalIntegrable A B)]
  have hL_nn : 0 ≤ ∫ u in (0 : ℝ)..A, f u :=
    intervalIntegral.integral_nonneg hA fun u hu => mul_nonneg (pow_nonneg (div_nonneg hu.1 hc.le) _) (hphi_pos u hu.1)
  have hL_ub : (∫ u in (0 : ℝ)..A, f u) ≤ 4 * c * (A / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
    have hphi_le4 : ∀ u : ℝ, 0 ≤ u → chi12Phi u ≤ 4 := fun u hu => by
      have he1 := hdb.2.2.2.2.1 u hu
      have h1 : Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) ≤ 4 / 5 := by
        have h1e : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        have hx : (1 / 2 : ℝ) * u + 26 / 100 ≤ (Real.pi / 12) * Real.exp (2 * u) := by nlinarith [Real.pi_gt_d4]
        have hle : Real.exp ((1 / 2 : ℝ) * u - (Real.pi / 12) * Real.exp (2 * u)) ≤ Real.exp (-(26 / 100 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h26 : (5 / 4 : ℝ) ≤ Real.exp (26 / 100 : ℝ) := by linarith [Real.add_one_le_exp (26 / 100 : ℝ)]
        exact hle.trans (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h26).trans (by norm_num))
      have h2 : Real.exp (-(Real.pi * Real.exp (2 * u))) ≤ 1 / 5 := by
        have hge : (3 : ℝ) ≤ Real.pi * Real.exp (2 * u) := by nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
        have h3 : (5 : ℝ) ≤ Real.exp 3 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs; linarith
        exact (Real.exp_le_exp.mpr (show -(Real.pi * Real.exp (2 * u)) ≤ -3 by linarith)).trans
          (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h3).trans (by norm_num))
      have := (abs_le.mp he1).2; linarith
    have hint_p : IntervalIntegrable (fun u : ℝ => 4 * (u / c) ^ (2 * k)) volume 0 A :=
      (((continuous_id.div_const c).pow (2 * k)).const_mul 4).intervalIntegrable 0 A
    have hmono := intervalIntegral.integral_mono_on hA (hf_cont.intervalIntegrable 0 A) hint_p fun u hu => by
      dsimp only [f]; rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left (hphi_le4 u hu.1) (pow_nonneg (div_nonneg hu.1 hc.le) _)
    refine hmono.trans_eq ?_
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) A,
        HasDerivAt (fun t : ℝ => 4 * c * (t / c) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (4 * (u / c) ^ (2 * k)) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) u := by simpa using (hasDerivAt_id u).div_const c
      refine (((h1.pow (2 * k + 1)).const_mul (4 * c)).div_const ((2 * k + 1 : ℕ) : ℝ)).congr_deriv ?_
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc.ne', hne]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_p]; simp [zero_div, zero_pow (Nat.succ_ne_zero _)]
  have hB_pos : 0 < B := lt_of_le_of_lt hA hAB
  have hR_nn : 0 ≤ ∫ u in Set.Ioi B, f u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (div_nonneg (by linarith [Set.mem_Ioi.mp hu]) hc.le) _) (hphi_pos u (by linarith [Set.mem_Ioi.mp hu]))
  have hR_ub : (∫ u in Set.Ioi B, f u) ≤ 8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB) / rate := by
    have hdom_tail : ∀ u ∈ Set.Ioi B,
        f u ≤ (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (-rate * (u - B)) := fun u hu => by
      have hu_ge : B ≤ u := (Set.mem_Ioi.mp hu).le
      set t := u - B
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have hu_eq : u = B + t := by dsimp only [t]; ring
      have hu_le : u ≤ B * Real.exp (t / B) := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t / B)) hB_pos.le
        rw [mul_add, mul_one, mul_div_cancel₀ _ hB_pos.ne'] at h; linarith
      have hpow_le : (u / c) ^ (2 * k) ≤ (B / c) ^ (2 * k) * Real.exp (((2 * k : ℕ) : ℝ) / B * t) := by
        have h1 : u / c ≤ (B / c) * Real.exp (t / B) := by
          rw [div_le_iff₀ hc, mul_comm (B / c), mul_div_assoc', div_mul_cancel₀ _ hc.ne']; linarith
        have h2 := pow_le_pow_left₀ (div_nonneg (by linarith) hc.le) h1 (2 * k)
        rw [mul_pow, ← Real.exp_natCast_mul] at h2
        refine h2.trans_eq (congrArg ((B / c) ^ (2 * k) * Real.exp ·) ?_); ring
      have he12 : Real.exp ((1 / 2 : ℝ) * u) ≤ e05B * Real.exp ((1 / 2 : ℝ) * t) := by
        rw [hu_eq, mul_add, Real.exp_add]; exact mul_le_mul_of_nonneg_right he05B (Real.exp_pos _).le
      have he05B_nn : 0 ≤ e05B := (Real.exp_pos _).le.trans he05B
      have hx_ge : xB + 2 * xB * t ≤ charXVar 12 u := by
        unfold charXVar; simp only [Nat.cast_ofNat]; rw [hu_eq, mul_add, Real.exp_add]
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : Real.pi / 12 * (Real.exp (2 * B) * Real.exp (2 * t)) = (Real.pi / 12 * Real.exp (2 * B)) * Real.exp (2 * t) := by ring
        have hm1 := mul_le_mul_of_nonneg_right hxB (by linarith : 0 ≤ 1 + 2 * t)
        have hm2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 12 * Real.exp (2 * B))
        rw [h2]; linarith
      have hex_le : Real.exp (-charXVar 12 u) ≤ Real.exp (-xB) * Real.exp (-(2 * xB) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [f]
      calc (u / c) ^ (2 * k) * chi12Phi u
          ≤ ((B / c) ^ (2 * k) * Real.exp (((2 * k : ℕ) : ℝ) / B * t)) *
              (8 * (e05B * Real.exp ((1 / 2 : ℝ) * t)) * (Real.exp (-xB) * Real.exp (-(2 * xB) * t))) :=
            mul_le_mul hpow_le ((hphi_ub_all u (by linarith)).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left he12 (by norm_num)) hex_le (Real.exp_pos _).le (by positivity)))
              (hphi_pos u (by linarith)) (by positivity)
        _ = (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) *
              Real.exp ((((2 * k : ℕ) : ℝ) / B + 1 / 2 - 2 * xB) * t) := by
            have hec : Real.exp (((2 * k : ℕ) : ℝ) / B * t) * Real.exp ((1 / 2 : ℝ) * t) * Real.exp (-(2 * xB) * t) =
                Real.exp ((((2 * k : ℕ) : ℝ) / B + 1 / 2 - 2 * xB) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linear_combination (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * hec
        _ ≤ (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (-rate * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hB_pos.le hc.le) _))
                he05B_nn) (Real.exp_pos _).le)
    have hint_dom : IntegrableOn (fun u : ℝ => (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (-rate * (u - B))) (Set.Ioi B) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := -rate) (by linarith) B).const_mul
        ((8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (rate * B))
      exact IntegrableOn.congr_fun h1 (fun u _ => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have heval : (∫ u in Set.Ioi B, (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (-rate * (u - B))) =
        (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) / rate := by
      have hcongr : Set.EqOn (fun u : ℝ => (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (-rate * (u - B)))
          (fun u : ℝ => ((8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * Real.exp (rate * B)) * Real.exp (-rate * u)) (Set.Ioi B) :=
        fun u _ => by dsimp only; symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_exp_mul_Ioi (by linarith) B]
      have hcan : Real.exp (rate * B) * Real.exp (-rate * B) = 1 := by rw [← Real.exp_add]; simp
      have h1 : (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB) * Real.exp (rate * B)) * (-Real.exp (-rate * B) / -rate) =
          (8 * (B / c) ^ (2 * k) * e05B * Real.exp (-xB)) * (Real.exp (rate * B) * Real.exp (-rate * B)) / rate := by ring
      rw [h1, hcan, mul_one]
    exact (setIntegral_mono_on (hint_f.mono_set (Set.Ioi_subset_Ioi (hA.trans hAB.le))) hint_dom measurableSet_Ioi hdom_tail).trans_eq heval
  exact ⟨hint_f, hsplit, hL_nn, hL_ub, hR_nn, hR_ub⟩

/-- **Relative `10^{-36}`-Accurate 6-Term Inner-Series Split for `chi12Phi`:**
    Terms `n = 1, 5, 7, 11, 13, 17` exact + `n ≥ 19` remainder `|r| ≤ exp(-360 x(u))` for ALL `u ≥ 0`. -/
theorem chi12_inner_series_split36_rel {u : ℝ} (hu : 0 ≤ u) :
    let x := (Real.pi / 12) * Real.exp (2 * u)
    ∃ r : ℝ, |r| ≤ Real.exp (-(360 * x)) ∧
      chi12Phi u = 4 * Real.exp ((1 / 2 : ℝ) * u) *
        (Real.exp (-x) - Real.exp (-(25 * x)) - Real.exp (-(49 * x)) +
          Real.exp (-(121 * x)) + Real.exp (-(169 * x)) - Real.exp (-(289 * x)) + r) := by
  dsimp only
  set x := (Real.pi / 12) * Real.exp (2 * u)
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := certified_noSiegelZero_d12.2.2.2.1
  have hS := (chi12WSeries_summable_and_ball (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    zero_le_one (fun _ _ => by norm_num) u).1 u
  have hS_in : Summable (fun n : ℕ =>
      (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x))) := by
    have h1 := hS.mul_left (1 / (4 * Real.exp ((1 / 2 : ℝ) * u)))
    refine h1.congr fun n => ?_
    have hexp : Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((n + 1 : ℕ) : ℝ) ^ 2 * x := by dsimp only [x]; ring
    rw [hexp]; field_simp [(Real.exp_pos ((1 / 2 : ℝ) * u)).ne']
  have hphi_eq : chi12Phi u = 4 * Real.exp ((1 / 2 : ℝ) * u) *
      ∑' n : ℕ, (chi12Z ((n + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x)) := by
    rw [chi12Phi_eq_chi12WSeries]; unfold chi12WSeries; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hexp : Real.pi / 12 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((n + 1 : ℕ) : ℝ) ^ 2 * x := by dsimp only [x]; ring
    rw [hexp]; ring
  rw [← hS_in.sum_add_tsum_nat_add 18] at hphi_eq
  set r := ∑' m : ℕ, (chi12Z ((m + 18 + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((m + 18 + 1 : ℕ) : ℝ) ^ 2 * x))
  refine ⟨r, ?_, ?_⟩
  · have hχ_abs : ∀ m : ℤ, |(chi12Z m : ℝ)| ≤ 1 := (isRealCharLift_props (by norm_num) hlift).2.2.1
    have hx_ge : (26 / 100 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    have hS_tail : Summable (fun m : ℕ => (chi12Z ((m + 18 + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((m + 18 + 1 : ℕ) : ℝ) ^ 2 * x))) :=
      (summable_nat_add_iff 18).mpr hS_in
    dsimp only [r]; rw [hS_tail.tsum_eq_zero_add]
    have ht0 : |(chi12Z ((0 + 18 + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((0 + 18 + 1 : ℕ) : ℝ) ^ 2 * x))| ≤
        (4 / 5 : ℝ) * Real.exp (-(360 * x)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h361 : Real.exp (-(((0 + 18 + 1 : ℕ) : ℝ) ^ 2 * x)) = Real.exp (-x) * Real.exp (-(360 * x)) := by
        rw [← Real.exp_add]; congr 1; norm_num; ring
      have hex : Real.exp (-x) ≤ 4 / 5 := by
        have h26 : (5 / 4 : ℝ) ≤ Real.exp (26 / 100 : ℝ) := by linarith [Real.add_one_le_exp (26 / 100 : ℝ)]
        exact (Real.exp_le_exp.mpr (show -x ≤ -(26 / 100 : ℝ) by linarith)).trans
          (by rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h26).trans (by norm_num))
      rw [h361]
      calc |(chi12Z ((0 + 18 + 1 : ℕ) : ℤ) : ℝ)| * (Real.exp (-x) * Real.exp (-(360 * x)))
          ≤ 1 * ((4 / 5 : ℝ) * Real.exp (-(360 * x))) :=
            mul_le_mul (hχ_abs _) (mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le) (by positivity) zero_le_one
        _ = (4 / 5 : ℝ) * Real.exp (-(360 * x)) := one_mul _
    have htail1 : |∑' m : ℕ, (chi12Z ((m + 1 + 18 + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x))| ≤
        (1 / 10 : ℝ) * Real.exp (-(360 * x)) := by
      have hq : Summable (fun m : ℕ => ((1 / 20 : ℝ) * Real.exp (-(360 * x))) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have he3 : Real.exp (-3) ≤ 1 / 20 := by
        have h3 : (20 : ℝ) ≤ Real.exp 3 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs; norm_num at hs; linarith
        rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
      have hle_m : ∀ m : ℕ, ‖(chi12Z ((m + 1 + 18 + 1 : ℕ) : ℤ) : ℝ) * Real.exp (-(((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x))‖ ≤
          ((1 / 20 : ℝ) * Real.exp (-(360 * x))) * (1 / 2 : ℝ) ^ m := fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsq : 400 + 40 * (m : ℝ) ≤ ((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hlb : 3 + 3 * (m : ℝ) + 360 * x ≤ ((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x := by
          have hm1 := mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ x)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hex : Real.exp (-(((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤ (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ m * Real.exp (-(360 * x)) := by
          have h1 : Real.exp (-(((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤
              Real.exp (-3) * (Real.exp (-3)) ^ m * Real.exp (-(360 * x)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have hhalf : Real.exp (-3) ≤ 1 / 2 := he3.trans (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul he3 (pow_le_pow_left₀ (Real.exp_pos _).le hhalf m) (pow_nonneg (Real.exp_pos _).le m) (by norm_num)) (Real.exp_pos _).le)
        calc |(chi12Z ((m + 1 + 18 + 1 : ℕ) : ℤ) : ℝ)| * Real.exp (-(((m + 1 + 18 + 1 : ℕ) : ℝ) ^ 2 * x))
            ≤ 1 * ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ m * Real.exp (-(360 * x))) := mul_le_mul (hχ_abs _) hex (Real.exp_pos _).le zero_le_one
          _ = ((1 / 20 : ℝ) * Real.exp (-(360 * x))) * (1 / 2 : ℝ) ^ m := by ring
      rw [← Real.norm_eq_abs]
      have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
      refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      nlinarith [Real.exp_pos (-(360 * x))]
    exact (abs_add_le _ _).trans ((add_le_add ht0 htail1).trans (by linarith [Real.exp_pos (-(360 * x))]))
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show chi12Z ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show chi12Z ((1 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((2 + 1 : ℕ) : ℤ) = 0 from rfl, show chi12Z ((3 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((4 + 1 : ℕ) : ℤ) = -1 from rfl, show chi12Z ((5 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((6 + 1 : ℕ) : ℤ) = -1 from rfl, show chi12Z ((7 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((8 + 1 : ℕ) : ℤ) = 0 from rfl, show chi12Z ((9 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((10 + 1 : ℕ) : ℤ) = 1 from rfl, show chi12Z ((11 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((12 + 1 : ℕ) : ℤ) = 1 from rfl, show chi12Z ((13 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((14 + 1 : ℕ) : ℤ) = 0 from rfl, show chi12Z ((15 + 1 : ℕ) : ℤ) = 0 from rfl,
      show chi12Z ((16 + 1 : ℕ) : ℤ) = -1 from rfl, show chi12Z ((17 + 1 : ℕ) : ℤ) = 0 from rfl]
    push_cast; ring_nf

end

#print axioms chi12_deriv4_exp_envelope
#print axioms scaled_uPow_simpsonAB_error_k0
#print axioms chi12_scaled_window_tails
#print axioms chi12_inner_series_split36_rel

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds
