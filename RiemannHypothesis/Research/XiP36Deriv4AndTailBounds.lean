module

public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine
public import RiemannHypothesis.Research.DirichletCharTuranEngine
public import RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
public import RiemannHypothesis.Research.XiDeriv4AndTailBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds

@[expose] public section

-- ============================================================================
-- SECTION 1: `P36` CONSTANTS, `xiWSeries` DERIVATIVE CHAIN & `100%`-EXPONENT BOUNDS
-- ============================================================================

def PI_LO36 : ℕ := 3141592653589793238460000000000000000
def PI_HI36 : ℕ := 3141592653589793238470000000000000000

theorem pi_bracket36 :
    (PI_LO36 : ℝ) / (P36 : ℝ) ≤ Real.pi ∧ Real.pi ≤ (PI_HI36 : ℝ) / (P36 : ℝ) := by
  unfold PI_LO36 PI_HI36 P36
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

noncomputable def xiWSeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' m : ℕ, 2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

noncomputable def xiWP0 (x : ℝ) : ℝ := 4 * x ^ 2 - 6 * x
noncomputable def xiWP1 (x : ℝ) : ℝ := -15 * x + 30 * x ^ 2 - 8 * x ^ 3
noncomputable def xiWP2 (x : ℝ) : ℝ := -(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4
noncomputable def xiWP3 (x : ℝ) : ℝ := -(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5
noncomputable def xiWP4 (x : ℝ) : ℝ := -(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6

private theorem xi_pow_le_one_add_pow {k d : ℕ} (hkd : k ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ 1 + x ^ d := by
  rcases le_or_gt x 1 with h | h
  · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx d])
  · exact (pow_le_pow_right₀ h.le hkd).trans (by linarith)

private theorem xi_he_comb (d : ℕ) (u : ℝ) :
    Real.exp (u / 2) * ((Real.pi * Real.exp (2 * u)) ^ d) * Real.exp (-(Real.pi * Real.exp (2 * u))) =
      Real.pi ^ d * Real.exp (((1 / 2 : ℝ) + 2 * (d : ℝ)) * u - Real.pi * Real.exp (2 * u)) := by
  rw [mul_pow, ← Real.exp_natCast_mul]
  have h1 : Real.exp (u / 2) * Real.exp ((d : ℕ) * (2 * u)) * Real.exp (-(Real.pi * Real.exp (2 * u))) =
      Real.exp (((1 / 2 : ℝ) + 2 * (d : ℝ)) * u - Real.pi * Real.exp (2 * u)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination Real.pi ^ d * h1

private theorem xiWSeries_summable_and_ball {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) (u₀ : ℝ) :
    (∀ u : ℝ, Summable (fun m : ℕ =>
      2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))) ∧
    ∃ (c₀ M : ℝ), 0 < c₀ ∧ 0 ≤ M ∧
      ∀ (m : ℕ) (u : ℝ), u ∈ Metric.ball u₀ 1 →
        ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            M * Real.exp (-c₀ * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  have hpt : ∀ (m : ℕ) (u : ℝ),
      ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
          Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m u => by
    set x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have h1 : (1 + x ^ d) * Real.exp (-(x / 2)) ≤ 1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
      rw [add_mul, one_mul]
      linarith [Real.exp_le_one_iff.mpr (show -(x / 2) ≤ 0 by linarith), pow_mul_exp_neg_half_fact d hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |P x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (C * (1 + x ^ d)) * Real.exp (-x) := by gcongr; exact hP x hx
      _ = 2 * Real.exp (u / 2) * C * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by rw [hsplit]; ring
      _ ≤ 2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)) * Real.exp (-(x / 2)) := by gcongr
      _ = (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by dsimp only [x]; congr 2; ring
  constructor
  · intro u
    exact Summable.of_norm_bounded
      ((summable_exp_neg_sq (c := Real.pi * Real.exp (2 * u) / 2) (by positivity)).mul_left _) (fun m => hpt m u)
  · refine ⟨Real.pi * Real.exp (2 * (u₀ - 1)) / 2,
      2 * Real.exp ((u₀ + 1) / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)),
      by positivity, by positivity, fun m u hu => ?_⟩
    have hdist : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : u₀ - 1 ≤ u := by linarith [(abs_lt.mp hdist).1]
    have hu_hi : u ≤ u₀ + 1 := by linarith [(abs_lt.mp hdist).2]
    refine (hpt m u).trans ?_
    have he1 : Real.exp (u / 2) ≤ Real.exp ((u₀ + 1) / 2) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (u₀ - 1)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi * Real.exp (2 * (u₀ - 1)) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      have hpe : Real.pi * Real.exp (2 * (u₀ - 1)) / 2 ≤ Real.pi * Real.exp (2 * u) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2 Real.pi_pos.le) (by norm_num)
      nlinarith
    gcongr

private theorem hasDerivAt_xiWSeries {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (xiWSeries P)
      (xiWSeries (fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (xiWSeries_summable_and_ball hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, _, hbd⟩ := (xiWSeries_summable_and_ball hC₂ hQ_bd u₀).2
  have hterm : ∀ (m : ℕ) (u : ℝ),
      HasDerivAt
        (fun t : ℝ => 2 * Real.exp (t / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))))
        (2 * Real.exp (u / 2) * Q (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) u := fun m u => by
    set a : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
    have hx : HasDerivAt (fun t => a * Real.exp (2 * t)) (2 * (a * Real.exp (2 * u))) u :=
      (((hasDerivAt_id u).const_mul 2).exp.const_mul a).congr_deriv (by simp only [id_eq]; ring)
    have he1 : HasDerivAt (fun t => 2 * Real.exp (t / 2)) (Real.exp (u / 2)) u :=
      (((hasDerivAt_id u).div_const 2).exp.const_mul 2).congr_deriv (by simp only [id_eq]; ring)
    have hPx : HasDerivAt (fun t => P (a * Real.exp (2 * t)))
        (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u := (hP_deriv _).comp u hx
    have hex : HasDerivAt (fun t => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u := hx.neg.exp
    refine ((he1.mul hPx).mul hex).congr_deriv ?_
    dsimp only [Q, a, Pi.mul_apply]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq hc₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun m u _ => hterm m u) hbd (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

/-- Clean `m = 1` + `m ≥ 2` exponential split preserving `100%` of `e^{-x}` on `m = 1` and
    bounding `m ≥ 2` by `4 * A_tail * exp(-(7/4) * π * e^{2u})` for all `u ≥ 0`. -/
private theorem abs_xiWSeries_exp_split {P : ℝ → ℝ} {A_tail C : ℝ} {d : ℕ}
    (hAt : 0 ≤ A_tail) (hC : 0 ≤ C)
    (hP_poly : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d))
    (hP_half : ∀ z : ℝ, 0 ≤ z → |P z| * Real.exp (-(1 / 2 * z)) ≤ A_tail)
    {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi * Real.exp (2 * u)
    |xiWSeries P u| ≤ 2 * Real.exp (u / 2) * |P x| * Real.exp (-x) +
      4 * A_tail * Real.exp (-(7 / 4 * x)) := by
  dsimp only
  set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (3 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have heu_x : Real.exp (u / 2) * Real.exp (-(1 / 4 * x)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    dsimp only [x]; nlinarith [Real.pi_gt_three]
  have hS := (xiWSeries_summable_and_ball hC hP_poly u).1 u
  unfold xiWSeries
  rw [hS.tsum_eq_zero_add]
  have ht0 : |2 * Real.exp (u / 2) * P (Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| =
      2 * Real.exp (u / 2) * |P x| * Real.exp (-x) := by
    have hxeq : Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = x := by dsimp only [x]; norm_num
    rw [hxeq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have htail : |∑' m : ℕ, 2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      4 * A_tail * Real.exp (-(7 / 4 * x)) := by
    have hq : Summable (fun m : ℕ => (2 * A_tail * Real.exp (-(7 / 4 * x))) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (2 * A_tail * Real.exp (-(7 / 4 * x))) * (1 / 2 : ℝ) ^ m := fun m => by
      set xm := ((m + 2 : ℕ) : ℝ) ^ 2 * x
      have hxm_eq : Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = xm := by
        dsimp only [xm, x]; push_cast; ring
      have hxm0 : 0 ≤ xm := by dsimp only [xm]; positivity
      have hsplit : Real.exp (-xm) =
          Real.exp (-(1 / 4 * x)) * Real.exp (-(1 / 2 * xm)) * Real.exp (-(1 / 2 * xm - 1 / 4 * x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hsq : 4 + 4 * (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hlb : 7 / 4 * x + 6 * (m : ℝ) ≤ 1 / 2 * xm - 1 / 4 * x := by
        dsimp only [xm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hrem : Real.exp (-(1 / 2 * xm - 1 / 4 * x)) ≤ Real.exp (-(7 / 4 * x)) * (1 / 2 : ℝ) ^ m := by
        have h1 : Real.exp (-(1 / 2 * xm - 1 / 4 * x)) ≤ Real.exp (-(7 / 4 * x)) * (Real.exp (-6)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h6 : Real.exp (-6) ≤ 1 / 2 := (exp_neg_le_pow 6 le_rfl).trans (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h6 m) (Real.exp_pos _).le)
      rw [hxm_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have h1 : 2 * (Real.exp (u / 2) * Real.exp (-(1 / 4 * x))) ≤ 2 * 1 :=
        mul_le_mul_of_nonneg_left heu_x (by norm_num)
      have h2 : 2 * (Real.exp (u / 2) * Real.exp (-(1 / 4 * x))) * (|P xm| * Real.exp (-(1 / 2 * xm))) ≤ 2 * 1 * A_tail :=
        mul_le_mul h1 (hP_half xm hxm0) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by norm_num)
      calc 2 * Real.exp (u / 2) * |P xm| * Real.exp (-xm)
          = 2 * (Real.exp (u / 2) * Real.exp (-(1 / 4 * x))) * (|P xm| * Real.exp (-(1 / 2 * xm))) *
              Real.exp (-(1 / 2 * xm - 1 / 4 * x)) := by rw [hsplit]; ring
        _ ≤ 2 * 1 * A_tail * (Real.exp (-(7 / 4 * x)) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul h2 hrem (Real.exp_pos _).le (by positivity)
        _ = (2 * A_tail * Real.exp (-(7 / 4 * x))) * (1 / 2 : ℝ) ^ m := by ring
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    nlinarith [hAt, Real.exp_pos (-(7 / 4 * x))]
  exact (abs_add_le _ _).trans (add_le_add (le_of_eq ht0) htail)

private theorem xiWP0_poly_bd {x : ℝ} (hx : 0 ≤ x) : |xiWP0 x| ≤ 20 * (1 + x ^ 2) := by
  have h1 : x ≤ 1 + x ^ 2 := by simpa using xi_pow_le_one_add_pow (k := 1) (d := 2) (by norm_num) hx
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx 2
  unfold xiWP0; rw [abs_le]; constructor <;> linarith only [hx, hp2, h1]

private theorem xiWP1_poly_bd {x : ℝ} (hx : 0 ≤ x) : |xiWP1 x| ≤ 60 * (1 + x ^ 3) := by
  have h1 : x ≤ 1 + x ^ 3 := by simpa using xi_pow_le_one_add_pow (k := 1) (d := 3) (by norm_num) hx
  have h2 : x ^ 2 ≤ 1 + x ^ 3 := xi_pow_le_one_add_pow (by norm_num) hx
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  unfold xiWP1; rw [abs_le]; constructor <;> linarith only [hx, hp2, hp3, h1, h2]

private theorem xiWP2_poly_bd {x : ℝ} (hx : 0 ≤ x) : |xiWP2 x| ≤ 400 * (1 + x ^ 4) := by
  have h1 : x ≤ 1 + x ^ 4 := by simpa using xi_pow_le_one_add_pow (k := 1) (d := 4) (by norm_num) hx
  have h2 : x ^ 2 ≤ 1 + x ^ 4 := xi_pow_le_one_add_pow (by norm_num) hx
  have h3 : x ^ 3 ≤ 1 + x ^ 4 := xi_pow_le_one_add_pow (by norm_num) hx
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx 3; have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx 4
  unfold xiWP2; rw [abs_le]; constructor <;> linarith only [hx, hp2, hp3, hp4, h1, h2, h3]

private theorem xiWP3_poly_bd {x : ℝ} (hx : 0 ≤ x) : |xiWP3 x| ≤ 3000 * (1 + x ^ 5) := by
  have h1 : x ≤ 1 + x ^ 5 := by simpa using xi_pow_le_one_add_pow (k := 1) (d := 5) (by norm_num) hx
  have h2 : x ^ 2 ≤ 1 + x ^ 5 := xi_pow_le_one_add_pow (by norm_num) hx
  have h3 : x ^ 3 ≤ 1 + x ^ 5 := xi_pow_le_one_add_pow (by norm_num) hx
  have h4 : x ^ 4 ≤ 1 + x ^ 5 := xi_pow_le_one_add_pow (by norm_num) hx
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx 4; have hp5 : 0 ≤ x ^ 5 := pow_nonneg hx 5
  unfold xiWP3; rw [abs_le]; constructor <;> linarith only [hx, hp2, hp3, hp4, hp5, h1, h2, h3, h4]

private theorem xiWP4_poly_bd {x : ℝ} (hx : 0 ≤ x) : |xiWP4 x| ≤ 25000 * (1 + x ^ 6) := by
  have h1 : x ≤ 1 + x ^ 6 := by simpa using xi_pow_le_one_add_pow (k := 1) (d := 6) (by norm_num) hx
  have h2 : x ^ 2 ≤ 1 + x ^ 6 := xi_pow_le_one_add_pow (by norm_num) hx
  have h3 : x ^ 3 ≤ 1 + x ^ 6 := xi_pow_le_one_add_pow (by norm_num) hx
  have h4 : x ^ 4 ≤ 1 + x ^ 6 := xi_pow_le_one_add_pow (by norm_num) hx
  have h5 : x ^ 5 ≤ 1 + x ^ 6 := xi_pow_le_one_add_pow (by norm_num) hx
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx 4; have hp5 : 0 ≤ x ^ 5 := pow_nonneg hx 5; have hp6 : 0 ≤ x ^ 6 := pow_nonneg hx 6
  unfold xiWP4; rw [abs_le]; constructor <;> linarith only [hx, hp2, hp3, hp4, hp5, hp6, h1, h2, h3, h4, h5]

private theorem xi_hasDeriv_0 (u : ℝ) : HasDerivAt polyaKernelPhi (xiWSeries xiWP1 u) u := by
  have hQ : ∀ x : ℝ, (1 / 2 : ℝ) * xiWP0 x + 2 * x * ((8 * x - 6) - xiWP0 x) = xiWP1 x := fun x => by unfold xiWP0 xiWP1; ring
  exact (hasDerivAt_xiWSeries (P := xiWP0) (P' := fun x => 8 * x - 6) (C₁ := 20) (C₂ := 60) (d₁ := 2) (d₂ := 3)
    (by norm_num) (by norm_num)
    (fun x => (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 6)).congr_deriv (by simp; ring))
    (fun _ hx => xiWP0_poly_bd hx) (fun x hx => by rw [hQ x]; exact xiWP1_poly_bd hx) u).congr_deriv
    (by congr 1; ext x; exact hQ x)

private theorem xi_hasDeriv_1 (u : ℝ) : HasDerivAt (xiWSeries xiWP1) (xiWSeries xiWP2 u) u := by
  have hQ : ∀ x : ℝ, (1 / 2 : ℝ) * xiWP1 x + 2 * x * ((-15 + 60 * x - 24 * x ^ 2) - xiWP1 x) = xiWP2 x := fun x => by unfold xiWP1 xiWP2; ring
  exact (hasDerivAt_xiWSeries (P := xiWP1) (P' := fun x => -15 + 60 * x - 24 * x ^ 2) (C₁ := 60) (C₂ := 400) (d₁ := 3) (d₂ := 4)
    (by norm_num) (by norm_num)
    (fun x => ((((hasDerivAt_id x).const_mul (-15 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 30)).sub ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by simp; ring))
    (fun _ hx => xiWP1_poly_bd hx) (fun x hx => by rw [hQ x]; exact xiWP2_poly_bd hx) u).congr_deriv
    (by congr 1; ext x; exact hQ x)

private theorem xi_hasDeriv_2 (u : ℝ) : HasDerivAt (xiWSeries xiWP2) (xiWSeries xiWP3 u) u := by
  have hQ : ∀ x : ℝ, (1 / 2 : ℝ) * xiWP2 x + 2 * x * ((-(75 / 2 : ℝ) + 330 * x - 336 * x ^ 2 + 64 * x ^ 3) - xiWP2 x) = xiWP3 x := fun x => by unfold xiWP2 xiWP3; ring
  exact (hasDerivAt_xiWSeries (P := xiWP2) (P' := fun x => -(75 / 2 : ℝ) + 330 * x - 336 * x ^ 2 + 64 * x ^ 3)
    (C₁ := 400) (C₂ := 3000) (d₁ := 4) (d₂ := 5) (by norm_num) (by norm_num)
    (fun x => (((((hasDerivAt_id x).const_mul (-(75 / 2 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul 165)).sub ((hasDerivAt_pow 3 x).const_mul 112)).add ((hasDerivAt_pow 4 x).const_mul 16)).congr_deriv (by simp; ring))
    (fun _ hx => xiWP2_poly_bd hx) (fun x hx => by rw [hQ x]; exact xiWP3_poly_bd hx) u).congr_deriv
    (by congr 1; ext x; exact hQ x)

private theorem xi_hasDeriv_3 (u : ℝ) : HasDerivAt (xiWSeries xiWP3) (xiWSeries xiWP4 u) u := by
  have hQ : ∀ x : ℝ, (1 / 2 : ℝ) * xiWP3 x + 2 * x * ((-(375 / 4 : ℝ) + 1635 * x - 3174 * x ^ 2 + 1440 * x ^ 3 - 160 * x ^ 4) - xiWP3 x) = xiWP4 x := fun x => by unfold xiWP3 xiWP4; ring
  exact (hasDerivAt_xiWSeries (P := xiWP3) (P' := fun x => -(375 / 4 : ℝ) + 1635 * x - 3174 * x ^ 2 + 1440 * x ^ 3 - 160 * x ^ 4)
    (C₁ := 3000) (C₂ := 25000) (d₁ := 5) (d₂ := 6) (by norm_num) (by norm_num)
    (fun x => ((((((hasDerivAt_id x).const_mul (-(375 / 4 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1635 / 2))).sub ((hasDerivAt_pow 3 x).const_mul 1058)).add ((hasDerivAt_pow 4 x).const_mul 360)).sub ((hasDerivAt_pow 5 x).const_mul 32)).congr_deriv (by simp; ring))
    (fun _ hx => xiWP3_poly_bd hx) (fun x hx => by rw [hQ x]; exact xiWP4_poly_bd hx) u).congr_deriv
    (by congr 1; ext x; exact hQ x)

private theorem xi_env_0 (u : ℝ) (hu : 0 ≤ u) :
    |polyaKernelPhi u| ≤
      12 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      8 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      53 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by
  have h := abs_xiWSeries_exp_split (P := xiWP0) (A_tail := 53 / 4) (C := 20) (d := 2)
    (by norm_num) (by norm_num) (fun _ hx => xiWP0_poly_bd hx)
    (fun z hz => by
      have hp2 : 0 ≤ z ^ 2 := pow_nonneg hz 2
      have ht : |xiWP0 z| ≤ 6 * z + 4 * z ^ 2 := by unfold xiWP0; rw [abs_le]; constructor <;> linarith only [hz, hp2]
      have h1 := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h2 := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      norm_num at h1 h2
      have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(1 / 2 * z))).le
      have hexp : (6 * z + 4 * z ^ 2) * Real.exp (-(1 / 2 * z)) =
          6 * (z * Real.exp (-(1 / 2 * z))) + 4 * (z ^ 2 * Real.exp (-(1 / 2 * z))) := by ring
      linarith only [hm, hexp, h1, h2]) hu
  dsimp only at h; set x := Real.pi * Real.exp (2 * u); have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  have ht : |xiWP0 x| ≤ 6 * x + 4 * x ^ 2 := by unfold xiWP0; rw [abs_le]; constructor <;> linarith only [hx0, hp2]
  have h1 := xi_he_comb 1 u; have h2 := xi_he_comb 2 u; norm_num at h1 h2
  have h74 : Real.exp (-(7 / 4 * x)) = Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Real.exp (u / 2))) (Real.exp_pos (-x)).le
  have hrhs : 2 * Real.exp (u / 2) * (6 * x + 4 * x ^ 2) * Real.exp (-x) =
      12 * (Real.exp (u / 2) * x * Real.exp (-x)) + 8 * (Real.exp (u / 2) * x ^ 2 * Real.exp (-x)) := by ring
  dsimp only [x] at hrhs hm; rw [h1, h2] at hrhs; rw [h74] at h
  change |xiWSeries xiWP0 u| ≤ _; linarith only [h, hm, hrhs]

private theorem xi_env_1 (u : ℝ) (hu : 0 ≤ u) :
    |xiWSeries xiWP1 u| ≤
      30 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      60 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      16 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      649 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by
  have h := abs_xiWSeries_exp_split (P := xiWP1) (A_tail := 649 / 4) (C := 60) (d := 3)
    (by norm_num) (by norm_num) (fun _ hx => xiWP1_poly_bd hx)
    (fun z hz => by
      have hp2 : 0 ≤ z ^ 2 := pow_nonneg hz 2; have hp3 : 0 ≤ z ^ 3 := pow_nonneg hz 3
      have ht : |xiWP1 z| ≤ 15 * z + 30 * z ^ 2 + 8 * z ^ 3 := by unfold xiWP1; rw [abs_le]; constructor <;> linarith only [hz, hp2, hp3]
      have h1 := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h2 := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h3 := pow_mul_exp_neg_le_max 3 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      norm_num at h1 h2 h3
      have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(1 / 2 * z))).le
      have hexp : (15 * z + 30 * z ^ 2 + 8 * z ^ 3) * Real.exp (-(1 / 2 * z)) =
          15 * (z * Real.exp (-(1 / 2 * z))) + 30 * (z ^ 2 * Real.exp (-(1 / 2 * z))) + 8 * (z ^ 3 * Real.exp (-(1 / 2 * z))) := by ring
      linarith only [hm, hexp, h1, h2, h3]) hu
  dsimp only at h; set x := Real.pi * Real.exp (2 * u); have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have ht : |xiWP1 x| ≤ 15 * x + 30 * x ^ 2 + 8 * x ^ 3 := by unfold xiWP1; rw [abs_le]; constructor <;> linarith only [hx0, hp2, hp3]
  have h1 := xi_he_comb 1 u; have h2 := xi_he_comb 2 u; have h3 := xi_he_comb 3 u; norm_num at h1 h2 h3
  have h74 : Real.exp (-(7 / 4 * x)) = Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Real.exp (u / 2))) (Real.exp_pos (-x)).le
  have hrhs : 2 * Real.exp (u / 2) * (15 * x + 30 * x ^ 2 + 8 * x ^ 3) * Real.exp (-x) =
      30 * (Real.exp (u / 2) * x * Real.exp (-x)) + 60 * (Real.exp (u / 2) * x ^ 2 * Real.exp (-x)) +
      16 * (Real.exp (u / 2) * x ^ 3 * Real.exp (-x)) := by ring
  dsimp only [x] at hrhs hm; rw [h1, h2, h3] at hrhs; rw [h74] at h
  linarith only [h, hm, hrhs]

private theorem xi_env_2 (u : ℝ) (hu : 0 ≤ u) :
    |xiWSeries xiWP2 u| ≤
      75 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      330 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      224 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      32 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      11163 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by
  have h := abs_xiWSeries_exp_split (P := xiWP2) (A_tail := 11163 / 4) (C := 400) (d := 4)
    (by norm_num) (by norm_num) (fun _ hx => xiWP2_poly_bd hx)
    (fun z hz => by
      have hp2 : 0 ≤ z ^ 2 := pow_nonneg hz 2; have hp3 : 0 ≤ z ^ 3 := pow_nonneg hz 3; have hp4 : 0 ≤ z ^ 4 := pow_nonneg hz 4
      have ht : |xiWP2 z| ≤ 75 / 2 * z + 165 * z ^ 2 + 112 * z ^ 3 + 16 * z ^ 4 := by
        unfold xiWP2; rw [abs_le]; constructor <;> linarith only [hz, hp2, hp3, hp4]
      have h1 := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h2 := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h3 := pow_mul_exp_neg_le_max 3 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h4 := pow_mul_exp_neg_le_max 4 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      norm_num at h1 h2 h3 h4
      have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(1 / 2 * z))).le
      have hexp : (75 / 2 * z + 165 * z ^ 2 + 112 * z ^ 3 + 16 * z ^ 4) * Real.exp (-(1 / 2 * z)) =
          75 / 2 * (z * Real.exp (-(1 / 2 * z))) + 165 * (z ^ 2 * Real.exp (-(1 / 2 * z))) +
          112 * (z ^ 3 * Real.exp (-(1 / 2 * z))) + 16 * (z ^ 4 * Real.exp (-(1 / 2 * z))) := by ring
      linarith only [hm, hexp, h1, h2, h3, h4]) hu
  dsimp only at h; set x := Real.pi * Real.exp (2 * u); have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3; have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
  have ht : |xiWP2 x| ≤ 75 / 2 * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4 := by
    unfold xiWP2; rw [abs_le]; constructor <;> linarith only [hx0, hp2, hp3, hp4]
  have h1 := xi_he_comb 1 u; have h2 := xi_he_comb 2 u; have h3 := xi_he_comb 3 u; have h4 := xi_he_comb 4 u
  norm_num at h1 h2 h3 h4
  have h74 : Real.exp (-(7 / 4 * x)) = Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Real.exp (u / 2))) (Real.exp_pos (-x)).le
  have hrhs : 2 * Real.exp (u / 2) * (75 / 2 * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4) * Real.exp (-x) =
      75 * (Real.exp (u / 2) * x * Real.exp (-x)) + 330 * (Real.exp (u / 2) * x ^ 2 * Real.exp (-x)) +
      224 * (Real.exp (u / 2) * x ^ 3 * Real.exp (-x)) + 32 * (Real.exp (u / 2) * x ^ 4 * Real.exp (-x)) := by ring
  dsimp only [x] at hrhs hm; rw [h1, h2, h3, h4] at hrhs; rw [h74] at h
  linarith only [h, hm, hrhs]

private theorem xi_env_3 (u : ℝ) (hu : 0 ≤ u) :
    |xiWSeries xiWP3 u| ≤
      188 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      1635 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      2116 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      720 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      64 * Real.pi ^ 5 * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      247249 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by
  have h := abs_xiWSeries_exp_split (P := xiWP3) (A_tail := 247249 / 4) (C := 3000) (d := 5)
    (by norm_num) (by norm_num) (fun _ hx => xiWP3_poly_bd hx)
    (fun z hz => by
      have hp2 : 0 ≤ z ^ 2 := pow_nonneg hz 2; have hp3 : 0 ≤ z ^ 3 := pow_nonneg hz 3
      have hp4 : 0 ≤ z ^ 4 := pow_nonneg hz 4; have hp5 : 0 ≤ z ^ 5 := pow_nonneg hz 5
      have ht : |xiWP3 z| ≤ 375 / 4 * z + 1635 / 2 * z ^ 2 + 1058 * z ^ 3 + 360 * z ^ 4 + 32 * z ^ 5 := by
        unfold xiWP3; rw [abs_le]; constructor <;> linarith only [hz, hp2, hp3, hp4, hp5]
      have h1 := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h2 := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h3 := pow_mul_exp_neg_le_max 3 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h4 := pow_mul_exp_neg_le_max 4 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h5 := pow_mul_exp_neg_le_max 5 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      norm_num at h1 h2 h3 h4 h5
      have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(1 / 2 * z))).le
      have hexp : (375 / 4 * z + 1635 / 2 * z ^ 2 + 1058 * z ^ 3 + 360 * z ^ 4 + 32 * z ^ 5) * Real.exp (-(1 / 2 * z)) =
          375 / 4 * (z * Real.exp (-(1 / 2 * z))) + 1635 / 2 * (z ^ 2 * Real.exp (-(1 / 2 * z))) +
          1058 * (z ^ 3 * Real.exp (-(1 / 2 * z))) + 360 * (z ^ 4 * Real.exp (-(1 / 2 * z))) +
          32 * (z ^ 5 * Real.exp (-(1 / 2 * z))) := by ring
      linarith only [hm, hexp, h1, h2, h3, h4, h5]) hu
  dsimp only at h; set x := Real.pi * Real.exp (2 * u); have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4; have hp5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have ht : |xiWP3 x| ≤ 94 * x + 1635 / 2 * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5 := by
    unfold xiWP3; rw [abs_le]; constructor <;> linarith only [hx0, hp2, hp3, hp4, hp5]
  have h1 := xi_he_comb 1 u; have h2 := xi_he_comb 2 u; have h3 := xi_he_comb 3 u
  have h4 := xi_he_comb 4 u; have h5 := xi_he_comb 5 u; norm_num at h1 h2 h3 h4 h5
  have h74 : Real.exp (-(7 / 4 * x)) = Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Real.exp (u / 2))) (Real.exp_pos (-x)).le
  have hrhs : 2 * Real.exp (u / 2) * (94 * x + 1635 / 2 * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5) * Real.exp (-x) =
      188 * (Real.exp (u / 2) * x * Real.exp (-x)) + 1635 * (Real.exp (u / 2) * x ^ 2 * Real.exp (-x)) +
      2116 * (Real.exp (u / 2) * x ^ 3 * Real.exp (-x)) + 720 * (Real.exp (u / 2) * x ^ 4 * Real.exp (-x)) +
      64 * (Real.exp (u / 2) * x ^ 5 * Real.exp (-x)) := by ring
  dsimp only [x] at hrhs hm; rw [h1, h2, h3, h4, h5] at hrhs; rw [h74] at h
  linarith only [h, hm, hrhs]

private theorem xi_env_4 (u : ℝ) (hu : 0 ≤ u) :
    |xiWSeries xiWP4 u| ≤
      469 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      7733 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      17024 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      10352 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      2112 * Real.pi ^ 5 * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      128 * Real.pi ^ 6 * Real.exp ((25 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      6697879 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by
  have h := abs_xiWSeries_exp_split (P := xiWP4) (A_tail := 6697879 / 4) (C := 25000) (d := 6)
    (by norm_num) (by norm_num) (fun _ hx => xiWP4_poly_bd hx)
    (fun z hz => by
      have hp2 : 0 ≤ z ^ 2 := pow_nonneg hz 2; have hp3 : 0 ≤ z ^ 3 := pow_nonneg hz 3
      have hp4 : 0 ≤ z ^ 4 := pow_nonneg hz 4; have hp5 : 0 ≤ z ^ 5 := pow_nonneg hz 5; have hp6 : 0 ≤ z ^ 6 := pow_nonneg hz 6
      have ht : |xiWP4 z| ≤ 1875 / 8 * z + 15465 / 4 * z ^ 2 + 8512 * z ^ 3 + 5176 * z ^ 4 + 1056 * z ^ 5 + 64 * z ^ 6 := by
        unfold xiWP4; rw [abs_le]; constructor <;> linarith only [hz, hp2, hp3, hp4, hp5, hp6]
      have h1 := pow_mul_exp_neg_le_max 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h2 := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h3 := pow_mul_exp_neg_le_max 3 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h4 := pow_mul_exp_neg_le_max 4 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h5 := pow_mul_exp_neg_le_max 5 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      have h6 := pow_mul_exp_neg_le_max 6 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hz
      norm_num at h1 h2 h3 h4 h5 h6
      have hm := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(1 / 2 * z))).le
      have hexp : (1875 / 8 * z + 15465 / 4 * z ^ 2 + 8512 * z ^ 3 + 5176 * z ^ 4 + 1056 * z ^ 5 + 64 * z ^ 6) * Real.exp (-(1 / 2 * z)) =
          1875 / 8 * (z * Real.exp (-(1 / 2 * z))) + 15465 / 4 * (z ^ 2 * Real.exp (-(1 / 2 * z))) +
          8512 * (z ^ 3 * Real.exp (-(1 / 2 * z))) + 5176 * (z ^ 4 * Real.exp (-(1 / 2 * z))) +
          1056 * (z ^ 5 * Real.exp (-(1 / 2 * z))) + 64 * (z ^ 6 * Real.exp (-(1 / 2 * z))) := by ring
      linarith only [hm, hexp, h1, h2, h3, h4, h5, h6]) hu
  dsimp only at h; set x := Real.pi * Real.exp (2 * u); have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hp2 : 0 ≤ x ^ 2 := pow_nonneg hx0 2; have hp3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hp4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4; have hp5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5; have hp6 : 0 ≤ x ^ 6 := pow_nonneg hx0 6
  have ht : |xiWP4 x| ≤ 469 / 2 * x + 7733 / 2 * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6 := by
    unfold xiWP4; rw [abs_le]; constructor <;> linarith only [hx0, hp2, hp3, hp4, hp5, hp6]
  have h1 := xi_he_comb 1 u; have h2 := xi_he_comb 2 u; have h3 := xi_he_comb 3 u
  have h4 := xi_he_comb 4 u; have h5 := xi_he_comb 5 u; have h6 := xi_he_comb 6 u; norm_num at h1 h2 h3 h4 h5 h6
  have h74 : Real.exp (-(7 / 4 * x)) = Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) := by dsimp only [x]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * Real.exp (u / 2))) (Real.exp_pos (-x)).le
  have hrhs : 2 * Real.exp (u / 2) * (469 / 2 * x + 7733 / 2 * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6) * Real.exp (-x) =
      469 * (Real.exp (u / 2) * x * Real.exp (-x)) + 7733 * (Real.exp (u / 2) * x ^ 2 * Real.exp (-x)) +
      17024 * (Real.exp (u / 2) * x ^ 3 * Real.exp (-x)) + 10352 * (Real.exp (u / 2) * x ^ 4 * Real.exp (-x)) +
      2112 * (Real.exp (u / 2) * x ^ 5 * Real.exp (-x)) + 128 * (Real.exp (u / 2) * x ^ 6 * Real.exp (-x)) := by ring
  dsimp only [x] at hrhs hm; rw [h1, h2, h3, h4, h5, h6] at hrhs; rw [h74] at h
  linarith only [h, hm, hrhs]

/-- **Exact 4-Derivative Chain & `100%`-Exponent Envelopes for `polyaKernelPhi` on `[0, ∞)`:** -/
theorem xi_deriv4_exp_envelope :
    (∀ u : ℝ, HasDerivAt polyaKernelPhi (xiWSeries xiWP1 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiWSeries xiWP1) (xiWSeries xiWP2 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiWSeries xiWP2) (xiWSeries xiWP3 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiWSeries xiWP3) (xiWSeries xiWP4 u) u) ∧
    (∀ u : ℝ, 0 ≤ u → |polyaKernelPhi u| ≤
      12 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      8 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      53 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |xiWSeries xiWP1 u| ≤
      30 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      60 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      16 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      649 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |xiWSeries xiWP2 u| ≤
      75 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      330 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      224 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      32 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      11163 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |xiWSeries xiWP3 u| ≤
      188 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      1635 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      2116 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      720 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      64 * Real.pi ^ 5 * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      247249 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ∧
    (∀ u : ℝ, 0 ≤ u → |xiWSeries xiWP4 u| ≤
      469 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      7733 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      17024 * Real.pi ^ 3 * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      10352 * Real.pi ^ 4 * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      2112 * Real.pi ^ 5 * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      128 * Real.pi ^ 6 * Real.exp ((25 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) +
      6697879 * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) :=
  ⟨xi_hasDeriv_0, xi_hasDeriv_1, xi_hasDeriv_2, xi_hasDeriv_3,
   xi_env_0, xi_env_1, xi_env_2, xi_env_3, xi_env_4⟩

-- ============================================================================
-- SECTION 2: `B = 1.3` RIGHT TAIL (`≤ 10^{23}/P36`) & 3-TERM INNER SPLIT (`≤ 10^{19}/P36`)
-- ============================================================================

/-- Uniform right tail bound for `u^{2k} * polyaKernelPhi u` on `(13/10, ∞)` (`k ≤ 8`). -/
theorem xi_right_tail_bound36 {k : ℕ} (hk : k ≤ 8) :
    IntegrableOn (fun u : ℝ => u ^ (2 * k) * polyaKernelPhi u) (Set.Ioi (0 : ℝ)) ∧
    0 ≤ (∫ u in Set.Ioi (13 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ∧
    (∫ u in Set.Ioi (13 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ≤ (10 ^ 23 : ℝ) / (P36 : ℝ) := by
  have hint_k : IntegrableOn (fun u : ℝ => u ^ (2 * k) * polyaKernelPhi u) (Set.Ioi (0 : ℝ)) := by
    have hbd := xi_deriv4_exp_envelope.2.2.2.2.1
    set C0 : ℝ := 250 * (Nat.factorial (2 * k) : ℝ) * (2 : ℝ) ^ (2 * k)
    have hdom : IntegrableOn (fun u : ℝ => C0 * Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)).const_mul C0)
        (fun u _ => by simp only [neg_one_mul]) measurableSet_Ioi
    have hcont : Continuous (fun u : ℝ => u ^ (2 * k) * polyaKernelPhi u) :=
      (continuous_pow (2 * k)).mul (continuous_iff_continuousAt.mpr fun u => (xi_deriv4_exp_envelope.1 u).continuousAt)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hphi_pos : 0 ≤ polyaKernelPhi u := (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 _) hphi_pos)]
    have h1 := hbd u hu0; rw [abs_of_nonneg hphi_pos] at h1
    have he2 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hex1 : Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) ≤ Real.exp (-(3 / 2 * u)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have hex2 : Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) ≤ Real.exp (-(3 / 2 * u)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have hex3 : Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) ≤ Real.exp (-(3 / 2 * u)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have hp4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
    have hphi_e : polyaKernelPhi u ≤ 250 * Real.exp (-(3 / 2 * u)) := by
      have h12 : 12 * Real.pi * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) ≤ 48 * Real.exp (-(3 / 2 * u)) :=
        mul_le_mul (by linarith) hex1 (Real.exp_pos _).le (by norm_num)
      have h8 : 8 * Real.pi ^ 2 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) ≤ 128 * Real.exp (-(3 / 2 * u)) :=
        mul_le_mul (by linarith) hex2 (Real.exp_pos _).le (by norm_num)
      linarith [h1, hex3]
    have hpow : u ^ (2 * k) ≤ (Nat.factorial (2 * k) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.exp (u / 2) := by
      have hpe := Real.pow_div_factorial_le_exp (u / 2) (by linarith) (2 * k)
      rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), div_le_iff₀ (by positivity)] at hpe
      linarith
    have hsp : Real.exp (u / 2) * Real.exp (-(3 / 2 * u)) = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
    calc u ^ (2 * k) * polyaKernelPhi u
        ≤ ((Nat.factorial (2 * k) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.exp (u / 2)) * (250 * Real.exp (-(3 / 2 * u))) :=
          mul_le_mul hpow hphi_e hphi_pos (by positivity)
      _ = C0 * (Real.exp (u / 2) * Real.exp (-(3 / 2 * u))) := by dsimp only [C0]; ring
      _ = C0 * Real.exp (-u) := by rw [hsp]
  have htail_nn : 0 ≤ ∫ u in Set.Ioi (13 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
  have htail_le : (∫ u in Set.Ioi (13 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ≤ (10 ^ 23 : ℝ) / (P36 : ℝ) := by
    have he13_ge : (1339 / 100 : ℝ) ≤ Real.exp (2 * (13 / 10 : ℝ)) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10) 9
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add] at hs
      norm_num at hs
      have hsq : Real.exp (2 * (13 / 10 : ℝ)) = (Real.exp (13 / 10 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      rw [hsq]; exact (by norm_num : (1339 / 100 : ℝ) ≤ (366 / 100) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    have he65_le : Real.exp (13 / 20 : ℝ) ≤ 2 := by
      have hbd := Real.exp_bound (x := (13 / 20 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 6) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add] at hbd
      have h1 := (abs_le.mp hbd).2; rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 20)] at h1; norm_num at h1; linarith
    have he214_le : Real.exp (-(21 / 4 : ℝ)) ≤ 6 / 1000 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 8) 10
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add] at hs
      norm_num at hs
      have hsq : Real.exp (21 / 4 : ℝ) = (Real.exp (21 / 8 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      have hge : (1000 / 6 : ℝ) ≤ Real.exp (21 / 4 : ℝ) := by
        rw [hsq]; exact (by norm_num : (1000 / 6 : ℝ) ≤ (137 / 10) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
    have hdom_tail : ∀ u ∈ Set.Ioi (13 / 10 : ℝ),
        u ^ (2 * k) * polyaKernelPhi u ≤ (23584 * Real.exp (-36)) * Real.exp (-56 * (u - 13 / 10)) := fun u hu => by
      have hu_ge : (13 / 10 : ℝ) ≤ u := (Set.mem_Ioi.mp hu).le
      set t := u - 13 / 10
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have hu_eq : u = 13 / 10 + t := by dsimp only [t]; ring
      have hu_le : u ≤ (13 / 10 : ℝ) * Real.exp t := by have := Real.add_one_le_exp t; nlinarith
      have hpow_le : u ^ (2 * k) ≤ 67 * Real.exp (16 * t) := by
        have h1 : u ^ (2 * k) ≤ ((13 / 10 : ℝ) * Real.exp t) ^ (2 * k) := pow_le_pow_left₀ (by linarith) hu_le (2 * k)
        rw [mul_pow, ← Real.exp_natCast_mul] at h1
        have h13 : (13 / 10 : ℝ) ^ (2 * k) ≤ (13 / 10 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) (by linarith)
        have h13n : (13 / 10 : ℝ) ^ 16 ≤ 67 := by norm_num
        have hk16 : ((2 * k : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (by linarith : 2 * k ≤ 16)
        have hex : Real.exp (((2 * k : ℕ) : ℝ) * t) ≤ Real.exp (16 * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk16 ht0)
        exact h1.trans (mul_le_mul (h13.trans h13n) hex (Real.exp_pos _).le (by norm_num))
      have he12_le : Real.exp (u / 2) ≤ 2 * Real.exp (t / 2) := by
        rw [hu_eq, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by convert he65_le using 2; norm_num) (Real.exp_pos _).le
      have hx1_ge : (42 : ℝ) * (1 + 2 * t) ≤ Real.pi * Real.exp (2 * u) := by
        conv_rhs => rw [hu_eq, mul_add, Real.exp_add]
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : (42 : ℝ) ≤ Real.pi * Real.exp (2 * (13 / 10 : ℝ)) := by nlinarith [Real.pi_gt_d4]
        have h3 : Real.pi * (Real.exp (2 * (13 / 10 : ℝ)) * Real.exp (2 * t)) = (Real.pi * Real.exp (2 * (13 / 10 : ℝ))) * Real.exp (2 * t) := by ring
        rw [h3]; exact mul_le_mul h2 h1 (by linarith) (by positivity)
      have hphi_ub : polyaKernelPhi u ≤ 2 * Real.exp (u / 2) * (88 * Real.exp (-36) * Real.exp (-73 * t)) := by
        have hq : Summable (fun m : ℕ => (44 * Real.exp (-36) * Real.exp (-73 * t)) * (1 / 2 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hle_m : ∀ m : ℕ, ‖(4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            (44 * Real.exp (-36) * Real.exp (-73 * t)) * (1 / 2 : ℝ) ^ m := fun m => by
          set xm := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
          have hxm_ge : (42 : ℝ) ≤ xm := by
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              nlinarith
            dsimp only [xm]; nlinarith [hx1_ge]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.exp_pos _).le)]
          have hsplit : Real.exp (-xm) = Real.exp (-(xm / 8)) * Real.exp (-(7 / 8 * xm)) := by rw [← Real.exp_add]; congr 1; ring
          have hA : xm ^ 2 * Real.exp (-(xm / 8)) ≤ 11 := by
            have hanti := DirichletCharTuranEngine.pow_mul_exp_neg_antitone 2 (a := (21 / 4 : ℝ)) (z := xm / 8) (by norm_num) (by linarith)
            have hconv : xm ^ 2 * Real.exp (-(xm / 8)) = 64 * ((xm / 8) ^ 2 * Real.exp (-(xm / 8))) := by ring
            rw [hconv]
            exact (mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left he214_le (by norm_num))) (by norm_num)).trans (by norm_num)
          have hE : Real.exp (-(7 / 8 * xm)) ≤ Real.exp (-36) * Real.exp (-73 * t) * (1 / 2 : ℝ) ^ m := by
            have hsq : 1 + 3 * (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have hN : 1 + 3 * m ≤ (m + 1) ^ 2 := by cases m with | zero => norm_num | succ m' => nlinarith
              exact_mod_cast hN
            have hlb : 36 + 73 * t + 10 * (m : ℝ) ≤ 7 / 8 * xm := by
              dsimp only [xm]
              have hmul : 42 * (1 + 2 * t) * (1 + 3 * (m : ℝ)) ≤ (Real.pi * Real.exp (2 * u)) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul hx1_ge hsq (by positivity) (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have h1 : Real.exp (-(7 / 8 * xm)) ≤ Real.exp (-36) * Real.exp (-73 * t) * (Real.exp (-10)) ^ m := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            have h10 : Real.exp (-10) ≤ 1 / 2 := (exp_neg_le_pow 10 le_rfl).trans (by norm_num)
            exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h10 m) (by positivity))
          calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
              ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
            _ = 4 * (xm ^ 2 * Real.exp (-(xm / 8))) * Real.exp (-(7 / 8 * xm)) := by rw [hsplit]; ring
            _ ≤ 4 * 11 * (Real.exp (-36) * Real.exp (-73 * t) * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (Real.exp_pos _).le (by norm_num)
            _ = (44 * Real.exp (-36) * Real.exp (-73 * t)) * (1 / 2 : ℝ) ^ m := by ring
        have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
        have hsum_le : (∑' m : ℕ, (4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) ≤
            88 * Real.exp (-36) * Real.exp (-73 * t) := by
          refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsm).trans
            ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_))
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          nlinarith [Real.exp_pos (-36 : ℝ), Real.exp_pos (-73 * t)]
        unfold polyaKernelPhi polyaTerm
        have hfac : (∑' m : ℕ, 2 * Real.exp (u / 2) *
            (4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
              6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) =
            2 * Real.exp (u / 2) * ∑' m : ℕ, (4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
              6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := by
          rw [← tsum_mul_left]; refine tsum_congr fun m => by ring
        rw [hfac]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      calc u ^ (2 * k) * polyaKernelPhi u
          ≤ (67 * Real.exp (16 * t)) * (2 * (2 * Real.exp (t / 2)) * (88 * Real.exp (-36) * Real.exp (-73 * t))) :=
            mul_le_mul hpow_le (hphi_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he12_le (by norm_num)) (by positivity)))
              (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le (by positivity)
        _ = (23584 * Real.exp (-36)) * (Real.exp (16 * t) * Real.exp (t / 2) * Real.exp (-73 * t)) := by ring
        _ ≤ (23584 * Real.exp (-36)) * Real.exp (-56 * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hint_dom : IntegrableOn (fun u : ℝ => (23584 * Real.exp (-36)) * Real.exp (-56 * (u - 13 / 10))) (Set.Ioi (13 / 10)) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := (-56 : ℝ)) (by norm_num) (13 / 10 : ℝ)).const_mul
        ((23584 * Real.exp (-36)) * Real.exp (56 * (13 / 10)))
      exact IntegrableOn.congr_fun h1 (fun u _ => by rw [mul_assoc (23584 * Real.exp (-36)), ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have heval : (∫ u in Set.Ioi (13 / 10 : ℝ), (23584 * Real.exp (-36)) * Real.exp (-56 * (u - 13 / 10))) =
        (23584 * Real.exp (-36)) / 56 := by
      have hcongr : Set.EqOn (fun u : ℝ => (23584 * Real.exp (-36)) * Real.exp (-56 * (u - 13 / 10)))
          (fun u : ℝ => ((23584 * Real.exp (-36)) * Real.exp (56 * (13 / 10))) * Real.exp (-56 * u)) (Set.Ioi (13 / 10)) :=
        fun u _ => by dsimp only; rw [mul_assoc (23584 * Real.exp (-36)), ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-56 : ℝ) < 0) (13 / 10 : ℝ)]
      have hcan : Real.exp (56 * (13 / 10)) * Real.exp (-56 * (13 / 10)) = 1 := by rw [← Real.exp_add]; norm_num
      have h1 : (23584 * Real.exp (-36) * Real.exp (56 * (13 / 10))) * (-Real.exp (-56 * (13 / 10)) / -56) =
          (23584 * Real.exp (-36)) * (Real.exp (56 * (13 / 10)) * Real.exp (-56 * (13 / 10))) / 56 := by ring
      rw [h1, hcan, mul_one]
    have hle := setIntegral_mono_on (hint_k.mono_set (Set.Ioi_subset_Ioi (by norm_num))) hint_dom measurableSet_Ioi hdom_tail
    rw [heval] at hle
    have h6 : (1000 / 2718 : ℝ) ^ 6 ≤ 2481 / 1000000 := by norm_num
    have he36 : Real.exp (-36) ≤ (2481 / 1000000 : ℝ) ^ 6 := by
      refine (exp_neg_le_pow 36 le_rfl).trans ?_
      rw [show (36 : ℕ) = 6 * 6 from rfl, pow_mul]; exact pow_le_pow_left₀ (by positivity) h6 6
    have hnum : (23584 * (2481 / 1000000 : ℝ) ^ 6) / 56 ≤ (10 ^ 23 : ℝ) / (P36 : ℝ) := by unfold P36; norm_num
    exact hle.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he36 (by norm_num)) (by norm_num)).trans hnum)
  exact ⟨hint_k, htail_nn, htail_le⟩

/-- 3-term inner-series split for `polyaKernelPhi` at `P36`: `m = 1, 2, 3` exact + `m ≥ 4` tail `≤ 10^{19}/P36`. -/
theorem xi_inner_series_split36 {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi * Real.exp (2 * u)
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ (10 ^ 19 : ℝ) / (P36 : ℝ) ∧
      polyaKernelPhi u = 2 * Real.exp (u / 2) *
        ((4 * x ^ 2 - 6 * x) * Real.exp (-x) +
         (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) +
         (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) + r) := by
  dsimp only; set x := Real.pi * Real.exp (2 * u)
  have hS := (xiWSeries_summable_and_ball (P := xiWP0) (C := 20) (d := 2) (by norm_num)
    (fun _ ht => xiWP0_poly_bd ht) u).1 u
  have hS_in : Summable (fun m : ℕ =>
      (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x))) := by
    have h1 := hS.mul_left (1 / (2 * Real.exp (u / 2)))
    refine h1.congr fun m => ?_
    unfold xiWP0; dsimp only [x]
    have hexp : Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * Real.exp (2 * u)) := by ring
    rw [hexp]; field_simp [(Real.exp_pos (u / 2)).ne']
  have hphi_eq : polyaKernelPhi u = 2 * Real.exp (u / 2) *
      ∑' m : ℕ, (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x)) := by
    unfold polyaKernelPhi polyaTerm; rw [← tsum_mul_left]; refine tsum_congr fun m => ?_; dsimp only [x]; ring_nf
  rw [← hS_in.sum_add_tsum_nat_add 3] at hphi_eq
  set r := ∑' m : ℕ, (4 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) *
    Real.exp (-(((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x))
  have hx_ge : (31415 / 10000 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  refine ⟨r, ?_, ?_, ?_⟩
  · refine tsum_nonneg fun m => ?_
    have hm1 : (1 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 3)
      nlinarith
    have hxm : 3 ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x := by nlinarith
    exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
  · have he628 : Real.exp (-(628 / 100 : ℝ)) ≤ 1 / 529 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 314 / 100) 12
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add] at hs
      norm_num at hs
      have hsq : Real.exp (628 / 100 : ℝ) = (Real.exp (314 / 100 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      have hge : (529 : ℝ) ≤ Real.exp (628 / 100 : ℝ) := by
        rw [hsq]; exact (by norm_num : (529 : ℝ) ≤ 23 ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
    have hq : Summable (fun m : ℕ => (20 * Real.exp (-43)) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, (4 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤ (20 * Real.exp (-43)) * (1 / 2 : ℝ) ^ m := fun m => by
      set xm := ((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x
      have hsq : 16 + 8 * (m : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hxm_ge : (5026 / 100 : ℝ) ≤ xm := by dsimp only [xm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hsplit : Real.exp (-xm) = Real.exp (-(xm / 8)) * Real.exp (-(7 / 8 * xm)) := by rw [← Real.exp_add]; congr 1; ring
      have hA : xm ^ 2 * Real.exp (-(xm / 8)) ≤ 5 := by
        have hanti := DirichletCharTuranEngine.pow_mul_exp_neg_antitone 2 (a := (628 / 100 : ℝ)) (z := xm / 8) (by norm_num) (by linarith)
        have hconv : xm ^ 2 * Real.exp (-(xm / 8)) = 64 * ((xm / 8) ^ 2 * Real.exp (-(xm / 8))) := by ring
        rw [hconv]
        exact (mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left he628 (by norm_num))) (by norm_num)).trans (by norm_num)
      have hE : Real.exp (-(7 / 8 * xm)) ≤ Real.exp (-43) * (1 / 2 : ℝ) ^ m := by
        have hlb : 43 + 10 * (m : ℝ) ≤ 7 / 8 * xm := by
          dsimp only [xm]
          have hmul : (16 + 8 * (m : ℝ)) * (31415 / 10000 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x :=
            mul_le_mul hsq hx_ge (by norm_num) (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-(7 / 8 * xm)) ≤ Real.exp (-43) * (Real.exp (-10)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h10 : Real.exp (-10) ≤ 1 / 2 := (exp_neg_le_pow 10 le_rfl).trans (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h10 m) (Real.exp_pos _).le)
      calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
          ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
        _ = 4 * (xm ^ 2 * Real.exp (-(xm / 8))) * Real.exp (-(7 / 8 * xm)) := by rw [hsplit]; ring
        _ ≤ 4 * 5 * (Real.exp (-43) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (Real.exp_pos _).le (by norm_num)
        _ = (20 * Real.exp (-43)) * (1 / 2 : ℝ) ^ m := by ring
    have hS_tail : Summable (fun m : ℕ => (4 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 -
        6 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) * Real.exp (-(((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x))) :=
      (summable_nat_add_iff 3).mpr hS_in
    refine (Summable.tsum_le_tsum hle_m hS_tail hq).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h7 : (1000 / 2718 : ℝ) ^ 7 ≤ 913 / 1000000 := by norm_num
    have he43 : Real.exp (-43) ≤ (913 / 1000000 : ℝ) ^ 6 * (1000 / 2718 : ℝ) := by
      refine (exp_neg_le_pow 43 le_rfl).trans ?_
      rw [show (43 : ℕ) = 7 * 6 + 1 from rfl, pow_add, pow_mul, pow_one]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7 6) (by positivity)
    have hnum : (20 * ((913 / 1000000 : ℝ) ^ 6 * (1000 / 2718 : ℝ))) * (1 - 1 / 2)⁻¹ ≤ (10 ^ 19 : ℝ) / (P36 : ℝ) := by
      unfold P36; norm_num
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he43 (by norm_num)) (by norm_num)).trans hnum
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast; ring_nf

end

#print axioms xi_deriv4_exp_envelope
#print axioms xi_right_tail_bound36
#print axioms xi_inner_series_split36

end ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
