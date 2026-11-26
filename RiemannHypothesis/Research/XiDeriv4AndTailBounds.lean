module

public import RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
public import RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine

@[expose] public section

-- ============================================================================
-- `ξ(s)` DERIVATIVE CHAIN, SIMPSON ERROR (`N = 75, B = 0.90`), TAIL & SPLIT
-- ============================================================================

/-- Certified 4th-derivative envelope constants `M_4(k)` for `u^{2k} * polyaKernelPhi u` on `[0, 0.90]`. -/
def xiM4 (k : ℕ) : ℝ :=
  match k with | 0 => 270000 | 1 => 350000 | 2 => 445000 | _ => 560000

private noncomputable def xiPolySeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' m : ℕ, 2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

private theorem xiPolySeries_summable_and_ball {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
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

private theorem hasDerivAt_xiPolySeries {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (xiPolySeries P)
      (xiPolySeries (fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (xiPolySeries_summable_and_ball hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, _, hbd⟩ := (xiPolySeries_summable_and_ball hC₂ hQ_bd u₀).2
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

private theorem abs_xiPolySeries_le {P : ℝ → ℝ} {A0 A1 : ℝ} (_hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP_poly : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d))
    (hbd0 : ∀ x : ℝ, 0 ≤ x → |P x| * Real.exp (-x) ≤ A0)
    (hbd1 : ∀ x : ℝ, 0 ≤ x → |P x| * Real.exp (-(4 / 5 * x)) ≤ A1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (9 / 10)) :
    |xiPolySeries P u| ≤ (314 / 100 : ℝ) * A0 + (314 / 100 : ℝ) * (9 / 100 : ℝ) * A1 := by
  have hS := (xiPolySeries_summable_and_ball hC hP_poly u).1 u
  have he12 : Real.exp (u / 2) ≤ 157 / 100 :=
    (Real.exp_le_exp.mpr (by linarith [hu.2])).trans exp_9div20_le
  have h2e : 2 * Real.exp (u / 2) ≤ 314 / 100 := by linarith
  unfold xiPolySeries
  rw [hS.tsum_eq_zero_add]
  have ht0 : |2 * Real.exp (u / 2) * P (Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤ (314 / 100 : ℝ) * A0 := by
    set x0 := Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul h2e (hbd0 x0 (by dsimp only [x0]; positivity)) (by positivity) (by norm_num)
  have htail : |∑' m : ℕ, 2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))| ≤
      (314 / 100 : ℝ) * (9 / 100 : ℝ) * A1 := by
    have hq : Summable (fun m : ℕ => ((314 / 100 : ℝ) * A1 * (82 / 1000)) * (82 / 1000 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        ((314 / 100 : ℝ) * A1 * (82 / 1000)) * (82 / 1000 : ℝ) ^ m := fun m => by
      set xm := Real.pi * ((m + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
      have hxm : 0 ≤ xm := by dsimp only [xm]; positivity
      have hsplit : Real.exp (-xm) = Real.exp (-(4 / 5 * xm)) * Real.exp (-(1 / 5 * xm)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_m : Real.exp (-(1 / 5 * xm)) ≤ (82 / 1000 : ℝ) * (82 / 1000 : ℝ) ^ m := by
        have hsq : 4 + 4 * (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hpe : (314 / 100 : ℝ) ≤ Real.pi * Real.exp (2 * u) := by
          nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith [hu.1])]
        have hlb : (251 / 100 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ 1 / 5 * xm := by
          have hmul : (314 / 100 : ℝ) * (4 + 4 * (m : ℝ)) ≤ (Real.pi * Real.exp (2 * u)) * ((m + 2 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul hpe hsq (by positivity) (by positivity)
          dsimp only [xm]; push_cast at hmul ⊢; linarith
        have h1 : Real.exp (-(1 / 5 * xm)) ≤ (Real.exp (-(251 / 100 : ℝ))) ^ (m + 1) := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)
        have h251 : Real.exp (-(251 / 100 : ℝ)) ≤ 82 / 1000 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 251 / 100) 8
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs
          have hge : (1000 / 82 : ℝ) ≤ Real.exp (251 / 100 : ℝ) := by linarith
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
        exact h1.trans ((pow_le_pow_left₀ (Real.exp_pos _).le h251 (m + 1)).trans_eq (by rw [pow_succ, mul_comm]))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.exp (u / 2) * |P xm| * Real.exp (-xm)
          = (2 * Real.exp (u / 2)) * (|P xm| * Real.exp (-(4 / 5 * xm))) * Real.exp (-(1 / 5 * xm)) := by rw [hsplit]; ring
        _ ≤ (314 / 100 : ℝ) * A1 * ((82 / 1000 : ℝ) * (82 / 1000 : ℝ) ^ m) :=
            mul_le_mul (mul_le_mul h2e (hbd1 xm hxm) (by positivity) (by norm_num)) he_m (Real.exp_pos _).le (by positivity)
        _ = ((314 / 100 : ℝ) * A1 * (82 / 1000)) * (82 / 1000 : ℝ) ^ m := by ring
    rw [← Real.norm_eq_abs]
    have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; nlinarith [hA1]
  exact (abs_add_le _ _).trans (add_le_add ht0 htail)

private noncomputable def xiQ0 (x : ℝ) : ℝ := 4 * x ^ 2 - 6 * x
private noncomputable def xiQ1 (x : ℝ) : ℝ := -15 * x + 30 * x ^ 2 - 8 * x ^ 3
private noncomputable def xiQ2 (x : ℝ) : ℝ := -(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4
private noncomputable def xiQ3 (x : ℝ) : ℝ := -(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5
private noncomputable def xiQ4 (x : ℝ) : ℝ := -(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6

private theorem xi_deriv4_chain :
    (∀ u : ℝ, HasDerivAt polyaKernelPhi (xiPolySeries xiQ1 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiPolySeries xiQ1) (xiPolySeries xiQ2 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiPolySeries xiQ2) (xiPolySeries xiQ3 u) u) ∧
    (∀ u : ℝ, HasDerivAt (xiPolySeries xiQ3) (xiPolySeries xiQ4 u) u) := by
  have hpoly_bd : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ^ d ≤ 1 + x ^ (d + 1) := fun d x hx => by
    rcases le_or_gt x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx (d + 1)])
    · rw [pow_succ]; nlinarith [pow_nonneg hx d]
  have hphi_eq : polyaKernelPhi = xiPolySeries xiQ0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; rw [hphi_eq]
    have h := hasDerivAt_xiPolySeries (P := xiQ0) (P' := fun x => 8 * x - 6) (C₁ := 20) (C₂ := 60) (d₁ := 2) (d₂ := 3)
      (by norm_num) (by norm_num)
      (fun x => (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 6)).congr_deriv (by simp; ring))
      (fun x hx => by unfold xiQ0; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by
        unfold xiQ0; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]) u
    exact h.congr_deriv (by congr 1; ext x; unfold xiQ0 xiQ1; ring)
  · intro u
    have h := hasDerivAt_xiPolySeries (P := xiQ1) (P' := fun x => -15 + 60 * x - 24 * x ^ 2) (C₁ := 60) (C₂ := 400) (d₁ := 3) (d₂ := 4)
      (by norm_num) (by norm_num)
      (fun x => ((((hasDerivAt_id x).const_mul (-15 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 30)).sub
        ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by simp; ring))
      (fun x hx => by
        unfold xiQ1; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by
        unfold xiQ1; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]) u
    exact h.congr_deriv (by congr 1; ext x; unfold xiQ1 xiQ2; ring)
  · intro u
    have h := hasDerivAt_xiPolySeries (P := xiQ2) (P' := fun x => -(75 / 2 : ℝ) + 330 * x - 336 * x ^ 2 + 64 * x ^ 3)
      (C₁ := 400) (C₂ := 3000) (d₁ := 4) (d₂ := 5) (by norm_num) (by norm_num)
      (fun x => (((((hasDerivAt_id x).const_mul (-(75 / 2 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul 165)).sub
        ((hasDerivAt_pow 3 x).const_mul 112)).add ((hasDerivAt_pow 4 x).const_mul 16)).congr_deriv (by simp; ring))
      (fun x hx => by
        unfold xiQ2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4])
      (fun x hx => by
        unfold xiQ2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; have h4 := hpoly_bd 4 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]) u
    exact h.congr_deriv (by congr 1; ext x; unfold xiQ2 xiQ3; ring)
  · intro u
    have h := hasDerivAt_xiPolySeries (P := xiQ3) (P' := fun x => -(375 / 4 : ℝ) + 1635 * x - 3174 * x ^ 2 + 1440 * x ^ 3 - 160 * x ^ 4)
      (C₁ := 3000) (C₂ := 25000) (d₁ := 5) (d₂ := 6) (by norm_num) (by norm_num)
      (fun x => ((((((hasDerivAt_id x).const_mul (-(375 / 4 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1635 / 2))).sub
        ((hasDerivAt_pow 3 x).const_mul 1058)).add ((hasDerivAt_pow 4 x).const_mul 360)).sub
        ((hasDerivAt_pow 5 x).const_mul 32)).congr_deriv (by simp; ring))
      (fun x hx => by
        unfold xiQ3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; have h4 := hpoly_bd 4 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5])
      (fun x hx => by
        unfold xiQ3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx
        have h4 := hpoly_bd 4 x hx; have h5 := hpoly_bd 5 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]) u
    exact h.congr_deriv (by congr 1; ext x; unfold xiQ3 xiQ4; ring)

private theorem xi_deriv4_uniform_bounds :
    (∀ u ∈ Set.Icc (0 : ℝ) (9 / 10), |polyaKernelPhi u| ≤ 155 / 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (9 / 10), |xiPolySeries xiQ1 u| ≤ 1172 / 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (9 / 10), |xiPolySeries xiQ2 u| ≤ 1212) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (9 / 10), |xiPolySeries xiQ3 u| ≤ 16130) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (9 / 10), |xiPolySeries xiQ4 u| ≤ 263400) := by
  have hpoly_bd : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x ^ d ≤ 1 + x ^ (d + 1) := fun d x hx => by
    rcases le_or_gt x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (by linarith [pow_nonneg hx (d + 1)])
    · rw [pow_succ]; nlinarith [pow_nonneg hx d]
  have hxpow : ∀ (d : ℕ) (c x : ℝ), 1 ≤ d → 0 < c → 0 ≤ x →
      x ^ d * Real.exp (-(c * x)) ≤ ((d : ℝ) / (c * (2718 / 1000 : ℝ))) ^ d := fun d c x hd hc hx =>
    pow_mul_exp_neg_le_max d hd hc hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; change |xiPolySeries xiQ0 u| ≤ _
    refine (abs_xiPolySeries_le (A0 := 438 / 100) (A1 := 615 / 100) (C := 20) (d := 2)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by unfold xiQ0; rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by
        unfold xiQ0
        have htri : |4 * x ^ 2 - 6 * x| ≤ 6 * x + 4 * x ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx; norm_num at h1 h2
        calc |4 * x ^ 2 - 6 * x| * Real.exp (-x) ≤ (6 * x + 4 * x ^ 2) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 6 * (x * Real.exp (-x)) + 4 * (x ^ 2 * Real.exp (-x)) := by ring
          _ ≤ 438 / 100 := by linarith)
      (fun x hx => by
        unfold xiQ0
        have htri : |4 * x ^ 2 - 6 * x| ≤ 6 * x + 4 * x ^ 2 := by rw [abs_le]; constructor <;> nlinarith
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2
        calc |4 * x ^ 2 - 6 * x| * Real.exp (-(4 / 5 * x)) ≤ (6 * x + 4 * x ^ 2) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 6 * (x * Real.exp (-(4 / 5 * x))) + 4 * (x ^ 2 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 615 / 100 := by linarith) hu).trans (by norm_num)
  · intro u hu
    refine (abs_xiPolySeries_le (A0 := 3252 / 100) (A1 := 5329 / 100) (C := 60) (d := 3)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by unfold xiQ1; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3])
      (fun x hx => by
        unfold xiQ1
        have htri : |-15 * x + 30 * x ^ 2 - 8 * x ^ 3| ≤ 15 * x + 30 * x ^ 2 + 8 * x ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3
        calc |-15 * x + 30 * x ^ 2 - 8 * x ^ 3| * Real.exp (-x) ≤ (15 * x + 30 * x ^ 2 + 8 * x ^ 3) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 15 * (x * Real.exp (-x)) + 30 * (x ^ 2 * Real.exp (-x)) + 8 * (x ^ 3 * Real.exp (-x)) := by ring
          _ ≤ 3252 / 100 := by linarith)
      (fun x hx => by
        unfold xiQ1
        have htri : |-15 * x + 30 * x ^ 2 - 8 * x ^ 3| ≤ 15 * x + 30 * x ^ 2 + 8 * x ^ 3 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3
        calc |-15 * x + 30 * x ^ 2 - 8 * x ^ 3| * Real.exp (-(4 / 5 * x)) ≤ (15 * x + 30 * x ^ 2 + 8 * x ^ 3) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 15 * (x * Real.exp (-(4 / 5 * x))) + 30 * (x ^ 2 * Real.exp (-(4 / 5 * x))) + 8 * (x ^ 3 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 5329 / 100 := by linarith) hu).trans (by norm_num)
  · intro u hu
    refine (abs_xiPolySeries_le (A0 := 3288 / 10) (A1 := 6343 / 10) (C := 400) (d := 4)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by unfold xiQ2; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4])
      (fun x hx => by
        unfold xiQ2
        have htri : |-(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4| ≤
            (75 / 2 : ℝ) * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; have h4 := hxpow 4 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3 h4
        calc |-(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4| * Real.exp (-x)
            ≤ ((75 / 2 : ℝ) * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 75 / 2 * (x * Real.exp (-x)) + 165 * (x ^ 2 * Real.exp (-x)) +
                112 * (x ^ 3 * Real.exp (-x)) + 16 * (x ^ 4 * Real.exp (-x)) := by ring
          _ ≤ 3288 / 10 := by linarith)
      (fun x hx => by
        unfold xiQ2
        have htri : |-(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4| ≤
            (75 / 2 : ℝ) * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; have h4 := hxpow 4 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3 h4
        calc |-(75 / 2 : ℝ) * x + 165 * x ^ 2 - 112 * x ^ 3 + 16 * x ^ 4| * Real.exp (-(4 / 5 * x))
            ≤ ((75 / 2 : ℝ) * x + 165 * x ^ 2 + 112 * x ^ 3 + 16 * x ^ 4) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 75 / 2 * (x * Real.exp (-(4 / 5 * x))) + 165 * (x ^ 2 * Real.exp (-(4 / 5 * x))) +
                112 * (x ^ 3 * Real.exp (-(4 / 5 * x))) + 16 * (x ^ 4 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 6343 / 10 := by linarith) hu).trans (by norm_num)
  · intro u hu
    refine (abs_xiPolySeries_le (A0 := 4263) (A1 := 9694) (C := 3000) (d := 5)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by unfold xiQ3; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx; have h4 := hpoly_bd 4 x hx; rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5])
      (fun x hx => by
        unfold xiQ3
        have htri : |-(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5| ≤
            (375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; have h4 := hxpow 4 1 x (by norm_num) one_pos hx
        have h5 := hxpow 5 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3 h4 h5
        calc |-(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5| * Real.exp (-x)
            ≤ ((375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 375 / 4 * (x * Real.exp (-x)) + 1635 / 2 * (x ^ 2 * Real.exp (-x)) + 1058 * (x ^ 3 * Real.exp (-x)) +
                360 * (x ^ 4 * Real.exp (-x)) + 32 * (x ^ 5 * Real.exp (-x)) := by ring
          _ ≤ 4263 := by linarith)
      (fun x hx => by
        unfold xiQ3
        have htri : |-(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5| ≤
            (375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; have h4 := hxpow 4 (4 / 5) x (by norm_num) (by norm_num) hx
        have h5 := hxpow 5 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3 h4 h5
        calc |-(375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 - 1058 * x ^ 3 + 360 * x ^ 4 - 32 * x ^ 5| * Real.exp (-(4 / 5 * x))
            ≤ ((375 / 4 : ℝ) * x + (1635 / 2 : ℝ) * x ^ 2 + 1058 * x ^ 3 + 360 * x ^ 4 + 32 * x ^ 5) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 375 / 4 * (x * Real.exp (-(4 / 5 * x))) + 1635 / 2 * (x ^ 2 * Real.exp (-(4 / 5 * x))) +
                1058 * (x ^ 3 * Real.exp (-(4 / 5 * x))) + 360 * (x ^ 4 * Real.exp (-(4 / 5 * x))) +
                32 * (x ^ 5 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 9694 := by linarith) hu).trans (by norm_num)
  · intro u hu
    refine (abs_xiPolySeries_le (A0 := 67558) (A1 := 181154) (C := 25000) (d := 6)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => by
        unfold xiQ4; have h1 := hpoly_bd 1 x hx; have h2 := hpoly_bd 2 x hx; have h3 := hpoly_bd 3 x hx
        have h4 := hpoly_bd 4 x hx; have h5 := hpoly_bd 5 x hx
        rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6])
      (fun x hx => by
        unfold xiQ4
        have htri : |-(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6| ≤
            (1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]
        have h1 := hxpow 1 1 x le_rfl one_pos hx; have h2 := hxpow 2 1 x (by norm_num) one_pos hx
        have h3 := hxpow 3 1 x (by norm_num) one_pos hx; have h4 := hxpow 4 1 x (by norm_num) one_pos hx
        have h5 := hxpow 5 1 x (by norm_num) one_pos hx; have h6 := hxpow 6 1 x (by norm_num) one_pos hx; norm_num at h1 h2 h3 h4 h5 h6
        calc |-(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6| * Real.exp (-x)
            ≤ ((1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 1875 / 8 * (x * Real.exp (-x)) + 15465 / 4 * (x ^ 2 * Real.exp (-x)) + 8512 * (x ^ 3 * Real.exp (-x)) +
                5176 * (x ^ 4 * Real.exp (-x)) + 1056 * (x ^ 5 * Real.exp (-x)) + 64 * (x ^ 6 * Real.exp (-x)) := by ring
          _ ≤ 67558 := by linarith)
      (fun x hx => by
        unfold xiQ4
        have htri : |-(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6| ≤
            (1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6 := by
          rw [abs_le]; constructor <;> nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]
        have h1 := hxpow 1 (4 / 5) x le_rfl (by norm_num) hx; have h2 := hxpow 2 (4 / 5) x (by norm_num) (by norm_num) hx
        have h3 := hxpow 3 (4 / 5) x (by norm_num) (by norm_num) hx; have h4 := hxpow 4 (4 / 5) x (by norm_num) (by norm_num) hx
        have h5 := hxpow 5 (4 / 5) x (by norm_num) (by norm_num) hx; have h6 := hxpow 6 (4 / 5) x (by norm_num) (by norm_num) hx; norm_num at h1 h2 h3 h4 h5 h6
        calc |-(1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 - 8512 * x ^ 3 + 5176 * x ^ 4 - 1056 * x ^ 5 + 64 * x ^ 6| * Real.exp (-(4 / 5 * x))
            ≤ ((1875 / 8 : ℝ) * x + (15465 / 4 : ℝ) * x ^ 2 + 8512 * x ^ 3 + 5176 * x ^ 4 + 1056 * x ^ 5 + 64 * x ^ 6) * Real.exp (-(4 / 5 * x)) :=
              mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = 1875 / 8 * (x * Real.exp (-(4 / 5 * x))) + 15465 / 4 * (x ^ 2 * Real.exp (-(4 / 5 * x))) +
                8512 * (x ^ 3 * Real.exp (-(4 / 5 * x))) + 5176 * (x ^ 4 * Real.exp (-(4 / 5 * x))) +
                1056 * (x ^ 5 * Real.exp (-(4 / 5 * x))) + 64 * (x ^ 6 * Real.exp (-(4 / 5 * x))) := by ring
          _ ≤ 181154 := by linarith) hu).trans (by norm_num)

/-- Certified Simpson error bounds (`N = 75`, `B = 0.90`, `h = 0.006`) and tail bounds (`u ≥ 0.90`) for `ξ(s)` (`k = 0..3`). -/
theorem xi_simpson_error_and_tail_bounds (k : ℕ) (hk : k ≤ 3) :
    IntegrableOn (fun u => u ^ (2 * k) * polyaKernelPhi u) (Set.Ioi 0) ∧
    |(∫ u in (0 : ℝ)..(9 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpson (fun u => u ^ (2 * k) * polyaKernelPhi u) (9 / 10) 75| ≤
      xiM4 k * (9 / 10) * ((9 / 10 : ℝ) / (2 * (75 : ℝ))) ^ 4 / 180 ∧
    0 ≤ (∫ u in Set.Ioi (9 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ∧
    (∫ u in Set.Ioi (9 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ≤ 1500000 / (P12 : ℝ) := by
  have hint_k : IntegrableOn (fun u => u ^ (2 * k) * polyaKernelPhi u) (Set.Ioi 0) :=
    (polyaKernelPhi_integrable_and_tendsto (2 * k)).1
  have hdc := xi_deriv4_chain
  have hdb := xi_deriv4_uniform_bounds
  have hsimp := uPow_simpson_error_of_deriv4 (B := 9 / 10) (C0 := 155 / 10) (C1 := 1172 / 10) (C2 := 1212)
    (C3 := 16130) (C4 := 263400) (N := 75) (k := k) (M4 := xiM4 k)
    (by norm_num) (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u _ => hdc.1 u) (fun u _ => hdc.2.1 u) (fun u _ => hdc.2.2.1 u) (fun u _ => hdc.2.2.2 u)
    hdb.1 hdb.2.1 hdb.2.2.1 hdb.2.2.2.1 hdb.2.2.2.2
    (by rcases k with _ | _ | _ | _ | k <;> (unfold leibnizM4 xiM4; norm_num))
  have hphi_pos : ∀ u : ℝ, 0 ≤ u → 0 ≤ polyaKernelPhi u := fun u _ =>
    (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
  have htail_nn : 0 ≤ ∫ u in Set.Ioi (9 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _) (hphi_pos u (by linarith [Set.mem_Ioi.mp hu]))
  have htail_le : (∫ u in Set.Ioi (9 / 10 : ℝ), u ^ (2 * k) * polyaKernelPhi u) ≤ 1500000 / (P12 : ℝ) := by
    have hdom_tail : ∀ u ∈ Set.Ioi (9 / 10 : ℝ),
        u ^ (2 * k) * polyaKernelPhi u ≤ (43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-21 * (u - 9 / 10)) := fun u hu => by
      have hu_ge : (9 / 10 : ℝ) ≤ u := (Set.mem_Ioi.mp hu).le
      set t := u - 9 / 10
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have hu_eq : u = 9 / 10 + t := by dsimp only [t]; ring
      have hu_le : u ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
      have hpow_le : u ^ (2 * k) ≤ Real.exp (6 * t) := by
        have h1 : u ^ (2 * k) ≤ (Real.exp t) ^ (2 * k) := pow_le_pow_left₀ (by linarith) hu_le (2 * k)
        rw [← Real.exp_natCast_mul] at h1
        have h2k6 : ((2 * k : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by linarith : 2 * k ≤ 6)
        exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
      have he12_le : Real.exp (u / 2) ≤ (157 / 100 : ℝ) * Real.exp (t / 2) := by
        rw [hu_eq, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by convert exp_9div20_le using 2; norm_num) (Real.exp_pos _).le
      have hx1_ge : (189 / 10 : ℝ) * (1 + 2 * t) ≤ Real.pi * Real.exp (2 * u) := by
        conv_rhs => rw [hu_eq, mul_add, Real.exp_add]
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : (189 / 10 : ℝ) ≤ Real.pi * Real.exp (9 / 5 : ℝ) := by nlinarith [Real.pi_gt_d4, exp_9div5_ge]
        have h3 : Real.pi * (Real.exp (2 * (9 / 10 : ℝ)) * Real.exp (2 * t)) = (Real.pi * Real.exp (9 / 5 : ℝ)) * Real.exp (2 * t) := by
          norm_num; ring
        rw [h3]; exact mul_le_mul h2 h1 (by linarith) (by positivity)
      have hphi_ub : polyaKernelPhi u ≤ 2 * Real.exp (u / 2) * (135 / 10 * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t)) := by
        have hq : Summable (fun m : ℕ => (4 * (33 / 10) * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t)) * (1 / 100 : ℝ) ^ m) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hle_m : ∀ m : ℕ, ‖(4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            (4 * (33 / 10) * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t)) * (1 / 100 : ℝ) ^ m := fun m => by
          set xm := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
          have hxm_ge : (189 / 10 : ℝ) ≤ xm := by
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              nlinarith
            dsimp only [xm]; nlinarith [hx1_ge]
          have hnn : 0 ≤ 4 * xm ^ 2 - 6 * xm := by nlinarith
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
          have hsplit : Real.exp (-xm) = Real.exp (-(xm / 4)) * Real.exp (-(3 / 4 * xm)) := by rw [← Real.exp_add]; congr 1; ring
          have hA : xm ^ 2 * Real.exp (-(xm / 4)) ≤ 33 / 10 := by
            have hanti := pow_mul_exp_neg_antitone 2 (a := (189 / 40 : ℝ)) (z := xm / 4) (by norm_num) (by linarith)
            have he47 : Real.exp (-(189 / 40 : ℝ)) ≤ 9 / 1000 := by
              have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 189 / 40) 13
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
                pow_zero, pow_one, div_one, zero_add] at hs
              norm_num at hs
              have hge : (1000 / 9 : ℝ) ≤ Real.exp (189 / 40 : ℝ) := by linarith
              rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
            have hconv : xm ^ 2 * Real.exp (-(xm / 4)) = 16 * ((xm / 4) ^ 2 * Real.exp (-(xm / 4))) := by ring
            rw [hconv]
            exact (mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left he47 (by norm_num))) (by norm_num)).trans (by norm_num)
          have hE : Real.exp (-(3 / 4 * xm)) ≤ Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t) * (1 / 100 : ℝ) ^ m := by
            have hsq : 1 + 3 * (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have hN : 1 + 3 * m ≤ (m + 1) ^ 2 := by cases m with | zero => norm_num | succ m' => nlinarith
              exact_mod_cast hN
            have hlb : (14175 / 1000 : ℝ) + (2835 / 100 : ℝ) * t + 5 * (m : ℝ) ≤ 3 / 4 * xm := by
              dsimp only [xm]
              have hmul : (189 / 10 : ℝ) * (1 + 2 * t) * (1 + 3 * (m : ℝ)) ≤ (Real.pi * Real.exp (2 * u)) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul hx1_ge hsq (by positivity) (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have h1 : Real.exp (-(3 / 4 * xm)) ≤ Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t) * (Real.exp (-5)) ^ m := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            have he5 : Real.exp (-5) ≤ 1 / 100 := (exp_neg_le_pow 5 le_rfl).trans (by norm_num)
            exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he5 m) (by positivity))
          calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
              ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
            _ = 4 * (xm ^ 2 * Real.exp (-(xm / 4))) * Real.exp (-(3 / 4 * xm)) := by rw [hsplit]; ring
            _ ≤ 4 * (33 / 10) * (Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t) * (1 / 100 : ℝ) ^ m) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (Real.exp_pos _).le (by norm_num)
            _ = (4 * (33 / 10) * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t)) * (1 / 100 : ℝ) ^ m := by ring
        have hsm := hq.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m
        have hsum_le : (∑' m : ℕ, (4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
            Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) ≤
            135 / 10 * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t) := by
          refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsm).trans
            ((Summable.tsum_le_tsum hle_m hsm hq).trans ?_))
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          nlinarith [Real.exp_pos (-(14175 / 1000 : ℝ)), Real.exp_pos (-(2835 / 100 : ℝ) * t)]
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
          ≤ Real.exp (6 * t) * (2 * ((157 / 100 : ℝ) * Real.exp (t / 2)) *
              (135 / 10 * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (-(2835 / 100 : ℝ) * t))) :=
            mul_le_mul hpow_le (hphi_ub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he12_le (by norm_num)) (by positivity)))
              (hphi_pos u (by linarith)) (Real.exp_pos _).le
        _ = ((2 * (157 / 100) * (135 / 10)) * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-(2185 / 100 : ℝ) * t) := by
            have : Real.exp (6 * t) * Real.exp (t / 2) * Real.exp (-(2835 / 100 : ℝ) * t) = Real.exp (-(2185 / 100 : ℝ) * t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linear_combination (2 * (157 / 100) * (135 / 10)) * Real.exp (-(14175 / 1000 : ℝ)) * this
        _ ≤ (43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-21 * t) :=
            mul_le_mul (by nlinarith [Real.exp_pos (-(14175 / 1000 : ℝ))]) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (by positivity)
    have hint_dom : IntegrableOn (fun u : ℝ => (43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-21 * (u - 9 / 10))) (Set.Ioi (9 / 10)) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := (-21 : ℝ)) (by norm_num) (9 / 10 : ℝ)).const_mul
        ((43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (21 * (9 / 10)))
      exact IntegrableOn.congr_fun h1 (fun u _ => by rw [mul_assoc (43 * Real.exp (-(14175 / 1000 : ℝ))), ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have heval : (∫ u in Set.Ioi (9 / 10 : ℝ), (43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-21 * (u - 9 / 10))) =
        (43 * Real.exp (-(14175 / 1000 : ℝ))) / 21 := by
      have hcongr : Set.EqOn (fun u : ℝ => (43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (-21 * (u - 9 / 10)))
          (fun u : ℝ => ((43 * Real.exp (-(14175 / 1000 : ℝ))) * Real.exp (21 * (9 / 10))) * Real.exp (-21 * u)) (Set.Ioi (9 / 10)) :=
        fun u _ => by dsimp only; rw [mul_assoc (43 * Real.exp (-(14175 / 1000 : ℝ))), ← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-21 : ℝ) < 0) (9 / 10 : ℝ)]
      have hcan : Real.exp (21 * (9 / 10)) * Real.exp (-21 * (9 / 10)) = 1 := by rw [← Real.exp_add]; norm_num
      have h1 : (43 * Real.exp (-(14175 / 1000 : ℝ)) * Real.exp (21 * (9 / 10))) * (-Real.exp (-21 * (9 / 10)) / -21) =
          (43 * Real.exp (-(14175 / 1000 : ℝ))) * (Real.exp (21 * (9 / 10)) * Real.exp (-21 * (9 / 10))) / 21 := by ring
      rw [h1, hcan, mul_one]
    have hle := setIntegral_mono_on (hint_k.mono_set (Set.Ioi_subset_Ioi (by norm_num))) hint_dom measurableSet_Ioi hdom_tail
    rw [heval] at hle
    have he14 : Real.exp (-(14175 / 1000 : ℝ)) ≤ 72 / 100000000 := by
      have hpow : Real.exp (-(14175 / 1000 : ℝ)) = (Real.exp (-(14175 / 5000 : ℝ))) ^ 5 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      have h1 : (17 : ℝ) ≤ Real.exp (14175 / 5000 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14175 / 5000) 11
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs; linarith
      have hinv : Real.exp (-(14175 / 5000 : ℝ)) ≤ 1 / 17 := by
        rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
      rw [hpow]; exact (pow_le_pow_left₀ (Real.exp_pos _).le hinv 5).trans (by norm_num)
    have hnum : (43 * (72 / 100000000 : ℝ)) / 21 ≤ 1500000 / (P12 : ℝ) := by unfold P12; norm_num
    exact hle.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he14 (by norm_num)) (by norm_num)).trans hnum)
  exact ⟨hint_k, hsimp, htail_nn, htail_le⟩

/-- Pointwise inner series split for `ξ(s)`: `m = 1, 2` exact + `m ≥ 3` positive tail `≤ 5000 / P12`. -/
theorem xi_inner_series_split {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi * Real.exp (2 * u)
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 5000 / (P12 : ℝ) ∧
      polyaKernelPhi u = 2 * Real.exp (u / 2) *
        ((4 * x ^ 2 - 6 * x) * Real.exp (-x) + (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) + r) := by
  dsimp only
  set x := Real.pi * Real.exp (2 * u)
  have hS := (xiPolySeries_summable_and_ball (P := fun t => 4 * t ^ 2 - 6 * t) (C := 20) (d := 2)
    (by norm_num) (fun t ht => by rw [abs_le]; constructor <;> nlinarith) u).1 u
  have hS_in : Summable (fun m : ℕ =>
      (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x))) := by
    have h1 := hS.mul_left (1 / (2 * Real.exp (u / 2)))
    refine h1.congr fun m => ?_
    dsimp only [x]
    have hexp : Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) = ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * Real.exp (2 * u)) := by ring
    rw [hexp]; field_simp [(Real.exp_pos (u / 2)).ne']
  have hphi_eq : polyaKernelPhi u = 2 * Real.exp (u / 2) *
      ∑' m : ℕ, (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x)) := by
    unfold polyaKernelPhi polyaTerm; rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_; dsimp only [x]; ring_nf
  rw [← hS_in.sum_add_tsum_nat_add 2] at hphi_eq
  set r := ∑' m : ℕ, (4 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x)) *
    Real.exp (-(((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x))
  have hx_ge : (31415 / 10000 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  refine ⟨r, ?_, ?_, ?_⟩
  · refine tsum_nonneg fun m => ?_
    have hm1 : (1 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 2)
      nlinarith
    have hxm : 3 ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x := by nlinarith
    exact mul_nonneg (by nlinarith) (Real.exp_pos _).le
  · have hq : Summable (fun m : ℕ => (4 * 24 * (1 / 50000000000 : ℝ)) * (1 / 100000 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, (4 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤
        (4 * 24 * (1 / 50000000000 : ℝ)) * (1 / 100000 : ℝ) ^ m := fun m => by
      set xm := ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x
      have hsq : 9 + 6 * (m : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hxm_ge : (2827 / 100 : ℝ) ≤ xm := by dsimp only [xm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hsplit : Real.exp (-xm) = Real.exp (-(xm / 8)) * Real.exp (-(7 / 8 * xm)) := by rw [← Real.exp_add]; congr 1; ring
      have hA : xm ^ 2 * Real.exp (-(xm / 8)) ≤ 24 := by
        have hanti := pow_mul_exp_neg_antitone 2 (a := (2827 / 800 : ℝ)) (z := xm / 8) (by norm_num) (by linarith)
        have he35 : Real.exp (-(2827 / 800 : ℝ)) ≤ 3 / 100 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2827 / 800) 9
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
            pow_zero, pow_one, div_one, zero_add] at hs
          norm_num at hs
          have hge : (100 / 3 : ℝ) ≤ Real.exp (2827 / 800 : ℝ) := by linarith
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
        have hconv : xm ^ 2 * Real.exp (-(xm / 8)) = 64 * ((xm / 8) ^ 2 * Real.exp (-(xm / 8))) := by ring
        rw [hconv]
        exact (mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left he35 (by norm_num))) (by norm_num)).trans (by norm_num)
      have hE : Real.exp (-(7 / 8 * xm)) ≤ (1 / 50000000000 : ℝ) * (1 / 100000 : ℝ) ^ m := by
        have hlb : (2473 / 100 : ℝ) + 12 * (m : ℝ) ≤ 7 / 8 * xm := by
          dsimp only [xm]
          have hmul : (9 + 6 * (m : ℝ)) * (31415 / 10000 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x :=
            mul_le_mul hsq hx_ge (by norm_num) (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : Real.exp (-(7 / 8 * xm)) ≤ Real.exp (-(2473 / 100 : ℝ)) * (Real.exp (-12)) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have ha : Real.exp (-(2473 / 100 : ℝ)) ≤ 1 / 50000000000 := by
          have hpow : Real.exp (-(2473 / 100 : ℝ)) = (Real.exp (-(2473 / 1000 : ℝ))) ^ 10 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
          have h2 : (118 / 10 : ℝ) ≤ Real.exp (2473 / 1000 : ℝ) := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2473 / 1000) 9
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
              pow_zero, pow_one, div_one, zero_add] at hs
            norm_num at hs; linarith
          have hinv : Real.exp (-(2473 / 1000 : ℝ)) ≤ 10 / 118 := by
            rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
          rw [hpow]; exact (pow_le_pow_left₀ (Real.exp_pos _).le hinv 10).trans (by norm_num)
        have hb : Real.exp (-12) ≤ 1 / 100000 := (exp_neg_le_pow 12 le_rfl).trans (by norm_num)
        exact h1.trans (mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb m) (pow_nonneg (Real.exp_pos _).le m) (by norm_num))
      calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
          ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
        _ = 4 * (xm ^ 2 * Real.exp (-(xm / 8))) * Real.exp (-(7 / 8 * xm)) := by rw [hsplit]; ring
        _ ≤ 4 * 24 * ((1 / 50000000000 : ℝ) * (1 / 100000 : ℝ) ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (Real.exp_pos _).le (by norm_num)
        _ = (4 * 24 * (1 / 50000000000 : ℝ)) * (1 / 100000 : ℝ) ^ m := by ring
    have hS_tail : Summable (fun m : ℕ => (4 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 -
        6 * (((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x)) * Real.exp (-(((m + 2 + 1 : ℕ) : ℝ) ^ 2 * x))) :=
      (summable_nat_add_iff 2).mpr hS_in
    refine (Summable.tsum_le_tsum hle_m hS_tail hq).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; unfold P12; norm_num
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast; ring_nf

end

#print axioms xi_simpson_error_and_tail_bounds
#print axioms xi_inner_series_split

end ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds
