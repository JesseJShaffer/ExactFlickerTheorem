module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators Pointwise

@[expose] public section

/-!
# `GRH19b.2a` (Option A): Calculus, Exponential-Integral, Convexity & Mode Preliminaries

Self-contained elementary calculus helpers for the universal log-concave exponential-curvature
kernel concentration engine: 1-step Gronwall envelope, `max x 0` exponential Taylor remainder,
elementary power-exponential and Gaussian integral bounds (zero Gamma/`√π` imports), quadratic
convexity sandwiches, `u = exp(y/2)` change of variables, and unique mode existence `u_n → ∞`.
-/

-- ============================================================================
-- SECTION 1: GRONWALL ENVELOPE, TAYLOR REMAINDER & ELEMENTARY INTEGRAL BOUNDS
-- ============================================================================

/-- One-step Gronwall envelope: from `L'(0) = 0`, `L'(u) ≤ 0`, and `-L''(u) ≤ 2 (-L'(u)) + C_0`
    for all `u ≥ 0` (`0 < C_0`), deduces `-L'(u) ≤ (C_0 / 2) e^{2u}` and `-L''(u) ≤ 2 C_0 e^{2u}`
    for all `u ≥ 0`. -/
theorem gronwall_logDeriv_exp_upper {L : ℝ → ℝ} {C_0 : ℝ} (hC0 : 0 < C_0)
    (hd2 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (deriv L) (iteratedDeriv 2 L u) u)
    (hL1_0 : deriv L 0 = 0)
    (hL2_le : ∀ u : ℝ, 0 ≤ u → -iteratedDeriv 2 L u ≤ 2 * (-deriv L u) + C_0) :
    (∀ u : ℝ, 0 ≤ u → -deriv L u ≤ (C_0 / 2) * Real.exp (2 * u)) ∧
    (∀ u : ℝ, 0 ≤ u → -iteratedDeriv 2 L u ≤ (2 * C_0) * Real.exp (2 * u)) := by
  let g : ℝ → ℝ := fun u => (-deriv L u + C_0 / 2) * Real.exp (-2 * u)
  have hg_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt g
      ((-iteratedDeriv 2 L u - 2 * (-deriv L u) - C_0) * Real.exp (-2 * u)) u := fun u hu => by
    have h1 : HasDerivAt (fun t => -deriv L t + C_0 / 2) (-iteratedDeriv 2 L u) u :=
      (hd2 u hu).neg.add_const (C_0 / 2)
    have h2 : HasDerivAt (fun t => Real.exp (-2 * t)) (-2 * Real.exp (-2 * u)) u := by
      have hl : HasDerivAt (fun t : ℝ => -2 * t) (-2) u := by simpa using (hasDerivAt_id u).const_mul (-2)
      refine hl.exp.congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hg_d u (Set.mem_Ici.mp hu)).continuousAt)
      (fun u hu => (hg_d u (le_of_lt (by simpa [interior_Ici] using hu))).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hg_d u hu0).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hL2_le u hu0]) (Real.exp_pos _).le
  have h1 : ∀ u : ℝ, 0 ≤ u → -deriv L u ≤ (C_0 / 2) * Real.exp (2 * u) := fun u hu => by
    have hgu := hg_anti (le_refl (0 : ℝ)) hu hu
    dsimp only [g] at hgu
    rw [hL1_0, neg_zero, zero_add, mul_zero, Real.exp_zero, mul_one] at hgu
    have hmul := mul_le_mul_of_nonneg_right hgu (Real.exp_pos (2 * u)).le
    rw [mul_assoc, ← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero, mul_one] at hmul
    linarith
  refine ⟨h1, fun u hu => ?_⟩
  have he1 : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  nlinarith [hL2_le u hu, h1 u hu]

/-- Continuity of a finite sum of continuous real functions. -/
theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Elementary exact exponential Taylor remainder bound (using `max x 0` so negative `x` has factor `1`!):
    `|exp x - ∑_{r=0}^d x^r / r!| ≤ |x|^{d+1} * exp (max x 0) / (d+1)!`. -/
theorem exp_taylor_rem_abs_le (d : ℕ) (x : ℝ) :
    |Real.exp x - ∑ r ∈ Finset.range (d + 1), x ^ r / (Nat.factorial r : ℝ)| ≤
      |x| ^ (d + 1) * Real.exp (max x 0) / (Nat.factorial (d + 1) : ℝ) := by
  let R : ℕ → ℝ → ℝ := fun m t => Real.exp t - ∑ r ∈ Finset.range (m + 1), t ^ r / (Nat.factorial r : ℝ)
  have hR_cont : ∀ m : ℕ, Continuous (R m) := fun m =>
    Real.continuous_exp.sub (continuous_finset_sum' _ _ fun r _ => (continuous_pow r).div_const _)
  have hR0 : ∀ m : ℕ, R m 0 = 0 := fun m => by
    dsimp only [R]; rw [Finset.sum_range_succ']
    have hz : ∑ k ∈ Finset.range m, (0 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), zero_div]
    rw [hz, zero_add]; simp
  have hR_deriv : ∀ m : ℕ, ∀ t : ℝ, HasDerivAt (R (m + 1)) (R m t) t := fun m t => by
    dsimp only [R]
    have hsum_d : HasDerivAt (fun s : ℝ => ∑ r ∈ Finset.range (m + 2), s ^ r / (Nat.factorial r : ℝ))
        (∑ r ∈ Finset.range (m + 1), t ^ r / (Nat.factorial r : ℝ)) t := by
      have hrew : (fun s : ℝ => ∑ r ∈ Finset.range (m + 2), s ^ r / (Nat.factorial r : ℝ)) =
          fun s : ℝ => (∑ k ∈ Finset.range (m + 1), s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) + 1 := by
        ext s; rw [Finset.sum_range_succ']; simp
      rw [hrew]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          HasDerivAt (fun s : ℝ => s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (t ^ k / (Nat.factorial k : ℝ)) t := fun k _ => by
        refine ((hasDerivAt_pow (k + 1) t).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hfk]
      simpa using (HasDerivAt.sum hterm).add_const (1 : ℝ)
    exact (Real.hasDerivAt_exp t).sub hsum_d
  change |R d x| ≤ _
  induction d generalizing x with
  | zero =>
    have hftc : ∫ t in (0 : ℝ)..x, Real.exp t = R 0 x := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.exp) (f' := Real.exp)
        (fun t _ => Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable 0 x)
      dsimp only [R]; rw [this]; simp
    rw [← hftc, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖Real.exp t‖ ≤ Real.exp (max x 0) := fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      refine Real.exp_le_exp.mpr ?_
      have hle : t ≤ max 0 x := (Set.mem_uIoc.mp ht).elim (fun h => h.2.trans (le_max_right 0 x))
        (fun h => h.2.trans (le_max_left 0 x))
      linarith [max_comm (0 : ℝ) x]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    linarith
  | succ m ih =>
    have hftc : ∫ t in (0 : ℝ)..x, R m t = R (m + 1) x := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := R (m + 1)) (f' := R m)
        (fun t _ => hR_deriv m t) ((hR_cont m).intervalIntegrable 0 x)
      rw [hR0 (m + 1), sub_zero] at this; exact this
    rw [← hftc]
    rcases le_or_gt (0 : ℝ) x with hx0 | hx0
    · have hle : |∫ t in (0 : ℝ)..x, R m t| ≤
          ∫ t in (0 : ℝ)..x, t ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hx0).trans ?_
        refine intervalIntegral.integral_mono_on hx0 ((hR_cont m).norm.intervalIntegrable 0 x)
          ((((continuous_pow (m + 1)).mul continuous_const).div_const _).intervalIntegrable 0 x) fun t ht => ?_
        rw [Real.norm_eq_abs]
        refine (ih t).trans ?_
        rw [abs_of_nonneg ht.1]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ht.1 _))
          (Nat.cast_nonneg _)
        exact max_le (ht.2.trans (le_max_left x 0)) (le_max_right x 0)
      have heval : ∫ t in (0 : ℝ)..x, t ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ) =
          x ^ (m + 2) * Real.exp (max x 0) / (Nat.factorial (m + 2) : ℝ) := by
        have hF : ∀ t : ℝ, HasDerivAt
            (fun s : ℝ => s ^ (m + 2) * Real.exp (max x 0) / (Nat.factorial (m + 2) : ℝ))
            (t ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ)) t := fun t => by
          refine (((hasDerivAt_pow (m + 2) t).mul_const _).div_const _).congr_deriv ?_
          rw [Nat.factorial_succ]; push_cast
          have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfm : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm2, hfm]; ring
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
          ((((continuous_pow (m + 1)).mul continuous_const).div_const _).intervalIntegrable 0 x)
        simpa [zero_pow (Nat.succ_ne_zero _)] using h1
      rw [heval] at hle; rw [abs_of_nonneg hx0]; exact hle
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hle : |∫ t in x..(0 : ℝ), R m t| ≤
          ∫ t in x..(0 : ℝ), (-t) ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hx0.le).trans ?_
        refine intervalIntegral.integral_mono_on hx0.le ((hR_cont m).norm.intervalIntegrable x 0)
          ((((continuous_neg.pow (m + 1)).mul continuous_const).div_const _).intervalIntegrable x 0) fun t ht => ?_
        rw [Real.norm_eq_abs]
        refine (ih t).trans ?_
        rw [abs_of_nonpos ht.2, max_eq_right ht.2, max_eq_right hx0.le]
      have heval : ∫ t in x..(0 : ℝ), (-t) ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ) =
          (-x) ^ (m + 2) * Real.exp (max x 0) / (Nat.factorial (m + 2) : ℝ) := by
        have hF : ∀ t : ℝ, HasDerivAt
            (fun s : ℝ => -((-s) ^ (m + 2) * Real.exp (max x 0) / (Nat.factorial (m + 2) : ℝ)))
            ((-t) ^ (m + 1) * Real.exp (max x 0) / (Nat.factorial (m + 1) : ℝ)) t := fun t => by
          have hn : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
          have hp : HasDerivAt (fun s : ℝ => (-s) ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * (-t) ^ (m + 1) * (-1)) t :=
            (hasDerivAt_pow (m + 2) (-t)).comp t hn
          refine ((hp.mul_const _).div_const _).neg.congr_deriv ?_
          rw [Nat.factorial_succ]; push_cast
          have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfm : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm2, hfm]; ring
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
          ((((continuous_neg.pow (m + 1)).mul continuous_const).div_const _).intervalIntegrable x 0)
        simpa [zero_pow (Nat.succ_ne_zero _)] using h1
      rw [heval] at hle; rw [abs_of_neg hx0]; exact hle

/-- Elementary power-exponential pointwise bound: `t^r * exp(-c * t) ≤ (r! / c^r)` for `t ≥ 0`, `c > 0`. -/
theorem pow_mul_exp_neg_le_fact (r : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t ^ r * Real.exp (-c * t) ≤ (Nat.factorial r : ℝ) / c ^ r := by
  have h1 : (c * t) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (c * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le ht) (r + 1)
    exact (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (mul_nonneg hc.le ht) j)
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans hsum
  have hfr : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hcr : (0 : ℝ) < c ^ r := pow_pos hc r
  have h2 : c ^ r * t ^ r ≤ (Nat.factorial r : ℝ) * Real.exp (c * t) := by
    rw [← mul_pow, mul_comm (Nat.factorial r : ℝ)]; exact (div_le_iff₀ hfr).mp h1
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hcr]
  linarith

/-- Elementary exponential integral on `(0, ∞)`: `IntegrableOn` + exact value `1 / c`. -/
theorem integrableOn_and_integral_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t)) = 1 / c := by
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(Real.exp (-c * s) / c)) (Real.exp (-c * t)) t :=
    fun t => by
      have hl : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by simpa using (hasDerivAt_id t).const_mul (-c)
      refine (hl.exp.div_const c).neg.congr_deriv ?_; field_simp [hc.ne']
  have hlimInf : Tendsto (fun s : ℝ => -(Real.exp (-c * s) / c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).div_const c).neg
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun t _ => hder t) (fun t _ => (Real.exp_pos _).le) hlimInf
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun t _ => hder t) hint hlimInf
  rw [mul_zero, Real.exp_zero, zero_sub, neg_neg] at hval
  exact ⟨hint, hval⟩

/-- Elementary power-exponential integral bound on `(0, ∞)` and on all `ℝ`:
    `∫_{t > 0} t^r e^{-c t} ≤ 2^{r+1} r! / c^{r+1}` and `∫_{ℝ} |t|^r e^{-c |t|} ≤ 2^{r+2} r! / c^{r+1}`. -/
theorem integrable_and_integral_abs_pow_exp_neg (r : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-c * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t)) ≤ (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) / c ^ (r + 1) ∧
    Integrable (fun t : ℝ => |t| ^ r * Real.exp (-c * |t|)) ∧
    (∫ t : ℝ, |t| ^ r * Real.exp (-c * |t|)) ≤ (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / c ^ (r + 1) := by
  have hc2 : 0 < c / 2 := by positivity
  have ⟨hexp_int, hexp_val⟩ := integrableOn_and_integral_exp_neg_Ioi hc2
  set C : ℝ := (Nat.factorial r : ℝ) / (c / 2) ^ r
  have hpt : ∀ t : ℝ, 0 ≤ t → t ^ r * Real.exp (-c * t) ≤ C * Real.exp (-(c / 2) * t) := fun t ht => by
    have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le_fact r hc2 ht) (Real.exp_pos _).le
  have hIoi_int : IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-c * t)) (Set.Ioi 0) :=
    (hexp_int.const_mul C).mono'
      (((continuous_pow r).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le r) (Real.exp_pos _).le)]
        exact hpt t (Set.mem_Ioi.mp ht).le)
  have hIoi_bd : (∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t)) ≤
      (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) / c ^ (r + 1) := by
    calc (∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t))
        ≤ ∫ t in Set.Ioi (0 : ℝ), C * Real.exp (-(c / 2) * t) :=
          setIntegral_mono_on hIoi_int (hexp_int.const_mul C) measurableSet_Ioi fun t ht => hpt t (Set.mem_Ioi.mp ht).le
      _ = C * (1 / (c / 2)) := by rw [integral_const_mul, hexp_val]
      _ = (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) / c ^ (r + 1) := by
          dsimp only [C]; rw [div_pow, pow_succ, pow_succ]; field_simp [hc.ne']
  -- Extend from `Ioi 0` to `ℝ` via reflection `t ↦ -t`!
  have hIoi_abs : IntegrableOn (fun t : ℝ => |t| ^ r * Real.exp (-c * |t|)) (Set.Ioi 0) :=
    hIoi_int.congr_fun (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  have hIio_abs : IntegrableOn (fun t : ℝ => |t| ^ r * Real.exp (-c * |t|)) (Set.Iio 0) := by
    have hcomp := hIoi_abs.comp_neg
    have hneg_set : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
    rw [hneg_set] at hcomp
    exact hcomp.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    have h1 : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) \ Set.univ = ∅ := by simp
    have h2 : (Set.univ : Set ℝ) \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        true_and, not_or, not_lt, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
    rw [h1, h2, measure_empty, measure_singleton]; exact ⟨rfl, rfl⟩
  have hall_int : Integrable (fun t : ℝ => |t| ^ r * Real.exp (-c * |t|)) := by
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae hunion]
    exact hIio_abs.union hIoi_abs
  have hall_eq : (∫ t : ℝ, |t| ^ r * Real.exp (-c * |t|)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [Set.mem_Iio.mp ht1, Set.mem_Ioi.mp ht2])
        measurableSet_Ioi hIio_abs hIoi_abs]
    have hpos_eq : (∫ t in Set.Ioi (0 : ℝ), |t| ^ r * Real.exp (-c * |t|)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    have hneg_eq : (∫ t in Set.Iio (0 : ℝ), |t| ^ r * Real.exp (-c * |t|)) =
        ∫ t in Set.Ioi (0 : ℝ), |t| ^ r * Real.exp (-c * |t|) := by
      have himg : (fun t : ℝ => -t) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨s, hs, h⟩ => by linarith, fun ht => ⟨-t, by linarith, neg_neg t⟩⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ => -t)
        (f' := fun _ => (-1 : ℝ)) measurableSet_Ioi
        (fun t _ => ((hasDerivAt_id t).neg).hasDerivWithinAt)
        (fun _ _ _ _ h => neg_injective h)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [abs_neg]
    rw [hneg_eq, hpos_eq]; ring
  refine ⟨hIoi_int, hIoi_bd, hall_int, ?_⟩
  rw [hall_eq, pow_succ (2 : ℝ) (r + 1)]
  calc 2 * ∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-c * t)
      ≤ 2 * ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) / c ^ (r + 1)) := mul_le_mul_of_nonneg_left hIoi_bd (by norm_num)
    _ = (2 : ℝ) ^ (r + 1) * 2 * (Nat.factorial r : ℝ) / c ^ (r + 1) := by ring

/-- Elementary Gaussian moment bound via `K t^2 / 2 ≥ √K |t| - 1/2` (ZERO Gamma/√π imports!):
    `∫_{ℝ} |t|^r exp(-K t^2 / 2) ≤ exp(1/2) * 2^{r+2} r! / (√K)^{r+1}`. -/
theorem integral_abs_pow_exp_neg_sq_le (r : ℕ) {K : ℝ} (hK : 0 < K) :
    Integrable (fun t : ℝ => |t| ^ r * Real.exp (-(K * t ^ 2 / 2))) ∧
    (∫ t : ℝ, |t| ^ r * Real.exp (-(K * t ^ 2 / 2))) ≤
      Real.exp (1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt K) ^ (r + 1) := by
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have ⟨_, _, hint, hbd⟩ := integrable_and_integral_abs_pow_exp_neg r hsK
  have hpt : ∀ t : ℝ, |t| ^ r * Real.exp (-(K * t ^ 2 / 2)) ≤
      Real.exp (1 / 2) * (|t| ^ r * Real.exp (-Real.sqrt K * |t|)) := fun t => by
    have hsq : Real.sqrt K * |t| - 1 / 2 ≤ K * t ^ 2 / 2 := by
      have h1 : 0 ≤ (Real.sqrt K * |t| - 1) ^ 2 := sq_nonneg _
      have h2 : (Real.sqrt K * |t|) ^ 2 = K * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hK.le, sq_abs]
      nlinarith
    have hexp : Real.exp (-(K * t ^ 2 / 2)) ≤ Real.exp (1 / 2) * Real.exp (-Real.sqrt K * |t|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc |t| ^ r * Real.exp (-(K * t ^ 2 / 2))
        ≤ |t| ^ r * (Real.exp (1 / 2) * Real.exp (-Real.sqrt K * |t|)) :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg t) r)
      _ = Real.exp (1 / 2) * (|t| ^ r * Real.exp (-Real.sqrt K * |t|)) := by ring
  have hgi : Integrable (fun t : ℝ => |t| ^ r * Real.exp (-(K * t ^ 2 / 2))) :=
    (hint.const_mul (Real.exp (1 / 2))).mono'
      (((continuous_abs.pow r).mul (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2).neg))).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) r) (Real.exp_pos _).le)]
        exact hpt t)
  refine ⟨hgi, ?_⟩
  calc (∫ t : ℝ, |t| ^ r * Real.exp (-(K * t ^ 2 / 2)))
      ≤ ∫ t : ℝ, Real.exp (1 / 2) * (|t| ^ r * Real.exp (-Real.sqrt K * |t|)) :=
        integral_mono hgi (hint.const_mul _) hpt
    _ = Real.exp (1 / 2) * ∫ t : ℝ, |t| ^ r * Real.exp (-Real.sqrt K * |t|) := integral_const_mul _ _
    _ ≤ Real.exp (1 / 2) * ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt K) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = Real.exp (1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt K) ^ (r + 1) := by ring

-- ============================================================================
-- SECTION 2: UNIVERSAL LOG-CONCAVE EXPONENTIAL-CURVATURE KERNEL GORZ THEOREM
-- ============================================================================

/-- Elementary 2nd-order convexity sandwich for `V` on `[a, b]` with `V'(a) = 0` and `K ≤ V'' ≤ M`. -/
theorem convex_quad_sandwich_right {V V' V'' : ℝ → ℝ} {a b K M : ℝ} (hab : a ≤ b)
    (hV1 : ∀ s ∈ Set.Icc a b, HasDerivAt V (V' s) s)
    (hV2 : ∀ s ∈ Set.Icc a b, HasDerivAt V' (V'' s) s)
    (hVa : V' a = 0)
    (hK : ∀ s ∈ Set.Icc a b, K ≤ V'' s) (hM : ∀ s ∈ Set.Icc a b, V'' s ≤ M) :
    K * (b - a) ≤ V' b ∧
    (K / 2) * (b - a) ^ 2 ≤ V b - V a ∧ V b - V a ≤ (M / 2) * (b - a) ^ 2 := by
  have hslope : ∀ x ∈ Set.Icc a b, K * (x - a) ≤ V' x ∧ V' x ≤ M * (x - a) := fun x hx => by
    have hd_low : ∀ s ∈ Set.Icc a b, HasDerivAt (fun t => V' t - K * (t - a)) (V'' s - K) s := fun s hs => by
      refine ((hV2 s hs).sub (((hasDerivAt_id s).sub_const a).const_mul K)).congr_deriv ?_; ring
    have hd_up : ∀ s ∈ Set.Icc a b, HasDerivAt (fun t => V' t - M * (t - a)) (V'' s - M) s := fun s hs => by
      refine ((hV2 s hs).sub (((hasDerivAt_id s).sub_const a).const_mul M)).congr_deriv ?_; ring
    have hlow : MonotoneOn (fun s => V' s - K * (s - a)) (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (continuousOn_of_forall_continuousAt fun s hs => (hd_low s hs).continuousAt)
        (fun s hs => (hd_low s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => by rw [(hd_low s (interior_subset hs)).deriv]; linarith [hK s (interior_subset hs)]
    have hup : AntitoneOn (fun s => V' s - M * (s - a)) (Set.Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (continuousOn_of_forall_continuousAt fun s hs => (hd_up s hs).continuousAt)
        (fun s hs => (hd_up s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => by rw [(hd_up s (interior_subset hs)).deriv]; linarith [hM s (interior_subset hs)]
    have h1 := hlow ⟨le_rfl, hab⟩ hx hx.1
    have h2 := hup ⟨le_rfl, hab⟩ hx hx.1
    dsimp only at h1 h2; rw [hVa] at h1 h2; constructor <;> linarith
  have hd_Qlow : ∀ s ∈ Set.Icc a b, HasDerivAt (fun t => V t - (K / 2) * (t - a) ^ 2) (V' s - K * (s - a)) s := fun s hs => by
    refine ((hV1 s hs).sub ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (K / 2))).congr_deriv ?_; simp only [id_eq]; ring
  have hd_Qup : ∀ s ∈ Set.Icc a b, HasDerivAt (fun t => V t - (M / 2) * (t - a) ^ 2) (V' s - M * (s - a)) s := fun s hs => by
    refine ((hV1 s hs).sub ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (M / 2))).congr_deriv ?_; simp only [id_eq]; ring
  have hQ_low : MonotoneOn (fun s => V s - (K / 2) * (s - a) ^ 2) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (continuousOn_of_forall_continuousAt fun s hs => (hd_Qlow s hs).continuousAt)
      (fun s hs => (hd_Qlow s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by rw [(hd_Qlow s (interior_subset hs)).deriv]; linarith [(hslope s (interior_subset hs)).1]
  have hQ_up : AntitoneOn (fun s => V s - (M / 2) * (s - a) ^ 2) (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (continuousOn_of_forall_continuousAt fun s hs => (hd_Qup s hs).continuousAt)
      (fun s hs => (hd_Qup s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by rw [(hd_Qup s (interior_subset hs)).deriv]; linarith [(hslope s (interior_subset hs)).2]
  have h1 := hQ_low ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hQ_up ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at h1 h2
  refine ⟨(hslope b ⟨hab, le_rfl⟩).1, by linarith, by linarith⟩

/-- Symmetric 2nd-order convexity sandwich on `[a, b]` with `V'(b) = 0` and `K ≤ V'' ≤ M`. -/
theorem convex_quad_sandwich_left {V V' V'' : ℝ → ℝ} {a b K M : ℝ} (hab : a ≤ b)
    (hV1 : ∀ s ∈ Set.Icc a b, HasDerivAt V (V' s) s)
    (hV2 : ∀ s ∈ Set.Icc a b, HasDerivAt V' (V'' s) s)
    (hVb : V' b = 0)
    (hK : ∀ s ∈ Set.Icc a b, K ≤ V'' s) (hM : ∀ s ∈ Set.Icc a b, V'' s ≤ M) :
    V' a ≤ -K * (b - a) ∧
    (K / 2) * (b - a) ^ 2 ≤ V a - V b ∧ V a - V b ≤ (M / 2) * (b - a) ^ 2 := by
  let W : ℝ → ℝ := fun s => V (-s)
  let W' : ℝ → ℝ := fun s => -V' (-s)
  let W'' : ℝ → ℝ := fun s => V'' (-s)
  have hW1 : ∀ s ∈ Set.Icc (-b) (-a), HasDerivAt W (W' s) s := fun s hs => by
    have hmem : -s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ((hV1 (-s) hmem).comp s (hasDerivAt_id s).neg).congr_deriv ?_; dsimp only [W']; ring
  have hW2 : ∀ s ∈ Set.Icc (-b) (-a), HasDerivAt W' (W'' s) s := fun s hs => by
    have hmem : -s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ((hV2 (-s) hmem).comp s (hasDerivAt_id s).neg).neg.congr_deriv ?_; dsimp only [W'']; ring
  have hres := convex_quad_sandwich_right (V := W) (V' := W') (V'' := W'') (a := -b) (b := -a)
    (by linarith) hW1 hW2 (by dsimp only [W']; rw [neg_neg, hVb, neg_zero])
    (fun s hs => hK (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs => hM (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  dsimp only [W, W'] at hres
  rw [neg_neg, neg_neg, show -a - -b = b - a by ring] at hres
  exact ⟨by linarith [hres.1], hres.2.1, hres.2.2⟩

/-- Steps 1–3 setup: lower bound `-L'(u) ≥ (c_lo/2)(e^{2u}-1)`, `u = exp(y/2)` change of variables
    with global integrability and positivity `M m > 0`, and unique mode sequence `uSeq n → ∞`. -/
theorem logConcave_kernel_cov_and_mode {Φ : ℝ → ℝ} {c_lo C_1 : ℝ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 < Φ u)
    (hd1 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2 : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_0 : deriv (fun t => Real.log (Φ t)) 0 = 0)
    (hL1_np : ∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo : ∀ u : ℝ, 0 ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi : ∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u)) :
    let L : ℝ → ℝ := fun t => Real.log (Φ t)
    (∀ u : ℝ, 0 ≤ u → (c_lo / 2) * (Real.exp (2 * u) - 1) ≤ -deriv L u) ∧
    (∀ m : ℕ,
      Integrable (fun y : ℝ => Real.exp (((m : ℝ) + 1 / 2) * y + L (Real.exp (y / 2)))) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * Φ u) =
        (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (((m : ℝ) + 1 / 2) * y + L (Real.exp (y / 2))) ∧
      0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * Φ u) ∧
    ∃ uSeq : ℕ → ℝ,
      (∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1) ∧
      Tendsto uSeq atTop atTop := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (Φ t)
  let M : ℕ → ℝ := fun n => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
  -- Step 1: Lower bound `-L'(u) ≥ (c_lo / 2) * (exp(2u) - 1)` and upper bound `L(u) ≤ L(0) - (c_lo / 2) * u^2`
  have hL1_lo : ∀ u : ℝ, 0 ≤ u → (c_lo / 2) * (Real.exp (2 * u) - 1) ≤ -deriv L u := fun u hu => by
    let g : ℝ → ℝ := fun t => -deriv L t - (c_lo / 2) * (Real.exp (2 * t) - 1)
    have hg_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (-iteratedDeriv 2 L t - c_lo * Real.exp (2 * t)) t := fun t ht => by
      have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      refine ((hd2 t ht).neg.sub ((h2.exp.sub_const 1).const_mul (c_lo / 2))).congr_deriv ?_; ring
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuousOn_of_forall_continuousAt fun t ht => (hg_d t (Set.mem_Ici.mp ht)).continuousAt)
        (fun t ht => (hg_d t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          rw [(hg_d t ht0).deriv]; linarith [hL2_lo t ht0]
    have h0 := hg_mono (le_refl (0 : ℝ)) hu hu
    dsimp only [g] at h0; rw [hL1_0] at h0; simp at h0; linarith
  have hL_upper_sq : ∀ u : ℝ, 0 ≤ u → L u ≤ L 0 - (c_lo / 2) * u ^ 2 := fun u hu => by
    have hL_anti : AntitoneOn (fun t => L t + (c_lo / 2) * t ^ 2) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuousOn_of_forall_continuousAt fun t ht =>
          ((hd1 t (Set.mem_Ici.mp ht)).add ((hasDerivAt_pow 2 t).const_mul (c_lo / 2))).continuousAt)
        (fun t ht => ((hd1 t (le_of_lt (by simpa [interior_Ici] using ht))).add
          ((hasDerivAt_pow 2 t).const_mul (c_lo / 2))).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have hd : HasDerivAt (fun s => L s + (c_lo / 2) * s ^ 2) (deriv L t + c_lo * t) t := by
            refine ((hd1 t ht0).add ((hasDerivAt_pow 2 t).const_mul (c_lo / 2))).congr_deriv ?_; ring
          rw [hd.deriv]
          have he : 2 * t ≤ Real.exp (2 * t) - 1 := by linarith [Real.add_one_le_exp (2 * t)]
          have h1 := hL1_lo t ht0
          nlinarith
    have h0 := hL_anti (le_refl (0 : ℝ)) hu hu
    dsimp only at h0; ring_nf at h0 ⊢; linarith
  have hPhi_upper_sq : ∀ u : ℝ, 0 ≤ u → Φ u ≤ Φ 0 * Real.exp (-(c_lo / 2) * u ^ 2) := fun u hu => by
    have h := Real.exp_le_exp.mpr (hL_upper_sq u hu)
    rw [Real.exp_log (hpos u hu), Real.exp_sub, Real.exp_log (hpos 0 le_rfl), div_eq_mul_inv,
      ← Real.exp_neg] at h
    simpa [neg_mul] using h
  have hPhi_cont : ContinuousOn Φ (Set.Ici 0) := by
    have heq : Set.EqOn Φ (fun t => Real.exp (L t)) (Set.Ici 0) := fun t ht => (Real.exp_log (hpos t ht)).symm
    exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_of_forall_continuousAt fun t ht => (hd1 t (Set.mem_Ici.mp ht)).continuousAt)).congr heq
  -- Step 2: Change of variables `u = exp(y/2)` and global integrability on `ℝ`
  have hcov_int : ∀ m : ℕ,
      Integrable (fun y : ℝ => Real.exp (((m : ℝ) + 1 / 2) * y + L (Real.exp (y / 2)))) ∧
      M m = (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (((m : ℝ) + 1 / 2) * y + L (Real.exp (y / 2))) ∧
      0 < M m := by
    intro m
    let g : ℝ → ℝ := fun y => Real.exp (((m : ℝ) + 1 / 2) * y + L (Real.exp (y / 2)))
    have hg_pos : ∀ y : ℝ, 0 < g y := fun y => Real.exp_pos _
    have hg_cont : Continuous g := by
      refine Real.continuous_exp.comp ((continuous_const.mul continuous_id).add ?_)
      have hexp2 : Continuous (fun y : ℝ => Real.exp (y / 2)) :=
        Real.continuous_exp.comp (continuous_id.div_const 2)
      exact continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (f := fun t => Real.exp (t / 2)) (g := L)
          (hd1 (Real.exp (y / 2)) (Real.exp_pos _).le).continuousAt hexp2.continuousAt
    -- Dominate `g y` by `C_m * exp(-(1/2) * |y|)` on all `ℝ`!
    have hC_pos : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, g y ≤ C * Real.exp (-(1 / 2 : ℝ) * |y|) := by
      have hfac : ∀ {t : ℝ}, 0 ≤ t → t ^ (2 * m + 2) * Real.exp (-(c_lo / 2) * t) ≤
          (Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2) :=
        fun ht => pow_mul_exp_neg_le_fact (2 * m + 2) (by positivity) ht
      let C : ℝ := Φ 0 * (1 + (Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2))
      refine ⟨C, by have := hpos 0 le_rfl; positivity, fun y => ?_⟩
      have hgy : g y = Real.exp (((m : ℝ) + 1 / 2) * y) * Φ (Real.exp (y / 2)) := by
        dsimp only [g]; rw [Real.exp_add, Real.exp_log (hpos _ (Real.exp_pos _).le)]
      rw [hgy]
      have hphi_bd : Φ (Real.exp (y / 2)) ≤ Φ 0 * Real.exp (-(c_lo / 2) * Real.exp y) := by
        have h1 := hPhi_upper_sq (Real.exp (y / 2)) (Real.exp_pos _).le
        rw [show (Real.exp (y / 2)) ^ 2 = Real.exp y by rw [sq, ← Real.exp_add]; congr 1; ring] at h1
        exact h1
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [abs_of_nonpos hy0]
        have he_le : Real.exp (((m : ℝ) + 1 / 2) * y) ≤ Real.exp (-(1 / 2 : ℝ) * (-y)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hphi_le : Φ (Real.exp (y / 2)) ≤ Φ 0 :=
          hphi_bd.trans (mul_le_of_le_one_right (hpos 0 le_rfl).le
            (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos y])))
        calc Real.exp (((m : ℝ) + 1 / 2) * y) * Φ (Real.exp (y / 2))
            ≤ Real.exp (-(1 / 2 : ℝ) * (-y)) * Φ 0 := mul_le_mul he_le hphi_le (hpos _ (Real.exp_pos _).le).le (Real.exp_pos _).le
          _ ≤ C * Real.exp (-(1 / 2 : ℝ) * (-y)) := by
              dsimp only [C]
              have hnn : 0 ≤ Φ 0 * ((Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2)) *
                  Real.exp (-(1 / 2 : ℝ) * (-y)) := by have := hpos 0 le_rfl; positivity
              linarith
      · rw [abs_of_pos hy0]
        have hpow_eq : Real.exp (((m : ℝ) + 1 / 2) * y) * Real.exp ((1 / 2 : ℝ) * y) = (Real.exp y) ^ (m + 1) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
        have hpow_le : (Real.exp y) ^ (m + 1) ≤ (Real.exp y) ^ (2 * m + 2) :=
          pow_le_pow_right₀ (Real.one_le_exp hy0.le) (by lia)
        have h2 := hfac (Real.exp_pos y).le
        have hmul : Real.exp (((m : ℝ) + 1 / 2) * y) * Φ (Real.exp (y / 2)) * Real.exp ((1 / 2 : ℝ) * y) ≤
            Φ 0 * ((Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2)) := by
          calc Real.exp (((m : ℝ) + 1 / 2) * y) * Φ (Real.exp (y / 2)) * Real.exp ((1 / 2 : ℝ) * y)
              = (Real.exp (((m : ℝ) + 1 / 2) * y) * Real.exp ((1 / 2 : ℝ) * y)) * Φ (Real.exp (y / 2)) := by ring
            _ ≤ (Real.exp y) ^ (2 * m + 2) * (Φ 0 * Real.exp (-(c_lo / 2) * Real.exp y)) :=
                mul_le_mul (hpow_eq ▸ hpow_le) hphi_bd (hpos _ (Real.exp_pos _).le).le (by positivity)
            _ = Φ 0 * ((Real.exp y) ^ (2 * m + 2) * Real.exp (-(c_lo / 2) * Real.exp y)) := by ring
            _ ≤ Φ 0 * ((Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2)) :=
                mul_le_mul_of_nonneg_left h2 (hpos 0 le_rfl).le
        have h3 : Real.exp (((m : ℝ) + 1 / 2) * y) * Φ (Real.exp (y / 2)) ≤
            Φ 0 * ((Nat.factorial (2 * m + 2) : ℝ) / (c_lo / 2) ^ (2 * m + 2)) * Real.exp (-(1 / 2 : ℝ) * y) := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact hmul
        refine h3.trans ?_
        dsimp only [C]; nlinarith [hpos 0 le_rfl, Real.exp_pos (-(1 / 2 : ℝ) * y)]
    obtain ⟨C, _, hCbd⟩ := hC_pos
    have hexp_int := (integrable_and_integral_abs_pow_exp_neg 0 (by norm_num : (0 : ℝ) < 1 / 2)).2.2.1
    have hg_int : Integrable g := (hexp_int.const_mul C).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (hg_pos y)]
        simpa [pow_zero, one_mul] using hCbd y)
    have hcov : M m = (1 / 2 : ℝ) * ∫ y : ℝ, g y := by
      have himg : (fun y : ℝ => Real.exp (y / 2)) '' Set.univ = Set.Ioi (0 : ℝ) := by
        ext u; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ Real.exp_pos _, fun hu => ⟨2 * Real.log u, by rw [show 2 * Real.log u / 2 = Real.log u by ring, Real.exp_log hu]⟩⟩
      dsimp only [M]
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun y => (1 / 2 : ℝ) * Real.exp (y / 2))
        MeasurableSet.univ
        (fun y _ => by
          have hl : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
          exact (hl.exp.congr_deriv (by ring)).hasDerivWithinAt)
        (fun x _ y _ hxy => by linarith [Real.exp_injective hxy]),
        setIntegral_univ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [smul_eq_mul, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
      dsimp only [g]
      rw [Real.exp_add, Real.exp_log (hpos _ (Real.exp_pos _).le), ← Real.exp_natCast_mul]
      have hpow : Real.exp (y / 2) * Real.exp (((2 * m : ℕ) : ℝ) * (y / 2)) = Real.exp (((m : ℝ) + 1 / 2) * y) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [← hpow]; ring
    have hM_pos : 0 < M m := by
      rw [hcov]; refine mul_pos (by norm_num) ?_
      have h1 : (0 : ℝ) < ∫ y in Set.Icc (0 : ℝ) 1, g y := by
        have hmin : 0 < Real.exp (L (Real.exp (1 / 2))) := Real.exp_pos _
        have hL_anti : AntitoneOn L (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (continuousOn_of_forall_continuousAt fun t ht => (hd1 t (Set.mem_Ici.mp ht)).continuousAt)
            (fun t ht => (hd1 t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt)
            fun t ht => by rw [(hd1 t (le_of_lt (by simpa [interior_Ici] using ht))).deriv]; exact hL1_np t (le_of_lt (by simpa [interior_Ici] using ht))
        have hbd_I : ∀ y ∈ Set.Icc (0 : ℝ) 1, Real.exp (L (Real.exp (1 / 2))) ≤ g y := fun y hy =>
          Real.exp_le_exp.mpr (by
            have he : Real.exp (y / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hy.2])
            have hLle := hL_anti (Real.exp_pos _).le (Real.exp_pos _).le he
            nlinarith [hy.1])
        calc (0 : ℝ) < Real.exp (L (Real.exp (1 / 2))) * 1 := by linarith
          _ = ∫ _y in Set.Icc (0 : ℝ) 1, Real.exp (L (Real.exp (1 / 2))) := by simp
          _ ≤ ∫ y in Set.Icc (0 : ℝ) 1, g y :=
            setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn measurableSet_Icc hbd_I
      exact h1.trans_le (setIntegral_le_integral hg_int (Eventually.of_forall fun y => (hg_pos y).le))
    exact ⟨hg_int, hcov, hM_pos⟩
  -- Step 3: Existence & growth of unique mode `u_n > 0` with `-u_n L'(u_n) = 2n + 1`
  have hmode_ex : ∀ n : ℕ, ∃ u : ℝ, 0 < u ∧ -u * deriv L u = 2 * (n : ℝ) + 1 := fun n => by
    let h : ℝ → ℝ := fun u => -u * deriv L u
    have hh_cont : ContinuousOn h (Set.Ici 0) :=
      continuous_neg.continuousOn.mul (continuousOn_of_forall_continuousAt fun u hu => (hd2 u (Set.mem_Ici.mp hu)).continuousAt)
    have hh0 : h 0 = 0 := by simp [h]
    set R : ℝ := max 1 ((4 * (n : ℝ) + 4) / c_lo)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hhR : 2 * (n : ℝ) + 1 ≤ h R := by
      have h1 := hL1_lo R hR_pos.le
      have he : 2 * R ≤ Real.exp (2 * R) - 1 := by linarith [Real.add_one_le_exp (2 * R)]
      have hR_ge1 : 1 ≤ R := le_max_left _ _
      have hR_ge2 : (4 * (n : ℝ) + 4) / c_lo ≤ R := le_max_right _ _
      have hmul : 4 * (n : ℝ) + 4 ≤ c_lo * R := by
        have := (div_le_iff₀ hc_lo).mp hR_ge2; linarith
      dsimp only [h]
      have hstep : c_lo * R ^ 2 ≤ -R * deriv L R := by nlinarith
      nlinarith
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hR_pos.le (hh_cont.mono (fun _ ht => ht.1))
      ⟨by rw [hh0]; positivity, hhR⟩
    have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 fun h0 => by
      rw [← h0, hh0] at hu_eq; linarith
    exact ⟨u, hu_pos, hu_eq⟩
  let uSeq : ℕ → ℝ := fun n => Classical.choose (hmode_ex n)
  have huSeq : ∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1 :=
    fun n => Classical.choose_spec (hmode_ex n)
  have huSeq_tendsto : Tendsto uSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro A
    set A' := max A 1
    have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (C_1 * A' * Real.exp (2 * A'))
    refine ⟨N, fun n hn => ?_⟩
    by_contra hlt; push Not at hlt
    have hu_le : uSeq n ≤ A' := le_trans hlt.le (le_max_left _ _)
    have h1 := (huSeq n).2
    have h2 := hL1_hi (uSeq n) (huSeq n).1.le
    have h3 : 2 * (n : ℝ) + 1 ≤ C_1 * A' * Real.exp (2 * A') := by
      calc 2 * (n : ℝ) + 1 = uSeq n * (-deriv L (uSeq n)) := by linarith
        _ ≤ uSeq n * (C_1 * Real.exp (2 * uSeq n)) := mul_le_mul_of_nonneg_left h2 (huSeq n).1.le
        _ ≤ A' * (C_1 * Real.exp (2 * A')) :=
            mul_le_mul hu_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC1.le)
              (by positivity) hA'_pos.le
        _ = C_1 * A' * Real.exp (2 * A') := by ring
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact ⟨hL1_lo, hcov_int, uSeq, huSeq, huSeq_tendsto⟩

end

#print axioms gronwall_logDeriv_exp_upper
#print axioms exp_taylor_rem_abs_le
#print axioms logConcave_kernel_cov_and_mode

end ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
