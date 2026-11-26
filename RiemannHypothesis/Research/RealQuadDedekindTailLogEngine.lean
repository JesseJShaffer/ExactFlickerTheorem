module

public import RiemannHypothesis.Research.RealQuadDedekindMainLogHelpers
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
public import RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
public import RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindTailLogEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselConvHelpers
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindBesselKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindMainLogHelpers

@[expose] public section

/-!
# `GRH25.2` — Real Quadratic Dedekind Half-Scale Tail & Log-Curvature Engine

For every real character lift `(D, χ, χZ)` (`D ≥ 2`, `IsRealCharLift D χ χZ`), establishes
positivity, `C²` log-derivatives, uniform exponential curvature sandwich
`(77/10)(π/√D) e^{2w} ≤ -L''(w) ≤ (85/10)(π/√D) e^{2w}`, first log-slope bound
`-L'(w) ≤ (41/10)(π/√D) e^{2w}`, and seam ratio `1/3 ≤ (-L'(w₁))/(-L''(w₁)) ≤ 3/5`
on the branchless seam `w ≥ realQuadSeamW1 D` (`z ≥ 36`), discharging all hypotheses of
`tail_logConcave_expCurvature_kernel_gorz`.
-/

private theorem realQuadTailTerm_hasDerivAt {D : ℕ} (hD2 : 2 ≤ D) (χZ : ℤ → ℤ) (k : ℕ) (w : ℝ) :
    HasDerivAt (realQuadTailTerm D χZ 0 k) (realQuadTailTerm D χZ 1 k w) w ∧
    HasDerivAt (realQuadTailTerm D χZ 1 k) (realQuadTailTerm D χZ 2 k w) w := by
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  have hz_pos : 0 < realQuadZ D w := realQuadZ_pos hD2 w
  have hm_pos : 0 < m := by positivity
  have hy_pos : 0 < m * realQuadZ D w := mul_pos hm_pos hz_pos
  have hy_d : HasDerivAt (fun t => m * realQuadZ D t) (2 * (m * realQuadZ D w)) w :=
    ((realQuadZ_hasDerivAt D w).const_mul m).congr_deriv (by ring)
  have hf := besselKernelF0_derivs_and_pos_bounds.1 hy_pos
  have hd0 : HasDerivAt (realQuadTailTerm D χZ 0 k) (realQuadTailTerm D χZ 1 k w) w := by
    have hcomp := (hf.1.comp w hy_d).const_mul (quadDivisorSum χZ (k + 2))
    exact hcomp.congr_deriv (by unfold realQuadTailTerm; simp only; dsimp only [m]; ring)
  have hd1 : HasDerivAt (realQuadTailTerm D χZ 1 k) (realQuadTailTerm D χZ 2 k w) w := by
    have h2y : HasDerivAt (fun t => 2 * (m * realQuadZ D t)) (4 * (m * realQuadZ D w)) w :=
      (hy_d.const_mul 2).congr_deriv (by ring)
    have hf1 := hf.2.comp w hy_d
    have hprod := (h2y.mul hf1).const_mul (quadDivisorSum χZ (k + 2))
    exact hprod.congr_deriv (by unfold realQuadTailTerm; simp only [Function.comp_apply]; dsimp only [m]; ring)
  exact ⟨hd0, hd1⟩

private theorem tailTerm_pointwise_norm_le {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    {w : ℝ} (hw12 : 12 ≤ realQuadZ D w) (j k : ℕ) (hj : j ≤ 2) :
    let z := realQuadZ D w
    let m : ℝ := ((k + 2 : ℕ) : ℝ)
    ‖realQuadTailTerm D χZ j k w‖ ≤
      (if j = 0 then m ^ 3 * z ^ 2
       else if j = 1 then 4 * m ^ 4 * z ^ 3
       else 8 * m ^ 4 * z ^ 3 + 20 * m ^ 5 * z ^ 4) *
        Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z := by
  dsimp only
  set z : ℝ := realQuadZ D w
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  have hz_pos : 0 < z := by linarith
  have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hmz3 : 3 ≤ m * z := by nlinarith
  have hprops := isRealCharLift_props hD2 hlift
  have hqd := (quadDivisorSum_props hprops.2.1 hprops.2.2.1).2 (k + 2)
  have hq_abs : |quadDivisorSum χZ (k + 2)| ≤ m := by simpa only [m] using hqd
  have hf := besselKernelF0_derivs_and_pos_bounds.2 hmz3
  have hK0_bd : besselK0 (m * z) ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z := by
    have h := (besselK0_scale_ratio_bounds hm1 hz_pos).1
    rwa [show -(m - 1) * z = -((k + 1 : ℕ) : ℝ) * z by dsimp only [m]; push_cast; ring] at h
  have hm_nn : 0 ≤ m := by positivity
  rcases Nat.le_succ_iff.mp hj with hj1 | rfl
  · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
    · have rfl_j : j = 0 := Nat.le_zero.mp hj0
      subst rfl_j
      unfold realQuadTailTerm; simp only [↓reduceIte, Real.norm_eq_abs]; rw [abs_mul, abs_of_pos hf.1]
      calc |quadDivisorSum χZ (k + 2)| * besselKernelF0 (m * z)
          ≤ m * ((m * z) ^ 2 * besselK0 (m * z)) := mul_le_mul hq_abs hf.2.2.1 hf.1.le hm_nn
        _ = m ^ 3 * z ^ 2 * besselK0 (m * z) := by ring
        _ ≤ m ^ 3 * z ^ 2 * (Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z) :=
            mul_le_mul_of_nonneg_left hK0_bd (by positivity)
        _ = m ^ 3 * z ^ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z := by ring
    · unfold realQuadTailTerm; simp only [Nat.one_ne_zero, ↓reduceIte, Real.norm_eq_abs]; rw [abs_mul]
      have hfb1 : |2 * (m * z) * besselKernelF0Deriv1 (m * z)| ≤ 4 * m ^ 3 * z ^ 3 * besselK0 (m * z) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (m * z))]
        have h := mul_le_mul_of_nonneg_left hf.2.2.2.2.1 (by positivity : 0 ≤ 2 * (m * z))
        linarith [h]
      calc |quadDivisorSum χZ (k + 2)| * |2 * (m * z) * besselKernelF0Deriv1 (m * z)|
          ≤ m * (4 * m ^ 3 * z ^ 3 * besselK0 (m * z)) := mul_le_mul hq_abs hfb1 (abs_nonneg _) hm_nn
        _ = 4 * m ^ 4 * z ^ 3 * besselK0 (m * z) := by ring
        _ ≤ 4 * m ^ 4 * z ^ 3 * (Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z) :=
            mul_le_mul_of_nonneg_left hK0_bd (by positivity)
        _ = 4 * m ^ 4 * z ^ 3 * Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z := by ring
  · unfold realQuadTailTerm; simp only [Nat.reduceEqDiff, ↓reduceIte, Real.norm_eq_abs]; rw [abs_mul]
    have hfb2 : |4 * (m * z) * besselKernelF0Deriv1 (m * z) +
          4 * (m * z) ^ 2 * besselKernelF0Deriv2 (m * z)| ≤
        (8 * m ^ 3 * z ^ 3 + 20 * m ^ 4 * z ^ 4) * besselK0 (m * z) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (m * z)),
        abs_mul, abs_of_pos (by positivity : 0 < 4 * (m * z) ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hf.2.2.2.2.1 (by positivity : 0 ≤ 4 * (m * z))
      have h2 := mul_le_mul_of_nonneg_left hf.2.2.2.2.2 (by positivity : 0 ≤ 4 * (m * z) ^ 2)
      linarith
    calc |quadDivisorSum χZ (k + 2)| * |4 * (m * z) * besselKernelF0Deriv1 (m * z) +
            4 * (m * z) ^ 2 * besselKernelF0Deriv2 (m * z)|
        ≤ m * ((8 * m ^ 3 * z ^ 3 + 20 * m ^ 4 * z ^ 4) * besselK0 (m * z)) :=
          mul_le_mul hq_abs hfb2 (abs_nonneg _) hm_nn
      _ = (8 * m ^ 4 * z ^ 3 + 20 * m ^ 5 * z ^ 4) * besselK0 (m * z) := by ring
      _ ≤ (8 * m ^ 4 * z ^ 3 + 20 * m ^ 5 * z ^ 4) * (Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z) :=
          mul_le_mul_of_nonneg_left hK0_bd (by positivity)
      _ = (8 * m ^ 4 * z ^ 3 + 20 * m ^ 5 * z ^ 4) * Real.exp (-((k + 1 : ℕ) : ℝ) * z) * besselK0 z := by ring

private theorem summable_m_pow_exp_neg {p : ℕ} {z : ℝ} (hz : 0 < z) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) ∧
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) ≤
      Real.exp (-z / 2) * ((Nat.factorial p : ℝ) / (z / 4) ^ p) / (1 - Real.exp (-z / 2)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-z / 2)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hle : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z) ≤
      (Real.exp (-z / 2) * ((Nat.factorial p : ℝ) / (z / 4) ^ p)) * (Real.exp (-z / 2)) ^ k := fun k => by
    have hp := pow_mul_exp_neg_le_const p (a := z / 4) (y := ((k + 2 : ℕ) : ℝ)) (by linarith) (by positivity)
    have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * z) ≤
        Real.exp (-z / 2) * Real.exp (-(z / 4) * ((k + 2 : ℕ) : ℝ)) * (Real.exp (-z / 2)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      push_cast; nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ p)
    have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos (-z / 2)).le)
      (pow_nonneg (Real.exp_pos (-z / 2)).le k)
    linarith
  have hsm : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle (hgeo.mul_left _)
  have hsum := hsm.tsum_le_tsum hle (hgeo.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))] at hsum
  exact ⟨hsm, hsum.trans_eq (by ring)⟩

private theorem realQuadTail_local_dom {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    {w : ℝ} (hw : realQuadSeamW1 D - 1 / 2 < w) (j : ℕ) (hj : j ≤ 2) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∀ k : ℕ, ∀ t ∈ Metric.ball w r, ‖realQuadTailTerm D χZ j k t‖ ≤ C * (Real.exp (-6)) ^ k) := by
  set r : ℝ := min (1 / 4 : ℝ) ((w - (realQuadSeamW1 D - 1 / 2)) / 2)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  set Zmax : ℝ := realQuadZ D (w + 1 / 4)
  have hZmax_pos : 0 < Zmax := realQuadZ_pos hD2 (w + 1 / 4)
  set C : ℝ := ((Nat.factorial 5 : ℝ) / 6 ^ 5 + 4 * ((Nat.factorial 4 : ℝ) / 6 ^ 4) +
      8 * ((Nat.factorial 4 : ℝ) / 6 ^ 4) + 20 * ((Nat.factorial 5 : ℝ) / 6 ^ 5)) *
    (Zmax ^ 2 + Zmax ^ 3 + Zmax ^ 4) * besselK0 12
  have hC : 0 ≤ C := by have := (besselK0_pos_and_derivs (by norm_num : (0 : ℝ) < 12)).1; positivity
  refine ⟨r, C, hr, hC, fun k t ht => ?_⟩
  have ht_dist : |t - w| < r := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
  have ht_lo : realQuadSeamW1 D - 1 / 2 < t := by
    have := (abs_lt.mp ht_dist).1; have := min_le_right (1 / 4 : ℝ) ((w - (realQuadSeamW1 D - 1 / 2)) / 2); linarith
  have ht_hi : t ≤ w + 1 / 4 := by
    have := (abs_lt.mp ht_dist).2; have := min_le_left (1 / 4 : ℝ) ((w - (realQuadSeamW1 D - 1 / 2)) / 2); linarith
  have hzt12 : 12 ≤ realQuadZ D t := ((realQuadZ_bounds hD2).1 t ht_lo).le
  have hzt_hi : realQuadZ D t ≤ Zmax := by dsimp only [Zmax]; unfold realQuadZ; gcongr
  have hK12 : besselK0 (realQuadZ D t) ≤ besselK0 12 := by
    have hs := (besselK0_scale_ratio_bounds (a := realQuadZ D t / 12) (z := 12)
      ((one_le_div (by norm_num)).mpr hzt12) (by norm_num)).1
    rw [show realQuadZ D t / 12 * 12 = realQuadZ D t by ring] at hs
    have he1 : Real.exp (-(realQuadZ D t / 12 - 1) * 12) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact hs.trans (mul_le_of_le_one_left (besselK0_pos_and_derivs (by norm_num : (0 : ℝ) < 12)).1.le he1)
  have hexp_k : Real.exp (-((k + 1 : ℕ) : ℝ) * realQuadZ D t) ≤
      Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) * (Real.exp (-6)) ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    push_cast; nlinarith
  have hm3 : ((k + 2 : ℕ) : ℝ) ^ 3 * Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) ≤ (Nat.factorial 5 : ℝ) / 6 ^ 5 := by
    have hm1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm35 : ((k + 2 : ℕ) : ℝ) ^ 3 ≤ ((k + 2 : ℕ) : ℝ) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
    have hp := pow_mul_exp_neg_le_const 5 (a := (6 : ℝ)) (y := ((k + 2 : ℕ) : ℝ)) (by norm_num) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm35 (Real.exp_pos _).le).trans hp
  have hm4 : ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) ≤ (Nat.factorial 4 : ℝ) / 6 ^ 4 :=
    pow_mul_exp_neg_le_const 4 (a := 6) (by norm_num) (by positivity)
  have hm5 : ((k + 2 : ℕ) : ℝ) ^ 5 * Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) ≤ (Nat.factorial 5 : ℝ) / 6 ^ 5 :=
    pow_mul_exp_neg_le_const 5 (a := 6) (by norm_num) (by positivity)
  have hbase := tailTerm_pointwise_norm_le hD2 hlift hzt12 j k hj
  have hzt_nn : 0 ≤ realQuadZ D t := (realQuadZ_pos hD2 t).le
  have hz2 : realQuadZ D t ^ 2 ≤ Zmax ^ 2 := pow_le_pow_left₀ hzt_nn hzt_hi 2
  have hz3 : realQuadZ D t ^ 3 ≤ Zmax ^ 3 := pow_le_pow_left₀ hzt_nn hzt_hi 3
  have hz4 : realQuadZ D t ^ 4 ≤ Zmax ^ 4 := pow_le_pow_left₀ hzt_nn hzt_hi 4
  set zsum : ℝ := Zmax ^ 2 + Zmax ^ 3 + Zmax ^ 4
  have hpref : (if j = 0 then ((k + 2 : ℕ) : ℝ) ^ 3 * realQuadZ D t ^ 2
        else if j = 1 then 4 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3
        else 8 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3 + 20 * ((k + 2 : ℕ) : ℝ) ^ 5 * realQuadZ D t ^ 4) *
      Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) ≤
      ((Nat.factorial 5 : ℝ) / 6 ^ 5 + 4 * ((Nat.factorial 4 : ℝ) / 6 ^ 4) +
        8 * ((Nat.factorial 4 : ℝ) / 6 ^ 4) + 20 * ((Nat.factorial 5 : ℝ) / 6 ^ 5)) * zsum := by
    rcases Nat.le_succ_iff.mp hj with hj1 | rfl
    · rcases Nat.le_succ_iff.mp hj1 with hj0 | rfl
      · have rfl_j : j = 0 := Nat.le_zero.mp hj0; subst rfl_j; simp only [↓reduceIte]
        have hz : realQuadZ D t ^ 2 ≤ zsum := by dsimp only [zsum]; linarith [sq_nonneg Zmax, pow_nonneg hZmax_pos.le 3, pow_nonneg hZmax_pos.le 4]
        nlinarith [mul_le_mul hm3 hz (by positivity) (by positivity),
          show (0 : ℝ) ≤ (Nat.factorial 4 : ℝ) / 6 ^ 4 by positivity,
          show (0 : ℝ) ≤ (Nat.factorial 5 : ℝ) / 6 ^ 5 by positivity]
      · simp only [Nat.one_ne_zero, ↓reduceIte]
        have hz : realQuadZ D t ^ 3 ≤ zsum := by dsimp only [zsum]; linarith [sq_nonneg Zmax, pow_nonneg hZmax_pos.le 4]
        nlinarith [mul_le_mul hm4 hz (by positivity) (by positivity),
          show (0 : ℝ) ≤ (Nat.factorial 4 : ℝ) / 6 ^ 4 by positivity,
          show (0 : ℝ) ≤ (Nat.factorial 5 : ℝ) / 6 ^ 5 by positivity]
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      have hz3s : realQuadZ D t ^ 3 ≤ zsum := by dsimp only [zsum]; linarith [sq_nonneg Zmax, pow_nonneg hZmax_pos.le 4]
      have hz4s : realQuadZ D t ^ 4 ≤ zsum := by dsimp only [zsum]; linarith [sq_nonneg Zmax, pow_nonneg hZmax_pos.le 3]
      have h1 := mul_le_mul hm4 hz3s (by positivity) (by positivity)
      have h2 := mul_le_mul hm5 hz4s (by positivity) (by positivity)
      nlinarith [show (0 : ℝ) ≤ zsum by dsimp only [zsum]; positivity]
  have hfull_le : (if j = 0 then ((k + 2 : ℕ) : ℝ) ^ 3 * realQuadZ D t ^ 2
        else if j = 1 then 4 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3
        else 8 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3 + 20 * ((k + 2 : ℕ) : ℝ) ^ 5 * realQuadZ D t ^ 4) *
      Real.exp (-((k + 1 : ℕ) : ℝ) * realQuadZ D t) * besselK0 (realQuadZ D t) ≤ C * (Real.exp (-6)) ^ k := by
    have hif_nn : 0 ≤ (if j = 0 then ((k + 2 : ℕ) : ℝ) ^ 3 * realQuadZ D t ^ 2
        else if j = 1 then 4 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3
        else 8 * ((k + 2 : ℕ) : ℝ) ^ 4 * realQuadZ D t ^ 3 + 20 * ((k + 2 : ℕ) : ℝ) ^ 5 * realQuadZ D t ^ 4) := by
      split_ifs <;> positivity
    have hk_prod := mul_le_mul_of_nonneg_left hexp_k hif_nn
    have hmul_b := mul_le_mul hk_prod hK12 (besselK0_pos_and_derivs (realQuadZ_pos hD2 t)).1.le (by positivity)
    calc (if j = 0 then _ else if j = 1 then _ else _) * Real.exp (-((k + 1 : ℕ) : ℝ) * realQuadZ D t) * besselK0 (realQuadZ D t)
        ≤ ((if j = 0 then _ else if j = 1 then _ else _) * (Real.exp (-6 * ((k + 2 : ℕ) : ℝ)) * (Real.exp (-6)) ^ k)) * besselK0 12 := hmul_b
      _ = ((if j = 0 then _ else if j = 1 then _ else _) * Real.exp (-6 * ((k + 2 : ℕ) : ℝ))) * besselK0 12 * (Real.exp (-6)) ^ k := by ring
      _ ≤ C * (Real.exp (-6)) ^ k := by
          dsimp only [C]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpref (besselK0_pos_and_derivs (by norm_num : (0 : ℝ) < 12)).1.le)
            (pow_nonneg (Real.exp_pos (-6)).le k)
  exact hbase.trans hfull_le

private theorem tail_ratio_div_B0_bounds {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ)
    (hsumm : ∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w → ∀ j ≤ 2, Summable (fun k => realQuadTailTerm D χZ j k w)) :
    (∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w → |realQuadTailSeries D χZ 0 w / realQuadB0 D w| < 1 / 2) ∧
    (∀ w : ℝ, realQuadSeamW1 D ≤ w →
      let z := realQuadZ D w
      z ^ 2 * |realQuadTailSeries D χZ 0 w / realQuadB0 D w| ≤ 1 / 1000 ∧
      z * |realQuadTailSeries D χZ 1 w / realQuadB0 D w| ≤ 1 / 100 ∧
      |realQuadTailSeries D χZ 2 w / realQuadB0 D w| ≤ 1 / 40) := by
  have hdiv_step : ∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w →
      ∀ j ≤ 2, ∀ A : ℝ, 0 ≤ A →
      (∀ k : ℕ, ‖realQuadTailTerm D χZ j k w‖ ≤
        A * ((k + 2 : ℕ) : ℝ) ^ (if j = 0 then 3 else if j = 1 then 4 else 5) *
          Real.exp (-((k + 1 : ℕ) : ℝ) * realQuadZ D w) * besselK0 (realQuadZ D w)) →
      |realQuadTailSeries D χZ j w / realQuadB0 D w| ≤
        (A / (realQuadZ D w * (realQuadZ D w - 2))) *
          (Real.exp (-realQuadZ D w / 2) *
            ((Nat.factorial (if j = 0 then 3 else if j = 1 then 4 else 5) : ℝ) /
              (realQuadZ D w / 4) ^ (if j = 0 then 3 else if j = 1 then 4 else 5)) /
            (1 - Real.exp (-realQuadZ D w / 2))) := fun w hw j hj A hA hterm => by
    set z := realQuadZ D w
    set p := (if j = 0 then 3 else if j = 1 then 4 else 5)
    have hz12 : 12 ≤ z := ((realQuadZ_bounds hD2).1 w hw).le
    have hz_pos : 0 < z := by linarith
    have hk := besselK0_pos_and_derivs hz_pos
    have hf := besselKernelF0_derivs_and_pos_bounds.2 (by linarith : 3 ≤ z)
    have hsp := summable_m_pow_exp_neg (p := p) hz_pos
    have hts : |realQuadTailSeries D χZ j w| ≤ A * besselK0 z *
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) := by
      unfold realQuadTailSeries
      have h1 := norm_tsum_le_tsum_norm (hsumm w hw j hj).norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      rw [← tsum_mul_left]
      exact (hsumm w hw j hj).norm.tsum_le_tsum (fun k => (hterm k).trans_eq (by ring)) (hsp.1.mul_left _)
    have hden_pos : 0 < z * (z - 2) := by nlinarith
    have hdiv : |realQuadTailSeries D χZ j w / realQuadB0 D w| ≤
        (A / (z * (z - 2))) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) := by
      unfold realQuadB0; change |realQuadTailSeries D χZ j w / besselKernelF0 z| ≤ _
      rw [abs_div, abs_of_pos hf.1, div_le_iff₀ hf.1]
      have hts_nn : 0 ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z) :=
        tsum_nonneg fun k => mul_nonneg (pow_nonneg (by positivity) p) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hf.2.1 (mul_nonneg (div_nonneg hA hden_pos.le) hts_nn)
      have hclear : A / (z * (z - 2)) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) *
          (z * (z - 2) * besselK0 z) =
          A * besselK0 z * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ p * Real.exp (-((k + 1 : ℕ) : ℝ) * z)) := by
        field_simp [hz_pos.ne', show z - 2 ≠ 0 by linarith]
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_left hsp.2 (div_nonneg hA hden_pos.le))
  have hr0_12 : ∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w →
      |realQuadTailSeries D χZ 0 w / realQuadB0 D w| < 1 / 2 := fun w hw => by
    set z := realQuadZ D w
    have hz12 : 12 < z := (realQuadZ_bounds hD2).1 w hw
    have hbound := hdiv_step w hw 0 (by norm_num) (z ^ 2) (sq_nonneg z) (fun k => by
      have h := tailTerm_pointwise_norm_le hD2 hlift hz12.le 0 k (by norm_num)
      simp only [↓reduceIte] at h ⊢; exact h.trans_eq (by ring))
    simp only [↓reduceIte, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at hbound
    have he6 : Real.exp (-z / 2) ≤ (1 / 300 : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_bounds.1
    have h1m : (1 / 2 : ℝ) ≤ 1 - Real.exp (-z / 2) := by linarith
    have hz_div : z ^ 2 / (z * (z - 2)) ≤ 6 / 5 := by
      rw [div_le_iff₀ (by nlinarith : 0 < z * (z - 2))]; nlinarith
    have hz4 : (3 : ℝ) ^ 3 ≤ (z / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hnum : 6 / (z / 4) ^ 3 ≤ 6 / 27 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hstep1 : Real.exp (-z / 2) * (6 / (z / 4) ^ 3) / (1 - Real.exp (-z / 2)) ≤
        (1 / 300 : ℝ) * (6 / 27) / (1 / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul he6 hnum (by positivity) (by positivity)) (by norm_num) h1m
    have hrhs : (6 / 5 : ℝ) * ((1 / 300 : ℝ) * (6 / 27) / (1 / 2)) < 1 / 2 := by norm_num
    exact lt_of_le_of_lt (hbound.trans (mul_le_mul hz_div hstep1 (by positivity) (by positivity))) hrhs
  refine ⟨hr0_12, fun w hw => ?_⟩
  set z := realQuadZ D w
  have hz36 : 36 ≤ z := (realQuadZ_bounds hD2).2 w hw
  have h12 : realQuadSeamW1 D - 1 / 2 < w := by linarith
  have he18 : Real.exp (-z / 2) ≤ (1 / 27000000 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_bounds.2
  have h1m : (1 / 2 : ℝ) ≤ 1 - Real.exp (-z / 2) := by linarith
  have hz_rat : z / (z - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb0 := hdiv_step w h12 0 (by norm_num) (z ^ 2) (sq_nonneg z) (fun k => by
    have h := tailTerm_pointwise_norm_le hD2 hlift (by linarith) 0 k (by norm_num)
    simp only [↓reduceIte] at h ⊢; exact h.trans_eq (by ring))
  simp only [↓reduceIte, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at hb0
  have hb1 := hdiv_step w h12 1 (by norm_num) (4 * z ^ 3) (by positivity) (fun k => by
    have h := tailTerm_pointwise_norm_le hD2 hlift (by linarith) 1 k (by norm_num)
    simp only [Nat.one_ne_zero, ↓reduceIte] at h ⊢; exact h.trans_eq (by ring))
  simp only [Nat.one_ne_zero, ↓reduceIte, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hb1
  have hb2 := hdiv_step w h12 2 (by norm_num) (8 * z ^ 3 + 20 * z ^ 4) (by positivity) (fun k => by
    have h := tailTerm_pointwise_norm_le hD2 hlift (by linarith) 2 k (by norm_num)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    have hm1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm45 : ((k + 2 : ℕ) : ℝ) ^ 4 ≤ ((k + 2 : ℕ) : ℝ) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hm45 (by positivity : 0 ≤ 8 * z ^ 3)
    have hle2 : 8 * ((k + 2 : ℕ) : ℝ) ^ 4 * z ^ 3 + 20 * ((k + 2 : ℕ) : ℝ) ^ 5 * z ^ 4 ≤
        (8 * z ^ 3 + 20 * z ^ 4) * ((k + 2 : ℕ) : ℝ) ^ 5 := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 (Real.exp_pos _).le)
      (besselK0_pos_and_derivs (by linarith)).1.le))
  simp only [Nat.reduceEqDiff, ↓reduceIte, show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]] at hb2
  have hz4_lb : (36 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz36 4
  have hz3_lb : (36 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz36 3
  have hz2_lb : (36 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz36 2
  have h0_fin : z ^ 2 * |realQuadTailSeries D χZ 0 w / realQuadB0 D w| ≤ 1 / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left hb0 (sq_nonneg z)
    have hsimp : z ^ 2 * (z ^ 2 / (z * (z - 2)) * (Real.exp (-z / 2) * (6 / (z / 4) ^ 3) / (1 - Real.exp (-z / 2)))) =
        (z / (z - 2)) * (384 / z) * (Real.exp (-z / 2) / (1 - Real.exp (-z / 2))) := by
      field_simp [show z ≠ 0 by linarith, show z - 2 ≠ 0 by linarith]; ring
    rw [hsimp] at h1
    have h384 : 384 / z ≤ 384 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz36
    have hexp : Real.exp (-z / 2) / (1 - Real.exp (-z / 2)) ≤ (1 / 27000000 : ℝ) / (1 / 2) :=
      div_le_div₀ (by positivity) he18 (by norm_num) h1m
    exact h1.trans ((mul_le_mul (mul_le_mul hz_rat h384 (by positivity) (by positivity))
      hexp (by positivity) (by positivity)).trans (by norm_num))
  have h1_fin : z * |realQuadTailSeries D χZ 1 w / realQuadB0 D w| ≤ 1 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ z)
    have hsimp : z * (4 * z ^ 3 / (z * (z - 2)) * (Real.exp (-z / 2) * (24 / (z / 4) ^ 4) / (1 - Real.exp (-z / 2)))) =
        (z / (z - 2)) * (24576 / z ^ 2) * (Real.exp (-z / 2) / (1 - Real.exp (-z / 2))) := by
      field_simp [show z ≠ 0 by linarith, show z - 2 ≠ 0 by linarith]; ring
    rw [hsimp] at h1
    have h245 : 24576 / z ^ 2 ≤ 24576 / 36 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hz2_lb
    have hexp : Real.exp (-z / 2) / (1 - Real.exp (-z / 2)) ≤ (1 / 27000000 : ℝ) / (1 / 2) :=
      div_le_div₀ (by positivity) he18 (by norm_num) h1m
    exact h1.trans ((mul_le_mul (mul_le_mul hz_rat h245 (by positivity) (by positivity))
      hexp (by positivity) (by positivity)).trans (by norm_num))
  have h2_fin : |realQuadTailSeries D χZ 2 w / realQuadB0 D w| ≤ 1 / 40 := by
    have hsimp : (8 * z ^ 3 + 20 * z ^ 4) / (z * (z - 2)) * (Real.exp (-z / 2) * (120 / (z / 4) ^ 5) / (1 - Real.exp (-z / 2))) =
        (z / (z - 2)) * (983040 / z ^ 4 + 2457600 / z ^ 3) * (Real.exp (-z / 2) / (1 - Real.exp (-z / 2))) := by
      field_simp [show z ≠ 0 by linarith, show z - 2 ≠ 0 by linarith]; ring
    rw [hsimp] at hb2
    have hpoly : 983040 / z ^ 4 + 2457600 / z ^ 3 ≤ 983040 / 36 ^ 4 + 2457600 / 36 ^ 3 :=
      add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) hz4_lb)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hz3_lb)
    have hexp : Real.exp (-z / 2) / (1 - Real.exp (-z / 2)) ≤ (1 / 27000000 : ℝ) / (1 / 2) :=
      div_le_div₀ (by positivity) he18 (by norm_num) h1m
    exact hb2.trans ((mul_le_mul (mul_le_mul hz_rat hpoly (by positivity) (by positivity))
      hexp (by positivity) (by positivity)).trans (by norm_num))
  exact ⟨h0_fin, h1_fin, h2_fin⟩

/-- **Half-Scale Tail Derivative & Bound Theorem:**
    On `w > realQuadSeamW1 D - 1/2`, the tail series is `C²` term-by-term, `|S₀| < F₀/2`,
    so `0 < realQuadDedekindHalfKernel D χZ w`; and on `w ≥ realQuadSeamW1 D` (`z ≥ 36`),
    the normalized ratios satisfy `z²|r₀| ≤ 1/1000`, `z|r₁| ≤ 1/100`, `|r₂| ≤ 1/40`. -/
theorem realQuadTail_series_deriv_and_bounds {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    (∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w →
      HasDerivAt (realQuadTailSeries D χZ 0) (realQuadTailSeries D χZ 1 w) w ∧
      HasDerivAt (realQuadTailSeries D χZ 1) (realQuadTailSeries D χZ 2 w) w ∧
      |realQuadTailSeries D χZ 0 w / realQuadB0 D w| < 1 / 2 ∧
      0 < realQuadDedekindHalfKernel D χZ w) ∧
    (∀ w : ℝ, realQuadSeamW1 D ≤ w →
      let z := realQuadZ D w
      let r₀ := realQuadTailSeries D χZ 0 w / realQuadB0 D w
      let r₁ := realQuadTailSeries D χZ 1 w / realQuadB0 D w
      let r₂ := realQuadTailSeries D χZ 2 w / realQuadB0 D w
      z ^ 2 * |r₀| ≤ 1 / 1000 ∧ z * |r₁| ≤ 1 / 100 ∧ |r₂| ≤ 1 / 40) := by
  have hid := (dedekindQuadKernel_even_eq_bessel_and_cont hD2 hlift).1
  have hprops := isRealCharLift_props hD2 hlift
  have hqd1 : quadDivisorSum χZ 1 = 1 := (quadDivisorSum_props hprops.2.1 hprops.2.2.1).1
  have hsumm : ∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w → ∀ j ≤ 2,
      Summable (fun k => realQuadTailTerm D χZ j k w) := fun w hw j hj => by
    obtain ⟨r, C, hr, _, hbd⟩ := realQuadTail_local_dom hD2 hlift hw j hj
    have hgeo := (summable_geometric_of_lt_one (Real.exp_pos (-6)).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C
    exact Summable.of_norm_bounded hgeo fun k => hbd k w (Metric.mem_ball_self hr)
  have hkern_eq : ∀ w : ℝ, realQuadSeamW1 D - 1 / 2 < w →
      realQuadDedekindHalfKernel D χZ w = 4 * Real.exp w * (realQuadB0 D w + realQuadTailSeries D χZ 0 w) := fun w hw => by
    unfold realQuadDedekindHalfKernel
    rw [hid (2 * w), show (2 * w) / 2 = w by ring]
    have hsm_all : Summable (fun k : ℕ => quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (2 * w) / Real.sqrt (D : ℝ))) :=
      (summable_nat_add_iff 1 (f := fun k : ℕ => quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (2 * w) / Real.sqrt (D : ℝ)))).mp
        ((hsumm w hw 0 (by norm_num)).congr fun k => by
          unfold realQuadTailTerm realQuadZ; simp only; congr 2; push_cast; ring)
    rw [hsm_all.tsum_eq_zero_add, zero_add, Nat.cast_one, mul_one, hqd1, one_mul]
    congr 1; congr 1
    exact tsum_congr fun k => by unfold realQuadTailTerm realQuadZ; simp only; congr 2; push_cast; ring
  have hrat := tail_ratio_div_B0_bounds hD2 hlift hsumm
  refine ⟨fun w hw => ?_, hrat.2⟩
  have hd0 : HasDerivAt (realQuadTailSeries D χZ 0) (realQuadTailSeries D χZ 1 w) w := by
    obtain ⟨r, C, hr, _, hbd⟩ := realQuadTail_local_dom hD2 hlift hw 1 (by norm_num)
    have hgeo := (summable_geometric_of_lt_one (Real.exp_pos (-6)).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C
    exact hasDerivAt_tsum_of_isPreconnected hgeo Metric.isOpen_ball (convex_ball w r).isPreconnected
      (fun k t _ => (realQuadTailTerm_hasDerivAt hD2 χZ k t).1)
      (fun k t ht => hbd k t ht) (Metric.mem_ball_self hr) (hsumm w hw 0 (by norm_num)) (Metric.mem_ball_self hr)
  have hd1 : HasDerivAt (realQuadTailSeries D χZ 1) (realQuadTailSeries D χZ 2 w) w := by
    obtain ⟨r, C, hr, _, hbd⟩ := realQuadTail_local_dom hD2 hlift hw 2 (by norm_num)
    have hgeo := (summable_geometric_of_lt_one (Real.exp_pos (-6)).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C
    exact hasDerivAt_tsum_of_isPreconnected hgeo Metric.isOpen_ball (convex_ball w r).isPreconnected
      (fun k t _ => (realQuadTailTerm_hasDerivAt hD2 χZ k t).2)
      (fun k t ht => hbd k t ht) (Metric.mem_ball_self hr) (hsumm w hw 1 (by norm_num)) (Metric.mem_ball_self hr)
  have hr0 := hrat.1 w hw
  have hz12 : 12 < realQuadZ D w := (realQuadZ_bounds hD2).1 w hw
  have hB0_pos : 0 < realQuadB0 D w := (besselKernelF0_derivs_and_pos_bounds.2 (by linarith)).1
  have h1r_pos : 0 < 1 + realQuadTailSeries D χZ 0 w / realQuadB0 D w := by linarith [(abs_lt.mp hr0).1]
  have hsum_pos : 0 < realQuadB0 D w + realQuadTailSeries D χZ 0 w := by
    have := mul_pos hB0_pos h1r_pos
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hB0_pos.ne'] at this
  have hphi_pos : 0 < realQuadDedekindHalfKernel D χZ w := by
    rw [hkern_eq w hw]; exact mul_pos (by positivity) hsum_pos
  exact ⟨hd0, hd1, hr0, hphi_pos⟩

/-- **Discharge of All GORZ Tail-Engine Hypotheses for Every Real Quadratic Character Lift:**
    Constructs `c_lo = (77/10)(π/√D)`, `C_1 = (41/10)(π/√D)`, `C_hi = (85/10)(π/√D)` on the
    branchless seam `u₀ = realQuadSeamW1 D ≥ 1` (`z₀ = 36`), proving every hypothesis required by
    `tail_logConcave_expCurvature_kernel_gorz`. -/
theorem realQuadDedekindHalfKernel_tail_engine_hypotheses {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    let Φ := realQuadDedekindHalfKernel D χZ
    let u₀ := realQuadSeamW1 D
    let c : ℝ := Real.pi / Real.sqrt (D : ℝ)
    let c_lo : ℝ := (77 / 10 : ℝ) * c
    let C_1 : ℝ := (41 / 10 : ℝ) * c
    let C_hi : ℝ := (85 / 10 : ℝ) * c
    1 ≤ u₀ ∧ 0 < c_lo ∧ 0 < C_1 ∧ 0 < C_hi ∧
    ContinuousOn Φ (Set.Icc 0 u₀) ∧
    (∀ w : ℝ, u₀ ≤ w → 0 < Φ w) ∧
    (∀ w : ℝ, u₀ ≤ w → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, u₀ ≤ w →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, u₀ ≤ w → deriv (fun t => Real.log (Φ t)) w ≤ 0) ∧
    (∀ w : ℝ, u₀ ≤ w → c_lo * Real.exp (2 * w) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) w) ∧
    (∀ w : ℝ, u₀ ≤ w → -deriv (fun t => Real.log (Φ t)) w ≤ C_1 * Real.exp (2 * w)) ∧
    (∀ w : ℝ, u₀ ≤ w → -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ≤ C_hi * Real.exp (2 * w)) ∧
    ((1 / 3 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀) ≤
      -deriv (fun t => Real.log (Φ t)) u₀) ∧
    (-deriv (fun t => Real.log (Φ t)) u₀ ≤
      (3 / 5 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) u₀)) := by
  dsimp only
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by linarith : 0 < D)
  have hc_pos : 0 < Real.pi / Real.sqrt (D : ℝ) := by positivity
  have hu₀_ge1 : 1 ≤ realQuadSeamW1 D := realQuadSeamW1_ge_one hD2
  have hcont : Continuous (realQuadDedekindHalfKernel D χZ) := by
    unfold realQuadDedekindHalfKernel
    exact (dedekindQuadKernel_even_eq_bessel_and_cont hD2 hlift).2.comp (continuous_const.mul continuous_id)
  have hid := (dedekindQuadKernel_even_eq_bessel_and_cont hD2 hlift).1
  have hprops := isRealCharLift_props hD2 hlift
  have hqd1 : quadDivisorSum χZ 1 = 1 := (quadDivisorSum_props hprops.2.1 hprops.2.2.1).1
  have htail := realQuadTail_series_deriv_and_bounds hD2 hlift
  let L : ℝ → ℝ := fun t => Real.log (realQuadDedekindHalfKernel D χZ t)
  let B : ℝ → ℝ := fun t => realQuadB0 D t + realQuadTailSeries D χZ 0 t
  let B1 : ℝ → ℝ := fun t => realQuadB1 D t + realQuadTailSeries D χZ 1 t
  let B2 : ℝ → ℝ := fun t => realQuadB2 D t + realQuadTailSeries D χZ 2 t
  have hPhi_eq : ∀ t : ℝ, realQuadSeamW1 D - 1 / 2 < t →
      realQuadDedekindHalfKernel D χZ t = 4 * Real.exp t * B t := fun t ht => by
    obtain ⟨r, C, hr, _, hbd⟩ := realQuadTail_local_dom hD2 hlift ht 0 (by norm_num)
    have hsm0 : Summable (fun k => realQuadTailTerm D χZ 0 k t) :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (Real.exp_pos (-6)).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C)
        (fun k => hbd k t (Metric.mem_ball_self hr))
    unfold realQuadDedekindHalfKernel
    rw [hid (2 * t), show (2 * t) / 2 = t by ring]
    have hsm_all : Summable (fun k : ℕ => quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (2 * t) / Real.sqrt (D : ℝ))) :=
      (summable_nat_add_iff 1 (f := fun k : ℕ => quadDivisorSum χZ (k + 1) *
        besselKernelF0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Real.exp (2 * t) / Real.sqrt (D : ℝ)))).mp
        (hsm0.congr fun k => by unfold realQuadTailTerm realQuadZ; simp only; congr 2; push_cast; ring)
    rw [hsm_all.tsum_eq_zero_add, zero_add, Nat.cast_one, mul_one, hqd1, one_mul]
    congr 1; dsimp only [B]; congr 1
    exact tsum_congr fun k => by unfold realQuadTailTerm realQuadZ; simp only; congr 2; push_cast; ring
  have hderiv_all : ∀ t : ℝ, realQuadSeamW1 D - 1 / 2 < t →
      HasDerivAt (fun s => Real.log (realQuadDedekindHalfKernel D χZ s)) (1 + B1 t / B t) t ∧
      HasDerivAt (fun s => 1 + B1 s / B s) ((B2 t * B t - (B1 t) ^ 2) / (B t) ^ 2) t := fun t ht => by
    have hz12 : 12 < realQuadZ D t := (realQuadZ_bounds hD2).1 t ht
    have hm := main_L0_derivs (D := D) hz12.le
    have htl := htail.1 t ht
    have hB_pos : 0 < B t := by
      have hΦ := htl.2.2.2; rw [hPhi_eq t ht] at hΦ; exact (mul_pos_iff_of_pos_left (by positivity)).mp hΦ
    have hd_B : HasDerivAt B (B1 t) t := hm.2.1.add htl.1
    have hd_B1 : HasDerivAt B1 (B2 t) t := hm.2.2.1.add htl.2.1
    have hPhi_d : HasDerivAt (realQuadDedekindHalfKernel D χZ) (4 * Real.exp t * (B t + B1 t)) t := by
      have h4e : HasDerivAt (fun s => 4 * Real.exp s) (4 * Real.exp t) t := (Real.hasDerivAt_exp t).const_mul 4
      have hev : (fun s => (fun x => 4 * Real.exp x) s * B s) =ᶠ[𝓝 t] realQuadDedekindHalfKernel D χZ := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hPhi_eq s hs).symm
      exact (((h4e.mul hd_B).congr_deriv (by ring)).congr_of_eventuallyEq hev.symm)
    have hd_L : HasDerivAt L (1 + B1 t / B t) t := by
      refine (hPhi_d.log htl.2.2.2.ne').congr_deriv ?_
      rw [hPhi_eq t ht]; field_simp [(Real.exp_pos t).ne', hB_pos.ne']
    have hd_d1 : HasDerivAt (fun s => 1 + B1 s / B s) ((B2 t * B t - (B1 t) ^ 2) / (B t) ^ 2) t := by
      have hd_div := (hd_B1.div hd_B hB_pos.ne').const_add 1
      exact hd_div.congr_deriv (by ring)
    exact ⟨hd_L, hd_d1⟩
  have hd1_tail : ∀ w : ℝ, realQuadSeamW1 D ≤ w →
      HasDerivAt L (deriv L w) w ∧
      HasDerivAt (deriv L) (iteratedDeriv 2 L w) w ∧
      deriv L w = 1 + B1 w / B w ∧
      iteratedDeriv 2 L w = (B2 w * B w - (B1 w) ^ 2) / (B w) ^ 2 := fun w hw => by
    have hw0 : realQuadSeamW1 D - 1 / 2 < w := by linarith
    have hd := hderiv_all w hw0
    have hev : (fun s => 1 + B1 s / B s) =ᶠ[𝓝 w] deriv L := by
      filter_upwards [Ioi_mem_nhds hw0] with s hs; exact (hderiv_all s hs).1.deriv.symm
    have hd2 : HasDerivAt (deriv L) ((B2 w * B w - (B1 w) ^ 2) / (B w) ^ 2) w :=
      hd.2.congr_of_eventuallyEq hev.symm
    have hval1 : deriv L w = 1 + B1 w / B w := hd.1.deriv
    have hval2 : iteratedDeriv 2 L w = (B2 w * B w - (B1 w) ^ 2) / (B w) ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2.deriv
    exact ⟨hval1 ▸ hd.1, hval2 ▸ hd2, hval1, hval2⟩
  have hcurv : ∀ w : ℝ, realQuadSeamW1 D ≤ w →
      ((36 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) ≤ -deriv L w ∧
       -deriv L w ≤ (41 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w)) ∧
      ((77 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) ≤ -iteratedDeriv 2 L w ∧
       -iteratedDeriv 2 L w ≤ (85 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w)) := fun w hw => by
    set z := realQuadZ D w
    have hz36 : 36 ≤ z := (realQuadZ_bounds hD2).2 w hw
    have hm := main_L0_derivs (D := D) (by linarith : 12 ≤ z)
    have hmain := realQuadMainTerm_log_derivs hD2 hw
    have htb := htail.2 w hw
    have hr0_half := htail.1 w (by linarith)
    set r₀ := realQuadTailSeries D χZ 0 w / realQuadB0 D w
    set r₁ := realQuadTailSeries D χZ 1 w / realQuadB0 D w
    set r₂ := realQuadTailSeries D χZ 2 w / realQuadB0 D w
    set A := realQuadB1 D w / realQuadB0 D w
    set Q := realQuadB2 D w / realQuadB0 D w
    have h1r_ge : (1 / 2 : ℝ) ≤ 1 + r₀ := by linarith [(abs_lt.mp hr0_half.2.2.1).1]
    have h1r_le : 1 + r₀ ≤ 2 := by linarith [(abs_lt.mp hr0_half.2.2.1).2]
    have h1r_pos : 0 < 1 + r₀ := by linarith
    have hB0_ne : realQuadB0 D w ≠ 0 := hm.1.ne'
    have hS0 : realQuadTailSeries D χZ 0 w = r₀ * realQuadB0 D w := by dsimp only [r₀]; field_simp [hB0_ne]
    have hS1 : realQuadTailSeries D χZ 1 w = r₁ * realQuadB0 D w := by dsimp only [r₁]; field_simp [hB0_ne]
    have hS2 : realQuadTailSeries D χZ 2 w = r₂ * realQuadB0 D w := by dsimp only [r₂]; field_simp [hB0_ne]
    have hB1' : realQuadB1 D w = A * realQuadB0 D w := by dsimp only [A]; field_simp [hB0_ne]
    have hB2' : realQuadB2 D w = Q * realQuadB0 D w := by dsimp only [Q]; field_simp [hB0_ne]
    have hB_eq : B w = (1 + r₀) * realQuadB0 D w := by dsimp only [B]; rw [hS0]; ring
    have hdiff1 : (1 + B1 w / B w) - (1 + A) = (r₁ - A * r₀) / (1 + r₀) := by
      dsimp only [B1]; rw [hB_eq, hB1', hS1]; field_simp [hB0_ne, h1r_pos.ne']; ring
    have hdiff2 : (B2 w * B w - (B1 w) ^ 2) / (B w) ^ 2 - (Q - A ^ 2) =
        (-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀) + r₂ * (1 + r₀) - 2 * A * r₁ - r₁ ^ 2) / (1 + r₀) ^ 2 := by
      dsimp only [B1, B2]; rw [hB_eq, hB1', hB2', hS1, hS2]; field_simp [hB0_ne, h1r_pos.ne']; ring
    have hL0_2_eq : (realQuadB2 D w * realQuadB0 D w - (realQuadB1 D w) ^ 2) / (realQuadB0 D w) ^ 2 = Q - A ^ 2 := by
      dsimp only [A, Q]; field_simp [hB0_ne]
    have hA_bd : |A| ≤ 5 * z := hm.2.2.2.2.2.1
    have hQ_bd : |Q| ≤ 25 * z ^ 2 := hm.2.2.2.2.2.2
    have hzr0_bd : z * |r₀| ≤ 1 / (1000 * 36) := by
      have hz_pos : 0 < z := by linarith only [hz36]
      nlinarith only [htb.1, hz36, show 0 ≤ |r₀| from abs_nonneg _]
    have hr1_bd : |r₁| ≤ 1 / (100 * 36) := by nlinarith only [htb.2.1, hz36, show 0 ≤ |r₁| from abs_nonneg _]
    have herr1 : |(1 + B1 w / B w) - (1 + A)| ≤ (5 / 100 : ℝ) * z := by
      rw [hdiff1, abs_div, abs_of_pos h1r_pos, div_le_iff₀ h1r_pos]
      have htri : |r₁ - A * r₀| ≤ |r₁| + |A| * |r₀| := (abs_sub _ _).trans (by rw [abs_mul])
      have hAr0 : |A| * |r₀| ≤ 5 * (z * |r₀|) :=
        (mul_le_mul_of_nonneg_right hA_bd (abs_nonneg r₀)).trans_eq (by ring)
      nlinarith only [htri, hr1_bd, hAr0, hzr0_bd, h1r_ge, hz36]
    have hQ_r0 : |Q * r₀| ≤ 1 / 40 := by
      rw [abs_mul]
      have h1 : |Q| * |r₀| ≤ 25 * (z ^ 2 * |r₀|) :=
        (mul_le_mul_of_nonneg_right hQ_bd (abs_nonneg r₀)).trans_eq (by ring)
      linarith only [h1, htb.1]
    have hA2_r0 : |A ^ 2 * r₀| ≤ 1 / 40 := by
      rw [abs_mul, abs_pow]
      have hA2 : |A| ^ 2 ≤ 25 * z ^ 2 := (pow_le_pow_left₀ (abs_nonneg _) hA_bd 2).trans_eq (by ring)
      have h1 : |A| ^ 2 * |r₀| ≤ 25 * (z ^ 2 * |r₀|) :=
        (mul_le_mul_of_nonneg_right hA2 (abs_nonneg r₀)).trans_eq (by ring)
      linarith only [h1, htb.1]
    have hAr1 : |2 * A * r₁| ≤ 1 / 10 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |A| * |r₁| ≤ 5 * (z * |r₁|) :=
        (mul_le_mul_of_nonneg_right hA_bd (abs_nonneg r₁)).trans_eq (by ring)
      linarith only [h1, htb.2.1]
    have hr1_sq : |r₁ ^ 2| ≤ 1 / 100 := by
      rw [abs_pow]
      have h := pow_le_pow_left₀ (abs_nonneg r₁) hr1_bd 2
      linarith only [h]
    have herr2 : |(B2 w * B w - (B1 w) ^ 2) / (B w) ^ 2 - (Q - A ^ 2)| ≤ (5 / 100 : ℝ) * z := by
      rw [hdiff2, abs_div, abs_pow, abs_of_pos h1r_pos, div_le_iff₀ (sq_pos_of_pos h1r_pos)]
      have hden_sq : (1 / 4 : ℝ) ≤ (1 + r₀) ^ 2 := by nlinarith only [h1r_ge]
      have h1r_abs : |1 + r₀| ≤ 2 := abs_le.mpr ⟨by linarith only [h1r_ge], by linarith only [h1r_le]⟩
      have h2r_abs : |2 + r₀| ≤ 3 := abs_le.mpr ⟨by linarith only [h1r_ge], by linarith only [h1r_le]⟩
      have htri : |-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀) + r₂ * (1 + r₀) - 2 * A * r₁ - r₁ ^ 2| ≤
          |Q * r₀| * |1 + r₀| + |A ^ 2 * r₀| * |2 + r₀| + |r₂| * |1 + r₀| + |2 * A * r₁| + |r₁ ^ 2| := by
        have h_1 := abs_sub (-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀) + r₂ * (1 + r₀) - 2 * A * r₁) (r₁ ^ 2)
        have h_2 := abs_sub (-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀) + r₂ * (1 + r₀)) (2 * A * r₁)
        have h_3 := abs_add_le (-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀)) (r₂ * (1 + r₀))
        have h_4 : |-Q * r₀ * (1 + r₀) + A ^ 2 * r₀ * (2 + r₀)| ≤
            |Q * r₀| * |1 + r₀| + |A ^ 2 * r₀| * |2 + r₀| := by
          rw [show -Q * r₀ * (1 + r₀) = -(Q * r₀ * (1 + r₀)) by ring]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_neg, abs_mul (Q * r₀), abs_mul (A ^ 2 * r₀)]
        rw [abs_mul] at h_3
        linarith only [h_1, h_2, h_3, h_4]
      have hb_num : |Q * r₀| * |1 + r₀| + |A ^ 2 * r₀| * |2 + r₀| + |r₂| * |1 + r₀| + |2 * A * r₁| + |r₁ ^ 2| ≤ 3 / 10 := by
        have m1 := mul_le_mul hQ_r0 h1r_abs (abs_nonneg _) (by positivity)
        have m2 := mul_le_mul hA2_r0 h2r_abs (abs_nonneg _) (by positivity)
        have m3 := mul_le_mul htb.2.2 h1r_abs (abs_nonneg _) (by positivity)
        linarith only [m1, m2, m3, hAr1, hr1_sq]
      nlinarith only [htri, hb_num, hden_sq, hz36]
    have hd_w := hd1_tail w hw
    have hz_eq : z = 2 * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) := by
      dsimp only [z]; unfold realQuadZ; ring
    have hL1_bnd := abs_le.mp herr1
    have hL2_bnd := abs_le.mp herr2
    rw [← hd_w.2.2.1] at hL1_bnd
    rw [← hd_w.2.2.2, ← hL0_2_eq] at hL2_bnd
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show (36 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) = (18 / 10 : ℝ) * z by rw [hz_eq]; ring]
      linarith only [hmain.2.2.1, hL1_bnd.2]
    · rw [show (41 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) = (41 / 20 : ℝ) * z by rw [hz_eq]; ring]
      linarith only [hmain.2.2.2.1, hL1_bnd.1]
    · rw [show (77 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) = (77 / 20 : ℝ) * z by rw [hz_eq]; ring]
      linarith only [hmain.2.2.2.2.1, hL2_bnd.2]
    · rw [show (85 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) = (85 / 20 : ℝ) * z by rw [hz_eq]; ring]
      linarith only [hmain.2.2.2.2.2, hL2_bnd.1]
  have hseam := hcurv (realQuadSeamW1 D) le_rfl
  refine ⟨hu₀_ge1, by positivity, by positivity, by positivity, hcont.continuousOn,
    fun w hw => (htail.1 w (by linarith)).2.2.2,
    fun w hw => (hd1_tail w hw).1,
    fun w hw => (hd1_tail w hw).2.1,
    fun w hw => by linarith [(hcurv w hw).1.1, show (0 : ℝ) ≤ 36 / 10 * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * w) by positivity],
    fun w hw => (hcurv w hw).2.1.trans_eq (by ring),
    fun w hw => (hcurv w hw).1.2.trans_eq (by ring),
    fun w hw => (hcurv w hw).2.2.trans_eq (by ring),
    ?_, ?_⟩
  · have hm : (1 / 3 : ℝ) * ((85 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D)) ≤
        (36 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D) := by
      have hp : 0 ≤ (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D) := by positivity
      linarith
    nlinarith [hseam.1.1, hseam.2.2]
  · have hm : (41 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D) ≤
        (3 / 5 : ℝ) * ((77 / 10 : ℝ) * (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D)) := by
      have hp : 0 ≤ (Real.pi / Real.sqrt (D : ℝ)) * Real.exp (2 * realQuadSeamW1 D) := by positivity
      linarith
    nlinarith [hseam.1.2, hseam.2.1]

end

#print axioms realQuadTail_series_deriv_and_bounds
#print axioms realQuadDedekindHalfKernel_tail_engine_hypotheses

end ExactFlickerTheorem.RiemannHypothesis.Research.RealQuadDedekindTailLogEngine
