module

public import RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4FourthMomentAndV3Bounds

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4MGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost

@[expose] public section

-- ============================================================================
-- `h_n` INFIMUM, 4TH-MOMENT BOUND & TWO-SIDED `V_3` FOR `L(s, χ_{-4})`
-- ============================================================================

/-- Trivial `u_* < s_y` curvature floor `2n / y^2 ≤ h_n(u)` for `L(s, χ_{-4})`. -/
theorem chi4_h_inf_triv {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < sy → 1 ≤ sy * (sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u → 2 * (n : ℝ) / y ^ 2 ≤ 2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  intro hsy1 hcond u hu
  have hy_pos : 0 < y := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := chi4_pi_y_exp_ge_mgf hn (by linarith) hcurv
  dsimp only at hmgf
  have hphi : 4 * (n : ℝ) ≤ Real.pi * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by
    have hmul := mul_le_mul_of_nonneg_right hmgf (show 0 ≤ sy - 1 by linarith)
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : 4 * (n : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) :=
      h42.trans (le_mul_of_one_le_right (by positivity) hcond)
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (sy - 1) =
        ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) := by ring
    have hR : Real.pi * y * Real.exp (2 * sy) * (sy - 1) =
        Real.pi * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by rw [hsy2]; ring
    linarith
  have hge := h_n_ge_of_u0_gen Real.pi_pos hn hsy1 hphi u hu
  have hsy4 : sy ^ 4 = y ^ 2 := by calc sy ^ 4 = (sy ^ 2) ^ 2 := by ring
    _ = y ^ 2 := by rw [hsy2]
  have hgt1 : 1 ≤ (sy + 1) / (sy - 1) := (one_le_div (by linarith)).mpr (by linarith)
  exact (show 2 * (n : ℝ) / y ^ 2 ≤ (2 * (n : ℝ) / sy ^ 4) * ((sy + 1) / (sy - 1)) by
    rw [hsy4]; exact le_mul_of_one_le_right (by positivity) hgt1).trans hge

/-- Sharp `θ`-slice curvature floor on `h_n(u)` for `L(s, χ_{-4})`. -/
theorem chi4_h_inf_theta {n : ℕ} (hn : 1 ≤ n) {c θ : ℝ} (hc : 4 < c) (hθ0 : 0 < θ)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < θ * sy →
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u →
      (2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1)) ≤
        2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  intro hθsy1 hcond u hu
  have hy_pos : 0 < y := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := chi4_pi_y_exp_ge_mgf hn (by linarith) hcurv
  dsimp only at hmgf
  have hphi : 4 * (n : ℝ) ≤ Real.pi * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
    have hfac_nn : 0 ≤ θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have : 0 < θ * sy - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_right hmgf hfac_nn
    have hexp_mul : Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy)) = Real.exp (2 * (θ * sy)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hR : Real.pi * y * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        Real.pi * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
      rw [← hsy2]
      calc Real.pi * sy ^ 2 * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)))
          = Real.pi * (θ * sy) ^ 2 * (θ * sy - 1) * (Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
        _ = Real.pi * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by rw [hexp_mul]
    have h1_le : 1 ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have hm := mul_le_mul_of_nonneg_right hcond (Real.exp_pos (-(2 * (1 - θ) * sy))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; exact hm
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        ((4 * n + 2 : ℕ) : ℝ) * (θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hlow := h42.trans (le_mul_of_one_le_right (by positivity) h1_le)
    linarith
  have hge := h_n_ge_of_u0_gen Real.pi_pos hn hθsy1 hphi u hu
  have hpow4 : (θ * sy) ^ 4 = θ ^ 4 * y ^ 2 := by
    calc (θ * sy) ^ 4 = θ ^ 4 * (sy ^ 2) ^ 2 := by ring
      _ = θ ^ 4 * y ^ 2 := by rw [hsy2]
  rw [hpow4] at hge; exact hge

private theorem chi4_centered_moment_identities (n : ℕ) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
    IntegrableOn (fun u => (u ^ 2 - y) * p u) (Set.Ioi 0) ∧
    IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) ∧
    IntegrableOn (fun u => (u ^ 2 - y) ^ 3 * p u) (Set.Ioi 0) ∧
    IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * p u) = 0 ∧
    (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M n * y ^ 2 * V2 ∧
    (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 3 * p u) = M n * y ^ 3 * V3 ∧
    (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 4 * p u) = M n * y ^ 4 * V4 := by
  dsimp only
  have hint_pow := chi4_kernel_dom_and_integrable.2.2.2.2.2.2.2.1
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
  have hMn_pos : 0 < M n := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  set y : ℝ := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  have hint_pk : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k) * p u) (Set.Ioi 0) := fun k =>
    IntegrableOn.congr_fun (hint_pow (2 * (n + k)))
      (fun u _ => by dsimp only [p]; rw [show 2 * (n + k) = 2 * k + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hMk_eq : ∀ k : ℕ, (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * p u) = M (n + k) := fun k =>
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [p]; rw [show 2 * (n + k) = 2 * k + 2 * n by ring, pow_add]; ring
  have hM1 : M (n + 1) = M n * y := by dsimp only [y]; field_simp [hMn_pos.ne']
  have hM2 : M (n + 2) = M n * y ^ 2 * (1 + V2) := by dsimp only [V2]; field_simp [hMn_pos.ne', hy_pos.ne']; ring
  have hM3 : M (n + 3) = M n * y ^ 3 * (1 + 3 * V2 + V3) := by dsimp only [V3]; field_simp [hMn_pos.ne', hy_pos.ne']; ring
  have hM4 : M (n + 4) = M n * y ^ 4 * (1 + 6 * V2 + 4 * V3 + V4) := by dsimp only [V4]; field_simp [hMn_pos.ne', hy_pos.ne']; ring
  have hint_d1 : IntegrableOn (fun u => (u ^ 2 - y) * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_pk 1).sub ((hint_pk 0).const_mul y))
      (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d2 : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pk 2).sub ((hint_pk 1).const_mul (2 * y))).add ((hint_pk 0).const_mul (y ^ 2)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d3 : IntegrableOn (fun u => (u ^ 2 - y) ^ 3 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((hint_pk 3).sub ((hint_pk 2).const_mul (3 * y))).add ((hint_pk 1).const_mul (3 * y ^ 2))).sub
        ((hint_pk 0).const_mul (y ^ 3)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d4 : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((((hint_pk 4).sub ((hint_pk 3).const_mul (4 * y))).add ((hint_pk 2).const_mul (6 * y ^ 2))).sub
        ((hint_pk 1).const_mul (4 * y ^ 3))).add ((hint_pk 0).const_mul (y ^ 4)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hId1 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * p u) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) * p u)
      (fun u => u ^ (2 * 1) * p u - y * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_sub (hint_pk 1) ((hint_pk 0).const_mul y), integral_const_mul, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM1]; ring
  have hId2 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M n * y ^ 2 * V2 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) :=
      (hint_pk 2).sub ((hint_pk 1).const_mul (2 * y))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u)
      (fun u => (u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) + y ^ 2 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_add h12 ((hint_pk 0).const_mul (y ^ 2)), integral_sub (hint_pk 2) ((hint_pk 1).const_mul (2 * y)),
      integral_const_mul, integral_const_mul, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM2, hM1]; ring
  have hId3 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 3 * p u) = M n * y ^ 3 * V3 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) (Set.Ioi 0) :=
      (hint_pk 3).sub ((hint_pk 2).const_mul (3 * y))
    have h123 : IntegrableOn (fun u => (u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) +
        (3 * y ^ 2) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) :=
      h12.add ((hint_pk 1).const_mul (3 * y ^ 2))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 3 * p u)
      (fun u => ((u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) + (3 * y ^ 2) * (u ^ (2 * 1) * p u)) -
        y ^ 3 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_sub h123 ((hint_pk 0).const_mul (y ^ 3)), integral_add h12 ((hint_pk 1).const_mul (3 * y ^ 2)),
      integral_sub (hint_pk 3) ((hint_pk 2).const_mul (3 * y)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hMk_eq 3, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM3, hM2, hM1]; ring
  have hId4 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 4 * p u) = M n * y ^ 4 * V4 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) (Set.Ioi 0) :=
      (hint_pk 4).sub ((hint_pk 3).const_mul (4 * y))
    have h123 : IntegrableOn (fun u => (u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) +
        (6 * y ^ 2) * (u ^ (2 * 2) * p u)) (Set.Ioi 0) :=
      h12.add ((hint_pk 2).const_mul (6 * y ^ 2))
    have h1234 : IntegrableOn (fun u => ((u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) +
        (6 * y ^ 2) * (u ^ (2 * 2) * p u)) - (4 * y ^ 3) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) :=
      h123.sub ((hint_pk 1).const_mul (4 * y ^ 3))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 4 * p u)
      (fun u => (((u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) + (6 * y ^ 2) * (u ^ (2 * 2) * p u)) -
        (4 * y ^ 3) * (u ^ (2 * 1) * p u)) + y ^ 4 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_add h1234 ((hint_pk 0).const_mul (y ^ 4)), integral_sub h123 ((hint_pk 1).const_mul (4 * y ^ 3)),
      integral_add h12 ((hint_pk 2).const_mul (6 * y ^ 2)), integral_sub (hint_pk 4) ((hint_pk 3).const_mul (4 * y)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hMk_eq 4, hMk_eq 3, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM4, hM3, hM2, hM1]; ring
  exact ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩

/-- **Brascamp–Lieb 4th-Moment Variance Bound & Cauchy–Schwarz Package for `L(s, χ_{-4})`:** -/
theorem chi4_fourth_moment_bound {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (hH_lb : ∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
    0 < M n ∧ 0 < M (n + 1) ∧ 0 < M (n + 4) ∧
    0 ≤ V2 ∧ V2 ^ 2 ≤ V4 ∧
    V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2) ∧
    V4 - V2 ^ 2 ≤ (16 / (y ^ 2 * H)) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, _, hint_pow, _, _⟩ := chi4_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩ := chi4_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
  have hMn_pos : 0 < M n := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hMn4_pos : 0 < M (n + 4) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 4)).1
  set y : ℝ := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hV2_nn : 0 ≤ V2 := by
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg (u ^ 2 - y)) (hp_pos u hu).le
    rw [hId2] at hnn; by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (sq_pos_of_pos hy_pos)]
  set m0 : ℝ := y ^ 2 * V2
  have hg_sq_int : IntegrableOn (fun u => ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_d4.sub (hint_d2.const_mul (2 * m0))).add ((hint_pow (2 * n)).const_mul (m0 ^ 2)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply, p]; ring) measurableSet_Ioi
  have hId_var4 : (∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) = M n * y ^ 4 * (V4 - V2 ^ 2) := by
    have hsub : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) (Set.Ioi 0) :=
      hint_d4.sub (hint_d2.const_mul (2 * m0))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by dsimp only [p]; ring :
      Set.EqOn (fun u => ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u)
        (fun u => ((u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) + m0 ^ 2 * (u ^ (2 * n) * chi4Phi u)) (Set.Ioi 0)),
      integral_add hsub ((hint_pow (2 * n)).const_mul (m0 ^ 2)), integral_sub hint_d4 (hint_d2.const_mul (2 * m0)),
      integral_const_mul, integral_const_mul, hId4, hId2]
    change M n * y ^ 4 * V4 - 2 * m0 * (M n * y ^ 2 * V2) + m0 ^ 2 * M n = M n * y ^ 4 * (V4 - V2 ^ 2)
    dsimp only [m0]; ring
  have hV4_ge : V2 ^ 2 ≤ V4 := by
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg ((u ^ 2 - y) ^ 2 - m0)) (hp_pos u hu).le
    rw [hId_var4] at hnn; by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (pow_pos hy_pos 4)]
  have hV3_cs : V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2) := by
    have hfg_int : IntegrableOn (fun u => (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_d3.sub (hint_d1.const_mul m0)) (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hcs := cs_Ioi_c4 (w := p) (f := fun u => u ^ 2 - y) (g := fun u => (u ^ 2 - y) ^ 2 - m0)
      (fun u hu => (hp_pos u hu).le) hint_d2 hfg_int hg_sq_int
    have hfg_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u) = M n * y ^ 3 * V3 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring :
        Set.EqOn (fun u => (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u)
          (fun u => (u ^ 2 - y) ^ 3 * p u - m0 * ((u ^ 2 - y) * p u)) (Set.Ioi 0)),
        integral_sub hint_d3 (hint_d1.const_mul m0), integral_const_mul, hId3, hId1, mul_zero, sub_zero]
    rw [hfg_eq, hId2, hId_var4] at hcs
    exact le_of_mul_le_mul_left (by linarith) (mul_pos (sq_pos_of_pos hMn_pos) (pow_pos hy_pos 6))
  have hV4_ub : V4 - V2 ^ 2 ≤ (16 / (y ^ 2 * H)) * V2 := by
    let ψ' : ℝ → ℝ := fun u => -(2 * (n : ℝ)) / u - L1 u
    let ψ'' : ℝ → ℝ := fun u => 2 * (n : ℝ) / u ^ 2 - L2 u
    have hp_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt p (-ψ' u * p u) u := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      refine ((hasDerivAt_pow (2 * n) u).mul (hΦ_d u hu_pos.le)).congr_deriv ?_
      dsimp only [p, ψ']
      have hpow : u ^ (2 * n) = u * u ^ (2 * n - 1) := by
        have hne : 2 * n = (2 * n - 1) + 1 := (Nat.sub_add_cancel (by linarith : 1 ≤ 2 * n)).symm
        conv_lhs => rw [hne, pow_succ']
      field_simp [hu_pos.ne']; rw [hpow]; push_cast; ring
    have hψ'_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ' (ψ'' u) u := fun u hu => by
      have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have h1 : HasDerivAt (fun t => -(2 * (n : ℝ)) / t) (2 * (n : ℝ) / u ^ 2) u := by
        refine ((hasDerivAt_const u (-(2 * (n : ℝ)))).div (hasDerivAt_id u) hu_ne).congr_deriv ?_
        simp only [id_eq]; field_simp [hu_ne]; ring
      exact h1.sub (hL1_d u (Set.mem_Ioi.mp hu).le)
    have hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), H * u ^ 2 ≤ ψ'' u := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have h1 := mul_le_mul_of_nonneg_right (hH_lb u hu_pos) (sq_nonneg u)
      have heq : (2 * (n : ℝ) / u ^ 4 + Real.pi * Real.exp (2 * u) / u ^ 2) * u ^ 2 =
          2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) := by field_simp [hu_pos.ne']
      dsimp only [ψ'']; linarith [(chi4_logDeriv2_sandwich hu_pos.le).1]
    have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu =>
      lt_of_lt_of_le (mul_pos hH (sq_pos_of_pos (Set.mem_Ioi.mp hu))) (hψ''_ge u hu)
    have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
      (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
        (hL2_cont.mono Set.Ioi_subset_Ici_self)
    have hpt_le : ∀ u ∈ Set.Ioi (0 : ℝ),
        (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u ≤ (16 / H) * ((u ^ 2 - y) ^ 2 * p u) := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 16 * u ^ 2 * (u ^ 2 - y) ^ 2 by positivity)
        (mul_pos hH (sq_pos_of_pos hu_pos)) (hψ''_ge u hu)
      rw [show 16 * u ^ 2 * (u ^ 2 - y) ^ 2 / (H * u ^ 2) = (16 / H) * (u ^ 2 - y) ^ 2 by
        field_simp [hH.ne', hu_pos.ne']] at hdiv
      linarith [mul_le_mul_of_nonneg_right hdiv (hp_pos u hu).le]
    have hbl_int : IntegrableOn (fun u => (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) (Set.Ioi 0) := by
      have hcont : ContinuousOn (fun u => (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) (Set.Ioi 0) :=
        ((((continuous_const.mul (continuous_pow 2)).mul (((continuous_pow 2).sub continuous_const).pow 2)).continuousOn.div
          hψ''_cont (fun u hu => (hψ''_pos u hu).ne')).mul
          ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
      refine (hint_d2.const_mul (16 / H)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (hψ''_pos u hu).le) (hp_pos u hu).le)]
      exact hpt_le u hu
    have hBL := Ioi_brascampLieb_sq_sub (p := p) (ψ' := ψ') (ψ'' := ψ'') (y := y)
      hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_pos hψ''_cont (hint_pow (2 * n)) hint_d2 hint_d4 hbl_int hMn_pos
    dsimp only at hBL
    have hm0_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) / ∫ u in Set.Ioi (0 : ℝ), p u = m0 := by
      change (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) / M n = m0
      rw [hId2]; dsimp only [m0]; field_simp [hMn_pos.ne']; ring
    rw [hm0_eq, hId_var4] at hBL
    have hrhs_le : (∫ u in Set.Ioi (0 : ℝ), (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) ≤
        (16 / H) * (M n * y ^ 2 * V2) := by
      rw [← hId2, ← integral_const_mul]
      exact setIntegral_mono_on hbl_int (hint_d2.const_mul (16 / H)) measurableSet_Ioi hpt_le
    have hpos4 : 0 < M n * y ^ 4 := mul_pos hMn_pos (pow_pos hy_pos 4)
    have hdiv := div_le_div_of_nonneg_right (hBL.trans hrhs_le) hpos4.le
    rw [mul_div_cancel_left₀ _ hpos4.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hMn_pos.ne', hy_pos.ne', hH.ne'])
  exact ⟨hMn_pos, hMn1_pos, hMn4_pos, hV2_nn, hV4_ge, hV3_cs, hV4_ub⟩

/-- **Global Tangent-Convexity Upper Bound on `V_3` for `L(s, χ_{-4})`:** -/
theorem chi4_V3_upper_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    1 ≤ sy →
    0 ≤ ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy →
    (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy) * V3 ≤
      (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (31 / 18 : ℝ) * sy) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, _, _, _, _, hdom_all, _, hint_pow_L1, hnegL1_sand⟩ := chi4_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, _, hId1, hId2, hId3, _⟩ := chi4_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
  have hMn_pos : 0 < M n := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  set y : ℝ := M (n + 1) / M n
  set sy : ℝ := Real.sqrt y
  have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr hy_pos
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hV2_nn : 0 ≤ V2 := by
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg (u ^ 2 - y)) (hp_pos u hu).le
    rw [hId2] at hnn; by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (sq_pos_of_pos hy_pos)]
  intro hsy_ge1 hBlo_nn
  rcases le_or_gt V3 0 with hV3_np | hV3_pos
  · have hL := mul_nonpos_of_nonneg_of_nonpos hBlo_nn hV3_np
    have hR : 0 ≤ (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (31 / 18 : ℝ) * sy) * V2 :=
      mul_nonneg (by positivity) hV2_nn
    linarith
  · have hint_uL1_d2 : IntegrableOn (fun u => (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((((hint_pow_L1 (2 * n + 5)).sub ((hint_pow_L1 (2 * n + 3)).const_mul (2 * y))).add
          ((hint_pow_L1 (2 * n + 1)).const_mul (y ^ 2))).neg)
        (fun u _ => by
          simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, p]
          have hp5 : u ^ (2 * n + 5) = u ^ 5 * u ^ (2 * n) := by rw [pow_add]; ring
          have hp3 : u ^ (2 * n + 3) = u ^ 3 * u ^ (2 * n) := by rw [pow_add]; ring
          have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_add]; ring
          rw [hp5, hp3, hp1]; ring) measurableSet_Ioi
    have hibp_v3 : (∫ u in Set.Ioi (0 : ℝ), (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u) =
        ((2 * n + 5 : ℕ) : ℝ) * (M n * y ^ 2 * V2) := by
      let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * (u ^ 2 - y) ^ 2 * chi4Phi u
      let F' : ℝ → ℝ := fun u => (((2 * n + 5 : ℕ) : ℝ) * (u ^ 2 - y) ^ 2 +
          4 * y * (u ^ 2 - y) - (-u * L1 u) * (u ^ 2 - y) ^ 2) * p u
      have hF'_int : IntegrableOn F' (Set.Ioi 0) :=
        IntegrableOn.congr_fun
          (((hint_d2.const_mul ((2 * n + 5 : ℕ) : ℝ)).add (hint_d1.const_mul (4 * y))).sub hint_uL1_d2)
          (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply, F']; ring) measurableSet_Ioi
      have hF0 : (∫ u in Set.Ioi (0 : ℝ), F' u) = 0 := by
        refine integral_Ioi_eq_zero_of_hasDerivAt (F := F) (fun u hu => ?_) hF'_int ?_ ?_
        · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
          have hpow1 : HasDerivAt (fun t : ℝ => t ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n)) u := by
            simpa using hasDerivAt_pow (2 * n + 1) u
          have hg2 : HasDerivAt (fun t : ℝ => (t ^ 2 - y) ^ 2) (4 * u * (u ^ 2 - y)) u := by
            refine (((hasDerivAt_pow 2 u).sub_const y).pow 2).congr_deriv ?_; ring
          refine ((hpow1.mul hg2).mul (hΦ_d u hu_pos.le)).congr_deriv ?_
          dsimp only [F', p]; simp only [Pi.mul_apply]; rw [pow_succ u (2 * n)]; push_cast; ring
        · have hc0 : ContinuousAt F 0 :=
            (((continuous_pow (2 * n + 1)).continuousAt).mul
              (((continuous_pow 2).sub continuous_const).pow 2).continuousAt).mul
              (hΦ_d 0 le_rfl).continuousAt
          have hval0 : F 0 = 0 := by dsimp only [F]; simp
          exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
        · obtain ⟨K5, _, hK5⟩ := hdom_all (2 * n + 5) 0
          obtain ⟨K1, _, hK1⟩ := hdom_all (2 * n + 1) 0
          let Ctot : ℝ := K5 + y ^ 2 * K1
          have hF_bd : ∀ u : ℝ, 0 ≤ u → |F u| ≤ Ctot * Real.exp (-u) := fun u hu => by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu _) (sq_nonneg _)) (hpos u hu).le)]
            have hsq_le : (u ^ 2 - y) ^ 2 ≤ u ^ 4 + y ^ 2 := by
              have : 0 ≤ 2 * u ^ 2 * y := by positivity
              linarith [show (u ^ 2 - y) ^ 2 = u ^ 4 - 2 * u ^ 2 * y + y ^ 2 by ring]
            have hstep : F u ≤ u ^ (2 * n + 5) * chi4Phi u + y ^ 2 * (u ^ (2 * n + 1) * chi4Phi u) := by
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hu (2 * n + 1))) (hpos u hu).le
              dsimp only [F]; rw [show u ^ (2 * n + 5) = u ^ (2 * n + 1) * u ^ 4 by
                rw [show 2 * n + 5 = (2 * n + 1) + 4 by ring, pow_add]]; linarith
            have h5 : u ^ (2 * n + 5) * chi4Phi u ≤ K5 * Real.exp (-u) := by simpa using hK5 u hu
            have h1 : u ^ (2 * n + 1) * chi4Phi u ≤ K1 * Real.exp (-u) := by simpa using hK1 u hu
            have hy2_h1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
            dsimp only [Ctot]
            linarith [show (K5 + y ^ 2 * K1) * Real.exp (-u) = K5 * Real.exp (-u) + y ^ 2 * (K1 * Real.exp (-u)) by ring]
          exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa [Real.norm_eq_abs] using squeeze_zero'
              ((eventually_ge_atTop (0 : ℝ)).mono fun u _ => abs_nonneg _)
              ((eventually_ge_atTop (0 : ℝ)).mono hF_bd)
              (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul Ctot))
      have hsplit : (∫ u in Set.Ioi (0 : ℝ), F' u) =
          ((2 * n + 5 : ℕ) : ℝ) * (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) +
          (4 * y) * (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * p u) -
          (∫ u in Set.Ioi (0 : ℝ), (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u) := by
        have h12 : IntegrableOn (fun u => ((2 * n + 5 : ℕ) : ℝ) * ((u ^ 2 - y) ^ 2 * p u) +
            (4 * y) * ((u ^ 2 - y) * p u)) (Set.Ioi 0) :=
          (hint_d2.const_mul ((2 * n + 5 : ℕ) : ℝ)).add (hint_d1.const_mul (4 * y))
        rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by dsimp only [F']; ring :
          Set.EqOn F' (fun u => (((2 * n + 5 : ℕ) : ℝ) * ((u ^ 2 - y) ^ 2 * p u) +
            (4 * y) * ((u ^ 2 - y) * p u)) - (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0)),
          integral_sub h12 hint_uL1_d2, integral_add (hint_d2.const_mul _) (hint_d1.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hsplit, hId1, hId2, mul_zero, add_zero] at hF0; linarith
    have hpt_tan : ∀ u ∈ Set.Ioi (0 : ℝ),
        (((Real.pi / 2) * sy * Real.exp (2 * sy) - (31 / 18 : ℝ) * sy) * (u ^ 2 - y) ^ 2 +
          ((Real.pi / 2) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (31 / 36 : ℝ) / sy) * (u ^ 2 - y) ^ 3) * p u ≤
        (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hL1 := (hnegL1_sand u hu_pos.le).1
      have htan := u_exp_two_u_ge_tangent hsy_ge1 hu_pos.le
      have hu_lin : u ≤ sy + (1 / (2 * sy)) * (u ^ 2 - sy ^ 2) := by
        have hdiff : sy + (1 / (2 * sy)) * (u ^ 2 - sy ^ 2) - u = (u - sy) ^ 2 / (2 * sy) := by
          field_simp [hsy_pos.ne']; ring
        linarith [show 0 ≤ (u - sy) ^ 2 / (2 * sy) by positivity]
      have hcomb : (Real.pi / 2) * sy * Real.exp (2 * sy) - (31 / 18 : ℝ) * sy +
          ((Real.pi / 2) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (31 / 36 : ℝ) / sy) * (u ^ 2 - y) ≤
          -u * L1 u := by
        have h1 : (Real.pi / 2) * (u * Real.exp (2 * u)) - (31 / 18 : ℝ) * u ≤ -u * L1 u := by
          have := mul_le_mul_of_nonneg_left hL1 hu_pos.le; linarith
        have h2 := mul_le_mul_of_nonneg_left htan (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        have h3 := mul_le_mul_of_nonneg_left hu_lin (by norm_num : (0 : ℝ) ≤ 31 / 18)
        have h31 : (31 / 18 : ℝ) * (1 / (2 * sy)) = (31 / 36 : ℝ) / sy := by field_simp [hsy_pos.ne']; ring
        have hmul31 : (31 / 18 : ℝ) * (1 / (2 * sy) * (u ^ 2 - sy ^ 2)) = (31 / 36 : ℝ) / sy * (u ^ 2 - sy ^ 2) := by
          rw [← mul_assoc, h31]
        rw [← hsy2]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb (mul_nonneg (sq_nonneg (u ^ 2 - y)) (hp_pos u hu).le)
      linarith [show (((Real.pi / 2) * sy * Real.exp (2 * sy) - (31 / 18 : ℝ) * sy) * (u ^ 2 - y) ^ 2 +
          ((Real.pi / 2) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (31 / 36 : ℝ) / sy) * (u ^ 2 - y) ^ 3) * p u =
          ((Real.pi / 2) * sy * Real.exp (2 * sy) - (31 / 18 : ℝ) * sy +
            ((Real.pi / 2) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (31 / 36 : ℝ) / sy) * (u ^ 2 - y)) *
          ((u ^ 2 - y) ^ 2 * p u) by ring]
    set A0 : ℝ := (Real.pi / 2) * sy * Real.exp (2 * sy) - (31 / 18 : ℝ) * sy
    set B0 : ℝ := (Real.pi / 2) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (31 / 36 : ℝ) / sy
    have hint_lhs : IntegrableOn (fun u => (A0 * (u ^ 2 - y) ^ 2 + B0 * (u ^ 2 - y) ^ 3) * p u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_d2.const_mul A0).add (hint_d3.const_mul B0))
        (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hint_mono := setIntegral_mono_on hint_lhs hint_uL1_d2 measurableSet_Ioi hpt_tan
    have hlhs_eval : (∫ u in Set.Ioi (0 : ℝ), (A0 * (u ^ 2 - y) ^ 2 + B0 * (u ^ 2 - y) ^ 3) * p u) =
        A0 * (M n * y ^ 2 * V2) + B0 * (M n * y ^ 3 * V3) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring :
        Set.EqOn (fun u => (A0 * (u ^ 2 - y) ^ 2 + B0 * (u ^ 2 - y) ^ 3) * p u)
          (fun u => A0 * ((u ^ 2 - y) ^ 2 * p u) + B0 * ((u ^ 2 - y) ^ 3 * p u)) (Set.Ioi 0)),
        integral_add (hint_d2.const_mul A0) (hint_d3.const_mul B0), integral_const_mul, integral_const_mul, hId2, hId3]
    rw [hlhs_eval, hibp_v3] at hint_mono
    have hdiv := div_le_div_of_nonneg_right hint_mono (mul_pos hMn_pos (sq_pos_of_pos hy_pos)).le
    have hsimp_L : (A0 * (M n * y ^ 2 * V2) + B0 * (M n * y ^ 3 * V3)) / (M n * y ^ 2) = A0 * V2 + B0 * y * V3 := by
      field_simp [hMn_pos.ne', hy_pos.ne']
    have hsimp_R : ((2 * n + 5 : ℕ) : ℝ) * (M n * y ^ 2 * V2) / (M n * y ^ 2) = ((2 * n + 5 : ℕ) : ℝ) * V2 := by
      field_simp [hMn_pos.ne', hy_pos.ne']
    rw [hsimp_L, hsimp_R] at hdiv
    have hmgf := chi4_pi_y_exp_ge_mgf hn (by linarith) hcurv
    dsimp only at hmgf
    have hpe_ge : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ (Real.pi / 2) * sy * Real.exp (2 * sy) := by
      have h42 : ((4 * n + 2 : ℕ) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hR : Real.pi * y * Real.exp (2 * sy) = 2 * sy * ((Real.pi / 2) * sy * Real.exp (2 * sy)) := by
        rw [← hsy2]; ring
      have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) = 2 * sy * (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c)) := by
        rw [h42]; ring
      exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * sy)
    have hA_lo : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) - (31 / 18 : ℝ) * sy ≤ A0 := by dsimp only [A0]; linarith
    have hBy_lo : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy ≤ B0 * y := by
      have hBy_eq : B0 * y = ((Real.pi / 2) * sy * Real.exp (2 * sy)) * (1 / 2 + sy) - (31 / 36 : ℝ) * sy := by
        dsimp only [B0]; rw [← hsy2]; field_simp [hsy_pos.ne']
      rw [hBy_eq]
      have := mul_le_mul_of_nonneg_right hpe_ge (by positivity : 0 ≤ 1 / 2 + sy)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hA_lo hV2_nn
    have h2 := mul_le_mul_of_nonneg_right hBy_lo hV3_pos.le
    have h2n5 : (((2 * n + 5 : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c)) * V2 =
        (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c)) * V2 := by push_cast; ring
    linarith

/-- **Universal Telescoping Skewness Lower Bound for `L(s, χ_{-4})`:**
    `V_2(n) - V_2(n - 1) ≤ V_3(n)` for EVERY `n ≥ 1`. -/
theorem chi4_V3_ge_V2_sub_V2_prev {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V2_prev : ℝ := M (n - 1) * M (n + 1) / M n ^ 2 - 1
    V2 - V2_prev ≤ V3 := by
  obtain ⟨hpos, _, _, _, _, _, _, hint_pow, _, _⟩ := chi4_kernel_dom_and_integrable
  exact V3_ge_V2_sub_V2_prev hn (fun u hu => hpos u (Set.mem_Ioi.mp hu).le)
    (hint_pow _) (hint_pow _) (hint_pow _) (hint_pow _) (hint_pow _)
    (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n - 1)).1
    (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
    (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1

end

#print axioms chi4_h_inf_triv
#print axioms chi4_h_inf_theta
#print axioms chi4_fourth_moment_bound
#print axioms chi4_V3_upper_bound
#print axioms chi4_V3_ge_V2_sub_V2_prev

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4FourthMomentAndV3Bounds
