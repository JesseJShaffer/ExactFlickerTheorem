module

public import RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
public import RiemannHypothesis.Research.XiMGFExponentialLowerBound

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiSharpBLAndFourthMoment

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.XiMGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge

@[expose] public section

-- ============================================================================
-- SECTION 1: 8.3×-SHARPENED BRASCAMP–LIEB ENVELOPE FOR RIEMANN `ξ(s)`
-- ============================================================================

private theorem exp_five_ge_148_xi : (148 : ℝ) ≤ Real.exp 5 := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h5]; exact (by norm_num : (148 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) he1 5)

/-- **8.3×-Sharpened Brascamp–Lieb Second-Derivative Envelope for Riemann `ξ(s)`:**
    For all `M > 0, y > 0`, `xiBLFunctionDeriv2 M y ≤ 2 / M + 1 / (100 * √M)`.
    Uses `s ≤ 3/2 ⇒ s^2 - 3s/2 ≤ 0` and `s > 3/2 ⇒ t = s - 3/2 ≤ e^{t-1} ⇒ 441 t^2 ≤ π e^{2s} ⇒
    s^2 - 3s/2 ≤ √X / 42`, combined with `(12/5) √M √X X^2 ≤ (M + X)^3`. -/
theorem xiBLFunctionDeriv2_le_sharp {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    xiBLFunctionDeriv2 M y ≤ 2 / M + 1 / (100 * Real.sqrt M) := by
  unfold xiBLFunctionDeriv2; dsimp only
  set s := Real.sqrt y
  set e := Real.exp (2 * s)
  set X := 4 * Real.pi * y * e
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s ^ 2 = y := Real.sq_sqrt hy.le
  have he_pos : 0 < e := Real.exp_pos _
  have hX_pos : 0 < X := by positivity
  have hD_pos : 0 < M + X := by linarith
  have hterm1 : 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 / M := by
    have hle : M ^ 3 ≤ (M + X) ^ 3 := pow_le_pow_left₀ hM.le (by linarith) 3
    calc 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 * M ^ 2 / M ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hM 3) hle
      _ = 2 / M := by field_simp [hM.ne']
  rcases le_or_gt s (3 / 2) with hs_le | hs_gt
  · have hquad_np : (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg X)
    have hmid_nn : 0 ≤ (s ^ 2 + (11 / 2 : ℝ) * s) * M * X := by positivity
    have hnum_le : 2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤
        2 * M ^ 2 := by linarith
    have hpos_ext : 0 ≤ 1 / (100 * Real.sqrt M) := by positivity
    exact ((div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le).trans hterm1).trans (by linarith)
  · set t : ℝ := s - 3 / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_le : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have ht2_le : t ^ 2 ≤ Real.exp (2 * t - 2) := by
      calc t ^ 2 ≤ Real.exp (t - 1) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
        _ = Real.exp (2 * t - 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he_split : e = Real.exp 5 * Real.exp (2 * t - 2) := by
      dsimp only [e, t]; rw [← Real.exp_add]; congr 1; ring
    have h441 : 441 * t ^ 2 ≤ Real.pi * e := by
      rw [he_split]
      have hpi5 : (441 : ℝ) ≤ Real.pi * Real.exp 5 := by
        nlinarith [Real.pi_gt_d4, exp_five_ge_148_xi]
      calc 441 * t ^ 2 ≤ (Real.pi * Real.exp 5) * t ^ 2 := mul_le_mul_of_nonneg_right hpi5 (sq_nonneg t)
        _ ≤ (Real.pi * Real.exp 5) * Real.exp (2 * t - 2) := mul_le_mul_of_nonneg_left ht2_le (by positivity)
        _ = Real.pi * (Real.exp 5 * Real.exp (2 * t - 2)) := by ring
    have hdiff_le : s ^ 2 - (3 / 2 : ℝ) * s ≤ Real.sqrt X / 42 := by
      have h42sq : (42 * (s ^ 2 - (3 / 2 : ℝ) * s)) ^ 2 ≤ X := by
        have hfac : (42 * (s ^ 2 - (3 / 2 : ℝ) * s)) ^ 2 = 4 * s ^ 2 * (441 * t ^ 2) := by dsimp only [t]; ring
        have hX_eq : X = 4 * s ^ 2 * (Real.pi * e) := by dsimp only [X]; rw [hs2]; ring
        rw [hfac, hX_eq]; exact mul_le_mul_of_nonneg_left h441 (by positivity)
      linarith [Real.le_sqrt_of_sq_le h42sq]
    have hMX := twelve_fifths_sqrt_le_cube hM hX_pos
    have hterm2 : (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 / (M + X) ^ 3 ≤ 1 / (100 * Real.sqrt M) := by
      have hsrM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
      rw [div_le_div_iff₀ (pow_pos hD_pos 3) (by positivity)]
      have hcoef : (100 / 42 : ℝ) ≤ 12 / 5 := by norm_num
      calc (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 * (100 * Real.sqrt M)
          ≤ (Real.sqrt X / 42) * X ^ 2 * (100 * Real.sqrt M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg X)) (by positivity)
        _ = (100 / 42 : ℝ) * (Real.sqrt M * Real.sqrt X * X ^ 2) := by ring
        _ ≤ (12 / 5 : ℝ) * (Real.sqrt M * Real.sqrt X * X ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 := by ring
        _ ≤ 1 * (M + X) ^ 3 := by rw [one_mul]; exact hMX
    have hmid_nn : 0 ≤ (s ^ 2 + (11 / 2 : ℝ) * s) * M * X := by positivity
    have hnum_le : 2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤
        2 * M ^ 2 + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 := by linarith
    calc (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
        ≤ (2 * M ^ 2 + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3 :=
          div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le
      _ = 2 * M ^ 2 / (M + X) ^ 3 + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 / (M + X) ^ 3 := add_div _ _ _
      _ ≤ 2 / M + 1 / (100 * Real.sqrt M) := add_le_add hterm1 hterm2

/-- Sharpened quadratic upper bound on `xiBLFunction M` for all `y, y_0 > 0`. -/
theorem xiBLFunction_quad_upper_sharp {M y0 y : ℝ} (hM : 0 < M) (hy0 : 0 < y0) (hy : 0 < y) :
    xiBLFunction M y ≤
      xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (y - y0) +
        (1 / M + 1 / (200 * Real.sqrt M)) * (y - y0) ^ 2 := by
  let C : ℝ := 2 / M + 1 / (100 * Real.sqrt M)
  let h : ℝ → ℝ := fun t => xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (t - y0) +
    (C / 2) * (t - y0) ^ 2 - xiBLFunction M t
  let h' : ℝ → ℝ := fun t => xiBLFunctionDeriv M y0 + C * (t - y0) - xiBLFunctionDeriv M t
  have hhd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht => by
    have hd1 := (xiBLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have h1 : HasDerivAt (fun s => xiBLFunctionDeriv M y0 * (s - y0)) (xiBLFunctionDeriv M y0) t := by
      simpa using hl.const_mul (xiBLFunctionDeriv M y0)
    have h2 : HasDerivAt (fun s => (C / 2) * (s - y0) ^ 2) (C * (t - y0)) t := by
      refine ((hl.pow 2).const_mul (C / 2)).congr_deriv ?_; ring
    have hpoly : HasDerivAt (fun s => xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (s - y0) + (C / 2) * (s - y0) ^ 2)
        (xiBLFunctionDeriv M y0 + C * (t - y0)) t := by
      convert (h1.const_add (xiBLFunction M y0)).add h2 using 1
    exact hpoly.sub hd1
  have hh'd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h' (C - xiBLFunctionDeriv2 M t) t := fun t ht => by
    have hd2 := (xiBLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).2.1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have hlin : HasDerivAt (fun s => xiBLFunctionDeriv M y0 + C * (s - y0)) C t := by
      simpa using (hl.const_mul C).const_add (xiBLFunctionDeriv M y0)
    exact hlin.sub hd2
  have hh'_mono : MonotoneOn h' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun t ht => (hh'd t ht).continuousAt)
      (fun t ht => (hh'd t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hh'd t ht0).deriv]; linarith [xiBLFunctionDeriv2_le_sharp hM ht0]
  have hh0 : h y0 = 0 := by dsimp only [h]; ring
  have hh'0 : h' y0 = 0 := by dsimp only [h']; ring
  have hh_nn : 0 ≤ h y := by
    rcases le_total y0 y with hle | hge
    · have hmono : MonotoneOn h (Set.Icc y0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc y0 y)
          (continuousOn_of_forall_continuousAt fun t ht => (hhd t (lt_of_lt_of_le hy0 ht.1)).continuousAt)
          (fun t ht => (hhd t (lt_of_lt_of_le hy0 (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          fun t ht => by
            have hmem := interior_subset ht
            rw [(hhd t (lt_of_lt_of_le hy0 hmem.1)).deriv]
            have := hh'_mono (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr (lt_of_lt_of_le hy0 hmem.1)) hmem.1
            linarith
      exact hh0 ▸ hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hanti : AntitoneOn h (Set.Icc y y0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc y y0)
          (continuousOn_of_forall_continuousAt fun t ht => (hhd t (lt_of_lt_of_le hy ht.1)).continuousAt)
          (fun t ht => (hhd t (lt_of_lt_of_le hy (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          fun t ht => by
            have hmem := interior_subset ht
            rw [(hhd t (lt_of_lt_of_le hy hmem.1)).deriv]
            have := hh'_mono (Set.mem_Ioi.mpr (lt_of_lt_of_le hy hmem.1)) (Set.mem_Ioi.mpr hy0) hmem.2
            linarith
      exact hh0 ▸ hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hC2 : C / 2 = 1 / M + 1 / (200 * Real.sqrt M) := by dsimp only [C]; ring
  dsimp only [h] at hh_nn; rw [hC2] at hh_nn; linarith

/-- Shared smoothness, domination, integrability, and lower `-L'(u)` package for `polyaKernelPhi`. -/
theorem xi_kernel_dom_and_integrable :
    let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
    let L1 : ℝ → ℝ := deriv L
    let L2 : ℝ → ℝ := iteratedDeriv 2 L
    (∀ u : ℝ, 0 ≤ u → 0 < polyaKernelPhi u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt polyaKernelPhi (L1 u * polyaKernelPhi u) u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u) ∧
    ContinuousOn polyaKernelPhi (Set.Ici 0) ∧
    ContinuousOn L1 (Set.Ici 0) ∧
    ContinuousOn L2 (Set.Ici 0) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * polyaKernelPhi u) (Set.Ioi 0)) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * polyaKernelPhi u) (Set.Ioi 0)) ∧
    (∀ u : ℝ, 0 ≤ u → 2 * Real.pi * Real.exp (2 * u) - 19 / 3 ≤ -L1 u) := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < polyaKernelPhi u := fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
  have hΦ_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt polyaKernelPhi (L1 u * polyaKernelPhi u) u := fun u hu => by
    have hd := polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u
    have hp : polyaKernelPhi u ≠ 0 := (hpos u hu).ne'
    have hL1 : L1 u = polyaKernelPhiDeriv u / polyaKernelPhi u := (hd.log hp).deriv
    exact hd.congr_deriv (by rw [hL1, div_mul_cancel₀ _ hp])
  have hL1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u := fun u hu =>
    (hasDerivAt_log_polyaKernelPhi_chain (by linarith)).1
  have hΦ_cont : ContinuousOn polyaKernelPhi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (hasDerivAt_log_polyaKernelPhi_chain (by linarith [Set.mem_Ici.mp hu])).2.1.continuousAt
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_pow : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * polyaKernelPhi u) (Set.Ioi 0) := fun m =>
    (polyaKernelPhi_integrable_and_tendsto m).1
  have hint_pow_L1 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * polyaKernelPhi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := xi_pow_exp_dom_all m 2
    refine (hint_e.const_mul (8 * C)).mono'
      ((((continuous_pow m).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    calc u ^ m * |L1 u| * polyaKernelPhi u
        ≤ u ^ m * (8 * Real.exp (2 * u)) * polyaKernelPhi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (xi_logDeriv2_sandwich hu0).2.2.2.2.1 (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 8 * (u ^ m * Real.exp (2 * u) * polyaKernelPhi u) := by ring
      _ ≤ 8 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 8 * C * Real.exp (-u) := by ring
  have hnegL1_lb : ∀ u : ℝ, 0 ≤ u → 2 * Real.pi * Real.exp (2 * u) - 19 / 3 ≤ -L1 u := fun u hu => by
    have hL1_eq := (xi_log_deriv12_formulas (by linarith : -(1 / 10 : ℝ) < u)).1
    have hy_gt := (polyaXVar_ge_pi_d4 hu).2
    have hrb := xi_rSeries_weighted_bounds hu
    have h3y : 3 / polyaYVar u ≤ 11 / 6 := by
      have h1 : (18 / 11 : ℝ) ≤ polyaYVar u := by linarith
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1).trans (by norm_num)
    have hR1_np : polyaRSeries 1 u / (1 + polyaRSeries 0 u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hrb.2.2.1 (by linarith [hrb.1])
    have hx_def : polyaXVar u = Real.pi * Real.exp (2 * u) := rfl
    change 2 * Real.pi * Real.exp (2 * u) - 19 / 3 ≤ -deriv L u
    rw [hL1_eq, hx_def]; linarith
  exact ⟨hpos, hΦ_d, hL1_d, hΦ_cont, hL1_cont, hL2_cont, hint_pow, hint_pow_L1, hnegL1_lb⟩

/-- **8.3×-Sharpened Brascamp–Lieb Turán Variance Upper Bound for Riemann `ξ(s)`:**
    `(1 - (2/n + 1/(50 √(2n)))) * V_2(n) ≤ 4 / (2n + 4 π y_n e^{2√y_n})` for ALL `n ≥ 1`! -/
theorem xi_bl_turan_upper_sharp {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y := M (n + 1) / M n
    (1 - (2 / (n : ℝ) + 1 / (50 * Real.sqrt (2 * (n : ℝ))))) *
      (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
      4 / (2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y)) := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, hint_pow, _, _⟩ := xi_kernel_dom_and_integrable
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := xiPolyaMoments
  have hMn_pos : 0 < M n := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set y := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
  let ψ' : ℝ → ℝ := fun u => -(2 * (n : ℝ)) / u - L1 u
  let ψ'' : ℝ → ℝ := fun u => 2 * (n : ℝ) / u ^ 2 - L2 u
  have hp_int : IntegrableOn p (Set.Ioi 0) := hint_pow (2 * n)
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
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
  have hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) ≤ ψ'' u := fun u hu => by
    dsimp only [ψ'']; linarith [(xi_logDeriv2_sandwich (Set.mem_Ioi.mp hu).le).1]
  have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have h1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    have h2 : 0 < 4 * Real.pi * Real.exp (2 * u) := by positivity
    linarith [hψ''_ge u hu]
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  have h4u2_le : ∀ u ∈ Set.Ioi (0 : ℝ), 4 * u ^ 2 / ψ'' u ≤ 4 * xiBLFunction (2 * (n : ℝ)) (u ^ 2) := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hlow := hψ''_ge u hu
    have hlow_eq : 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) =
        (2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by field_simp [hu_pos.ne']
    unfold xiBLFunction; rw [Real.sqrt_sq hu_pos.le]
    calc 4 * u ^ 2 / ψ'' u
        ≤ 4 * u ^ 2 / ((2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hlow_eq ▸ hlow)
      _ = 4 * ((u ^ 2) ^ 2 / (2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u))) := by field_simp [hu_pos.ne']
  have hg_int : IntegrableOn (fun u => xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) := by
    have hcont_g : ContinuousOn (fun u => xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) :=
      ((continuousOn_of_forall_continuousAt fun u hu =>
        ContinuousAt.comp (g := xiBLFunction (2 * (n : ℝ))) (f := fun t : ℝ => t ^ 2)
          (xiBLFunction_deriv2_le h2n_pos (sq_pos_of_pos (Set.mem_Ioi.mp hu))).1.continuousAt
          ((continuous_pow 2).continuousAt)).mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine ((hint_pow (2 * (n + 2))).const_mul (1 / (2 * (n : ℝ)))).mono'
      (hcont_g.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hg_nn : 0 ≤ xiBLFunction (2 * (n : ℝ)) (u ^ 2) := by unfold xiBLFunction; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn (hp_pos u hu).le)]
    have hg_le : xiBLFunction (2 * (n : ℝ)) (u ^ 2) ≤ (u ^ 2) ^ 2 / (2 * (n : ℝ)) := by
      unfold xiBLFunction
      exact div_le_div_of_nonneg_left (by positivity) h2n_pos (by linarith [show 0 ≤ 4 * Real.pi * u ^ 2 * Real.exp (2 * Real.sqrt (u ^ 2)) by positivity])
    have hp4 : u ^ (2 * (n + 2)) = (u ^ 2) ^ 2 * u ^ (2 * n) := by rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    dsimp only [p]; rw [hp4]
    calc xiBLFunction (2 * (n : ℝ)) (u ^ 2) * (u ^ (2 * n) * polyaKernelPhi u)
        ≤ ((u ^ 2) ^ 2 / (2 * (n : ℝ))) * (u ^ (2 * n) * polyaKernelPhi u) := mul_le_mul_of_nonneg_right hg_le (hp_pos u hu).le
      _ = 1 / (2 * (n : ℝ)) * ((u ^ 2) ^ 2 * u ^ (2 * n) * polyaKernelPhi u) := by ring
  have hbl_int : IntegrableOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) := by
    have hcont_bl : ContinuousOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) :=
      (((continuousOn_const.mul (continuous_pow 2).continuousOn).div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine (hg_int.const_mul 4).mono' (hcont_bl.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (hψ''_pos u hu).le) (hp_pos u hu).le)]
    calc (4 * u ^ 2 / ψ'' u) * p u ≤ (4 * xiBLFunction (2 * (n : ℝ)) (u ^ 2)) * p u := mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le
      _ = 4 * (xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) := by ring
  have hu2p_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 1))) (fun u _ => by dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hu4p_int : IntegrableOn (fun u => u ^ 4 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 2))) (fun u _ => by dsimp only [p]; rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hBL_Ioi := Ioi_brascampLieb_uSq hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_pos hψ''_cont hp_int hu2p_int hu4p_int hbl_int hMn_pos
  dsimp only at hBL_Ioi
  have hy_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = y * M n := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [h1]; dsimp only [y]; exact (div_mul_cancel₀ _ hMn_pos.ne').symm
  have hy_div : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / ∫ u in Set.Ioi (0 : ℝ), p u = y := by
    change (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / M n = y; rw [hy_eq, mul_div_cancel_right₀ _ hMn_pos.ne']
  rw [hy_div] at hBL_Ioi
  have hBL_g : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) ≤ 4 * ∫ u in Set.Ioi (0 : ℝ), xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u := by
    refine hBL_Ioi.trans ?_; rw [← integral_const_mul]
    exact setIntegral_mono_on hbl_int (hg_int.const_mul 4) measurableSet_Ioi fun u hu => by
      have := mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le; linarith
  have hsub_var : IntegrableOn (fun u => u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) (Set.Ioi 0) :=
    hu4p_int.sub (hu2p_int.const_mul (2 * y))
  have hvar_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hsub_var.add (hp_int.const_mul (y ^ 2))) (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hboot := brascampLieb_quadratic_bootstrap (w := p) (g := xiBLFunction (2 * (n : ℝ)))
    (y0 := y) (s := xiBLFunctionDeriv (2 * (n : ℝ)) y)
    (lam := 1 / (2 * (n : ℝ)) + 1 / (200 * Real.sqrt (2 * (n : ℝ))))
    (fun u hu => (hp_pos u hu).le) hy_eq hp_int hu2p_int hvar_int hg_int hBL_g
    (fun t ht => xiBLFunction_quad_upper_sharp h2n_pos hy_pos ht)
  have hvar_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M (n + 2) - M (n + 1) ^ 2 / M n := by
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u)
        (fun u => (u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) + y ^ 2 * p u) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub_var (hp_int.const_mul (y ^ 2)), integral_sub hu4p_int (hu2p_int.const_mul (2 * y)),
      integral_const_mul, integral_const_mul]
    have hM2_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 4 * p u) = M (n + 2) := by
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [hM2_eq, hM1_eq]; change M (n + 2) - 2 * y * M (n + 1) + y ^ 2 * M n = _
    dsimp only [y]; field_simp [hMn_pos.ne']; ring
  rw [hvar_eq] at hboot
  have hlam : 1 - 4 * (1 / (2 * (n : ℝ)) + 1 / (200 * Real.sqrt (2 * (n : ℝ)))) =
      1 - (2 / (n : ℝ) + 1 / (50 * Real.sqrt (2 * (n : ℝ)))) := by ring
  rw [hlam] at hboot
  have hMy2_pos : 0 < M n * y ^ 2 := mul_pos hMn_pos (sq_pos_of_pos hy_pos)
  have hdiv_le := div_le_div_of_nonneg_right hboot hMy2_pos.le
  have hLHS : (1 - (2 / (n : ℝ) + 1 / (50 * Real.sqrt (2 * (n : ℝ))))) * (M (n + 2) - M (n + 1) ^ 2 / M n) /
      (M n * y ^ 2) =
      (1 - (2 / (n : ℝ) + 1 / (50 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    dsimp only [y]; field_simp [hMn_pos.ne', hMn1_pos.ne']
  have hRHS : 4 * xiBLFunction (2 * (n : ℝ)) y * (∫ u in Set.Ioi (0 : ℝ), p u) / (M n * y ^ 2) =
      4 / (2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y)) := by
    change 4 * xiBLFunction (2 * (n : ℝ)) y * M n / (M n * y ^ 2) = _
    unfold xiBLFunction
    have hden_pos : 0 < 2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by positivity
    field_simp [hMn_pos.ne', hy_pos.ne', hden_pos.ne']
  rwa [hLHS, hRHS] at hdiv_le

-- ============================================================================
-- SECTION 2: `h_n` INFIMUM, 4TH-MOMENT BOUND & TWO-SIDED `V_3` FOR `ξ(s)`
-- ============================================================================

private theorem cs_Ioi_xi4 {w f g : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    (hf2 : IntegrableOn (fun u => f u ^ 2 * w u) (Set.Ioi 0))
    (hfg : IntegrableOn (fun u => f u * g u * w u) (Set.Ioi 0))
    (hg2 : IntegrableOn (fun u => g u ^ 2 * w u) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) ^ 2 ≤
      (∫ u in Set.Ioi (0 : ℝ), f u ^ 2 * w u) * (∫ u in Set.Ioi (0 : ℝ), g u ^ 2 * w u) := by
  let A := ∫ u in Set.Ioi (0 : ℝ), f u ^ 2 * w u
  let B := ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u
  let C := ∫ u in Set.Ioi (0 : ℝ), g u ^ 2 * w u
  change B ^ 2 ≤ A * C
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have h01 : IntegrableOn (fun u => t ^ 2 * (f u ^ 2 * w u) + (2 * t) * (f u * g u * w u)) (Set.Ioi 0) :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hcomb : A * t ^ 2 + 2 * B * t + C = ∫ u in Set.Ioi (0 : ℝ), (t * f u + g u) ^ 2 * w u := by
      dsimp only [A, B, C]
      rw [mul_comm _ (t ^ 2), ← integral_const_mul,
        show 2 * (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) * t = (2 * t) * ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u by ring,
        ← integral_const_mul, ← integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)), ← integral_add h01 hg2]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [hcomb]; exact setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hlin (-(C + 1) / (2 * B))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB)] at h1; linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Trivial `u_* < s_y` curvature floor `2n / y^2 ≤ h_n(u)` for Riemann `ξ(s)`. -/
theorem xi_h_inf_triv {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < sy → 1 ≤ sy * (sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u → 2 * (n : ℝ) / y ^ 2 ≤ 2 * (n : ℝ) / u ^ 4 + 4 * Real.pi * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  set y := M (n + 1) / M n; set sy := Real.sqrt y
  intro hsy1 hcond u hu
  have hy_pos : 0 < y := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := (xi_pi_y_exp_ge_mgf hn (by linarith) hcurv).1
  have hphi : 4 * (n : ℝ) ≤ (4 * Real.pi) * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by
    have hmul := mul_le_mul_of_nonneg_right hmgf (show 0 ≤ sy - 1 by linarith)
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : 4 * (n : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) :=
      h42.trans (le_mul_of_one_le_right (by positivity) hcond)
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (sy - 1) =
        ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) := by ring
    have hR : 4 * Real.pi * y * Real.exp (2 * sy) * (sy - 1) =
        (4 * Real.pi) * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by rw [hsy2]; ring
    linarith
  have hge := h_n_ge_of_u0_gen (by positivity : (0 : ℝ) < 4 * Real.pi) hn hsy1 hphi u hu
  have hsy4 : sy ^ 4 = y ^ 2 := by calc sy ^ 4 = (sy ^ 2) ^ 2 := by ring
    _ = y ^ 2 := by rw [hsy2]
  have hgt1 : 1 ≤ (sy + 1) / (sy - 1) := (one_le_div (by linarith)).mpr (by linarith)
  exact (show 2 * (n : ℝ) / y ^ 2 ≤ (2 * (n : ℝ) / sy ^ 4) * ((sy + 1) / (sy - 1)) by
    rw [hsy4]; exact le_mul_of_one_le_right (by positivity) hgt1).trans hge

/-- Sharp `θ`-slice curvature floor on `h_n(u)` for Riemann `ξ(s)`. -/
theorem xi_h_inf_theta {n : ℕ} (hn : 1 ≤ n) {c θ : ℝ} (hc : 4 < c) (hθ0 : 0 < θ)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < θ * sy →
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u →
      (2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1)) ≤
        2 * (n : ℝ) / u ^ 4 + 4 * Real.pi * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  set y := M (n + 1) / M n; set sy := Real.sqrt y
  intro hθsy1 hcond u hu
  have hy_pos : 0 < y := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := (xi_pi_y_exp_ge_mgf hn (by linarith) hcurv).1
  have hphi : 4 * (n : ℝ) ≤ (4 * Real.pi) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
    have hfac_nn : 0 ≤ θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have : 0 < θ * sy - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_right hmgf hfac_nn
    have hexp_mul : Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy)) = Real.exp (2 * (θ * sy)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hR : 4 * Real.pi * y * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        (4 * Real.pi) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
      rw [← hsy2]
      calc 4 * Real.pi * sy ^ 2 * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)))
          = (4 * Real.pi) * (θ * sy) ^ 2 * (θ * sy - 1) * (Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
        _ = (4 * Real.pi) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by rw [hexp_mul]
    have h1_le : 1 ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have hm := mul_le_mul_of_nonneg_right hcond (Real.exp_pos (-(2 * (1 - θ) * sy))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; exact hm
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        ((4 * n + 2 : ℕ) : ℝ) * (θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hlow := h42.trans (le_mul_of_one_le_right (by positivity) h1_le)
    linarith
  have hge := h_n_ge_of_u0_gen (by positivity : (0 : ℝ) < 4 * Real.pi) hn hθsy1 hphi u hu
  have hpow4 : (θ * sy) ^ 4 = θ ^ 4 * y ^ 2 := by
    calc (θ * sy) ^ 4 = θ ^ 4 * (sy ^ 2) ^ 2 := by ring
      _ = θ ^ 4 * y ^ 2 := by rw [hsy2]
  rw [hpow4] at hge; exact hge

private theorem xi_centered_moment_identities (n : ℕ) :
    let M : ℕ → ℝ := xiPolyaMoments
    let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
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
  have hint_pow := xi_kernel_dom_and_integrable.2.2.2.2.2.2.1
  let M : ℕ → ℝ := xiPolyaMoments
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
  have hMn_pos : 0 < M n := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  set y : ℝ := M (n + 1) / M n; have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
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
    IntegrableOn.congr_fun ((hint_pk 1).sub ((hint_pk 0).const_mul y)) (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d2 : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pk 2).sub ((hint_pk 1).const_mul (2 * y))).add ((hint_pk 0).const_mul (y ^ 2)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d3 : IntegrableOn (fun u => (u ^ 2 - y) ^ 3 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((((hint_pk 3).sub ((hint_pk 2).const_mul (3 * y))).add ((hint_pk 1).const_mul (3 * y ^ 2))).sub ((hint_pk 0).const_mul (y ^ 3)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_d4 : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((((hint_pk 4).sub ((hint_pk 3).const_mul (4 * y))).add ((hint_pk 2).const_mul (6 * y ^ 2))).sub ((hint_pk 1).const_mul (4 * y ^ 3))).add ((hint_pk 0).const_mul (y ^ 4)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hId1 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * p u) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) * p u) (fun u => u ^ (2 * 1) * p u - y * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_sub (hint_pk 1) ((hint_pk 0).const_mul y), integral_const_mul, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM1]; ring
  have hId2 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M n * y ^ 2 * V2 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) := (hint_pk 2).sub ((hint_pk 1).const_mul (2 * y))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u) (fun u => (u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) + y ^ 2 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_add h12 ((hint_pk 0).const_mul (y ^ 2)), integral_sub (hint_pk 2) ((hint_pk 1).const_mul (2 * y)),
      integral_const_mul, integral_const_mul, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM2, hM1]; ring
  have hId3 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 3 * p u) = M n * y ^ 3 * V3 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) (Set.Ioi 0) := (hint_pk 3).sub ((hint_pk 2).const_mul (3 * y))
    have h123 : IntegrableOn (fun u => (u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) + (3 * y ^ 2) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) := h12.add ((hint_pk 1).const_mul (3 * y ^ 2))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 3 * p u) (fun u => ((u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) + (3 * y ^ 2) * (u ^ (2 * 1) * p u)) - y ^ 3 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_sub h123 ((hint_pk 0).const_mul (y ^ 3)), integral_add h12 ((hint_pk 1).const_mul (3 * y ^ 2)),
      integral_sub (hint_pk 3) ((hint_pk 2).const_mul (3 * y)), integral_const_mul, integral_const_mul, integral_const_mul,
      hMk_eq 3, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM3, hM2, hM1]; ring
  have hId4 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 4 * p u) = M n * y ^ 4 * V4 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) (Set.Ioi 0) := (hint_pk 4).sub ((hint_pk 3).const_mul (4 * y))
    have h123 : IntegrableOn (fun u => (u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) + (6 * y ^ 2) * (u ^ (2 * 2) * p u)) (Set.Ioi 0) := h12.add ((hint_pk 2).const_mul (6 * y ^ 2))
    have h1234 : IntegrableOn (fun u => ((u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) + (6 * y ^ 2) * (u ^ (2 * 2) * p u)) - (4 * y ^ 3) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) := h123.sub ((hint_pk 1).const_mul (4 * y ^ 3))
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => by norm_num; ring : Set.EqOn (fun u => (u ^ 2 - y) ^ 4 * p u) (fun u => (((u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) + (6 * y ^ 2) * (u ^ (2 * 2) * p u)) - (4 * y ^ 3) * (u ^ (2 * 1) * p u)) + y ^ 4 * (u ^ (2 * 0) * p u)) (Set.Ioi 0)),
      integral_add h1234 ((hint_pk 0).const_mul (y ^ 4)), integral_sub h123 ((hint_pk 1).const_mul (4 * y ^ 3)),
      integral_add h12 ((hint_pk 2).const_mul (6 * y ^ 2)), integral_sub (hint_pk 4) ((hint_pk 3).const_mul (4 * y)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hMk_eq 4, hMk_eq 3, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM4, hM3, hM2, hM1]; ring
  exact ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩

/-- **Brascamp–Lieb 4th-Moment Variance Bound & Cauchy–Schwarz Package for Riemann `ξ(s)`:** -/
theorem xi_fourth_moment_bound {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (hH_lb : ∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + 4 * Real.pi * Real.exp (2 * u) / u ^ 2) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
    0 < M n ∧ 0 < M (n + 1) ∧ 0 < M (n + 4) ∧
    0 ≤ V2 ∧ V2 ^ 2 ≤ V4 ∧
    V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2) ∧
    V4 - V2 ^ 2 ≤ (16 / (y ^ 2 * H)) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, hint_pow, _, _⟩ := xi_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩ := xi_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1 : ℝ → ℝ := deriv L; let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := xiPolyaMoments; let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
  have hMn_pos : 0 < M n := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hMn4_pos : 0 < M (n + 4) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 4)).1
  set y : ℝ := M (n + 1) / M n; have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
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
        (fun u => ((u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) + m0 ^ 2 * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0)),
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
    have hcs := cs_Ioi_xi4 (w := p) (f := fun u => u ^ 2 - y) (g := fun u => (u ^ 2 - y) ^ 2 - m0)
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
      have heq : (2 * (n : ℝ) / u ^ 4 + 4 * Real.pi * Real.exp (2 * u) / u ^ 2) * u ^ 2 =
          2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) := by field_simp [hu_pos.ne']
      dsimp only [ψ'']; linarith [(xi_logDeriv2_sandwich hu_pos.le).1]
    have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu =>
      lt_of_lt_of_le (mul_pos hH (sq_pos_of_pos (Set.mem_Ioi.mp hu))) (hψ''_ge u hu)
    have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
      (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
        (hL2_cont.mono Set.Ioi_subset_Ici_self)
    have hpt_le : ∀ u ∈ Set.Ioi (0 : ℝ), (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u ≤ (16 / H) * ((u ^ 2 - y) ^ 2 * p u) := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 16 * u ^ 2 * (u ^ 2 - y) ^ 2 by positivity)
        (mul_pos hH (sq_pos_of_pos hu_pos)) (hψ''_ge u hu)
      rw [show 16 * u ^ 2 * (u ^ 2 - y) ^ 2 / (H * u ^ 2) = (16 / H) * (u ^ 2 - y) ^ 2 by field_simp [hH.ne', hu_pos.ne']] at hdiv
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
      change (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) / M n = m0; rw [hId2]; dsimp only [m0]; field_simp [hMn_pos.ne']; ring
    rw [hm0_eq, hId_var4] at hBL
    have hrhs_le : (∫ u in Set.Ioi (0 : ℝ), (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) ≤ (16 / H) * (M n * y ^ 2 * V2) := by
      rw [← hId2, ← integral_const_mul]; exact setIntegral_mono_on hbl_int (hint_d2.const_mul (16 / H)) measurableSet_Ioi hpt_le
    have hpos4 : 0 < M n * y ^ 4 := mul_pos hMn_pos (pow_pos hy_pos 4)
    have hdiv := div_le_div_of_nonneg_right (hBL.trans hrhs_le) hpos4.le
    rw [mul_div_cancel_left₀ _ hpos4.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hMn_pos.ne', hy_pos.ne', hH.ne'])
  exact ⟨hMn_pos, hMn1_pos, hMn4_pos, hV2_nn, hV4_ge, hV3_cs, hV4_ub⟩

/-- **Global Tangent-Convexity Upper Bound on `V_3` for Riemann `ξ(s)`:** -/
theorem xi_V3_upper_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    1 ≤ sy →
    0 ≤ ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (19 / 6 : ℝ) * sy →
    (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (19 / 6 : ℝ) * sy) * V3 ≤
      (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (19 / 3 : ℝ) * sy) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, _, _, _, _, _, hint_pow_L1, hnegL1_lb⟩ := xi_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, _, hId1, hId2, hId3, _⟩ := xi_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t); let L1 : ℝ → ℝ := deriv L
  let M : ℕ → ℝ := xiPolyaMoments; let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
  have hMn_pos : 0 < M n := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  set y : ℝ := M (n + 1) / M n; set sy : ℝ := Real.sqrt y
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
    have hR : 0 ≤ (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (19 / 3 : ℝ) * sy) * V2 := mul_nonneg (by positivity) hV2_nn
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
      let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * (u ^ 2 - y) ^ 2 * polyaKernelPhi u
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
            (((continuous_pow (2 * n + 1)).continuousAt).mul (((continuous_pow 2).sub continuous_const).pow 2).continuousAt).mul
              (hΦ_d 0 le_rfl).continuousAt
          have hval0 : F 0 = 0 := by dsimp only [F]; simp
          exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
        · obtain ⟨K5, _, hK5⟩ := xi_pow_exp_dom_all (2 * n + 5) 0
          obtain ⟨K1, _, hK1⟩ := xi_pow_exp_dom_all (2 * n + 1) 0
          let Ctot : ℝ := K5 + y ^ 2 * K1
          have hF_bd : ∀ u : ℝ, 0 ≤ u → |F u| ≤ Ctot * Real.exp (-u) := fun u hu => by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu _) (sq_nonneg _)) (hpos u hu).le)]
            have hsq_le : (u ^ 2 - y) ^ 2 ≤ u ^ 4 + y ^ 2 := by
              have : 0 ≤ 2 * u ^ 2 * y := by positivity
              linarith [show (u ^ 2 - y) ^ 2 = u ^ 4 - 2 * u ^ 2 * y + y ^ 2 by ring]
            have hstep : F u ≤ u ^ (2 * n + 5) * polyaKernelPhi u + y ^ 2 * (u ^ (2 * n + 1) * polyaKernelPhi u) := by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hu (2 * n + 1))) (hpos u hu).le
              dsimp only [F]; rw [show u ^ (2 * n + 5) = u ^ (2 * n + 1) * u ^ 4 by rw [show 2 * n + 5 = (2 * n + 1) + 4 by ring, pow_add]]; linarith
            have h5 : u ^ (2 * n + 5) * polyaKernelPhi u ≤ K5 * Real.exp (-u) := by simpa using hK5 u hu
            have h1 : u ^ (2 * n + 1) * polyaKernelPhi u ≤ K1 * Real.exp (-u) := by simpa using hK1 u hu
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
        (((2 * Real.pi) * sy * Real.exp (2 * sy) - (19 / 3 : ℝ) * sy) * (u ^ 2 - y) ^ 2 +
          ((2 * Real.pi) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (19 / 6 : ℝ) / sy) * (u ^ 2 - y) ^ 3) * p u ≤
        (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hL1 := hnegL1_lb u hu_pos.le
      have htan := u_exp_two_u_ge_tangent hsy_ge1 hu_pos.le
      have hu_lin : u ≤ sy + (1 / (2 * sy)) * (u ^ 2 - sy ^ 2) := by
        have hdiff : sy + (1 / (2 * sy)) * (u ^ 2 - sy ^ 2) - u = (u - sy) ^ 2 / (2 * sy) := by
          field_simp [hsy_pos.ne']; ring
        linarith [show 0 ≤ (u - sy) ^ 2 / (2 * sy) by positivity]
      have hcomb : (2 * Real.pi) * sy * Real.exp (2 * sy) - (19 / 3 : ℝ) * sy +
          ((2 * Real.pi) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (19 / 6 : ℝ) / sy) * (u ^ 2 - y) ≤
          -u * L1 u := by
        have h1 : (2 * Real.pi) * (u * Real.exp (2 * u)) - (19 / 3 : ℝ) * u ≤ -u * L1 u := by
          have := mul_le_mul_of_nonneg_left hL1 hu_pos.le; linarith
        have h2 := mul_le_mul_of_nonneg_left htan (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have h3 := mul_le_mul_of_nonneg_left hu_lin (by norm_num : (0 : ℝ) ≤ 19 / 3)
        have h19 : (19 / 3 : ℝ) * (1 / (2 * sy)) = (19 / 6 : ℝ) / sy := by field_simp [hsy_pos.ne']; ring
        have hmul19 : (19 / 3 : ℝ) * (1 / (2 * sy) * (u ^ 2 - sy ^ 2)) = (19 / 6 : ℝ) / sy * (u ^ 2 - sy ^ 2) := by
          rw [← mul_assoc, h19]
        rw [← hsy2]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb (mul_nonneg (sq_nonneg (u ^ 2 - y)) (hp_pos u hu).le)
      linarith [show (((2 * Real.pi) * sy * Real.exp (2 * sy) - (19 / 3 : ℝ) * sy) * (u ^ 2 - y) ^ 2 +
          ((2 * Real.pi) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (19 / 6 : ℝ) / sy) * (u ^ 2 - y) ^ 3) * p u =
          ((2 * Real.pi) * sy * Real.exp (2 * sy) - (19 / 3 : ℝ) * sy +
            ((2 * Real.pi) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (19 / 6 : ℝ) / sy) * (u ^ 2 - y)) *
          ((u ^ 2 - y) ^ 2 * p u) by ring]
    set A0 : ℝ := (2 * Real.pi) * sy * Real.exp (2 * sy) - (19 / 3 : ℝ) * sy
    set B0 : ℝ := (2 * Real.pi) * (1 / (2 * sy) + 1) * Real.exp (2 * sy) - (19 / 6 : ℝ) / sy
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
    have hmgf := (xi_pi_y_exp_ge_mgf hn (by linarith) hcurv).1
    have hpe_ge : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ (2 * Real.pi) * sy * Real.exp (2 * sy) := by
      have h42 : ((4 * n + 2 : ℕ) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hR : 4 * Real.pi * y * Real.exp (2 * sy) = 2 * sy * ((2 * Real.pi) * sy * Real.exp (2 * sy)) := by
        rw [← hsy2]; ring
      have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) = 2 * sy * (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c)) := by
        rw [h42]; ring
      exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * sy)
    have hA_lo : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) - (19 / 3 : ℝ) * sy ≤ A0 := by dsimp only [A0]; linarith
    have hBy_lo : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (19 / 6 : ℝ) * sy ≤ B0 * y := by
      have hBy_eq : B0 * y = ((2 * Real.pi) * sy * Real.exp (2 * sy)) * (1 / 2 + sy) - (19 / 6 : ℝ) * sy := by
        dsimp only [B0]; rw [← hsy2]; field_simp [hsy_pos.ne']
      rw [hBy_eq]
      have := mul_le_mul_of_nonneg_right hpe_ge (by positivity : 0 ≤ 1 / 2 + sy)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hA_lo hV2_nn
    have h2 := mul_le_mul_of_nonneg_right hBy_lo hV3_pos.le
    have h2n5 : (((2 * n + 5 : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c)) * V2 =
        (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c)) * V2 := by push_cast; ring
    linarith

/-- **Universal Telescoping Skewness Lower Bound for Riemann `ξ(s)`:**
    `V_2(n) - V_2(n - 1) ≤ V_3(n)` for EVERY `n ≥ 1`. -/
theorem xi_V3_ge_V2_sub_V2_prev {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V2_prev : ℝ := M (n - 1) * M (n + 1) / M n ^ 2 - 1
    V2 - V2_prev ≤ V3 := by
  obtain ⟨hpos, _, _, _, _, _, hint_pow, _, _⟩ := xi_kernel_dom_and_integrable
  exact V3_ge_V2_sub_V2_prev hn (fun u hu => hpos u (Set.mem_Ioi.mp hu).le)
    (hint_pow _) (hint_pow _) (hint_pow _) (hint_pow _) (hint_pow _)
    (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n - 1)).1
    (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
    (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1

end

#print axioms xiBLFunctionDeriv2_le_sharp
#print axioms xiBLFunction_quad_upper_sharp
#print axioms xi_bl_turan_upper_sharp
#print axioms xi_h_inf_triv
#print axioms xi_h_inf_theta
#print axioms xi_fourth_moment_bound
#print axioms xi_V3_upper_bound
#print axioms xi_V3_ge_V2_sub_V2_prev

end ExactFlickerTheorem.RiemannHypothesis.Research.XiSharpBLAndFourthMoment
