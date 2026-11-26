module

public import RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
public import RiemannHypothesis.Research.Chi4MGFExponentialLowerBound

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4MGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge

@[expose] public section

-- ============================================================================
-- 6×-SHARPENED BRASCAMP–LIEB ENVELOPE & MGF BOOST FOR `L(s, χ_{-4})`
-- ============================================================================

/-- **6×-Sharpened Brascamp–Lieb Second-Derivative Envelope (`χ_{-4}`):**
    Uses `s ≤ 3/2 ⇒ s^2 - 3s/2 ≤ 0` and `s ≥ 3/2 ⇒ 8 s^2 ≤ e^{2s}` + `(12/5)√M√X X^2 ≤ (M+X)^3`
    to improve `chi4BLFunctionDeriv2 M y ≤ 2/M + 1/(2√M)` to `2/M + 1/(12√M)`. -/
theorem chi4BLFunctionDeriv2_le_sharp {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    chi4BLFunctionDeriv2 M y ≤ 2 / M + 1 / (12 * Real.sqrt M) := by
  unfold chi4BLFunctionDeriv2; dsimp only
  set s := Real.sqrt y
  set e := Real.exp (2 * s)
  set X := Real.pi * y * e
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
    have hpos_ext : 0 ≤ 1 / (12 * Real.sqrt M) := by positivity
    exact ((div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le).trans hterm1).trans (by linarith)
  · have hnum_le : 2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤
        2 * M ^ 2 + s ^ 2 * X ^ 2 := by
      have h1 : 0 ≤ (s ^ 2 + (11 / 2 : ℝ) * s) * M * X := by positivity
      have h2 : 0 ≤ (3 / 2 : ℝ) * s * X ^ 2 := by positivity
      linarith
    have hexp : 8 * s ^ 2 ≤ e := exp_two_s_ge_8_sq hs_gt.le
    have hs2_le : s ^ 2 ≤ Real.sqrt X / 5 := by
      have h25 : (5 * s ^ 2) ^ 2 ≤ X := by
        have hX_eq : X = Real.pi * s ^ 2 * e := by dsimp only [X]; rw [hs2]
        rw [hX_eq]
        have hpi8 : (25 : ℝ) ≤ Real.pi * 8 := by linarith [Real.pi_gt_d4]
        calc (5 * s ^ 2) ^ 2 = 25 * (s ^ 2 * s ^ 2) := by ring
          _ ≤ (Real.pi * 8) * (s ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_right hpi8 (by positivity)
          _ = (Real.pi * s ^ 2) * (8 * s ^ 2) := by ring
          _ ≤ (Real.pi * s ^ 2) * e := mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith [Real.le_sqrt_of_sq_le h25]
    have hMX := twelve_fifths_sqrt_le_cube hM hX_pos
    have hterm2 : s ^ 2 * X ^ 2 / (M + X) ^ 3 ≤ 1 / (12 * Real.sqrt M) := by
      have hsrM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
      rw [div_le_div_iff₀ (pow_pos hD_pos 3) (by positivity)]
      calc s ^ 2 * X ^ 2 * (12 * Real.sqrt M)
          ≤ (Real.sqrt X / 5) * X ^ 2 * (12 * Real.sqrt M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2_le (sq_nonneg X)) (by positivity)
        _ = (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 := by ring
        _ ≤ 1 * (M + X) ^ 3 := by rw [one_mul]; exact hMX
    calc (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
        ≤ (2 * M ^ 2 + s ^ 2 * X ^ 2) / (M + X) ^ 3 := div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le
      _ = 2 * M ^ 2 / (M + X) ^ 3 + s ^ 2 * X ^ 2 / (M + X) ^ 3 := add_div _ _ _
      _ ≤ 2 / M + 1 / (12 * Real.sqrt M) := add_le_add hterm1 hterm2

/-- Sharpened quadratic upper bound on `chi4BLFunction M` for all `y, y_0 > 0`. -/
theorem chi4BLFunction_quad_upper_sharp {M y0 y : ℝ} (hM : 0 < M) (hy0 : 0 < y0) (hy : 0 < y) :
    chi4BLFunction M y ≤
      chi4BLFunction M y0 + chi4BLFunctionDeriv M y0 * (y - y0) +
        (1 / M + 1 / (24 * Real.sqrt M)) * (y - y0) ^ 2 := by
  let C : ℝ := 2 / M + 1 / (12 * Real.sqrt M)
  let h : ℝ → ℝ := fun t => chi4BLFunction M y0 + chi4BLFunctionDeriv M y0 * (t - y0) +
    (C / 2) * (t - y0) ^ 2 - chi4BLFunction M t
  let h' : ℝ → ℝ := fun t => chi4BLFunctionDeriv M y0 + C * (t - y0) - chi4BLFunctionDeriv M t
  have hhd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht => by
    have hd1 := (chi4BLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have h1 : HasDerivAt (fun s => chi4BLFunctionDeriv M y0 * (s - y0)) (chi4BLFunctionDeriv M y0) t := by
      simpa using hl.const_mul (chi4BLFunctionDeriv M y0)
    have h2 : HasDerivAt (fun s => (C / 2) * (s - y0) ^ 2) (C * (t - y0)) t := by
      refine ((hl.pow 2).const_mul (C / 2)).congr_deriv ?_; ring
    have hpoly : HasDerivAt (fun s => chi4BLFunction M y0 + chi4BLFunctionDeriv M y0 * (s - y0) + (C / 2) * (s - y0) ^ 2)
        (chi4BLFunctionDeriv M y0 + C * (t - y0)) t := by
      convert (h1.const_add (chi4BLFunction M y0)).add h2 using 1
    exact hpoly.sub hd1
  have hh'd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h' (C - chi4BLFunctionDeriv2 M t) t := fun t ht => by
    have hd2 := (chi4BLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).2.1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have hlin : HasDerivAt (fun s => chi4BLFunctionDeriv M y0 + C * (s - y0)) C t := by
      simpa using (hl.const_mul C).const_add (chi4BLFunctionDeriv M y0)
    exact hlin.sub hd2
  have hh'_mono : MonotoneOn h' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun t ht => (hh'd t ht).continuousAt)
      (fun t ht => (hh'd t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hh'd t ht0).deriv]; linarith [chi4BLFunctionDeriv2_le_sharp hM ht0]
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
  have hC2 : C / 2 = 1 / M + 1 / (24 * Real.sqrt M) := by dsimp only [C]; ring
  dsimp only [h] at hh_nn; rw [hC2] at hh_nn; linarith

theorem cs_Ioi_c4 {w f g : ℝ → ℝ}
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
        show 2 * (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) * t =
          (2 * t) * ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u by ring,
        ← integral_const_mul, ← integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        ← integral_add h01 hg2]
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

/-- Shared smoothness, domination, integrability, and sharp two-sided `-L'(u)` package for `chi4Phi`. -/
theorem chi4_kernel_dom_and_integrable :
    let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
    let L1 : ℝ → ℝ := deriv L
    let L2 : ℝ → ℝ := iteratedDeriv 2 L
    (∀ u : ℝ, 0 ≤ u → 0 < chi4Phi u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt chi4Phi (L1 u * chi4Phi u) u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u) ∧
    ContinuousOn chi4Phi (Set.Ici 0) ∧
    ContinuousOn L1 (Set.Ici 0) ∧
    ContinuousOn L2 (Set.Ici 0) ∧
    (∀ (m : ℕ) (A : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → u ^ m * Real.exp (A * u) * chi4Phi u ≤ K * Real.exp (-u)) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * chi4Phi u) (Set.Ioi 0)) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * chi4Phi u) (Set.Ioi 0)) ∧
    (∀ u : ℝ, 0 ≤ u → (Real.pi / 2) * Real.exp (2 * u) - 31 / 18 ≤ -L1 u ∧
      -L1 u ≤ (Real.pi / 2) * Real.exp (2 * u) - 23 / 18) := by
  dsimp only
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 hlift
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < chi4Phi u := fun u hu => (hchain_all.1 u (by linarith)).1
  have hΦ_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt chi4Phi (L1 u * chi4Phi u) u := fun u hu => by
    have hc_u := hchain_all.1 u (by linarith)
    have hpos_u : chi4Phi u ≠ 0 := (hpos u hu).ne'
    have hL1 : L1 u = charPhiDeriv 4 chi4Z .odd1 u / chi4Phi u := (hc_u.2.1.log hpos_u).deriv
    exact hc_u.2.1.congr_deriv (by rw [hL1, div_mul_cancel₀ _ hpos_u])
  have hL1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u := fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1
  have hΦ_cont : ContinuousOn chi4Phi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hchain_all.1 u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.1.continuousAt
  have hT0_dom : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 4 .odd1 u * Real.exp (A * u) ≤ K * Real.exp (-u) := fun A => by
    obtain ⟨K, hK, hKbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 4) (A + charAlpha .odd1)
    refine ⟨4 * K, by positivity, fun u hu => ?_⟩
    unfold charT0 charXVar; simp only [Nat.cast_ofNat]
    have harg : 4 * Real.exp (charAlpha .odd1 * u) * Real.exp (-(Real.pi / 4 * Real.exp (2 * u))) * Real.exp (A * u) =
        4 * Real.exp ((A + charAlpha .odd1) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
      rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [harg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hKbd u hu) (by norm_num)
  have hΦ_le : ∀ u : ℝ, 0 ≤ u → chi4Phi u ≤ 2 * charT0 4 .odd1 u := fun u hu => by
    change charPolyaKernel 4 chi4Z .odd1 u ≤ _
    rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi4Z 1 = 1 from rfl) .odd1 u]
    have hT0_nn : 0 ≤ charT0 4 .odd1 u := by unfold charT0; positivity
    nlinarith [(abs_le.mp (chi4_logDeriv2_bounds hu).2.2.1).2]
  have hdom_all : ∀ (m : ℕ) (A : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ m * Real.exp (A * u) * chi4Phi u ≤ K * Real.exp (-u) := fun m A => by
    obtain ⟨K, hK, hKbd⟩ := hT0_dom (A + 1)
    refine ⟨2 * (Nat.factorial m : ℝ) * K, by positivity, fun u hu => ?_⟩
    have hpow : u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
    calc u ^ m * Real.exp (A * u) * chi4Phi u
        ≤ ((Nat.factorial m : ℝ) * Real.exp u) * Real.exp (A * u) * (2 * charT0 4 .odd1 u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (hΦ_le u hu) (hpos u hu).le (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * (charT0 4 .odd1 u * Real.exp ((A + 1) * u)) := by
          have he : Real.exp u * Real.exp (A * u) = Real.exp ((A + 1) * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination 2 * (Nat.factorial m : ℝ) * charT0 4 .odd1 u * he
      _ ≤ 2 * (Nat.factorial m : ℝ) * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hKbd u hu) (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * K * Real.exp (-u) := by ring
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_pow : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * chi4Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨K, _, hK⟩ := hdom_all m 0
    refine (hint_e.const_mul K).mono'
      (((continuous_pow m).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 m) (hpos u hu0).le)]
    simpa using hK u hu0
  have hnegL1_sand : ∀ u : ℝ, 0 ≤ u → (Real.pi / 2) * Real.exp (2 * u) - 31 / 18 ≤ -L1 u ∧
      -L1 u ≤ (Real.pi / 2) * Real.exp (2 * u) - 23 / 18 := fun u hu => by
    have hc_u := hchain_all.1 u (by linarith)
    have hbd := chi4_logDeriv2_bounds hu
    have hL1_eq : L1 u = (3 / 2 : ℝ) - 2 * charXVar 4 u +
        charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) := by
      simpa [L1, L, chi4Phi, charAlpha] using hc_u.2.2.1.deriv
    have h1R : (9 / 10 : ℝ) ≤ 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have h1R_pos : 0 < 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith
    have hdiv_hi : charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) ≤ 2 / 9 := by
      rw [div_le_iff₀ h1R_pos]; linarith [(abs_le.mp hbd.2.2.2.1).2]
    have hdiv_lo : -(2 / 9 : ℝ) ≤ charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) := by
      rw [le_div_iff₀ h1R_pos]; linarith [(abs_le.mp hbd.2.2.2.1).1]
    have h2x : 2 * charXVar 4 u = (Real.pi / 2) * Real.exp (2 * u) := by unfold charXVar; norm_num; ring
    constructor <;> linarith
  have hL1_abs : ∀ u : ℝ, 0 ≤ u → |L1 u| ≤ 4 * Real.exp (2 * u) := fun u hu => by
    have h1 := (chi4_logDeriv2_sandwich hu).2.2
    have h2 := (hnegL1_sand u hu).2
    rw [abs_of_nonpos h1]; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
  have hint_pow_L1 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * chi4Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨K, _, hK⟩ := hdom_all m 2
    refine (hint_e.const_mul (4 * K)).mono'
      ((((continuous_pow m).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    calc u ^ m * |L1 u| * chi4Phi u
        ≤ u ^ m * (4 * Real.exp (2 * u)) * chi4Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1_abs u hu0) (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 4 * (u ^ m * Real.exp (2 * u) * chi4Phi u) := by ring
      _ ≤ 4 * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hK u hu0) (by norm_num)
      _ = 4 * K * Real.exp (-u) := by ring
  exact ⟨hpos, hΦ_d, hL1_d, hΦ_cont, hL1_cont, hL2_cont, hdom_all, hint_pow, hint_pow_L1, hnegL1_sand⟩

/-- **6×-Sharpened Brascamp–Lieb Turán Variance Upper Bound for `L(s, χ_{-4})`:**
    `(1 - (2/n + 1/(6 √(2n)))) * V_2(n) ≤ 4 / (2n + π y_n e^{2√y_n})` for ALL `n ≥ 1`! -/
theorem chi4_bl_turan_upper_sharp {n : ℕ} (hn : 1 ≤ n) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) *
        (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
      4 / (2 * (n : ℝ) + Real.pi * y * Real.exp (2 * Real.sqrt y)) := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, _, hint_pow, _, _⟩ := chi4_kernel_dom_and_integrable
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  have hMn : 0 < M n := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1 : 0 < M (n + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  set y : ℝ := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos hMn1 hMn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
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
  have hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) ≤ ψ'' u := fun u hu => by
    dsimp only [ψ'']; linarith [(chi4_logDeriv2_sandwich (Set.mem_Ioi.mp hu).le).1]
  have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have h1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    have h2 : 0 < Real.pi * Real.exp (2 * u) := mul_pos Real.pi_pos (Real.exp_pos _)
    linarith [hψ''_ge u hu]
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  have h4u2_le : ∀ u ∈ Set.Ioi (0 : ℝ), 4 * u ^ 2 / ψ'' u ≤ 4 * chi4BLFunction (2 * (n : ℝ)) (u ^ 2) := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hlow := hψ''_ge u hu
    have hlow_eq : 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) =
        (2 * (n : ℝ) + Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by field_simp [hu_pos.ne']
    have hlow_pos : 0 < (2 * (n : ℝ) + Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by positivity
    unfold chi4BLFunction; rw [Real.sqrt_sq hu_pos.le]
    calc 4 * u ^ 2 / ψ'' u
        ≤ 4 * u ^ 2 / ((2 * (n : ℝ) + Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hlow_pos (hlow_eq ▸ hlow)
      _ = 4 * ((u ^ 2) ^ 2 / (2 * (n : ℝ) + Real.pi * u ^ 2 * Real.exp (2 * u))) := by field_simp [hu_pos.ne']
  have hg_int : IntegrableOn (fun u => chi4BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) := by
    have hcont_g : ContinuousOn (fun u => chi4BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) :=
      ((continuousOn_of_forall_continuousAt fun u hu =>
        ContinuousAt.comp (g := chi4BLFunction (2 * (n : ℝ))) (f := fun t : ℝ => t ^ 2)
          (chi4BLFunction_deriv2_le h2n_pos (sq_pos_of_pos (Set.mem_Ioi.mp hu))).1.continuousAt
          ((continuous_pow 2).continuousAt)).mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine ((hint_pow (2 * (n + 2))).const_mul (1 / (2 * (n : ℝ)))).mono'
      (hcont_g.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hg_nn : 0 ≤ chi4BLFunction (2 * (n : ℝ)) (u ^ 2) := by unfold chi4BLFunction; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn (hp_pos u hu).le)]
    have hg_le : chi4BLFunction (2 * (n : ℝ)) (u ^ 2) ≤ (u ^ 2) ^ 2 / (2 * (n : ℝ)) := by
      unfold chi4BLFunction
      exact div_le_div_of_nonneg_left (by positivity) h2n_pos
        (by linarith [show 0 ≤ Real.pi * u ^ 2 * Real.exp (2 * Real.sqrt (u ^ 2)) by positivity])
    have hp4 : u ^ (2 * (n + 2)) = (u ^ 2) ^ 2 * u ^ (2 * n) := by rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    dsimp only [p]; rw [hp4]
    calc chi4BLFunction (2 * (n : ℝ)) (u ^ 2) * (u ^ (2 * n) * chi4Phi u)
        ≤ ((u ^ 2) ^ 2 / (2 * (n : ℝ))) * (u ^ (2 * n) * chi4Phi u) := mul_le_mul_of_nonneg_right hg_le (hp_pos u hu).le
      _ = 1 / (2 * (n : ℝ)) * ((u ^ 2) ^ 2 * u ^ (2 * n) * chi4Phi u) := by ring
  have hbl_int : IntegrableOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) := by
    have hcont_bl : ContinuousOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) :=
      (((continuousOn_const.mul (continuous_pow 2).continuousOn).div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine (hg_int.const_mul 4).mono' (hcont_bl.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (hψ''_pos u hu).le) (hp_pos u hu).le)]
    calc (4 * u ^ 2 / ψ'' u) * p u ≤ (4 * chi4BLFunction (2 * (n : ℝ)) (u ^ 2)) * p u :=
          mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le
      _ = 4 * (chi4BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) := by ring
  have hu2p_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 1))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hu4p_int : IntegrableOn (fun u => u ^ 4 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 2))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hBL_Ioi := Ioi_brascampLieb_uSq hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_pos hψ''_cont
    hp_int hu2p_int hu4p_int hbl_int hMn
  dsimp only at hBL_Ioi
  have hy_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = y * M n := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [h1]; dsimp only [y]; exact (div_mul_cancel₀ _ hMn.ne').symm
  have hy_div : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / ∫ u in Set.Ioi (0 : ℝ), p u = y := by
    change (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / M n = y; rw [hy_eq, mul_div_cancel_right₀ _ hMn.ne']
  rw [hy_div] at hBL_Ioi
  have hBL_g : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) ≤
      4 * ∫ u in Set.Ioi (0 : ℝ), chi4BLFunction (2 * (n : ℝ)) (u ^ 2) * p u := by
    refine hBL_Ioi.trans ?_; rw [← integral_const_mul]
    exact setIntegral_mono_on hbl_int (hg_int.const_mul 4) measurableSet_Ioi fun u hu => by
      have := mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le; linarith
  have hsub_var : IntegrableOn (fun u => u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) (Set.Ioi 0) :=
    hu4p_int.sub (hu2p_int.const_mul (2 * y))
  have hvar_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hsub_var.add (hp_int.const_mul (y ^ 2)))
      (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hboot := brascampLieb_quadratic_bootstrap (w := p) (g := chi4BLFunction (2 * (n : ℝ)))
    (y0 := y) (s := chi4BLFunctionDeriv (2 * (n : ℝ)) y)
    (lam := 1 / (2 * (n : ℝ)) + 1 / (24 * Real.sqrt (2 * (n : ℝ))))
    (fun u hu => (hp_pos u hu).le) hy_eq hp_int hu2p_int hvar_int hg_int hBL_g
    (fun t ht => chi4BLFunction_quad_upper_sharp h2n_pos hy_pos ht)
  have hvar_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M (n + 2) - M (n + 1) ^ 2 / M n := by
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u)
        (fun u => (u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) + y ^ 2 * p u) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub_var (hp_int.const_mul (y ^ 2)),
      integral_sub hu4p_int (hu2p_int.const_mul (2 * y)), integral_const_mul, integral_const_mul]
    have hM2_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 4 * p u) = M (n + 2) := by
      dsimp only [M, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [hM2_eq, hM1_eq]; change M (n + 2) - 2 * y * M (n + 1) + y ^ 2 * M n = _
    dsimp only [y]; field_simp [hMn.ne']; ring
  rw [hvar_eq] at hboot
  have hlam : 1 - 4 * (1 / (2 * (n : ℝ)) + 1 / (24 * Real.sqrt (2 * (n : ℝ)))) =
      1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) := by ring
  rw [hlam] at hboot
  have hMy2_pos : 0 < M n * y ^ 2 := mul_pos hMn (sq_pos_of_pos hy_pos)
  have hdiv_le := div_le_div_of_nonneg_right hboot hMy2_pos.le
  have hLHS : (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M (n + 2) - M (n + 1) ^ 2 / M n) /
      (M n * y ^ 2) =
      (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    dsimp only [y]; field_simp [hMn.ne', hMn1.ne']
  have hRHS : 4 * chi4BLFunction (2 * (n : ℝ)) y * (∫ u in Set.Ioi (0 : ℝ), p u) / (M n * y ^ 2) =
      4 / (2 * (n : ℝ) + Real.pi * y * Real.exp (2 * Real.sqrt y)) := by
    change 4 * chi4BLFunction (2 * (n : ℝ)) y * M n / (M n * y ^ 2) = _
    unfold chi4BLFunction
    have hden_pos : 0 < 2 * (n : ℝ) + Real.pi * y * Real.exp (2 * Real.sqrt y) := by positivity
    field_simp [hMn.ne', hy_pos.ne', hden_pos.ne']
  rw [hLHS, hRHS] at hdiv_le
  exact hdiv_le

/-- **Boosted MGF–IBP Exponential Lower Bound for `L(s, χ_{-4})`:**
    Retains the `-23/18` upper bound in `-L'(u) ≤ (π/2) e^{2u} - 23/18` and uses
    `Var_p(u) = y - μ^2 ≤ 1/c` (`Ioi_brascampLieb_id_const`) to prove
    `((4n + 2) √y + (23/9)(y - 1/c)) * (1 - 4/c) ≤ π y e^{2√y}` for all `n ≥ 1, c > 4`. -/
theorem chi4_pi_y_exp_ge_mgf_boost {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y : ℝ := M (n + 1) / M n
    (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + (23 / 9 : ℝ) * (y - 1 / c)) * (1 - 4 / c) ≤
      Real.pi * y * Real.exp (2 * Real.sqrt y) := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, hdom_all, hint_pow, hint_pow_L1, hnegL1_sand⟩ :=
    chi4_kernel_dom_and_integrable
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  have hsand := chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hMn_pos : 0 < M n := hsand.1
  have hy_pos : 0 < M (n + 1) / M n := hsand.2.1
  set y : ℝ := M (n + 1) / M n
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_pow_exp : ∀ (m : ℕ) (A : ℝ), IntegrableOn (fun u : ℝ => u ^ m * Real.exp (A * u) * chi4Phi u) (Set.Ioi 0) := fun m A => by
    obtain ⟨K, _, hK⟩ := hdom_all m A
    refine (hint_e.const_mul K).mono'
      ((((continuous_pow m).continuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu0 m) (Real.exp_pos _).le) (hpos u hu0).le)]
    exact hK u hu0
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hibp : ((2 * n + 1 : ℕ) : ℝ) * M n = ∫ u in Set.Ioi (0 : ℝ), (-u ^ (2 * n + 1) * L1 u) * chi4Phi u := by
    have h0 : (∫ u in Set.Ioi (0 : ℝ), (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n) + u ^ (2 * n + 1) * L1 u) * chi4Phi u) = 0 := by
      refine integral_Ioi_eq_zero_of_hasDerivAt (F := fun u => u ^ (2 * n + 1) * chi4Phi u) (fun u hu => ?_) ?_ ?_ ?_
      · refine ((hasDerivAt_pow (2 * n + 1) u).mul (hΦ_d u (Set.mem_Ioi.mp hu).le)).congr_deriv ?_; push_cast; ring
      · exact IntegrableOn.congr_fun (((hint_pow (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add (hint_pow_L1 (2 * n + 1)))
          (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      · have hc0 : ContinuousAt (fun u : ℝ => u ^ (2 * n + 1) * chi4Phi u) 0 :=
          ((continuous_pow (2 * n + 1)).continuousAt).mul (hΦ_d 0 le_rfl).continuousAt
        have hval0 : (0 : ℝ) ^ (2 * n + 1) * chi4Phi 0 = 0 := by simp
        exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
      · obtain ⟨K, _, hK⟩ := hdom_all (2 * n + 1) 0
        exact squeeze_zero'
          ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hpos u hu).le)
          ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by simpa using hK u hu)
          (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul K)
    have hrew : Set.EqOn (fun u => (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n) + u ^ (2 * n + 1) * L1 u) * chi4Phi u)
        (fun u => ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * chi4Phi u) - (-u ^ (2 * n + 1) * L1 u) * chi4Phi u)
        (Set.Ioi 0) := fun u _ => by ring
    have hint_neg : IntegrableOn (fun u => (-u ^ (2 * n + 1) * L1 u) * chi4Phi u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_pow_L1 (2 * n + 1)).neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub ((hint_pow (2 * n)).const_mul _) hint_neg, integral_const_mul] at h0
    dsimp only [M]; linarith
  have hup_int : IntegrableOn (fun u => u * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * n + 1)) (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi
  have hu2p_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 1))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
  set μ : ℝ := (∫ u in Set.Ioi (0 : ℝ), u * p u) / M n
  have hμ_nn : 0 ≤ μ := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (Set.mem_Ioi.mp hu).le (hp_pos u hu).le) hMn_pos.le
  have hI_le : (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * M n ≤
      (Real.pi / 2) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u := by
    have hint_neg : IntegrableOn (fun u => (-u ^ (2 * n + 1) * L1 u) * chi4Phi u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_pow_L1 (2 * n + 1)).neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    have hint_ue2 : IntegrableOn (fun u => u * Real.exp (2 * u) * p u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2) (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi
    have hmono : (∫ u in Set.Ioi (0 : ℝ), (-u ^ (2 * n + 1) * L1 u) * chi4Phi u) ≤
        ∫ u in Set.Ioi (0 : ℝ), ((Real.pi / 2) * (u * Real.exp (2 * u) * p u) - (23 / 18 : ℝ) * (u * p u)) := by
      refine setIntegral_mono_on hint_neg ((hint_ue2.const_mul _).sub (hup_int.const_mul _)) measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have h1 := (hnegL1_sand u hu0).2
      have hL : (-u ^ (2 * n + 1) * L1 u) * chi4Phi u = (-L1 u) * (u * p u) := by dsimp only [p]; rw [pow_succ]; ring
      have hR : (Real.pi / 2) * (u * Real.exp (2 * u) * p u) - (23 / 18 : ℝ) * (u * p u) =
          ((Real.pi / 2) * Real.exp (2 * u) - 23 / 18) * (u * p u) := by ring
      rw [hL, hR]; exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hu0 (hp_pos u hu).le)
    rw [← hibp, integral_sub (hint_ue2.const_mul _) (hup_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hμM : μ * M n = ∫ u in Set.Ioi (0 : ℝ), u * p u := div_mul_cancel₀ _ hMn_pos.ne'
    linarith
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
  have hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), c ≤ ψ'' u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    dsimp only [ψ'']; linarith [hcurv u hu_pos, (chi4_logDeriv2_sandwich hu_pos.le).1]
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  have hvar_u := Ioi_brascampLieb_id_const (show 0 < c by linarith) hp_pos hp_d (fun _ _ => rfl)
    hψ'_d hψ''_ge hψ''_cont (hint_pow (2 * n)) hup_int hu2p_int hMn_pos
  dsimp only at hvar_u; rw [hM1_eq] at hvar_u
  have hμ2_ge : y - 1 / c ≤ μ ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hvar_u hMn_pos.le
    change (M (n + 1) - (∫ u in Set.Ioi (0 : ℝ), u * p u) ^ 2 / M n) / M n ≤ (1 / c) * M n / M n at h1
    have hL : (M (n + 1) - (∫ u in Set.Ioi (0 : ℝ), u * p u) ^ 2 / M n) / M n = y - μ ^ 2 := by
      dsimp only [y, μ]; field_simp [hMn_pos.ne']
    have hR : (1 / c) * M n / M n = 1 / c := by field_simp [hMn_pos.ne']
    linarith
  have hμ_le : μ ≤ Real.sqrt y := by
    have hcs1 := cs_Ioi_c4 (w := p) (f := fun _ => (1 : ℝ)) (g := fun u => u)
      (fun u hu => (hp_pos u hu).le) (by simpa [p] using hint_pow (2 * n))
      (by simpa [one_mul] using hup_int) hu2p_int
    simp only [one_pow, one_mul] at hcs1; rw [hM1_eq] at hcs1
    have hsq : μ ^ 2 ≤ y := by
      dsimp only [μ, y]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hMn_pos), div_mul_eq_mul_div, le_div_iff₀ hMn_pos]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hcs := cs_Ioi_c4 (w := p) (f := fun u => u) (g := fun u => Real.exp (2 * u))
    (fun u hu => (hp_pos u hu).le) hu2p_int
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2) (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n) 4) (fun u _ => by
      dsimp only [p]; have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [he4]; ring) measurableSet_Ioi)
  have hZ4_eq : (∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * u) ^ 2 * p u) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (4 * u) * p u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [he4]
  rw [hM1_eq, hZ4_eq] at hcs
  obtain ⟨K0, _, hK0⟩ := hdom_all (2 * n) 5
  obtain ⟨K1, _, hK1⟩ := hdom_all (2 * n + 1) 5
  obtain ⟨K2, _, hK2⟩ := hdom_all (2 * n + 2) 5
  have hmgf := Ioi_brascampLieb_mgf_bound (p := p) (ψ' := ψ') (ψ'' := ψ'')
    (D := fun u => (K0 + K1 + K2) * Real.exp (-u)) (c := c) (T := 4) (by linarith) (by norm_num)
    hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_ge hψ''_cont (hint_e.const_mul _)
    (fun u hu => by
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have h0 := hK0 u hu0; have h1 := hK1 u hu0; have h2 := hK2 u hu0
      have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_succ]; ring
      have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp1] at h1; rw [hp2] at h2; dsimp only [p]; rw [show (4 + 1 : ℝ) = 5 by norm_num]; linarith)
    hMn_pos
  dsimp only at hmgf
  have hZ4_le : (∫ u in Set.Ioi (0 : ℝ), Real.exp (4 * u) * p u) ≤ M n * Real.exp (4 * Real.sqrt y + 8 / c) := by
    refine hmgf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMn_pos.le)
    have h42 : (4 : ℝ) ^ 2 / (2 * c) = 8 / c := by ring
    change 4 * μ + 4 ^ 2 / (2 * c) ≤ _
    rw [h42]; linarith
  have hsq_chain : ((((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * M n) ^ 2 ≤
      ((Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by
    have hnn : 0 ≤ (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * M n := by positivity
    have h1 := (pow_le_pow_left₀ hnn hI_le 2).trans_eq (mul_pow (Real.pi / 2) _ 2)
    have hM1y : M (n + 1) = y * M n := by dsimp only [y]; exact (div_mul_cancel₀ _ hMn_pos.ne').symm
    have h2 : (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u) ^ 2 ≤
        M (n + 1) * (M n * Real.exp (4 * Real.sqrt y + 8 / c)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hZ4_le (by rw [hM1y]; positivity))
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.pi / 2)))
    refine h3.trans_eq ?_
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hexp2 : Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 = Real.exp (4 * Real.sqrt y + 8 / c) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hM1y]
    calc (Real.pi / 2) ^ 2 * (y * M n * (M n * Real.exp (4 * Real.sqrt y + 8 / c)))
        = (Real.pi / 2) ^ 2 * M n ^ 2 * Real.sqrt y ^ 2 * Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 := by rw [hsqy, hexp2]; ring
      _ = (Real.pi / 2 * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by ring
  have hlin : (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * M n ≤
      (Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    nlinarith [show 0 ≤ (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * M n by positivity,
      show 0 ≤ (Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) by positivity]
  have hcancel : ((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ ≤ (Real.pi / 2) * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    have hdiv := div_le_div_of_nonneg_right hlin hMn_pos.le
    rw [mul_div_cancel_right₀ _ hMn_pos.ne'] at hdiv; exact hdiv.trans_eq (by field_simp [hMn_pos.ne'])
  have h1m_pos : 0 ≤ 1 - 4 / c := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1m : 1 - 4 / c ≤ Real.exp (-(4 / c)) := by linarith [Real.add_one_le_exp (-(4 / c))]
  have hμsy : y - 1 / c ≤ μ * Real.sqrt y := hμ2_ge.trans (by nlinarith)
  have hboost_le : ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + (23 / 9 : ℝ) * (y - 1 / c) ≤
      (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * (2 * Real.sqrt y) := by
    have h42 : ((4 * n + 2 : ℕ) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h42]; nlinarith
  have hmul_sy : (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * (2 * Real.sqrt y) * Real.exp (-(4 / c)) ≤
      Real.pi * y * Real.exp (2 * Real.sqrt y) := by
    have hstep := mul_le_mul_of_nonneg_right hcancel (show 0 ≤ 2 * Real.sqrt y * Real.exp (-(4 / c)) by positivity)
    refine (by linarith : (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * (2 * Real.sqrt y) * Real.exp (-(4 / c)) ≤
        (Real.pi / 2 * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) * (2 * Real.sqrt y * Real.exp (-(4 / c)))).trans_eq ?_
    have hec : Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c)) = Real.exp (2 * Real.sqrt y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    calc Real.pi / 2 * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) * (2 * Real.sqrt y * Real.exp (-(4 / c)))
        = Real.pi * (Real.sqrt y * Real.sqrt y) * (Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c))) := by ring
      _ = Real.pi * y * Real.exp (2 * Real.sqrt y) := by rw [hsqy, hec]
  have hstep1 := mul_le_mul_of_nonneg_right hboost_le h1m_pos
  have hstep2 := mul_le_mul_of_nonneg_left h1m (show 0 ≤ (((2 * n + 1 : ℕ) : ℝ) + (23 / 18 : ℝ) * μ) * (2 * Real.sqrt y) by positivity)
  exact (hstep1.trans hstep2).trans hmul_sy

end

#print axioms chi4BLFunctionDeriv2_le_sharp
#print axioms chi4_bl_turan_upper_sharp
#print axioms chi4_pi_y_exp_ge_mgf_boost

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost
