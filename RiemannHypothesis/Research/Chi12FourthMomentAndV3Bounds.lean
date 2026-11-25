module

public import RiemannHypothesis.Research.BrascampLiebFourthMomentEngine
public import RiemannHypothesis.Research.Chi12MGFExponentialLowerBound

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12FourthMomentAndV3Bounds

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12MGFExponentialLowerBound
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebFourthMomentEngine

@[expose] public section

-- ============================================================================
-- SECTION 1: `L(s, χ_{+12})` `h_n` INFIMUM BOUNDS (`u_* < s_y` & `θ`-SLICE)
-- ============================================================================

/-- Trivial `u_* < s_y` curvature floor `2n / y^2 ≤ h_n(u)` (for the asymptotic tail `s_y ≥ 10`). -/
theorem chi12_h_inf_triv {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < sy → 1 ≤ sy * (sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u → 2 * (n : ℝ) / y ^ 2 ≤ 2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  intro hsy1 hcond u hu
  have hy_pos : 0 < y := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := chi12_pi3_y_exp_ge_mgf hn (by linarith) hcurv
  dsimp only at hmgf
  have hphi : 4 * (n : ℝ) ≤ (Real.pi / 3) * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by
    have hmul := mul_le_mul_of_nonneg_right hmgf (show 0 ≤ sy - 1 by linarith)
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : 4 * (n : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) :=
      h42.trans (le_mul_of_one_le_right (by positivity) hcond)
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (sy - 1) =
        ((4 * n + 2 : ℕ) : ℝ) * (sy * (sy - 1) * (1 - 4 / c)) := by ring
    have hR : (Real.pi / 3) * y * Real.exp (2 * sy) * (sy - 1) =
        (Real.pi / 3) * sy ^ 2 * (sy - 1) * Real.exp (2 * sy) := by rw [hsy2]; ring
    linarith
  have hge := h_n_ge_of_u0 hn hsy1 hphi u hu
  have hsy4 : sy ^ 4 = y ^ 2 := by calc sy ^ 4 = (sy ^ 2) ^ 2 := by ring
    _ = y ^ 2 := by rw [hsy2]
  have hgt1 : 1 ≤ (sy + 1) / (sy - 1) := (one_le_div (by linarith)).mpr (by linarith)
  have hle : 2 * (n : ℝ) / y ^ 2 ≤ (2 * (n : ℝ) / sy ^ 4) * ((sy + 1) / (sy - 1)) := by
    rw [hsy4]; exact le_mul_of_one_le_right (by positivity) hgt1
  exact hle.trans hge

/-- Sharp `θ`-slice curvature floor on `h_n(u)` when `u_* ≤ θ * s_y`. -/
theorem chi12_h_inf_theta {n : ℕ} (hn : 1 ≤ n) {c θ : ℝ} (hc : 4 < c) (hθ0 : 0 < θ)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    1 < θ * sy →
    Real.exp (2 * (1 - θ) * sy) ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) →
    ∀ u : ℝ, 0 < u →
      (2 * (n : ℝ) / (θ ^ 4 * y ^ 2)) * ((θ * sy + 1) / (θ * sy - 1)) ≤
        2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2 := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  set y := M (n + 1) / M n
  set sy := Real.sqrt y
  intro hθsy1 hcond u hu
  have hy_pos : 0 < y := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
  have hsy2 : sy ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hmgf := chi12_pi3_y_exp_ge_mgf hn (by linarith) hcurv
  dsimp only at hmgf
  have hphi : 4 * (n : ℝ) ≤ (Real.pi / 3) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
    have hfac_nn : 0 ≤ θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have : 0 < θ * sy - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_right hmgf hfac_nn
    have hexp_mul : Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy)) = Real.exp (2 * (θ * sy)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hR : (Real.pi / 3) * y * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        (Real.pi / 3) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by
      rw [← hsy2]
      calc (Real.pi / 3) * sy ^ 2 * Real.exp (2 * sy) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy)))
          = (Real.pi / 3) * (θ * sy) ^ 2 * (θ * sy - 1) * (Real.exp (2 * sy) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
        _ = (Real.pi / 3) * (θ * sy) ^ 2 * (θ * sy - 1) * Real.exp (2 * (θ * sy)) := by rw [hexp_mul]
    have h1_le : 1 ≤ θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy)) := by
      have hm := mul_le_mul_of_nonneg_right hcond (Real.exp_pos (-(2 * (1 - θ) * sy))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; exact hm
    have hL : ((4 * n + 2 : ℕ) : ℝ) * sy * (1 - 4 / c) * (θ ^ 2 * (θ * sy - 1) * Real.exp (-(2 * (1 - θ) * sy))) =
        ((4 * n + 2 : ℕ) : ℝ) * (θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy))) := by ring
    have h42 : (4 * (n : ℝ)) ≤ ((4 * n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hlow : 4 * (n : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) * (θ ^ 2 * sy * (θ * sy - 1) * (1 - 4 / c) * Real.exp (-(2 * (1 - θ) * sy))) :=
      h42.trans (le_mul_of_one_le_right (by positivity) h1_le)
    linarith
  have hge := h_n_ge_of_u0 hn hθsy1 hphi u hu
  have hpow4 : (θ * sy) ^ 4 = θ ^ 4 * y ^ 2 := by
    calc (θ * sy) ^ 4 = θ ^ 4 * (sy ^ 2) ^ 2 := by ring
      _ = θ ^ 4 * y ^ 2 := by rw [hsy2]
  rw [hpow4] at hge; exact hge

-- ============================================================================
-- SECTION 2: `L(s, χ_{+12})` CENTERED 4TH-MOMENT & ONE-SIDED `V_3` BOUNDS
-- ============================================================================

private theorem cs_Ioi_q {w f g : ℝ → ℝ}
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

/-- Helper: shared smoothness, domination, and integrability package for `chi12Phi` on `[0, ∞)`. -/
private theorem chi12_kernel_dom_and_integrable :
    let L : ℝ → ℝ := fun t => Real.log (chi12Phi t)
    let L1 : ℝ → ℝ := deriv L
    let L2 : ℝ → ℝ := iteratedDeriv 2 L
    (∀ u : ℝ, 0 ≤ u → 0 < chi12Phi u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt chi12Phi (L1 u * chi12Phi u) u) ∧
    (∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u) ∧
    ContinuousOn chi12Phi (Set.Ici 0) ∧
    ContinuousOn L1 (Set.Ici 0) ∧
    ContinuousOn L2 (Set.Ici 0) ∧
    (∀ (m : ℕ) (A : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → u ^ m * Real.exp (A * u) * chi12Phi u ≤ K * Real.exp (-u)) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * chi12Phi u) (Set.Ioi 0)) ∧
    (∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * chi12Phi u) (Set.Ioi 0)) ∧
    (∀ u : ℝ, 0 ≤ u → (Real.pi / 6) * Real.exp (2 * u) - 54 / 98 ≤ -L1 u) := by
  dsimp only
  have h12c := certified_noSiegelZero_d12
  have h12p := char12EvenC_primitive_and_lift
  have hlift : IsRealCharLift 12 char12EvenC chi12Z := h12c.2.2.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 hlift
    (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl)
    (fun _ ht => chi12_one_add_R_pos_all ht)
  let L : ℝ → ℝ := fun t => Real.log (chi12Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < chi12Phi u := fun u hu => (hchain_all.1 u (by linarith)).1
  have hΦ_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt chi12Phi (L1 u * chi12Phi u) u := fun u hu => by
    have hc_u := hchain_all.1 u (by linarith)
    have hpos_u : chi12Phi u ≠ 0 := (hpos u hu).ne'
    have hL1 : L1 u = charPhiDeriv 12 chi12Z .even0 u / chi12Phi u := (hc_u.2.1.log hpos_u).deriv
    exact hc_u.2.1.congr_deriv (by rw [hL1, div_mul_cancel₀ _ hpos_u])
  have hL1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u := fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1
  have hΦ_cont : ContinuousOn chi12Phi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hchain_all.1 u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.1.continuousAt
  have hT0_dom : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 12 .even0 u * Real.exp (A * u) ≤ K * Real.exp (-u) := fun A => by
    obtain ⟨K, hK, hKbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / 12) (A + charAlpha .even0)
    refine ⟨4 * K, by positivity, fun u hu => ?_⟩
    unfold charT0 charXVar; simp only [Nat.cast_ofNat]
    have harg : 4 * Real.exp (charAlpha .even0 * u) * Real.exp (-(Real.pi / 12 * Real.exp (2 * u))) * Real.exp (A * u) =
        4 * Real.exp ((A + charAlpha .even0) * u - (Real.pi / 12) * Real.exp (2 * u)) := by
      rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [harg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hKbd u hu) (by norm_num)
  have hΦ_le : ∀ u : ℝ, 0 ≤ u → chi12Phi u ≤ 2 * charT0 12 .even0 u := fun u hu => by
    change charPolyaKernel 12 chi12Z .even0 u ≤ _
    rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift (show chi12Z 1 = 1 from rfl) .even0 u]
    have hT0_nn : 0 ≤ charT0 12 .even0 u := by unfold charT0; positivity
    nlinarith [(abs_le.mp (chi12_logDeriv2_bounds hu).2.2.1).2]
  have hdom_all : ∀ (m : ℕ) (A : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ m * Real.exp (A * u) * chi12Phi u ≤ K * Real.exp (-u) := fun m A => by
    obtain ⟨K, hK, hKbd⟩ := hT0_dom (A + 1)
    refine ⟨2 * (Nat.factorial m : ℝ) * K, by positivity, fun u hu => ?_⟩
    have hpow : u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
    calc u ^ m * Real.exp (A * u) * chi12Phi u
        ≤ ((Nat.factorial m : ℝ) * Real.exp u) * Real.exp (A * u) * (2 * charT0 12 .even0 u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (hΦ_le u hu) (hpos u hu).le (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * (charT0 12 .even0 u * Real.exp ((A + 1) * u)) := by
          have he : Real.exp u * Real.exp (A * u) = Real.exp ((A + 1) * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination 2 * (Nat.factorial m : ℝ) * charT0 12 .even0 u * he
      _ ≤ 2 * (Nat.factorial m : ℝ) * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hKbd u hu) (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * K * Real.exp (-u) := by ring
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_pow : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨K, _, hK⟩ := hdom_all m 0
    refine (hint_e.const_mul K).mono'
      (((continuous_pow m).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 m) (hpos u hu0).le)]
    simpa using hK u hu0
  have hnegL1_ge : ∀ u : ℝ, 0 ≤ u → (Real.pi / 6) * Real.exp (2 * u) - 54 / 98 ≤ -L1 u := fun u hu => by
    have hc_u := hchain_all.1 u (by linarith)
    have hbd := chi12_logDeriv2_bounds hu
    have hL1_eq : L1 u = (1 / 2 : ℝ) - 2 * charXVar 12 u +
        charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u) := by
      simpa [L1, L, chi12Phi, charAlpha] using hc_u.2.2.1.deriv
    have h1R : (49 / 50 : ℝ) ≤ 1 + charRSeries 12 chi12Z .even0 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have h1R_pos : 0 < 1 + charRSeries 12 chi12Z .even0 0 u := by linarith
    have hdiv : charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u) ≤ 5 / 98 := by
      rw [div_le_iff₀ h1R_pos]; linarith [(abs_le.mp hbd.2.2.2.1).2]
    have h2x : 2 * charXVar 12 u = (Real.pi / 6) * Real.exp (2 * u) := by unfold charXVar; norm_num; ring
    linarith
  have hL1_abs : ∀ u : ℝ, 0 ≤ u → |L1 u| ≤ 4 * Real.exp (2 * u) := fun u hu => by
    have h1 := (chi12_logDeriv2_sandwich hu).2.2
    have hL1_eq : L1 u = (1 / 2 : ℝ) - 2 * charXVar 12 u +
        charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u) := by
      simpa [L1, L, chi12Phi, charAlpha] using (hchain_all.1 u (by linarith)).2.2.1.deriv
    have hbd := chi12_logDeriv2_bounds hu
    have h1R_pos : 0 < 1 + charRSeries 12 chi12Z .even0 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have hdiv_ge : -(1 / 2 : ℝ) ≤ charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u) := by
      rw [le_div_iff₀ h1R_pos]; linarith [(abs_le.mp hbd.2.2.2.1).1, (abs_le.mp hbd.2.2.1).1]
    have h2x : 2 * charXVar 12 u = (Real.pi / 6) * Real.exp (2 * u) := by unfold charXVar; norm_num; ring
    rw [abs_of_nonpos h1]; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
  have hint_pow_L1 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨K, _, hK⟩ := hdom_all m 2
    refine (hint_e.const_mul (4 * K)).mono'
      ((((continuous_pow m).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    calc u ^ m * |L1 u| * chi12Phi u
        ≤ u ^ m * (4 * Real.exp (2 * u)) * chi12Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1_abs u hu0) (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 4 * (u ^ m * Real.exp (2 * u) * chi12Phi u) := by ring
      _ ≤ 4 * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hK u hu0) (by norm_num)
      _ = 4 * K * Real.exp (-u) := by ring
  exact ⟨hpos, hΦ_d, hL1_d, hΦ_cont, hL1_cont, hL2_cont, hdom_all, hint_pow, hint_pow_L1, hnegL1_ge⟩

/-- Helper: exact centered-moment integral formulas `I_1 = 0, I_2 = M_n y^2 V_2, I_3 = M_n y^3 V_3, I_4 = M_n y^4 V_4`. -/
private theorem chi12_centered_moment_identities (n : ℕ) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi12Phi u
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
  have hker := chi12_kernel_dom_and_integrable
  have hint_pow := hker.2.2.2.2.2.2.2.1
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi12Phi u
  have hMn_pos : 0 < M n := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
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
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) * p u) (fun u => u ^ (2 * 1) * p u - y * (u ^ (2 * 0) * p u)) (Set.Ioi 0) :=
      fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub (hint_pk 1) ((hint_pk 0).const_mul y),
      integral_const_mul, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM1]; ring
  have hId2 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M n * y ^ 2 * V2 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) :=
      (hint_pk 2).sub ((hint_pk 1).const_mul (2 * y))
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u)
        (fun u => (u ^ (2 * 2) * p u - (2 * y) * (u ^ (2 * 1) * p u)) + y ^ 2 * (u ^ (2 * 0) * p u)) (Set.Ioi 0) :=
      fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add h12 ((hint_pk 0).const_mul (y ^ 2)),
      integral_sub (hint_pk 2) ((hint_pk 1).const_mul (2 * y)), integral_const_mul, integral_const_mul,
      hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM2, hM1]; ring
  have hId3 : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 3 * p u) = M n * y ^ 3 * V3 := by
    have h12 : IntegrableOn (fun u => u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) (Set.Ioi 0) :=
      (hint_pk 3).sub ((hint_pk 2).const_mul (3 * y))
    have h123 : IntegrableOn (fun u => (u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) +
        (3 * y ^ 2) * (u ^ (2 * 1) * p u)) (Set.Ioi 0) :=
      h12.add ((hint_pk 1).const_mul (3 * y ^ 2))
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 3 * p u)
        (fun u => ((u ^ (2 * 3) * p u - (3 * y) * (u ^ (2 * 2) * p u)) + (3 * y ^ 2) * (u ^ (2 * 1) * p u)) -
          y ^ 3 * (u ^ (2 * 0) * p u)) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h123 ((hint_pk 0).const_mul (y ^ 3)),
      integral_add h12 ((hint_pk 1).const_mul (3 * y ^ 2)), integral_sub (hint_pk 3) ((hint_pk 2).const_mul (3 * y)),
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
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 4 * p u)
        (fun u => (((u ^ (2 * 4) * p u - (4 * y) * (u ^ (2 * 3) * p u)) + (6 * y ^ 2) * (u ^ (2 * 2) * p u)) -
          (4 * y ^ 3) * (u ^ (2 * 1) * p u)) + y ^ 4 * (u ^ (2 * 0) * p u)) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1234 ((hint_pk 0).const_mul (y ^ 4)),
      integral_sub h123 ((hint_pk 1).const_mul (4 * y ^ 3)), integral_add h12 ((hint_pk 2).const_mul (6 * y ^ 2)),
      integral_sub (hint_pk 4) ((hint_pk 3).const_mul (4 * y)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hMk_eq 4, hMk_eq 3, hMk_eq 2, hMk_eq 1, hMk_eq 0, Nat.add_zero, hM4, hM3, hM2, hM1]; ring
  exact ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩

/-- **Brascamp–Lieb 4th-Moment Variance Bound & Cauchy–Schwarz Package for `L(s, χ_{+12})`:**
    Given any uniform lower bound `H ≤ 2n / u^4 + (π/3) e^{2u} / u^2` (`u > 0`), proves
    `0 < M n`, `0 < M (n+1)`, `0 < M (n+4)`, `0 ≤ V2`, `V2^2 ≤ V4`,
    `V3^2 ≤ V2 * (V4 - V2^2)`, and `V4 - V2^2 ≤ (16 / (y^2 * H)) * V2`. -/
theorem chi12_fourth_moment_bound {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : 0 < H)
    (hH_lb : ∀ u : ℝ, 0 < u → H ≤ 2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    let V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
    0 < M n ∧ 0 < M (n + 1) ∧ 0 < M (n + 4) ∧
    0 ≤ V2 ∧ V2 ^ 2 ≤ V4 ∧
    V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2) ∧
    V4 - V2 ^ 2 ≤ (16 / (y ^ 2 * H)) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, hL1_d, hΦ_cont, _, hL2_cont, _, hint_pow, _, _⟩ := chi12_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, hint_d4, hId1, hId2, hId3, hId4⟩ := chi12_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (chi12Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi12Phi u
  have hMn_pos : 0 < M n := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
  have hMn4_pos : 0 < M (n + 4) := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 4)).1
  set y : ℝ := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos hMn1_pos hMn_pos
  set V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
  set V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
  set V4 : ℝ := M (n + 4) / (M n * y ^ 4) - 4 * V3 - 6 * V2 - 1
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hV2_nn : 0 ≤ V2 := by
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    rw [hId2] at hnn
    by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (sq_pos_of_pos hy_pos)]
  set m0 : ℝ := y ^ 2 * V2
  have hg_sq_int : IntegrableOn (fun u => ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_d4.sub (hint_d2.const_mul (2 * m0))).add ((hint_pow (2 * n)).const_mul (m0 ^ 2)))
      (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply, p]; ring) measurableSet_Ioi
  have hId_var4 : (∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u) = M n * y ^ 4 * (V4 - V2 ^ 2) := by
    have hsub : IntegrableOn (fun u => (u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) (Set.Ioi 0) :=
      hint_d4.sub (hint_d2.const_mul (2 * m0))
    have hcongr : Set.EqOn (fun u => ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u)
        (fun u => ((u ^ 2 - y) ^ 4 * p u - (2 * m0) * ((u ^ 2 - y) ^ 2 * p u)) + m0 ^ 2 * (u ^ (2 * n) * chi12Phi u))
        (Set.Ioi 0) := fun u _ => by dsimp only [p]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub ((hint_pow (2 * n)).const_mul (m0 ^ 2)),
      integral_sub hint_d4 (hint_d2.const_mul (2 * m0)), integral_const_mul, integral_const_mul,
      hId4, hId2]
    change M n * y ^ 4 * V4 - 2 * m0 * (M n * y ^ 2 * V2) + m0 ^ 2 * M n = M n * y ^ 4 * (V4 - V2 ^ 2)
    dsimp only [m0]; ring
  have hV4_ge : V2 ^ 2 ≤ V4 := by
    have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 - y) ^ 2 - m0) ^ 2 * p u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    rw [hId_var4] at hnn
    by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (pow_pos hy_pos 4)]
  have hV3_cs : V3 ^ 2 ≤ V2 * (V4 - V2 ^ 2) := by
    have hfg_int : IntegrableOn (fun u => (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint_d3.sub (hint_d1.const_mul m0))
        (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hcs := cs_Ioi_q (w := p) (f := fun u => u ^ 2 - y) (g := fun u => (u ^ 2 - y) ^ 2 - m0)
      (fun u hu => (hp_pos u hu).le) hint_d2 hfg_int hg_sq_int
    have hfg_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u) = M n * y ^ 3 * V3 := by
      have hcongr : Set.EqOn (fun u => (u ^ 2 - y) * ((u ^ 2 - y) ^ 2 - m0) * p u)
          (fun u => (u ^ 2 - y) ^ 3 * p u - m0 * ((u ^ 2 - y) * p u)) (Set.Ioi 0) := fun u _ => by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint_d3 (hint_d1.const_mul m0),
        integral_const_mul, hId3, hId1, mul_zero, sub_zero]
    rw [hfg_eq, hId2, hId_var4] at hcs
    have hpos_f : 0 < M n ^ 2 * y ^ 6 := mul_pos (sq_pos_of_pos hMn_pos) (pow_pos hy_pos 6)
    have h1 : (M n ^ 2 * y ^ 6) * V3 ^ 2 ≤ (M n ^ 2 * y ^ 6) * (V2 * (V4 - V2 ^ 2)) := by linarith
    exact le_of_mul_le_mul_left h1 hpos_f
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
      have h2 := (chi12_logDeriv2_sandwich hu_pos.le).1
      have heq : (2 * (n : ℝ) / u ^ 4 + (Real.pi / 3) * Real.exp (2 * u) / u ^ 2) * u ^ 2 =
          2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) := by field_simp [hu_pos.ne']
      dsimp only [ψ'']; linarith
    have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu =>
      lt_of_lt_of_le (mul_pos hH (sq_pos_of_pos (Set.mem_Ioi.mp hu))) (hψ''_ge u hu)
    have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
      (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
        (hL2_cont.mono Set.Ioi_subset_Ici_self)
    have hpt_le : ∀ u ∈ Set.Ioi (0 : ℝ),
        (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u ≤ (16 / H) * ((u ^ 2 - y) ^ 2 * p u) := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hdiv : 16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u ≤ 16 * u ^ 2 * (u ^ 2 - y) ^ 2 / (H * u ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hH (sq_pos_of_pos hu_pos)) (hψ''_ge u hu)
      have hcancel : 16 * u ^ 2 * (u ^ 2 - y) ^ 2 / (H * u ^ 2) = (16 / H) * (u ^ 2 - y) ^ 2 := by
        field_simp [hH.ne', hu_pos.ne']
      rw [hcancel] at hdiv
      have := mul_le_mul_of_nonneg_right hdiv (hp_pos u hu).le
      linarith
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
      have hnum : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M n * y ^ 2 * V2 := hId2
      have hden : (∫ u in Set.Ioi (0 : ℝ), p u) = M n := rfl
      rw [hnum, hden]; dsimp only [m0]; field_simp [hMn_pos.ne']
    rw [hm0_eq, hId_var4] at hBL
    have hrhs_le : (∫ u in Set.Ioi (0 : ℝ), (16 * u ^ 2 * (u ^ 2 - y) ^ 2 / ψ'' u) * p u) ≤
        (16 / H) * (M n * y ^ 2 * V2) := by
      rw [← hId2, ← integral_const_mul]
      exact setIntegral_mono_on hbl_int (hint_d2.const_mul (16 / H)) measurableSet_Ioi hpt_le
    have htot := hBL.trans hrhs_le
    have hpos4 : 0 < M n * y ^ 4 := mul_pos hMn_pos (pow_pos hy_pos 4)
    have hdiv := div_le_div_of_nonneg_right htot hpos4.le
    rw [mul_div_cancel_left₀ _ hpos4.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hMn_pos.ne', hy_pos.ne', hH.ne'])
  exact ⟨hMn_pos, hMn1_pos, hMn4_pos, hV2_nn, hV4_ge, hV3_cs, hV4_ub⟩

/-- **One-Sided Global Tangent-Convexity Upper Bound on `V_3` for `L(s, χ_{+12})`:**
    Holds unconditionally for ALL `V_3` (positive, zero, or negative) whenever `1 ≤ s_y`, `4 < c`,
    and `0 ≤ (2n+1)(1 - 4/c)(1/2 + s_y) - (27/98) s_y`. -/
theorem chi12_V3_upper_bound {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 4 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y : ℝ := M (n + 1) / M n
    let sy : ℝ := Real.sqrt y
    let V2 : ℝ := M (n + 2) / (M n * y ^ 2) - 1
    let V3 : ℝ := M (n + 3) / (M n * y ^ 3) - 3 * V2 - 1
    1 ≤ sy →
    0 ≤ ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy →
    (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy) * V3 ≤
      (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (54 / 98 : ℝ) * sy) * V2 := by
  dsimp only
  obtain ⟨hpos, hΦ_d, _, _, _, _, hdom_all, _, hint_pow_L1, hnegL1_ge⟩ := chi12_kernel_dom_and_integrable
  obtain ⟨hint_d1, hint_d2, hint_d3, _, hId1, hId2, hId3, _⟩ := chi12_centered_moment_identities n
  let L : ℝ → ℝ := fun t => Real.log (chi12Phi t)
  let L1 : ℝ → ℝ := deriv L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi12Phi u
  have hMn_pos : 0 < M n := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).1
  have hMn1_pos : 0 < M (n + 1) := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n + 1)).1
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
      setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    rw [hId2] at hnn
    by_contra hlt; push Not at hlt; nlinarith [mul_pos hMn_pos (sq_pos_of_pos hy_pos)]
  intro hsy_ge1 hBlo_nn
  rcases le_or_gt V3 0 with hV3_np | hV3_pos
  · have hL : (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy) * V3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hBlo_nn hV3_np
    have hR : 0 ≤ (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (54 / 98 : ℝ) * sy) * V2 := by
      have : 0 < 4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (54 / 98 : ℝ) * sy := by positivity
      exact mul_nonneg this.le hV2_nn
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
      let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * (u ^ 2 - y) ^ 2 * chi12Phi u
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
            have hnn : 0 ≤ F u := by
              dsimp only [F]; exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (sq_nonneg _)) (hpos u hu).le
            rw [abs_of_nonneg hnn]
            have hsq_le : (u ^ 2 - y) ^ 2 ≤ u ^ 4 + y ^ 2 := by
              have h2uy : 0 ≤ 2 * u ^ 2 * y := by positivity
              linarith [show (u ^ 2 - y) ^ 2 = u ^ 4 - 2 * u ^ 2 * y + y ^ 2 by ring]
            have hstep : F u ≤ u ^ (2 * n + 5) * chi12Phi u + y ^ 2 * (u ^ (2 * n + 1) * chi12Phi u) := by
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hu (2 * n + 1))) (hpos u hu).le
              have hp5 : u ^ (2 * n + 5) = u ^ (2 * n + 1) * u ^ 4 := by
                rw [show 2 * n + 5 = (2 * n + 1) + 4 by ring, pow_add]
              dsimp only [F]; rw [hp5]; linarith
            have h5 : u ^ (2 * n + 5) * chi12Phi u ≤ K5 * Real.exp (-u) := by simpa using hK5 u hu
            have h1 : u ^ (2 * n + 1) * chi12Phi u ≤ K1 * Real.exp (-u) := by simpa using hK1 u hu
            have hy2_h1 : y ^ 2 * (u ^ (2 * n + 1) * chi12Phi u) ≤ y ^ 2 * (K1 * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
            dsimp only [Ctot]
            linarith [show (K5 + y ^ 2 * K1) * Real.exp (-u) = K5 * Real.exp (-u) + y ^ 2 * (K1 * Real.exp (-u)) by ring]
          have hnorm : Tendsto (fun u => |F u|) atTop (𝓝 0) :=
            squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u _ => abs_nonneg _)
              ((eventually_ge_atTop (0 : ℝ)).mono hF_bd)
              (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul Ctot)
          exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)
      have hadd_F : IntegrableOn (fun u => ((2 * n + 5 : ℕ) : ℝ) * ((u ^ 2 - y) ^ 2 * p u) +
          (4 * y) * ((u ^ 2 - y) * p u)) (Set.Ioi 0) :=
        (hint_d2.const_mul ((2 * n + 5 : ℕ) : ℝ)).add (hint_d1.const_mul (4 * y))
      have hcongr : Set.EqOn F' (fun u => (((2 * n + 5 : ℕ) : ℝ) * ((u ^ 2 - y) ^ 2 * p u) +
          (4 * y) * ((u ^ 2 - y) * p u)) - (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
        fun u _ => by dsimp only [F']; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_sub hadd_F hint_uL1_d2,
        integral_add (hint_d2.const_mul _) (hint_d1.const_mul _),
        integral_const_mul, integral_const_mul, hId2, hId1, mul_zero, add_zero] at hF0
      linarith
    set Q : ℝ := (Real.pi / 6) * sy * Real.exp (2 * sy)
    set α : ℝ := Q - (54 / 98 : ℝ) * sy
    set β : ℝ := Q * (1 / (2 * y) + 1 / sy) - (27 / 98 : ℝ) / sy
    have hpt_v3 : ∀ u ∈ Set.Ioi (0 : ℝ),
        (α * ((u ^ 2 - y) ^ 2 * p u) + β * ((u ^ 2 - y) ^ 3 * p u)) ≤ (-u * L1 u) * (u ^ 2 - y) ^ 2 * p u := fun u hu => by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have h1 : (Real.pi / 6) * u * Real.exp (2 * u) - (54 / 98 : ℝ) * u ≤ -u * L1 u := by
        have := mul_le_mul_of_nonneg_left (hnegL1_ge u hu_pos.le) hu_pos.le; linarith
      have htan := mul_le_mul_of_nonneg_left (u_exp_two_u_ge_tangent hsy_ge1 hu_pos.le) (by positivity : (0 : ℝ) ≤ Real.pi / 6)
      have htan_eq : (Real.pi / 6) * (sy * Real.exp (2 * sy) + (1 / (2 * sy) + 1) * Real.exp (2 * sy) * (u ^ 2 - sy ^ 2)) =
          Q + Q * (1 / (2 * y) + 1 / sy) * (u ^ 2 - y) := by
        dsimp only [Q]; rw [hsy2]; field_simp [hsy_pos.ne', hy_pos.ne']; rw [← hsy2]; ring
      have hamgm : u ≤ sy + (u ^ 2 - y) / (2 * sy) := by
        have hsq : 0 ≤ (u - sy) ^ 2 := sq_nonneg _
        rw [← hsy2]; field_simp [hsy_pos.ne']; nlinarith
      have hcoef_le : α + β * (u ^ 2 - y) ≤ -u * L1 u := by
        dsimp only [α, β]
        have h54 : (54 / 98 : ℝ) * u ≤ (54 / 98 : ℝ) * sy + ((27 / 98 : ℝ) / sy) * (u ^ 2 - y) := by
          have := mul_le_mul_of_nonneg_left hamgm (by norm_num : (0 : ℝ) ≤ 54 / 98)
          linarith [show (54 / 98 : ℝ) * (sy + (u ^ 2 - y) / (2 * sy)) =
            (54 / 98 : ℝ) * sy + ((27 / 98 : ℝ) / sy) * (u ^ 2 - y) by ring]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg (sq_nonneg (u ^ 2 - y)) (hp_pos u hu).le)
      linarith [show (α + β * (u ^ 2 - y)) * ((u ^ 2 - y) ^ 2 * p u) =
        α * ((u ^ 2 - y) ^ 2 * p u) + β * ((u ^ 2 - y) ^ 3 * p u) by ring]
    have hint_ab : IntegrableOn (fun u => α * ((u ^ 2 - y) ^ 2 * p u) + β * ((u ^ 2 - y) ^ 3 * p u)) (Set.Ioi 0) :=
      (hint_d2.const_mul α).add (hint_d3.const_mul β)
    have hint_le := setIntegral_mono_on hint_ab hint_uL1_d2 measurableSet_Ioi hpt_v3
    rw [integral_add (hint_d2.const_mul α) (hint_d3.const_mul β), integral_const_mul, integral_const_mul,
      hId2, hId3, hibp_v3] at hint_le
    have hdiv := div_le_div_of_nonneg_right hint_le (mul_pos hMn_pos (sq_pos_of_pos hy_pos)).le
    have hL_eq : (α * (M n * y ^ 2 * V2) + β * (M n * y ^ 3 * V3)) / (M n * y ^ 2) =
        α * V2 + (β * y) * V3 := by field_simp [hMn_pos.ne', hy_pos.ne']
    have hR_eq : (((2 * n + 5 : ℕ) : ℝ) * (M n * y ^ 2 * V2)) / (M n * y ^ 2) =
        ((2 * n + 5 : ℕ) : ℝ) * V2 := by field_simp [hMn_pos.ne', hy_pos.ne']
    rw [hL_eq, hR_eq] at hdiv
    have hβy : β * y = Q * (1 / 2 + sy) - (27 / 98 : ℝ) * sy := by
      dsimp only [β]; rw [← hsy2]; field_simp [hsy_pos.ne']
    rw [hβy] at hdiv
    have hQ_ge : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) ≤ Q := by
      have hmgf := chi12_pi3_y_exp_ge_mgf hn (by linarith) hcurv
      dsimp only at hmgf
      have h42 : ((4 * n + 2 : ℕ) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hQ2 : (Real.pi / 3) * y * Real.exp (2 * sy) = 2 * sy * Q := by
        dsimp only [Q]; rw [← hsy2]; ring
      rw [h42, hQ2] at hmgf
      have hmul : (2 * sy) * (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c)) ≤ (2 * sy) * Q := by linarith only [hmgf]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hQ_mul : ((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) ≤ Q * (1 / 2 + sy) :=
      mul_le_mul_of_nonneg_right hQ_ge (by positivity)
    have hQ_V3 : (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) * (1 / 2 + sy) - (27 / 98 : ℝ) * sy) * V3 ≤
        (Q * (1 / 2 + sy) - (27 / 98 : ℝ) * sy) * V3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hQ_mul]) hV3_pos.le
    have hQ_V2 : (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) - (54 / 98 : ℝ) * sy) * V2 ≤ α * V2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [α]; linarith only [hQ_ge]) hV2_nn
    have h25_eq : ((2 * n + 5 : ℕ) : ℝ) - (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) - (54 / 98 : ℝ) * sy) =
        4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (54 / 98 : ℝ) * sy := by push_cast; ring
    have hrew : (4 + ((2 * n + 1 : ℕ) : ℝ) * (4 / c) + (54 / 98 : ℝ) * sy) * V2 =
        ((2 * n + 5 : ℕ) : ℝ) * V2 - (((2 * n + 1 : ℕ) : ℝ) * (1 - 4 / c) - (54 / 98 : ℝ) * sy) * V2 := by
      rw [← h25_eq]; ring
    linarith only [hdiv, hQ_V3, hQ_V2, hrew]

end

#print axioms chi12_h_inf_triv
#print axioms chi12_h_inf_theta
#print axioms chi12_fourth_moment_bound
#print axioms chi12_V3_upper_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12FourthMomentAndV3Bounds
