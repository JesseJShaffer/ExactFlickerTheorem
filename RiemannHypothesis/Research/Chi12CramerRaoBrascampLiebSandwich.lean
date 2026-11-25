module

public import RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12CramerRaoBrascampLiebSandwich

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
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope

@[expose] public section

/-- **`GRH16.2` (Unconditional All-`n` Cramér–Rao Lower & Quadratic-Corrected Brascamp–Lieb Upper
    Turán-Variance Sandwich for `L(s, χ_{+12})`):**
    With `M_k = ∫_0^∞ u^{2k} Φ_{χ_{+12}}(u) du` and `y_n = M_{n+1} / M_n > 0`:
    1. For ALL `n : ℕ` (Cramér–Rao lower bound, `C_CR = 2`):
       `4 / ((2n + 1) + (4n + 4) √y_n + 2 y_n) ≤ M_n M_{n+2} / M_{n+1}^2 - 1`;
    2. For ALL `n ≥ 1` (quadratic-corrected Brascamp–Lieb upper bound):
       `(1 - (2/n + 1/√(2n))) * (M_n M_{n+2} / M_{n+1}^2 - 1) ≤ 4 / (2n + (π/3) y_n e^{2√y_n})`. -/
theorem chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich (n : ℕ) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
    let y := M (n + 1) / M n
    0 < M n ∧ 0 < y ∧
    4 / (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt y + 2 * y) ≤
      M n * M (n + 2) / M (n + 1) ^ 2 - 1 ∧
    (1 ≤ n →
      (1 - (2 / (n : ℝ) + 1 / Real.sqrt (2 * (n : ℝ)))) *
        (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
        4 / (2 * (n : ℝ) + (Real.pi / 3) * y * Real.exp (2 * Real.sqrt y))) := by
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
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < chi12Phi u := fun u hu => (hchain_all.1 u (by linarith)).1
  have hΦ_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt chi12Phi (L1 u * chi12Phi u) u := fun u hu => by
    have hc := hchain_all.1 u (by linarith)
    have hpos_u : chi12Phi u ≠ 0 := (hpos u hu).ne'
    have hL1 : L1 u = charPhiDeriv 12 chi12Z .even0 u / chi12Phi u :=
      (hc.2.1.log hpos_u).deriv
    refine hc.2.1.congr_deriv ?_
    rw [hL1, div_mul_cancel₀ _ hpos_u]
  have hL1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u := fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hchain_all.1 u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.1.continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hΦ_cont : ContinuousOn chi12Phi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
  have hT0_dom : ∀ A : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 12 .even0 u * Real.exp (A * u) ≤ C * Real.exp (-u) := fun A => by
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
  have hL1_le : ∀ u : ℝ, 0 ≤ u → |L1 u| ≤ 4 * Real.exp (2 * u) := fun u hu => by
    have hc := hchain_all.1 u (by linarith)
    have hbd := chi12_logDeriv2_bounds hu
    have hL1_eq : L1 u = (1 / 2 : ℝ) - 2 * charXVar 12 u +
        charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u) := by
      simpa [L1, L, chi12Phi, charAlpha] using hc.2.2.1.deriv
    have h1R : (49 / 50 : ℝ) ≤ 1 + charRSeries 12 chi12Z .even0 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have h1R_pos : 0 < 1 + charRSeries 12 chi12Z .even0 0 u := by linarith
    have hdiv : |charRSeries 12 chi12Z .even0 1 u / (1 + charRSeries 12 chi12Z .even0 0 u)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos h1R_pos]
      exact (div_le_div_of_nonneg_right hbd.2.2.2.1 h1R_pos.le).trans (by rw [div_le_iff₀ h1R_pos]; linarith)
    have hx_le : charXVar 12 u ≤ Real.exp (2 * u) := by unfold charXVar; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
    have hx_nn : 0 ≤ charXVar 12 u := by unfold charXVar; positivity
    have he1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    rw [hL1_eq, abs_le]; constructor <;> linarith [(abs_le.mp hdiv).1, (abs_le.mp hdiv).2]
  have hL2_le : ∀ u : ℝ, 0 ≤ u → |L2 u| ≤ 6 * Real.exp (2 * u) := fun u hu => by
    have hL2_eq : L2 u = -4 * charXVar 12 u +
        (charRSeries 12 chi12Z .even0 2 u * (1 + charRSeries 12 chi12Z .even0 0 u) -
          charRSeries 12 chi12Z .even0 1 u ^ 2) / (1 + charRSeries 12 chi12Z .even0 0 u) ^ 2 :=
      (hchain_all.1 u (by linarith)).2.2.2.2.1
    have hbd := chi12_logDeriv2_bounds hu
    have h1R_ge : (49 / 50 : ℝ) ≤ 1 + charRSeries 12 chi12Z .even0 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have h1R_le : 1 + charRSeries 12 chi12Z .even0 0 u ≤ 51 / 50 := by linarith [(abs_le.mp hbd.2.2.1).2]
    have h1R_pos : 0 < 1 + charRSeries 12 chi12Z .even0 0 u := by linarith
    have hfrac : |(charRSeries 12 chi12Z .even0 2 u * (1 + charRSeries 12 chi12Z .even0 0 u) -
        charRSeries 12 chi12Z .even0 1 u ^ 2) / (1 + charRSeries 12 chi12Z .even0 0 u) ^ 2| ≤ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos h1R_pos)]
      have hnum : |charRSeries 12 chi12Z .even0 2 u * (1 + charRSeries 12 chi12Z .even0 0 u) -
          charRSeries 12 chi12Z .even0 1 u ^ 2| ≤ 6 / 10 := by
        have hsq : charRSeries 12 chi12Z .even0 1 u ^ 2 ≤ 1 / 400 := by have := abs_le.mp hbd.2.2.2.1; nlinarith
        have h1 : |charRSeries 12 chi12Z .even0 2 u * (1 + charRSeries 12 chi12Z .even0 0 u)| ≤ 51 / 100 := by
          rw [abs_mul, abs_of_pos h1R_pos]; nlinarith [hbd.2.2.2.2]
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, sq_nonneg (charRSeries 12 chi12Z .even0 1 u)]
      rw [div_le_iff₀ (sq_pos_of_pos h1R_pos)]; nlinarith
    have hx_le : charXVar 12 u ≤ Real.exp (2 * u) := by unfold charXVar; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
    have hx_nn : 0 ≤ charXVar 12 u := by unfold charXVar; positivity
    have he1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    rw [hL2_eq, abs_le]; constructor <;> linarith [(abs_le.mp hfrac).1, (abs_le.mp hfrac).2]
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu =>
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hdom_all : ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ m * Real.exp (A * u) * chi12Phi u ≤ C * Real.exp (-u) := fun m A => by
    obtain ⟨K, hK, hKbd⟩ := hT0_dom (A + 1)
    refine ⟨2 * (Nat.factorial m : ℝ) * K, by positivity, fun u hu => ?_⟩
    calc u ^ m * Real.exp (A * u) * chi12Phi u
        ≤ ((Nat.factorial m : ℝ) * Real.exp u) * Real.exp (A * u) * (2 * charT0 12 .even0 u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hpow_exp m hu) (Real.exp_pos _).le) (hΦ_le u hu) (hpos u hu).le (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * (charT0 12 .even0 u * Real.exp ((A + 1) * u)) := by
          have he : Real.exp u * Real.exp (A * u) = Real.exp ((A + 1) * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination 2 * (Nat.factorial m : ℝ) * charT0 12 .even0 u * he
      _ ≤ 2 * (Nat.factorial m : ℝ) * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hKbd u hu) (by positivity)
      _ = 2 * (Nat.factorial m : ℝ) * K * Real.exp (-u) := by ring
  have hint_pow : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := hdom_all m 0
    refine (hint_e.const_mul C).mono'
      (((continuous_pow m).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 m) (hpos u hu0).le)]
    simpa using hC u hu0
  have hint_pow_L1 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := hdom_all m 2
    refine (hint_e.const_mul (4 * C)).mono'
      ((((continuous_pow m).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    calc u ^ m * |L1 u| * chi12Phi u
        ≤ u ^ m * (4 * Real.exp (2 * u)) * chi12Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1_le u hu0) (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 4 * (u ^ m * Real.exp (2 * u) * chi12Phi u) := by ring
      _ ≤ 4 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 4 * C * Real.exp (-u) := by ring
  have hint_pow_L1sq : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u ^ 2 * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := hdom_all m 4
    refine (hint_e.const_mul (16 * C)).mono'
      ((((continuous_pow m).continuousOn.mul ((hL1_cont.mono Set.Ioi_subset_Ici_self).pow 2)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_nonneg (sq_nonneg _), abs_of_pos (hpos u hu0)]
    have hsq : L1 u ^ 2 ≤ 16 * Real.exp (4 * u) := by
      have h1 : L1 u ^ 2 ≤ (4 * Real.exp (2 * u)) ^ 2 := by
        rw [← sq_abs (L1 u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hL1_le u hu0) 2
      have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
    calc u ^ m * L1 u ^ 2 * chi12Phi u
        ≤ u ^ m * (16 * Real.exp (4 * u)) * chi12Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 16 * (u ^ m * Real.exp (4 * u) * chi12Phi u) := by ring
      _ ≤ 16 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 16 * C * Real.exp (-u) := by ring
  have hint_pow_L2 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L2 u * chi12Phi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := hdom_all m 2
    refine (hint_e.const_mul (6 * C)).mono'
      ((((continuous_pow m).continuousOn.mul (hL2_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    calc u ^ m * |L2 u| * chi12Phi u
        ≤ u ^ m * (6 * Real.exp (2 * u)) * chi12Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL2_le u hu0) (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 6 * (u ^ m * Real.exp (2 * u) * chi12Phi u) := by ring
      _ ≤ 6 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 6 * C * Real.exp (-u) := by ring
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k => by
    have hcont12 : ContinuousOn (fun u : ℝ => u ^ (2 * k) * chi12Phi u) (Set.Icc (1 : ℝ) 2) :=
      (continuous_pow (2 * k)).continuousOn.mul (hΦ_cont.mono fun u hu => Set.mem_Ici.mpr (by linarith [hu.1]))
    obtain ⟨um, hum, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont12
    have hmin_pos : 0 < um ^ (2 * k) * chi12Phi um :=
      mul_pos (pow_pos (by linarith [hum.1]) _) (hpos um (by linarith [hum.1]))
    have hIoc : um ^ (2 * k) * chi12Phi um ≤ ∫ u in Set.Ioc (1 : ℝ) 2, u ^ (2 * k) * chi12Phi u := by
      have hconst : (∫ _ in Set.Ioc (1 : ℝ) 2, um ^ (2 * k) * chi12Phi um) = um ^ (2 * k) * chi12Phi um := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hint_pow (2 * k)).mono_set fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])) measurableSet_Ioc
        fun u hu => hmin ⟨hu.1.le, hu.2⟩
    have hIoi : (∫ u in Set.Ioc (1 : ℝ) 2, u ^ (2 * k) * chi12Phi u) ≤ M k :=
      setIntegral_mono_set (hint_pow (2 * k))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u (Set.mem_Ioi.mp hu).le).le)
        (Eventually.of_forall fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1]))
    linarith
  have hibp_pow : ∀ m : ℕ, (∫ u in Set.Ioi (0 : ℝ),
      (((m + 1 : ℕ) : ℝ) * u ^ m + u ^ (m + 1) * L1 u) * chi12Phi u) = 0 := fun m => by
    refine integral_Ioi_eq_zero_of_hasDerivAt (F := fun u => u ^ (m + 1) * chi12Phi u) (fun u hu => ?_) ?_ ?_ ?_
    · refine ((hasDerivAt_pow (m + 1) u).mul (hΦ_d u (Set.mem_Ioi.mp hu).le)).congr_deriv ?_; push_cast; ring
    · exact IntegrableOn.congr_fun (((hint_pow m).const_mul ((m + 1 : ℕ) : ℝ)).add (hint_pow_L1 (m + 1)))
        (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    · have hc0 : ContinuousAt (fun u : ℝ => u ^ (m + 1) * chi12Phi u) 0 :=
        ((continuous_pow (m + 1)).continuousAt).mul (hchain_all.1 0 (by norm_num)).2.1.continuousAt
      have hval0 : (0 : ℝ) ^ (m + 1) * chi12Phi 0 = 0 := by simp
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
    · obtain ⟨C, _, hC⟩ := hdom_all (m + 1) 0
      exact squeeze_zero'
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hpos u hu).le)
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by simpa using hC u hu)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  let T : ℝ → ℝ := fun u => ((2 * n + 1 : ℕ) : ℝ) + u * L1 u
  have hT_int : IntegrableOn (fun u => T u * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pow (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add (hint_pow_L1 (2 * n + 1)))
      (fun u _ => by simp only [Pi.add_apply, T]; rw [pow_succ]; ring) measurableSet_Ioi
  have hu2T_int : IntegrableOn (fun u => u ^ 2 * T u * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pow (2 * n + 2)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add (hint_pow_L1 (2 * n + 3)))
      (fun u _ => by
        simp only [Pi.add_apply, T]
        have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
        have hp3 : u ^ (2 * n + 3) = u ^ 3 * u ^ (2 * n) := by rw [pow_add]; ring
        rw [hp2, hp3]; ring) measurableSet_Ioi
  have hT2_int : IntegrableOn (fun u => T u ^ 2 * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((hint_pow (2 * n)).const_mul (((2 * n + 1 : ℕ) : ℝ) ^ 2)).add
        ((hint_pow_L1 (2 * n + 1)).const_mul (2 * ((2 * n + 1 : ℕ) : ℝ)))).add
        (hint_pow_L1sq (2 * n + 2)))
      (fun u _ => by
        simp only [Pi.add_apply, T]
        have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_succ]; ring
        have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
        rw [hp1, hp2]; ring) measurableSet_Ioi
  have h_ibp0 : (∫ u in Set.Ioi (0 : ℝ), T u * (u ^ (2 * n) * chi12Phi u)) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans (hibp_pow (2 * n))
    dsimp only [T]; rw [pow_succ]; ring
  have h_ibp2 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * T u * (u ^ (2 * n) * chi12Phi u)) = -2 * M (n + 1) := by
    have h0 := hibp_pow (2 * n + 2)
    have hrew : Set.EqOn (fun u => (((2 * n + 2 + 1 : ℕ) : ℝ) * u ^ (2 * n + 2) + u ^ (2 * n + 2 + 1) * L1 u) * chi12Phi u)
        (fun u => 2 * (u ^ (2 * (n + 1)) * chi12Phi u) + u ^ 2 * T u * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) := fun u _ => by
      dsimp only [T]
      have hp2 : u ^ (2 * (n + 1)) = u ^ (2 * n + 2) := by rw [mul_add]
      have hp2' : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      have hp3 : u ^ (2 * n + 2 + 1) = u ^ 3 * u ^ (2 * n) := by rw [pow_add, pow_add]; ring
      rw [hp2, hp2', hp3]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_add ((hint_pow (2 * (n + 1))).const_mul 2) hu2T_int,
      integral_const_mul] at h0
    dsimp only [M]; linarith
  have hL2_neg_int : IntegrableOn (fun u => (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_pow_L2 (2 * n + 2)).neg) (fun u _ => by
      simp only [Pi.neg_apply]
      have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp2]; ring) measurableSet_Ioi
  have h_ibpT : (∫ u in Set.Ioi (0 : ℝ), T u ^ 2 * (u ^ (2 * n) * chi12Phi u)) =
      ((2 * n + 1 : ℕ) : ℝ) * M n + ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u) := by
    let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * T u * chi12Phi u
    let F' : ℝ → ℝ := fun u => (T u ^ 2 + T u - ((2 * n + 1 : ℕ) : ℝ) + u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)
    have hF_int : IntegrableOn F' (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        (((hT2_int.add hT_int).sub ((hint_pow (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ))).sub hL2_neg_int)
        (fun u _ => by simp only [Pi.add_apply, Pi.sub_apply, F']; ring) measurableSet_Ioi
    have hF0 : (∫ u in Set.Ioi (0 : ℝ), F' u) = 0 := by
      refine integral_Ioi_eq_zero_of_hasDerivAt (F := F) (fun u hu => ?_) hF_int ?_ ?_
      · have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        have hTd : HasDerivAt T (L1 u + u * L2 u) u := by
          have ha : HasDerivAt T (1 * L1 u + u * L2 u) u :=
            ((hasDerivAt_id u).mul (hL1_d u hu0)).const_add ((2 * n + 1 : ℕ) : ℝ)
          exact ha.congr_deriv (by ring)
        refine (((hasDerivAt_pow (2 * n + 1) u).mul hTd).mul (hΦ_d u hu0)).congr_deriv ?_
        dsimp only [F', T]; simp only [Pi.mul_apply]; rw [pow_succ u (2 * n)]; push_cast; ring
      · have hc0 : ContinuousAt F 0 :=
          (((continuous_pow (2 * n + 1)).continuousAt).mul
            (continuousAt_const.add (continuousAt_id.mul (hL1_d 0 le_rfl).continuousAt))).mul
            (hchain_all.1 0 (by norm_num)).2.1.continuousAt
        have hval0 : F 0 = 0 := by dsimp only [F]; simp
        exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
      · obtain ⟨C1, _, hC1⟩ := hdom_all (2 * n + 1) 0
        obtain ⟨C2, _, hC2⟩ := hdom_all (2 * n + 2) 2
        let Ctot : ℝ := ((2 * n + 1 : ℕ) : ℝ) * C1 + 4 * C2
        have hF_bd : ∀ u : ℝ, 0 ≤ u → |F u| ≤ Ctot * Real.exp (-u) := fun u hu => by
          dsimp only [F, T]
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu _), abs_of_pos (hpos u hu)]
          have hT_bd : |((2 * n + 1 : ℕ) : ℝ) + u * L1 u| ≤ ((2 * n + 1 : ℕ) : ℝ) + 4 * u * Real.exp (2 * u) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg hu]
            nlinarith [hL1_le u hu]
          calc u ^ (2 * n + 1) * |((2 * n + 1 : ℕ) : ℝ) + u * L1 u| * chi12Phi u
              ≤ u ^ (2 * n + 1) * (((2 * n + 1 : ℕ) : ℝ) + 4 * u * Real.exp (2 * u)) * chi12Phi u :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_bd (pow_nonneg hu _)) (hpos u hu).le
            _ = ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n + 1) * Real.exp (0 * u) * chi12Phi u) +
                  4 * (u ^ (2 * n + 2) * Real.exp (2 * u) * chi12Phi u) := by
                rw [zero_mul, Real.exp_zero, mul_one, pow_succ u (2 * n + 1)]; ring
            _ ≤ ((2 * n + 1 : ℕ) : ℝ) * (C1 * Real.exp (-u)) + 4 * (C2 * Real.exp (-u)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hC1 u hu) (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left (hC2 u hu) (by norm_num))
            _ = Ctot * Real.exp (-u) := by dsimp only [Ctot]; ring
        have hnorm : Tendsto (fun u => |F u|) atTop (𝓝 0) :=
          squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u _ => abs_nonneg _)
            ((eventually_ge_atTop (0 : ℝ)).mono hF_bd)
            (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul Ctot)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), F' u) =
        (∫ u in Set.Ioi (0 : ℝ), T u ^ 2 * (u ^ (2 * n) * chi12Phi u)) +
        (∫ u in Set.Ioi (0 : ℝ), T u * (u ^ (2 * n) * chi12Phi u)) -
        ((2 * n + 1 : ℕ) : ℝ) * M n -
        (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) := by
      have h12 : IntegrableOn (fun u => T u ^ 2 * (u ^ (2 * n) * chi12Phi u) +
          T u * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) := hT2_int.add hT_int
      have h123 : IntegrableOn (fun u => (T u ^ 2 * (u ^ (2 * n) * chi12Phi u) +
          T u * (u ^ (2 * n) * chi12Phi u)) - ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
        h12.sub ((hint_pow (2 * n)).const_mul _)
      have hcongr : Set.EqOn F' (fun u => ((T u ^ 2 * (u ^ (2 * n) * chi12Phi u) +
          T u * (u ^ (2 * n) * chi12Phi u)) - ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * chi12Phi u)) -
          (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) := fun u _ => by dsimp only [F']; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_sub h123 hL2_neg_int, integral_sub h12 ((hint_pow (2 * n)).const_mul _),
        integral_add hT2_int hT_int, integral_const_mul]
    rw [hsplit, h_ibp0] at hF0; linarith
  have hI_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hlo := (chi12_logDeriv2_sandwich hu0).1
      have hpe : 0 ≤ (Real.pi / 3) * Real.exp (2 * u) := by positivity
      have hL2_np : 0 ≤ -u ^ 2 * L2 u := by nlinarith [sq_nonneg u]
      exact mul_nonneg hL2_np (mul_nonneg (pow_nonneg hu0 _) (hpos u hu0).le)
  have hDen_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) +
      (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) / M n := by
    have h1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) / M n :=
      div_nonneg hI_nn (hM_pos n).le
    linarith
  have hCR_raw := moment_cramerRao_lower_bound (Φ := chi12Phi) (L1 := L1) (L2 := L2) (n := n)
    (fun u hu => hpos u (Set.mem_Ioi.mp hu).le)
    (hint_pow (2 * n)) (hint_pow (2 * (n + 1))) (hint_pow (2 * (n + 2)))
    hT_int hT2_int hu2T_int h_ibp0 h_ibp2 h_ibpT (hM_pos n) (hM_pos (n + 1)) hDen_pos
  dsimp only at hCR_raw
  have hneg_L1 : IntegrableOn (fun u => (-u ^ 2 * L1 u) * (u ^ (2 * n) * chi12Phi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_pow_L1 (2 * n + 2)).neg) (fun u _ => by
      simp only [Pi.neg_apply]
      have hp : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp]; ring) measurableSet_Ioi
  have hIBP_odd : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L1 u) * (u ^ (2 * n) * chi12Phi u)) =
      ((2 * n + 2 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * chi12Phi u := by
    have h0 := hibp_pow (2 * n + 1)
    have hrew : Set.EqOn (fun u => (((2 * n + 1 + 1 : ℕ) : ℝ) * u ^ (2 * n + 1) + u ^ (2 * n + 1 + 1) * L1 u) * chi12Phi u)
        (fun u => ((2 * n + 2 : ℕ) : ℝ) * (u ^ (2 * n + 1) * chi12Phi u) - (-u ^ 2 * L1 u) * (u ^ (2 * n) * chi12Phi u))
        (Set.Ioi 0) := fun u _ => by
      dsimp only
      have hp : u ^ (2 * n + 1 + 1) = u ^ 2 * u ^ (2 * n) := by rw [show 2 * n + 1 + 1 = 2 + 2 * n by ring, pow_add]
      rw [hp]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub ((hint_pow (2 * n + 1)).const_mul _) hneg_L1, integral_const_mul] at h0
    linarith
  have hCS_odd : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * chi12Phi u) ≤ M n * Real.sqrt (M (n + 1) / M n) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * M n - 2 * t * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * chi12Phi u) + M (n + 1) := fun t => by
      have hsub_t : IntegrableOn (fun u => t ^ 2 * (u ^ (2 * n) * chi12Phi u) -
          (2 * t) * (u ^ (2 * n + 1) * chi12Phi u)) (Set.Ioi 0) :=
        ((hint_pow (2 * n)).const_mul (t ^ 2)).sub ((hint_pow (2 * n + 1)).const_mul (2 * t))
      have hcomb : t ^ 2 * M n - 2 * t * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * chi12Phi u) + M (n + 1) =
          ∫ u in Set.Ioi (0 : ℝ), (t - u) ^ 2 * (u ^ (2 * n) * chi12Phi u) := by
        dsimp only [M]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hint_pow (2 * n)).const_mul (t ^ 2)) ((hint_pow (2 * n + 1)).const_mul (2 * t)),
          ← integral_add hsub_t (hint_pow (2 * (n + 1)))]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_succ]; ring
        have hp2 : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
        rw [hp1, hp2]; ring
      rw [hcomb]
      exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u (Set.mem_Ioi.mp hu).le).le)
    set t0 := Real.sqrt (M (n + 1) / M n)
    have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr (div_pos (hM_pos (n + 1)) (hM_pos n))
    have ht0_sq : t0 ^ 2 = M (n + 1) / M n := Real.sq_sqrt (div_nonneg (hM_pos (n + 1)).le (hM_pos n).le)
    have hq0 := hquad t0
    have hmul : t0 ^ 2 * M n = M (n + 1) := by rw [ht0_sq, div_mul_cancel₀ _ (hM_pos n).ne']
    nlinarith [ht0_pos, hq0, hmul]
  have hI_ub : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) / M n ≤
      ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) + 2 * (M (n + 1) / M n) := by
    have hle_int : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) ≤
        ∫ u in Set.Ioi (0 : ℝ), (2 * ((-u ^ 2 * L1 u) * (u ^ (2 * n) * chi12Phi u)) +
          2 * (u ^ (2 * (n + 1)) * chi12Phi u)) := by
      refine setIntegral_mono_on hL2_neg_int ((hneg_L1.const_mul 2).add ((hint_pow (2 * (n + 1))).const_mul 2))
        measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hup := (chi12_logDeriv2_sandwich hu0).2.1
      have hp2 : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
      rw [hp2]
      have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (sq_nonneg u))
        (mul_nonneg (pow_nonneg hu0 (2 * n)) (hpos u hu0).le)
      linarith
    rw [integral_add (hneg_L1.const_mul 2) ((hint_pow (2 * (n + 1))).const_mul 2),
      integral_const_mul, integral_const_mul, hIBP_odd] at hle_int
    rw [div_le_iff₀ (hM_pos n)]
    have h4n : ((4 * n + 4 : ℕ) : ℝ) = 2 * ((2 * n + 2 : ℕ) : ℝ) := by push_cast; ring
    have hM1_cancel : M (n + 1) / M n * M n = M (n + 1) := div_mul_cancel₀ _ (hM_pos n).ne'
    have h2 : 2 * (((2 * n + 2 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * chi12Phi u) ≤
        2 * (((2 * n + 2 : ℕ) : ℝ) * (M n * Real.sqrt (M (n + 1) / M n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS_odd (Nat.cast_nonneg _)) (by norm_num)
    have hR : (((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) + 2 * (M (n + 1) / M n)) * M n =
        2 * (((2 * n + 2 : ℕ) : ℝ) * (M n * Real.sqrt (M (n + 1) / M n))) + 2 * M (n + 1) := by
      rw [h4n]; linear_combination 2 * hM1_cancel
    rw [hR]; change (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * chi12Phi u)) ≤ _
    exact hle_int.trans (by dsimp only [M]; linarith)
  have hCR_final : 4 / (((2 * n + 1 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) +
      2 * (M (n + 1) / M n)) ≤ M n * M (n + 2) / M (n + 1) ^ 2 - 1 :=
    (div_le_div_of_nonneg_left (by norm_num) hDen_pos (by linarith)).trans hCR_raw
  refine ⟨hM_pos n, div_pos (hM_pos (n + 1)) (hM_pos n), hCR_final, fun hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set y := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos (hM_pos (n + 1)) (hM_pos n)
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi12Phi u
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
  have hψ''_ge : ∀ u ∈ Set.Ioi (0 : ℝ), 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) ≤ ψ'' u := fun u hu => by
    dsimp only [ψ'']; linarith [(chi12_logDeriv2_sandwich (Set.mem_Ioi.mp hu).le).1]
  have hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have := hψ''_ge u hu
    have h1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    have h2 : 0 < (Real.pi / 3) * Real.exp (2 * u) := mul_pos (by positivity) (Real.exp_pos _)
    linarith
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  have h4u2_le : ∀ u ∈ Set.Ioi (0 : ℝ),
      4 * u ^ 2 / ψ'' u ≤ 4 * chi12BLFunction (2 * (n : ℝ)) (u ^ 2) := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hlow := hψ''_ge u hu
    have hlow_eq : 2 * (n : ℝ) / u ^ 2 + (Real.pi / 3) * Real.exp (2 * u) =
        (2 * (n : ℝ) + (Real.pi / 3) * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by field_simp [hu_pos.ne']
    have hlow_pos : 0 < (2 * (n : ℝ) + (Real.pi / 3) * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by positivity
    unfold chi12BLFunction; rw [Real.sqrt_sq hu_pos.le]
    calc 4 * u ^ 2 / ψ'' u
        ≤ 4 * u ^ 2 / ((2 * (n : ℝ) + (Real.pi / 3) * u ^ 2 * Real.exp (2 * u)) / u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hlow_pos (hlow_eq ▸ hlow)
      _ = 4 * ((u ^ 2) ^ 2 / (2 * (n : ℝ) + (Real.pi / 3) * u ^ 2 * Real.exp (2 * u))) := by field_simp [hu_pos.ne']
  have hg_int : IntegrableOn (fun u => chi12BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) := by
    have hcont_g : ContinuousOn (fun u => chi12BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) :=
      ((continuousOn_of_forall_continuousAt fun u hu =>
        ContinuousAt.comp (g := chi12BLFunction (2 * (n : ℝ))) (f := fun t : ℝ => t ^ 2)
          (chi12BLFunction_deriv2_le h2n_pos (sq_pos_of_pos (Set.mem_Ioi.mp hu))).1.continuousAt
          ((continuous_pow 2).continuousAt)).mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine ((hint_pow (2 * (n + 2))).const_mul (1 / (2 * (n : ℝ)))).mono'
      (hcont_g.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hg_nn : 0 ≤ chi12BLFunction (2 * (n : ℝ)) (u ^ 2) := by unfold chi12BLFunction; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn (hp_pos u hu).le)]
    have hg_le : chi12BLFunction (2 * (n : ℝ)) (u ^ 2) ≤ (u ^ 2) ^ 2 / (2 * (n : ℝ)) := by
      unfold chi12BLFunction
      exact div_le_div_of_nonneg_left (by positivity) h2n_pos (by linarith [show 0 ≤ (Real.pi / 3) * u ^ 2 * Real.exp (2 * Real.sqrt (u ^ 2)) by positivity])
    have hp4 : u ^ (2 * (n + 2)) = (u ^ 2) ^ 2 * u ^ (2 * n) := by
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    dsimp only [p]; rw [hp4]
    calc chi12BLFunction (2 * (n : ℝ)) (u ^ 2) * (u ^ (2 * n) * chi12Phi u)
        ≤ ((u ^ 2) ^ 2 / (2 * (n : ℝ))) * (u ^ (2 * n) * chi12Phi u) :=
          mul_le_mul_of_nonneg_right hg_le (hp_pos u hu).le
      _ = 1 / (2 * (n : ℝ)) * ((u ^ 2) ^ 2 * u ^ (2 * n) * chi12Phi u) := by ring
  have hbl_int : IntegrableOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) := by
    have hcont_bl : ContinuousOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) :=
      (((continuousOn_const.mul (continuous_pow 2).continuousOn).div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine (hg_int.const_mul 4).mono' (hcont_bl.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (hψ''_pos u hu).le) (hp_pos u hu).le)]
    calc (4 * u ^ 2 / ψ'' u) * p u ≤ (4 * chi12BLFunction (2 * (n : ℝ)) (u ^ 2)) * p u :=
          mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le
      _ = 4 * (chi12BLFunction (2 * (n : ℝ)) (u ^ 2) * p u) := by ring
  have hu2p_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 1))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hu4p_int : IntegrableOn (fun u => u ^ 4 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow (2 * (n + 2))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hBL_Ioi := Ioi_brascampLieb_uSq hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_pos hψ''_cont
    hp_int hu2p_int hu4p_int hbl_int (hM_pos n)
  dsimp only at hBL_Ioi
  have hy_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = y * M n := by
    have h1 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [h1]; dsimp only [y]; exact (div_mul_cancel₀ _ (hM_pos n).ne').symm
  have hy_div : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / ∫ u in Set.Ioi (0 : ℝ), p u = y := by
    change (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / M n = y
    rw [hy_eq, mul_div_cancel_right₀ _ (hM_pos n).ne']
  rw [hy_div] at hBL_Ioi
  have hBL_g : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) ≤
      4 * ∫ u in Set.Ioi (0 : ℝ), chi12BLFunction (2 * (n : ℝ)) (u ^ 2) * p u := by
    refine hBL_Ioi.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on hbl_int (hg_int.const_mul 4) measurableSet_Ioi fun u hu => by
      have := mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le; linarith
  have hsub_var : IntegrableOn (fun u => u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) (Set.Ioi 0) :=
    hu4p_int.sub (hu2p_int.const_mul (2 * y))
  have hvar_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hsub_var.add (hp_int.const_mul (y ^ 2)))
      (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hboot := brascampLieb_quadratic_bootstrap (w := p) (g := chi12BLFunction (2 * (n : ℝ)))
    (y0 := y) (s := chi12BLFunctionDeriv (2 * (n : ℝ)) y)
    (lam := 1 / (2 * (n : ℝ)) + 1 / (4 * Real.sqrt (2 * (n : ℝ))))
    (fun u hu => (hp_pos u hu).le) hy_eq hp_int hu2p_int hvar_int hg_int hBL_g
    (fun t ht => chi12BLFunction_quad_upper h2n_pos hy_pos ht)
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
    dsimp only [y]; field_simp [(hM_pos n).ne']; ring
  rw [hvar_eq] at hboot
  have hlam : 1 - 4 * (1 / (2 * (n : ℝ)) + 1 / (4 * Real.sqrt (2 * (n : ℝ)))) =
      1 - (2 / (n : ℝ) + 1 / Real.sqrt (2 * (n : ℝ))) := by ring
  rw [hlam] at hboot
  have hMy2_pos : 0 < M n * y ^ 2 := mul_pos (hM_pos n) (sq_pos_of_pos hy_pos)
  have hdiv_le := div_le_div_of_nonneg_right hboot hMy2_pos.le
  have hLHS : (1 - (2 / (n : ℝ) + 1 / Real.sqrt (2 * (n : ℝ)))) * (M (n + 2) - M (n + 1) ^ 2 / M n) /
      (M n * y ^ 2) =
      (1 - (2 / (n : ℝ) + 1 / Real.sqrt (2 * (n : ℝ)))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    dsimp only [y]; field_simp [(hM_pos n).ne', (hM_pos (n + 1)).ne']
  have hRHS : 4 * chi12BLFunction (2 * (n : ℝ)) y * (∫ u in Set.Ioi (0 : ℝ), p u) / (M n * y ^ 2) =
      4 / (2 * (n : ℝ) + (Real.pi / 3) * y * Real.exp (2 * Real.sqrt y)) := by
    change 4 * chi12BLFunction (2 * (n : ℝ)) y * M n / (M n * y ^ 2) = _
    unfold chi12BLFunction
    have hden_pos : 0 < 2 * (n : ℝ) + (Real.pi / 3) * y * Real.exp (2 * Real.sqrt y) := by positivity
    field_simp [(hM_pos n).ne', hy_pos.ne', hden_pos.ne']
  rw [hLHS, hRHS] at hdiv_le
  exact hdiv_le

end

#print axioms chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12CramerRaoBrascampLiebSandwich
