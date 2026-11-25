module

public import RiemannHypothesis.Research.XiLogDerivAndBLEnvelope

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich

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

@[expose] public section

-- ============================================================================
-- EXPONENTIAL DOMINATION & ALL-`n` CRAMÉR–RAO / BRASCAMP–LIEB SANDWICH (`ξ(s)`)
-- ============================================================================

private theorem double_exp_dom_exp_xi {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      Real.exp (B * u - α * Real.exp (2 * u)) ≤ K * Real.exp (-u) := by
  refine ⟨Real.exp ((|B| + 1) ^ 2 / (8 * α)), (Real.exp_pos _).le, fun u hu => ?_⟩
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hs := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * u) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs
  have hsq : 0 ≤ 2 * α * (u - (|B| + 1) / (4 * α)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hquad : (|B| + 1) * u - 2 * α * u ^ 2 = (|B| + 1) ^ 2 / (8 * α) - 2 * α * (u - (|B| + 1) / (4 * α)) ^ 2 := by
    field_simp [hα.ne']; ring
  have hBu : B * u ≤ |B| * u := mul_le_mul_of_nonneg_right (le_abs_self B) hu
  nlinarith

/-- Universal exponential domination `u^m * exp(A * u) * polyaKernelPhi u ≤ C * exp(-u)` on `[0, ∞)`. -/
theorem xi_pow_exp_dom_all (m : ℕ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ m * Real.exp (A * u) * polyaKernelPhi u ≤ C * Real.exp (-u) := by
  obtain ⟨K, hK, hKbd⟩ := double_exp_dom_exp_xi Real.pi_pos (A + 11 / 2)
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  refine ⟨1024 * (Nat.factorial m : ℝ) * K, by positivity, fun u hu => ?_⟩
  have hpow : u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hphi_le : polyaKernelPhi u ≤ 1024 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by
    have ⟨_, _, hphi_eq⟩ := polyaKernelPhi_eq_term0_mul_one_add_R (by linarith : -(1 / 10 : ℝ) < u)
    have hR0 := (xi_rSeries_weighted_bounds hu).2.1
    have hT0_le : polyaTerm 0 u ≤ 512 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by
      unfold polyaTerm; simp only [Nat.zero_add, Nat.cast_one, one_pow, mul_one]
      set x := Real.pi * Real.exp (2 * u)
      have hx0 : 0 ≤ x := by dsimp only [x]; positivity
      have hquad : 4 * x ^ 2 - 6 * x ≤ 4 * x ^ 2 := by linarith
      have hx2 : x ^ 2 ≤ 16 * Real.exp (4 * u) := by
        dsimp only [x]; rw [mul_pow, show Real.exp (2 * u) ^ 2 = Real.exp (4 * u) by rw [sq, ← Real.exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right hpi2 (Real.exp_pos _).le
      have he_comb : Real.exp (u / 2) * Real.exp (4 * u) * Real.exp (-x) =
          Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [x]; ring
      calc 2 * Real.exp (u / 2) * (4 * x ^ 2 - 6 * x) * Real.exp (-x)
          ≤ 2 * Real.exp (u / 2) * (4 * (16 * Real.exp (4 * u))) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hquad.trans (mul_le_mul_of_nonneg_left hx2 (by norm_num))) (by positivity)) (Real.exp_pos _).le
        _ = 128 * (Real.exp (u / 2) * Real.exp (4 * u) * Real.exp (-x)) := by ring
        _ ≤ 512 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) := by rw [he_comb]; linarith [Real.exp_pos ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u))]
    have hT0_nn : 0 ≤ polyaTerm 0 u := (polyaKernelPhi_eq_term0_mul_one_add_R (by linarith : -(1 / 10 : ℝ) < u)).1.le
    rw [hphi_eq]; nlinarith
  have hphi_nn : 0 ≤ polyaKernelPhi u := (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le
  calc u ^ m * Real.exp (A * u) * polyaKernelPhi u
      ≤ ((Nat.factorial m : ℝ) * Real.exp u) * Real.exp (A * u) *
          (1024 * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hphi_le hphi_nn (by positivity)
    _ = 1024 * (Nat.factorial m : ℝ) * Real.exp ((A + 11 / 2) * u - Real.pi * Real.exp (2 * u)) := by
        have he : Real.exp u * Real.exp (A * u) * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)) =
            Real.exp ((A + 11 / 2) * u - Real.pi * Real.exp (2 * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination 1024 * (Nat.factorial m : ℝ) * he
    _ ≤ 1024 * (Nat.factorial m : ℝ) * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hKbd u hu) (by positivity)
    _ = 1024 * (Nat.factorial m : ℝ) * K * Real.exp (-u) := by ring

/-- **`GRH15.1` (Unconditional All-`n` Cramér–Rao Lower & Sharpened Brascamp–Lieb Upper
    Turán-Variance Sandwich for Riemann `ξ(s)`):**
    With `M_k = xiPolyaMoments k = ∫_0^∞ u^{2k} Φ_ξ(u) du` and `y_n = M_{n+1} / M_n > 0`:
    1. For ALL `n : ℕ` (weighted Cramér–Rao lower bound):
       `4 / ((2n + 2) + (4n + 4) √y_n + 9 y_n) ≤ M_n M_{n+2} / M_{n+1}^2 - 1`;
    2. For ALL `n ≥ 1` (sharpened quadratic-corrected Brascamp–Lieb upper bound):
       `(1 - (2/n + 1/(6 √(2n)))) * (M_n M_{n+2} / M_{n+1}^2 - 1) ≤ 4 / (2n + 4 π y_n e^{2√y_n})`. -/
theorem xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (n : ℕ) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y := M (n + 1) / M n
    0 < M n ∧ 0 < y ∧
    4 / (((2 * n + 2 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt y + 9 * y) ≤
      M n * M (n + 2) / M (n + 1) ^ 2 - 1 ∧
    (1 ≤ n →
      (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) *
        (M n * M (n + 2) / M (n + 1) ^ 2 - 1) ≤
        4 / (2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y))) := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := xiPolyaMoments
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < polyaKernelPhi u := fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
  have hΦ_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt polyaKernelPhi (L1 u * polyaKernelPhi u) u := fun u hu => by
    have hd := polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u
    have hp : polyaKernelPhi u ≠ 0 := (hpos u hu).ne'
    have hL1 : L1 u = polyaKernelPhiDeriv u / polyaKernelPhi u := (hd.log hp).deriv
    exact hd.congr_deriv (by rw [hL1, div_mul_cancel₀ _ hp])
  have hL1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt L1 (L2 u) u := fun u hu =>
    (hasDerivAt_log_polyaKernelPhi_chain (by linarith)).1
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (hasDerivAt_log_polyaKernelPhi_chain (by linarith [Set.mem_Ici.mp hu])).2.1.continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hΦ_cont : ContinuousOn polyaKernelPhi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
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
    have hL1a := (xi_logDeriv2_sandwich hu0).2.2.2.2.1
    calc u ^ m * |L1 u| * polyaKernelPhi u
        ≤ u ^ m * (8 * Real.exp (2 * u)) * polyaKernelPhi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1a (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 8 * (u ^ m * Real.exp (2 * u) * polyaKernelPhi u) := by ring
      _ ≤ 8 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 8 * C * Real.exp (-u) := by ring
  have hint_pow_L1sq : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L1 u ^ 2 * polyaKernelPhi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := xi_pow_exp_dom_all m 4
    refine (hint_e.const_mul (64 * C)).mono'
      ((((continuous_pow m).continuousOn.mul ((hL1_cont.mono Set.Ioi_subset_Ici_self).pow 2)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_nonneg (sq_nonneg _), abs_of_pos (hpos u hu0)]
    have hsq : L1 u ^ 2 ≤ 64 * Real.exp (4 * u) := by
      have h1 : L1 u ^ 2 ≤ (8 * Real.exp (2 * u)) ^ 2 := by
        rw [← sq_abs (L1 u)]; exact pow_le_pow_left₀ (abs_nonneg _) (xi_logDeriv2_sandwich hu0).2.2.2.2.1 2
      have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
    calc u ^ m * L1 u ^ 2 * polyaKernelPhi u
        ≤ u ^ m * (64 * Real.exp (4 * u)) * polyaKernelPhi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 64 * (u ^ m * Real.exp (4 * u) * polyaKernelPhi u) := by ring
      _ ≤ 64 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 64 * C * Real.exp (-u) := by ring
  have hint_pow_L2 : ∀ m : ℕ, IntegrableOn (fun u : ℝ => u ^ m * L2 u * polyaKernelPhi u) (Set.Ioi 0) := fun m => by
    obtain ⟨C, _, hC⟩ := xi_pow_exp_dom_all m 2
    refine (hint_e.const_mul (35 * C)).mono'
      ((((continuous_pow m).continuousOn.mul (hL2_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 m), abs_of_pos (hpos u hu0)]
    have hL2a := (xi_logDeriv2_sandwich hu0).2.2.2.2.2
    calc u ^ m * |L2 u| * polyaKernelPhi u
        ≤ u ^ m * (35 * Real.exp (2 * u)) * polyaKernelPhi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2a (pow_nonneg hu0 m)) (hpos u hu0).le
      _ = 35 * (u ^ m * Real.exp (2 * u) * polyaKernelPhi u) := by ring
      _ ≤ 35 * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hC u hu0) (by norm_num)
      _ = 35 * C * Real.exp (-u) := by ring
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k => by
    have hg := (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic k).1
    unfold xiPolyaJensenGamma at hg
    have hfac : 0 < (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))
    exact (mul_pos_iff_of_pos_left hfac).mp hg
  have hibp_pow : ∀ m : ℕ, (∫ u in Set.Ioi (0 : ℝ),
      (((m + 1 : ℕ) : ℝ) * u ^ m + u ^ (m + 1) * L1 u) * polyaKernelPhi u) = 0 := fun m => by
    refine integral_Ioi_eq_zero_of_hasDerivAt (F := fun u => u ^ (m + 1) * polyaKernelPhi u) (fun u hu => ?_) ?_ ?_ ?_
    · refine ((hasDerivAt_pow (m + 1) u).mul (hΦ_d u (Set.mem_Ioi.mp hu).le)).congr_deriv ?_; push_cast; ring
    · exact IntegrableOn.congr_fun (((hint_pow m).const_mul ((m + 1 : ℕ) : ℝ)).add (hint_pow_L1 (m + 1)))
        (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    · have hc0 : ContinuousAt (fun u : ℝ => u ^ (m + 1) * polyaKernelPhi u) 0 :=
        ((continuous_pow (m + 1)).continuousAt).mul (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 0).continuousAt
      have hval0 : (0 : ℝ) ^ (m + 1) * polyaKernelPhi 0 = 0 := by simp
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
    · obtain ⟨C, _, hC⟩ := xi_pow_exp_dom_all (m + 1) 0
      exact squeeze_zero'
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hpos u hu).le)
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by simpa using hC u hu)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  let T : ℝ → ℝ := fun u => ((2 * n + 1 : ℕ) : ℝ) + u * L1 u
  have hT_int : IntegrableOn (fun u => T u * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pow (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add (hint_pow_L1 (2 * n + 1)))
      (fun u _ => by simp only [Pi.add_apply, T]; rw [pow_succ]; ring) measurableSet_Ioi
  have hu2T_int : IntegrableOn (fun u => u ^ 2 * T u * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (((hint_pow (2 * n + 2)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add (hint_pow_L1 (2 * n + 3)))
      (fun u _ => by
        simp only [Pi.add_apply, T]
        have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
        have hp3 : u ^ (2 * n + 3) = u ^ 3 * u ^ (2 * n) := by rw [pow_add]; ring
        rw [hp2, hp3]; ring) measurableSet_Ioi
  have hT2_int : IntegrableOn (fun u => T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((hint_pow (2 * n)).const_mul (((2 * n + 1 : ℕ) : ℝ) ^ 2)).add
        ((hint_pow_L1 (2 * n + 1)).const_mul (2 * ((2 * n + 1 : ℕ) : ℝ)))).add
        (hint_pow_L1sq (2 * n + 2)))
      (fun u _ => by
        simp only [Pi.add_apply, T]
        have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_succ]; ring
        have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
        rw [hp1, hp2]; ring) measurableSet_Ioi
  have h_ibp0 : (∫ u in Set.Ioi (0 : ℝ), T u * (u ^ (2 * n) * polyaKernelPhi u)) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans (hibp_pow (2 * n))
    dsimp only [T]; rw [pow_succ]; ring
  have h_ibp2 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * T u * (u ^ (2 * n) * polyaKernelPhi u)) = -2 * M (n + 1) := by
    have h0 := hibp_pow (2 * n + 2)
    have hrew : Set.EqOn (fun u => (((2 * n + 2 + 1 : ℕ) : ℝ) * u ^ (2 * n + 2) + u ^ (2 * n + 2 + 1) * L1 u) * polyaKernelPhi u)
        (fun u => 2 * (u ^ (2 * (n + 1)) * polyaKernelPhi u) + u ^ 2 * T u * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) := fun u _ => by
      dsimp only [T]
      have hp2 : u ^ (2 * (n + 1)) = u ^ (2 * n + 2) := by rw [mul_add]
      have hp2' : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      have hp3 : u ^ (2 * n + 2 + 1) = u ^ 3 * u ^ (2 * n) := by rw [pow_add, pow_add]; ring
      rw [hp2, hp2', hp3]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_add ((hint_pow (2 * (n + 1))).const_mul 2) hu2T_int,
      integral_const_mul] at h0
    dsimp only [M, xiPolyaMoments]; linarith
  have hL2_neg_int : IntegrableOn (fun u => (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_pow_L2 (2 * n + 2)).neg) (fun u _ => by
      simp only [Pi.neg_apply]
      have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp2]; ring) measurableSet_Ioi
  have h_ibpT : (∫ u in Set.Ioi (0 : ℝ), T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u)) =
      ((2 * n + 1 : ℕ) : ℝ) * M n + ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u) := by
    let F : ℝ → ℝ := fun u => u ^ (2 * n + 1) * T u * polyaKernelPhi u
    let F' : ℝ → ℝ := fun u => (T u ^ 2 + T u - ((2 * n + 1 : ℕ) : ℝ) + u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)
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
            (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 0).continuousAt
        have hval0 : F 0 = 0 := by dsimp only [F]; simp
        exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
      · obtain ⟨C1, _, hC1⟩ := xi_pow_exp_dom_all (2 * n + 1) 0
        obtain ⟨C2, _, hC2⟩ := xi_pow_exp_dom_all (2 * n + 2) 2
        let Ctot : ℝ := ((2 * n + 1 : ℕ) : ℝ) * C1 + 8 * C2
        have hF_bd : ∀ u : ℝ, 0 ≤ u → |F u| ≤ Ctot * Real.exp (-u) := fun u hu => by
          dsimp only [F, T]
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu _), abs_of_pos (hpos u hu)]
          have hT_bd : |((2 * n + 1 : ℕ) : ℝ) + u * L1 u| ≤ ((2 * n + 1 : ℕ) : ℝ) + 8 * u * Real.exp (2 * u) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg hu]
            nlinarith [(xi_logDeriv2_sandwich hu).2.2.2.2.1]
          calc u ^ (2 * n + 1) * |((2 * n + 1 : ℕ) : ℝ) + u * L1 u| * polyaKernelPhi u
              ≤ u ^ (2 * n + 1) * (((2 * n + 1 : ℕ) : ℝ) + 8 * u * Real.exp (2 * u)) * polyaKernelPhi u :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_bd (pow_nonneg hu _)) (hpos u hu).le
            _ = ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n + 1) * Real.exp (0 * u) * polyaKernelPhi u) +
                  8 * (u ^ (2 * n + 2) * Real.exp (2 * u) * polyaKernelPhi u) := by
                rw [zero_mul, Real.exp_zero, mul_one, pow_succ u (2 * n + 1)]; ring
            _ ≤ ((2 * n + 1 : ℕ) : ℝ) * (C1 * Real.exp (-u)) + 8 * (C2 * Real.exp (-u)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hC1 u hu) (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left (hC2 u hu) (by norm_num))
            _ = Ctot * Real.exp (-u) := by dsimp only [Ctot]; ring
        have hnorm : Tendsto (fun u => |F u|) atTop (𝓝 0) :=
          squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u _ => abs_nonneg _)
            ((eventually_ge_atTop (0 : ℝ)).mono hF_bd)
            (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul Ctot)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), F' u) =
        (∫ u in Set.Ioi (0 : ℝ), T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u)) +
        (∫ u in Set.Ioi (0 : ℝ), T u * (u ^ (2 * n) * polyaKernelPhi u)) -
        ((2 * n + 1 : ℕ) : ℝ) * M n -
        (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) := by
      have h12 : IntegrableOn (fun u => T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u) +
          T u * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) := hT2_int.add hT_int
      have h123 : IntegrableOn (fun u => (T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u) +
          T u * (u ^ (2 * n) * polyaKernelPhi u)) - ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
        h12.sub ((hint_pow (2 * n)).const_mul _)
      have hcongr : Set.EqOn F' (fun u => ((T u ^ 2 * (u ^ (2 * n) * polyaKernelPhi u) +
          T u * (u ^ (2 * n) * polyaKernelPhi u)) - ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * polyaKernelPhi u)) -
          (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) := fun u _ => by dsimp only [F']; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_sub h123 hL2_neg_int, integral_sub h12 ((hint_pow (2 * n)).const_mul _),
        integral_add hT2_int hT_int, integral_const_mul]; rfl
    rw [hsplit, h_ibp0] at hF0; linarith
  have hI_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hlo := (xi_logDeriv2_sandwich hu0).1
      have hpe : 0 ≤ 4 * Real.pi * Real.exp (2 * u) := by positivity
      have hL2_np : 0 ≤ -u ^ 2 * L2 u := by nlinarith [sq_nonneg u]
      exact mul_nonneg hL2_np (mul_nonneg (pow_nonneg hu0 _) (hpos u hu0).le)
  have hDen_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) +
      (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) / M n := by
    have h1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) / M n :=
      div_nonneg hI_nn (hM_pos n).le
    linarith
  have hCR_raw := moment_cramerRao_lower_bound (Φ := polyaKernelPhi) (L1 := L1) (L2 := L2) (n := n)
    (fun u hu => hpos u (Set.mem_Ioi.mp hu).le)
    (hint_pow (2 * n)) (hint_pow (2 * (n + 1))) (hint_pow (2 * (n + 2)))
    hT_int hT2_int hu2T_int h_ibp0 h_ibp2 h_ibpT (hM_pos n) (hM_pos (n + 1)) hDen_pos
  dsimp only at hCR_raw
  have hneg_L1 : IntegrableOn (fun u => (-u ^ 2 * L1 u) * (u ^ (2 * n) * polyaKernelPhi u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_pow_L1 (2 * n + 2)).neg) (fun u _ => by
      simp only [Pi.neg_apply]
      have hp : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp]; ring) measurableSet_Ioi
  have hIBP_odd : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L1 u) * (u ^ (2 * n) * polyaKernelPhi u)) =
      ((2 * n + 2 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * polyaKernelPhi u := by
    have h0 := hibp_pow (2 * n + 1)
    have hrew : Set.EqOn (fun u => (((2 * n + 1 + 1 : ℕ) : ℝ) * u ^ (2 * n + 1) + u ^ (2 * n + 1 + 1) * L1 u) * polyaKernelPhi u)
        (fun u => ((2 * n + 2 : ℕ) : ℝ) * (u ^ (2 * n + 1) * polyaKernelPhi u) - (-u ^ 2 * L1 u) * (u ^ (2 * n) * polyaKernelPhi u))
        (Set.Ioi 0) := fun u _ => by
      dsimp only
      have hp : u ^ (2 * n + 1 + 1) = u ^ 2 * u ^ (2 * n) := by rw [show 2 * n + 1 + 1 = 2 + 2 * n by ring, pow_add]
      rw [hp]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub ((hint_pow (2 * n + 1)).const_mul _) hneg_L1, integral_const_mul] at h0
    linarith
  have hCS_odd : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * polyaKernelPhi u) ≤ M n * Real.sqrt (M (n + 1) / M n) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * M n - 2 * t * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * polyaKernelPhi u) + M (n + 1) := fun t => by
      have hsub_t : IntegrableOn (fun u => t ^ 2 * (u ^ (2 * n) * polyaKernelPhi u) -
          (2 * t) * (u ^ (2 * n + 1) * polyaKernelPhi u)) (Set.Ioi 0) :=
        ((hint_pow (2 * n)).const_mul (t ^ 2)).sub ((hint_pow (2 * n + 1)).const_mul (2 * t))
      have hcomb : t ^ 2 * M n - 2 * t * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * polyaKernelPhi u) + M (n + 1) =
          ∫ u in Set.Ioi (0 : ℝ), (t - u) ^ 2 * (u ^ (2 * n) * polyaKernelPhi u) := by
        dsimp only [M, xiPolyaMoments]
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
  have hI_ub : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) / M n ≤
      1 + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) + 9 * (M (n + 1) / M n) := by
    have h12_int : IntegrableOn (fun u => 2 * ((-u ^ 2 * L1 u) * (u ^ (2 * n) * polyaKernelPhi u)) +
        9 * (u ^ (2 * (n + 1)) * polyaKernelPhi u)) (Set.Ioi 0) :=
      (hneg_L1.const_mul 2).add ((hint_pow (2 * (n + 1))).const_mul 9)
    have hle_int : (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) ≤
        ∫ u in Set.Ioi (0 : ℝ), ((2 * ((-u ^ 2 * L1 u) * (u ^ (2 * n) * polyaKernelPhi u)) +
          9 * (u ^ (2 * (n + 1)) * polyaKernelPhi u)) + u ^ (2 * n) * polyaKernelPhi u) := by
      refine setIntegral_mono_on hL2_neg_int (h12_int.add (hint_pow (2 * n)))
        measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hup := (xi_logDeriv2_sandwich hu0).2.2.1
      have hp2 : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
      rw [hp2]
      have hfac := mul_le_mul_of_nonneg_right hup (mul_nonneg (pow_nonneg hu0 (2 * n)) (hpos u hu0).le)
      linarith
    rw [integral_add h12_int (hint_pow (2 * n)),
      integral_add (hneg_L1.const_mul 2) ((hint_pow (2 * (n + 1))).const_mul 9),
      integral_const_mul, integral_const_mul, hIBP_odd] at hle_int
    rw [div_le_iff₀ (hM_pos n)]
    have h4n : ((4 * n + 4 : ℕ) : ℝ) = 2 * ((2 * n + 2 : ℕ) : ℝ) := by push_cast; ring
    have hM1_cancel : M (n + 1) / M n * M n = M (n + 1) := div_mul_cancel₀ _ (hM_pos n).ne'
    have h2 : 2 * (((2 * n + 2 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 1) * polyaKernelPhi u) ≤
        2 * (((2 * n + 2 : ℕ) : ℝ) * (M n * Real.sqrt (M (n + 1) / M n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS_odd (Nat.cast_nonneg _)) (by norm_num)
    have hR : (1 + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) + 9 * (M (n + 1) / M n)) * M n =
        2 * (((2 * n + 2 : ℕ) : ℝ) * (M n * Real.sqrt (M (n + 1) / M n))) + 9 * M (n + 1) + M n := by
      rw [h4n]; linear_combination 9 * hM1_cancel
    rw [hR]; change (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * polyaKernelPhi u)) ≤ _
    exact hle_int.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)
  have hCR_final : 4 / (((2 * n + 2 : ℕ) : ℝ) + ((4 * n + 4 : ℕ) : ℝ) * Real.sqrt (M (n + 1) / M n) +
      9 * (M (n + 1) / M n)) ≤ M n * M (n + 2) / M (n + 1) ^ 2 - 1 := by
    have h22 : ((2 * n + 2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    exact (div_le_div_of_nonneg_left (by norm_num) hDen_pos (by linarith)).trans hCR_raw
  refine ⟨hM_pos n, div_pos (hM_pos (n + 1)) (hM_pos n), hCR_final, fun hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set y := M (n + 1) / M n
  have hy_pos : 0 < y := div_pos (hM_pos (n + 1)) (hM_pos n)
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
    have := hψ''_ge u hu
    have h1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    have h2 : 0 < 4 * Real.pi * Real.exp (2 * u) := by positivity
    linarith
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  have h4u2_le : ∀ u ∈ Set.Ioi (0 : ℝ),
      4 * u ^ 2 / ψ'' u ≤ 4 * xiBLFunction (2 * (n : ℝ)) (u ^ 2) := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hlow := hψ''_ge u hu
    have hlow_eq : 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) =
        (2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by field_simp [hu_pos.ne']
    have hlow_pos : 0 < (2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2 := by positivity
    unfold xiBLFunction; rw [Real.sqrt_sq hu_pos.le]
    calc 4 * u ^ 2 / ψ'' u
        ≤ 4 * u ^ 2 / ((2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u)) / u ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hlow_pos (hlow_eq ▸ hlow)
      _ = 4 * ((u ^ 2) ^ 2 / (2 * (n : ℝ) + 4 * Real.pi * u ^ 2 * Real.exp (2 * u))) := by field_simp [hu_pos.ne']
  have hg_int : IntegrableOn (fun u => xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) := by
    have hcont_g : ContinuousOn (fun u => xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) (Set.Ioi 0) :=
      ((continuousOn_of_forall_continuousAt fun u hu =>
        ContinuousAt.comp (g := xiBLFunction (2 * (n : ℝ))) (f := fun t : ℝ => t ^ 2)
          (xiBLFunction_deriv2_le h2n_pos (sq_pos_of_pos (Set.mem_Ioi.mp hu))).1.continuousAt
          ((continuous_pow 2).continuousAt)).mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine ((hint_pow (2 * (n + 2))).const_mul (1 / (2 * (n : ℝ)))).mono'
      (hcont_g.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hg_nn : 0 ≤ xiBLFunction (2 * (n : ℝ)) (u ^ 2) := by unfold xiBLFunction; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg_nn (hp_pos u hu).le)]
    have hg_le : xiBLFunction (2 * (n : ℝ)) (u ^ 2) ≤ (u ^ 2) ^ 2 / (2 * (n : ℝ)) := by
      unfold xiBLFunction
      exact div_le_div_of_nonneg_left (by positivity) h2n_pos (by linarith [show 0 ≤ 4 * Real.pi * u ^ 2 * Real.exp (2 * Real.sqrt (u ^ 2)) by positivity])
    have hp4 : u ^ (2 * (n + 2)) = (u ^ 2) ^ 2 * u ^ (2 * n) := by
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    dsimp only [p]; rw [hp4]
    calc xiBLFunction (2 * (n : ℝ)) (u ^ 2) * (u ^ (2 * n) * polyaKernelPhi u)
        ≤ ((u ^ 2) ^ 2 / (2 * (n : ℝ))) * (u ^ (2 * n) * polyaKernelPhi u) :=
          mul_le_mul_of_nonneg_right hg_le (hp_pos u hu).le
      _ = 1 / (2 * (n : ℝ)) * ((u ^ 2) ^ 2 * u ^ (2 * n) * polyaKernelPhi u) := by ring
  have hbl_int : IntegrableOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) := by
    have hcont_bl : ContinuousOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0) :=
      (((continuousOn_const.mul (continuous_pow 2).continuousOn).div hψ''_cont fun u hu => (hψ''_pos u hu).ne').mul
        ((continuous_pow (2 * n)).continuousOn.mul (hΦ_cont.mono Set.Ioi_subset_Ici_self)))
    refine (hg_int.const_mul 4).mono' (hcont_bl.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) (hψ''_pos u hu).le) (hp_pos u hu).le)]
    calc (4 * u ^ 2 / ψ'' u) * p u ≤ (4 * xiBLFunction (2 * (n : ℝ)) (u ^ 2)) * p u :=
          mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le
      _ = 4 * (xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u) := by ring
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
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [h1]; dsimp only [y]; exact (div_mul_cancel₀ _ (hM_pos n).ne').symm
  have hy_div : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / ∫ u in Set.Ioi (0 : ℝ), p u = y := by
    change (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / M n = y
    rw [hy_eq, mul_div_cancel_right₀ _ (hM_pos n).ne']
  rw [hy_div] at hBL_Ioi
  have hBL_g : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) ≤
      4 * ∫ u in Set.Ioi (0 : ℝ), xiBLFunction (2 * (n : ℝ)) (u ^ 2) * p u := by
    refine hBL_Ioi.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on hbl_int (hg_int.const_mul 4) measurableSet_Ioi fun u hu => by
      have := mul_le_mul_of_nonneg_right (h4u2_le u hu) (hp_pos u hu).le; linarith
  have hsub_var : IntegrableOn (fun u => u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) (Set.Ioi 0) :=
    hu4p_int.sub (hu2p_int.const_mul (2 * y))
  have hvar_int : IntegrableOn (fun u => (u ^ 2 - y) ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hsub_var.add (hp_int.const_mul (y ^ 2)))
      (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hboot := brascampLieb_quadratic_bootstrap (w := p) (g := xiBLFunction (2 * (n : ℝ)))
    (y0 := y) (s := xiBLFunctionDeriv (2 * (n : ℝ)) y)
    (lam := 1 / (2 * (n : ℝ)) + 1 / (24 * Real.sqrt (2 * (n : ℝ))))
    (fun u hu => (hp_pos u hu).le) hy_eq hp_int hu2p_int hvar_int hg_int hBL_g
    (fun t ht => xiBLFunction_quad_upper h2n_pos hy_pos ht)
  have hvar_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y) ^ 2 * p u) = M (n + 2) - M (n + 1) ^ 2 / M n := by
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y) ^ 2 * p u)
        (fun u => (u ^ 4 * p u - (2 * y) * (u ^ 2 * p u)) + y ^ 2 * p u) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub_var (hp_int.const_mul (y ^ 2)),
      integral_sub hu4p_int (hu2p_int.const_mul (2 * y)), integral_const_mul, integral_const_mul]
    have hM2_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 4 * p u) = M (n + 2) := by
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 2) = 4 + 2 * n by ring, pow_add]; ring
    have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) := by
      dsimp only [M, xiPolyaMoments, p]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
    rw [hM2_eq, hM1_eq]; change M (n + 2) - 2 * y * M (n + 1) + y ^ 2 * M n = _
    dsimp only [y]; field_simp [(hM_pos n).ne']; ring
  rw [hvar_eq] at hboot
  have hlam : 1 - 4 * (1 / (2 * (n : ℝ)) + 1 / (24 * Real.sqrt (2 * (n : ℝ)))) =
      1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ)))) := by ring
  rw [hlam] at hboot
  have hMy2_pos : 0 < M n * y ^ 2 := mul_pos (hM_pos n) (sq_pos_of_pos hy_pos)
  have hdiv_le := div_le_div_of_nonneg_right hboot hMy2_pos.le
  have hLHS : (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M (n + 2) - M (n + 1) ^ 2 / M n) /
      (M n * y ^ 2) =
      (1 - (2 / (n : ℝ) + 1 / (6 * Real.sqrt (2 * (n : ℝ))))) * (M n * M (n + 2) / M (n + 1) ^ 2 - 1) := by
    dsimp only [y]; field_simp [(hM_pos n).ne', (hM_pos (n + 1)).ne']
  have hRHS : 4 * xiBLFunction (2 * (n : ℝ)) y * (∫ u in Set.Ioi (0 : ℝ), p u) / (M n * y ^ 2) =
      4 / (2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y)) := by
    change 4 * xiBLFunction (2 * (n : ℝ)) y * M n / (M n * y ^ 2) = _
    unfold xiBLFunction
    have hden_pos : 0 < 2 * (n : ℝ) + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by positivity
    field_simp [(hM_pos n).ne', hy_pos.ne', hden_pos.ne']
  rw [hLHS, hRHS] at hdiv_le
  exact hdiv_le

end

#print axioms xi_pow_exp_dom_all
#print axioms xi_all_n_cramerRao_and_brascampLieb_turan_sandwich

end ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
