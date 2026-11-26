module

public import RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
public import RiemannHypothesis.Research.BrascampLiebMGFEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiMGFExponentialLowerBound

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.BrascampLiebMGFEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich

@[expose] public section

-- ============================================================================
-- CURVATURE FLOORS, MATCHED `9 y_n` MGF–IBP BOUND & `√y_n ≥ 1.28` (`ξ(s)`)
-- ============================================================================

private theorem exp_one_ge_2718_mgf : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

/-- Universal curvature floor `2n / u^2 + 4 π e^{2u} ≥ 12 √n` for ALL `n ≥ 1, u > 0`. -/
theorem xi_curvature_ge_12sqrt {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    12 * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set s := Real.sqrt (Real.sqrt (n : ℝ) / 6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = Real.sqrt (n : ℝ) / 6 := Real.sq_sqrt (by positivity)
  rcases le_or_gt u s with hus | hsu
  · have hu2 : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu.le hus 2
    have h1 : 12 * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hu)]
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hmul := mul_le_mul_of_nonneg_left (hu2.trans_eq hs2) (by positivity : (0 : ℝ) ≤ 12 * Real.sqrt (n : ℝ))
      nlinarith
    have hpe : 0 < 4 * Real.pi * Real.exp (2 * u) := by positivity
    linarith
  · have hexp_s : Real.exp 1 * s ≤ Real.exp s := by
      have h := Real.add_one_le_exp (s - 1)
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
      rw [← Real.exp_add, show (1 : ℝ) + (s - 1) = s by ring] at hmul
      linarith
    have hexp_2s : (Real.exp 1) ^ 2 * s ^ 2 ≤ Real.exp (2 * s) := by
      have h2 := pow_le_pow_left₀ (by positivity) hexp_s 2
      rw [mul_pow] at h2
      have he2s : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [sq, ← Real.exp_add, two_mul]
      rwa [he2s] at h2
    have hpe2 : 72 * s ^ 2 ≤ 4 * Real.pi * Real.exp (2 * u) := by
      have he1 : (6 : ℝ) ≤ (Real.exp 1) ^ 2 :=
        (by norm_num : (6 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) exp_one_ge_2718_mgf 2)
      have h2s : Real.exp (2 * s) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      have h6 : 6 * s ^ 2 ≤ Real.exp (2 * u) := (mul_le_mul_of_nonneg_right he1 (sq_nonneg s)).trans (hexp_2s.trans h2s)
      nlinarith [Real.pi_gt_three, sq_nonneg s]
    have hterm1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    rw [hs2] at hpe2; linarith

/-- Explicit curvature floor `2n / u^2 + 4 π e^{2u} ≥ 192` for ALL `n ≥ 50, u > 0`. -/
theorem xi_curvature_ge_192 {n : ℕ} (hn : 50 ≤ n) {u : ℝ} (hu : 0 < u) :
    (192 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) := by
  have h100 : 100 / u ^ 2 ≤ 2 * (n : ℝ) / u ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
    have : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htan_inv : ∀ u0 : ℝ, 0 < u0 → 1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3 ≤ 1 / u ^ 2 := fun u0 hu0 => by
    have hdiff : 1 / u ^ 2 - (1 / u0 ^ 2 - 2 * (u - u0) / u0 ^ 3) =
        (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by field_simp [hu.ne', hu0.ne']; ring
    have hnn : 0 ≤ (u - u0) ^ 2 * (2 * u + u0) / (u ^ 2 * u0 ^ 3) := by positivity
    linarith
  have htan_exp : ∀ u0 : ℝ, Real.exp (2 * u0) * (1 + 2 * (u - u0)) ≤ Real.exp (2 * u) := fun u0 => by
    have h := Real.add_one_le_exp (2 * (u - u0))
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * u0)).le
    rw [← Real.exp_add, show 2 * u0 + 2 * (u - u0) = 2 * u by ring] at hmul
    linarith
  have he507_lo : (7593 / 1000 : ℝ) ≤ Real.exp (2 * (1014 / 1000 : ℝ)) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 507 / 1000) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs
    have h4 : Real.exp (2 * (1014 / 1000 : ℝ)) = (Real.exp (507 / 1000 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (by norm_num : (7593 / 1000 : ℝ) ≤ (1660 / 1000) ^ 4).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  have he507_hi : Real.exp (2 * (1014 / 1000 : ℝ)) ≤ 7603 / 1000 := by
    have hbd := Real.exp_bound (x := (507 / 1000 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hbd
    have h1 := (abs_le.mp hbd).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 507 / 1000)] at h1; norm_num at h1
    have h4 : Real.exp (2 * (1014 / 1000 : ℝ)) = (Real.exp (507 / 1000 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (507 / 1000) ≤ 16605 / 10000) 4).trans (by norm_num)
  have he508_lo : (7626 / 1000 : ℝ) ≤ Real.exp (2 * (1016 / 1000 : ℝ)) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 508 / 1000) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs
    have h4 : Real.exp (2 * (1016 / 1000 : ℝ)) = (Real.exp (508 / 1000 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (by norm_num : (7626 / 1000 : ℝ) ≤ (16618 / 10000) ^ 4).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  rcases le_or_gt u (1014 / 1000) with hle1 | hgt1
  · have hinv := htan_inv (1014 / 1000) (by norm_num)
    have hexp := htan_exp (1014 / 1000)
    have hslope : 8 * Real.pi * Real.exp (2 * (1014 / 1000 : ℝ)) ≤ 200 / (1014 / 1000 : ℝ) ^ 3 := by
      nlinarith [Real.pi_lt_d4]
    have hval : (192 : ℝ) ≤ 100 / (1014 / 1000 : ℝ) ^ 2 + 4 * Real.pi * Real.exp (2 * (1014 / 1000 : ℝ)) := by
      nlinarith [Real.pi_gt_d4]
    have hcomb : 100 / (1014 / 1000 : ℝ) ^ 2 + 4 * Real.pi * Real.exp (2 * (1014 / 1000 : ℝ)) +
        (8 * Real.pi * Real.exp (2 * (1014 / 1000 : ℝ)) - 200 / (1014 / 1000 : ℝ) ^ 3) * (u - 1014 / 1000) ≤
        100 / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) := by
      have h1 : 100 / (1014 / 1000 : ℝ) ^ 2 - 200 / (1014 / 1000 : ℝ) ^ 3 * (u - 1014 / 1000) ≤ 100 / u ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 100)
        have hL : 100 * (1 / (1014 / 1000 : ℝ) ^ 2 - 2 * (u - 1014 / 1000) / (1014 / 1000 : ℝ) ^ 3) =
            100 / (1014 / 1000 : ℝ) ^ 2 - 200 / (1014 / 1000 : ℝ) ^ 3 * (u - 1014 / 1000) := by ring
        have hR : 100 * (1 / u ^ 2) = 100 / u ^ 2 := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      linarith
    have hprod_nn : 0 ≤ (8 * Real.pi * Real.exp (2 * (1014 / 1000 : ℝ)) - 200 / (1014 / 1000 : ℝ) ^ 3) * (u - 1014 / 1000) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · rcases le_or_gt u (1016 / 1000) with hle2 | hgt2
    · have hinv : 100 / (1016 / 1000 : ℝ) ^ 2 ≤ 100 / u ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le hle2 2)
      have hexp : Real.exp (2 * (1014 / 1000 : ℝ)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.pi_gt_d4]
    · have hinv := htan_inv (1016 / 1000) (by norm_num)
      have hexp := htan_exp (1016 / 1000)
      have hslope : 200 / (1016 / 1000 : ℝ) ^ 3 ≤ 8 * Real.pi * Real.exp (2 * (1016 / 1000 : ℝ)) := by
        nlinarith [Real.pi_gt_d4]
      have hval : (192 : ℝ) ≤ 100 / (1016 / 1000 : ℝ) ^ 2 + 4 * Real.pi * Real.exp (2 * (1016 / 1000 : ℝ)) := by
        nlinarith [Real.pi_gt_d4]
      have hcomb : 100 / (1016 / 1000 : ℝ) ^ 2 + 4 * Real.pi * Real.exp (2 * (1016 / 1000 : ℝ)) +
          (8 * Real.pi * Real.exp (2 * (1016 / 1000 : ℝ)) - 200 / (1016 / 1000 : ℝ) ^ 3) * (u - 1016 / 1000) ≤
          100 / u ^ 2 + 4 * Real.pi * Real.exp (2 * u) := by
        have h1 : 100 / (1016 / 1000 : ℝ) ^ 2 - 200 / (1016 / 1000 : ℝ) ^ 3 * (u - 1016 / 1000) ≤ 100 / u ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 100)
          have hL : 100 * (1 / (1016 / 1000 : ℝ) ^ 2 - 2 * (u - 1016 / 1000) / (1016 / 1000 : ℝ) ^ 3) =
              100 / (1016 / 1000 : ℝ) ^ 2 - 200 / (1016 / 1000 : ℝ) ^ 3 * (u - 1016 / 1000) := by ring
          have hR : 100 * (1 / u ^ 2) = 100 / u ^ 2 := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
        linarith
      have hprod_nn : 0 ≤ (8 * Real.pi * Real.exp (2 * (1016 / 1000 : ℝ)) - 200 / (1016 / 1000 : ℝ) ^ 3) * (u - 1016 / 1000) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

private theorem cs_Ioi_xi {w f g : ℝ → ℝ}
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

/-- **Matched-`9 y_n` MGF–IBP Exponential Lower Bound for Riemann `ξ(s)`:**
    For any `n ≥ 1` and uniform curvature floor `c ≥ 4` (`2n / u^2 + 4 π e^{2u} ≥ c`),
    both the standard bound `(4n + 2) * √y_n * (1 - 4/c) ≤ 4 π y_n exp(2 √y_n)`
    and the variance-boosted `9 y_n`-matched bound
    `((4n + 2) * √y_n + 9 * (y_n - 1/c)) * (1 - 4/c) ≤ 4 π y_n exp(2 √y_n)` hold! -/
theorem xi_pi_y_exp_ge_mgf {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc4 : 4 ≤ c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + 4 * Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := xiPolyaMoments
    let y := M (n + 1) / M n
    ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y * (1 - 4 / c) ≤ 4 * Real.pi * y * Real.exp (2 * Real.sqrt y) ∧
    (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (y - 1 / c)) * (1 - 4 / c) ≤
      4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by
  dsimp only
  have hc : 0 < c := by linarith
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
  have hΦ_cont : ContinuousOn polyaKernelPhi (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΦ_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL1_cont : ContinuousOn L1 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hL1_d u (Set.mem_Ici.mp hu)).continuousAt
  have hL2_cont : ContinuousOn L2 (Set.Ici 0) :=
    continuousOn_of_forall_continuousAt fun u hu =>
      (hasDerivAt_log_polyaKernelPhi_chain (by linarith [Set.mem_Ici.mp hu])).2.1.continuousAt
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_pow_exp : ∀ (m : ℕ) (A : ℝ), IntegrableOn (fun u : ℝ => u ^ m * Real.exp (A * u) * polyaKernelPhi u) (Set.Ioi 0) := fun m A => by
    obtain ⟨K, _, hK⟩ := xi_pow_exp_dom_all m A
    refine (hint_e.const_mul K).mono'
      ((((continuous_pow m).continuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu0 m) (Real.exp_pos _).le) (hpos u hu0).le)]
    exact hK u hu0
  have hint_L1 : IntegrableOn (fun u => u ^ (2 * n + 1) * L1 u * polyaKernelPhi u) (Set.Ioi 0) := by
    obtain ⟨K, _, hK⟩ := xi_pow_exp_dom_all (2 * n + 1) 2
    refine (hint_e.const_mul (8 * K)).mono'
      ((((continuous_pow (2 * n + 1)).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 _), abs_of_pos (hpos u hu0)]
    calc u ^ (2 * n + 1) * |L1 u| * polyaKernelPhi u
        ≤ u ^ (2 * n + 1) * (8 * Real.exp (2 * u)) * polyaKernelPhi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (xi_logDeriv2_sandwich hu0).2.2.2.2.1 (pow_nonneg hu0 _)) (hpos u hu0).le
      _ = 8 * (u ^ (2 * n + 1) * Real.exp (2 * u) * polyaKernelPhi u) := by ring
      _ ≤ 8 * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hK u hu0) (by norm_num)
      _ = 8 * K * Real.exp (-u) := by ring
  have hsand := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hMn_pos : 0 < M n := hsand.1
  have hy_pos : 0 < M (n + 1) / M n := hsand.2.1
  set y := M (n + 1) / M n
  have hint_pow0 : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ k * polyaKernelPhi u) (Set.Ioi 0) := fun k => by
    simpa using hint_pow_exp k 0
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * polyaKernelPhi u
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hup_int : IntegrableOn (fun u => u * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow0 (2 * n + 1)) (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi
  have hu2p_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_pow0 (2 * (n + 1))) (fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi
  have hibp : ((2 * n + 1 : ℕ) : ℝ) * M n = ∫ u in Set.Ioi (0 : ℝ), (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u := by
    have h0 : (∫ u in Set.Ioi (0 : ℝ), (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n) + u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u) = 0 := by
      refine integral_Ioi_eq_zero_of_hasDerivAt (F := fun u => u ^ (2 * n + 1) * polyaKernelPhi u) (fun u hu => ?_) ?_ ?_ ?_
      · refine ((hasDerivAt_pow (2 * n + 1) u).mul (hΦ_d u (Set.mem_Ioi.mp hu).le)).congr_deriv ?_; push_cast; ring
      · exact IntegrableOn.congr_fun
          (((hint_pow0 (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add hint_L1)
          (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      · have hc0 : ContinuousAt (fun u : ℝ => u ^ (2 * n + 1) * polyaKernelPhi u) 0 :=
          ((continuous_pow (2 * n + 1)).continuousAt).mul (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 0).continuousAt
        have hval0 : (0 : ℝ) ^ (2 * n + 1) * polyaKernelPhi 0 = 0 := by simp
        exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hval0])
      · obtain ⟨K, _, hK⟩ := xi_pow_exp_dom_all (2 * n + 1) 0
        exact squeeze_zero'
          ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hpos u hu).le)
          ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by simpa using hK u hu)
          (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul K)
    have hrew : Set.EqOn (fun u => (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n) + u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u)
        (fun u => ((2 * n + 1 : ℕ) : ℝ) * (u ^ (2 * n) * polyaKernelPhi u) - (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u)
        (Set.Ioi 0) := fun u _ => by ring
    have hint_neg : IntegrableOn (fun u => (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun hint_L1.neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub ((hint_pow0 (2 * n)).const_mul _) hint_neg, integral_const_mul] at h0
    dsimp only [M, xiPolyaMoments]; linarith
  set μ := (∫ u in Set.Ioi (0 : ℝ), u * p u) / M n
  have hμ_nn : 0 ≤ μ := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (Set.mem_Ioi.mp hu).le (hp_pos u hu).le) hMn_pos.le
  have hI_le : (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n ≤
      (2 * Real.pi) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u := by
    have hint_neg : IntegrableOn (fun u => (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun hint_L1.neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    have hint_rhs1 : IntegrableOn (fun u => (2 * Real.pi) * (u * Real.exp (2 * u) * p u)) (Set.Ioi 0) :=
      (IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2) (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi).const_mul _
    have hint_rhs2 : IntegrableOn (fun u => (9 / 2 : ℝ) * (u * p u)) (Set.Ioi 0) := hup_int.const_mul _
    have hmono : (∫ u in Set.Ioi (0 : ℝ), (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u) ≤
        ∫ u in Set.Ioi (0 : ℝ), ((2 * Real.pi) * (u * Real.exp (2 * u) * p u) - (9 / 2 : ℝ) * (u * p u)) := by
      refine setIntegral_mono_on hint_neg (hint_rhs1.sub hint_rhs2) measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have h1 := (xi_logDeriv2_sandwich hu0).2.1
      have h2 : (-u ^ (2 * n + 1) * L1 u) * polyaKernelPhi u = (-L1 u) * (u ^ (2 * n + 1) * polyaKernelPhi u) := by ring
      have h3 : (2 * Real.pi) * (u * Real.exp (2 * u) * p u) - (9 / 2 : ℝ) * (u * p u) =
          (2 * Real.pi * Real.exp (2 * u) - 9 / 2) * (u ^ (2 * n + 1) * polyaKernelPhi u) := by
        dsimp only [p]; rw [pow_succ]; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hu0 _) (hpos u hu0).le)
    rw [← hibp, integral_sub hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul] at hmono
    have hμM : μ * M n = ∫ u in Set.Ioi (0 : ℝ), u * p u := div_mul_cancel₀ _ hMn_pos.ne'
    linarith
  have hcs := cs_Ioi_xi (w := p) (f := fun u => u) (g := fun u => Real.exp (2 * u))
    (fun u hu => (hp_pos u hu).le) hu2p_int
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2)
      (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n) 4)
      (fun u _ => by
        dsimp only [p]; have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [he4]; ring) measurableSet_Ioi)
  have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [M, xiPolyaMoments, p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
  have hZ4_eq : (∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * u) ^ 2 * p u) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (4 * u) * p u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [he4]
  rw [hM1_eq, hZ4_eq] at hcs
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
    have h1 := hcurv u hu_pos
    have h2 := (xi_logDeriv2_sandwich hu_pos.le).1
    dsimp only [ψ'']; linarith
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  obtain ⟨K0, _, hK0⟩ := xi_pow_exp_dom_all (2 * n) 5
  obtain ⟨K1, _, hK1⟩ := xi_pow_exp_dom_all (2 * n + 1) 5
  obtain ⟨K2, _, hK2⟩ := xi_pow_exp_dom_all (2 * n + 2) 5
  have hmgf := Ioi_brascampLieb_mgf_bound (p := p) (ψ' := ψ') (ψ'' := ψ'')
    (D := fun u => (K0 + K1 + K2) * Real.exp (-u)) (c := c) (T := 4) hc (by norm_num)
    hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_ge hψ''_cont (hint_e.const_mul _)
    (fun u hu => by
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have h0 := hK0 u hu0; have h1 := hK1 u hu0; have h2 := hK2 u hu0
      have hp1 : u ^ (2 * n + 1) = u * u ^ (2 * n) := by rw [pow_succ]; ring
      have hp2 : u ^ (2 * n + 2) = u ^ 2 * u ^ (2 * n) := by rw [pow_add]; ring
      rw [hp1] at h1; rw [hp2] at h2
      have h41 : (4 + 1 : ℝ) = 5 := by norm_num
      dsimp only [p]; rw [h41]; linarith)
    hMn_pos
  dsimp only at hmgf
  have hp_eq : (∫ u in Set.Ioi (0 : ℝ), p u) = M n := rfl
  have hμ_le : μ ≤ Real.sqrt y := by
    have hcs1 := cs_Ioi_xi (w := p) (f := fun _ => (1 : ℝ)) (g := fun u => u)
      (fun u hu => (hp_pos u hu).le) (by simpa only [one_pow, one_mul] using hint_pow0 (2 * n))
      (by simpa only [one_mul] using hup_int) hu2p_int
    simp only [one_pow, one_mul] at hcs1
    rw [hM1_eq, hp_eq] at hcs1
    have hsq : μ ^ 2 ≤ y := by
      dsimp only [μ, y]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hMn_pos), div_mul_eq_mul_div, le_div_iff₀ hMn_pos]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hvar_u := Ioi_brascampLieb_id_const hc hp_pos hp_d (fun _ _ => rfl) hψ'_d hψ''_ge hψ''_cont
    (hint_pow0 (2 * n)) hup_int hu2p_int hMn_pos
  dsimp only at hvar_u
  have hμ_sy_ge : y - 1 / c ≤ μ * Real.sqrt y := by
    rw [hM1_eq, hp_eq] at hvar_u
    have hdiv := div_le_div_of_nonneg_right hvar_u hMn_pos.le
    have hrew : (M (n + 1) - (∫ u in Set.Ioi (0 : ℝ), u * p u) ^ 2 / M n) / M n = y - μ ^ 2 := by
      dsimp only [y, μ]; field_simp [hMn_pos.ne']
    rw [hrew, mul_div_cancel_right₀ _ hMn_pos.ne'] at hdiv
    have hsq_le : μ ^ 2 ≤ μ * Real.sqrt y := by rw [sq]; exact mul_le_mul_of_nonneg_left hμ_le hμ_nn
    linarith
  have hZ4_le : (∫ u in Set.Ioi (0 : ℝ), Real.exp (4 * u) * p u) ≤ M n * Real.exp (4 * Real.sqrt y + 8 / c) := by
    refine hmgf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMn_pos.le)
    have h42 : (4 : ℝ) ^ 2 / (2 * c) = 8 / c := by ring
    rw [h42]; change 4 * μ + 8 / c ≤ 4 * Real.sqrt y + 8 / c; linarith
  have hsq_chain : ((((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n) ^ 2 ≤
      ((2 * Real.pi) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by
    have hnn : 0 ≤ (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n := by positivity
    have h1 : ((((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n) ^ 2 ≤
        (2 * Real.pi) ^ 2 * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u) ^ 2 :=
      (pow_le_pow_left₀ hnn hI_le 2).trans_eq (mul_pow (2 * Real.pi) _ 2)
    have hM1y : M (n + 1) = y * M n := by dsimp only [y]; exact (div_mul_cancel₀ _ hMn_pos.ne').symm
    have hMn1_nn : 0 ≤ M (n + 1) := by rw [hM1y]; positivity
    have h2 : (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u) ^ 2 ≤
        M (n + 1) * (M n * Real.exp (4 * Real.sqrt y + 8 / c)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hZ4_le hMn1_nn)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * Real.pi)))
    refine h3.trans_eq ?_
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hexp2 : Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 = Real.exp (4 * Real.sqrt y + 8 / c) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hM1y]
    calc (2 * Real.pi) ^ 2 * (y * M n * (M n * Real.exp (4 * Real.sqrt y + 8 / c)))
        = (2 * Real.pi) ^ 2 * M n ^ 2 * Real.sqrt y ^ 2 * Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 := by
          rw [hsqy, hexp2]; ring
      _ = (2 * Real.pi * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by ring
  have hlin : (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n ≤
      (2 * Real.pi) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    nlinarith [show 0 ≤ (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * M n by positivity,
      show 0 ≤ (2 * Real.pi) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) by positivity]
  have hcancel : ((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ ≤ 2 * Real.pi * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    have hdiv := div_le_div_of_nonneg_right hlin hMn_pos.le
    rw [mul_div_cancel_right₀ _ hMn_pos.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hMn_pos.ne'])
  have h1m : 1 - 4 / c ≤ Real.exp (-(4 / c)) := by linarith [Real.add_one_le_exp (-(4 / c))]
  have h1m_nn : 0 ≤ 1 - 4 / c := by rw [sub_nonneg, div_le_one hc]; exact hc4
  have hmul_sy : (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (μ * Real.sqrt y)) * Real.exp (-(4 / c)) ≤
      4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by
    have h42 : ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (μ * Real.sqrt y) =
        (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * (2 * Real.sqrt y) := by push_cast; ring
    rw [h42]
    have hstep := mul_le_mul_of_nonneg_right hcancel (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt y * Real.exp (-(4 / c)))
    refine (by linarith : (((2 * n + 1 : ℕ) : ℝ) + (9 / 2 : ℝ) * μ) * (2 * Real.sqrt y) * Real.exp (-(4 / c)) ≤
        (2 * Real.pi * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) * (2 * Real.sqrt y * Real.exp (-(4 / c)))).trans_eq ?_
    have hec : Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c)) = Real.exp (2 * Real.sqrt y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    calc 2 * Real.pi * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) * (2 * Real.sqrt y * Real.exp (-(4 / c)))
        = 4 * Real.pi * (Real.sqrt y * Real.sqrt y) * (Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c))) := by ring
      _ = 4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by rw [hsqy, hec]
  have hmain_std : ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y * (1 - 4 / c) ≤ 4 * Real.pi * y * Real.exp (2 * Real.sqrt y) := by
    have hdrop : ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y * Real.exp (-(4 / c)) ≤
        (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (μ * Real.sqrt y)) * Real.exp (-(4 / c)) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hμ_nn (Real.sqrt_nonneg y)]) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left h1m (by positivity)).trans (hdrop.trans hmul_sy)
  refine ⟨hmain_std, ?_⟩
  have hle_base : (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (y - 1 / c)) * (1 - 4 / c) ≤
      (((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y + 9 * (μ * Real.sqrt y)) * (1 - 4 / c) :=
    mul_le_mul_of_nonneg_right (by linarith) h1m_nn
  exact hle_base.trans ((mul_le_mul_of_nonneg_left h1m (by positivity)).trans hmul_sy)

/-- Monotonicity of moment ratios `y_n = M_{n+1}/M_n` and unconditional floor `√y_n ≥ 128/100` for all `n ≥ 50`. -/
theorem xi_y_mono_and_ge_128 {n : ℕ} (hn : 50 ≤ n) :
    let M : ℕ → ℝ := xiPolyaMoments
    (128 / 100 : ℝ) ≤ Real.sqrt (M (n + 1) / M n) ∧
    M (n + 1) / M n ≤ M (n + 2) / M (n + 1) := by
  dsimp only
  let M : ℕ → ℝ := xiPolyaMoments
  have hmono_step : ∀ k : ℕ, M (k + 1) / M k ≤ M (k + 2) / M (k + 1) := fun k => by
    have hs := xi_all_n_cramerRao_and_brascampLieb_turan_sandwich k
    have hMk : 0 < M k := hs.1
    have hMk1 : 0 < M (k + 1) := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich (k + 1)).1
    have hcr := hs.2.2.1
    have hpos_cr : 0 < 4 / (((2 * k + 2 : ℕ) : ℝ) + ((4 * k + 4 : ℕ) : ℝ) * Real.sqrt (M (k + 1) / M k) +
        9 * (M (k + 1) / M k)) := by positivity
    have hge1 : 1 ≤ M k * M (k + 2) / M (k + 1) ^ 2 := by linarith
    rw [div_le_div_iff₀ hMk hMk1]
    rw [le_div_iff₀ (sq_pos_of_pos hMk1)] at hge1; nlinarith
  have hmono_all : ∀ {a b : ℕ}, a ≤ b → M (a + 1) / M a ≤ M (b + 1) / M b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hmono_step m)
  refine ⟨?_, hmono_step n⟩
  have h50_le : M 51 / M 50 ≤ M (n + 1) / M n := hmono_all hn
  refine le_trans ?_ (Real.sqrt_le_sqrt h50_le)
  set y50 := M 51 / M 50
  have hy50_pos : 0 < y50 := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich 50).2.1
  have hsy_pos : 0 < Real.sqrt y50 := Real.sqrt_pos.mpr hy50_pos
  have hsy_sq : Real.sqrt y50 ^ 2 = y50 := Real.sq_sqrt hy50_pos.le
  have hmgf := xi_pi_y_exp_ge_mgf (n := 50) (by norm_num) (c := 192) (by norm_num)
    (fun u hu => xi_curvature_ge_192 le_rfl hu)
  dsimp only at hmgf
  have hsy_ge1 : (1 : ℝ) ≤ Real.sqrt y50 := by
    by_contra hlt1; push Not at hlt1
    have hstd := hmgf.1
    have h1 : 4 * Real.pi * y50 * Real.exp (2 * Real.sqrt y50) =
        (4 * Real.pi * Real.sqrt y50 * Real.exp (2 * Real.sqrt y50)) * Real.sqrt y50 := by
      have hsq : Real.sqrt y50 * Real.sqrt y50 = y50 := Real.mul_self_sqrt hy50_pos.le
      linear_combination 4 * Real.pi * Real.exp (2 * Real.sqrt y50) * hsq.symm
    rw [h1] at hstd
    have hdiv : ((4 * 50 + 2 : ℕ) : ℝ) * (1 - 4 / 192) ≤ 4 * Real.pi * Real.sqrt y50 * Real.exp (2 * Real.sqrt y50) :=
      le_of_mul_le_mul_right (by linarith) hsy_pos
    have he2 : Real.exp (2 * Real.sqrt y50) ≤ 8 := by
      refine (Real.exp_le_exp.mpr (by linarith : 2 * Real.sqrt y50 ≤ 2)).trans ?_
      have hbd := Real.exp_bound (x := (1 : ℝ)) (by rw [abs_one]) (n := 7) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        one_pow, div_one, zero_add] at hbd
      have hle1 := (abs_le.mp hbd).2; rw [abs_one] at hle1; norm_num at hle1
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp 1 ≤ 28 / 10) 2).trans (by norm_num)
    have hpi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
    have hub : 4 * Real.pi * Real.sqrt y50 * Real.exp (2 * Real.sqrt y50) ≤ 4 * (31416 / 10000 : ℝ) * 1 * 8 :=
      mul_le_mul (mul_le_mul (by linarith) hlt1.le hsy_pos.le (by norm_num)) he2 (Real.exp_pos _).le (by norm_num)
    norm_num at hdiv hub; linarith
  by_contra hlt; push Not at hlt
  have hbst := hmgf.2
  have hdiv : (((4 * 50 + 2 : ℕ) : ℝ) / Real.sqrt y50 + 9 - 9 / (192 * y50)) * (1 - 4 / 192) ≤
      4 * Real.pi * Real.exp (2 * Real.sqrt y50) := by
    have hL : (((4 * 50 + 2 : ℕ) : ℝ) * Real.sqrt y50 + 9 * (y50 - 1 / 192)) * (1 - 4 / 192) / y50 =
        (((4 * 50 + 2 : ℕ) : ℝ) / Real.sqrt y50 + 9 - 9 / (192 * y50)) * (1 - 4 / 192) := by
      have h1 : Real.sqrt y50 / y50 = 1 / Real.sqrt y50 := by
        rw [div_eq_div_iff hy50_pos.ne' hsy_pos.ne', one_mul, Real.mul_self_sqrt hy50_pos.le]
      calc (((4 * 50 + 2 : ℕ) : ℝ) * Real.sqrt y50 + 9 * (y50 - 1 / 192)) * (1 - 4 / 192) / y50
          = (((4 * 50 + 2 : ℕ) : ℝ) * (Real.sqrt y50 / y50) + 9 * (y50 / y50) - 9 / (192 * y50)) * (1 - 4 / 192) := by ring
        _ = (((4 * 50 + 2 : ℕ) : ℝ) / Real.sqrt y50 + 9 - 9 / (192 * y50)) * (1 - 4 / 192) := by
            rw [h1, div_self hy50_pos.ne']; ring
    have hR : 4 * Real.pi * y50 * Real.exp (2 * Real.sqrt y50) / y50 = 4 * Real.pi * Real.exp (2 * Real.sqrt y50) := by
      field_simp [hy50_pos.ne']
    have := div_le_div_of_nonneg_right hbst hy50_pos.le
    rwa [hL, hR] at this
  have hinv_sy : ((4 * 50 + 2 : ℕ) : ℝ) / (128 / 100 : ℝ) ≤ ((4 * 50 + 2 : ℕ) : ℝ) / Real.sqrt y50 :=
    div_le_div_of_nonneg_left (by positivity) hsy_pos hlt.le
  have hy_ge1 : (1 : ℝ) ≤ y50 := by nlinarith
  have h9y : 9 / (192 * y50) ≤ 9 / 192 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have he256 : Real.exp (2 * (128 / 100 : ℝ)) ≤ 12951 / 1000 := by
    have hbd := Real.exp_bound (x := (64 / 100 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 8) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hbd
    have h1 := (abs_le.mp hbd).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64 / 100)] at h1; norm_num at h1
    have h4 : Real.exp (2 * (128 / 100 : ℝ)) = (Real.exp (64 / 100 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (64 / 100) ≤ 1897 / 1000) 4).trans (by norm_num)
  have he_lt : Real.exp (2 * Real.sqrt y50) ≤ 12951 / 1000 := (Real.exp_le_exp.mpr (by linarith)).trans he256
  have hpi_le : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hub : 4 * Real.pi * Real.exp (2 * Real.sqrt y50) ≤ 4 * (31416 / 10000 : ℝ) * (12951 / 1000) :=
    mul_le_mul (by linarith) he_lt (Real.exp_pos _).le (by norm_num)
  norm_num at hinv_sy h9y hdiv hub; linarith

end

#print axioms xi_curvature_ge_12sqrt
#print axioms xi_curvature_ge_192
#print axioms xi_pi_y_exp_ge_mgf
#print axioms xi_y_mono_and_ge_128

end ExactFlickerTheorem.RiemannHypothesis.Research.XiMGFExponentialLowerBound
