module

public import RiemannHypothesis.Research.BrascampLiebMGFEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4MGFExponentialLowerBound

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

@[expose] public section

-- ============================================================================
-- SECTION 2: `χ_{-4}` CURVATURE LOWER BOUNDS, MGF-IBP BOUND & `√y_n ≥ 1.93`
-- ============================================================================

private theorem exp_one_ge_2718_local : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith

/-- Universal curvature lower bound `2n / u^2 + π e^{2u} ≥ 6 √n` for ALL `n ≥ 1, u > 0`. -/
theorem chi4_curvature_ge_6sqrt {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    6 * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set s := Real.sqrt (Real.sqrt (n : ℝ) / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = Real.sqrt (n : ℝ) / 3 := Real.sq_sqrt (by positivity)
  rcases le_or_gt u s with hus | hsu
  · have hu2 : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu.le hus 2
    have h1 : 6 * Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hu)]
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hmul := mul_le_mul_of_nonneg_left (hu2.trans_eq hs2) (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt (n : ℝ))
      nlinarith
    have hpe : 0 < Real.pi * Real.exp (2 * u) := mul_pos Real.pi_pos (Real.exp_pos _)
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
    have hpe2 : 18 * s ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
      have he1 : (6 : ℝ) ≤ (Real.exp 1) ^ 2 :=
        (by norm_num : (6 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num) exp_one_ge_2718_local 2)
      have h2s : Real.exp (2 * s) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      have h1 : (Real.exp 1) ^ 2 * s ^ 2 ≤ Real.exp (2 * u) := hexp_2s.trans h2s
      have h6 : 6 * s ^ 2 ≤ Real.exp (2 * u) := (mul_le_mul_of_nonneg_right he1 (sq_nonneg s)).trans h1
      nlinarith [Real.pi_gt_three, sq_nonneg s]
    have hterm1 : 0 < 2 * (n : ℝ) / u ^ 2 := by positivity
    rw [hs2] at hpe2; linarith

/-- Explicit curvature floor `2n / u^2 + π e^{2u} ≥ 127` for ALL `n ≥ 75, u > 0`. -/
theorem chi4_curvature_ge_127 {n : ℕ} (hn : 75 ≤ n) {u : ℝ} (hu : 0 < u) :
    (127 : ℝ) ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u) := by
  have h150 : 150 / u ^ 2 ≤ 2 * (n : ℝ) / u ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
    have : (75 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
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
  have he282_lo : (1677 / 100 : ℝ) ≤ Real.exp (2 * (141 / 100 : ℝ)) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 141 / 100) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs
    have hsq : Real.exp (2 * (141 / 100 : ℝ)) = (Real.exp (141 / 100 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]; exact (by norm_num : (1677 / 100 : ℝ) ≤ (40955 / 10000) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  have he282_hi : Real.exp (2 * (141 / 100 : ℝ)) ≤ 168 / 10 := by
    have hbd := Real.exp_bound (x := (705 / 1000 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hbd
    have h1 := (abs_le.mp hbd).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 705 / 1000)] at h1; norm_num at h1
    have h4 : Real.exp (2 * (141 / 100 : ℝ)) = (Real.exp (705 / 1000 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (705 / 1000) ≤ 2024 / 1000) 4).trans (by norm_num)
  have he284_lo : (1711 / 100 : ℝ) ≤ Real.exp (2 * (142 / 100 : ℝ)) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 142 / 100) 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs
    have hsq : Real.exp (2 * (142 / 100 : ℝ)) = (Real.exp (142 / 100 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]; exact (by norm_num : (1711 / 100 : ℝ) ≤ (41365 / 10000) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
  rcases le_or_gt u (141 / 100) with hle1 | hgt1
  · have hinv := htan_inv (141 / 100) (by norm_num)
    have hexp := htan_exp (141 / 100)
    have hslope : 2 * Real.pi * Real.exp (2 * (141 / 100 : ℝ)) ≤ 300 / (141 / 100 : ℝ) ^ 3 := by
      nlinarith [Real.pi_lt_d4]
    have hval : (127 : ℝ) ≤ 150 / (141 / 100 : ℝ) ^ 2 + Real.pi * Real.exp (2 * (141 / 100 : ℝ)) := by
      nlinarith [Real.pi_gt_d4]
    have hcomb : 150 / (141 / 100 : ℝ) ^ 2 + Real.pi * Real.exp (2 * (141 / 100 : ℝ)) +
        (2 * Real.pi * Real.exp (2 * (141 / 100 : ℝ)) - 300 / (141 / 100 : ℝ) ^ 3) * (u - 141 / 100) ≤
        150 / u ^ 2 + Real.pi * Real.exp (2 * u) := by
      have h1 : 150 / (141 / 100 : ℝ) ^ 2 - 300 / (141 / 100 : ℝ) ^ 3 * (u - 141 / 100) ≤ 150 / u ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 150)
        have hL : 150 * (1 / (141 / 100 : ℝ) ^ 2 - 2 * (u - 141 / 100) / (141 / 100 : ℝ) ^ 3) =
            150 / (141 / 100 : ℝ) ^ 2 - 300 / (141 / 100 : ℝ) ^ 3 * (u - 141 / 100) := by ring
        have hR : 150 * (1 / u ^ 2) = 150 / u ^ 2 := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
      linarith
    have hprod_nn : 0 ≤ (2 * Real.pi * Real.exp (2 * (141 / 100 : ℝ)) - 300 / (141 / 100 : ℝ) ^ 3) * (u - 141 / 100) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · rcases le_or_gt u (142 / 100) with hle2 | hgt2
    · have hinv : 150 / (142 / 100 : ℝ) ^ 2 ≤ 150 / u ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hu) (pow_le_pow_left₀ hu.le hle2 2)
      have hexp : Real.exp (2 * (141 / 100 : ℝ)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.pi_gt_d4]
    · have hinv := htan_inv (142 / 100) (by norm_num)
      have hexp := htan_exp (142 / 100)
      have hslope : 300 / (142 / 100 : ℝ) ^ 3 ≤ 2 * Real.pi * Real.exp (2 * (142 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d4]
      have hval : (127 : ℝ) ≤ 150 / (142 / 100 : ℝ) ^ 2 + Real.pi * Real.exp (2 * (142 / 100 : ℝ)) := by
        nlinarith [Real.pi_gt_d4]
      have hcomb : 150 / (142 / 100 : ℝ) ^ 2 + Real.pi * Real.exp (2 * (142 / 100 : ℝ)) +
          (2 * Real.pi * Real.exp (2 * (142 / 100 : ℝ)) - 300 / (142 / 100 : ℝ) ^ 3) * (u - 142 / 100) ≤
          150 / u ^ 2 + Real.pi * Real.exp (2 * u) := by
        have h1 : 150 / (142 / 100 : ℝ) ^ 2 - 300 / (142 / 100 : ℝ) ^ 3 * (u - 142 / 100) ≤ 150 / u ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 150)
          have hL : 150 * (1 / (142 / 100 : ℝ) ^ 2 - 2 * (u - 142 / 100) / (142 / 100 : ℝ) ^ 3) =
              150 / (142 / 100 : ℝ) ^ 2 - 300 / (142 / 100 : ℝ) ^ 3 * (u - 142 / 100) := by ring
          have hR : 150 * (1 / u ^ 2) = 150 / u ^ 2 := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
        linarith
      have hprod_nn : 0 ≤ (2 * Real.pi * Real.exp (2 * (142 / 100 : ℝ)) - 300 / (142 / 100 : ℝ) ^ 3) * (u - 142 / 100) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

/-- Helper: Cauchy–Schwarz on `Ioi 0` for nonneg weight `w`. -/
private theorem cs_Ioi_local {w f g : ℝ → ℝ}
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

/-- **MGF–IBP Exponential Lower Bound for `χ_{-4}`:**
    For any `n ≥ 1` and uniform curvature floor `c > 0` (`2n / u^2 + π e^{2u} ≥ c`),
    `(4n + 2) * √y_n * (1 - 4 / c) ≤ π * y_n * exp(2 √y_n)`. -/
theorem chi4_pi_y_exp_ge_mgf {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ u : ℝ, 0 < u → c ≤ 2 * (n : ℝ) / u ^ 2 + Real.pi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    let y := M (n + 1) / M n
    ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y * (1 - 4 / c) ≤ Real.pi * y * Real.exp (2 * Real.sqrt y) := by
  dsimp only
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 hlift
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
  let L1 : ℝ → ℝ := deriv L
  let L2 : ℝ → ℝ := iteratedDeriv 2 L
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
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
  have hint_pow_exp : ∀ (m : ℕ) (A : ℝ), IntegrableOn (fun u : ℝ => u ^ m * Real.exp (A * u) * chi4Phi u) (Set.Ioi 0) := fun m A => by
    obtain ⟨K, _, hK⟩ := hdom_all m A
    refine (hint_e.const_mul K).mono'
      ((((continuous_pow m).continuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hu0 m) (Real.exp_pos _).le) (hpos u hu0).le)]
    exact hK u hu0
  have hnegL1_le : ∀ u : ℝ, 0 ≤ u → -L1 u ≤ (Real.pi / 2) * Real.exp (2 * u) := fun u hu => by
    have hc_u := hchain_all.1 u (by linarith)
    have hbd := chi4_logDeriv2_bounds hu
    have hL1_eq : L1 u = (3 / 2 : ℝ) - 2 * charXVar 4 u +
        charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) := by
      simpa [L1, L, chi4Phi, charAlpha] using hc_u.2.2.1.deriv
    have h1R : (9 / 10 : ℝ) ≤ 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith [(abs_le.mp hbd.2.2.1).1]
    have h1R_pos : 0 < 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith
    have hdiv : -(1 / 2 : ℝ) ≤ charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) := by
      have h1 := (abs_le.mp hbd.2.2.2.1).1
      rw [le_div_iff₀ h1R_pos]; linarith
    have h2x : 2 * charXVar 4 u = (Real.pi / 2) * Real.exp (2 * u) := by unfold charXVar; norm_num; ring
    linarith
  have hL1_abs : ∀ u : ℝ, 0 ≤ u → |L1 u| ≤ 4 * Real.exp (2 * u) := fun u hu => by
    have h1 := (chi4_logDeriv2_sandwich hu).2.2
    have h2 := hnegL1_le u hu
    rw [abs_of_nonpos h1]; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
  have hint_L1 : IntegrableOn (fun u => u ^ (2 * n + 1) * L1 u * chi4Phi u) (Set.Ioi 0) := by
    obtain ⟨K, _, hK⟩ := hdom_all (2 * n + 1) 2
    refine (hint_e.const_mul (4 * K)).mono'
      ((((continuous_pow (2 * n + 1)).continuousOn.mul (hL1_cont.mono Set.Ioi_subset_Ici_self)).mul
        (hΦ_cont.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 _), abs_of_pos (hpos u hu0)]
    calc u ^ (2 * n + 1) * |L1 u| * chi4Phi u
        ≤ u ^ (2 * n + 1) * (4 * Real.exp (2 * u)) * chi4Phi u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL1_abs u hu0) (pow_nonneg hu0 _)) (hpos u hu0).le
      _ = 4 * (u ^ (2 * n + 1) * Real.exp (2 * u) * chi4Phi u) := by ring
      _ ≤ 4 * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hK u hu0) (by norm_num)
      _ = 4 * K * Real.exp (-u) := by ring
  have hsand := chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n
  have hMn_pos : 0 < M n := hsand.1
  have hy_pos : 0 < M (n + 1) / M n := hsand.2.1
  set y := M (n + 1) / M n
  have hint_pow0 : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ k * chi4Phi u) (Set.Ioi 0) := fun k => by
    simpa using hint_pow_exp k 0
  have hibp : ((2 * n + 1 : ℕ) : ℝ) * M n = ∫ u in Set.Ioi (0 : ℝ), (-u ^ (2 * n + 1) * L1 u) * chi4Phi u := by
    have h0 : (∫ u in Set.Ioi (0 : ℝ), (((2 * n + 1 : ℕ) : ℝ) * u ^ (2 * n) + u ^ (2 * n + 1) * L1 u) * chi4Phi u) = 0 := by
      refine integral_Ioi_eq_zero_of_hasDerivAt (F := fun u => u ^ (2 * n + 1) * chi4Phi u) (fun u hu => ?_) ?_ ?_ ?_
      · refine ((hasDerivAt_pow (2 * n + 1) u).mul (hΦ_d u (Set.mem_Ioi.mp hu).le)).congr_deriv ?_; push_cast; ring
      · exact IntegrableOn.congr_fun
          (((hint_pow0 (2 * n)).const_mul ((2 * n + 1 : ℕ) : ℝ)).add hint_L1)
          (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      · have hc0 : ContinuousAt (fun u : ℝ => u ^ (2 * n + 1) * chi4Phi u) 0 :=
          ((continuous_pow (2 * n + 1)).continuousAt).mul (hchain_all.1 0 (by norm_num)).2.1.continuousAt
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
      IntegrableOn.congr_fun hint_L1.neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi hrew,
      integral_sub ((hint_pow0 (2 * n)).const_mul _) hint_neg, integral_const_mul] at h0
    dsimp only [M]; linarith
  have hI_le : ((2 * n + 1 : ℕ) : ℝ) * M n ≤
      (Real.pi / 2) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * (u ^ (2 * n) * chi4Phi u) := by
    rw [hibp, ← integral_const_mul]
    have hint_neg : IntegrableOn (fun u => (-u ^ (2 * n + 1) * L1 u) * chi4Phi u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun hint_L1.neg (fun u _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
    have hint_rhs : IntegrableOn (fun u => (Real.pi / 2) * (u * Real.exp (2 * u) * (u ^ (2 * n) * chi4Phi u))) (Set.Ioi 0) :=
      (IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2) (fun u _ => by rw [pow_succ]; ring) measurableSet_Ioi).const_mul _
    refine setIntegral_mono_on hint_neg hint_rhs measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have h1 := hnegL1_le u hu0
    have h2 : (-u ^ (2 * n + 1) * L1 u) * chi4Phi u = (-L1 u) * (u ^ (2 * n + 1) * chi4Phi u) := by ring
    have h3 : (Real.pi / 2) * (u * Real.exp (2 * u) * (u ^ (2 * n) * chi4Phi u)) =
        ((Real.pi / 2) * Real.exp (2 * u)) * (u ^ (2 * n + 1) * chi4Phi u) := by rw [pow_succ]; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hu0 _) (hpos u hu0).le)
  let p : ℝ → ℝ := fun u => u ^ (2 * n) * chi4Phi u
  have hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u (Set.mem_Ioi.mp hu).le)
  have hcs := cs_Ioi_local (w := p) (f := fun u => u) (g := fun u => Real.exp (2 * u))
    (fun u hu => (hp_pos u hu).le)
    (IntegrableOn.congr_fun (by simpa using hint_pow_exp (2 * (n + 1)) 0)
      (fun u _ => by dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n + 1) 2)
      (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_pow_exp (2 * n) 4)
      (fun u _ => by
        dsimp only [p]; have he4 : Real.exp (2 * u) ^ 2 = Real.exp (4 * u) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [he4]; ring) measurableSet_Ioi)
  have hM1_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) = M (n + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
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
    have h2 := (chi4_logDeriv2_sandwich hu_pos.le).1
    dsimp only [ψ'']; linarith
  have hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0) :=
    (continuousOn_const.div ((continuous_pow 2).continuousOn) fun u hu => (sq_pos_of_pos (Set.mem_Ioi.mp hu)).ne').sub
      (hL2_cont.mono Set.Ioi_subset_Ici_self)
  obtain ⟨K0, _, hK0⟩ := hdom_all (2 * n) 5
  obtain ⟨K1, _, hK1⟩ := hdom_all (2 * n + 1) 5
  obtain ⟨K2, _, hK2⟩ := hdom_all (2 * n + 2) 5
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
  have hμ_le : (∫ u in Set.Ioi (0 : ℝ), u * p u) / M n ≤ Real.sqrt y := by
    have hcs1 := cs_Ioi_local (w := p) (f := fun _ => (1 : ℝ)) (g := fun u => u)
      (fun u hu => (hp_pos u hu).le)
      (by simpa [p] using hint_pow_exp (2 * n) 0)
      (IntegrableOn.congr_fun (by simpa using hint_pow_exp (2 * n + 1) 0)
        (fun u _ => by dsimp only [p]; rw [pow_succ]; ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun (by simpa using hint_pow_exp (2 * (n + 1)) 0)
        (fun u _ => by dsimp only [p]; rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring) measurableSet_Ioi)
    simp only [one_pow, one_mul] at hcs1
    rw [hM1_eq] at hcs1
    have hsq : ((∫ u in Set.Ioi (0 : ℝ), u * p u) / M n) ^ 2 ≤ y := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hMn_pos)]
      dsimp only [y]; rw [div_mul_eq_mul_div, le_div_iff₀ hMn_pos]; nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hZ4_le : (∫ u in Set.Ioi (0 : ℝ), Real.exp (4 * u) * p u) ≤ M n * Real.exp (4 * Real.sqrt y + 8 / c) := by
    refine hmgf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMn_pos.le)
    have h42 : (4 : ℝ) ^ 2 / (2 * c) = 8 / c := by ring
    rw [h42]; linarith
  have hsq_chain : (((2 * n + 1 : ℕ) : ℝ) * M n) ^ 2 ≤
      ((Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by
    have hnn : 0 ≤ ((2 * n + 1 : ℕ) : ℝ) * M n := by positivity
    have h1 : (((2 * n + 1 : ℕ) : ℝ) * M n) ^ 2 ≤
        (Real.pi / 2) ^ 2 * (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u) ^ 2 :=
      (pow_le_pow_left₀ hnn hI_le 2).trans_eq (mul_pow (Real.pi / 2) _ 2)
    have hM1y : M (n + 1) = y * M n := by dsimp only [y]; exact (div_mul_cancel₀ _ hMn_pos.ne').symm
    have hMn1_nn : 0 ≤ M (n + 1) := by rw [hM1y]; positivity
    have h2 : (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (2 * u) * p u) ^ 2 ≤
        M (n + 1) * (M n * Real.exp (4 * Real.sqrt y + 8 / c)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hZ4_le hMn1_nn)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.pi / 2)))
    refine h3.trans_eq ?_
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hexp2 : Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 = Real.exp (4 * Real.sqrt y + 8 / c) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hM1y]
    calc (Real.pi / 2) ^ 2 * (y * M n * (M n * Real.exp (4 * Real.sqrt y + 8 / c)))
        = (Real.pi / 2) ^ 2 * M n ^ 2 * Real.sqrt y ^ 2 * Real.exp (2 * Real.sqrt y + 4 / c) ^ 2 := by
          rw [hsqy, hexp2]; ring
      _ = (Real.pi / 2 * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) ^ 2 := by ring
  have hlin : ((2 * n + 1 : ℕ) : ℝ) * M n ≤
      (Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    nlinarith [show 0 ≤ ((2 * n + 1 : ℕ) : ℝ) * M n by positivity,
      show 0 ≤ (Real.pi / 2) * M n * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) by positivity]
  have hcancel : ((2 * n + 1 : ℕ) : ℝ) ≤ (Real.pi / 2) * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) := by
    have hdiv := div_le_div_of_nonneg_right hlin hMn_pos.le
    rw [mul_div_cancel_right₀ _ hMn_pos.ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hMn_pos.ne'])
  have h1m : 1 - 4 / c ≤ Real.exp (-(4 / c)) := by linarith [Real.add_one_le_exp (-(4 / c))]
  have hmul_sy : ((4 * n + 2 : ℕ) : ℝ) * Real.sqrt y * Real.exp (-(4 / c)) ≤
      Real.pi * y * Real.exp (2 * Real.sqrt y) := by
    have h42 : ((4 * n + 2 : ℕ) : ℝ) = 2 * ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h42]
    have hstep := mul_le_mul_of_nonneg_right hcancel (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt y * Real.exp (-(4 / c)))
    refine (by linarith : 2 * ((2 * n + 1 : ℕ) : ℝ) * Real.sqrt y * Real.exp (-(4 / c)) ≤
        (Real.pi / 2 * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c)) * (2 * Real.sqrt y * Real.exp (-(4 / c)))).trans_eq ?_
    have hec : Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c)) = Real.exp (2 * Real.sqrt y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    calc Real.pi / 2 * Real.sqrt y * Real.exp (2 * Real.sqrt y + 4 / c) * (2 * Real.sqrt y * Real.exp (-(4 / c)))
        = Real.pi * (Real.sqrt y * Real.sqrt y) * (Real.exp (2 * Real.sqrt y + 4 / c) * Real.exp (-(4 / c))) := by ring
      _ = Real.pi * y * Real.exp (2 * Real.sqrt y) := by rw [hsqy, hec]
  exact (mul_le_mul_of_nonneg_left h1m (by positivity)).trans hmul_sy

/-- Monotonicity of moment ratios `y_n = M_{n+1}/M_n` and unconditional floor `√y_n ≥ 193/100` for all `n ≥ 75`. -/
theorem chi4_y_mono_and_ge_193 {n : ℕ} (hn : 75 ≤ n) :
    let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
    (193 / 100 : ℝ) ≤ Real.sqrt (M (n + 1) / M n) ∧
    M (n + 1) / M n ≤ M (n + 2) / M (n + 1) := by
  dsimp only
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u
  have hmono_step : ∀ k : ℕ, M (k + 1) / M k ≤ M (k + 2) / M (k + 1) := fun k => by
    have hs := chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich k
    have hMk : 0 < M k := hs.1
    have hMk1 : 0 < M (k + 1) := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich (k + 1)).1
    have hcr := hs.2.2.1
    have hpos_cr : 0 < 4 / (((2 * k + 1 : ℕ) : ℝ) + ((4 * k + 4 : ℕ) : ℝ) * Real.sqrt (M (k + 1) / M k) +
        5 * (M (k + 1) / M k)) := by positivity
    have hge1 : 1 ≤ M k * M (k + 2) / M (k + 1) ^ 2 := by linarith
    rw [div_le_div_iff₀ hMk hMk1]
    rw [le_div_iff₀ (sq_pos_of_pos hMk1)] at hge1; nlinarith
  have hmono_all : ∀ {a b : ℕ}, a ≤ b → M (a + 1) / M a ≤ M (b + 1) / M b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hmono_step m)
  refine ⟨?_, hmono_step n⟩
  have h75_le : M 76 / M 75 ≤ M (n + 1) / M n := hmono_all hn
  refine le_trans ?_ (Real.sqrt_le_sqrt h75_le)
  set y75 := M 76 / M 75
  have hy75_pos : 0 < y75 := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich 75).2.1
  have hsy_pos : 0 < Real.sqrt y75 := Real.sqrt_pos.mpr hy75_pos
  have hmgf := chi4_pi_y_exp_ge_mgf (n := 75) (by norm_num) (c := 127) (by norm_num)
    (fun u hu => chi4_curvature_ge_127 le_rfl hu)
  dsimp only at hmgf
  have hdiv : ((4 * 75 + 2 : ℕ) : ℝ) * (1 - 4 / 127) ≤ Real.pi * Real.sqrt y75 * Real.exp (2 * Real.sqrt y75) := by
    have h1 : Real.pi * y75 * Real.exp (2 * Real.sqrt y75) =
        (Real.pi * Real.sqrt y75 * Real.exp (2 * Real.sqrt y75)) * Real.sqrt y75 := by
      have hsq : Real.sqrt y75 * Real.sqrt y75 = y75 := Real.mul_self_sqrt hy75_pos.le
      linear_combination Real.pi * Real.exp (2 * Real.sqrt y75) * hsq.symm
    rw [h1] at hmgf
    have hmul : ((4 * 75 + 2 : ℕ) : ℝ) * (1 - 4 / 127) * Real.sqrt y75 ≤
        (Real.pi * Real.sqrt y75 * Real.exp (2 * Real.sqrt y75)) * Real.sqrt y75 := by linarith
    exact le_of_mul_le_mul_right hmul hsy_pos
  by_contra hlt
  push Not at hlt
  have he386 : Real.exp (2 * (193 / 100 : ℝ)) ≤ 476 / 10 := by
    have hbd := Real.exp_bound (x := (965 / 1000 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 8) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hbd
    have h1 := (abs_le.mp hbd).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 965 / 1000)] at h1; norm_num at h1
    have h4 : Real.exp (2 * (193 / 100 : ℝ)) = (Real.exp (965 / 1000 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (965 / 1000) ≤ 2625 / 1000) 4).trans (by norm_num)
  have he_lt : Real.exp (2 * Real.sqrt y75) ≤ 476 / 10 :=
    (Real.exp_le_exp.mpr (by linarith)).trans he386
  have hpi_le : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hub : Real.pi * Real.sqrt y75 * Real.exp (2 * Real.sqrt y75) ≤
      (31416 / 10000 : ℝ) * (193 / 100) * (476 / 10) :=
    mul_le_mul (mul_le_mul hpi_le hlt.le hsy_pos.le (by norm_num)) he_lt (Real.exp_pos _).le (by norm_num)
  norm_num at hdiv hub; linarith

end

#print axioms chi4_curvature_ge_6sqrt
#print axioms chi4_curvature_ge_127
#print axioms chi4_pi_y_exp_ge_mgf
#print axioms chi4_y_mono_and_ge_193

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4MGFExponentialLowerBound
