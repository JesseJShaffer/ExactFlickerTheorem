module

public import RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
public import RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
public import RiemannHypothesis.Research.DirichletCharTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope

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

@[expose] public section

-- ============================================================================
-- SECTION 1: `χ_{-4}` LOG-DERIVATIVE TWO-SIDED SANDWICH ON `[0, ∞)`
-- ============================================================================

private theorem summable_exp_neg_charAShift_chi4 {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * charAShift k)) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4 * c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeo
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [(charAShift_props k).2.1])

private theorem exp_neg_three_le_inv20 : Real.exp (-3) ≤ 1 / 20 := by
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      one_pow, div_one, zero_add] at hs
    norm_num at hs; linarith
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
  nlinarith [exp_two_ge_738, Real.exp_pos 1]

private theorem exp_neg_48_le_inv100 : Real.exp (-(48 / 10 : ℝ)) ≤ 1 / 100 := by
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_738]
  have h8 : (2 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one, zero_add] at hs
    norm_num at hs; linarith
  rw [show (48 / 10 : ℝ) = 4 + 4 / 5 by norm_num, Real.exp_add]; nlinarith

private theorem exp_neg_628_le_inv500 : Real.exp (-(628 / 100 : ℝ)) ≤ 1 / 500 := by
  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
  have h6 : (400 : ℝ) ≤ Real.exp 6 := by
    have h4 : (544 / 10 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_738]
    rw [show (6 : ℝ) = 4 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_738]
  have hf : (128 / 100 : ℝ) ≤ Real.exp (28 / 100 : ℝ) := by linarith [Real.add_one_le_exp (28 / 100 : ℝ)]
  rw [show (628 / 100 : ℝ) = 6 + 28 / 100 by norm_num, Real.exp_add]; nlinarith

theorem chi4_one_add_R_pos_all {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    0 < 1 + charRSeries 4 chi4Z .odd1 0 u := by
  have hlift := char4_char8_primitive_and_lifts.1.2.2.2
  have habs := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have hx : 3 / 5 < charXVar 4 u := by
    unfold charXVar
    have he : (4 / 5 : ℝ) < Real.exp (2 * u) := by
      have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      exact h1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    nlinarith [Real.pi_gt_d4]
  obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := charRTerm_local_bound (by norm_num) hlift .odd1 0 hu
  have hsum : Summable (fun k => charRTerm 4 chi4Z .odd1 0 k u) :=
    Summable.of_norm_bounded ((summable_exp_neg_charAShift_chi4 hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  have hsplit : charRSeries 4 chi4Z .odd1 0 u = ∑' m : ℕ, charRTerm 4 chi4Z .odd1 0 (m + 1) u := by
    unfold charRSeries; rw [hsum.tsum_eq_zero_add]
    have h0 : charRTerm 4 chi4Z .odd1 0 0 u = 0 := by
      unfold charRTerm; rw [show chi4Z ((0 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    rw [h0, zero_add]
  have hterm : ∀ m : ℕ, ‖charRTerm 4 chi4Z .odd1 0 (m + 1) u‖ ≤ 3 * (1 / 100 : ℝ) * ((1 / 2 : ℝ)) ^ m := fun m => by
    unfold charRTerm; simp only [polyaEPoly]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, mul_one, abs_of_pos (Real.exp_pos _)]
    have hχ : |(chi4Z ((m + 1 + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := habs _
    have ha : 8 + 6 * (m : ℝ) ≤ charAShift (m + 1) := by
      unfold charAShift; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hw : |charWeight .odd1 (m + 1 + 2)| ≤ 3 * Real.exp (m : ℝ) := by
      unfold charWeight; rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have := Real.add_one_le_exp (m : ℝ); push_cast; nlinarith
    have he : Real.exp (-(charAShift (m + 1) * charXVar 4 u)) ≤ (1 / 100 : ℝ) * Real.exp (-3 * (m : ℝ)) := by
      have h1 : Real.exp (-(charAShift (m + 1) * charXVar 4 u)) ≤ Real.exp (-(48 / 10 : ℝ)) * Real.exp (-3 * (m : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      exact h1.trans (mul_le_mul_of_nonneg_right exp_neg_48_le_inv100 (Real.exp_pos _).le)
    have hprod : Real.exp (m : ℝ) * Real.exp (-3 * (m : ℝ)) ≤ ((1 / 2 : ℝ)) ^ m := by
      rw [← Real.exp_add, show (m : ℝ) + -3 * (m : ℝ) = (m : ℝ) * (-2) by ring, Real.exp_natCast_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [exp_two_ge_738])
    calc |(chi4Z ((m + 1 + 2 : ℕ) : ℤ) : ℝ)| * |charWeight .odd1 (m + 1 + 2)| *
            Real.exp (-(charAShift (m + 1) * charXVar 4 u))
        ≤ 1 * (3 * Real.exp (m : ℝ)) * ((1 / 100 : ℝ) * Real.exp (-3 * (m : ℝ))) :=
          mul_le_mul (mul_le_mul hχ hw (abs_nonneg _) zero_le_one) he (Real.exp_pos _).le (by positivity)
      _ = 3 * (1 / 100 : ℝ) * (Real.exp (m : ℝ) * Real.exp (-3 * (m : ℝ))) := by ring
      _ ≤ 3 * (1 / 100 : ℝ) * ((1 / 2 : ℝ)) ^ m := mul_le_mul_of_nonneg_left hprod (by norm_num)
  have hgeo : Summable (fun m : ℕ => 3 * (1 / 100 : ℝ) * ((1 / 2 : ℝ)) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hR_le : |charRSeries 4 chi4Z .odd1 0 u| ≤ 1 / 10 := by
    rw [hsplit, ← Real.norm_eq_abs]
    have h1 := norm_tsum_le_tsum_norm (((summable_nat_add_iff 1).mpr hsum).norm)
    have h2 := Summable.tsum_le_tsum hterm (((summable_nat_add_iff 1).mpr hsum).norm) hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h2
    linarith
  linarith [(abs_le.mp hR_le).1]

private theorem pow_three_mul_exp_neg_half {z : ℝ} (hz : 0 ≤ z) :
    z ^ 3 * Real.exp (-(z / 2)) ≤ 48 := by
  have h1 := Real.pow_div_factorial_le_exp (z / 2) (by linarith) 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac, div_pow] at h1
  have h2 : z ^ 3 ≤ 48 * Real.exp (z / 2) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith

/-- Detailed two-sided log-derivative and `R_0, R_1, R_2` perturbation bounds for `χ_{-4}` on `[0, ∞)`. -/
theorem chi4_logDeriv2_bounds {u : ℝ} (hu : 0 ≤ u) :
    let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
    Real.pi * Real.exp (2 * u) ≤ -iteratedDeriv 2 L u ∧
    -iteratedDeriv 2 L u ≤ 2 * (-deriv L u) + 5 ∧
    |charRSeries 4 chi4Z .odd1 0 u| ≤ 1 / 10 ∧
    |charRSeries 4 chi4Z .odd1 1 u| ≤ 1 / 5 ∧
    |charRSeries 4 chi4Z .odd1 2 u| ≤ 1 := by
  dsimp only
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hlift : IsRealCharLift 4 char4C chi4Z := h4.2.2.2.1
  have habs := (isRealCharLift_props (by norm_num) hlift).2.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 hlift
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  have hu_gt : -(1 / 10 : ℝ) < u := by linarith
  have hx_ge : (785 / 1000 : ℝ) < charXVar 4 u := by
    unfold charXVar; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  set x := charXVar 4 u
  set z1 := 8 * x
  have hz1_ge : (628 / 100 : ℝ) ≤ z1 := by dsimp only [z1]; linarith
  have hez1 : Real.exp (-z1) ≤ 1 / 500 := (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_628_le_inv500
  have hez1_half : Real.exp (-(z1 / 2)) ≤ 1 / 20 := (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_three_le_inv20
  have he5x : Real.exp (-5 * x) ≤ 1 / 20 := (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_three_le_inv20
  have hsum_j : ∀ j : ℕ, Summable (fun k => charRTerm 4 chi4Z .odd1 j k u) := fun j => by
    obtain ⟨r, c₀, M, hr, hc₀, _, _, hbd⟩ := charRTerm_local_bound (by norm_num) hlift .odd1 j hu_gt
    exact Summable.of_norm_bounded ((summable_exp_neg_charAShift_chi4 hc₀).mul_left M)
      (fun k => hbd k u (Metric.mem_ball_self hr))
  have hsplit3 : ∀ j : ℕ, charRSeries 4 chi4Z .odd1 j u =
      charRTerm 4 chi4Z .odd1 j 1 u + ∑' m : ℕ, charRTerm 4 chi4Z .odd1 j (m + 3) u := fun j => by
    unfold charRSeries; rw [← (hsum_j j).sum_add_tsum_nat_add 3]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : charRTerm 4 chi4Z .odd1 j 0 u = 0 := by
      unfold charRTerm; rw [show chi4Z ((0 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    have h2 : charRTerm 4 chi4Z .odd1 j 2 u = 0 := by
      unfold charRTerm; rw [show chi4Z ((2 + 2 : ℕ) : ℤ) = 0 from rfl]; simp
    rw [h0, h2]; ring
  have htail_bd : ∀ j : ℕ, j ≤ 2 → |∑' m : ℕ, charRTerm 4 chi4Z .odd1 j (m + 3) u| ≤ 7 * Real.exp (-z1) := fun j hj => by
    have hterm : ∀ m : ℕ, ‖charRTerm 4 chi4Z .odd1 j (m + 3) u‖ ≤
        (125 * (1 / 20 : ℝ) * Real.exp (-z1)) * ((1 / 20 : ℝ)) ^ m := fun m => by
      set a := charAShift (m + 3)
      set z := a * x
      have ha_ge : 24 + 10 * (m : ℝ) ≤ a := by
        dsimp only [a]; unfold charAShift; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hz_ge : 3 * z1 + 10 * x * (m : ℝ) ≤ z := by
        dsimp only [z, z1]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hz1_pos : 1 ≤ z := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hw_le : ((m + 3 + 2 : ℕ) : ℝ) ≤ a / 2 := by
        dsimp only [a]; unfold charAShift; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hw_z : ((m + 3 + 2 : ℕ) : ℝ) ≤ z / (2 * x) := by
        rw [le_div_iff₀ (by positivity)]; dsimp only [z]; nlinarith
      have hE : |polyaEPoly j z| ≤ 4 * z ^ 2 := by
        rcases j with _ | _ | _ | j'
        · simp only [polyaEPoly]; rw [abs_one]; nlinarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
        · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
        · exfalso; linarith
      have hsplitE : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_rest : Real.exp (-(z / 2)) ≤ Real.exp (-z1) * (1 / 20 : ℝ) * ((1 / 20 : ℝ)) ^ m := by
        have h1 : Real.exp (-(z / 2)) ≤ Real.exp (-z1) * Real.exp (-(z1 / 2)) * Real.exp (-5 * x * (m : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hm_pow : Real.exp (-5 * x * (m : ℝ)) ≤ ((1 / 20 : ℝ)) ^ m := by
          rw [mul_comm, Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he5x m
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hez1_half (Real.exp_pos _).le) hm_pow (Real.exp_pos _).le (by positivity))
      unfold charRTerm charWeight
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 3 + 2)), abs_of_pos (Real.exp_pos _)]
      have hχ : |(chi4Z ((m + 3 + 2 : ℕ) : ℤ) : ℝ)| ≤ 1 := habs _
      have h96x : 96 / x ≤ 125 := by rw [div_le_iff₀ (by linarith)]; linarith
      calc |(chi4Z ((m + 3 + 2 : ℕ) : ℤ) : ℝ)| * ((m + 3 + 2 : ℕ) : ℝ) * |polyaEPoly j z| * Real.exp (-z)
          ≤ 1 * (z / (2 * x)) * (4 * z ^ 2) * Real.exp (-z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hχ hw_z (Nat.cast_nonneg _) zero_le_one) hE (abs_nonneg _) (by positivity)) (Real.exp_pos _).le
        _ = (2 / x) * (z ^ 3 * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by rw [hsplitE]; ring
        _ ≤ (2 / x) * 48 * (Real.exp (-z1) * (1 / 20 : ℝ) * ((1 / 20 : ℝ)) ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_three_mul_exp_neg_half (by linarith)) (by positivity)) he_rest (Real.exp_pos _).le (by positivity)
        _ = (96 / x) * (1 / 20 : ℝ) * Real.exp (-z1) * ((1 / 20 : ℝ)) ^ m := by ring
        _ ≤ (125 * (1 / 20 : ℝ) * Real.exp (-z1)) * ((1 / 20 : ℝ)) ^ m := by gcongr
    have hgeo : Summable (fun m : ℕ => (125 * (1 / 20 : ℝ) * Real.exp (-z1)) * ((1 / 20 : ℝ)) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (((summable_nat_add_iff 3).mpr (hsum_j j)).norm)).trans ?_
    refine (Summable.tsum_le_tsum hterm (((summable_nat_add_iff 3).mpr (hsum_j j)).norm) hgeo).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    nlinarith [Real.exp_pos (-z1)]
  have ha1 : charAShift 1 = 8 := by unfold charAShift; norm_num
  have hχ3 : chi4Z ((1 + 2 : ℕ) : ℤ) = -1 := rfl
  have hR2_le0 : charRSeries 4 chi4Z .odd1 2 u ≤ 0 := by
    rw [hsplit3 2]
    have ht1 : charRTerm 4 chi4Z .odd1 2 1 u = -3 * (4 * z1 ^ 2 - 4 * z1) * Real.exp (-z1) := by
      unfold charRTerm charWeight polyaEPoly; rw [ha1, hχ3]; dsimp only [z1, x]; push_cast; ring
    have hneg : -3 * (4 * z1 ^ 2 - 4 * z1) * Real.exp (-z1) ≤ -360 * Real.exp (-z1) := by
      have : 120 ≤ 4 * z1 ^ 2 - 4 * z1 := by nlinarith
      nlinarith [Real.exp_pos (-z1)]
    have htb := (abs_le.mp (htail_bd 2 le_rfl)).2
    rw [ht1]; linarith [Real.exp_pos (-z1)]
  have hR0_abs : |charRSeries 4 chi4Z .odd1 0 u| ≤ 1 / 10 := by
    rw [hsplit3 0]
    have ht1 : |charRTerm 4 chi4Z .odd1 0 1 u| = 3 * Real.exp (-z1) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [ha1, hχ3]
      have harg : ((-1 : ℤ) : ℝ) * ((1 + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ 0 * 1 * Real.exp (-(8 * charXVar 4 u)) =
          -(3 * Real.exp (-z1)) := by dsimp only [z1, x]; push_cast; ring
      rw [harg, abs_neg, abs_of_pos (by positivity)]
    have htb := htail_bd 0 (by norm_num)
    exact (abs_add_le _ _).trans (by rw [ht1]; linarith)
  have hR1_abs : |charRSeries 4 chi4Z .odd1 1 u| ≤ 1 / 5 := by
    rw [hsplit3 1]
    have ht1 : |charRTerm 4 chi4Z .odd1 1 1 u| = 6 * (z1 * Real.exp (-z1)) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [ha1, hχ3]
      have harg : (-1 : ℝ) * 3 * (-1 : ℝ) ^ 1 * (2 * (8 * charXVar 4 u)) * Real.exp (-(8 * charXVar 4 u)) =
          6 * (z1 * Real.exp (-z1)) := by dsimp only [z1, x]; ring
      push_cast; rw [harg, abs_of_pos (by dsimp only [z1]; positivity)]
    have hze : z1 * Real.exp (-z1) ≤ (628 / 100 : ℝ) * (1 / 500) := by
      have hanti := pow_mul_exp_neg_antitone 1 (by norm_num : ((1 : ℕ) : ℝ) ≤ 628 / 100) hz1_ge
      simp only [pow_one] at hanti
      exact hanti.trans (mul_le_mul_of_nonneg_left exp_neg_628_le_inv500 (by norm_num))
    have htb := htail_bd 1 (by norm_num)
    exact (abs_add_le _ _).trans (by rw [ht1]; linarith)
  have hR2_abs : |charRSeries 4 chi4Z .odd1 2 u| ≤ 1 := by
    rw [hsplit3 2]
    have ht1 : |charRTerm 4 chi4Z .odd1 2 1 u| ≤ 12 * (z1 ^ 2 * Real.exp (-z1)) := by
      unfold charRTerm charWeight; simp only [polyaEPoly]; rw [ha1, hχ3]
      have harg : (-1 : ℝ) * 3 * (-1 : ℝ) ^ 2 * (4 * (8 * charXVar 4 u) ^ 2 - 4 * (8 * charXVar 4 u)) *
          Real.exp (-(8 * charXVar 4 u)) = -(3 * (4 * z1 ^ 2 - 4 * z1) * Real.exp (-z1)) := by dsimp only [z1, x]; ring
      have hpos_p : 0 ≤ 4 * z1 ^ 2 - 4 * z1 := by nlinarith
      push_cast; rw [harg, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      nlinarith [Real.exp_pos (-z1)]
    have hze : z1 ^ 2 * Real.exp (-z1) ≤ (628 / 100 : ℝ) ^ 2 * (1 / 500) := by
      have hanti := pow_mul_exp_neg_antitone 2 (by norm_num : ((2 : ℕ) : ℝ) ≤ 628 / 100) hz1_ge
      exact hanti.trans (mul_le_mul_of_nonneg_left exp_neg_628_le_inv500 (by norm_num))
    have htb := htail_bd 2 (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hc_u := hchain_all.1 u hu_gt
  have hL1_eq : deriv (fun t => Real.log (chi4Phi t)) u =
      (3 / 2 : ℝ) - 2 * x + charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u) := by
    change deriv (fun t => Real.log (charPolyaKernel 4 chi4Z .odd1 t)) u = _
    exact hc_u.2.2.1.deriv
  have hL2_eq : iteratedDeriv 2 (fun t => Real.log (chi4Phi t)) u =
      -4 * x + (charRSeries 4 chi4Z .odd1 2 u * (1 + charRSeries 4 chi4Z .odd1 0 u) -
        charRSeries 4 chi4Z .odd1 1 u ^ 2) / (1 + charRSeries 4 chi4Z .odd1 0 u) ^ 2 := hc_u.2.2.2.2.1
  have h4x_eq : 4 * x = Real.pi * Real.exp (2 * u) := by dsimp only [x]; unfold charXVar; ring
  have h1R_ge : (9 / 10 : ℝ) ≤ 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith [(abs_le.mp hR0_abs).1]
  have h1R_pos : 0 < 1 + charRSeries 4 chi4Z .odd1 0 u := by linarith
  have hlow : Real.pi * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (chi4Phi t)) u := by
    rw [hL2_eq, ← h4x_eq]
    have hnum_np : charRSeries 4 chi4Z .odd1 2 u * (1 + charRSeries 4 chi4Z .odd1 0 u) -
        charRSeries 4 chi4Z .odd1 1 u ^ 2 ≤ 0 := by nlinarith [sq_nonneg (charRSeries 4 chi4Z .odd1 1 u)]
    have hdiv_np := div_nonpos_of_nonpos_of_nonneg hnum_np (sq_nonneg (1 + charRSeries 4 chi4Z .odd1 0 u))
    linarith
  have hup : -iteratedDeriv 2 (fun t => Real.log (chi4Phi t)) u ≤ 2 * (-deriv (fun t => Real.log (chi4Phi t)) u) + 5 := by
    rw [hL2_eq, hL1_eq]
    have hdiff : -(-4 * x + (charRSeries 4 chi4Z .odd1 2 u * (1 + charRSeries 4 chi4Z .odd1 0 u) -
          charRSeries 4 chi4Z .odd1 1 u ^ 2) / (1 + charRSeries 4 chi4Z .odd1 0 u) ^ 2) -
        2 * -((3 / 2 : ℝ) - 2 * x + charRSeries 4 chi4Z .odd1 1 u / (1 + charRSeries 4 chi4Z .odd1 0 u)) =
        3 + (2 * charRSeries 4 chi4Z .odd1 1 u - charRSeries 4 chi4Z .odd1 2 u) / (1 + charRSeries 4 chi4Z .odd1 0 u) +
          charRSeries 4 chi4Z .odd1 1 u ^ 2 / (1 + charRSeries 4 chi4Z .odd1 0 u) ^ 2 := by
      field_simp [h1R_pos.ne']; ring
    have ht1 : (2 * charRSeries 4 chi4Z .odd1 1 u - charRSeries 4 chi4Z .odd1 2 u) /
        (1 + charRSeries 4 chi4Z .odd1 0 u) ≤ (7 / 5 : ℝ) / (9 / 10) := by
      have hnum : 2 * charRSeries 4 chi4Z .odd1 1 u - charRSeries 4 chi4Z .odd1 2 u ≤ 7 / 5 := by
        linarith [(abs_le.mp hR1_abs).2, (abs_le.mp hR2_abs).1]
      exact (div_le_div_of_nonneg_right hnum h1R_pos.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1R_ge)
    have ht2 : charRSeries 4 chi4Z .odd1 1 u ^ 2 / (1 + charRSeries 4 chi4Z .odd1 0 u) ^ 2 ≤ (1 / 25 : ℝ) / (81 / 100) := by
      have hsq : charRSeries 4 chi4Z .odd1 1 u ^ 2 ≤ 1 / 25 := by have := abs_le.mp hR1_abs; nlinarith
      exact (div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith))
    linarith
  exact ⟨hlow, hup, hR0_abs, hR1_abs, hR2_abs⟩

/-- **Pointwise Two-Sided Log-Derivative Sandwich for `χ_{-4}` on `[0, ∞)`:**
    `π e^{2u} ≤ -L''(u) ≤ 2 (-L'(u)) + 5` and `L'(u) ≤ 0` for all `u ≥ 0`. -/
theorem chi4_logDeriv2_sandwich {u : ℝ} (hu : 0 ≤ u) :
    let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
    Real.pi * Real.exp (2 * u) ≤ -iteratedDeriv 2 L u ∧
    -iteratedDeriv 2 L u ≤ 2 * (-deriv L u) + 5 ∧
    deriv L u ≤ 0 := by
  dsimp only
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  have hbd := chi4_logDeriv2_bounds hu
  have hL1_anti : AntitoneOn (deriv (fun s => Real.log (chi4Phi s))) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun s hs =>
        (hchain_all.1 s (by linarith [Set.mem_Ici.mp hs])).2.2.2.1.continuousAt)
      (fun s hs =>
        (hchain_all.1 s (by linarith [show (0 : ℝ) < s by simpa [interior_Ici] using hs])).2.2.2.1.differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hd_eq : deriv (deriv (fun t => Real.log (chi4Phi t))) s =
            iteratedDeriv 2 (fun t => Real.log (chi4Phi t)) s := (hchain_all.1 s (by linarith)).2.2.2.1.deriv
        rw [hd_eq]
        have hlo := (chi4_logDeriv2_bounds hs0).1
        have hpe : 0 < Real.pi * Real.exp (2 * s) := mul_pos Real.pi_pos (Real.exp_pos _)
        linarith
  exact ⟨hbd.1, hbd.2.1, (hL1_anti (le_refl (0 : ℝ)) hu hu).trans_eq hchain_all.2.1⟩

-- ============================================================================
-- SECTION 2: BRASCAMP–LIEB CURVATURE ENVELOPE `g_M''(y) ≤ 2/M + 1/(2√M)`
-- ============================================================================

/-- Self-contained derivative `HasDerivAt Real.sqrt (1 / (2 * √y)) y` for `y > 0`. -/
private theorem hasDerivAt_real_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ => (Real.sqrt (y + t) + Real.sqrt y)⁻¹) (𝓝[≠] 0) (𝓝 (1 / (2 * Real.sqrt y))) := by
    have hcont : ContinuousAt (fun t : ℝ => (Real.sqrt (y + t) + Real.sqrt y)⁻¹) 0 :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add continuous_const).continuousAt.inv₀
        (by simp; linarith)
    have hval : (Real.sqrt (y + 0) + Real.sqrt y)⁻¹ = 1 / (2 * Real.sqrt y) := by
      rw [add_zero, one_div]; congr 1; ring
    exact hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show -(y / 2) < 0 by linarith)),
    self_mem_nhdsWithin] with t ht hne
  have hyt : 0 < y + t := by linarith [Set.mem_Ioi.mp ht]
  have hden : 0 < Real.sqrt (y + t) + Real.sqrt y := add_pos (Real.sqrt_pos.mpr hyt) hs_pos
  have hdiff : (Real.sqrt (y + t) - Real.sqrt y) * (Real.sqrt (y + t) + Real.sqrt y) = t := by
    have h1 := Real.sq_sqrt hyt.le; have h2 := Real.sq_sqrt hy.le; nlinarith
  rw [smul_eq_mul, inv_eq_one_div]
  have hne0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
  field_simp [hne0, hden.ne']; linarith

/-- Brascamp–Lieb envelope `g_M(y) = y^2 / (M + π y e^{2√y})` (`M = 2n`). -/
noncomputable def chi4BLFunction (M y : ℝ) : ℝ :=
  y ^ 2 / (M + Real.pi * y * Real.exp (2 * Real.sqrt y))

/-- Exact first derivative `g_M'(y) = y (2M + (1 - √y) X) / (M + X)^2`. -/
noncomputable def chi4BLFunctionDeriv (M y : ℝ) : ℝ :=
  let s := Real.sqrt y
  let X := Real.pi * y * Real.exp (2 * s)
  y * (2 * M + (1 - s) * X) / (M + X) ^ 2

/-- Exact second derivative `g_M''(y) = (2M^2 - (s^2 + 11s/2) M X + (s^2 - 3s/2) X^2) / (M + X)^3`. -/
noncomputable def chi4BLFunctionDeriv2 (M y : ℝ) : ℝ :=
  let s := Real.sqrt y
  let X := Real.pi * y * Real.exp (2 * s)
  (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3

/-- Exact 1st and 2nd derivatives of `chi4BLFunction M` on `y > 0` with uniform upper curvature bound
    `g_M''(y) ≤ 2 / M + 1 / (2 √M)`. -/
theorem chi4BLFunction_deriv2_le {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (chi4BLFunction M) (chi4BLFunctionDeriv M y) y ∧
    HasDerivAt (chi4BLFunctionDeriv M) (chi4BLFunctionDeriv2 M y) y ∧
    chi4BLFunctionDeriv2 M y ≤ 2 / M + 1 / (2 * Real.sqrt M) := by
  set s := Real.sqrt y
  set e := Real.exp (2 * s)
  set X := Real.pi * y * e
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s ^ 2 = y := Real.sq_sqrt hy.le
  have he_pos : 0 < e := Real.exp_pos _
  have hX_pos : 0 < X := by positivity
  have hD_pos : 0 < M + X := by linarith
  have hds : HasDerivAt Real.sqrt (1 / (2 * s)) y := hasDerivAt_real_sqrt hy
  have hde : HasDerivAt (fun t => Real.exp (2 * Real.sqrt t)) (e / s) y := by
    refine ((hds.const_mul 2).exp).congr_deriv ?_
    change Real.exp (2 * s) * (2 * (1 / (2 * s))) = e / s
    dsimp only [e]; field_simp [hs_pos.ne']
  have hdX : HasDerivAt (fun t => Real.pi * t * Real.exp (2 * Real.sqrt t)) (X * (1 + s) / y) y := by
    have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    refine (h1.mul hde).congr_deriv ?_
    change Real.pi * e + Real.pi * y * (e / s) = X * (1 + s) / y
    dsimp only [X]; field_simp [hs_pos.ne', hy.ne']; rw [← hs2]; ring
  have hdD : HasDerivAt (fun t => M + Real.pi * t * Real.exp (2 * Real.sqrt t)) (X * (1 + s) / y) y := by
    simpa using hdX.const_add M
  have hd1 : HasDerivAt (chi4BLFunction M) (chi4BLFunctionDeriv M y) y := by
    unfold chi4BLFunction chi4BLFunctionDeriv
    refine ((hasDerivAt_pow 2 y).div hdD hD_pos.ne').congr_deriv ?_
    change ((2 : ℝ) * y ^ 1 * (M + X) - y ^ 2 * (X * (1 + s) / y)) / (M + X) ^ 2 =
      y * (2 * M + (1 - s) * X) / (M + X) ^ 2
    field_simp [hD_pos.ne', hy.ne']; ring
  have hd2 : HasDerivAt (chi4BLFunctionDeriv M) (chi4BLFunctionDeriv2 M y) y := by
    unfold chi4BLFunctionDeriv chi4BLFunctionDeriv2
    have hd_num : HasDerivAt (fun t => t * (2 * M + (1 - Real.sqrt t) * (Real.pi * t * Real.exp (2 * Real.sqrt t))))
        (2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X) y := by
      have h1ms : HasDerivAt (fun t => 1 - Real.sqrt t) (-(1 / (2 * s))) y := by
        simpa using hds.const_sub 1
      have hterm : HasDerivAt (fun t => 2 * M + (1 - Real.sqrt t) * (Real.pi * t * Real.exp (2 * Real.sqrt t)))
          (-(1 / (2 * s)) * X + (1 - s) * (X * (1 + s) / y)) y := by
        simpa [X, e, s] using (h1ms.mul hdX).const_add (2 * M)
      refine ((hasDerivAt_id y).mul hterm).congr_deriv ?_
      change 1 * (2 * M + (1 - s) * X) + y * (-(1 / (2 * s)) * X + (1 - s) * (X * (1 + s) / y)) =
        2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X
      field_simp [hs_pos.ne', hy.ne']; rw [← hs2]; ring
    have hd_den : HasDerivAt (fun t => (M + Real.pi * t * Real.exp (2 * Real.sqrt t)) ^ 2)
        (2 * (M + X) * (X * (1 + s) / y)) y := by
      refine (hdD.pow 2).congr_deriv ?_
      change (2 : ℝ) * (M + X) ^ 1 * (X * (1 + s) / y) = _; ring
    refine (hd_num.div hd_den (sq_pos_of_pos hD_pos).ne').congr_deriv ?_
    change ((2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X) * (M + X) ^ 2 -
        (y * (2 * M + (1 - s) * X)) * (2 * (M + X) * (X * (1 + s) / y))) / ((M + X) ^ 2) ^ 2 =
      (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
    field_simp [hD_pos.ne', hy.ne']; ring
  have hbd : chi4BLFunctionDeriv2 M y ≤ 2 / M + 1 / (2 * Real.sqrt M) := by
    unfold chi4BLFunctionDeriv2; dsimp only
    change (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3 ≤ _
    have hnum_le : 2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤
        2 * M ^ 2 + s ^ 2 * X ^ 2 := by
      have h1 : 0 ≤ (s ^ 2 + (11 / 2 : ℝ) * s) * M * X := by positivity
      have h2 : 0 ≤ (3 / 2 : ℝ) * s * X ^ 2 := by positivity
      linarith
    have hterm1 : 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 / M := by
      have hle : M ^ 3 ≤ (M + X) ^ 3 := pow_le_pow_left₀ hM.le (by linarith) 3
      calc 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 * M ^ 2 / M ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hM 3) hle
        _ = 2 / M := by field_simp [hM.ne']
    have hs2_le : s ^ 2 ≤ Real.sqrt X / 2 := by
      have hexp : 2 * s ^ 2 ≤ e := by
        have h := Real.pow_div_factorial_le_exp (2 * s) (by positivity) 2
        have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hfac] at h; dsimp only [e]; nlinarith
      have h4s4 : (2 * s ^ 2) ^ 2 ≤ X := by
        have hX_eq : X = Real.pi * s ^ 2 * e := by dsimp only [X]; rw [hs2]
        rw [hX_eq]
        calc (2 * s ^ 2) ^ 2 = (2 * s ^ 2) * (2 * s ^ 2) := by ring
          _ ≤ (Real.pi * s ^ 2) * e :=
              mul_le_mul (by nlinarith [Real.pi_gt_three, sq_nonneg s]) hexp (by positivity) (by positivity)
      have hsr := Real.le_sqrt_of_sq_le h4s4
      linarith
    have hMX_le : Real.sqrt M * Real.sqrt X * X ^ 2 ≤ (M + X) ^ 3 := by
      have hsq_le : (Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 ≤ ((M + X) ^ 3) ^ 2 := by
        have hL : (Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 = M * X ^ 5 := by
          calc (Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 = Real.sqrt M ^ 2 * Real.sqrt X ^ 2 * X ^ 4 := by ring
            _ = M * X * X ^ 4 := by rw [Real.sq_sqrt hM.le, Real.sq_sqrt hX_pos.le]
            _ = M * X ^ 5 := by ring
        have hR : ((M + X) ^ 3) ^ 2 - M * X ^ 5 =
            M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
              15 * M ^ 2 * X ^ 4 + 5 * M * X ^ 5 + X ^ 6 := by ring
        rw [hL]; have hnn : 0 ≤ M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
            15 * M ^ 2 * X ^ 4 + 5 * M * X ^ 5 + X ^ 6 := by positivity
        linarith
      nlinarith [show 0 ≤ Real.sqrt M * Real.sqrt X * X ^ 2 by positivity,
        show 0 ≤ (M + X) ^ 3 by positivity]
    have hterm2 : s ^ 2 * X ^ 2 / (M + X) ^ 3 ≤ 1 / (2 * Real.sqrt M) := by
      have hsrM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
      rw [div_le_div_iff₀ (pow_pos hD_pos 3) (by positivity)]
      calc s ^ 2 * X ^ 2 * (2 * Real.sqrt M)
          ≤ (Real.sqrt X / 2) * X ^ 2 * (2 * Real.sqrt M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2_le (sq_nonneg X)) (by positivity)
        _ = Real.sqrt M * Real.sqrt X * X ^ 2 := by ring
        _ ≤ 1 * (M + X) ^ 3 := by rw [one_mul]; exact hMX_le
    calc (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
        ≤ (2 * M ^ 2 + s ^ 2 * X ^ 2) / (M + X) ^ 3 :=
          div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le
      _ = 2 * M ^ 2 / (M + X) ^ 3 + s ^ 2 * X ^ 2 / (M + X) ^ 3 := add_div _ _ _
      _ ≤ 2 / M + 1 / (2 * Real.sqrt M) := add_le_add hterm1 hterm2
  exact ⟨hd1, hd2, hbd⟩

/-- Global quadratic upper bound on `g_M(y)` for all `y, y_0 > 0`. -/
theorem chi4BLFunction_quad_upper {M y0 y : ℝ} (hM : 0 < M) (hy0 : 0 < y0) (hy : 0 < y) :
    chi4BLFunction M y ≤
      chi4BLFunction M y0 + chi4BLFunctionDeriv M y0 * (y - y0) +
        (1 / M + 1 / (4 * Real.sqrt M)) * (y - y0) ^ 2 := by
  let C : ℝ := 2 / M + 1 / (2 * Real.sqrt M)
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
        rw [(hh'd t ht0).deriv]
        linarith [(chi4BLFunction_deriv2_le hM ht0).2.2]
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
  have hC2 : C / 2 = 1 / M + 1 / (4 * Real.sqrt M) := by dsimp only [C]; ring
  dsimp only [h] at hh_nn; rw [hC2] at hh_nn; linarith

/-- Self-contained IBP helper on `(0, ∞)`: `∫_0^∞ F' = 0` when `F(0⁺) = 0` and `F(u) → 0` at `∞`. -/
theorem integral_Ioi_eq_zero_of_hasDerivAt {F F' : ℝ → ℝ}
    (hd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' u) u)
    (hint : IntegrableOn F' (Set.Ioi 0))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto F atTop (𝓝 0)) :
    (∫ u in Set.Ioi (0 : ℝ), F' u) = 0 := by
  let a : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  have hlim_int : Tendsto (fun k : ℕ => ∫ u in a k..b k, F' u) atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), F' u)) := by
    have hrew : ∀ k : ℕ, (∫ u in a k..b k, F' u) =
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (a k) (b k)).indicator F' u := fun k => by
      have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hle : a k ≤ b k := by
        dsimp only [a, b]; rw [div_le_iff₀ hk_pos]
        nlinarith [show (2 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast Nat.le_add_left 2 k]
      have hsub : Set.Ioc (a k) (b k) ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_trans (by dsimp only [a]; positivity) hx.1
      rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioi, Set.indicator_indicator, Set.inter_eq_right.mpr hsub]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖F' u‖)
      (fun k => hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm
      (fun k => ae_of_all _ fun u => by
        by_cases h : u ∈ Set.Ioc (a k) (b k)
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / u)
        obtain ⟨N2, hN2⟩ := exists_nat_gt u
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max N1 N2)).mono fun k hk => ?_)
        have hk1 : (N1 : ℝ) ≤ b k := by dsimp only [b]; exact_mod_cast (le_max_left N1 N2).trans (hk.trans (Nat.le_add_right k 2))
        have hk2 : (N2 : ℝ) ≤ b k := by dsimp only [b]; exact_mod_cast (le_max_right N1 N2).trans (hk.trans (Nat.le_add_right k 2))
        have hmem : u ∈ Set.Ioc (a k) (b k) := by
          refine ⟨?_, by linarith⟩
          dsimp only [a]; rw [div_lt_iff₀ (by positivity)]
          have h1u : 1 / u < b k := lt_of_lt_of_le hN1 hk1
          rw [div_lt_iff₀ hu_pos] at h1u; dsimp only [b] at h1u; linarith
        exact (Set.indicator_of_mem hmem F').symm)
  have hftc : ∀ k : ℕ, (∫ u in a k..b k, F' u) = F (b k) - F (a k) := fun k => by
    have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hle : a k ≤ b k := by
      dsimp only [a, b]; rw [div_le_iff₀ hk_pos]
      nlinarith [show (2 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast Nat.le_add_left 2 k]
    have hsub : Set.Icc (a k) (b k) ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le (by dsimp only [a]; positivity) hx.1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (continuousOn_of_forall_continuousAt fun u hu => (hd u (hsub hu)).continuousAt)
      (fun u hu => hd u (hsub (Set.Ioo_subset_Icc_self hu))) ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hint.mono_set fun x hx => hsub ⟨hx.1.le, hx.2⟩
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have ha_zero : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      (tendsto_const_nhds.div_atTop hb_top) (Eventually.of_forall fun k => by
        show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ); positivity)
  have hlim_sub : Tendsto (fun k : ℕ => F (b k) - F (a k)) atTop (𝓝 (0 - 0)) :=
    (hinf.comp hb_top).sub (h0.comp ha_zero)
  simp only [sub_self] at hlim_sub
  exact tendsto_nhds_unique hlim_int (by simpa [hftc] using hlim_sub)

end

#print axioms chi4_logDeriv2_sandwich
#print axioms chi4BLFunction_deriv2_le
#print axioms chi4BLFunction_quad_upper
#print axioms integral_Ioi_eq_zero_of_hasDerivAt

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
