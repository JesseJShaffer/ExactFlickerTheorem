module

public import RiemannHypothesis.Research.Chi4Deriv4AndTailBounds
public import RiemannHypothesis.Research.XiDeriv4AndTailBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds

@[expose] public section

-- ============================================================================
-- SECTION 1: SINGLE-PASS 8-ACCUMULATOR SIMPSON EVALUATOR & `ℕ`-SUB HELPERS
-- ============================================================================

private theorem P12_posR : (0 : ℝ) < (P12 : ℝ) := by unfold P12; norm_num

private theorem nat_sub_div_le {a b : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (h : ((a : ℝ) - (b : ℝ)) / (P12 : ℝ) ≤ x) :
    (((a - b : ℕ) : ℝ) / (P12 : ℝ)) ≤ x := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba]; exact h
  · have hz : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hba)
    rw [hz]; simpa using hx0

private theorem le_nat_sub_div {a b : ℕ} {x : ℝ}
    (h : x ≤ ((a : ℝ) - (b : ℝ)) / (P12 : ℝ)) :
    x ≤ (((a - b : ℕ) : ℝ) / (P12 : ℝ)) := by
  by_cases hba : b ≤ a
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_not_ge hba)
    have hz : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hba)
    rw [hz]; simp only [Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P12_posR.le)

private theorem uPow_mul_node_bracket {phi : ℝ → ℝ} {hN k i : ℕ} (hk : k ≤ 3)
    {pL pH : ℕ} (hphi_nn : 0 ≤ phi ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))))
    (hlo : (pL : ℝ) / (P12 : ℝ) ≤ phi ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))))
    (hhi : phi ((i : ℝ) * ((hN : ℝ) / (P12 : ℝ))) ≤ (pH : ℝ) / (P12 : ℝ)) :
    let u := (i : ℝ) * ((hN : ℝ) / (P12 : ℝ))
    ((loMul12 (loPow12 4 (i * hN) (2 * k)) pL : ℕ) : ℝ) / (P12 : ℝ) ≤ u ^ (2 * k) * phi u ∧
    u ^ (2 * k) * phi u ≤ ((hiMul12 (hiPow12 4 (i * hN) (2 * k)) pH : ℕ) : ℝ) / (P12 : ℝ) := by
  dsimp only
  set u := (i : ℝ) * ((hN : ℝ) / (P12 : ℝ))
  have hu_eq : ((i * hN : ℕ) : ℝ) / (P12 : ℝ) = u := by push_cast; dsimp only [u]; ring
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have h2k_lt : 2 * k < 2 ^ 4 := by norm_num; linarith
  have hpL : ((loPow12 4 (i * hN) (2 * k) : ℕ) : ℝ) / (P12 : ℝ) ≤ u ^ (2 * k) :=
    loPow12_le 4 (i * hN) (2 * k) h2k_lt hu_eq.le
  have hpH : u ^ (2 * k) ≤ ((hiPow12 4 (i * hN) (2 * k) : ℕ) : ℝ) / (P12 : ℝ) :=
    hiPow12_ge 4 (i * hN) (2 * k) h2k_lt hu_nn hu_eq.ge
  exact ⟨loMul12_mono hpL hlo, hiMul12_mono (pow_nonneg hu_nn _) hphi_nn hpH hhi⟩

-- ============================================================================
-- SECTION 2: `χ_{-4}` CERTIFIED ROW-0 DEGREE-3 CUBIC JENSEN HYPERBOLICITY
-- ============================================================================

/-- Precomputed `P = 10^{12}` bracket for `exp(0.0075)` (half step for `N = 60, B = 1.8`). -/
def chi4EHalf12 : ℕ × ℕ := expPos12_small 7500000000 7500000000

/-- Pointwise `P = 10^{12}` enclosure for `chi4Phi (i * 0.015)` (`0 ≤ i ≤ 120`). -/
def chi4PhiNode12 (eL eH i : ℕ) : ℕ × ℕ :=
  let e32L := loPow12 10 eL (3 * i)
  let e32H := hiPow12 10 eH (3 * i)
  let e2L := loPow12 10 eL (4 * i)
  let e2H := hiPow12 10 eH (4 * i)
  let xL := loMul12 785398163397 e2L
  let xH := hiMul12 785398163398 e2H
  let ex1 := expNeg12_bracket xL xH
  let ex9L := loPow12 4 ex1.1 9
  let ex9H := hiPow12 4 ex1.2 9
  let ex25L := loPow12 5 ex1.1 25
  let ex25H := hiPow12 5 ex1.2 25
  let inL := (ex1.1 + 5 * ex25L) - (3 * ex9H + 1)
  let inH := (ex1.2 + 5 * ex25H + 1) - 3 * ex9L
  (4 * loMul12 e32L inL, 4 * hiMul12 e32H inH)

private theorem chi4PhiNode12_sound {i : ℕ} (hi : i ≤ 120) :
    let u := (i : ℝ) * ((15000000000 : ℕ) : ℝ) / (P12 : ℝ)
    let p := chi4PhiNode12 chi4EHalf12.1 chi4EHalf12.2 i
    0 ≤ chi4Phi u ∧ (p.1 : ℝ) / (P12 : ℝ) ≤ chi4Phi u ∧ chi4Phi u ≤ (p.2 : ℝ) / (P12 : ℝ) := by
  dsimp only
  set u := (i : ℝ) * ((15000000000 : ℕ) : ℝ) / (P12 : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hphi_pos : 0 < chi4Phi u :=
    ((hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
      (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
      (fun _ ht => chi4_one_add_R_pos_all ht)).1 u (by linarith)).1
  have heh := expPos12_small_sound (wLo := 7500000000) (wHi := 7500000000) (w := 7500000000 / (P12 : ℝ))
    (by norm_num) le_rfl le_rfl
  change P12 ≤ chi4EHalf12.1 ∧ (chi4EHalf12.1 : ℝ) / (P12 : ℝ) ≤ Real.exp (7500000000 / (P12 : ℝ)) ∧
    Real.exp (7500000000 / (P12 : ℝ)) ≤ (chi4EHalf12.2 : ℝ) / (P12 : ℝ) at heh
  have he32_eq : Real.exp ((3 / 2 : ℝ) * u) = (Real.exp (7500000000 / (P12 : ℝ))) ^ (3 * i) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = (Real.exp (7500000000 / (P12 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have he32L := he32_eq ▸ loPow12_le 10 chi4EHalf12.1 (3 * i) (by norm_num; linarith) heh.2.1
  have he32H := he32_eq ▸ hiPow12_ge 10 chi4EHalf12.2 (3 * i) (by norm_num; linarith) (Real.exp_pos _).le heh.2.2
  have he2L := he2_eq ▸ loPow12_le 10 chi4EHalf12.1 (4 * i) (by norm_num; linarith) heh.2.1
  have he2H := he2_eq ▸ hiPow12_ge 10 chi4EHalf12.2 (4 * i) (by norm_num; linarith) (Real.exp_pos _).le heh.2.2
  have hpi4L : (785398163397 : ℝ) / (P12 : ℝ) ≤ Real.pi / 4 := by unfold P12; linarith [Real.pi_gt_d20]
  have hpi4H : Real.pi / 4 ≤ (785398163398 : ℝ) / (P12 : ℝ) := by unfold P12; linarith [Real.pi_lt_d20]
  have hx_eq : charXVar 4 u = (Real.pi / 4) * Real.exp (2 * u) := by unfold charXVar; norm_num
  have hxL : ((loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)) : ℕ) : ℝ) / (P12 : ℝ) ≤ charXVar 4 u :=
    hx_eq ▸ loMul12_mono hpi4L he2L
  have hxH : charXVar 4 u ≤ ((hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)) : ℕ) : ℝ) / (P12 : ℝ) :=
    hx_eq ▸ hiMul12_mono (by positivity) (Real.exp_pos _).le hpi4H he2H
  have hex1 := expNeg12_bracket_sound hxL hxH
  have hex9_eq : Real.exp (-(9 * charXVar 4 u)) = (Real.exp (-charXVar 4 u)) ^ 9 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hex25_eq : Real.exp (-(25 * charXVar 4 u)) = (Real.exp (-charXVar 4 u)) ^ 25 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hex9L := hex9_eq ▸ loPow12_le 4 _ 9 (by norm_num) hex1.1
  have hex9H := hex9_eq ▸ hiPow12_ge 4 _ 9 (by norm_num) (Real.exp_pos _).le hex1.2
  have hex25L := hex25_eq ▸ loPow12_le 5 _ 25 (by norm_num) hex1.1
  have hex25H := hex25_eq ▸ hiPow12_ge 5 _ 25 (by norm_num) (Real.exp_pos _).le hex1.2
  obtain ⟨r, hr_abs, hphi_split⟩ := chi4_inner_series_split hu0
  set inner := Real.exp (-charXVar 4 u) - 3 * Real.exp (-(9 * charXVar 4 u)) +
    5 * Real.exp (-(25 * charXVar 4 u)) + r
  have hinner_nn : 0 ≤ inner := by
    have : 0 < 4 * Real.exp ((3 / 2 : ℝ) * u) := by positivity
    nlinarith [hphi_pos, hphi_split]
  have hr_bd := abs_le.mp hr_abs
  have hinL : ((((expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
      (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).1 +
      5 * loPow12 5 (expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
        (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).1 25) -
      (3 * hiPow12 4 (expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
        (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).2 9 + 1) : ℕ) : ℝ) / (P12 : ℝ) ≤ inner :=
    nat_sub_div_le hinner_nn (by push_cast; simp only [sub_div, add_div, mul_div_assoc]; dsimp only [inner]; linarith [hex1.1, hex9H, hex25L, hr_bd.1])
  have hinH : inner ≤ ((((expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
      (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).2 +
      5 * hiPow12 5 (expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
        (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).2 25 + 1) -
      3 * loPow12 4 (expNeg12_bracket (loMul12 785398163397 (loPow12 10 chi4EHalf12.1 (4 * i)))
        (hiMul12 785398163398 (hiPow12 10 chi4EHalf12.2 (4 * i)))).1 9 : ℕ) : ℝ) / (P12 : ℝ) :=
    le_nat_sub_div (by push_cast; simp only [sub_div, add_div, mul_div_assoc]; dsimp only [inner]; linarith [hex1.2, hex9L, hex25H, hr_bd.2])
  unfold chi4PhiNode12; dsimp only
  refine ⟨hphi_pos.le, ?_, ?_⟩
  · rw [hphi_split, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul12_mono he32L hinL) (by norm_num)
  · rw [hphi_split, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hiMul12_mono (Real.exp_pos _).le hinner_nn he32H hinH) (by norm_num)

private theorem chi4EHalf12_eq : chi4EHalf12 = (1007528195443, 1007528195450) := rfl

private theorem chi4_sum_0L :
    simpRangeSum 60 (fun i => loMul12 (loPow12 4 (i * 15000000000) 0)
      (chi4PhiNode12 1007528195443 1007528195450 i).1) 8 0 121 = 196142722168696 := rfl

private theorem chi4_sum_0H :
    simpRangeSum 60 (fun i => hiMul12 (hiPow12 4 (i * 15000000000) 0)
      (chi4PhiNode12 1007528195443 1007528195450 i).2) 8 0 121 = 196142723161652 := rfl

private theorem chi4_sum_1L :
    simpRangeSum 60 (fun i => loMul12 (loPow12 4 (i * 15000000000) 2)
      (chi4PhiNode12 1007528195443 1007528195450 i).1) 8 0 121 = 30604080159314 := rfl

private theorem chi4_sum_1H :
    simpRangeSum 60 (fun i => hiMul12 (hiPow12 4 (i * 15000000000) 2)
      (chi4PhiNode12 1007528195443 1007528195450 i).2) 8 0 121 = 30604080533703 := rfl

private theorem chi4_sum_2L :
    simpRangeSum 60 (fun i => loMul12 (loPow12 4 (i * 15000000000) 4)
      (chi4PhiNode12 1007528195443 1007528195450 i).1) 8 0 121 = 12139195534594 := rfl

private theorem chi4_sum_2H :
    simpRangeSum 60 (fun i => hiMul12 (hiPow12 4 (i * 15000000000) 4)
      (chi4PhiNode12 1007528195443 1007528195450 i).2) 8 0 121 = 12139195979581 := rfl

private theorem chi4_sum_3L :
    simpRangeSum 60 (fun i => loMul12 (loPow12 4 (i * 15000000000) 6)
      (chi4PhiNode12 1007528195443 1007528195450 i).1) 8 0 121 = 7102813532976 := rfl

private theorem chi4_sum_3H :
    simpRangeSum 60 (fun i => hiMul12 (hiPow12 4 (i * 15000000000) 6)
      (chi4PhiNode12 1007528195443 1007528195450 i).2) 8 0 121 = 7102814423682 := rfl

/-- **`GRH7d.3a` (Unconditional Certified Row-0 Degree-3 Cubic Jensen Hyperbolicity for `L(s, χ_{-4})`):**
    The degree-3 Jensen polynomial `J^{3,0}_{χ_{-4}}(X)` is strictly hyperbolic (all 3 roots real). -/
theorem chi4_deg3_jensen_hyperbolic_row0 :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 0) := by
  have hhh : (18 / 10 : ℝ) / (2 * (60 : ℝ)) = ((15000000000 : ℕ) : ℝ) / (P12 : ℝ) := by unfold P12; norm_num
  have hpts : ∀ k ≤ 3, ∀ i ≤ 2 * 60,
      ((loMul12 (loPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).1 : ℕ) : ℝ) / (P12 : ℝ) ≤
        ((i : ℝ) * (((15000000000 : ℕ) : ℝ) / (P12 : ℝ))) ^ (2 * k) * chi4Phi ((i : ℝ) * (((15000000000 : ℕ) : ℝ) / (P12 : ℝ))) ∧
      ((i : ℝ) * (((15000000000 : ℕ) : ℝ) / (P12 : ℝ))) ^ (2 * k) * chi4Phi ((i : ℝ) * (((15000000000 : ℕ) : ℝ) / (P12 : ℝ))) ≤
        ((hiMul12 (hiPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).2 : ℕ) : ℝ) / (P12 : ℝ) :=
    fun k hk i hi => by
      have hnd := chi4PhiNode12_sound hi
      rw [chi4EHalf12_eq, mul_div_assoc] at hnd
      exact uPow_mul_node_bracket hk hnd.1 hnd.2.1 hnd.2.2
  have hmom : ∀ (k : ℕ) (hk : k ≤ 3) (swL swH errI : ℕ),
      simpRangeSum 60 (fun i => loMul12 (loPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).1) 8 0 121 = swL →
      simpRangeSum 60 (fun i => hiMul12 (hiPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).2) 8 0 121 = swH →
      (chi4M4 k * (18 / 10) * ((18 / 10 : ℝ) / (2 * (60 : ℝ))) ^ 4 / 180 ≤ (errI : ℝ) / (P12 : ℝ)) →
      let sLo := (swL * 15000000000) / (3 * P12)
      let sHi := (swH * 15000000000 + (3 * P12 - 1)) / (3 * P12)
      ((sLo : ℝ) - (errI : ℝ)) / (P12 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ ((sHi : ℝ) + (errI : ℝ) + 100000) / (P12 : ℝ) :=
    fun k hk swL swH errI hswL hswH herr => by
      dsimp only
      have hbd := chi4_simpson_error_and_tail_bounds k hk
      have hbr := compositeSimpson_bracket12 (f := fun u => u ^ (2 * k) * chi4Phi u) (B := 18 / 10) (N := 60) (hN := 15000000000) (fuel := 8)
        (by norm_num) (by norm_num) hhh
        (fun i => loMul12 (loPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).1)
        (fun i => hiMul12 (hiPow12 4 (i * 15000000000) (2 * k)) (chi4PhiNode12 1007528195443 1007528195450 i).2)
        (hpts k hk)
      dsimp only at hbr; rw [show 2 * 60 + 1 = 121 from rfl, hswL, hswH] at hbr
      rw [integral_Ioi_split_at (by norm_num : (0 : ℝ) ≤ 18 / 10) hbd.1]
      have habs := abs_le.mp (hbd.2.1.trans herr)
      simp only [sub_div, add_div]; constructor <;> linarith [hbr.1, hbr.2, hbd.2.2.1, hbd.2.2.2, habs.1, habs.2]
  have hb0 := hmom 0 (by norm_num) 196142722168696 196142723161652 4809375 chi4_sum_0L chi4_sum_0H (by unfold chi4M4 P12; norm_num)
  have hb1 := hmom 1 (by norm_num) 30604080159314 30604080533703 21262500 chi4_sum_1L chi4_sum_1H (by unfold chi4M4 P12; norm_num)
  have hb2 := hmom 2 (by norm_num) 12139195534594 12139195979581 93656250 chi4_sum_2L chi4_sum_2H (by unfold chi4M4 P12; norm_num)
  have hb3 := hmom 3 (by norm_num) 7102813532976 7102814423682 405000000 chi4_sum_3L chi4_sum_3H (by unfold chi4M4 P12; norm_num)
  have hb0' : (980708801468 / 1000000000000 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 0) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 0) * chi4Phi u) ≤ 980718525184 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb0.1, le_trans hb0.2 (by unfold P12; norm_num)⟩
  have hb1' : (152999138296 / 1000000000000 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 1) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 1) * chi4Phi u) ≤ 153041765169 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb1.1, le_trans hb1.2 (by unfold P12; norm_num)⟩
  have hb2' : (60602321422 / 1000000000000 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 2) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 2) * chi4Phi u) ≤ 60789736148 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb2.1, le_trans hb2.2 (by unfold P12; norm_num)⟩
  have hb3' : (35109067664 / 1000000000000 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 3) * chi4Phi u) ∧
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * 3) * chi4Phi u) ≤ 35919172119 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb3.1, le_trans hb3.2 (by unfold P12; norm_num)⟩
  exact row0_deg3_hyperbolic_of_moment_brackets
    (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u)
    (fun _ => rfl)
    (m0L := 980708801468 / 1000000000000) (m0H := 980718525184 / 1000000000000)
    (m1L := 152999138296 / 1000000000000) (m1H := 153041765169 / 1000000000000)
    (m2L := 60602321422 / 1000000000000) (m2H := 60789736148 / 1000000000000)
    (m3L := 35109067664 / 1000000000000) (m3H := 35919172119 / 1000000000000)
    (L0 := 151 / 1000) (U0 := 771 / 5000) (L1 := 1019 / 10000) (U1 := 1279 / 10000)
    (sL0 := 777 / 2000) (sU0 := 3927 / 10000) (sL1 := 399 / 1250) (sU1 := 3577 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb0' hb1' hb2' hb3'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

-- ============================================================================
-- SECTION 3: `ξ(s)` CERTIFIED ROW-0 DEGREE-3 CUBIC JENSEN HYPERBOLICITY
-- ============================================================================

/-- Precomputed `P = 10^{12}` bracket for `exp(0.003)` (half step for `N = 75, B = 0.90`). -/
def xiEHalf12 : ℕ × ℕ := expPos12_small 3000000000 3000000000

/-- Pointwise `P = 10^{12}` enclosure for `polyaKernelPhi (i * 0.006)` (`0 ≤ i ≤ 150`). -/
def xiPhiNode12 (eL eH i : ℕ) : ℕ × ℕ :=
  let e12L := loPow12 10 eL i
  let e12H := hiPow12 10 eH i
  let e2L := loPow12 10 eL (4 * i)
  let e2H := hiPow12 10 eH (4 * i)
  let xL := loMul12 3141592653589 e2L
  let xH := hiMul12 3141592653590 e2H
  let ex1 := expNeg12_bracket xL xH
  let p1L := loMul12 xL (4 * xL - 6 * P12)
  let p1H := hiMul12 xH (4 * xH - 6 * P12)
  let t1L := loMul12 p1L ex1.1
  let t1H := hiMul12 p1H ex1.2
  let x2L := 4 * xL
  let x2H := 4 * xH
  let ex4L := loPow12 3 ex1.1 4
  let ex4H := hiPow12 3 ex1.2 4
  let p2L := loMul12 x2L (4 * x2L - 6 * P12)
  let p2H := hiMul12 x2H (4 * x2H - 6 * P12)
  let t2L := loMul12 p2L ex4L
  let t2H := hiMul12 p2H ex4H
  (2 * loMul12 e12L (t1L + t2L), 2 * hiMul12 e12H (t1H + t2H + 5000))

private theorem xiPhiNode12_sound {i : ℕ} (hi : i ≤ 150) :
    let u := (i : ℝ) * ((6000000000 : ℕ) : ℝ) / (P12 : ℝ)
    let p := xiPhiNode12 xiEHalf12.1 xiEHalf12.2 i
    0 ≤ polyaKernelPhi u ∧ (p.1 : ℝ) / (P12 : ℝ) ≤ polyaKernelPhi u ∧ polyaKernelPhi u ≤ (p.2 : ℝ) / (P12 : ℝ) := by
  dsimp only
  set u := (i : ℝ) * ((6000000000 : ℕ) : ℝ) / (P12 : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hphi_pos : 0 < polyaKernelPhi u := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
  have heh := expPos12_small_sound (wLo := 3000000000) (wHi := 3000000000) (w := 3000000000 / (P12 : ℝ))
    (by norm_num) le_rfl le_rfl
  change P12 ≤ xiEHalf12.1 ∧ (xiEHalf12.1 : ℝ) / (P12 : ℝ) ≤ Real.exp (3000000000 / (P12 : ℝ)) ∧
    Real.exp (3000000000 / (P12 : ℝ)) ≤ (xiEHalf12.2 : ℝ) / (P12 : ℝ) at heh
  have he12_eq : Real.exp (u / 2) = (Real.exp (3000000000 / (P12 : ℝ))) ^ i := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = (Real.exp (3000000000 / (P12 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp only [u]; push_cast; ring
  have he12L := he12_eq ▸ loPow12_le 10 xiEHalf12.1 i (by norm_num; linarith) heh.2.1
  have he12H := he12_eq ▸ hiPow12_ge 10 xiEHalf12.2 i (by norm_num; linarith) (Real.exp_pos _).le heh.2.2
  have he2L := he2_eq ▸ loPow12_le 10 xiEHalf12.1 (4 * i) (by norm_num; linarith) heh.2.1
  have he2H := he2_eq ▸ hiPow12_ge 10 xiEHalf12.2 (4 * i) (by norm_num; linarith) (Real.exp_pos _).le heh.2.2
  have hpiL : (3141592653589 : ℝ) / (P12 : ℝ) ≤ Real.pi := by unfold P12; linarith [Real.pi_gt_d20]
  have hpiH : Real.pi ≤ (3141592653590 : ℝ) / (P12 : ℝ) := by unfold P12; linarith [Real.pi_lt_d20]
  set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (3 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  set xL := loMul12 3141592653589 (loPow12 10 xiEHalf12.1 (4 * i))
  set xH := hiMul12 3141592653590 (hiPow12 10 xiEHalf12.2 (4 * i))
  have hxL : (xL : ℝ) / (P12 : ℝ) ≤ x := loMul12_mono hpiL he2L
  have hxH : x ≤ (xH : ℝ) / (P12 : ℝ) := hiMul12_mono Real.pi_pos.le (Real.exp_pos _).le hpiH he2H
  have hex1 := expNeg12_bracket_sound hxL hxH
  have hex4_eq : Real.exp (-(4 * x)) = (Real.exp (-x)) ^ 4 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hex4L := hex4_eq ▸ loPow12_le 3 (expNeg12_bracket xL xH).1 4 (by norm_num) hex1.1
  have hex4H := hex4_eq ▸ hiPow12_ge 3 (expNeg12_bracket xL xH).2 4 (by norm_num) (Real.exp_pos _).le hex1.2
  have hpoly_br : ∀ {zL zH : ℕ} {z : ℝ}, (2 : ℝ) ≤ z → (zL : ℝ) / (P12 : ℝ) ≤ z → z ≤ (zH : ℝ) / (P12 : ℝ) →
      ((loMul12 zL (4 * zL - 6 * P12) : ℕ) : ℝ) / (P12 : ℝ) ≤ 4 * z ^ 2 - 6 * z ∧
      4 * z ^ 2 - 6 * z ≤ ((hiMul12 zH (4 * zH - 6 * P12) : ℕ) : ℝ) / (P12 : ℝ) := fun {zL zH z} hz2 hzL hzH => by
    have hfac : 4 * z ^ 2 - 6 * z = z * (4 * z - 6) := by ring
    have h4L : ((4 * zL - 6 * P12 : ℕ) : ℝ) / (P12 : ℝ) ≤ 4 * z - 6 :=
      nat_sub_div_le (by linarith) (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P12_posR.ne']; linarith)
    have h4H : 4 * z - 6 ≤ ((4 * zH - 6 * P12 : ℕ) : ℝ) / (P12 : ℝ) :=
      le_nat_sub_div (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P12_posR.ne']; linarith)
    rw [hfac]
    exact ⟨loMul12_mono hzL h4L, hiMul12_mono (by linarith) (by linarith) hzH h4H⟩
  have hp1 := hpoly_br (by linarith) hxL hxH
  have hp2 := hpoly_br (zL := 4 * xL) (zH := 4 * xH) (z := 4 * x) (by linarith)
    (by push_cast; rw [mul_div_assoc]; linarith) (by push_cast; rw [mul_div_assoc]; linarith)
  have hq1_nn : 0 ≤ 4 * x ^ 2 - 6 * x := by
    rw [show 4 * x ^ 2 - 6 * x = x * (4 * x - 6) by ring]
    exact mul_nonneg (by linarith [hx_ge]) (by linarith [hx_ge])
  have hq2_nn : 0 ≤ 4 * (4 * x) ^ 2 - 6 * (4 * x) := by
    rw [show 4 * (4 * x) ^ 2 - 6 * (4 * x) = (4 * x) * (16 * x - 6) by ring]
    exact mul_nonneg (by linarith [hx_ge]) (by linarith [hx_ge])
  have ht1L := loMul12_mono hp1.1 hex1.1
  have ht1H := hiMul12_mono hq1_nn (Real.exp_pos _).le hp1.2 hex1.2
  have ht2L := loMul12_mono hp2.1 hex4L
  have ht2H := hiMul12_mono hq2_nn (Real.exp_pos _).le hp2.2 hex4H
  obtain ⟨r, hr0, hr_le, hphi_split⟩ := xi_inner_series_split hu0
  set inner := (4 * x ^ 2 - 6 * x) * Real.exp (-x) + (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) + r
  have hinner_nn : 0 ≤ inner := by
    dsimp only [inner]
    exact add_nonneg (add_nonneg (mul_nonneg hq1_nn (Real.exp_pos _).le) (mul_nonneg hq2_nn (Real.exp_pos _).le)) hr0
  have hinL : (((loMul12 (loMul12 xL (4 * xL - 6 * P12)) (expNeg12_bracket xL xH).1 +
      loMul12 (loMul12 (4 * xL) (4 * (4 * xL) - 6 * P12)) (loPow12 3 (expNeg12_bracket xL xH).1 4) : ℕ) : ℝ) / (P12 : ℝ)) ≤ inner := by
    push_cast; rw [add_div]; dsimp only [inner]; linarith [ht1L, ht2L, hr0]
  have hinH : inner ≤ (((hiMul12 (hiMul12 xH (4 * xH - 6 * P12)) (expNeg12_bracket xL xH).2 +
      hiMul12 (hiMul12 (4 * xH) (4 * (4 * xH) - 6 * P12)) (hiPow12 3 (expNeg12_bracket xL xH).2 4) + 5000 : ℕ) : ℝ) / (P12 : ℝ)) := by
    push_cast; rw [add_div, add_div]; dsimp only [inner]; linarith [ht1H, ht2H, hr_le]
  unfold xiPhiNode12; dsimp only
  refine ⟨hphi_pos.le, ?_, ?_⟩
  · rw [hphi_split, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul12_mono he12L hinL) (by norm_num)
  · rw [hphi_split, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hiMul12_mono (Real.exp_pos _).le hinner_nn he12H hinH) (by norm_num)

private theorem xiEHalf12_eq : xiEHalf12 = (1003004504503, 1003004504509) := rfl

private theorem xi_sum_0L :
    simpRangeSum 75 (fun i => loMul12 (loPow12 4 (i * 6000000000) 0)
      (xiPhiNode12 1003004504503 1003004504509 i).1) 8 0 151 = 248560059240092 := rfl

private theorem xi_sum_0H :
    simpRangeSum 75 (fun i => hiMul12 (hiPow12 4 (i * 6000000000) 0)
      (xiPhiNode12 1003004504503 1003004504509 i).2) 8 0 151 = 248560075323268 := rfl

private theorem xi_sum_1L :
    simpRangeSum 75 (fun i => loMul12 (loPow12 4 (i * 6000000000) 2)
      (xiPhiNode12 1003004504503 1003004504509 i).1) 8 0 151 = 11485690224551 := rfl

private theorem xi_sum_1H :
    simpRangeSum 75 (fun i => hiMul12 (hiPow12 4 (i * 6000000000) 2)
      (xiPhiNode12 1003004504503 1003004504509 i).2) 8 0 151 = 11485696348820 := rfl

private theorem xi_sum_2L :
    simpRangeSum 75 (fun i => loMul12 (loPow12 4 (i * 6000000000) 4)
      (xiPhiNode12 1003004504503 1003004504509 i).1) 8 0 151 = 1481181331090 := rfl

private theorem xi_sum_2H :
    simpRangeSum 75 (fun i => hiMul12 (hiPow12 4 (i * 6000000000) 4)
      (xiPhiNode12 1003004504503 1003004504509 i).2) 8 0 151 = 1481184797277 := rfl

private theorem xi_sum_3L :
    simpRangeSum 75 (fun i => loMul12 (loPow12 4 (i * 6000000000) 6)
      (xiPhiNode12 1003004504503 1003004504509 i).1) 8 0 151 = 299437918627 := rfl

private theorem xi_sum_3H :
    simpRangeSum 75 (fun i => hiMul12 (hiPow12 4 (i * 6000000000) 6)
      (xiPhiNode12 1003004504503 1003004504509 i).2) 8 0 151 = 299440112478 := rfl

/-- **`GRH7d.3b` (Unconditional Certified Row-0 Degree-3 Cubic Jensen Hyperbolicity for `ξ(s)`):**
    The degree-3 Riemann–Pólya Jensen polynomial `J^{3,0}_ξ(X)` is strictly hyperbolic (all 3 roots real). -/
theorem xi_deg3_jensen_hyperbolic_row0 :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 0) := by
  have hhh : (9 / 10 : ℝ) / (2 * (75 : ℝ)) = ((6000000000 : ℕ) : ℝ) / (P12 : ℝ) := by unfold P12; norm_num
  have hpts : ∀ k ≤ 3, ∀ i ≤ 2 * 75,
      ((loMul12 (loPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).1 : ℕ) : ℝ) / (P12 : ℝ) ≤
        ((i : ℝ) * (((6000000000 : ℕ) : ℝ) / (P12 : ℝ))) ^ (2 * k) * polyaKernelPhi ((i : ℝ) * (((6000000000 : ℕ) : ℝ) / (P12 : ℝ))) ∧
      ((i : ℝ) * (((6000000000 : ℕ) : ℝ) / (P12 : ℝ))) ^ (2 * k) * polyaKernelPhi ((i : ℝ) * (((6000000000 : ℕ) : ℝ) / (P12 : ℝ))) ≤
        ((hiMul12 (hiPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).2 : ℕ) : ℝ) / (P12 : ℝ) :=
    fun k hk i hi => by
      have hnd := xiPhiNode12_sound hi
      rw [xiEHalf12_eq, mul_div_assoc] at hnd
      exact uPow_mul_node_bracket hk hnd.1 hnd.2.1 hnd.2.2
  have hmom : ∀ (k : ℕ) (hk : k ≤ 3) (swL swH errI : ℕ),
      simpRangeSum 75 (fun i => loMul12 (loPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).1) 8 0 151 = swL →
      simpRangeSum 75 (fun i => hiMul12 (hiPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).2) 8 0 151 = swH →
      (xiM4 k * (9 / 10) * ((9 / 10 : ℝ) / (2 * (75 : ℝ))) ^ 4 / 180 ≤ (errI : ℝ) / (P12 : ℝ)) →
      let sLo := (swL * 6000000000) / (3 * P12)
      let sHi := (swH * 6000000000 + (3 * P12 - 1)) / (3 * P12)
      ((sLo : ℝ) - (errI : ℝ)) / (P12 : ℝ) ≤ xiPolyaMoments k ∧
      xiPolyaMoments k ≤ ((sHi : ℝ) + (errI : ℝ) + 1500000) / (P12 : ℝ) :=
    fun k hk swL swH errI hswL hswH herr => by
      dsimp only; unfold xiPolyaMoments
      have hbd := xi_simpson_error_and_tail_bounds k hk
      have hbr := compositeSimpson_bracket12 (f := fun u => u ^ (2 * k) * polyaKernelPhi u) (B := 9 / 10) (N := 75) (hN := 6000000000) (fuel := 8)
        (by norm_num) (by norm_num) hhh
        (fun i => loMul12 (loPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).1)
        (fun i => hiMul12 (hiPow12 4 (i * 6000000000) (2 * k)) (xiPhiNode12 1003004504503 1003004504509 i).2)
        (hpts k hk)
      dsimp only at hbr; rw [show 2 * 75 + 1 = 151 from rfl, hswL, hswH] at hbr
      rw [integral_Ioi_split_at (by norm_num : (0 : ℝ) ≤ 9 / 10) hbd.1]
      have habs := abs_le.mp (hbd.2.1.trans herr)
      simp only [sub_div, add_div]; constructor <;> linarith [hbr.1, hbr.2, hbd.2.2.1, hbd.2.2.2, habs.1, habs.2]
  have hb0 := hmom 0 (by norm_num) 248560059240092 248560075323268 1749600 xi_sum_0L xi_sum_0H (by unfold xiM4 P12; norm_num)
  have hb1 := hmom 1 (by norm_num) 11485690224551 11485696348820 2268000 xi_sum_1L xi_sum_1H (by unfold xiM4 P12; norm_num)
  have hb2 := hmom 2 (by norm_num) 1481181331090 1481184797277 2883600 xi_sum_2L xi_sum_2H (by unfold xiM4 P12; norm_num)
  have hb3 := hmom 3 (by norm_num) 299437918627 299440112478 3628800 xi_sum_3L xi_sum_3H (by unfold xiM4 P12; norm_num)
  have hb0' : (497118368880 / 1000000000000 : ℝ) ≤ xiPolyaMoments 0 ∧
      xiPolyaMoments 0 ≤ 497123400247 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb0.1, le_trans hb0.2 (by unfold P12; norm_num)⟩
  have hb1' : (22969112449 / 1000000000000 : ℝ) ≤ xiPolyaMoments 1 ∧
      xiPolyaMoments 1 ≤ 22975160698 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb1.1, le_trans hb1.2 (by unfold P12; norm_num)⟩
  have hb2' : (2959479062 / 1000000000000 : ℝ) ≤ xiPolyaMoments 2 ∧
      xiPolyaMoments 2 ≤ 2966753195 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb2.1, le_trans hb2.2 (by unfold P12; norm_num)⟩
  have hb3' : (595247037 / 1000000000000 : ℝ) ≤ xiPolyaMoments 3 ∧
      xiPolyaMoments 3 ≤ 604009025 / 1000000000000 :=
    ⟨le_trans (by unfold P12; norm_num) hb3.1, le_trans hb3.2 (by unfold P12; norm_num)⟩
  exact row0_deg3_hyperbolic_of_moment_brackets
    (M := xiPolyaMoments)
    (fun _ => rfl)
    (m0L := 497118368880 / 1000000000000) (m0H := 497123400247 / 1000000000000)
    (m1L := 22969112449 / 1000000000000) (m1H := 22975160698 / 1000000000000)
    (m2L := 2959479062 / 1000000000000) (m2H := 2966753195 / 1000000000000)
    (m3L := 595247037 / 1000000000000) (m3H := 604009025 / 1000000000000)
    (L0 := 681 / 10000) (U0 := 71 / 1000) (L1 := 493 / 10000) (U1 := 17 / 250)
    (sL0 := 2609 / 10000) (sU0 := 533 / 2000) (sL1 := 111 / 500) (sU1 := 163 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb0' hb1' hb2' hb3'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end

#print axioms chi4_deg3_jensen_hyperbolic_row0
#print axioms xi_deg3_jensen_hyperbolic_row0

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
