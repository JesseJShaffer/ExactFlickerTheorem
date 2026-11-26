module

public import RiemannHypothesis.Research.XiP36NodeAndM4Engine
public import RiemannHypothesis.Research.Chi4P36BandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiDeriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine

@[expose] public section

-- ============================================================================
-- SECTION 1: RELATIVE 3-TERM INNER SPLIT (`≤ e^{-13x}`) & WINDOWED NODE ENGINE
-- ============================================================================

private theorem nat_sub_div_le36_w {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : ((a : ℝ) - (b : ℝ)) / (P36 : ℝ) ≤ s) :
    ((a - b : ℕ) : ℝ) / (P36 : ℝ) ≤ s := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]; exact hs

private theorem le_nat_sub_div36_w {a b : ℕ} {s : ℝ} (h : s ≤ ((a : ℝ) - (b : ℝ)) / (P36 : ℝ)) :
    s ≤ ((a - b : ℕ) : ℝ) / (P36 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · rwa [Nat.cast_sub hba]
  · have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero, zero_div]
    exact h.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) P36_posR.le)

/-- **Relative `10^{-36}`-Accurate 3-Term Inner-Series Split for `polyaKernelPhi`:**
    For ALL `u ≥ 0`, the `m ≥ 4` remainder `r` satisfies `0 ≤ r ≤ exp(-13 * π e^{2u})`,
    preserving full relative precision even at `u = 1.68` where `Φ_ξ(u) ≈ 10^{-38}`! -/
theorem xi_inner_series_split36_rel {u : ℝ} (hu : 0 ≤ u) :
    let x := Real.pi * Real.exp (2 * u)
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ Real.exp (-(13 * x)) ∧
      polyaKernelPhi u = 2 * Real.exp (u / 2) *
        ((4 * x ^ 2 - 6 * x) * Real.exp (-x) +
         (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) +
         (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) + r) := by
  dsimp only; set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (31415 / 10000 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have hS_in : Summable (fun m : ℕ =>
      (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x))) := by
    have hq : Summable (fun m : ℕ => (100 : ℝ) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hq
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hxm : 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * x := by nlinarith only [hm1, hx_ge]
      exact mul_nonneg (by nlinarith only [hxm]) (Real.exp_pos _).le
    · set xm := ((m + 1 : ℕ) : ℝ) ^ 2 * x
      have hxm0 : 0 ≤ xm := by dsimp only [xm]; positivity
      have hsp : Real.exp (-xm) = Real.exp (-(1 / 2 * xm)) * Real.exp (-(1 / 2 * xm)) := by rw [← Real.exp_add]; congr 1; ring
      have hpk := pow_mul_exp_neg_le_max 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hxm0
      norm_num at hpk
      have hsq : 1 + 2 * (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hrem : Real.exp (-(1 / 2 * xm)) ≤ (1 / 2 : ℝ) ^ m := by
        have h1 : Real.exp (-(1 / 2 * xm)) ≤ (Real.exp (-3)) ^ m := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by dsimp only [xm]; nlinarith [Nat.cast_nonneg (α := ℝ) m])
        have h3 : Real.exp (-3) ≤ 1 / 2 := (exp_neg_le_pow 3 le_rfl).trans (by norm_num)
        exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le h3 m)
      calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
          ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
        _ = 4 * (xm ^ 2 * Real.exp (-(1 / 2 * xm))) * Real.exp (-(1 / 2 * xm)) := by rw [hsp]; ring
        _ ≤ (100 : ℝ) * (1 / 2 : ℝ) ^ m := mul_le_mul (by linarith) hrem (Real.exp_pos _).le (by norm_num)
  have hphi_eq : polyaKernelPhi u = 2 * Real.exp (u / 2) *
      ∑' m : ℕ, (4 * (((m + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * x)) := by
    unfold polyaKernelPhi polyaTerm; rw [← tsum_mul_left]; refine tsum_congr fun m => ?_; dsimp only [x]; ring_nf
  rw [← hS_in.sum_add_tsum_nat_add 3] at hphi_eq
  set r := ∑' m : ℕ, (4 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) *
    Real.exp (-(((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x))
  have hS_tail : Summable (fun m : ℕ => (4 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 -
      6 * (((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) * Real.exp (-(((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x))) :=
    (summable_nat_add_iff 3).mpr hS_in
  refine ⟨r, ?_, ?_, ?_⟩
  · refine tsum_nonneg fun m => ?_
    have hm1 : (1 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 3)
      nlinarith
    have hxm : 3 ≤ ((m + 3 + 1 : ℕ) : ℝ) ^ 2 * x := by nlinarith only [hm1, hx_ge]
    exact mul_nonneg (by nlinarith only [hxm]) (Real.exp_pos _).le
  · dsimp only [r]
    rw [hS_tail.tsum_eq_zero_add]
    -- Term `m = 0` (`k = 4`): `4 * (16 x)^2 * exp(-16 x) ≤ (85/100) * exp(-13 x)`
    have ht0 : (4 * (((0 + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 - 6 * (((0 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) *
        Real.exp (-(((0 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤ (85 / 100 : ℝ) * Real.exp (-(13 * x)) := by
      have he942 : Real.exp (-(942 / 100 : ℝ)) ≤ (10 / 105 : ℝ) ^ 4 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2355 / 1000) 11
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs
        have h4 : Real.exp (942 / 100 : ℝ) = (Real.exp (2355 / 1000 : ℝ)) ^ 4 := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        have hge : (105 / 10 : ℝ) ^ 4 ≤ Real.exp (942 / 100 : ℝ) := by
          rw [h4]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 4
        rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hge).trans (by norm_num)
      have hanti := DirichletCharTuranEngine.pow_mul_exp_neg_antitone 2 (a := (942 / 100 : ℝ)) (z := 3 * x) (by norm_num) (by linarith)
      have hpk : (3 * x) ^ 2 * Real.exp (-(3 * x)) ≤ (942 / 100 : ℝ) ^ 2 * (10 / 105 : ℝ) ^ 4 :=
        hanti.trans (mul_le_mul_of_nonneg_left he942 (by positivity))
      have hsp : Real.exp (-(16 * x)) = Real.exp (-(3 * x)) * Real.exp (-(13 * x)) := by rw [← Real.exp_add]; congr 1; ring
      have hnum : (1024 / 9 : ℝ) * ((942 / 100 : ℝ) ^ 2 * (10 / 105 : ℝ) ^ 4) ≤ 85 / 100 := by norm_num
      have h16 : (((0 + 3 + 1 : ℕ) : ℝ) ^ 2) = 16 := by norm_num
      rw [h16]
      calc (4 * (16 * x) ^ 2 - 6 * (16 * x)) * Real.exp (-(16 * x))
          ≤ (4 * (16 * x) ^ 2) * Real.exp (-(16 * x)) := by nlinarith [Real.exp_pos (-(16 * x))]
        _ = ((1024 / 9 : ℝ) * ((3 * x) ^ 2 * Real.exp (-(3 * x)))) * Real.exp (-(13 * x)) := by rw [hsp]; ring
        _ ≤ (85 / 100 : ℝ) * Real.exp (-(13 * x)) :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpk (by norm_num)).trans hnum) (Real.exp_pos _).le
    -- Tail `m ≥ 1` (`k = m + 5`): `≤ (1/100) * exp(-13 x)`
    have htail1 : ∑' m : ℕ, (4 * (((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 -
        6 * (((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) * Real.exp (-(((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤
        (1 / 100 : ℝ) * Real.exp (-(13 * x)) := by
      have he628 : Real.exp (-(628 / 100 : ℝ)) ≤ 1 / 529 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 314 / 100) 12
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
          pow_zero, pow_one, div_one, zero_add] at hs
        norm_num at hs
        have hsq : Real.exp (628 / 100 : ℝ) = (Real.exp (314 / 100 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
        have hge : (529 : ℝ) ≤ Real.exp (628 / 100 : ℝ) := by
          rw [hsq]; exact (by norm_num : (529 : ℝ) ≤ 23 ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
      have hq : Summable (fun m : ℕ => (20 * Real.exp (-20) * Real.exp (-(13 * x))) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle_m : ∀ m : ℕ, (4 * (((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x) ^ 2 -
          6 * (((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) * Real.exp (-(((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x)) ≤
          (20 * Real.exp (-20) * Real.exp (-(13 * x))) * (1 / 2 : ℝ) ^ m := fun m => by
        set xm := ((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x
        have hsq : 25 + 10 * (m : ℝ) ≤ ((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hxm_ge : (78 : ℝ) ≤ xm := by dsimp only [xm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hsplit : Real.exp (-xm) = Real.exp (-(xm / 8)) * Real.exp (-(7 / 8 * xm - 13 * x)) * Real.exp (-(13 * x)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hA : xm ^ 2 * Real.exp (-(xm / 8)) ≤ 5 := by
          have hanti := DirichletCharTuranEngine.pow_mul_exp_neg_antitone 2 (a := (628 / 100 : ℝ)) (z := xm / 8) (by norm_num) (by linarith)
          have hconv : xm ^ 2 * Real.exp (-(xm / 8)) = 64 * ((xm / 8) ^ 2 * Real.exp (-(xm / 8))) := by ring
          rw [hconv]
          exact (mul_le_mul_of_nonneg_left (hanti.trans (mul_le_mul_of_nonneg_left he628 (by norm_num))) (by norm_num)).trans (by norm_num)
        have hE : Real.exp (-(7 / 8 * xm - 13 * x)) ≤ Real.exp (-20) * (1 / 2 : ℝ) ^ m := by
          have hlb : 20 + 10 * (m : ℝ) ≤ 7 / 8 * xm - 13 * x := by
            dsimp only [xm]
            have hmul : (25 + 10 * (m : ℝ)) * x ≤ ((m + 1 + 3 + 1 : ℕ) : ℝ) ^ 2 * x :=
              mul_le_mul_of_nonneg_right hsq (by linarith)
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h1 : Real.exp (-(7 / 8 * xm - 13 * x)) ≤ Real.exp (-20) * (Real.exp (-10)) ^ m := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have h10 : Real.exp (-10) ≤ 1 / 2 := (exp_neg_le_pow 10 le_rfl).trans (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h10 m) (Real.exp_pos _).le)
        calc (4 * xm ^ 2 - 6 * xm) * Real.exp (-xm)
            ≤ 4 * xm ^ 2 * Real.exp (-xm) := by nlinarith [Real.exp_pos (-xm)]
          _ = 4 * (xm ^ 2 * Real.exp (-(xm / 8))) * Real.exp (-(7 / 8 * xm - 13 * x)) * Real.exp (-(13 * x)) := by rw [hsplit]; ring
          _ ≤ 4 * 5 * (Real.exp (-20) * (1 / 2 : ℝ) ^ m) * Real.exp (-(13 * x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hE (Real.exp_pos _).le (by norm_num)) (Real.exp_pos _).le
          _ = (20 * Real.exp (-20) * Real.exp (-(13 * x))) * (1 / 2 : ℝ) ^ m := by ring
      refine (Summable.tsum_le_tsum hle_m ((summable_nat_add_iff 1).mpr hS_tail) hq).trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have he20 : Real.exp (-20) ≤ (1 / 1000 : ℝ) ^ 2 := by
        refine (exp_neg_le_pow 20 le_rfl).trans ?_
        have h10 : (1000 / 2718 : ℝ) ^ 10 ≤ 1 / 1000 := by norm_num
        rw [show (20 : ℕ) = 10 * 2 from rfl, pow_mul]; exact pow_le_pow_left₀ (by positivity) h10 2
      have hnum : 20 * (1 / 1000 : ℝ) ^ 2 * (1 - 1 / 2)⁻¹ ≤ 1 / 100 := by norm_num
      have h20 : 20 * Real.exp (-20) * Real.exp (-(13 * x)) * (1 - 1 / 2)⁻¹ =
          (20 * Real.exp (-20) * (1 - 1 / 2)⁻¹) * Real.exp (-(13 * x)) := by ring
      rw [h20]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he20 (by norm_num)) (by norm_num)).trans hnum) (Real.exp_pos _).le
    exact (add_le_add ht0 htail1).trans (by linarith only [Real.exp_pos (-(13 * x))])
  · rw [hphi_eq]; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring_nf

/-- Windowed fast precomputed-power `P36` enclosure for `polyaKernelPhi (A + i * h)` with
    relative `ex13H = hiMul36 ex9H ex4H` tail (`10^{-36}` relative accuracy everywhere!). -/
def xiPhiNode36Win (eA12L eA12H eA2L eA2H eL eH i : ℕ) : ℕ × ℕ :=
  let e12L := loMul36 eA12L (loPow36 13 eL i)
  let e12H := hiMul36 eA12H (hiPow36 13 eH i)
  let e2L := loMul36 eA2L (loPow36 13 eL (4 * i))
  let e2H := hiMul36 eA2H (hiPow36 13 eH (4 * i))
  let xL := loMul36 PI_LO36 e2L
  let xH := hiMul36 PI_HI36 e2H
  let ex1 := expNeg36_bracket xL xH
  let ex4L := loSq36 (loSq36 ex1.1)
  let ex4H := hiSq36 (hiSq36 ex1.2)
  let ex9L := loMul36 (loSq36 ex4L) ex1.1
  let ex9H := hiMul36 (hiSq36 ex4H) ex1.2
  let t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  let t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  let t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4L
  let t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4H
  let t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9L
  let t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9H
  let ex13H := hiMul36 ex9H ex4H
  (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + ex13H))

private theorem xi_quad_nn_w {z : ℝ} (hz : 2 ≤ z) : 0 ≤ 4 * z ^ 2 - 6 * z := by
  rw [show 4 * z ^ 2 - 6 * z = z * (4 * z - 6) by ring]
  exact mul_nonneg (by linarith only [hz]) (by linarith only [hz])

theorem xiPhiNode36Win_sound {eA12L eA12H eA2L eA2H eL eH half_hN i : ℕ} {A : ℝ}
    (ha0 : 0 ≤ A) (hi : 4 * i < 2 ^ 13)
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2))
    (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A))
    (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ)) :
    let u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    let p := xiPhiNode36Win eA12L eA12H eA2L eA2H eL eH i
    (p.1 : ℝ) / (P36 : ℝ) ≤ polyaKernelPhi u ∧ polyaKernelPhi u ≤ (p.2 : ℝ) / (P36 : ℝ) := by
  dsimp only
  set u := A + (i : ℝ) * (((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have he12_eq : Real.exp (u / 2) = Real.exp (A / 2) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ i := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have he2_eq : Real.exp (2 * u) = Real.exp (2 * A) * (Real.exp ((half_hN : ℝ) / (P36 : ℝ))) ^ (4 * i) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have hi_le : i < 2 ^ 13 := by linarith only [hi]
  set e12L := loMul36 eA12L (loPow36 13 eL i)
  set e12H := hiMul36 eA12H (hiPow36 13 eH i)
  set e2L := loMul36 eA2L (loPow36 13 eL (4 * i))
  set e2H := hiMul36 eA2H (hiPow36 13 eH (4 * i))
  have he12L : (e12L : ℝ) / (P36 : ℝ) ≤ Real.exp (u / 2) :=
    he12_eq ▸ loMul36_mono heA12L (loPow36_le 13 eL i hi_le heL)
  have he12H : Real.exp (u / 2) ≤ (e12H : ℝ) / (P36 : ℝ) :=
    he12_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA12H (hiPow36_ge 13 eH i hi_le (Real.exp_pos _).le heH)
  have he2L : (e2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * u) :=
    he2_eq ▸ loMul36_mono heA2L (loPow36_le 13 eL (4 * i) hi heL)
  have he2H : Real.exp (2 * u) ≤ (e2H : ℝ) / (P36 : ℝ) :=
    he2_eq ▸ hiMul36_mono (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _) heA2H (hiPow36_ge 13 eH (4 * i) hi (Real.exp_pos _).le heH)
  set x := Real.pi * Real.exp (2 * u)
  have hx_ge : (3 : ℝ) ≤ x := by dsimp only [x]; nlinarith [Real.pi_gt_three, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  set xL := loMul36 PI_LO36 e2L; set xH := hiMul36 PI_HI36 e2H
  have hxL : (xL : ℝ) / (P36 : ℝ) ≤ x := loMul36_mono pi_bracket36.1 he2L
  have hxH : x ≤ (xH : ℝ) / (P36 : ℝ) := hiMul36_mono Real.pi_pos.le (Real.exp_pos _).le pi_bracket36.2 he2H
  set ex1 := expNeg36_bracket xL xH
  have hex1 := expNeg36_bracket_sound hxL hxH
  set ex4L := loSq36 (loSq36 ex1.1); set ex4H := hiSq36 (hiSq36 ex1.2)
  have hex4L : (ex4L : ℝ) / (P36 : ℝ) ≤ Real.exp (-(4 * x)) := by
    have h2 : ((loSq36 ex1.1 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (-(2 * x)) := by
      rw [loSq36_eq, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
      exact loMul36_mono hex1.1 hex1.1
    dsimp only [ex4L]; rw [loSq36_eq, show Real.exp (-(4 * x)) = Real.exp (-(2 * x)) * Real.exp (-(2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    exact loMul36_mono h2 h2
  have hex4H : Real.exp (-(4 * x)) ≤ (ex4H : ℝ) / (P36 : ℝ) := by
    have h2 : Real.exp (-(2 * x)) ≤ ((hiSq36 ex1.2 : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
      exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hex1.2 hex1.2
    dsimp only [ex4H]; rw [hiSq36_eq, show Real.exp (-(4 * x)) = Real.exp (-(2 * x)) * Real.exp (-(2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le h2 h2
  set ex9L := loMul36 (loSq36 ex4L) ex1.1; set ex9H := hiMul36 (hiSq36 ex4H) ex1.2
  have hex9L : (ex9L : ℝ) / (P36 : ℝ) ≤ Real.exp (-(9 * x)) := by
    have h8 : ((loSq36 ex4L : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.exp (-(8 * x)) := by
      rw [loSq36_eq, show Real.exp (-(8 * x)) = Real.exp (-(4 * x)) * Real.exp (-(4 * x)) by rw [← Real.exp_add]; congr 1; ring]
      exact loMul36_mono hex4L hex4L
    dsimp only [ex9L]; rw [show Real.exp (-(9 * x)) = Real.exp (-(8 * x)) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
    exact loMul36_mono h8 hex1.1
  have hex9H : Real.exp (-(9 * x)) ≤ (ex9H : ℝ) / (P36 : ℝ) := by
    have h8 : Real.exp (-(8 * x)) ≤ ((hiSq36 ex4H : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hiSq36_eq, show Real.exp (-(8 * x)) = Real.exp (-(4 * x)) * Real.exp (-(4 * x)) by rw [← Real.exp_add]; congr 1; ring]
      exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hex4H hex4H
    dsimp only [ex9H]; rw [show Real.exp (-(9 * x)) = Real.exp (-(8 * x)) * Real.exp (-x) by rw [← Real.exp_add]; congr 1; ring]
    exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le h8 hex1.2
  set ex13H := hiMul36 ex9H ex4H
  have hex13H : Real.exp (-(13 * x)) ≤ (ex13H : ℝ) / (P36 : ℝ) := by
    dsimp only [ex13H]; rw [show Real.exp (-(13 * x)) = Real.exp (-(9 * x)) * Real.exp (-(4 * x)) by rw [← Real.exp_add]; congr 1; ring]
    exact hiMul36_mono (Real.exp_pos _).le (Real.exp_pos _).le hex9H hex4H
  have hpoly_br : ∀ {zL zH : ℕ} {z : ℝ}, (2 : ℝ) ≤ z → (zL : ℝ) / (P36 : ℝ) ≤ z → z ≤ (zH : ℝ) / (P36 : ℝ) →
      ((loMul36 zL (4 * zL - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z ^ 2 - 6 * z ∧
      4 * z ^ 2 - 6 * z ≤ ((hiMul36 zH (4 * zH - 6 * P36) : ℕ) : ℝ) / (P36 : ℝ) := fun {zL zH z} hz2 hzL hzH => by
    have hfac : 4 * z ^ 2 - 6 * z = z * (4 * z - 6) := by ring
    have h4L : ((4 * zL - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) ≤ 4 * z - 6 :=
      nat_sub_div_le36_w (by linarith only [hz2])
        (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzL])
    have h4H : 4 * z - 6 ≤ ((4 * zH - 6 * P36 : ℕ) : ℝ) / (P36 : ℝ) :=
      le_nat_sub_div36_w
        (by push_cast; rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [hzH])
    rw [hfac]; exact ⟨loMul36_mono hzL h4L, hiMul36_mono (by linarith only [hz2]) (by linarith only [hz2]) hzH h4H⟩
  have hp1 := hpoly_br (by linarith only [hx_ge]) hxL hxH
  have hp2 := hpoly_br (zL := 4 * xL) (zH := 4 * xH) (z := 4 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  have hp3 := hpoly_br (zL := 9 * xL) (zH := 9 * xH) (z := 9 * x) (by linarith only [hx_ge])
    (by push_cast; rw [mul_div_assoc]; linarith only [hxL]) (by push_cast; rw [mul_div_assoc]; linarith only [hxH])
  set t1L := loMul36 (loMul36 xL (4 * xL - 6 * P36)) ex1.1
  set t1H := hiMul36 (hiMul36 xH (4 * xH - 6 * P36)) ex1.2
  set t2L := loMul36 (loMul36 (4 * xL) (4 * (4 * xL) - 6 * P36)) ex4L
  set t2H := hiMul36 (hiMul36 (4 * xH) (4 * (4 * xH) - 6 * P36)) ex4H
  set t3L := loMul36 (loMul36 (9 * xL) (4 * (9 * xL) - 6 * P36)) ex9L
  set t3H := hiMul36 (hiMul36 (9 * xH) (4 * (9 * xH) - 6 * P36)) ex9H
  have ht1L := loMul36_mono hp1.1 hex1.1
  have ht1H := hiMul36_mono (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le hp1.2 hex1.2
  have ht2L := loMul36_mono hp2.1 hex4L
  have ht2H := hiMul36_mono (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le hp2.2 hex4H
  have ht3L := loMul36_mono hp3.1 hex9L
  have ht3H := hiMul36_mono (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le hp3.2 hex9H
  obtain ⟨r, hr0, hr_le, hphi_split⟩ := xi_inner_series_split36_rel hu0
  set inner := (4 * x ^ 2 - 6 * x) * Real.exp (-x) + (4 * (4 * x) ^ 2 - 6 * (4 * x)) * Real.exp (-(4 * x)) +
    (4 * (9 * x) ^ 2 - 6 * (9 * x)) * Real.exp (-(9 * x)) + r
  have hinner_nn : 0 ≤ inner :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le)
      (mul_nonneg (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le))
      (mul_nonneg (xi_quad_nn_w (by linarith only [hx_ge])) (Real.exp_pos _).le)) hr0
  have hlo_in : ((t1L + t2L + t3L : ℕ) : ℝ) / (P36 : ℝ) ≤ inner := by
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; dsimp only [inner]; linarith only [ht1L, ht2L, ht3L, hr0]
  have hhi_in : inner ≤ ((t1H + t2H + t3H + ex13H : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div]
    dsimp only [inner]; linarith only [ht1H, ht2H, ht3H, hr_le, hex13H]
  have hpair : xiPhiNode36Win eA12L eA12H eA2L eA2H eL eH i =
      (2 * loMul36 e12L (t1L + t2L + t3L), 2 * hiMul36 e12H (t1H + t2H + t3H + ex13H)) := rfl
  have h1 := mul_le_mul_of_nonneg_left (loMul36_mono he12L hlo_in) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left (hiMul36_mono (Real.exp_pos _).le hinner_nn he12H hhi_in) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hpair, hphi_split]; dsimp only
  refine ⟨?_, ?_⟩
  · calc ((2 * loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)
        = 2 * (((loMul36 e12L (t1L + t2L + t3L) : ℕ) : ℝ) / (P36 : ℝ)) := by push_cast; ring
      _ ≤ 2 * (Real.exp (u / 2) * inner) := h1
      _ = 2 * Real.exp (u / 2) * inner := by ring
  · calc 2 * Real.exp (u / 2) * inner
        = 2 * (Real.exp (u / 2) * inner) := by ring
      _ ≤ 2 * (((hiMul36 e12H (t1H + t2H + t3H + ex13H) : ℕ) : ℝ) / (P36 : ℝ)) := h2
      _ = ((2 * hiMul36 e12H (t1H + t2H + t3H + ex13H) : ℕ) : ℝ) / (P36 : ℝ) := by push_cast; ring

/-- Single-pass packed node vector `[lo_0, ..., lo_{m-1}, hi_0, ..., hi_{m-1}]` for `(u/c)^{2k} polyaKernelPhi u`. -/
def xiBandPacked36Win (kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH i : ℕ) : List ℕ :=
  let uN := aN + i * hN
  let phi := xiPhiNode36Win eA12L eA12H eA2L eA2H eL eH i
  let wLo := (cDen * uN) / cNum
  let wHi := ceilDiv (cDen * uN) cNum
  let w2Lo := loSq36 wLo
  let w2Hi := hiSq36 wHi
  let p0Lo := loPow36 8 wLo (2 * kStart)
  let p0Hi := hiPow36 8 wHi (2 * kStart)
  powMulListLo36 w2Lo phi.1 m p0Lo ++ powMulListHi36 w2Hi phi.2 m p0Hi

private theorem powMulListLo36_len_w (w2Lo phiLo : ℕ) : ∀ (m pLo : ℕ), (powMulListLo36 w2Lo phiLo m pLo).length = m
  | 0, _ => rfl
  | m + 1, pLo => by simp [powMulListLo36, powMulListLo36_len_w w2Lo phiLo m]

private theorem powMulListLo36_sound_w {w2Lo phiLo : ℕ} {w2 phi : ℝ}
    (hw2 : (w2Lo : ℝ) / (P36 : ℝ) ≤ w2) (hphi : (phiLo : ℝ) / (P36 : ℝ) ≤ phi) :
    ∀ (m r pLo : ℕ) {p : ℝ}, r < m → (pLo : ℝ) / (P36 : ℝ) ≤ p →
      (((powMulListLo36 w2Lo phiLo m pLo).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ p * w2 ^ r * phi
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pLo, p, _, hp => by simp only [powMulListLo36, List.getD_cons_zero, pow_zero, mul_one]; exact loMul36_mono hp hphi
  | m + 1, r + 1, pLo, p, hr, hp => by
      simp only [powMulListLo36, List.getD_cons_succ]
      exact (powMulListLo36_sound_w hw2 hphi m r (loMul36 pLo w2Lo) (Nat.lt_of_succ_lt_succ hr) (loMul36_mono hp hw2)).trans_eq
        (by rw [pow_succ']; ring)

private theorem powMulListHi36_sound_w {w2Hi phiHi : ℕ} {w2 phi : ℝ} (hw20 : 0 ≤ w2) (hphi0 : 0 ≤ phi)
    (hw2 : w2 ≤ (w2Hi : ℝ) / (P36 : ℝ)) (hphi : phi ≤ (phiHi : ℝ) / (P36 : ℝ)) :
    ∀ (m r pHi : ℕ) {p : ℝ}, r < m → 0 ≤ p → p ≤ (pHi : ℝ) / (P36 : ℝ) →
      p * w2 ^ r * phi ≤ (((powMulListHi36 w2Hi phiHi m pHi).getD r 0 : ℕ) : ℝ) / (P36 : ℝ)
  | 0, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | m + 1, 0, pHi, p, _, hp0, hp => by simp only [powMulListHi36, List.getD_cons_zero, pow_zero, mul_one]; exact hiMul36_mono hp0 hphi0 hp hphi
  | m + 1, r + 1, pHi, p, hr, hp0, hp => by
      simp only [powMulListHi36, List.getD_cons_succ]
      have h1 := powMulListHi36_sound_w hw20 hphi0 hw2 hphi m r (hiMul36 pHi w2Hi) (Nat.lt_of_succ_lt_succ hr)
        (mul_nonneg hp0 hw20) (hiMul36_mono hp0 hw20 hp hw2)
      exact (show p * w2 ^ (r + 1) * phi = (p * w2) * w2 ^ r * phi by rw [pow_succ']; ring) ▸ h1

theorem xi_band_packed_simpson_bracket36
    {kStart m N fuel aN half_hN cNum cDen eA12L eA12H eA2L eA2H eL eH r : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hfuel : 2 * N + 1 ≤ 2 ^ fuel) (h4N : 8 * N < 2 ^ 13)
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hk256 : 2 * kStart < 256) (hr : r < m)
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hh : (B - A) / (2 * (N : ℝ)) = ((2 * half_hN : ℕ) : ℝ) / (P36 : ℝ))
    (heA12L : (eA12L : ℝ) / (P36 : ℝ) ≤ Real.exp (A / 2)) (heA12H : Real.exp (A / 2) ≤ (eA12H : ℝ) / (P36 : ℝ))
    (heA2L : (eA2L : ℝ) / (P36 : ℝ) ≤ Real.exp (2 * A)) (heA2H : Real.exp (2 * A) ≤ (eA2H : ℝ) / (P36 : ℝ))
    (heL : (eL : ℝ) / (P36 : ℝ) ≤ Real.exp ((half_hN : ℝ) / (P36 : ℝ)))
    (heH : Real.exp ((half_hN : ℝ) / (P36 : ℝ)) ≤ (eH : ℝ) / (P36 : ℝ)) :
    let hN := 2 * half_hN
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    let k := kStart + r
    let sv := simpRangeVecSum N (xiBandPacked36Win kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH) fuel 0 (2 * N + 1)
    let sLo := (sv.getD r 0 * hN) / (3 * P36)
    let sHi := (sv.getD (m + r) 0 * hN + (3 * P36 - 1)) / (3 * P36)
    (sLo : ℝ) / (P36 : ℝ) ≤ compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N ∧
    compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N ≤ (sHi : ℝ) / (P36 : ℝ) := by
  dsimp only
  set hN := 2 * half_hN
  set g := xiBandPacked36Win kStart m aN hN cNum cDen eA12L eA12H eA2L eA2H eL eH
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hpts : ∀ i ≤ 2 * N,
      (((g i).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) ≤
        ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * polyaKernelPhi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ∧
      ((A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) / c) ^ (2 * (kStart + r)) * polyaKernelPhi (A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))) ≤
        ((((g i).drop m).getD r 0 : ℕ) : ℝ) / (P36 : ℝ) := fun i hi => by
    set uN := aN + i * hN
    set u := A + (i : ℝ) * ((hN : ℝ) / (P36 : ℝ))
    have hu_eq : u = (uN : ℝ) / (P36 : ℝ) := by dsimp only [u, uN]; rw [hA]; push_cast; ring
    have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
    have hphi := xiPhiNode36Win_sound hA0 (by linarith : 4 * i < 2 ^ 13) heA12L heA12H heA2L heA2H heL heH
    have hw_eq : u / c = ((cDen * uN : ℕ) : ℝ) / ((cNum : ℝ) * (P36 : ℝ)) := by
      rw [hu_eq]; dsimp only [c]; push_cast; field_simp [(Nat.cast_pos.mpr hcNum).ne', (Nat.cast_pos.mpr hcDen).ne', P36_posR.ne']
    have hwLo : (((cDen * uN) / cNum : ℕ) : ℝ) / (P36 : ℝ) ≤ u / c := by
      rw [hw_eq, div_le_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact floorDiv_le_real _ _ hcNum
    have hwHi : u / c ≤ ((ceilDiv (cDen * uN) cNum : ℕ) : ℝ) / (P36 : ℝ) := by
      rw [hw_eq, le_div_iff₀ P36_posR, div_mul_eq_mul_div, mul_div_mul_right _ _ P36_posR.ne']; exact le_ceilDiv_real hcNum
    have hw0 : 0 ≤ u / c := div_nonneg hu0 hc_pos.le
    have hw2Lo : ((loSq36 ((cDen * uN) / cNum) : ℕ) : ℝ) / (P36 : ℝ) ≤ (u / c) ^ 2 := by rw [loSq36_eq, sq]; exact loMul36_mono hwLo hwLo
    have hw2Hi : (u / c) ^ 2 ≤ ((hiSq36 (ceilDiv (cDen * uN) cNum) : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact hiMul36_mono hw0 hw0 hwHi hwHi
    have hp0Lo := loPow36_le 8 ((cDen * uN) / cNum) (2 * kStart) (by norm_num; linarith) hwLo
    have hp0Hi := hiPow36_ge 8 (ceilDiv (cDen * uN) cNum) (2 * kStart) (by norm_num; linarith) hw0 hwHi
    have hpow_split : (u / c) ^ (2 * (kStart + r)) = (u / c) ^ (2 * kStart) * ((u / c) ^ 2) ^ r := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hlen := powMulListLo36_len_w (loSq36 ((cDen * uN) / cNum)) (xiPhiNode36Win eA12L eA12H eA2L eA2H eL eH i).1 m
      (loPow36 8 ((cDen * uN) / cNum) (2 * kStart))
    dsimp only [g, xiBandPacked36Win]; rw [hpow_split]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hr), ← List.getD_eq_getElem?_getD]
      exact powMulListLo36_sound_w hw2Lo hphi.1 m r _ hr hp0Lo
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact powMulListHi36_sound_w (sq_nonneg _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le hw2Hi hphi.2 m r _ hr (pow_nonneg hw0 _) hp0Hi
  have hbr := compositeSimpsonAB_bracket36 (f := fun u => (u / c) ^ (2 * (kStart + r)) * polyaKernelPhi u)
    hN1 hfuel hh g (fun i => (g i).drop m) hpts
  dsimp only at hbr
  have hdrop_eq : (simpRangeVecSum N (fun i => (g i).drop m) fuel 0 (2 * N + 1)).getD r 0 =
      (simpRangeVecSum N g fuel 0 (2 * N + 1)).getD (m + r) 0 := by
    rw [simpRangeVecSum_getD, simpRangeVecSum_getD]; congr 1; ext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rwa [hdrop_eq] at hbr

-- ============================================================================
-- SECTION 2: TUNABLE `(u0, ut ≥ 1/2)` SCALED `M4` ENGINE & WINDOW TAILS
-- ============================================================================

private theorem tangentPow36_sound_w {pwr lamLo36 : ℕ} {lam : ℝ}
    (hpwr : pwr < 256) (hlam_pos : 0 < lamLo36) (hlam : (lamLo36 : ℝ) / (P36 : ℝ) ≤ lam) :
    ((pwr : ℝ) / (lam * (2718 / 1000 : ℝ))) ^ pwr ≤ ((tangentPow36 pwr lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
  unfold tangentPow36
  by_cases hp0 : pwr = 0
  · subst hp0; simp [div_self P36_posR.ne']
  · have hpb : (pwr == 0) = false := beq_false_of_ne hp0
    simp only [hpb, Bool.false_eq_true, ↓reduceIte]
    have hlamR : (0 : ℝ) < (lamLo36 : ℝ) := Nat.cast_pos.mpr hlam_pos
    have hlam_p : 0 < lam := lt_of_lt_of_le (div_pos hlamR P36_posR) hlam
    have hbase : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤
        ((ceilDiv (1000 * pwr * P36 * P36) (2718 * lamLo36) : ℕ) : ℝ) / (P36 : ℝ) := by
      have hc := le_ceilDiv_real (a := 1000 * pwr * P36 * P36) (b := 2718 * lamLo36) (Nat.mul_pos (by norm_num) hlam_pos)
      have h1 : (pwr : ℝ) / (lam * (2718 / 1000 : ℝ)) ≤ (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (div_pos hlamR P36_posR) (by norm_num))
          (mul_le_mul_of_nonneg_right hlam (by norm_num))
      have h2 : (pwr : ℝ) / (((lamLo36 : ℝ) / (P36 : ℝ)) * (2718 / 1000 : ℝ)) =
          ((1000 * pwr * P36 * P36 : ℕ) : ℝ) / ((2718 * lamLo36 : ℕ) : ℝ) / (P36 : ℝ) := by
        push_cast; field_simp [hlamR.ne', P36_posR.ne']
      exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right hc P36_posR.le))
    exact hiPow36_ge 8 _ _ ((show (2 : ℕ) ^ 8 = 256 from rfl) ▸ hpwr) (by positivity) hbase

/-- Pure-`ℕ` admissibility check for tunable `(u0, ut ≥ 1/2)` scaled `M4` of `(u/c)^{2k} polyaKernelPhi u`. -/
def xiScaledM4Check36 (k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : Bool :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  let tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4
  Nat.blt 0 k && Nat.blt 0 cNum && Nat.blt 0 cDen && Nat.blt (2 * k) 256 &&
    Nat.ble (P36 / 2) u0N && Nat.ble u0N (3 * P36) &&
    Nat.ble (P36 / 2) utN && Nat.ble utN (3 * P36) &&
    Nat.blt ((25 * P36) / 2) twoA && Nat.ble expoHi (128 * P36) &&
    Nat.blt 0 lamT && Nat.ble tailExpoHi (128 * P36)

/-- Pure-`ℕ` tunable `(u0, ut ≥ 1/2)` scaled `M4` bound for `(u/c)^{2k} polyaKernelPhi u` (`k ≥ 1`). -/
def xiScaledM4Hi36 (k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ) : ℕ :=
  let twoA := 2 * loMul36 PI_LO36 e2Lo
  let lam1 := twoA - (5 * P36) / 2
  let lam2 := twoA - (9 * P36) / 2
  let lam3 := twoA - (13 * P36) / 2
  let lam4 := twoA - (17 * P36) / 2
  let lam5 := twoA - (21 * P36) / 2
  let lam6 := twoA - (25 * P36) / 2
  let expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  let prefMain := (expPos36_any 0 expoHi).2
  let lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  let tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4
  let prefTail := (expPos36_any 0 tailExpoHi).2
  let pi1 := PI_HI36; let pi2 := hiSq36 pi1; let pi3 := hiMul36 pi2 pi1
  let pi4 := hiSq36 pi2; let pi5 := hiMul36 pi4 pi1; let pi6 := hiSq36 pi3
  let f0 := fun p => hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2)) + hiMul36 prefTail (53 * tangentPow36 p lamT)
  let f1 := fun p => hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3)) + hiMul36 prefTail (649 * tangentPow36 p lamT)
  let f2 := fun p => hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4)) + hiMul36 prefTail (11163 * tangentPow36 p lamT)
  let f3 := fun p => hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5)) + hiMul36 prefTail (247249 * tangentPow36 p lamT)
  let f4 := fun p => hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6)) + hiMul36 prefTail (6697879 * tangentPow36 p lamT)
  let m := 2 * k
  let raw :=
    if k == 1 then 12 * f2 0 + 8 * f3 1 + f4 2
    else m * (m - 1) * (m - 2) * (m - 3) * f0 (m - 4) + 4 * m * (m - 1) * (m - 2) * f1 (m - 3) +
      6 * m * (m - 1) * f2 (m - 2) + 4 * m * f3 (m - 1) + f4 m
  ceilDiv (raw * cDen ^ m) (cNum ^ m)

theorem xi_scaled_M4_simpson_err_sound {k N aN bN hN cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi : ℕ} {A B : ℝ}
    (hN1 : 1 ≤ N) (hchk : xiScaledM4Check36 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi = true)
    (he2_eq : expPos36_any (2 * u0N) (2 * u0N) = (e2Lo, e2Hi))
    (he2t_eq : expPos36_any (2 * utN) (2 * utN) = (e2tLo, e2tHi))
    (hA : A = (aN : ℝ) / (P36 : ℝ)) (hB : B = (bN : ℝ) / (P36 : ℝ)) (hABn : aN ≤ bN)
    (hh : (B - A) / (2 * (N : ℝ)) = (hN : ℝ) / (P36 : ℝ)) :
    let c : ℝ := (cNum : ℝ) / (cDen : ℝ)
    |(∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N| ≤
      (chi4ErrSimpHi36 (xiScaledM4Hi36 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi) (bN - aN) hN : ℝ) / (P36 : ℝ) := by
  dsimp only
  unfold xiScaledM4Check36 at hchk; dsimp only at hchk
  obtain ⟨hchk, htailE_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hlamT_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hexpo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, htwoA_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hut_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_hi_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hu0_lo_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hk256_b⟩ := bool_and_split hchk
  obtain ⟨hchk, hcDen_b⟩ := bool_and_split hchk
  obtain ⟨hk_b, hcNum_b⟩ := bool_and_split hchk
  have hk1 : 1 ≤ k := Nat.le_of_ble_eq_true hk_b
  have hcNum : 0 < cNum := Nat.le_of_ble_eq_true hcNum_b
  have hcDen : 0 < cDen := Nat.le_of_ble_eq_true hcDen_b
  have hk256 : 2 * k < 256 := Nat.le_of_ble_eq_true hk256_b
  have hu0_lo : P36 / 2 ≤ u0N := Nat.le_of_ble_eq_true hu0_lo_b
  have hu0_hi : u0N ≤ 3 * P36 := Nat.le_of_ble_eq_true hu0_hi_b
  have hut_lo : P36 / 2 ≤ utN := Nat.le_of_ble_eq_true hut_lo_b
  have hut_hi : utN ≤ 3 * P36 := Nat.le_of_ble_eq_true hut_hi_b
  have htwoA_gt : (25 * P36) / 2 < 2 * loMul36 PI_LO36 e2Lo := Nat.le_of_ble_eq_true htwoA_b
  have hexpo_le : hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi) ≤ 128 * P36 := Nat.le_of_ble_eq_true hexpo_b
  have hlamT_pos : 0 < (7 * loMul36 PI_LO36 e2tLo) / 2 := Nat.le_of_ble_eq_true hlamT_b
  have htailE_le : ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4 ≤ 128 * P36 := Nat.le_of_ble_eq_true htailE_b
  have hP36_2 : 2 * (P36 / 2) = P36 := by unfold P36; norm_num
  have h2u0_ge : P36 ≤ 2 * u0N := by linarith
  have h2ut_ge : P36 ≤ 2 * utN := by linarith
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; exact div_le_div_of_nonneg_right (by exact_mod_cast hABn) P36_posR.le
  set u0 : ℝ := (u0N : ℝ) / (P36 : ℝ); set ut : ℝ := (utN : ℝ) / (P36 : ℝ)
  have h2u0_eq : ((2 * u0N : ℕ) : ℝ) / (P36 : ℝ) = 2 * u0 := by dsimp only [u0]; push_cast; ring
  have he2 := expPos36_any_sound (x := 2 * u0) (by linarith : 2 * u0N ≤ 128 * P36) h2u0_eq.le h2u0_eq.ge
  rw [he2_eq] at he2
  have h2ut_eq : ((2 * utN : ℕ) : ℝ) / (P36 : ℝ) = 2 * ut := by dsimp only [ut]; push_cast; ring
  have he2t := expPos36_any_sound (x := 2 * ut) (by linarith : 2 * utN ≤ 128 * P36) h2ut_eq.le h2ut_eq.ge
  rw [he2t_eq] at he2t
  set twoA := 2 * loMul36 PI_LO36 e2Lo
  have htwoA_le : (twoA : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) := by
    dsimp only [twoA]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (loMul36_mono pi_bracket36.1 le_rfl) (by norm_num)
  set expoHi := hiMul36 PI_HI36 (hiMul36 (2 * u0N - P36) e2Hi)
  set prefMain := (expPos36_any 0 expoHi).2
  have hprefMain_ge : Real.exp (-(Real.pi * Real.exp (2 * u0) * (1 - 2 * u0))) ≤ (prefMain : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * u0 - 1 = ((2 * u0N - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2u0_ge, sub_div, div_self P36_posR.ne', h2u0_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2.2.2
    have hexp_le := hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hm1
    have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ Real.pi * ((2 * u0 - 1) * Real.exp (2 * u0)) := by
      rw [Nat.cast_zero, zero_div]; exact mul_nonneg Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)
    exact (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans (expPos36_any_sound hexpo_le h0le hexp_le).2.2
  set lamT := (7 * loMul36 PI_LO36 e2tLo) / 2
  have hlamT_le : (lamT : ℝ) / (P36 : ℝ) ≤ 2 * (7 / 4 * Real.pi) * ((e2tLo : ℝ) / (P36 : ℝ)) - 0 := by
    have h1 := floorDiv_le_real (7 * loMul36 PI_LO36 e2tLo) 2 (by norm_num)
    have h2 : (lamT : ℝ) / (P36 : ℝ) ≤ (7 / 2 : ℝ) * (((loMul36 PI_LO36 e2tLo : ℕ) : ℝ) / (P36 : ℝ)) := by
      dsimp only [lamT]; rw [div_le_iff₀ P36_posR]; push_cast at h1
      calc ((7 * loMul36 PI_LO36 e2tLo / 2 : ℕ) : ℝ) ≤ 7 * (loMul36 PI_LO36 e2tLo : ℝ) / 2 := h1
        _ = (7 / 2 : ℝ) * ((loMul36 PI_LO36 e2tLo : ℝ) / (P36 : ℝ)) * (P36 : ℝ) := by field_simp [P36_posR.ne']
    have h3 := loMul36_mono pi_bracket36.1 (le_rfl : (e2tLo : ℝ) / (P36 : ℝ) ≤ (e2tLo : ℝ) / (P36 : ℝ))
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 7 / 2)]
  set tailExpoHi := ceilDiv (7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) 4
  set prefTail := (expPos36_any 0 tailExpoHi).2
  have hprefTail_ge : Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * ut) * (1 - 2 * ut))) ≤ (prefTail : ℝ) / (P36 : ℝ) := by
    have hsub : 2 * ut - 1 = ((2 * utN - P36 : ℕ) : ℝ) / (P36 : ℝ) := by rw [Nat.cast_sub h2ut_ge, sub_div, div_self P36_posR.ne', h2ut_eq]
    have hm1 := hiMul36_mono (by rw [hsub]; positivity) (Real.exp_pos _).le hsub.le he2t.2.2
    have hm2 := hiMul36_mono Real.pi_pos.le (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le) pi_bracket36.2 hm1
    have hcd := le_ceilDiv_real (a := 7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi)) (b := 4) (by norm_num)
    have hexp_le : 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) ≤ (tailExpoHi : ℝ) / (P36 : ℝ) := by
      have h1 : 7 / 4 * (Real.pi * ((2 * ut - 1) * Real.exp (2 * ut))) ≤
          ((7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℕ) : ℝ) / 4 / (P36 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 7 / 4)
        push_cast
        have hrew : 7 / 4 * ((hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℝ) / (P36 : ℝ)) =
            7 * (hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℝ) / 4 / (P36 : ℝ) := by ring
        linarith only [hmul, hrew]
      calc 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut))
          = 7 / 4 * (Real.pi * ((2 * ut - 1) * Real.exp (2 * ut))) := by ring
        _ ≤ ((7 * hiMul36 PI_HI36 (hiMul36 (2 * utN - P36) e2tHi) : ℕ) : ℝ) / 4 / (P36 : ℝ) := h1
        _ ≤ (tailExpoHi : ℝ) / (P36 : ℝ) := div_le_div_of_nonneg_right hcd P36_posR.le
    have h0le : ((0 : ℕ) : ℝ) / (P36 : ℝ) ≤ 7 / 4 * Real.pi * ((2 * ut - 1) * Real.exp (2 * ut)) := by
      rw [Nat.cast_zero, zero_div]; exact mul_nonneg (by positivity) (mul_nonneg (by rw [hsub]; positivity) (Real.exp_pos _).le)
    exact (Real.exp_le_exp.mpr (by ring_nf; linarith)).trans (expPos36_any_sound htailE_le h0le hexp_le).2.2
  have hmain_term : ∀ (p cB : ℕ), p < 256 → cB ≤ 25 → ∀ u : ℝ, 0 ≤ u →
      u ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u)) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ)) := fun p cB hp hcB u hu => by
    have hcBP : (cB * P36) / 2 ≤ (25 * P36) / 2 := Nat.div_le_div_right (Nat.mul_le_mul_right P36 hcB)
    have hlam_pos : 0 < twoA - (cB * P36) / 2 := Nat.sub_pos_of_lt (lt_of_le_of_lt hcBP htwoA_gt)
    have hlam_le : ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * Real.pi * ((e2Lo : ℝ) / (P36 : ℝ)) - (cB : ℝ) / 2 := by
      have hdiv2 : (((cB * P36) / 2 : ℕ) : ℝ) = (cB : ℝ) / 2 * (P36 : ℝ) := by
        have h2 : 2 * (cB * (P36 / 2)) = cB * P36 := by calc 2 * (cB * (P36 / 2)) = cB * (2 * (P36 / 2)) := by ring
          _ = cB * P36 := by rw [hP36_2]
        have hq : (cB * P36) / 2 = cB * (P36 / 2) := by rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)]
        have hP2 : ((P36 / 2 : ℕ) : ℝ) = (P36 : ℝ) / 2 := by
          have : ((P36 / 2 : ℕ) : ℝ) * 2 = (P36 : ℝ) := by exact_mod_cast (show (P36 / 2) * 2 = P36 by linarith only [hP36_2])
          linarith only [this]
        rw [hq, Nat.cast_mul, hP2]; ring
      rw [Nat.cast_sub (hcBP.trans htwoA_gt.le), sub_div, hdiv2, mul_div_cancel_right₀ _ P36_posR.ne']; linarith only [htwoA_le]
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := (cB : ℝ) / 2) (α := Real.pi)
      (u0 := u0) (e2Lo := (e2Lo : ℝ) / (P36 : ℝ)) (lam := ((twoA - (cB * P36) / 2 : ℕ) : ℝ) / (P36 : ℝ))
      (pref := (prefMain : ℝ) / (P36 : ℝ)) Real.pi_pos (div_pos (Nat.cast_pos.mpr hlam_pos) P36_posR)
      he2.2.1 hlam_le hprefMain_ge hu
    exact htb.trans (mul_le_mul_of_nonneg_left (tangentPow36_sound_w hp hlam_pos le_rfl) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have htail_term : ∀ (p : ℕ), p < 256 → ∀ u : ℝ, 0 ≤ u →
      u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := fun p hp u hu => by
    have htb := pow_mul_exp_double_exp_tangent_bound (m := p) (b := 0) (α := 7 / 4 * Real.pi)
      (u0 := ut) (e2Lo := (e2tLo : ℝ) / (P36 : ℝ)) (lam := (lamT : ℝ) / (P36 : ℝ))
      (pref := (prefTail : ℝ) / (P36 : ℝ)) (by positivity) (div_pos (Nat.cast_pos.mpr hlamT_pos) P36_posR)
      he2t.2.1 hlamT_le hprefTail_ge hu
    simp only [zero_mul, zero_sub] at htb
    exact htb.trans (mul_le_mul_of_nonneg_left (tangentPow36_sound_w hp hlamT_pos le_rfl) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  set pi1 := PI_HI36; set pi2 := hiSq36 pi1; set pi3 := hiMul36 pi2 pi1
  set pi4 := hiSq36 pi2; set pi5 := hiMul36 pi4 pi1; set pi6 := hiSq36 pi3
  have hpi1 : Real.pi ≤ (pi1 : ℝ) / (P36 : ℝ) := pi_bracket36.2
  have hpi2 : Real.pi ^ 2 ≤ (pi2 : ℝ) / (P36 : ℝ) := by dsimp only [pi2]; rw [hiSq36_eq, sq]; exact hiMul36_mono Real.pi_pos.le Real.pi_pos.le hpi1 hpi1
  have hpi3 : Real.pi ^ 3 ≤ (pi3 : ℝ) / (P36 : ℝ) := by dsimp only [pi3]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi2 hpi1
  have hpi4 : Real.pi ^ 4 ≤ (pi4 : ℝ) / (P36 : ℝ) := by dsimp only [pi4]; rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi2 hpi2
  have hpi5 : Real.pi ^ 5 ≤ (pi5 : ℝ) / (P36 : ℝ) := by dsimp only [pi5]; rw [pow_succ]; exact hiMul36_mono (by positivity) Real.pi_pos.le hpi4 hpi1
  have hpi6 : Real.pi ^ 6 ≤ (pi6 : ℝ) / (P36 : ℝ) := by dsimp only [pi6]; rw [hiSq36_eq, show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hpi3 hpi3
  set lam1 := twoA - (5 * P36) / 2; set lam2 := twoA - (9 * P36) / 2; set lam3 := twoA - (13 * P36) / 2
  set lam4 := twoA - (17 * P36) / 2; set lam5 := twoA - (21 * P36) / 2; set lam6 := twoA - (25 * P36) / 2
  have hterm_pi : ∀ {p cB piN d : ℕ} {u : ℝ}, p < 256 → cB ≤ 25 → 0 ≤ u → Real.pi ^ d ≤ (piN : ℝ) / (P36 : ℝ) →
      Real.pi ^ d * (u ^ p * Real.exp (((cB : ℝ) / 2) * u - Real.pi * Real.exp (2 * u))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((hiMul36 piN (tangentPow36 p (twoA - (cB * P36) / 2)) : ℕ) : ℝ) / (P36 : ℝ)) := by
    intro p cB piN d u hp hcB hu hpid
    have h1 := mul_le_mul hpid (hmain_term p cB hp hcB u hu) (by positivity) (div_nonneg (Nat.cast_nonneg _) P36_posR.le)
    have h2 : ((piN : ℝ) / (P36 : ℝ)) * (((prefMain : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) =
        ((prefMain : ℝ) / (P36 : ℝ)) * (((piN : ℝ) / (P36 : ℝ)) * (((tangentPow36 p (twoA - (cB * P36) / 2) : ℕ) : ℝ) / (P36 : ℝ))) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_hiMul36 _ _) (div_nonneg (Nat.cast_nonneg _) P36_posR.le))
  have hcomb : ∀ {a b : ℕ} {x y : ℝ}, x ≤ ((prefMain : ℝ) / (P36 : ℝ)) * ((a : ℝ) / (P36 : ℝ)) →
      y ≤ ((prefTail : ℝ) / (P36 : ℝ)) * ((b : ℝ) / (P36 : ℝ)) →
      x + y ≤ ((hiMul36 prefMain a + hiMul36 prefTail b : ℕ) : ℝ) / (P36 : ℝ) := fun {a b x y} hx hy => by
    rw [Nat.cast_add, add_div]; exact add_le_add (hx.trans (le_hiMul36 prefMain a)) (hy.trans (le_hiMul36 prefTail b))
  have hscale : ∀ (s : ℝ) {x A B : ℝ}, 0 ≤ s → x ≤ A * B → s * x ≤ A * (s * B) := fun s {_ A B} hs hx =>
    (mul_le_mul_of_nonneg_left hx hs).trans_eq (by ring)
  have hdb := xi_deriv4_exp_envelope
  have hf0_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |polyaKernelPhi u| ≤ ((hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2)) + hiMul36 prefTail (53 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h0 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have htt := htail_term p hp u hu
    have hmain : 12 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        8 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((12 * hiMul36 pi1 (tangentPow36 p lam1) + 8 * hiMul36 pi2 (tangentPow36 p lam2) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; rw [add_div, mul_add, mul_div_assoc, mul_div_assoc]
      exact add_le_add (hscale 12 (by norm_num) ht1) (hscale 8 (by norm_num) ht2)
    have htl : 53 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((53 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 53 (by norm_num) htt
    exact h0.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf1_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP1 u| ≤ ((hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3)) + hiMul36 prefTail (649 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h1 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have htt := htail_term p hp u hu
    have hmain : 30 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        60 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        16 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((30 * hiMul36 pi1 (tangentPow36 p lam1) + 60 * hiMul36 pi2 (tangentPow36 p lam2) + 16 * hiMul36 pi3 (tangentPow36 p lam3) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (hscale 30 (by norm_num) ht1) (hscale 60 (by norm_num) ht2)) (hscale 16 (by norm_num) ht3)
    have htl : 649 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((649 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 649 (by norm_num) htt
    exact h1.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf2_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP2 u| ≤ ((hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4)) + hiMul36 prefTail (11163 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h2 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have htt := htail_term p hp u hu
    have hmain : 75 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        330 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        224 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        32 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((75 * hiMul36 pi1 (tangentPow36 p lam1) + 330 * hiMul36 pi2 (tangentPow36 p lam2) + 224 * hiMul36 pi3 (tangentPow36 p lam3) + 32 * hiMul36 pi4 (tangentPow36 p lam4) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (hscale 75 (by norm_num) ht1) (hscale 330 (by norm_num) ht2)) (hscale 224 (by norm_num) ht3)) (hscale 32 (by norm_num) ht4)
    have htl : 11163 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((11163 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 11163 (by norm_num) htt
    exact h2.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf3_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP3 u| ≤ ((hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5)) + hiMul36 prefTail (247249 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h3 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.1 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have htt := htail_term p hp u hu
    have hmain : 188 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        1635 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        2116 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        720 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        64 * (Real.pi ^ 5 * (u ^ p * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((188 * hiMul36 pi1 (tangentPow36 p lam1) + 1635 * hiMul36 pi2 (tangentPow36 p lam2) + 2116 * hiMul36 pi3 (tangentPow36 p lam3) + 720 * hiMul36 pi4 (tangentPow36 p lam4) + 64 * hiMul36 pi5 (tangentPow36 p lam5) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add (hscale 188 (by norm_num) ht1) (hscale 1635 (by norm_num) ht2)) (hscale 2116 (by norm_num) ht3)) (hscale 720 (by norm_num) ht4)) (hscale 64 (by norm_num) ht5)
    have htl : 247249 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((247249 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 247249 (by norm_num) htt
    exact h3.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  have hf4_bd : ∀ (p : ℕ) (u : ℝ), p < 256 → 0 ≤ u →
      u ^ p * |xiWSeries xiWP4 u| ≤ ((hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6)) + hiMul36 prefTail (6697879 * tangentPow36 p lamT) : ℕ) : ℝ) / (P36 : ℝ) := fun p u hp hu => by
    have h4 := mul_le_mul_of_nonneg_left (hdb.2.2.2.2.2.2.2.2 u hu) (pow_nonneg hu p)
    have ht1 := hterm_pi (d := 1) hp (cB := 5) (by norm_num) hu (by simpa using hpi1); norm_num at ht1
    have ht2 := hterm_pi (d := 2) hp (cB := 9) (by norm_num) hu hpi2; norm_num at ht2
    have ht3 := hterm_pi (d := 3) hp (cB := 13) (by norm_num) hu hpi3; norm_num at ht3
    have ht4 := hterm_pi (d := 4) hp (cB := 17) (by norm_num) hu hpi4; norm_num at ht4
    have ht5 := hterm_pi (d := 5) hp (cB := 21) (by norm_num) hu hpi5; norm_num at ht5
    have ht6 := hterm_pi (d := 6) hp (cB := 25) (by norm_num) hu hpi6; norm_num at ht6
    have htt := htail_term p hp u hu
    have hmain : 469 * (Real.pi * (u ^ p * Real.exp ((5 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        7733 * (Real.pi ^ 2 * (u ^ p * Real.exp ((9 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        17024 * (Real.pi ^ 3 * (u ^ p * Real.exp ((13 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        10352 * (Real.pi ^ 4 * (u ^ p * Real.exp ((17 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        2112 * (Real.pi ^ 5 * (u ^ p * Real.exp ((21 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) +
        128 * (Real.pi ^ 6 * (u ^ p * Real.exp ((25 / 2 : ℝ) * u - Real.pi * Real.exp (2 * u)))) ≤
        ((prefMain : ℝ) / (P36 : ℝ)) * (((469 * hiMul36 pi1 (tangentPow36 p lam1) + 7733 * hiMul36 pi2 (tangentPow36 p lam2) + 17024 * hiMul36 pi3 (tangentPow36 p lam3) + 10352 * hiMul36 pi4 (tangentPow36 p lam4) + 2112 * hiMul36 pi5 (tangentPow36 p lam5) + 128 * hiMul36 pi6 (tangentPow36 p lam6) : ℕ) : ℝ) / (P36 : ℝ)) := by
      push_cast; repeat rw [add_div]; repeat rw [mul_add]; repeat rw [mul_div_assoc]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hscale 469 (by norm_num) ht1) (hscale 7733 (by norm_num) ht2)) (hscale 17024 (by norm_num) ht3)) (hscale 10352 (by norm_num) ht4)) (hscale 2112 (by norm_num) ht5)) (hscale 128 (by norm_num) ht6)
    have htl : 6697879 * (u ^ p * Real.exp (-(7 / 4 * Real.pi * Real.exp (2 * u)))) ≤
        ((prefTail : ℝ) / (P36 : ℝ)) * (((6697879 * tangentPow36 p lamT : ℕ) : ℝ) / (P36 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]; exact hscale 6697879 (by norm_num) htt
    exact h4.trans ((le_of_eq (by ring)).trans (hcomb hmain htl))
  set M4N := xiScaledM4Hi36 k cNum cDen u0N utN e2Lo e2Hi e2tLo e2tHi
  have hraw_to_M4 : ∀ raw : ℕ, M4N = ceilDiv (raw * cDen ^ (2 * k)) (cNum ^ (2 * k)) →
      (raw : ℝ) / (P36 : ℝ) ≤ c ^ (2 * k) * ((M4N : ℝ) / (P36 : ℝ)) := fun raw hM4 => by
    rw [hM4]
    have hcd := le_ceilDiv_real (a := raw * cDen ^ (2 * k)) (b := cNum ^ (2 * k)) (pow_pos hcNum _)
    have heq : (raw : ℝ) / (P36 : ℝ) = c ^ (2 * k) * (((raw * cDen ^ (2 * k) : ℕ) : ℝ) / ((cNum ^ (2 * k) : ℕ) : ℝ) / (P36 : ℝ)) := by
      have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
      have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
      dsimp only [c]; rw [div_pow]; push_cast
      field_simp [(pow_pos hcNumR (2 * k)).ne', (pow_pos hcDenR (2 * k)).ne', P36_posR.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcd P36_posR.le) (pow_nonneg hc_pos.le _)
  have hsimp_err : |(∫ u in A..B, (u / c) ^ (2 * k) * polyaKernelPhi u) -
      compositeSimpsonAB (fun u => (u / c) ^ (2 * k) * polyaKernelPhi u) A B N| ≤
      ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180 := by
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      refine scaled_uPow_simpsonAB_error_k1 (f0 := polyaKernelPhi) (f1 := xiWSeries xiWP1)
        (f2 := xiWSeries xiWP2) (f3 := xiWSeries xiWP3) (f4 := xiWSeries xiWP4)
        hc_pos hA0 hAB hN1 (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
        fun u hu => ?_
      have hu0 : 0 ≤ u := hA0.trans hu.1
      have h2 := hf2_bd 0 u (by norm_num) hu0; simp only [pow_zero, one_mul] at h2
      have h3 := hf3_bd 1 u (by norm_num) hu0; simp only [pow_one] at h3
      have h4 := hf4_bd 2 u (by norm_num) hu0
      set F2_0 := hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 0 lam1) + 330 * hiMul36 pi2 (tangentPow36 0 lam2) + 224 * hiMul36 pi3 (tangentPow36 0 lam3) + 32 * hiMul36 pi4 (tangentPow36 0 lam4)) + hiMul36 prefTail (11163 * tangentPow36 0 lamT)
      set F3_1 := hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 1 lam1) + 1635 * hiMul36 pi2 (tangentPow36 1 lam2) + 2116 * hiMul36 pi3 (tangentPow36 1 lam3) + 720 * hiMul36 pi4 (tangentPow36 1 lam4) + 64 * hiMul36 pi5 (tangentPow36 1 lam5)) + hiMul36 prefTail (247249 * tangentPow36 1 lamT)
      set F4_2 := hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 2 lam1) + 7733 * hiMul36 pi2 (tangentPow36 2 lam2) + 17024 * hiMul36 pi3 (tangentPow36 2 lam3) + 10352 * hiMul36 pi4 (tangentPow36 2 lam4) + 2112 * hiMul36 pi5 (tangentPow36 2 lam5) + 128 * hiMul36 pi6 (tangentPow36 2 lam6)) + hiMul36 prefTail (6697879 * tangentPow36 2 lamT)
      set raw1 := 12 * F2_0 + 8 * F3_1 + F4_2
      have hsum : 12 * |xiWSeries xiWP2 u| + 8 * u * |xiWSeries xiWP3 u| + u ^ 2 * |xiWSeries xiWP4 u| ≤
          (raw1 : ℝ) / (P36 : ℝ) := by
        have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 12)
        have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 8)
        rw [show 8 * u * |xiWSeries xiWP3 u| = 8 * (u * |xiWSeries xiWP3 u|) by ring]
        dsimp only [raw1]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
          add_div, add_div, mul_div_assoc, mul_div_assoc]
        exact add_le_add (add_le_add h2' h3') h4
      exact hsum.trans (hraw_to_M4 raw1 (by dsimp only [M4N]; unfold xiScaledM4Hi36; rfl))
    · have hk2 : 2 ≤ k := by cases k with | zero => exact absurd hk1 (by norm_num) | succ k' => cases k' with | zero => exact absurd rfl hk_eq1 | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have hk1b : (k == 1) = false := beq_false_of_ne hk_eq1
      refine scaled_uPow_simpsonAB_error_ge2 (f0 := polyaKernelPhi) (f1 := xiWSeries xiWP1)
        (f2 := xiWSeries xiWP2) (f3 := xiWSeries xiWP3) (f4 := xiWSeries xiWP4)
        hc_pos hA0 hAB hN1 hk2 (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u)
        fun u hu => ?_
      have hu0 : 0 ≤ u := hA0.trans hu.1
      set m := 2 * k
      have h0 := hf0_bd (m - 4) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h1 := hf1_bd (m - 3) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h2 := hf2_bd (m - 2) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h3 := hf3_bd (m - 1) u (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk256) hu0
      have h4 := hf4_bd m u hk256 hu0
      set F0 := hiMul36 prefMain (12 * hiMul36 pi1 (tangentPow36 (m - 4) lam1) + 8 * hiMul36 pi2 (tangentPow36 (m - 4) lam2)) + hiMul36 prefTail (53 * tangentPow36 (m - 4) lamT)
      set F1 := hiMul36 prefMain (30 * hiMul36 pi1 (tangentPow36 (m - 3) lam1) + 60 * hiMul36 pi2 (tangentPow36 (m - 3) lam2) + 16 * hiMul36 pi3 (tangentPow36 (m - 3) lam3)) + hiMul36 prefTail (649 * tangentPow36 (m - 3) lamT)
      set F2 := hiMul36 prefMain (75 * hiMul36 pi1 (tangentPow36 (m - 2) lam1) + 330 * hiMul36 pi2 (tangentPow36 (m - 2) lam2) + 224 * hiMul36 pi3 (tangentPow36 (m - 2) lam3) + 32 * hiMul36 pi4 (tangentPow36 (m - 2) lam4)) + hiMul36 prefTail (11163 * tangentPow36 (m - 2) lamT)
      set F3 := hiMul36 prefMain (188 * hiMul36 pi1 (tangentPow36 (m - 1) lam1) + 1635 * hiMul36 pi2 (tangentPow36 (m - 1) lam2) + 2116 * hiMul36 pi3 (tangentPow36 (m - 1) lam3) + 720 * hiMul36 pi4 (tangentPow36 (m - 1) lam4) + 64 * hiMul36 pi5 (tangentPow36 (m - 1) lam5)) + hiMul36 prefTail (247249 * tangentPow36 (m - 1) lamT)
      set F4 := hiMul36 prefMain (469 * hiMul36 pi1 (tangentPow36 m lam1) + 7733 * hiMul36 pi2 (tangentPow36 m lam2) + 17024 * hiMul36 pi3 (tangentPow36 m lam3) + 10352 * hiMul36 pi4 (tangentPow36 m lam4) + 2112 * hiMul36 pi5 (tangentPow36 m lam5) + 128 * hiMul36 pi6 (tangentPow36 m lam6)) + hiMul36 prefTail (6697879 * tangentPow36 m lamT)
      set raw := m * (m - 1) * (m - 2) * (m - 3) * F0 + 4 * m * (m - 1) * (m - 2) * F1 + 6 * m * (m - 1) * F2 + 4 * m * F3 + F4
      have hsum : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * u ^ (m - 4) * |polyaKernelPhi u| +
          4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ) * u ^ (m - 3) * |xiWSeries xiWP1 u| +
          6 * ((m * (m - 1) : ℕ) : ℝ) * u ^ (m - 2) * |xiWSeries xiWP2 u| +
          4 * (m : ℝ) * u ^ (m - 1) * |xiWSeries xiWP3 u| + u ^ m * |xiWSeries xiWP4 u| ≤ (raw : ℝ) / (P36 : ℝ) := by
        have ht0 : ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * (u ^ (m - 4) * |polyaKernelPhi u|) ≤
            ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * ((F0 : ℝ) / (P36 : ℝ)) := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
        have ht1 : (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * (u ^ (m - 3) * |xiWSeries xiWP1 u|) ≤
            (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * ((F1 : ℝ) / (P36 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have ht2 : (6 * ((m * (m - 1) : ℕ) : ℝ)) * (u ^ (m - 2) * |xiWSeries xiWP2 u|) ≤
            (6 * ((m * (m - 1) : ℕ) : ℝ)) * ((F2 : ℝ) / (P36 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        have ht3 : (4 * (m : ℝ)) * (u ^ (m - 1) * |xiWSeries xiWP3 u|) ≤
            (4 * (m : ℝ)) * ((F3 : ℝ) / (P36 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        dsimp only [raw]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div]
        have heq0 : ((m * (m - 1) * (m - 2) * (m - 3) * F0 : ℕ) : ℝ) / (P36 : ℝ) =
            ((m * (m - 1) * (m - 2) * (m - 3) : ℕ) : ℝ) * ((F0 : ℝ) / (P36 : ℝ)) := by rw [Nat.cast_mul, mul_div_assoc]
        have heq1 : ((4 * m * (m - 1) * (m - 2) * F1 : ℕ) : ℝ) / (P36 : ℝ) =
            (4 * ((m * (m - 1) * (m - 2) : ℕ) : ℝ)) * ((F1 : ℝ) / (P36 : ℝ)) := by push_cast; ring
        have heq2 : ((6 * m * (m - 1) * F2 : ℕ) : ℝ) / (P36 : ℝ) =
            (6 * ((m * (m - 1) : ℕ) : ℝ)) * ((F2 : ℝ) / (P36 : ℝ)) := by push_cast; ring
        have heq3 : ((4 * m * F3 : ℕ) : ℝ) / (P36 : ℝ) =
            (4 * (m : ℝ)) * ((F3 : ℝ) / (P36 : ℝ)) := by push_cast; ring
        rw [heq0, heq1, heq2, heq3,
          mul_assoc _ (u ^ (m - 4)), mul_assoc _ (u ^ (m - 3)), mul_assoc _ (u ^ (m - 2)), mul_assoc _ (u ^ (m - 1))]
        exact add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) h4
      exact hsum.trans (hraw_to_M4 raw (by dsimp only [M4N]; unfold xiScaledM4Hi36; simp only [hk1b, Bool.false_eq_true, ↓reduceIte]; rfl))
  refine hsimp_err.trans ?_
  unfold chi4ErrSimpHi36; dsimp only
  have hBA : B - A = ((bN - aN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hA, hB, ← sub_div, Nat.cast_sub hABn]
  have hh2 : ((hN : ℝ) / (P36 : ℝ)) ^ 2 ≤ ((hiSq36 hN : ℕ) : ℝ) / (P36 : ℝ) := by rw [hiSq36_eq, sq]; exact le_hiMul36 hN hN
  have hh4 : ((hN : ℝ) / (P36 : ℝ)) ^ 4 ≤ ((hiSq36 (hiSq36 hN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hiSq36_eq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact hiMul36_mono (by positivity) (by positivity) hh2 hh2
  have h1 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) ≤ ((hiMul36 M4N (bN - aN) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hBA]; exact le_hiMul36 M4N (bN - aN)
  have h2 : ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 ≤
      ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ) := by
    rw [hh]; exact hiMul36_mono (by positivity) (by positivity) h1 hh4
  have hcd := le_ceilDiv_real (a := hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) (b := 180) (by norm_num)
  calc ((M4N : ℝ) / (P36 : ℝ)) * (B - A) * ((B - A) / (2 * (N : ℝ))) ^ 4 / 180
      ≤ (((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / (P36 : ℝ)) / 180 :=
        div_le_div_of_nonneg_right h2 (by norm_num)
    _ = ((hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN)) : ℕ) : ℝ) / 180 / (P36 : ℝ) := by ring
    _ ≤ ((ceilDiv (hiMul36 (hiMul36 M4N (bN - aN)) (hiSq36 (hiSq36 hN))) 180 : ℕ) : ℝ) / (P36 : ℝ) :=
        div_le_div_of_nonneg_right hcd P36_posR.le

end

#print axioms xi_inner_series_split36_rel
#print axioms xiPhiNode36Win_sound
#print axioms xi_band_packed_simpson_bracket36
#print axioms xi_scaled_M4_simpson_err_sound

end ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
