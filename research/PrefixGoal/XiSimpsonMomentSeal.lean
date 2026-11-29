module

public import RiemannHypothesis.Research.XiP36BandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal.XiWindows

open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaKernelAndXiMomentsBridge FixedPoint36SimpsonEngine Chi4P36NodeAndM4Engine
open XiP36Deriv4AndTailBounds XiP36NodeAndM4Engine XiP36BandCertEngine
open MeasureTheory

@[expose] public section

def tangentReady (k u : ℕ) : Bool :=
  let e := expPos36_any (2*u) (2*u)
  xiM4Check36 k u e.1 e.2 (expPos36_any P36 P36).1

def simpsonError (k b step u : ℕ) : ℕ :=
  let e := expPos36_any (2*u) (2*u)
  chi4ErrSimpHi36 (xiM4Hi36 k u e.1 e.2 (expPos36_any P36 P36).1) b step

def tailStart (b : ℕ) : ℕ :=
  loMul36 PI_LO36 (expPos36_any (2*b) (2*b)).1

def tailReady (k b : ℕ) : Bool :=
  Nat.blt (9 * P36 / 2 + ceilDiv (2*k*P36*P36) b) (2 * tailStart b)

def tailError (k b : ℕ) : ℕ :=
  let x := tailStart b
  xiErrRightHi36 k b 1 1 x (expPos36_any (9*b/2) ((9*b+1)/2)).2
    (expNeg36_bracket x (x+1)).2

/-- Turn a checked physical Simpson sum into a raw ξ moment interval. -/
theorem moment_seal {k N b step u l hi lower upper : ℕ} {B : ℝ}
    (hN : 1 ≤ N) (hb : 0 < b) (hb3 : b ≤ 3 * P36) (hk : 2*k+1 < 256)
    (hB : B = (b : ℝ) / P36) (hh : (B-0)/(2*(N:ℝ)) = (step : ℝ)/P36)
    (hm : tangentReady k u = true) (hr : tailReady k b = true)
    (hlo : lower + simpsonError k b step u ≤ l)
    (hhi : hi + simpsonError k b step u + tailError k b ≤ upper)
    (whole : (l : ℝ)/P36 ≤ compositeSimpsonAB (fun v => v^(2*k)*polyaKernelPhi v) 0 B N ∧
      compositeSimpsonAB (fun v => v^(2*k)*polyaKernelPhi v) 0 B N ≤ (hi : ℝ)/P36) :
    (lower : ℝ)/P36 ≤ xiPolyaMoments k ∧ xiPolyaMoments k ≤ (upper : ℝ)/P36 := by
  have quad := xi_M4_simpson_err_sound (k := k) (N := N) (u0N := u) hN hm rfl rfl hB hh
  change |_ - _| ≤ (simpsonError k b step u : ℝ)/P36 at quad
  have parts := xi_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := b)
    (cNum := 1) (cDen := 1) (A := 0) (B := B)
    (by norm_num) (by norm_num) hb hb3 hk (by norm_num) hB (Nat.le_of_ble_eq_true hr)
  dsimp only at parts
  simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, zero_add] at parts
  have split : xiPolyaMoments k =
      (∫ v in (0 : ℝ)..B, v^(2*k)*polyaKernelPhi v) +
      ∫ v in Set.Ioi B, v^(2*k)*polyaKernelPhi v := parts.1
  have tbound : (∫ v in Set.Ioi B, v^(2*k)*polyaKernelPhi v) ≤
      (tailError k b : ℝ)/P36 := parts.2.2.2.2
  have hl : (lower : ℝ)/P36 + (simpsonError k b step u : ℝ)/P36 ≤ (l : ℝ)/P36 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) P36_posR.le
  have hu : (hi : ℝ)/P36 + (simpsonError k b step u : ℝ)/P36 +
      (tailError k b : ℝ)/P36 ≤ (upper : ℝ)/P36 := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) P36_posR.le
  obtain ⟨em, ep⟩ := abs_le.mp quad
  rw [split]
  constructor <;> linarith only [em, ep, parts.2.2.2.1, tbound, hl, hu, whole.1, whole.2]

end

#print axioms moment_seal

end ExactFlickerTheorem.Research.PrefixGoal.XiWindows
