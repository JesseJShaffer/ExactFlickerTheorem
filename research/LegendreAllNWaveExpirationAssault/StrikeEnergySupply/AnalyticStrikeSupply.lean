import AnalyticStrikeCost
import AnalyticBeltGain
import AnalyticBeltReturn
import AnalyticClipSupports
import AnalyticRailGram
import AnalyticStrikeFold
import AnalyticRailPrice
import AnalyticStrikeLedger
import AnalyticRailWidth
import AnalyticHeadGain
import AnalyticRailBand
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {N b : ℕ}

theorem rail_area_square (hx : 10^12 ≤ Real.log b) :
    railArea (pulseBank b) (railTop (strikeHeight (Real.log b))) ^ 2 ≤ 25*(Real.log b)^4 := by
  have hm := sum_le_sum (s:=(pulseBank b).powerset) (fun S _ =>
    mul_le_mul_of_nonneg_left (height_range (Real.log_natCast_nonneg b) S).2 (rail_mass_nonneg S))
  rw [←sum_mul,mass_all] at hm
  have he := hm.trans (mul_le_mul_of_nonneg_right (gain_log_limit (bank_onset hx))
    (Real.log_natCast_nonneg b))
  have h0 := sum_nonneg (s:=(pulseBank b).powerset)
    (fun S _ => mul_nonneg (rail_mass_nonneg S) (height_range (Real.log_natCast_nonneg b) S).1)
  exact (pow_le_pow_left₀ h0 he 2).trans_eq (by ring)

theorem strike_clip_balance (hx : 10^12 ≤ Real.log b) (A : ℕ) (N : ℕ) :
    let P := pulseBank b
    let L := strikeHeight (Real.log b)
    let T := Ioc A (A + 2*N)
    2*(N:ℝ)*railFlow P L + strikeRefund b L T ≤
      ((T.filter (isZRough b)).card:ℝ)*25*(Real.log b)^4 + b^2 + 2*(b:ℝ)^3 := by
  let P := pulseBank b
  let L := strikeHeight (Real.log b)
  let T := Ioc A (A + 2*N)
  have ha := Nat.le_add_right A (2*N)
  have h1 := (abs_le.mp (rail_gram_clip ha (pulse_rails b)
    (f:=railTop L) (fun S => le_max_right ..))).1
  have h2 := bank_strike_cost hx ha
  have h3 := strike_ledger b L T
  have h4 := mul_le_mul_of_nonneg_left (rail_area_square hx)
    (Nat.cast_nonneg (T.filter (isZRough b)).card : (0:ℝ) ≤ _)
  have h5 := pow_le_pow_left₀ (show 0 ≤ railBill P (railTop L) by
    unfold railBill railArea railTop
    exact sum_nonneg fun S _ => mul_nonneg (rail_mass_nonneg S)
      (mul_nonneg (le_max_right ..) (Nat.cast_nonneg _))) (rail_bill_upper hx) 2
  have hw : ((↑(A+2*N:ℕ):ℝ)-A) = 2*N := by push_cast; ring
  dsimp only [L,P,T,railFlow] at *
  rw [hw] at h1 h2
  linarith only [h1,h2,h3,h4,h5]

/-- Retain the exact weight returned by overlapping sources at the clipped endpoints. -/
theorem cube_screen_supply (hx : 10^12 ≤ Real.log b) (hn : b^3 ≤ N) (A : ℕ) :
    let X := Real.log b
    let T := Ioc A (A + 2*N)
    (N:ℝ)*X^3 + 200000*strikeRefund b (strikeHeight X) T ≤
      5000000*X^4*((T.filter (isZRough b)).card:ℝ) := by
  have h1 := strike_clip_balance hx A N
  have h2 := mul_le_mul_of_nonneg_left (pulse_flow_lower hx) (Nat.cast_nonneg N)
  have h3 : (b:ℝ)^3 ≤ N := by exact_mod_cast hn
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by linarith [bank_onset hx])
  have h4 : (b:ℝ)^2 ≤ (b:ℝ)^3 := pow_le_pow_right₀ hb (by norm_num)
  have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^12) hx 3
  dsimp only at h1 ⊢
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]

theorem cube_clear_floor (hx : 10^12 ≤ Real.log b) (hn : b^3 ≤ N) (A : ℕ) :
    (N:ℝ) ≤ 5000000*Real.log b*(((Ioc A (A+2*N)).filter (isZRough b)).card:ℝ) := by
  have h := cube_screen_supply hx hn A
  have h0 : 0 ≤ strikeRefund b (strikeHeight (Real.log b)) (Ioc A (A+2*N)) :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (Real.log b)^3 by exact pow_pos (by linarith) 3)
  dsimp only at h
  linarith only [h,h0]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
