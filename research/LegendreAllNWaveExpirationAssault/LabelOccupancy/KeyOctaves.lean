import RungSummation
import MiddleKeyRate
import LagBudget
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N a d : ℕ}

theorem key_octave_rate (hn : 256 ≤ N) :
    let a := Nat.log 2 N.sqrt
    (N.sqrt:ℚ)*keyMass N ≤ (N.sqrt+1:ℚ)*octaveRate a ((a+4)/3) := by
  let a := Nat.log 2 N.sqrt
  have hs : 16 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have ha : 4 ≤ a := Nat.le_log_of_pow_le (by norm_num) hs
  have hz : (gridRoot N)^3 ≤ (N.sqrt+1)^4 := by
    have hl : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
    apply le_trans (icbrtNat_spec (N*N+2*N)).1
    nlinarith only [Nat.mul_le_mul hl hl]
  have hd := middle_rung_fit (show 4 ≤ N.sqrt by linarith)
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N.sqrt) hz
  have hr := Ico_subset_Ico (le_refl N.sqrt) hd
  exact (octave_key_budget (by linarith : 0 < a)
    (Nat.pow_log_le_self _ (show N.sqrt ≠ 0 by linarith))
    (Subset.trans (filter_subset _ _) hr) (fun _ h => (mem_filter.mp h).2)).1

theorem octave_secant (ha : 0 < a) (hd : 1 ≤ d) :
    2*(a:ℚ)*(a+d)*octaveRate a d ≤ 2*(a+d:ℚ)*(d+2)-d*(d-1:ℚ) := by
  have h (i : ℕ) (hi : i ∈ range d) :
      (a:ℚ)*(a+d)*(1/(a+i:ℚ)) ≤ (a:ℚ)+d-i := by
    have h1 : (i:ℚ) ≤ d := by exact_mod_cast (mem_range.mp hi).le
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (a:ℚ)+i)]
    nlinarith
  have hs := sum_le_sum h
  rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←Nat.cast_sum] at hs
  have he : (↑(∑ i ∈ range d, i):ℚ)*2 = d*(d-1:ℚ) := by
    rw [←Nat.cast_one (R:=ℚ),←Nat.cast_sub hd]
    exact_mod_cast sum_range_id_mul_two d
  have hc : (a:ℚ)*(2/a) = 2 := mul_div_cancel₀ _ (by positivity)
  rw [octaveRate]
  linarith only [hs,he,congrArg (fun x => ((a:ℚ)+d)*x) hc]

theorem octave_upper (ha : 8 ≤ a) (hd : 1 ≤ d) (hb : 3*d ≤ a+4) :
    24*(a:ℚ)*octaveRate a d ≤ 7*a+88 := by
  have h1 : (8:ℚ) ≤ a := by exact_mod_cast ha
  have h2 : 3*(d:ℚ) ≤ a+4 := by exact_mod_cast hb
  have h3 := pow_le_pow_left₀ (show (0:ℚ) ≤ 3*d by positivity) h2 2
  have hs := octave_secant (by linarith : 0 < a) hd
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℚ)+d by positivity)
  nlinarith only [hs,h1,h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a : (0:ℚ) ≤ a),
    (Nat.cast_nonneg d : (0:ℚ) ≤ d)]

theorem short_key_rate (hn : 2^16 ≤ N) :
    let a := Nat.log 2 N.sqrt
    24*(a:ℚ)*keyMass N ≤ 7*a+96 := by
  let a := Nat.log 2 N.sqrt
  have ha : 8 ≤ a := Nat.le_log_of_pow_le (by norm_num) (Nat.le_sqrt.mpr hn)
  have hs := (rung_slack (show 4 ≤ a by linarith)).trans
    (Nat.pow_log_le_self 2 (show N.sqrt ≠ 0 by
      have : 2^8 ≤ N.sqrt := Nat.le_sqrt.mpr hn
      linarith))
  have h0 : 0 < N.sqrt := by linarith
  have h1 : (8:ℚ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℚ)+10 ≤ N.sqrt := by exact_mod_cast hs
  have he := key_octave_rate (show 256 ≤ N by linarith)
  have hu := octave_upper ha (by rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith)
    (Nat.mul_div_le (a+4) 3)
  change 24*(a:ℚ)*keyMass N ≤ 7*a+96
  apply le_of_mul_le_mul_left _ (show 0 < (N.sqrt:ℚ) by positivity)
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg a : (0:ℚ) ≤ a),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (N.sqrt:ℚ)+1 by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
