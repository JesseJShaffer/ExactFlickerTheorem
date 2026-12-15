import AnalyticClipTransfer
import AnalyticTerminalBill
import AnalyticHeadGain
import AnalyticSignedHead
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

noncomputable section

variable {b y N : ℕ}

theorem terminal_scalar {G B Z L W V R a : ℝ} (hg : 0 < G) (hgl : G ≤ 5*L)
    (hl : 0 < L) (hlz : L ≤ 2*Z) (hz : 1000 ≤ Z)
    (ha : a ≤ 9/400) (hw : 0 ≤ W) (hw' : W ≤ V) (hv : 0 < V) (hm : W*R ≤ V)
    (hb : B*Z^2 ≤ 2*V*a*Z + (2*W/L)*(Z+4*R)) (hr : 0 ≤ R) :
    G*B ≤ 2*V*(6/25) := by
  have hz' : 0 < Z := by linarith
  have hi : G*(2*V*a*Z) ≤ (9/20)*V*Z^2 := by
    calc
      _ ≤ G*(2*V*(9/400)*Z) := by gcongr
      _ ≤ (10*Z)*(2*V*(9/400)*Z) := by gcongr; linarith
      _ = _ := by ring
  have hj : G*((2*W/L)*(Z+4*R)) ≤ 11*V*Z := by
    calc
      _ ≤ 5*L*((2*W/L)*(Z+4*R)) := by gcongr
      _ = 10*W*Z + 40*(W*R) := by field_simp; ring
      _ ≤ _ := by linarith only [hv,mul_le_mul_of_nonneg_right hw' hz'.le, hm,
        mul_le_mul_of_nonneg_left hz hv.le]
  apply le_of_mul_le_mul_right _ (show 0 < Z^2 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb hg.le).trans ?_
  rw [mul_add]
  linarith only [hi,hj,(show 0 ≤ V*Z by positivity),mul_le_mul_of_nonneg_left hz (show 0 ≤ V*Z by positivity)]

theorem terminal_ratio (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b) (hy : b ≤ y)
    (he : y^49 ≤ (b+1)^50) :
    Real.log (Real.log y / Real.log b) + 3 / Real.log b ≤ 9/400 := by
  have hl' : 0 < Real.log b := by linarith
  have h0 : (32:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (0:ℝ) < b := by linarith
  have h2 : (1:ℝ) < y := by exact_mod_cast (show 1 < y by linarith)
  have ho := Real.log_le_log (by positivity : 0 < (y:ℝ)^49)
    (show (y:ℝ)^49 ≤ ((b:ℝ)+1)^50 by exact_mod_cast he)
  rw [Real.log_pow, Real.log_pow] at ho
  have hc := Real.log_le_sub_one_of_pos (show 0 < ((b:ℝ)+1)/b by positivity)
  rw [Real.log_div (by positivity) (by positivity), add_div,div_self h1.ne'] at hc
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) h0
  have hq : Real.log y / Real.log b ≤ 1021/1000 := by
    rw [div_le_iff₀ hl']
    norm_num at ho
    linarith only [ho,hc,hl,hi]
  have ha := Real.log_le_sub_one_of_pos (div_pos (Real.log_pos h2) hl')
  linarith only [ha,hq,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) < 2000) hl]

theorem harmonic_half_scale (hb : 32 ≤ b) (hy : b ≤ y) :
    Real.log b ≤ 2*(harmonicQ y.sqrt:ℝ) := by
  have hq : (b:ℝ) ≤ ((y.sqrt:ℝ)+1)^2 := by
    exact_mod_cast (by rw [sq]; exact hy.trans (Nat.lt_succ_sqrt y).le :
      b ≤ (y.sqrt+1)^2)
  have hh := Real.log_le_log (by exact_mod_cast (show 0 < b by linarith) : 0 < (b:ℝ)) hq
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,log_rung_below y.sqrt]

/-- The terminal bank may extend over a fixed power interval. No distribution
    condition on primes in the reciprocal clips enters this estimate. -/
theorem terminal_power_interval (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b)
    (hy : b ≤ y) (he : y^49 ≤ (b+1)^50) (hn : y*y ≤ N) :
    headGain b * terminalBill N b y (fun _ => y.sqrt) ≤ 2*(N:ℝ)*(6/25) := by
  have hb' : 2 ≤ b := by linarith
  have hy' : 0 < y := by linarith
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hw : y ≤ N := le_trans (Nat.le_mul_of_pos_right y hy' : y ≤ y*y) hn
  have h1 := harmonic_half_scale hb hy
  have h2 : 1000 ≤ (harmonicQ y.sqrt:ℝ) := by linarith only [hl,h1]
  refine terminal_scalar (W := (y:ℝ)) (V := (N:ℝ)) (Z := (harmonicQ y.sqrt:ℝ))
    (R := (y.sqrt:ℝ)^2) (B := terminalBill N b y (fun _ => y.sqrt))
    (gain_pos b) (gain_log_limit hb) (by linarith only [hl]) h1 h2
    (terminal_ratio hb hl hy he) (by positivity) (by exact_mod_cast hw) (by positivity)
    ?_ (terminal_bill_bound hb' hy N y.sqrt) (by positivity)
  exact_mod_cast (show y*y.sqrt^2 ≤ N by
    rw [sq]
    exact (Nat.mul_le_mul_left y (Nat.sqrt_le y)).trans hn)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
