import AlignedSubinterval
import PowerChange
import ShellPressure
import VerticalCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Cover the top of a binary bracket by a cube and pay for both cut ends. -/
theorem octave_cube {k : ℕ} (hk : 25 ≤ k) :
    2*(8*(k+2))^3 ≤ 2^k ∧ 100*(360*(k+2)+120) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    constructor
    · have hh := Nat.mul_le_mul (Nat.mul_le_mul hk hk) hk
      nlinarith only [hk,ih.1,hh,Nat.mul_le_mul_right (k*k) hk, Nat.mul_le_mul_right k hk]
    · linarith [ih.2]

theorem shell_heights {N b : ℕ} (hN : 2^25 ≤ N) (hb : b^3 ≤ shellTop N) :
    let m := Nat.log 2 N + 2
    shellTop N ≤ 2^(2*m) ∧ shellTop N*N ≤ 2^(3*m) ∧
    8*m*b ≤ N ∧ 100*(360*m+120) ≤ N := by
  intro m
  have hn : 2 ≤ N := by linarith
  have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN
  have he := Nat.pow_log_le_self 2 (show N ≠ 0 by linarith)
  have hl : 2*(8*m)^3 ≤ N := (octave_cube hk).1.trans he
  have ht := (top_bounds hn).2
  have hp : 2*N ≤ 2^m := by
    unfold m
    rw [pow_succ' 2 (Nat.log 2 N + 1)]
    exact Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
  have hx : shellTop N ≤ 2^(2*m) := by
    rw [mul_comm 2 m,pow_mul]
    exact ht.trans (by nlinarith only [Nat.pow_le_pow_left hp 2])
  refine ⟨hx,?_,?_,(octave_cube hk).2.trans he⟩
  · rw [show 3*m = 2*m+m by ring,pow_add]
    exact Nat.mul_le_mul hx (by linarith)
  · apply (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp
    rw [mul_pow]
    have ha := Nat.mul_le_mul_left ((8*m)^3) (hb.trans ht)
    exact ha.trans (by nlinarith only [Nat.mul_le_mul_right (N*N) hl])

theorem shell_forward_price {N b : ℕ} (hN : 2^25 ≤ N) (hb : b^3 ≤ shellTop N) :
    crestValue (N*N) * (shellTop N*N)^b * 2^(2*N+N/5) < crestValue (shellTop N) := by
  let Y := shellTop N
  let m := Nat.log 2 N + 2
  let k := Y/30 - (N*N/30+1)
  have hl : N*N+60 ≤ Y := by unfold Y; rw [shell_top_eval]; linarith
  have hv := interval_lower hl (top_bounds (show 2 ≤ N by linarith)).2
  have ha : 2*N ≤ 30*k+60 := by
    have ht := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self (Y/30))
    have hg : Y/30 ≤ k+(N*N/30+1) := (Nat.sub_add_cancel (show N*N/30+1 ≤ Y/30 from
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 30)).mpr
        (by linarith only [hl,Nat.mul_div_le (N*N) 30]))).symm.le
    have hh : Y = N*N+2*N := shell_top_eval _
    linarith only [ht,hg,hh,Nat.mul_div_le (N*N) 30]
  obtain ⟨hx,hy,hz,hs⟩ := shell_heights hN hb
  have hr : 3*m*b+(2*N+N/5)+2*m*180+31 < 39*k := by
    unfold m
    linarith only [hz,hs,ha,Nat.div_mul_le_self N 5,hN]
  refine Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ (show crestValue (N*N)*2^(39*k) ≤ crestValue Y * (Y^180 * 2^31)
    by rw [← mul_assoc]; exact hv))
  rw [mul_assoc _ ((shellTop N*N)^b),mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (crest_pos _)
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy b))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 180))) ?_
  simp only [← pow_mul,← pow_add]
  unfold m at hr
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1<2)).mpr (by linarith only [hr])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
