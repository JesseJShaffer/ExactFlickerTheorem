import ReciprocalRepeatCount
import ReciprocalFifthStage
import RankRulerSchedule
import AnalyticBankBudget
import AnalyticSignedHead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

noncomputable section

variable {N : ℕ}

theorem exponent_cost_small {b : ℕ} (hb : 32 ≤ b) : 1000000*b ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    linarith

theorem repeat_price (hl : 4000000000 ≤ Nat.log 2 N) :
    headGain (rankRuler N) * (repeatedRows N (rankRuler N)).card ≤
      2*(N:ℝ)*(1/10000) := by
  let r := rankRuler N
  let S := repeatedRows N r
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hb : 32 ≤ bankExponent N := by linarith only [hl,(bank_scale hu).2]
  have hr : 1000000*(bankExponent N:ℝ) ≤ r := by
    exact_mod_cast (show 1000000*bankExponent N ≤ r from exponent_cost_small hb)
  obtain ⟨h1,h2,_⟩ := fifth_stage hu
  have h3 : r^3 ≤ N := (Nat.pow_le_pow_left h1 _).trans
    ((Nat.pow_le_pow_right (le_trans (Nat.zero_lt_of_lt (rank_ruler_under hu).1) h1)
      (by norm_num : 3 ≤ 5)).trans h2)
  have h4 : (r:ℝ)*S.card ≤ 5*N := by exact_mod_cast repeat_count (rank_ruler_under hu).1 h3
  have h5 := Nat.cast_nonneg (α:=ℝ) S.card
  have h6 := (rank_bank_cost hl).2.2
  dsimp only [S,r] at hr h4 h5
  linarith only [mul_le_mul_of_nonneg_right hr h5, mul_le_mul_of_nonneg_right h6 h5,
    h4,Nat.cast_nonneg (α:=ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
