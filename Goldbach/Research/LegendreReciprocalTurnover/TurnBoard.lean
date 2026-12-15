import Goldbach.Research.LegendreReciprocalTurnover.TurnFloor
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalBands.ReciprocalWaveRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

/-- Local price on a clipped board. Only the placed divisor digits are read. -/
def clippedPulse (N b x : ℕ) : ℤ :=
  if (placedDigits N x b N.sqrt).card ≤ 1 then placedScore N b x
  else min (placedScore N b x) 0

def boardRead (N b W t h : ℕ) :=
  ∑ x ∈ (board W t h).filter (isZRough b), clippedPulse N b x

variable {N b W t h x : ℕ}

theorem clipped_pulse_rebate (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    clippedPulse N b x + headRebate N x = if x.Prime then 1 else 0 := by
  let m := (struckLabels (gapPrimes b N.sqrt) x).card
  rw [clippedPulse, head_digits hx hr hb h1, placed_score_exact hx hr hb h1 hc]
  have h := first_order_rebate hx hw hW hr hb hc
  dsimp only at h
  by_cases hm : m ≤ 1
  · rw [ite_eq_left hm]
    rw [ite_eq_right (show ¬ (1 < m ∧ tileValue N x < 0) from
      fun hh => hm.not_gt hh.1),add_zero] at h
    exact h
  have ht := lt_of_not_ge hm
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
  obtain ⟨hi,hd⟩ := mem_filter.mp hp
  obtain ⟨hi,pp⟩ := mem_filter.mp hi
  have hnp : ¬ x.Prime := by
    intro hpx
    have hl := (mem_Ioc.mp hi).2.trans (Nat.sqrt_le_self N)
    rw [(Nat.prime_dvd_prime_iff_eq pp hpx).mp hd] at hl
    exact (mem_Ioc.mp hx).1.not_ge (hl.trans (by nlinarith))
  rw [ite_eq_right hm,ite_eq_right hnp,headRebate,fixed_short_labels hx hr,
    Nat.cast_sub ht.le,Nat.cast_one]
  have hn : 1 ≤ (m:ℤ) := by exact_mod_cast ht.le
  rcases le_total 0 (lateValue N x) with he|he
  · have hl := mul_le_mul_of_nonneg_right hn he
    rw [max_eq_left he,min_eq_left (sub_nonpos.mpr (by simpa only [one_mul] using hl))]
    ring
  have hl := mul_le_mul_of_nonpos_right hn he
  rw [max_eq_right he,min_eq_right (sub_nonneg.mpr (by simpa only [one_mul] using hl))]
  ring

theorem board_floor_rebate (hw : 0 < W) (hW : 2 ∣ W) (hf : board W t h ⊆ shellSet N)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    boardRead N b W t h +
      ∑ x ∈ (board W t h).filter (isZRough b), headRebate N x = (blockPure W t h:ℤ) := by
  rw [boardRead,←sum_add_distrib,←screened_prime_read hw hf (hc.trans (Nat.sqrt_le_self N)),
    ←sum_boole]
  apply sum_congr rfl
  intro x hx
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  exact clipped_pulse_rebate (hf ha) (mem_filter.mp ha).2 hW hr hb h1 hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
