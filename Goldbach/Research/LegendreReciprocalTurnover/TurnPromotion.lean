import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnBoard
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnFloor
import Goldbach.Research.JhObstruction.JhHeadPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N b W q t h : ℕ}

theorem board_promoted_filter (hq : q.Prime) (W t h : ℕ) :
    board (q*W) t h = afterStrike (board W (t*q) (h*q)) q := by
  ext x
  simp only [board, spanW, afterStrike, mem_filter, (promoted_marks W q t h).1,
    (promoted_marks W q t h).2, Nat.coprime_mul_iff_right]
  rw [Nat.coprime_comm (n := x) (m := q), hq.coprime_iff_not_dvd]
  exact ⟨fun a => ⟨⟨a.1,a.2.2⟩,a.2.1⟩,fun a => ⟨a.1.1,a.2,a.1.2⟩⟩

theorem promoted_bank_read (hq : q.Prime) (W t h b : ℕ) :
    (board (q*W) t h).filter (isZRough b) =
      afterStrike ((board W (t*q) (h*q)).filter (isZRough b)) q := by
  ext x
  simp only [board_promoted_filter hq,afterStrike,mem_filter]
  exact ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩

/-- A common cut can only improve by the collisions actually removed. -/
theorem promotion_gain (hw : 2 ≤ W) (hW : 2 ∣ W) (hq : q.Prime) (ht : 1 ≤ t)
    (hf : board W (t*q) (h*q) ⊆ shellSet N)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    boardRead N b (q*W) t h = boardRead N b W (t*q) (h*q) +
      strikeMass (headRebate N) ((board W (t*q) (h*q)).filter (isZRough b)) q := by
  have h0 : 0 < W := by linarith
  have hf' : board (q*W) t h ⊆ shellSet N := by
    rw [board_promoted_filter hq]
    exact Subset.trans (filter_subset _ _) hf
  have a := board_floor_rebate h0 hW hf hb h1 hc
  have b' := board_floor_rebate (Nat.mul_pos hq.pos h0) (dvd_mul_of_dvd_right hW q)
    hf' hb h1 hc
  rw [promoted_prime_slots hw hq.two_le ht, promoted_bank_read hq] at b'
  have c := strike_partition (headRebate N) ((board W (t*q) (h*q)).filter (isZRough b)) q
  linarith

theorem promotion_below_head (hq : q.Prime) (hb : q ≤ b) (W t h N : ℕ) :
    boardRead N b (q*W) t h = boardRead N b W (t*q) (h*q) := by
  rw [boardRead,boardRead,promoted_bank_read hq,afterStrike]
  have H (x : ℕ) (hx : x ∈ (board W (t*q) (h*q)).filter (isZRough b)) : ¬ q ∣ x :=
    fun hd => (above_bank_iff.mp (mem_filter.mp hx).2 q hq hd).not_ge hb
  rw [filter_true_of_mem H]

/-- The change at a ruler promotion is local to the bank through the
    shell cube root, even if the old and new scores use longer columns. -/
theorem promotion_from_lower (hw : 2 ≤ W) (hW : 2 ∣ W) (hq : q.Prime) (ht : 1 ≤ t)
    (hf : board W (t*q) (h*q) ⊆ shellSet N)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    boardRead N b (q*W) t h = boardRead N b W (t*q) (h*q) +
      strikeMass (lowerRebate N b) ((board W (t*q) (h*q)).filter (isZRough b)) q := by
  rw [promotion_gain hw hW hq ht hf hb h1 hc]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,hr⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact (lower_rebate_exact (hf ha) hr hb h1 hc).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
