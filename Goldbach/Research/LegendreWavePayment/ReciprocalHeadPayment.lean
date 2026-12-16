import Goldbach.Research.LegendreWavePayment.ReciprocalSpill
import Goldbach.Research.LegendreWavePayment.ReciprocalExpiration
import Goldbach.Research.JhObstruction.JhHeadTurnover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

variable {x y z b W t h N q n : ℕ}

theorem spill_at_payment (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hy : y ≤ z) (hb : z ≤ b) (hn : b ≤ N) :
    (spillAt z x).card = upperCredit N z b x + unpaid N b x := by
  have ha := unpaid_scan_transfer hx hc he hu hb hn
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hl := Nat.pos_of_dvd_of_pos (bank_dvd z hx1) hx1
  by_cases h : 1 < bankPart z x ∧ bankPart z x ≤ N
  · rw [unpaid,ite_eq_left h,ite_eq_left h,add_comm] at ha
    simpa [spillAt,upperCredit,h.1.ne',h.2.not_gt] using ha
  rw [unpaid,ite_eq_right h,ite_eq_right h,add_zero] at ha
  rw [← ha,add_zero]
  by_cases hd : bankPart z x = 1
  · simp [spillAt,upperCredit,hd]
  have hn' : ¬x.Prime := by
    intro hp
    exact hd ((bank_unit_iff hx1).mpr (above_bank_iff.mpr fun p hpr hv => by
      rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hv]
      exact (hb.trans hn).trans_lt
        ((show N ≤ N*N by nlinarith).trans_lt (mem_Ioc.mp hx).1)))
  have hh := (upper_credit_or_unread (b := b) hx hc he hu hy (hb.trans hn)).resolve_right
    (fun hr => h ⟨hr.2.1.one_lt,hr.2.2.2.1.trans (hb.trans hn)⟩)
  simpa [hd,hn',spillAt] using hh.symm

def waveReturn (W t h N y z b : ℕ) :=
  ∑ x ∈ (spanW W t h).filter (isZRough y), upperCredit N z b x

def waveUnread (W t h N y b : ℕ) :=
  ∑ x ∈ (spanW W t h).filter (isZRough y), unpaid N b x

/-- Exact transposition of the existing Jh cofactor difference. -/
theorem wave_spill_payment (hw : 0 < W) (ht : 1 ≤ t)
    (hf : spanW W t h ⊆ shellSet N) (hc : (t+h)*W-1 < (z+1)^3)
    (hl : 2 ≤ y) (hy : y ≤ z) (hq : q ≤ z+1) (he : N < (y+1)*(z+1))
    (hb : z ≤ b) (hn : b ≤ N) :
    headSpill W t h q z y = waveReturn W t h N y z b + waveUnread W t h N y b := by
  rw [head_spill_transpose hw ht hf hc hl hy hq,waveReturn,waveUnread,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hs,hr⟩ := mem_filter.mp hx
  exact spill_at_payment (hf hs) hr he
    ((Nat.le_sub_one_of_lt (mem_Ico.mp hs).2).trans_lt hc) hy hb hn

theorem wave_unread_zero (hf : spanW W t h ⊆ shellSet N)
    (hc : (t+h)*W-1 < (y+1)*(b+1)^2) (hy : y ≤ b)
    (he : N < (y+1)*(b+1)) : waveUnread W t h N y b = 0 := by
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨hs,hr⟩ := mem_filter.mp hx
  have hu := (Nat.le_sub_one_of_lt (mem_Ico.mp hs).2).trans_lt hc
  have hv : x < (b+1)^3 := hu.trans_le (by
    rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hy))
  by_cases hd : 1 < bankPart b x ∧ bankPart b x ≤ N
  · rw [unpaid,ite_eq_left hd]
    by_contra! hh
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    obtain ⟨_,hD,_,q,_,hq,_,hv',_⟩ := short_bank_upper_pair (hf hs) hr he hv hd.1 hd.2 hp
    have ha := Nat.mul_div_cancel' (bank_dvd b (Nat.one_le_of_lt (mem_Ioc.mp (hf hs)).1))
    rw [hv'] at ha
    exact hu.not_ge (by rw [sq]; exact
      (Nat.mul_le_mul hD (Nat.mul_le_mul (mem_filter.mp hp).2 hq)).trans ha.le)
  · simp only [unpaid,ite_eq_right hd]

/-- The corrected margin differs from the indexed P-1 count by precisely
    the unvisited upper pairs, with the diagonal charged only once. -/
theorem generated_wave_payment (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hf : spanW W t h ⊆ shellSet N) (hc : (t+h)*W-1 < (z+1)^3)
    (hl : 2 ≤ y) (hy : y ≤ z) (hq : genPrimeAt (n+1) ≤ z+1)
    (he : N < (y+1)*(z+1)) (hb : z ≤ b) (hn : b ≤ N) :
    let q := genPrimeAt (n+1)
    headSupply W t h q z + waveReturn W t h N y z b + waveUnread W t h N y b =
      blockPure W t h + headBill W t h q z y := by
  intro q
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  rw [add_assoc,← wave_spill_payment (by linarith : 0 < W) ht hf hc hl hy hq he hb hn]
  exact cofactor_head_balance hw ht (by rwa [pow_succ,sq] at hc) hy

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
