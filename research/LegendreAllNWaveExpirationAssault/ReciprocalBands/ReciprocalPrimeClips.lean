import ReciprocalCoreEdges
import ChargedColumns
import RulerPulsePromotion
import LayeredBank
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.FactorialPrimorialGeneratorSource LegendreClosure.KorialFTDMFilterBank

variable {N L r x p s : ℕ}

theorem gate_of_bank (hx : 1 ≤ x) (r : ℕ) :
    waveGate r 1 x = if isZRough r x then 1 else 0 := by
  have h : x.Coprime (primorialUpTo r) ↔ isZRough r x := by
    constructor
    · intro hc
      apply above_bank_iff.mpr
      intro p hp hd
      exact lt_of_not_ge fun ht =>
        (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,hp,hd,(prime_dvd_primorialUpTo_iff hp).mpr ht⟩) hc
    intro hc
    exact Nat.coprime_of_dvd fun p hp hd h' =>
      (above_bank_iff.mp hc p hp hd).not_ge ((prime_dvd_primorialUpTo_iff hp).mp h')
  simp only [waveGate,prefix_pulse_eq hx (le_refl 1),h,one_dvd,and_true]

theorem core_to_quotient (hs : s < L) (hp : 0 < p) (r N : ℕ) :
    (channelHitCount ((commonCore N L).filter (isZRough r)) p : ℤ) ≤
    ∑ j ∈ markedColumn (N*N+s) (2*N-L) p, waveGate r 1 j := by
  let Q := markedColumn (N*N+s) (2*N-L) p
  have hi : (∑ j ∈ Q, waveGate r 1 j) = ((Q.filter (isZRough r)).card:ℤ) := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun j hj => by
      have hj' : 1 ≤ j := (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1
      rw [gate_of_bank hj']
      simp
  rw [hi]
  refine Int.ofNat_le.mpr (card_le_card_of_injOn (fun x => x/p) ?_ ?_)
  · intro x hx
    obtain ⟨hh,hd⟩ := mem_filter.mp hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hh
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    have he := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp,he]
      linarith
    · rw [Nat.le_div_iff_mul_le hp,he]
      have hl : L ≤ 2*N := by linarith [Nat.sub_le (N*N+2*N) L]
      have h : N*N+2*N-L = N*N+(2*N-L) := Nat.add_sub_assoc hl _
      linarith
    exact (bilateral_read.mp (show isZRough r (x/p*p) by rwa [he])).1
  intro x hx y hy h
  exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
    ((congrArg (· * p) h).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))

theorem clipped_demand (N L r : ℕ) (hp : 0 < p) :
    ((L * channelHitCount ((commonCore N L).filter (isZRough r)) p:ℕ):ℤ) ≤
    ∑ s ∈ range L, ∑ j ∈ markedColumn (N*N+s) (2*N-L) p, waveGate r 1 j := by
  have h := sum_le_sum (s := range L) (fun s hs => core_to_quotient (mem_range.mp hs) hp r N)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul] using h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
