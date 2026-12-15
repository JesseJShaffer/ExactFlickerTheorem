import Goldbach.Research.LegendreReciprocalTurnover.TurnReturn
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnDepth
import PrimePulseGenerator.PrimePulseGeneratorSource
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.PrimePulseGeneratorSource
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- A divisor reading at the physical offset x - N². No primality filter. -/
def placedDigits (N x l h : ℕ) :=
  (Ioc l h).filter fun d => bPulse d (N*N) (x-N*N) = 1

def placedUpper (N b x : ℕ) :=
  (placedDigits N x (icbrtNat (N*N+2*N)) N).filter fun d =>
    ∀ p ∈ placedDigits N x b N.sqrt, ¬p ∣ d

def placedScore (N b x : ℕ) : ℤ :=
  (1 - ((placedDigits N x b N.sqrt).card:ℤ)) *
  (1 - ((placedDigits N x N.sqrt (icbrtNat (N*N+2*N))).card:ℤ)) *
  (1 - ((placedUpper N b x).card:ℤ))

variable {N x b p l h : ℕ}

theorem placed_digit_iff (hx : x ∈ shellSet N) :
    p ∈ placedDigits N x l h ↔ l < p ∧ p ≤ h ∧ p ∣ x := by
  have hl := (mem_Ioc.mp hx).1
  rw [placedDigits,mem_filter,mem_Ioc,←and_assoc]
  apply and_congr_right
  intro hi
  have hh := Nat.add_sub_of_le hl.le
  rw [bPulse_eq_one_iff_dvd (Nat.zero_lt_of_lt hi.1)
    (by rw [hh]; exact Nat.one_le_of_lt hl),hh]

theorem placed_below_cube (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hl : b ≤ l) (h1 : 1 ≤ l)
    (hh : h ≤ icbrtNat (N*N+2*N)) (hp : p ∈ placedDigits N x l h) : p.Prime := by
  obtain ⟨hp,ht,hd⟩ := (placed_digit_iff hx).mp hp
  by_contra hn
  have hv := Nat.minFac_prime (h1.trans_lt hp).ne'
  have hm := above_bank_iff.mp hr _ hv ((Nat.minFac_dvd p).trans hd)
  exact ((ht.trans hh).trans_lt (cube_separation hb)).not_ge
    ((Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self
      (Nat.zero_lt_of_lt (hl.trans_lt hp)) hn))

theorem head_digits (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) :
    placedDigits N x b N.sqrt = struckLabels (gapPrimes b N.sqrt) x := by
  ext r
  rw [struckLabels,mem_filter,gapPrimes,mem_filter,mem_Ioc]
  constructor
  · intro hh
    obtain ⟨hl,ht,hd⟩ := (placed_digit_iff hx).mp hh
    exact ⟨⟨⟨hl,ht⟩,placed_below_cube hx hr hb le_rfl h1 (outer_cut_ge N) hh⟩,hd⟩
  rintro ⟨⟨⟨hl,ht⟩,_⟩,hd⟩
  exact (placed_digit_iff hx).mpr ⟨hl,ht,hd⟩

theorem middle_digits (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hw : b ≤ N.sqrt) :
    placedDigits N x N.sqrt (icbrtNat (N*N+2*N)) = innerBand N x := by
  have hN : icbrtNat (N*N+2*N) ≤ N := le_of_not_gt fun h =>
    (show N*N+2*N < (N+1)^3 by nlinarith).not_ge
      ((Nat.pow_le_pow_left h 3).trans (icbrtNat_spec _).1)
  ext r
  simp only [innerBand,lowerBand,mem_filter,proper_read_on_shell hx]
  constructor
  · intro hh
    obtain ⟨hl,ht,hd⟩ := (placed_digit_iff hx).mp hh
    exact ⟨⟨⟨placed_below_cube hx hr hb hw (h1.trans hw) le_rfl hh,ht.trans hN,hd⟩,ht⟩,hl⟩
  rintro ⟨⟨⟨_,_,hd⟩,ht⟩,hl⟩
  exact (placed_digit_iff hx).mpr ⟨hl,ht,hd⟩

/-- Every spurious upper digit is disabled by a lower digit of x itself.
    The same divisibility test removes a repeated factor at the diagonal. -/
theorem upper_digits (hx : x ∈ shellSet N) (hr : isZRough b x)
    (h1 : 1 ≤ b) (hw : b ≤ N.sqrt) : placedUpper N b x = outerBand N x := by
  ext r
  rw [placedUpper,mem_filter,placed_digit_iff hx,outerBand,upperBand,mem_filter,
    proper_read_on_shell hx]
  constructor
  · rintro ⟨⟨hl,ht,hd⟩,he⟩
    refine ⟨⟨?_,ht,hd⟩,hl⟩
    by_contra hn
    have hh := (h1.trans hw).trans_lt ((outer_cut_ge N).trans_lt hl)
    have hp := Nat.minFac_prime hh.ne'
    have hdiv := Nat.minFac_dvd r
    have hdv := hdiv.trans hd
    refine he r.minFac ((placed_digit_iff hx).mpr
      ⟨above_bank_iff.mp hr _ hp hdv,Nat.le_sqrt.mpr ?_,hdv⟩) hdiv
    simpa only [sq] using (Nat.minFac_sq_le_self (by linarith) hn).trans ht
  rintro ⟨⟨pp,ht,hd⟩,hl⟩
  refine ⟨⟨hl,ht,hd⟩,fun a ha hdv => ?_⟩
  obtain ⟨ha,hc,_⟩ := (placed_digit_iff hx).mp ha
  have he := (pp.eq_one_or_self_of_dvd a hdv)
  rcases he with h|h
  · linarith
  exact ((hc.trans (outer_cut_ge N)).trans_lt hl).ne h

theorem placed_score_exact (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hw : b ≤ N.sqrt) :
    placedScore N b x = lateValue N x -
      ((struckLabels (gapPrimes b N.sqrt) x).card:ℤ) * lateValue N x := by
  rw [placedScore,head_digits hx hr hb h1,middle_digits hx hr hb h1 hw,
    upper_digits hx hr h1 hw,lateValue]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
