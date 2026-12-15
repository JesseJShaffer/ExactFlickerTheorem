import Goldbach.Research.LegendreReciprocalTurnover.TurnFloor
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b x : ℕ}

theorem paired_cube_cut (hb : N < (b+1)^3) :
    N < (b+1)*(icbrtNat (N*N+2*N)+1) := by
  apply lt_of_not_ge
  intro he
  have hz := (icbrtNat_spec (N*N+2*N)).2
  have h := Nat.mul_lt_mul_of_lt_of_lt hb
    (lt_of_le_of_lt (Nat.le_add_right _ _) hz : N*N < (icbrtNat (N*N+2*N)+1)^3)
  rw [← mul_pow] at h
  exact h.not_ge ((Nat.pow_le_pow_left he 3).trans (by ring_nf; exact le_rfl))

/-- Full PrimeEX heights stop at z. The sign on every two-strike tile
    is obtained without looking at any source in the outer band. -/
def lowerSign (N x : ℕ) : ℤ :=
  let z := icbrtNat (N*N+2*N)
  let D := bankPart z x
  if D ≤ N ∨ D = x then 1 - ((placedDigits N x N.sqrt z).card:ℤ) else 0

theorem lower_sign_exact (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (hh : 1 < (lowerBand (icbrtNat (N*N+2*N)) x).card) :
    lowerSign N x = lateValue N x := by
  let z := icbrtNat (N*N+2*N)
  have he := paired_cube_cut hb
  have ht := upper_band_from_bank hx (two_lower_bank_horizon hx hr he hh)
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hh
  have above (r : ℕ) (h : r ∈ lowerBand z x) : b < r := by
    obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp (mem_filter.mp h).1
    exact above_bank_iff.mp hr _ pp hd
  have hle := separated_pair_exclusion hx he hp hq hpq (above _ hp) (above _ hq)
  dsimp only [lowerSign]
  rw [middle_digits hx hr hb h1 hc,lateValue,outerBand]
  split
  · rename_i h
    rw [ht.mpr h]
    norm_num
  rename_i h
  have ho := le_antisymm hle (Nat.one_le_iff_ne_zero.mpr (mt ht.mp h))
  rw [ho]
  norm_num

def lowerRebate (N b x : ℕ) : ℤ :=
  (((placedDigits N x b N.sqrt).card-1:ℕ):ℤ) * max (lowerSign N x) 0

theorem lower_rebate_exact (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    lowerRebate N b x = headRebate N x := by
  rw [lowerRebate,headRebate,head_digits hx hr hb h1,←fixed_short_labels hx hr]
  by_cases h : 1 < (lowerBand N.sqrt x).card
  · have hs : lowerBand N.sqrt x ⊆ lowerBand (icbrtNat (N*N+2*N)) x :=
      fun _ hp =>
        mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans (outer_cut_ge N)⟩
    rw [lower_sign_exact hx hr hb h1 hc (h.trans_le (card_le_card hs))]
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
