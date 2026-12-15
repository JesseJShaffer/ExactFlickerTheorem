import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open PrimePulseGenerator.PrimePulseGeneratorSource
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {N x y z d p q : ℕ}

/-- No prime test above the fourth-root bank. Every nontrivial short divisor
    at a clear address is itself an exact proper prime source. -/
theorem short_pulse_proper (hx : x ∈ shellSet N) (hc : isZRough N.sqrt x) :
    d ∈ actualProperSources x ↔ 1 < d ∧ d ≤ N ∧ bPulse d 0 x = 1 := by
  have hpos := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  rw [proper_read_on_shell hx]
  constructor
  · rintro ⟨hd,ht,h⟩
    exact ⟨hd.one_lt,ht,(bPulse_eq_one_iff_dvd hd.pos (by simpa using hpos)).mpr (by simpa)⟩
  · rintro ⟨hd,ht,h⟩
    have hdv : d ∣ x := by
      simpa using (bPulse_eq_one_iff_dvd (Nat.one_le_of_lt hd)
        (show 1 ≤ 0+x by simpa using hpos)).mp h
    refine ⟨?_,ht,hdv⟩
    by_contra hnp
    have hp := Nat.minFac_prime hd.ne'
    have he := above_bank_iff.mp hc d.minFac hp ((Nat.minFac_dvd d).trans hdv)
    exact he.not_ge (Nat.le_sqrt.mpr (by
      simpa only [sq] using (Nat.minFac_sq_le_self (by linarith) hnp).trans ht))

def oddClip (m : ℕ) := if Odd m then m else m-1

/-- One odd cofactor per long column, including at both physical edges. -/
theorem long_column_address (hx : x ∈ shellSet N) (ho : Odd x) (hd : N < d)
    (h : d ∣ x) : d * oddClip ((N*N+2*N)/d) = x := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨hl,ht⟩ := mem_Ioc.mp hx
  have hd' := Nat.one_le_of_lt hd
  have huo := ho.of_dvd_nat (dvd_mul_left u d)
  have hu : u ≤ (N*N+2*N)/d := (Nat.le_div_iff_mul_le hd').mpr (by rwa [mul_comm])
  have hv : (N*N+2*N)/d < u+2 := (Nat.div_lt_iff_lt_mul hd').mpr (by nlinarith)
  rcases Nat.eq_or_lt_of_le hu with he | he
  · simp only [← he,oddClip,ite_eq_left huo]
  · have heq : (N*N+2*N)/d = u+1 := by linarith
    rw [heq, oddClip, ite_eq_right (Nat.not_odd_iff_even.mpr huo.add_one),Nat.add_sub_cancel]

/-- The lifted upper endpoint uses q as the first axis and p as the second. -/
def mixedAddress (N p q : ℕ) := p*q*oddClip ((N*N+2*N)/q/p)

theorem mixed_endpoint_carry (hp : 0 < p) (hq : 0 < q) :
    let U := N*N+2*N
    mixedAddress N p q + (U%q + q*(U/q%p)) +
      (if Odd (U/q/p) ∨ U/q/p = 0 then 0 else p*q) = U := by
  intro U
  have h := (lifted_quotient_remainder_identity U q p hq hp).1
  change p*q*oddClip (U/q/p) + _ + _ = _
  by_cases ht : Odd (U/q/p)
  · simpa [oddClip,ht] using h
  by_cases hv : U/q/p = 0
  · simp [oddClip,hv] at h ⊢
    exact h
  simp only [oddClip,ht,hv,or_self,ite_false]
  have he := congrArg (fun a => p*q*a) (Nat.sub_add_cancel (show 1 ≤ U/q/p from Nat.pos_of_ne_zero hv))
  rw [mul_add,mul_one] at he
  rw [add_right_comm,he,h]

def crossedAt (z x : ℕ) := lowerBand z x ×ˢ upperBand z x

theorem mixed_address_exact (hx : x ∈ shellSet N) (ho : Odd x) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (h : (p,q) ∈ crossedAt z x) :
    N < p*q ∧ mixedAddress N p q = x := by
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨hp,hpz⟩ := mem_filter.mp hp
  obtain ⟨hq,hqz⟩ := mem_filter.mp hq
  have hpr := (proper_read_on_shell hx).mp hp
  have hlo := above_bank_iff.mp hc p hpr.1 hpr.2.2
  have hlt : N < p*q := he.trans_le (Nat.mul_le_mul hlo hqz)
  refine ⟨hlt,?_⟩
  rw [mixedAddress,Nat.div_div_eq_div_mul, mul_comm q p]
  exact long_column_address hx ho hlt (source_pair_divides hx hp hq (hpz.trans_lt hqz).ne)

/-- The same source pair cannot pay two addresses, even in different subwaves. -/
theorem crossed_unique_on_clip {A : Finset ℕ}
    (ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x ∧ isZRough y x)
    (he : N < (y+1)*(z+1)) :
    (↑A : Set ℕ).PairwiseDisjoint (crossedAt z) := by
  intro a ha' b hb' hn
  apply disjoint_left.mpr
  rintro ⟨p,q⟩ h1 h2
  obtain ⟨al,ao,ac⟩ := ha a ha'
  obtain ⟨bl,bo,bc⟩ := ha b hb'
  exact hn ((mixed_address_exact al ao ac he h1).2.symm.trans
    (mixed_address_exact bl bo bc he h2).2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
