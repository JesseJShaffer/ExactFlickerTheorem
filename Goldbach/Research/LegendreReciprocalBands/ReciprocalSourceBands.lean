import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

/-- Both bands count distinct proper prime sources at a single physical address. -/
def lowerBand (z x : ℕ) := (actualProperSources x).filter (· ≤ z)
def upperBand (z x : ℕ) := (actualProperSources x).filter (z < ·)

variable {N x y z p q : ℕ}

theorem proper_read_on_shell (hx : x ∈ shellSet N) :
    p ∈ actualProperSources x ↔ p.Prime ∧ p ≤ N ∧ p ∣ x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  rw [mem_actualProperSources_iff (show 1 ≤ x from Nat.one_le_of_lt hl)]
  have he : p*p ≤ x ↔ p ≤ N := ⟨fun h => le_of_not_gt fun h' =>
    (show N*N + 2*N < (N+1)*(N+1) by nlinarith).not_ge
      (((Nat.mul_le_mul h' h').trans h).trans hu),
    fun h => (Nat.mul_le_mul h h).trans hl.le⟩
  rw [he]

theorem band_partition (z x : ℕ) :
    (lowerBand z x).card + (upperBand z x).card = (actualProperSources x).card := by
  simpa only [lowerBand,upperBand,not_le] using
    (card_filter_add_card_filter_not (s := actualProperSources x) (· ≤ z))

theorem band_empty_iff (hx : x ∈ shellSet N) :
    (lowerBand z x).card = 0 ∧ (upperBand z x).card = 0 ↔ x.Prime := by
  rw [← Nat.add_eq_zero_iff, band_partition, card_eq_zero,
    actualProperSources_empty_iff_prime (shell_bounds hx).1]

theorem source_pair_divides (hx : x ∈ shellSet N)
    (hp : p ∈ actualProperSources x) (hq : q ∈ actualProperSources x) (hne : p ≠ q) :
    p*q ∣ x := by
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp hq
  exact ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd dp dq

/-- Two upper strikes force a lower source. This direction needs no head screen. -/
theorem upper_pair_forces_lower (hx : x ∈ shellSet N)
    (hu : x < (z+1)^3) (ht : 1 < (upperBand z x).card) :
    0 < (lowerBand z x).card := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp ht
  obtain ⟨hp,hpz⟩ := mem_filter.mp hp
  obtain ⟨hq,hqz⟩ := mem_filter.mp hq
  have hpN := ((proper_read_on_shell hx).mp hp).2.1
  have hqN := ((proper_read_on_shell hx).mp hq).2.1
  obtain ⟨d,hd⟩ := source_pair_divides hx hp hq hne
  have hl := (mem_Ioc.mp hx).1
  rw [hd] at hl hu
  have h2 : 1 < d := lt_of_not_ge fun h =>
    hl.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul hpN hqN) h).trans (by simp))
  have hz : d ≤ z := le_of_not_gt fun h => hu.not_ge (by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpz hqz) h)
  have hc := (Nat.minFac_le (show 0 < d by linarith)).trans hz
  have hdv : d.minFac ∣ x := by rw [hd]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd d) _
  exact card_pos.mpr ⟨d.minFac,mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
    ⟨Nat.minFac_prime h2.ne',hc.trans (hpz.le.trans hpN),hdv⟩,hc⟩⟩

/-- At the reciprocal cut, two lower and two upper sources would
    give two disjoint products each strictly above the square root. -/
theorem separated_pair_exclusion (hx : x ∈ shellSet N)
    (hcros : N < (y+1)*(z+1)) (hp : p ∈ lowerBand z x) (hq : q ∈ lowerBand z x)
    (hpq : p ≠ q) (yp : y < p) (yq : y < q) :
    (upperBand z x).card ≤ 1 := by
  by_contra! ht
  obtain ⟨r,hr,s,hs',hrs⟩ := one_lt_card.mp ht
  obtain ⟨hp,ap⟩ := mem_filter.mp hp
  obtain ⟨hq,aq⟩ := mem_filter.mp hq
  obtain ⟨hr,ar⟩ := mem_filter.mp hr
  obtain ⟨hs',as'⟩ := mem_filter.mp hs'
  have hd := source_pair_divides hx hp hq hpq
  have he := source_pair_divides hx hr hs' hrs
  obtain ⟨pp,_,_⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,_⟩ := (proper_read_on_shell hx).mp hq
  have pr := ((proper_read_on_shell hx).mp hr).1
  have ps := ((proper_read_on_shell hx).mp hs').1
  have hg : (p*q).Coprime (r*s) := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_primes pp pr, Nat.coprime_primes pp ps,
      Nat.coprime_primes pq pr, Nat.coprime_primes pq ps]
    exact ⟨⟨(ap.trans_lt ar).ne,(ap.trans_lt as').ne⟩,⟨(aq.trans_lt ar).ne,(aq.trans_lt as').ne⟩⟩
  have ha := hcros.trans_le (Nat.mul_le_mul yp ar)
  have hb := hcros.trans_le (Nat.mul_le_mul yq as')
  have h4 := hg.mul_dvd_of_dvd_of_dvd hd he
  rw [mul_mul_mul_comm] at h4
  obtain ⟨u,hu⟩ := h4
  have h0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ Nat.one_le_of_lt (mem_Ioc.mp hx).1 :
    0 < p*r*(q*s)*u)
  rw [hu,mul_assoc (p*r),mul_comm (p*r)] at hx
  have hsmall := (reciprocal_shell_cut hx).mpr ha
  exact hb.not_ge ((Nat.le_mul_of_pos_right _ h0).trans hsmall)

theorem no_double_mixed_pair (hx : x ∈ shellSet N) (hc : isZRough y x)
    (hcros : N < (y+1)*(z+1)) (hs : 1 < (lowerBand z x).card) :
    (upperBand z x).card ≤ 1 := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hs
  refine separated_pair_exclusion hx hcros hp hq hpq ?_ ?_
  · obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp (mem_filter.mp hp).1
    exact above_bank_iff.mp hc p pp dp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp (mem_filter.mp hq).1
  exact above_bank_iff.mp hc q pq dq

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
