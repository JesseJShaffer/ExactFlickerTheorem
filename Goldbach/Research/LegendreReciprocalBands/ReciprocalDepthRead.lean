import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import PrimePulseGenerator.PrimePulseGeneratorSource
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimePulseGeneratorSource
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open LimitsAndBounds.GPFownershipRules

variable {N x y z n t r : ℕ}

/-- The strike list on an arbitrary physical tile. The generating stage only
    needs to cover z. Neither the square frontier nor a future source enters. -/
def bankStrikes (n z A t r : ℕ) := (generatedStage n).bank.filter
  (fun p => p ≤ z ∧ bPulse p (t*A) r = 1)

theorem bank_strikes_exact {A : ℕ} (hb : z ≤ (generatedStage n).bankLead)
    (hx : 1 ≤ t*A+r) :
    bankStrikes n z A t r = (primeDivisorSupport (t*A+r)).filter (· ≤ z) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := generatedStage_invariant n
  ext p
  rw [bankStrikes,mem_filter,mem_filter,mem_primeDivisorSupport_iff hx,h p]
  constructor
  · rintro ⟨⟨_,_,hp⟩,hz,hp'⟩
    exact ⟨⟨hp,(bPulse_eq_one_iff_dvd hp.pos hx).mp hp'⟩,hz⟩
  · rintro ⟨⟨hp,hd⟩,hz⟩
    exact ⟨⟨hp.two_le,hz.trans hb,hp⟩,hz,(bPulse_eq_one_iff_dvd hp.pos hx).mpr hd⟩

theorem bank_generated_read {A : ℕ} (hb : z ≤ (generatedStage n).bankLead)
    (hx : 1 ≤ t*A+r) :
    bankPart z (t*A+r) = ∏ p ∈ bankStrikes n z A t r, p ^ vpNat p (t*A+r) := by
  rw [bank_strikes_exact hb hx,bankPart]
  refine prod_congr rfl fun p hp => ?_
  rw [shadow_depth_eq_primeEX ((mem_primeDivisorSupport_iff hx).mp (mem_filter.mp hp).1).1 hx]

theorem bank_rank_read (hx : x ∈ shellSet N) (hz : z ≤ N) :
    primeDivisorSupport (bankPart z x) = lowerBand z x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd := Nat.pos_of_dvd_of_pos (bank_dvd z hx1) hx1
  ext p
  rw [mem_primeDivisorSupport_iff hd,lowerBand,mem_filter,proper_read_on_shell hx]
  exact ⟨fun ⟨hp,h⟩ => by
    obtain ⟨he,hp'⟩ := (bank_support hx1 hp).mp h
    exact ⟨⟨hp,hp'.trans hz,he⟩,hp'⟩,
    fun ⟨⟨hp,_,he⟩,hp'⟩ => ⟨hp,(bank_support hx1 hp).mpr ⟨he,hp'⟩⟩⟩

/-- Same-address credit computed entirely on the absorbed product. -/
def bankCredit (N z x : ℕ) :=
  if bankPart z x ≤ N ∨ bankPart z x = x then smallOmega (bankPart z x)-1 else 0

theorem lower_credit_exact (hx : x ∈ shellSet N) (hz : z ≤ N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) :
    bankCredit N z x = missedLowerRepeats z x := by
  rw [bankCredit,missedLowerRepeats,smallOmega,bank_rank_read hx hz]
  by_cases hs : 1 < (lowerBand z x).card
  · simp only [upper_band_from_bank hx (two_lower_bank_horizon hx hc he hs)]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hs)]

theorem bank_four_absorbs (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hy : N < (y+1)^3)
    (h4 : 4 ≤ bigOmega (bankPart z x)) : bankPart z x = x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd := bank_dvd z hx1
  have hp := Nat.pos_of_dvd_of_pos hd hx1
  have hr : isZRough y (bankPart z x) := fun p hm h => hc p hm (h.trans hd)
  have hb : (y+1)^4 ≤ bankPart z x :=
    le_of_not_gt (fun h => h4.not_gt (power_stretch_reverse_backfill_omega_lt hp hr h))
  have hi := Nat.mul_div_cancel' hd
  let v := x / bankPart z x
  have hv : 1 ≤ v := Nat.pos_of_mul_pos_left (hi.symm ▸ hx1 : 0 < bankPart z x * v)
  rcases Nat.eq_or_lt_of_le hv with h | h
  · change bankPart z x * v = x at hi
    rwa [← h,mul_one] at hi
  have hm : z < v := (above_head h (bank_residual_clear z hx1)).trans_le (Nat.minFac_le hv)
  have hu : x < (N+1)*(N+1) := by nlinarith [(mem_Ioc.mp hx).2]
  have hgo : (N+1)*(N+1) ≤ bankPart z x * v := calc
    _ ≤ (y+1)^3*((y+1)*(z+1)) := Nat.mul_le_mul hy he
    _ = (y+1)^4*(z+1) := by ring
    _ ≤ _ := Nat.mul_le_mul hb hm
  exact (hu.not_ge (hgo.trans hi.le)).elim

/-- Low multiplicity three cannot absorb a nonconstant odd triple.
    Repeated powers and distinct labels have separate roles. -/
theorem bank_full_needs_four (hx : x ∈ shellSet N) (ho : Odd x)
    (hz : z^3 ≤ N*N+2*N) (hs : 1 < (lowerBand z x).card) (hd : bankPart z x = x) :
    4 ≤ bigOmega (bankPart z x) := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hs
  obtain ⟨hp,hpz⟩ := mem_filter.mp hp
  obtain ⟨hq,hqz⟩ := mem_filter.mp hq
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp hq
  have hh := below_cube_pair hz hpz hqz (ho.of_dvd_nat dp) (ho.of_dvd_nat dq) hne
  obtain ⟨u,hu⟩ := source_pair_divides hx hp hq hne
  have hul : z < u := Nat.lt_of_mul_lt_mul_left
    ((hh.trans_lt (mem_Ioc.mp hx).1).trans_eq hu)
  have hu2 := pp.two_le.trans (hpz.trans hul.le)
  have hup : 0 < u := by linarith
  have hc : ¬u.Prime := by
    intro hp'
    have hv : u ∣ bankPart z x := by rw [hd,hu]; exact dvd_mul_left _ _
    exact hul.not_ge ((bank_support (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hp').mp hv).2
  have ht : 1 < bigOmega u := lt_of_le_of_ne ((clock_nonunit hu2).trans (clock_bounds hup))
    (fun h => hc (bigOmega_eq_one_imp_prime hu2 h.symm))
  rw [hd,hu,(clock_hyperbola (Nat.mul_pos pp.pos pq.pos) hup).1,
    (clock_hyperbola pp.pos pq.pos).1,bigOmega_prime_eq_one pp,bigOmega_prime_eq_one pq]
  linarith

/-- Distinct exterior triprimes pay one unit. A fully absorbed row
    pays its horizontal excess. The intermediate vertical tier pays zero. -/
def depthCredit (N z x : ℕ) :=
  let d := bankPart z x
  if 4 ≤ bigOmega d then smallOmega d - 1
  else if bigOmega d = 2 ∧ smallOmega d = 2 ∧ d ≤ N then 1 else 0

theorem sixth_depth_credit (hx : x ∈ shellSet N) (ho : Odd x) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hy : N < (y+1)^3) (hz : z^3 ≤ N*N+2*N) (hl : z ≤ N) :
    depthCredit N z x = missedLowerRepeats z x := by
  let d := bankPart z x
  have hd := bank_dvd z (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  have hd1 := Nat.pos_of_dvd_of_pos hd (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  have hr : isZRough y d := fun p hm h => hc p hm (h.trans hd)
  have hcard : smallOmega d = (lowerBand z x).card := congrArg card (bank_rank_read hx hl)
  rw [← lower_credit_exact hx hl hc he]
  change (if 4 ≤ bigOmega d then smallOmega d - 1 else
    if bigOmega d = 2 ∧ smallOmega d = 2 ∧ d ≤ N then 1 else 0) =
      if d ≤ N ∨ d = x then smallOmega d - 1 else 0
  by_cases h4 : 4 ≤ bigOmega d
  · have heq : d = x := bank_four_absorbs hx hc he hy h4
    rw [ite_eq_left h4,ite_eq_left (Or.inr heq)]
  rw [ite_eq_right h4]
  by_cases hs : 1 < smallOmega d
  · have hn : d ≠ x := fun hh =>
      h4 (bank_full_needs_four hx ho hz (hs.trans_eq hcard) hh)
    by_cases h : d ≤ N
    · have ht := power_stretch_reverse_backfill_omega_lt hd1 hr (h.trans_lt hy)
      have hb : smallOmega d ≤ bigOmega d := clock_bounds hd1
      have h2 : bigOmega d = 2 := by linarith
      have hs2 : smallOmega d = 2 := by linarith
      simp [h,h2,hs2]
    · simp [h,hn]
  · have h1 := le_of_not_gt hs
    have hn : smallOmega d ≠ 2 := by linarith
    simp [hn,Nat.sub_eq_zero_of_le h1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
