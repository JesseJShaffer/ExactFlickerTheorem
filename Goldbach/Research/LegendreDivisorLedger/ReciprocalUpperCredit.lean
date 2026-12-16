import Goldbach.Research.LegendreDivisorLedger.ReciprocalPairScan

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {x y z b N p : ℕ}

/-- Credit paid before querying any upper prime label at the physical address. -/
def upperCredit (N z b x : ℕ) :=
  let d := bankPart z x
  if d = 1 then 0 else if N < d then (if d < x then 1 else 0)
    else (pairRead z b (x/d)).card

theorem bank_unit_iff (hx : 1 ≤ x) : bankPart z x = 1 ↔ isZRough z x := by
  rw [above_bank_iff]
  constructor
  · intro hd p hp h
    by_contra! hl
    have hh := (bank_support hx hp).mpr ⟨h,hl⟩
    exact hp.not_dvd_one (hd ▸ hh)
  · intro hr
    by_contra hn
    have hp := Nat.minFac_prime hn
    have ht := (bank_support hx hp).mp (Nat.minFac_dvd _)
    exact (hr _ hp ht.1).not_ge ht.2

theorem pair_read_or_miss (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hd : 1 < bankPart z x) (hn : bankPart z x ≤ N) :
    pairRead z b (x / bankPart z x) = upperBand z x ∨
      shortDoors z b (x / bankPart z x) = ∅ := by
  rcases (shortDoors z b (x / bankPart z x)).eq_empty_or_nonempty with h|⟨q,hq⟩
  · exact Or.inr h
  left
  ext a
  rw [pairRead,mem_biUnion]
  exact ⟨fun ⟨p,hp,h⟩ => (pair_read_complete_at_hit hx hc he hu hd hn hp) ▸ h,
    fun h => ⟨q,hq,by rwa [pair_read_complete_at_hit hx hc he hu hd hn hq]⟩⟩

/-- A positive unreturned charge entails a unique lower prime and two upper
    factors beyond the scan. The endpoint cut uses the actual address. -/
theorem upper_credit_or_unread (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3) (hy : y ≤ z) (hz : z ≤ N) :
    (if bankPart z x = 1 then 1 else 0) + upperCredit N z b x =
        (if x.Prime then 1 else 0) + (upperBand z x).card ∨
      (upperCredit N z b x = 0 ∧ (bankPart z x).Prime ∧ y < bankPart z x ∧
       bankPart z x ≤ z ∧ bankPart z x * (b+1)^2 ≤ x ∧
       ∃ p q, p.Prime ∧ q.Prime ∧ b < p ∧ b < q ∧ p ≤ N ∧ q ≤ N ∧
         x = bankPart z x * (p*q) ∧ upperBand z x = {p,q}) := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hd := bank_dvd z hx1
  have hl := Nat.pos_of_dvd_of_pos hd hx1
  have hunit : x.Prime → bankPart z x = 1 := by
    intro hp
    apply (bank_unit_iff hx1).mpr
    refine above_bank_iff.mpr fun q hq h => ?_
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
    exact hz.trans_lt ((show N ≤ N*N by nlinarith).trans_lt (mem_Ioc.mp hx).1)
  by_cases h1 : bankPart z x = 1
  · left
    have hlo : (lowerBand z x).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      obtain ⟨hp,hpz⟩ := mem_filter.mp hp
      obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
      exact (above_bank_iff.mp ((bank_unit_iff hx1).mp h1) _ pp dp).not_ge hpz
    have hp := band_empty_iff (z := z) hx
    by_cases h : x.Prime
    · simp [upperCredit,h1,h,(hp.mpr h).2]
    have ht : 0 < (upperBand z x).card := Nat.pos_of_ne_zero (fun h0 => h (hp.mp ⟨hlo,h0⟩))
    have ht' : (upperBand z x).card ≤ 1 := by
      by_contra! h2
      exact (upper_pair_forces_lower hx hu h2).ne' hlo
    simp [upperCredit,h1,h,le_antisymm ht' (show 1 ≤ _ from ht)]
  have hnp : ¬x.Prime := fun h => h1 (hunit h)
  have hd2 : 1 < bankPart z x := lt_of_le_of_ne hl (Ne.symm h1)
  by_cases hn : N < bankPart z x
  · left
    by_cases hs : bankPart z x < x
    · have ht := bank_above_root hx (he.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hy))) hn hs
      simp [upperCredit,h1,hn,hs,hnp,ht]
    have heq := le_antisymm (Nat.le_of_dvd hx1 hd) (le_of_not_gt hs)
    have ht : (upperBand z x).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      obtain ⟨pp,_,hh⟩ := (upper_residual_iff hx).mp hp
      rw [heq,Nat.div_self hx1] at hh
      exact pp.not_dvd_one hh
    simp [upperCredit,h1,hn,hs,hnp,ht]
  rcases pair_read_or_miss (b := b) hx hc he hu hd2 (le_of_not_gt hn) with hr|hr
  · left; simp [upperCredit,h1,hn,hnp,hr]
  have hz' : upperCredit N z b x = 0 := by simp [upperCredit,h1,hn,pairRead,hr]
  rcases (upperBand z x).eq_empty_or_nonempty with h|⟨p,hp⟩
  · left; simp [h1,hnp,h,hz']
  obtain ⟨hD,hDy,hDz,hsize,hpb,q,pq,hqb,hqn,hx',heq⟩ :=
    short_pair_missed hx hc he hu hd2 (le_of_not_gt hn) hp hr
  obtain ⟨pp,hpn,_⟩ := (upper_residual_iff hx).mp hp
  exact Or.inr ⟨hz',hD,hDy,hDz,hsize,p,q,pp,pq,hpb,hqb,hpn,hqn,hx',heq⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
