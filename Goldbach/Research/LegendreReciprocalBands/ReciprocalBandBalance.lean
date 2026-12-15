import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x y z p q : ℕ}

/-- The two smallest factors cannot be distinct odd numbers below
    the cube cut and still have a third factor below that cut. -/
theorem below_cube_pair (hz : z^3 ≤ N*N + 2*N) (hp : p ≤ z) (hq : q ≤ z)
    (op : Odd p) (oq : Odd q) (hne : p ≠ q) : p*q*z ≤ N*N := by
  have hgap : p+2 ≤ z ∨ q+2 ≤ z := by
    obtain ⟨a,rfl⟩ := op
    obtain ⟨b,rfl⟩ := oq
    rcases lt_or_gt_of_ne hne with h | h
    · have hab : a < b := by linarith
      left; linarith
    · have hba : b < a := by linarith
      right; linarith
  rcases le_total (z*z) N with he | he
  · have hzN : z ≤ N := (show z ≤ z*z by nlinarith).trans he
    exact Nat.mul_le_mul ((Nat.mul_le_mul hp hq).trans he) hzN
  · rcases hgap with h | h
    · nlinarith [Nat.mul_le_mul_right z (Nat.mul_le_mul h hq)]
    · nlinarith [Nat.mul_le_mul_right z (Nat.mul_le_mul hp h)]

theorem lower_pair_forces_upper (hx : x ∈ shellSet N) (ho : Odd x)
    (hy : N < (y+1)^2) (hc : isZRough y x) (hz : z^3 ≤ N*N+2*N)
    (hs : 1 < (lowerBand z x).card) : 0 < (upperBand z x).card := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hs
  obtain ⟨hp,hpz⟩ := mem_filter.mp hp
  obtain ⟨hq,hqz⟩ := mem_filter.mp hq
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp hq
  have hl := below_cube_pair hz hpz hqz (ho.of_dvd_nat dp) (ho.of_dvd_nat dq) hne
  have he : N < p*q := by
    rw [sq] at hy
    exact hy.trans_le (Nat.mul_le_mul (above_bank_iff.mp hc p pp dp)
      (above_bank_iff.mp hc q pq dq))
  obtain ⟨d,rfl⟩ := source_pair_divides hx hp hq hne
  have hd := (reciprocal_shell_cut (show d*(p*q) ∈ shellSet N by rwa [mul_comm])).mpr he
  have hd' : z < d := lt_of_mul_lt_mul_left (hl.trans_lt (mem_Ioc.mp hx).1) (Nat.zero_le _)
  have h2 : 1 < d := (pp.one_lt.trans_le hpz).trans hd'
  have hr := (bilateral_read.mp hc).2
  have hdp : d.Prime := by
    by_contra h
    exact (hd.trans_lt hy).not_ge ((Nat.pow_le_pow_left
      (show y+1 ≤ d.minFac from above_head h2 hr) 2).trans
      (Nat.minFac_sq_le_self (by linarith) h))
  exact card_pos.mpr ⟨d,mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
    ⟨hdp,hd,dvd_mul_left _ _⟩,hd'⟩⟩

/-- Exact cost of using the two-band minorant with a shorter head. -/
def missedLowerRepeats (z x : ℕ) :=
  if (upperBand z x).card = 0 then (lowerBand z x).card - 1 else 0

theorem reciprocal_band_account (hx : x ∈ shellSet N) (hc : isZRough y x)
    (hcros : N < (y+1)*(z+1)) (hu : N*N+2*N < (z+1)^3) :
    (if x.Prime then 1 else 0) + (lowerBand z x).card + (upperBand z x).card =
      1 + (lowerBand z x).card * (upperBand z x).card + missedLowerRepeats z x := by
  have hre := band_empty_iff (z := z) hx
  have hhi := upper_pair_forces_lower hx ((mem_Ioc.mp hx).2.trans_lt hu)
  have hlo := no_double_mixed_pair hx hc hcros
  unfold missedLowerRepeats
  by_cases hp : x.Prime
  · simp [hp,(hre.mpr hp).1,(hre.mpr hp).2]
  rw [ite_eq_right hp]
  by_cases ht : (upperBand z x).card = 0
  · have hs : 0 < (lowerBand z x).card := Nat.pos_of_ne_zero (fun h => hp (hre.mp ⟨h,ht⟩))
    simp [ht, Nat.add_sub_of_le hs]
  rw [ite_eq_right ht,add_zero]
  rcases Nat.eq_or_lt_of_le (show 1 ≤ (upperBand z x).card from Nat.pos_of_ne_zero ht) with h | h
  · simp [← h, add_comm]
  have hs := le_antisymm (le_of_not_gt fun hh => h.not_ge (hlo hh)) (hhi h)
  simp [hs]

theorem shell_cross_cut (N : ℕ) :
    N < (N.sqrt+1)*(icbrtNat (N*N+2*N)+1) := by
  let z := icbrtNat (N*N + 2*N)
  have hy : N < (N.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have hz : N.sqrt ≤ z := by
    have hs := Nat.le_sqrt.mp (le_refl N.sqrt)
    have he : N.sqrt ≤ N := (show N.sqrt ≤ N.sqrt*N.sqrt by nlinarith).trans hs
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul hs he).trans (Nat.le_add_right _ _)
  have he : N < (N.sqrt+1)*(z+1) := by
    rw [sq] at hy
    exact hy.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ hz))
  exact he

/-- The fourth-root head pays no remainder. Mixed pairs of distinct
    sources recover every repeated strike, even at prime cubes. -/
theorem reciprocal_band_exact (hx : x ∈ shellSet N) (ho : Odd x)
    (hc : isZRough N.sqrt x) :
    let z := icbrtNat (N*N + 2*N)
    (if x.Prime then 1 else 0) + (lowerBand z x).card + (upperBand z x).card =
      1 + (lowerBand z x).card * (upperBand z x).card := by
  let z := icbrtNat (N*N+2*N)
  have hy : N < (N.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have he := shell_cross_cut N
  have hf := icbrtNat_spec (N*N+2*N)
  have hv : missedLowerRepeats z x = 0 := by
    unfold missedLowerRepeats
    split
    · rename_i h
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hs =>
        (lower_pair_forces_upper hx ho hy hc hf.1 hs).ne' h)
    · rfl
  exact (reciprocal_band_account hx hc he hf.2).trans (by rw [hv, add_zero])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
