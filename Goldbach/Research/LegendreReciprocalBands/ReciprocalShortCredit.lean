import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N y z p q x : ℕ}

/-- Distinct prime labels give one extra unit at the ninth-root boundary.
    It covers the full two-end displacement, including the last slot. -/
theorem short_pair_room (hn : 2*(y+1) ≤ N) (hy : N^4 < (y+1)^9)
    (hz : N*N+2*N < (z+1)^3) (hp : y < p) (hq : y < q) (hne : p ≠ q) :
    N*N+2*N < p*q*((z+1)*(y+1)) := by
  let U := N*N+2*N
  have h1 : (y+1)*(y+2) ≤ p*q := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul hp (Nat.succ_le_succ hp |>.trans h)
    rw [mul_comm p]
    exact Nat.mul_le_mul hq (Nat.succ_le_succ hq |>.trans h)
  have h2 : U*(y+1) ≤ N^2*(y+2) := by
    unfold U
    linarith only [Nat.mul_le_mul_left N hn]
  have h3 : U^2 < (y+1)^7*(y+2)^2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (y+1)^2)
    rw [←mul_pow]
    refine (Nat.pow_le_pow_left h2 2).trans_lt ?_
    rw [mul_pow,←pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right hy (by positivity : 0 < (y+2)^2)).trans_eq (by ring)
  have h4 : U^2 < ((y+1)*(y+2)*(y+1))^3 := h3.trans_le (by
    calc
      _ = ((y+1)^6*(y+2)^2)*(y+1) := by ring
      _ ≤ ((y+1)^6*(y+2)^2)*(y+2) := Nat.mul_le_mul_left _ (by linarith)
      _ = _ := by ring)
  have h5 : U^3 < (p*q*((z+1)*(y+1)))^3 := calc
    _ = U^2*U := by ring
    _ < ((y+1)*(y+2)*(y+1))^3 * (z+1)^3 :=
      (Nat.mul_le_mul_right U h4.le).trans_lt (Nat.mul_lt_mul_of_pos_left hz (by positivity))
    _ = ((y+1)*(y+2)*((z+1)*(y+1)))^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h1) _
  exact lt_of_not_ge fun h => h5.not_ge (Nat.pow_le_pow_left h _)

/-- A short pair rules out every upper source on the terminal carrier. -/
theorem short_pair_no_upper (hx : x ∈ shellSet N) (hc : isZRough y x)
    (hn : 2*(y+1) ≤ N) (hy : N^4 < (y+1)^9) (hz : N*N+2*N < (z+1)^3)
    (hp : p ∈ lowerBand z x) (hq : q ∈ lowerBand z x) (hne : p ≠ q)
    (hs : p*q ≤ N) : (upperBand z x).card = 0 := by
  obtain ⟨hp,lp⟩ := mem_filter.mp hp
  obtain ⟨hq,lq⟩ := mem_filter.mp hq
  obtain ⟨pp,_,dp⟩ := (proper_read_on_shell hx).mp hp
  obtain ⟨pq,_,dq⟩ := (proper_read_on_shell hx).mp hq
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro r hr
  obtain ⟨hr,lr⟩ := mem_filter.mp hr
  obtain ⟨pr,hrn,dr⟩ := (proper_read_on_shell hx).mp hr
  have hg : (p*q).Coprime r := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_primes pp pr,Nat.coprime_primes pq pr]
    exact ⟨(lp.trans_lt lr).ne,(lq.trans_lt lr).ne⟩
  obtain ⟨u,hu⟩ := hg.mul_dvd_of_dvd_of_dvd (source_pair_divides hx hp hq hne) dr
  rw [mul_assoc] at hu
  have hm := (reciprocal_shell_cut (show p*q*(r*u) ∈ shellSet N by rwa [←hu])).mp hs
  have h1 : 1 < u := lt_of_not_ge fun h => hm.not_ge
    ((Nat.mul_le_mul_left r h).trans (by simpa using hrn))
  have ht := Nat.minFac_prime (by linarith only [h1] : u ≠ 1)
  have hd : u.minFac ∣ x := by
    rw [hu]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _) _
  have ha := (above_bank_iff.mp hc _ ht hd).trans_le (Nat.minFac_le (by linarith only [h1] : 0 < u))
  have he := short_pair_room hn hy hz (above_bank_iff.mp hc _ pp dp)
    (above_bank_iff.mp hc _ pq dq) hne
  exact he.not_ge ((Nat.mul_le_mul_left _ (Nat.mul_le_mul lr ha)).trans
    (hu.symm.le.trans (mem_Ioc.mp hx).2))

def shortCredit (N y z x : ℕ) :=
  ((lowerBand z x).filter (fun r => y < r ∧ r ≤ N.sqrt)).card - 1

theorem short_credit_paid (hx : x ∈ shellSet N) (hc : isZRough y x)
    (hn : 2*(y+1) ≤ N) (hy : N^4 < (y+1)^9) (hz : N*N+2*N < (z+1)^3) :
    shortCredit N y z x ≤ missedLowerRepeats z x := by
  unfold shortCredit
  by_cases h : 1 < ((lowerBand z x).filter (fun r => y < r ∧ r ≤ N.sqrt)).card
  · obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp h
    obtain ⟨hp,hi⟩ := mem_filter.mp hp
    obtain ⟨hq,hj⟩ := mem_filter.mp hq
    have he := short_pair_no_upper hx hc hn hy hz hp hq hne
      ((Nat.mul_le_mul hi.2 hj.2).trans (Nat.sqrt_le N))
    rw [missedLowerRepeats,ite_eq_left he]
    exact Nat.sub_le_sub_right (card_le_card (filter_subset ..)) _
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  exact Nat.zero_le _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
