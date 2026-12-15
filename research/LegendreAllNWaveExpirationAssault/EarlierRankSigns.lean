import RulerTransfer
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import PrefixUnitCrest
import EarlierProjection
import AddressTent
import CofactorPrefix
import LimitsAndBounds.GPFownershipRules
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Research.PowerBitmapAndBackfillClock
open LimitsAndBounds.GPFownershipRules Topologies.Domains.ExactExponentDomains_PrimeEx

def smallCross (j : ℕ) : Prop := 6 ∣ j ∨ 10 ∣ j ∨ 15 ∣ j

instance smallCrossInst (j : ℕ) : Decidable (smallCross j) := by
  unfold smallCross; infer_instance

theorem cross_excludes {j : ℕ} (hc : smallCross j) : ¬j.Coprime 30 := by
  rcases hc with h|h|h
  · exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 6) h (by norm_num)
  · exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 10) h (by norm_num)
  · exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 15) h (by norm_num)

theorem cross_composite {j : ℕ} (hc : smallCross j) : ¬j.Prime := by
  intro hp
  have h : 2 ∣ j ∨ 3 ∣ j := by
    rcases hc with h|h|h
    · exact Or.inl (dvd_trans (by norm_num : 2 ∣ 6) h)
    · exact Or.inl (dvd_trans (by norm_num : 2 ∣ 10) h)
    · exact Or.inr (dvd_trans (by norm_num : 3 ∣ 15) h)
  obtain h|h := h
  · have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    rw [←he] at hc
    norm_num [smallCross] at hc
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
  rw [←he] at hc
  norm_num [smallCross] at hc

theorem earlier_mark_form {j : ℕ} (hj : 2 ≤ j) :
    earlierMark j = (if j.Coprime 30 then (1:ℤ) else 0) -
      (if smallCross j then 1 else 0) := by
  have he : earlierMark j = markStep (j-1) := by
    rw [earlierMark,levelMark]
    split
    · rfl
    next h =>
      have hz := Nat.sub_add_cancel (show 1 ≤ j by linarith)
      have hv : j ≤ 5 := by linarith
      interval_cases j <;> norm_num [mark_classes, Nat.Coprime,Nat.gcd]
  rw [he,mark_classes,Nat.sub_add_cancel (by linarith : 1 ≤ j)]
  rfl

theorem earlier_rank_signs {j W : ℕ} (hw : 30 ∣ W) (hj : 2 ≤ j) :
    earlierCorrection W j =
      if j.Coprime W then 0 else if smallCross j then (W:ℤ)-2*W.totient
      else if j.Coprime 30 then -(W:ℤ) else -(W.totient:ℤ) := by
  rw [earlierCorrection,unitJump,prefix_indicator,earlier_mark_form hj]
  by_cases h : j.Coprime W
  · have h1 := Nat.Coprime.of_dvd_right hw h
    have h2 : ¬smallCross j := fun he => cross_excludes he h1
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h1,ite_eq_right h2]
    ring
  by_cases hs : smallCross j
  · simp [hs,h,cross_excludes hs]
    ring
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right hs,ite_eq_right hs]
  split <;> ring

theorem correction_paid_positive {p j W : ℕ} (hw : 30 ∣ W) (hj : 2 ≤ j)
    (hp : p.Prime) (hc : 0 < earlierCorrection W j) :
    smallCross j ∧ 3 ≤ bigOmega (p*j) := by
  have hs : smallCross j := by
    by_contra hh
    rw [earlier_rank_signs hw hj,ite_eq_right hh] at hc
    split_ifs at hc <;> linarith
  have h1 : 1 ≤ bigOmega j := (clock_nonunit hj).trans (clock_bounds (by linarith))
  have h2 : bigOmega j ≠ 1 := fun he => cross_composite hs (bigOmega_eq_one_imp_prime hj he)
  rw [bigOmega_mul_prime_gpf hp (by linarith)]
  exact ⟨hs, Nat.succ_le_succ (lt_of_le_of_ne h1 (Ne.symm h2))⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
