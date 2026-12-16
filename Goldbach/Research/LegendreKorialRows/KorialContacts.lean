import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialCompletion
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open LegendreClosure.KorialFTDMFilterBank CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

def completionMass (N b : ℕ) :=
  ∑ x ∈ bundleRows N b, completionCredit (gapPrimes b N) (N*N+2*N) x

def heightLoad (N b : ℕ) (p : ℕ) :=
  ((bundleRows N b).filter (p ∣ ·)).card

def heightRate (D : Finset ℕ) : ℚ := ∑ p ∈ D, 1 / (p:ℚ)

def heightDrift (N b : ℕ) (D : Finset ℕ) : ℚ :=
  ∑ p ∈ D, ∑ x ∈ bundleRows N b, (wOrthZ p x:ℚ)/p

theorem height_sources (hx : x ∈ bundleRows N b) :
    (gapPrimes b N).filter (· ∣ x) = actualProperSources x := by
  have h := above_bank_iff.mp (mem_filter.mp hx).2
  ext p
  rw [proper_read_on_shell (mem_filter.mp hx).1,mem_filter,gapPrimes,mem_filter,mem_Ioc]
  exact ⟨fun hh => ⟨hh.1.2,hh.1.1.2,hh.2⟩, fun hh => ⟨⟨⟨h p hh.1 hh.2.2,hh.2.1⟩,hh.1⟩,hh.2.2⟩⟩

theorem completion_point (hx : x ∈ bundleRows N b) :
    1 + completionCredit (gapPrimes b N) (N*N+2*N) x ≤
      (if x.Prime then 1 else (0:ℚ)) + ((actualProperSources x).card:ℚ) := by
  have hs := (mem_filter.mp hx).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hs
  have he := completion_refund (D:=gapPrimes b N)
    (fun _ h => (mem_filter.mp h).2) (Nat.zero_lt_of_lt hl) hu
  rw [height_sources hx] at he
  apply (add_le_add_right he (1:ℚ)).trans
  split
  · exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le ..))
  rename_i h
  have hi : 0 < (actualProperSources x).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (mt (actualProperSources_empty_iff_prime (shell_bounds hs).1).mp h))
  rw [Nat.cast_sub hi,Nat.cast_one]
  linarith

theorem completion_shell (N b : ℕ) :
    ((bundleRows N b).card:ℚ) + completionMass N b ≤
      (((shellSet N).filter Nat.Prime).card:ℚ) +
        ∑ p ∈ gapPrimes b N, (heightLoad N b p:ℚ) := by
  have hh := sum_le_sum (fun _ h => completion_point (b:=b) (N:=N) h)
  have ht : ((bundleRows N b).filter Nat.Prime).card ≤ ((shellSet N).filter Nat.Prime).card :=
    card_le_card (filter_subset_filter Nat.Prime (filter_subset ..))
  have he : (∑ x ∈ bundleRows N b, ((actualProperSources x).card:ℚ)) =
      ∑ p ∈ gapPrimes b N, (heightLoad N b p:ℚ) := by
    rw [←Nat.cast_sum,←Nat.cast_sum]
    congr 1
    refine (sum_congr rfl (fun x h => congrArg card (height_sources h).symm)).trans ?_
    simp only [heightLoad,card_filter]
    rw [sum_comm]
  rw [sum_add_distrib,sum_add_distrib,he,←sum_filter] at hh
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (add_le_add (Nat.cast_le.mpr ht) le_rfl)

theorem height_drift_exact (N b : ℕ) (hp : ∀ p ∈ D, 0 < p) :
    heightDrift N b D + heightRate D * (bundleRows N b).card =
      ∑ p ∈ D, (heightLoad N b p:ℚ) := by
  rw [heightDrift,heightRate,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun p h => ?_
  have he : 0 < (p:ℚ) := Nat.cast_pos.mpr (hp p h)
  have hf : (1:ℚ)/p * (bundleRows N b).card = ∑ _x ∈ bundleRows N b, (1:ℚ)/p := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [hf,←sum_add_distrib,heightLoad,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [wOrthZ_eq_ite_dvd]
  split <;> push_cast <;> field_simp <;> ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
