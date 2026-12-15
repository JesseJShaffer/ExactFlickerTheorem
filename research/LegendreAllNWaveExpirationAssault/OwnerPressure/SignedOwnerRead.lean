import OwnerPriorGram
import OwnerSweep
import ContactPriorPrice
import TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LimitsAndBounds.LPFownershipRules GoldbachCondX1RowSpaceAndBDHFano

variable {N b x q : ℕ} {A : Finset ℕ}

def signedOwnerRead (N : ℕ) (A : Finset ℕ) (q : ℕ) : ℤ :=
  ∑ x ∈ priorOwner A q, lateValue N x

def signedOwnerEnergy (N b : ℕ) (A : Finset ℕ) : ℚ :=
  ∑ p ∈ gapPrimes b N.sqrt, (signedOwnerRead N A p:ℚ)^2 / (priorOwner A p).card

theorem signed_owner_row (hx : x ∈ pulse1Survivors 2 N b) :
    (if lpfOf x ∈ gapPrimes b N.sqrt then lateValue N x else 0) +
      (if x.Prime then (1:ℤ) else 0) = lateValue N x := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hx
  obtain ⟨hs,ho⟩ := mem_filter.mp hu
  have hp := owner_sweep_prime (Subset.refl _) hs
  have hb := above_bank_iff.mp hr _ hp (Nat.minFac_dvd x)
  by_cases hh : lpfOf x ≤ N.sqrt
  · have hl : lpfOf x ∈ gapPrimes b N.sqrt := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb,hh⟩,hp⟩
    have hn : ¬ x.Prime := by
      intro pr
      rw [lpfOf,pr.minFac_eq] at hh
      exact (mem_Ioc.mp hs).1.not_ge (hh.trans ((Nat.sqrt_le_self N).trans
        (by nlinarith : N ≤ N*N)))
    rw [ite_eq_left hl,ite_eq_right hn,add_zero]
  have hl : lpfOf x ∉ gapPrimes b N.sqrt :=
    fun h => hh (mem_Ioc.mp (mem_filter.mp h).1).2
  have hz : isZRough N.sqrt x := above_bank_iff.mpr fun p h h' =>
    (lt_of_not_ge hh).trans_le (Nat.minFac_le_of_dvd h.two_le h')
  rw [ite_eq_right hl,zero_add,terminal_read hs (Nat.coprime_two_right.mp ho) hz]

/-- Clip anywhere in the shell. Signs are fixed at the physical addresses.
    Multiple early sources keep precisely one signed charge. -/
theorem signed_owner_balance (ha : A ⊆ pulse1Survivors 2 N b) :
    (∑ p ∈ gapPrimes b N.sqrt, signedOwnerRead N A p) + ((A.filter Nat.Prime).card:ℤ) =
      ∑ x ∈ A, lateValue N x := by
  have hc := sum_congr (s₁ := A) rfl (fun x hx => signed_owner_row (ha hx))
  rw [sum_add_distrib,←sum_filter,sum_boole] at hc
  unfold signedOwnerRead priorOwner
  rw [sum_fiberwise_eq_sum_filter]
  exact hc

theorem signed_owner_square (ha : A ⊆ pulse1Survivors 2 N b) :
    ((∑ x ∈ A, (lateValue N x:ℚ)) - (A.filter Nat.Prime).card)^2 ≤
      priorMass A (gapPrimes b N.sqrt) * signedOwnerEnergy N b A := by
  let S := gapPrimes b N.sqrt
  let d := fun p => (signedOwnerRead N A p:ℚ)
  let g := fun p => ((priorOwner A p).card:ℚ)
  have hz (p : ℕ) (_ : p ∈ S) (he : g p = 0) : d p = 0 := by
    have hh : (priorOwner A p).card = 0 := by unfold g at he; exact_mod_cast he
    simp [d,signedOwnerRead,card_eq_zero.mp hh]
  have hs := mass_cs S d g (fun _ _ => Nat.cast_nonneg _) hz
  have hh := congrArg (Int.cast (R:=ℚ)) (signed_owner_balance ha)
  rw [Int.cast_add,Int.cast_sum,Int.cast_natCast,Int.cast_sum] at hh
  rw [←hh,add_sub_cancel_right,priorMass,Nat.cast_sum]
  exact hs

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
