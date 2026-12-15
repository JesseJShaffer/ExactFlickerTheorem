import OwnerSweep
import ContactPriorPrice
import LimitsAndBounds.LPFownershipRules
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.LPFownershipRules
open GoldbachCondX1RowSpaceAndBDHFano

/-- First owners on X are priced before any upper column is read. -/
def priorMass (X S : Finset ℕ) := ∑ p ∈ S, (priorOwner X p).card
def priorGram (X A S : Finset ℕ) : ℚ :=
  ∑ p ∈ S, ((priorOwner A p).card:ℚ)^2 / (priorOwner X p).card

variable {X A S : Finset ℕ} {N b y : ℕ}

theorem owner_mass_filter (X S : Finset ℕ) :
    priorMass X S = (X.filter fun x => lpfOf x ∈ S).card := by
  unfold priorMass priorOwner
  exact sum_card_fiberwise_eq_card_filter ..

theorem prior_mass_cap (X S : Finset ℕ) : priorMass X S ≤ X.card := by
  rw [owner_mass_filter]
  exact card_filter_le ..

theorem owner_sweep_total (ha : A ⊆ rootWindow N b y) (hy : y ≤ N) :
    priorMass A (gapPrimes b y) + (A.filter Nat.Prime).card = A.card := by
  rw [owner_mass_filter,←owner_sweep_end ha hy]
  have he : (A.filter fun x => lpfOf x ∈ gapPrimes b y) =
      (A.filter fun x => ¬ y < lpfOf x) := by
    apply filter_congr
    intro x hx
    have hb := (mem_filter.mp (show x ∈ ownerRest A b by rw [owner_sweep_start ha]; exact hx)).2
    have hp := owner_sweep_prime (N:=N) (A:=A) (fun _ h => (mem_filter.mp (ha h)).1) hx
    simp only [gapPrimes,mem_filter,mem_Ioc,hb,hp,true_and,and_true,not_lt]
  rw [he,add_comm,ownerRest,card_filter_add_card_filter_not]

theorem prior_gram_bound (ha : A ⊆ X) (S : Finset ℕ) :
    (priorMass A S:ℚ)^2 ≤ (priorMass X S:ℚ) * priorGram X A S := by
  unfold priorMass priorGram
  rw [Nat.cast_sum,Nat.cast_sum]
  refine mass_cs S _ _ (fun _ _ => Nat.cast_nonneg _) ?_
  intro p _ he
  have hc : priorOwner A p ⊆ priorOwner X p := filter_subset_filter _ ha
  exact le_antisymm ((Nat.cast_le.mpr (card_le_card hc)).trans he.le) (Nat.cast_nonneg _)

/-- Two distinct first owners compare their upper-clock survival proportions.
    The gap between the square price and the true square is the pair variance. -/
theorem prior_gram_variance (ha : A ⊆ X) (S : Finset ℕ) :
    let g := fun p => ((priorOwner X p).card:ℚ)
    let d := fun p => ((priorOwner A p).card:ℚ)
    2*((priorMass X S:ℚ) * priorGram X A S - (priorMass A S:ℚ)^2) =
      ∑ p ∈ S, ∑ q ∈ S, (g q * d p - g p * d q)^2 / (g p * g q) := by
  intro g d
  have hz (p) (hp : g p = 0) : d p = 0 := by
    have hs : priorOwner A p ⊆ priorOwner X p := filter_subset_filter _ ha
    exact le_antisymm ((Nat.cast_le.mpr (card_le_card hs)).trans hp.le) (Nat.cast_nonneg _)
  have he (p q) : (g q*d p-g p*d q)^2/(g p*g q) =
      d p^2/g p*g q + g p*(d q^2/g q) - 2*d p*d q := by
    by_cases hp : g p = 0
    · simp [hp,hz p hp]
    by_cases hq : g q = 0
    · simp [hq,hz q hq]
    field_simp
    ring
  change 2*((priorMass X S:ℚ) * (∑ p ∈ S, d p^2/g p) - (priorMass A S:ℚ)^2) = _
  rw [priorMass,priorMass,Nat.cast_sum,Nat.cast_sum]
  change 2*((∑ p ∈ S, g p)*(∑ p ∈ S, d p^2/g p) - (∑ p ∈ S, d p)^2) = _
  simp_rw [he,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]
  rw [←mul_sum]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
