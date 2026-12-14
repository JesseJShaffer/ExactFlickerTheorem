module

public import RotationCell

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

def turnMask (D : ℕ) (s : Finset ℕ) :=
  if s ∈ squarefreeSubsets D then selbergOptWeight (squarefreeSubsets D) s else 0

def turnFamily (D : ℕ) := (squarefreeSubsets D) ×ˢ (squarefreeSubsets D)
def turnCoeff (D : ℕ) (a : Finset ℕ × Finset ℕ) := turnMask D a.1 * turnMask D a.2
def turnModulus (a : Finset ℕ × Finset ℕ) := ∏ p ∈ a.1 ∪ a.2,p

theorem turn_mask_unit {D : ℕ} (hd : 1 ≤ D) : turnMask D ∅ = 1 := by
  have h0 : ∅ ∈ squarefreeSubsets D :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simpa using hd⟩
  rw [turnMask,ite_eq_left h0]
  exact (collar_mask_normalized D hd).1

theorem turn_mask_period {D : ℕ} {a : Finset ℕ × Finset ℕ} (ha : a ∈ turnFamily D) :
    1 ≤ turnModulus a ∧ turnModulus a ≤ D^2 := by
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp ha
  have hp (p : ℕ) (h : p ∈ a.1 ∪ a.2) : 0 < p :=
    ((Finset.mem_union.mp h).elim (collar_mask_labels hs p) (collar_mask_labels ht p)).pos
  refine ⟨Finset.prod_pos hp,?_⟩
  have h : 0 < ∏ p ∈ a.1 ∩ a.2,p :=
    Finset.prod_pos (fun p h => hp _ (Finset.mem_union_left _ (Finset.mem_inter.mp h).1))
  unfold turnModulus
  refine (Nat.le_mul_of_pos_right _ h).trans ?_
  rw [Finset.prod_union_inter,pow_two]
  exact Nat.mul_le_mul (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2

theorem turn_mask_off {D : ℕ} {a : Finset ℕ × Finset ℕ} (ha : a ∉ turnFamily D) :
    turnCoeff D a = 0 := by
  by_cases h : a.1 ∈ squarefreeSubsets D
  · have he : a.2 ∉ squarefreeSubsets D := fun ht => ha (Finset.mem_product.mpr ⟨h,ht⟩)
    simp [turnCoeff,turnMask,he]
  simp [turnCoeff,turnMask,h]

theorem turn_mask_exchange {L N : ℕ} (Y D : ℕ) :
    nearSourcePhaseEnvelope L (L+N) Y N (rungPrimes D) (turnMask D) =
      ∑ a ∈ turnFamily D, ∑ b ∈ turnFamily D,
      turnCoeff D a * turnCoeff D b *
        (nearSourceLiftedCount L (L+N) Y N (turnModulus a) (turnModulus b) : ℚ) := by
  let F := (rungPrimes D).powerset ×ˢ (rungPrimes D).powerset
  have hs : turnFamily D ⊆ F := fun _ h => by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩
  rw [near_source_phase_envelope_expansion L (L+N) Y N (rungPrimes D) (turnMask D) (Nat.le_add_right _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2)]
  change (∑ a ∈ F, ∑ b ∈ F, turnCoeff D a * turnCoeff D b *
    (nearSourceLiftedCount L (L+N) Y N (turnModulus a) (turnModulus b) : ℚ)) = _
  rw [← Finset.sum_subset hs (by intro a _ ha; simp [turn_mask_off ha])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_subset hs (by intro b _ hb; simp [turn_mask_off hb])]

theorem turn_mask_main {D : ℕ} (hd : 1 ≤ D) :
    (∑ a ∈ turnFamily D,turnCoeff D a / (turnModulus a:ℚ)) = 1/selbergG (squarefreeSubsets D) := by
  rw [turnFamily,Finset.sum_product,← (collar_mask_normalized D hd).2,selbergQuadForm]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
  simp [turnCoeff,turnMask,hs,ht,turnModulus]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
