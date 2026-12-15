import AnalyticOwnerPrecision
import ContactScale
import ContactRegular
import ContactOwnerSplit
import ContactFrameUnion
import ContactSpeciesFrames
import ContactStackScale
import ContactQuota
import LagScale
import ReciprocalPhaseDepth
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar FirstWave

variable {ι : Type} {N k : ℕ} {J : Finset ι} {A : ι → Finset ℕ}

/-- The common error is for a union of arbitrary, possibly overlapping,
    clips of the actual window. Each clip keeps its own two clocks. -/
theorem frame_precision (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (ha : ∀ i ∈ J, A i ⊆ contactWindow N) (hj : J.card ≤ stackFrames N k) :
    let E := frameExposure J A (phaseHead N) (contactTop N) (stackWidth N k) (stackDepth N k)
    let P := ((J.biUnion A).filter Nat.Prime).card
    3000*k*lagScale N * (E.card - P) < N := by
  intro E P
  have hs : ∀ i ∈ J, A i ⊆ shellSet N :=
    fun i hi => (ha i hi).trans (filter_subset ..)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_)
    (prior_precision hl h (Subset.refl _) (phaseHead N) hj)
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact frame_upper ha hs (contact_top_le hl) (stack_cut_exact h).2.2 _

theorem stack_subset_species (N k : ℕ) : stackWhole N k ⊆ speciesExposure N k := by
  have h := contact_stack_refine (contactRegisters N) (contactSpecies N)
    (phaseHead N) (contactTop N) (stackWidth N k) (stackDepth N k)
  rw [contact_species_union] at h
  exact h

theorem species_precision (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    let P := ((shellSet N).filter Nat.Prime).card
    P ≤ (stackWhole N k).card ∧ (stackWhole N k).card ≤ (speciesExposure N k).card ∧
      3000*k*lagScale N*((speciesExposure N k).card - P) < N := by
  intro P
  have hp := (stack_whole_bounds hl h).1
  have hs := frame_precision (A:=contactSpecies N) hl h (fun _ _ => filter_subset ..)
    (contact_species_fit hl h)
  dsimp only at hs
  rw [contact_species_union] at hs
  rw [contact_prime_read ((contact_order hl).1.trans (contact_top_le hl))] at hp hs
  exact ⟨hp,card_le_card (stack_subset_species ..),hs⟩

theorem species_read_survives (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (he : N ≤ 3000*k*lagScale N*(speciesExposure N k).card) : ShellPrime N := by
  have hs := (species_precision hl h).2.2
  apply contact_window_alive
  rw [contact_prime_read ((contact_order hl).1.trans (contact_top_le hl))]
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht,Nat.sub_zero] at hs
  exact hs.not_ge he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
