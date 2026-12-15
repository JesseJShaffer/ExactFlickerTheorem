import AnalyticStackFloor
import AnalyticContactSupply
import ContactStackRoom
import ContactLaneFloor
import ContactRegular
import ContactStackScale
import ContactScale
import ContactCredit
import LagScale
import ReciprocalPhaseDepth
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar FirstWave
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {N k : ℕ}

/-- No prime or occupancy input. Both the unconditional lower bound and
    the scale gap to the sufficient threshold are cross-multiplied. -/
theorem stack_exposure_floor (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    28*stackDepth N k*stackWidth N k ≤ lagScale N*(stackWhole N k).card ∧
    290*k*stackDepth N k*stackWidth N k*stackWidth N k ≤ N := by
  obtain ⟨hh,hm,hg⟩ := stack_physical_room hl h
  refine ⟨?_,hg⟩
  have ha : contactWindow N ⊆ shellSet N := filter_subset ..
  have hc : 29*N ≤ lagScale N*(contactWindow N).card :=
    (Nat.le_add_right ..).trans (contact_supply hl)
  have he := contact_lane_floor ha (Nat.two_pow_pos _) hm (phaseHead N) (contactTop N)
  change stackDepth N k * stackWidth N k * (contactWindow N).card ≤
    (N+stackWidth N k) * (stackWhole N k).card at he
  have hv : 0 < N + stackWidth N k := Nat.add_pos_right _ (Nat.two_pow_pos _)
  apply le_of_mul_le_mul_left _ hv
  linarith only [Nat.mul_le_mul_left (lagScale N) he,
    Nat.mul_le_mul_right (stackDepth N k * stackWidth N k) hh,
    Nat.mul_le_mul_left (stackDepth N k * stackWidth N k) hc]

/-- A miss requires a single proper source recurring at least M times
    on each side for every ruler, outside one small exceptional set. -/
theorem missed_shell_stacked_contacts (hl : 4000000000 ≤ Nat.log 2 N)
    (h : stackFits N k) (hm : ¬ShellPrime N) :
    let A := contactWindow N
    let H := stackWidth N k
    let M := stackDepth N k
    ∃ E : Finset ℕ, 290*k*E.card + contactCredit N (phaseHead N) (contactTop N) < A.card ∧
      ∀ x ∈ A \ E, ∃ p ∈ actualProperSources x, p ≤ stackCut N k ∧
        ∀ W ∈ Icc 1 H, M ≤ ((stackMatches A p x W).filter (· < x)).card ∧
          M ≤ ((stackMatches A p x W).filter (x < ·)).card := by
  intro A H M
  refine ⟨stackExceptions N k,stack_unconditional_margin hl h,?_⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  have hs : x ∈ shellSet N := (mem_filter.mp hx).1
  have hn : ¬ x.Prime := fun ht =>
    hm ⟨x,ht,(mem_Ioc.mp hs).1,by nlinarith only [(mem_Ioc.mp hs).2]⟩
  have ht := mt (actualProperSources_empty_iff_prime (shell_bounds hs).1).mp hn
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
  exact ⟨p,hp,contact_every_source (Subset.refl _) (stack_cut_exact h).2.2 hx he hp⟩

theorem stack_read_survives (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (he : N ≤ 10*k*lagScale N*(stackWhole N k).card) : ShellPrime N := by
  have hv := (stack_simultaneous_approximation hl h).2
  by_contra hn
  have hp : (shellSet N).filter Nat.Prime = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact hn ⟨x,ht,(mem_Ioc.mp hx).1,by nlinarith only [(mem_Ioc.mp hx).2]⟩
  rw [hp,card_empty,Nat.sub_zero] at hv
  exact hv.not_ge he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
