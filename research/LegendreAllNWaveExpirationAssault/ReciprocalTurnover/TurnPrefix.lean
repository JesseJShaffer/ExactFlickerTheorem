import TurnCompensation
import TurnReturn
import TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b p q z : ℕ} {S : Finset ℕ}

theorem prefix_disjoint (hb : z < (b+1)^2) (hs : S ⊆ gapPrimes b N.sqrt) :
    Set.PairwiseDisjoint (S: Set ℕ) (strikeOn (Ioc 0 z)) := by
  intro p hp q hq hne
  obtain ⟨ai,pp⟩ := mem_filter.mp (hs hp)
  obtain ⟨aj,pq⟩ := mem_filter.mp (hs hq)
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx,hp'⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hdiv := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    hp' (mem_filter.mp hy).2
  rw [sq] at hb
  exact hb.not_ge ((Nat.mul_le_mul (mem_Ioc.mp ai).1 (mem_Ioc.mp aj).1).trans
    ((Nat.le_of_dvd hl hdiv).trans hu))

theorem prefix_strike_card (p z : ℕ) : (strikeOn (Ioc 0 z) p).card = z/p := by
  rw [← Nat.card_multiples']
  apply congrArg Finset.card
  ext i
  rw [strikeOn,mem_filter,mem_filter,mem_Ioc,mem_range,Nat.lt_succ_iff,Nat.pos_iff_ne_zero]
  tauto

/-- Compare against a disjoint physical prefix, without rounding each
    column against the length of the target shell. -/
theorem prefix_room (hb : N < (b+1)^3) (hs : S ⊆ gapPrimes b N.sqrt) :
    let z := icbrtNat (N*N+2*N)
    (∑ q ∈ S, (z/q+1)) ≤ z+S.card ∧ S.card ≤ z := by
  intro z
  have hu : S.biUnion (strikeOn (Ioc 0 z)) ⊆ Ioc 0 z := by
    intro i hi
    obtain ⟨p,_,hx⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hx).1
  have hh := card_le_card hu
  rw [card_biUnion (prefix_disjoint (cube_separation hb) hs),Nat.card_Ioc,Nat.sub_zero] at hh
  simp only [prefix_strike_card] at hh
  refine ⟨?_,?_⟩
  · simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.add_le_add_right hh _
  have h := card_le_card (Subset.trans hs (filter_subset _ _ : gapPrimes b N.sqrt ⊆ Ioc b N.sqrt))
  rw [Nat.card_Ioc] at h
  exact h.trans ((Nat.sub_le ..).trans (outer_cut_ge _))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
