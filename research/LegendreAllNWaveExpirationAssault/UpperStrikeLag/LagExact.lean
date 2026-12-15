import LagOwner
import LagPeerCount
import LagClipped
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {N M z : ℕ} {A : Finset ℕ}

theorem lag_peers_exact (ha : A ⊆ pulse1Survivors 2 N z) (hu : N*N+2*N < (z+1)^3)
    (hm : 1 ≤ M) :
    (lagLight A M).card = (A.filter Nat.Prime).card + firstHits A (gapPrimes 0 N) M := by
  have h1 : A ⊆ unitShell 2 N := ha.trans (filter_subset ..)
  have h2 : A ⊆ shellSet N := h1.trans (filter_subset ..)
  rw [lag_sources_total h2,lagLight,card_filter,card_filter,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have he := actualProperSources_empty_iff_prime (shell_bounds (h2 hx)).1
  by_cases hp : x.Prime
  · have hh : 0 < M := hm
    simp [lagSources,he.mpr hp,hp,lag_prime_no_peers h1 hx hp,hh]
  obtain ⟨p,hd⟩ := nonempty_iff_ne_empty.mpr (mt he.mp hp)
  have hw := lag_owner_unique (h2 hx) (mem_filter.mp (ha hx)).2 hu hd
  rw [lagSources,hw,lag_column_read h1 hx hw,ite_eq_right hp,zero_add]
  simp only [filter_singleton]
  split <;> simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
