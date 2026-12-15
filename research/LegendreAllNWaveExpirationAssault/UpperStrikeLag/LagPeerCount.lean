import LagClipped
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

/-- This read uses only pairs of physical addresses. -/
def lagPeers (A : Finset ℕ) (x : ℕ) :=
  A.filter fun y => y < x ∧ ¬x.Coprime y

def lagLight (A : Finset ℕ) (M : ℕ) :=
  A.filter fun x => (lagPeers A x).card < M

def lagSources (A : Finset ℕ) (M x : ℕ) :=
  (actualProperSources x).filter fun p => ((A.filter (p ∣ ·)).filter (· < x)).card < M

variable {N M x p : ℕ} {A : Finset ℕ}

theorem lag_sources_total (ha : A ⊆ shellSet N) (M : ℕ) :
    firstHits A (gapPrimes 0 N) M = ∑ x ∈ A, (lagSources A M x).card := by
  have he (p : ℕ) : min M (channelHitCount A p) = ∑ x ∈ A,
      if p ∣ x ∧ ((A.filter (p ∣ ·)).filter (· < x)).card < M then 1 else 0 := by
    rw [channelHitCount,←first_hits_exact,filter_filter,card_filter]
  rw [firstHits]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [←card_filter]
  congr 1
  ext p
  simp only [mem_filter,lagSources,gapPrimes,mem_filter,mem_Ioc,proper_read_on_shell (ha hx)]
  exact ⟨fun h => ⟨⟨h.1.2,h.1.1.2,h.2.1⟩,h.2.2⟩,
    fun h => ⟨⟨⟨h.1.1.pos,h.1.2.1⟩,h.1.1⟩,h.1.2.2,h.2⟩⟩

theorem earlier_label_le_peers (A : Finset ℕ) (hp : p.Prime) (hpx : p ∣ x) :
    (A.filter (p ∣ ·)).filter (· < x) ⊆ lagPeers A x := by
  intro y hy
  obtain ⟨hy,hl⟩ := mem_filter.mp hy
  obtain ⟨ha,hd⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ha,hl,Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpx,hd⟩⟩

theorem light_composite_has_source (hx : x ∈ shellSet N) (hn : ¬x.Prime)
    (ht : (lagPeers A x).card < M) : 0 < (lagSources A M x).card := by
  have he := mt (actualProperSources_empty_iff_prime (shell_bounds hx).1).mp hn
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hpp,_,hd⟩ := (proper_read_on_shell hx).mp hp
  exact card_pos.mpr ⟨p,mem_filter.mpr
    ⟨hp,(card_le_card (earlier_label_le_peers A hpp hd)).trans_lt ht⟩⟩

/-- No depth restriction is needed for this direction. -/
theorem lag_light_le (ha : A ⊆ shellSet N) (M : ℕ) :
    (lagLight A M).card ≤ (A.filter Nat.Prime).card + firstHits A (gapPrimes 0 N) M := by
  rw [lag_sources_total ha,lagLight,card_filter,card_filter,←sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  split
  · rename_i ht
    split
    · exact Nat.le_add_right ..
    · rename_i hn
      exact (light_composite_has_source (ha hx) hn ht).trans_le (Nat.le_add_left ..)
  exact Nat.zero_le _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
