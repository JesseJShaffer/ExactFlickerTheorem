import SurfaceSources
import WaveAddressPairs
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave LegendreQuadMajorantAndSqfreeDepth
variable {n t x a b d : ℕ}

theorem mark_pair (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hv : (⟨a,d,b⟩ : WaveMark) ∈ surfaceAt n t x) :
    ({a,d} : Finset ℕ) ⊆ afterBank n x ∧ a < d ∧ d*a*b = x := by
  obtain ⟨hm,he⟩ := mem_filter.mp hv
  obtain ⟨hi,hj,had,_⟩ := surface_mark_sources hn ht hm
  change d*a*b = x at he
  subst x
  exact ⟨insert_subset hi (singleton_subset_iff.mpr hj),had,rfl⟩

theorem two_sources_one_mark (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hl : (afterBank n x).card ≤ 2) : (surfaceAt n t x).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨a,d,b⟩ hv ⟨f,g,i⟩ hw
  obtain ⟨hs,had,he⟩ := mark_pair hn ht hv
  obtain ⟨hr,hfg,hu⟩ := mark_pair hn ht hw
  have eq := eq_of_subset_of_card_le hs (hl.trans_eq (card_pair had.ne).symm)
  rw [← eq] at hr
  have hf := hr (mem_insert_self f {g})
  have hg := hr (mem_insert_of_mem (mem_singleton_self g))
  simp only [mem_insert,mem_singleton] at hf hg
  have ef : f = a := by rcases hf with h|h <;> rcases hg with h'|h' <;> linarith
  have eg : g = d := by rcases hg with h|h <;> linarith
  subst f g
  have ha := (mem_after_bank.mp (hs (mem_insert_self a {d}))).1.pos
  have hi := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ha.trans had) ha) (he.trans hu.symm)
  rw [hi]

/-- A doubly marked address uses at least three different post-bank sources. -/
theorem surface_excess (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (x : ℕ) :
    (surfaceAt n t x).card ≤ (afterBank n x).card - 1 := by
  rcases (surfaceAt n t x).eq_empty_or_nonempty with h|⟨⟨a,d,b⟩,hv⟩
  · simp [h]
  obtain ⟨hs,had,_⟩ := mark_pair hn ht hv
  have h2 : 2 ≤ (afterBank n x).card := (card_pair had.ne).symm.trans_le (card_le_card hs)
  rcases lt_or_ge 2 (afterBank n x).card with hl|hl
  · exact (generated_fiber_le_two (by linarith : 2 ≤ n) ht x).trans (Nat.le_sub_one_of_lt hl)
  · exact (two_sources_one_mark hn ht hl).trans (Nat.le_sub_one_of_lt h2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
