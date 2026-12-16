import PowerPivot
import PowerPhase
import PowerMinimum
import PowerFaces
import PowerBands

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}

theorem five_crossings_are_pairs (hx : x ∈ shellSet N)
    (hp : p ∈ lowPowers N x) (hm : leastBlock x p)
    (hw : (otherSources x p).card = 4) (hh : (highPowers N x).card = 0) :
    powerCrossings N x p ⊆ powersetCard 2 (otherSources x p) := by
  have hv (T : Finset ℕ) (ht : T ∈ powerCrossings N x p) : 2 ≤ T.card := by
    refine lt_of_le_of_ne (show 1 ≤ T.card from (crossing_sizes hx hp ht).1) (Ne.symm fun he => ?_)
    obtain ⟨r,rfl⟩ := card_eq_one.mp he
    have h := singleton_above_cube hx hp hm ht hw.ge
    have hr := (mem_erase.mp (mem_powerset.mp (mem_filter.mp ht).1 (mem_singleton_self r))).2
    have hi : r ∈ highPowers N x := mem_sdiff.mpr ⟨hr,fun h' => h.not_ge (mem_filter.mp h').2⟩
    rw [card_eq_zero.mp hh] at hi
    exact notMem_empty _ hi
  intro T ht
  exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp ht).1, by
    linarith only [hw,complementary_size ht,hv T ht,hv _ (power_crossing_flip hx hp ht)]⟩

theorem five_power_read (hx : x ∈ shellSet N)
    (hp : p ∈ lowPowers N x) (hm : leastBlock x p)
    (hl : (lowPowers N x).card = 5) (hh : (highPowers N x).card = 0) :
    powerContrast N x = 1 - (powerCrossings N x p).card ∧
      (powerCrossings N x p).card ≤ 6 := by
  have hw : (otherSources x p).card = 4 := by linarith only [hl,hh,pivot_length hp]
  have he := five_crossings_are_pairs hx hp hm hw hh
  refine ⟨pivot_positive_count hx hp ?_,(card_le_card he).trans ?_⟩
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (he ht)
    have hh' (q : ℕ) (hq : q ∈ T) : cubePhase N x q = -1 := by
      apply ite_eq_left
      by_contra hv
      have hi : q ∈ highPowers N x :=
        mem_sdiff.mpr ⟨(mem_erase.mp (hs hq)).2,fun h' => hv (mem_filter.mp h').2⟩
      rw [card_eq_zero.mp hh] at hi
      exact notMem_empty _ hi
    rw [powerPhase,prod_congr rfl hh',prod_const,hc]
    norm_num
  rw [card_powersetCard,hw]
  norm_num [Nat.choose]

theorem five_excess (hx : x ∈ shellSet N)
    (hl : (lowPowers N x).card = 5) (hh : (highPowers N x).card = 0) :
    -5 ≤ powerContrast N x ∧ powerContrast N x ≤ 1 := by
  obtain ⟨p,hp,hm⟩ := least_low_block (card_pos.mp (by rw [hl];norm_num))
  obtain ⟨he,hc⟩ := five_power_read hx hp hm hl hh
  constructor <;> linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
