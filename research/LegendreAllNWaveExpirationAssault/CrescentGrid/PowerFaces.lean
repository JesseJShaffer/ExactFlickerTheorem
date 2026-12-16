import PowerPivot
import PowerPhase
import PowerSubsets
import PowerBands
import PowerMinimum
import PowerSlope

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}

theorem pivot_length (hp : p ∈ lowPowers N x) :
    (otherSources x p).card + 1 = (lowPowers N x).card + (highPowers N x).card := by
  rw [whole_power_split,otherSources,card_erase_of_mem (mem_filter.mp hp).1]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨_,(mem_filter.mp hp).1⟩)

theorem pivot_positive_count (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hs : ∀ T ∈ powerCrossings N x p, powerPhase N x T = 1) :
    powerContrast N x = 1 - (powerCrossings N x p).card := by
  rw [power_pivot_read hx hp, sum_congr rfl hs,sum_const,nsmul_eq_mul,mul_one]

theorem pivot_two_bound (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hs : ∀ T ∈ powerCrossings N x p, powerPhase N x T = 1)
    (hc : (powerCrossings N x p).card ≤ 2) : |powerContrast N x| ≤ 1 := by
  rw [pivot_positive_count hx hp hs,abs_le]
  constructor <;> linarith

theorem one_low_no_excess (hx : x ∈ shellSet N) (h : (lowPowers N x).card = 1) :
    |powerContrast N x| ≤ 1 := by
  obtain ⟨p,he⟩ := card_eq_one.mp h
  have hp : p ∈ lowPowers N x := he.symm ▸ mem_singleton_self _
  have hw : (otherSources x p).card ≤ 2 := by
    linarith only [pivot_length hp, high_power_limit hx,h]
  apply pivot_two_bound hx hp
  · intro T hT
    apply prod_eq_one
    intro q hq
    have hv := mem_erase.mp (mem_powerset.mp (mem_filter.mp hT).1 hq)
    have hn : ¬ sourcePower x q ≤ gridRoot N := fun h =>
      hv.1 (mem_singleton.mp (he ▸ (show q ∈ lowPowers N x from mem_filter.mpr ⟨hv.2,h⟩)))
    exact ite_eq_right hn
  have ht : powerCrossings N x p ⊆ powersetCard 1 (otherSources x p) := by
    intro T hT
    obtain ⟨ha,hb⟩ := crossing_sizes hx hp hT
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp hT).1,by linarith⟩
  exact (card_le_card ht).trans (by rwa [card_powersetCard,Nat.choose_one_right])

theorem singleton_forced_high (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hm : leastBlock x p) (hw : (otherSources x p).card = 3)
    (hs : S ∈ powerCrossings N x p) (hS : S.card = 1)
    (he : highPowers N x = {q}) : S = {q} := by
  obtain ⟨r,rfl⟩ := card_eq_one.mp hS
  have hq : q ∈ highPowers N x := he.symm ▸ mem_singleton_self _
  obtain ⟨hq,hg⟩ := mem_sdiff.mp hq
  have hr := (mem_erase.mp (mem_powerset.mp (mem_filter.mp hs).1 (mem_singleton_self r))).2
  by_cases h : sourcePower x r ≤ gridRoot N
  · by_contra hv
    have hm' : q ∈ otherSources x p \ {r} := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun he => hg (he.symm ▸ hp),hq⟩,fun h => hv (by rw [mem_singleton.mp h])⟩
    exact hg (mem_filter.mpr ⟨hq,(singleton_above_rest hx hp hm hs hw.ge q hm').le.trans h⟩)
  have ht : r ∈ highPowers N x := mem_sdiff.mpr ⟨hr,fun t => h (mem_filter.mp t).2⟩
  rwa [he,mem_singleton,←singleton_inj] at ht

theorem three_low_one_high (hx : x ∈ shellSet N) (h : (lowPowers N x).card = 3)
    (hh : (highPowers N x).card = 1) : |powerContrast N x| ≤ 1 := by
  obtain ⟨p,hp,hm⟩ := least_low_block (card_pos.mp (by rw [h]; norm_num))
  obtain ⟨q,hq⟩ := card_eq_one.mp hh
  have hw : (otherSources x p).card = 3 := by linarith only [pivot_length hp,h,hh]
  have hi : powerCrossings N x p ⊆ {{q}, otherSources x p \ {q}} := by
    intro T ht
    have hT := mem_powerset.mp (mem_filter.mp ht).1
    obtain ⟨ha,hb⟩ := crossing_sizes hx hp ht
    rw [mem_insert,mem_singleton]
    rcases eq_or_ne T.card 1 with h1|h1
    · exact Or.inl (singleton_forced_high hx hp hm hw ht h1 hq)
    have he := singleton_forced_high hx hp hm hw (power_crossing_flip hx hp ht)
      (by linarith only [lt_of_le_of_ne (show 1 ≤ T.card from ha) (Ne.symm h1),hb,hw,complementary_size ht]) hq
    exact Or.inr (by rw [←he,Finset.sdiff_sdiff_eq_self hT])
  apply pivot_two_bound hx hp _ ((card_le_card hi).trans card_le_two)
  have hv : q ∈ highPowers N x := hq.symm ▸ mem_singleton_self _
  obtain ⟨hq,hg⟩ := mem_sdiff.mp hv
  have ho : q ∈ otherSources x p := mem_erase.mpr ⟨fun he => hg (he.symm ▸ hp),hq⟩
  have he : cubePhase N x q = 1 := ite_eq_right fun hv => hg (mem_filter.mpr ⟨hq,hv⟩)
  intro T ht
  rcases mem_insert.mp (hi ht) with rfl|ht'
  · rw [powerPhase,prod_singleton,he]
  rw [mem_singleton.mp ht',powerPhase,sdiff_singleton_eq_erase]
  have hv := prod_erase_mul (primeDivisorSupport x) (cubePhase N x) (mem_filter.mp hp).1
  have hq' := prod_erase_mul (otherSources x p) (cubePhase N x) ho
  change powerPhase N x (otherSources x p) * _ = powerPhase N x _ at hv
  rw [whole_phase,phaseColumn,h,cubePhase,ite_eq_left (mem_filter.mp hp).2] at hv
  rw [he,mul_one] at hq'
  rw [hq']
  exact show powerPhase N x (otherSources x p) = 1 by linarith only [hv]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
