import PowerPhase
import PowerSubsets
import PowerHalf
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}

def otherSources (x p : ℕ) := (primeDivisorSupport x).erase p
def powerCrossings (N x p : ℕ) := (otherSources x p).powerset.filter fun S =>
  sourceProduct x S ≤ N ∧ N < sourcePower x p * sourceProduct x S

/-- In each pair of marks differing by p's entire tower, only a
    crossing of the square horizon can survive. -/
theorem power_pivot_read (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x) :
    powerContrast N x = 1 - ∑ S ∈ powerCrossings N x p, powerPhase N x S := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  have he : insert p (otherSources x p) = primeDivisorSupport x := insert_erase ha
  have hm : p ∉ otherSources x p := notMem_erase _ _
  have hv := (source_power_born (Nat.one_le_of_lt (mem_Ioc.mp hx).1) ha).1.le
  rw [phase_grid_read hx,shortPhase,shortPowers,sum_filter,←he,sum_powerset_insert hm,
    ←sum_add_distrib,powerCrossings,sum_filter]
  congr 1
  refine sum_congr rfl fun S hs => ?_
  have hn : p ∉ S := fun h => hm (mem_powerset.mp hs h)
  rw [show sourceProduct x (insert p S) = _ from prod_insert (f:=sourcePower x) hn,
    show powerPhase N x (insert p S) = _ from prod_insert (f:=cubePhase N x) hn,
    cubePhase,ite_eq_left hb]
  change (if sourceProduct x S ≤ N then powerPhase N x S else 0) +
    (if sourcePower x p * sourceProduct x S ≤ N then -1 * powerPhase N x S else 0) = _
  by_cases h : sourcePower x p * sourceProduct x S ≤ N
  · have hh := (Nat.le_mul_of_pos_left (sourceProduct x S) hv).trans h
    simp [h,hh,not_lt_of_ge h]
  simp [h,lt_of_not_ge h]

theorem power_crossing_flip (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hs : S ∈ powerCrossings N x p) :
    otherSources x p \ S ∈ powerCrossings N x p := by
  obtain ⟨hs,ha,hb⟩ := mem_filter.mp hs
  have ht := mem_powerset.mp hs
  have he : ∀ T ⊆ otherSources x p, sourceProduct x (otherSources x p \ T) ≤ N ↔
      N < sourcePower x p * sourceProduct x T := by
    intro T hT
    have h : p ∈ primeDivisorSupport x := (mem_filter.mp hp).1
    have hn : p ∉ T := fun h => notMem_erase _ _ (hT h)
    have he : otherSources x p \ T = primeDivisorSupport x \ insert p T := by
      ext v
      simp [otherSources]
      tauto
    rw [he,power_horizon hx sdiff_subset,Finset.sdiff_sdiff_eq_self
      (insert_subset h (hT.trans (erase_subset ..)))]
    exact Iff.of_eq (congrArg (N < ·) (prod_insert (f:=sourcePower x) hn))
  refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(he S ht).mpr hb,(he _ sdiff_subset).mp ?_⟩
  rwa [Finset.sdiff_sdiff_eq_self ht]

theorem power_crossing_nonempty (hp : p ∈ lowPowers N x)
    (hs : S ∈ powerCrossings N x p) : S.Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro he
  have hh := (mem_filter.mp hs).2.2
  simp [he,sourceProduct] at hh
  exact hh.not_ge ((mem_filter.mp hp).2.trans (grid_root_le _))

theorem crossing_sizes (hx : x ∈ shellSet N) (hp : p ∈ lowPowers N x)
    (hs : S ∈ powerCrossings N x p) : 0 < S.card ∧ S.card < (otherSources x p).card := by
  have hu := card_pos.mpr (power_crossing_nonempty hp (power_crossing_flip hx hp hs))
  rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hs).1)] at hu
  exact ⟨card_pos.mpr (power_crossing_nonempty hp hs),lt_of_not_ge fun h => hu.ne (Nat.sub_eq_zero_of_le h).symm⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
