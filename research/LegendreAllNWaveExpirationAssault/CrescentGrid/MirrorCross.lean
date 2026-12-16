import MirrorFilter
import MirrorDigits
import PowerBands
import PowerSubsets
import PowerPhase
import PowerHalf

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

theorem two_upper_one_visible (hx : x ∈ shellSet N) (hl : lowPowers N x = ∅)
    (hw : 2 ≤ smallOmega x) : (upperSingles N x).card = 1 := by
  have hu := high_power_limit hx
  rw [highPowers,hl,sdiff_empty] at hu
  obtain ⟨p,q,hne,he⟩ := card_eq_two.mp (le_antisymm hu hw)
  have hp : ({p} : Finset ℕ) ⊆ primeDivisorSupport x := by simp [he]
  have hh := power_horizon hx hp
  rw [he,sdiff_singleton_eq_erase,erase_insert (by simpa using hne : p ∉ ({q} : Finset ℕ)),
    sourceProduct,sourceProduct,prod_singleton,prod_singleton] at hh
  rw [upperSingles,highPowers,hl,sdiff_empty,he]
  by_cases hg : sourcePower x q ≤ N
  · have hn := mt hh.mp hg.not_gt
    simp [filter_insert,filter_singleton,hg,hn]
  have hp' := hh.mpr (lt_of_not_ge hg)
  simp [filter_insert,filter_singleton,hg,hp']

theorem upper_product_long (hi : x ∈ shellSet N) (ha : (highPowers N x).Nonempty)
    (hg : (upperSingles N x).card ≠ 1) :
    N < sourceProduct x (highPowers N x) := by
  by_contra! h
  have hm : upperSingles N x = highPowers N x := by
    refine filter_eq_self.mpr fun p hp => ?_
    have ht := source_mono (Nat.one_le_of_lt (mem_Ioc.mp hi).1)
      (singleton_subset_iff.mpr hp) (show highPowers N x ⊆ primeDivisorSupport x from sdiff_subset)
    rw [sourceProduct,prod_singleton] at ht
    exact ht.trans h
  rw [hm] at hg
  exact h.not_gt (two_high_long (Subset.refl _) (lt_of_le_of_ne (card_pos.mpr ha) (Ne.symm hg)))

theorem low_sheet_complete (hi : x ∈ shellSet N) (ha : (highPowers N x).Nonempty)
    (hg : (upperSingles N x).card ≠ 1) :
    ((shortPowers N x).filter fun T => T ⊆ lowPowers N x) = (lowPowers N x).powerset := by
  have hl : lowPowers N x ⊆ primeDivisorSupport x := filter_subset ..
  have hh := (power_horizon hi hl).mpr (upper_product_long hi ha hg)
  ext T
  refine ⟨fun h => mem_powerset.mpr (mem_filter.mp h).2,fun h => ?_⟩
  have ht := mem_powerset.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hl),
    (source_mono (Nat.one_le_of_lt (mem_Ioc.mp hi).1) ht hl).trans hh⟩,ht⟩

/-- Every row with an upper block and at least two contributors cancels,
    irrespective of the multiplicities, number of low blocks or head choice. -/
theorem mirror_cross_zero (hi : x ∈ shellSet N) (ha : (highPowers N x).Nonempty)
    (hw : 2 ≤ smallOmega x) :
    (1 - ((upperSingles N x).card:ℤ)) * (mirrorPhase N x + shortPhase N x) = 0 := by
  by_cases hg : (upperSingles N x).card = 1
  · simp [hg]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (show lowPowers N x ≠ ∅ from
    fun h => hg (two_upper_one_visible hi h hw))
  have hpw := prod_one_add (f:=fun _ : ℕ => (-1:ℤ)) (lowPowers N x)
  rw [prod_eq_zero hp (by norm_num)] at hpw
  simp only [prod_const] at hpw
  rw [mirror_filter_exact hi,low_sheet_complete hi ha hg,←hpw,mul_zero,mul_zero]

theorem mirror_low_all (ha : highPowers N x = ∅) :
    mirrorPhase N x = shortPhase N x := by
  have ht : primeDivisorSupport x ⊆ lowPowers N x := sdiff_eq_empty_iff_subset.mp ha
  exact sum_congr rfl fun _ hs =>
    (low_short_read ((mem_powerset.mp (mem_filter.mp hs).1).trans ht)).symm


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
