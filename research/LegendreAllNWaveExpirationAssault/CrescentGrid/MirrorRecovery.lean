import MirrorCross
import MirrorFilter
import MirrorDigits
import MirrorQuadratic
import PolarDiscount
import PowerSlope
import PowerTip
import PowerPhase
import PowerZero
import PowerBands
import TrimPrimeRead
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open PowerBitmapAndBackfillClock

def mirrorRecovery (N x : ℕ) : ℤ :=
  (1 - ((upperSingles N x).card:ℤ)) * (mirrorPhase N x + shortPhase N x)

theorem mirror_recovers (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) :
    mirrorRecovery N x = (if smallOmega x = 1 then 2 else 0) + 2 * fiveLow N x := by
  have hi := (mem_filter.mp hx).1
  have h2 : 2 ≤ x := by nlinarith only [hn,(mem_Ioc.mp hi).1]
  have hw := whole_power_split N x
  have ht := power_slope_wall (by norm_num) hb hx
  by_cases h : smallOmega x = 1
  · have hs := (contrast_zero_iff_single_source hi h2).mpr h
    rw [phase_grid_read hi] at hs
    have he : upperSingles N x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hu,hv⟩ := mem_filter.mp hp
      have hg : p ∈ shortSources N x := mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hv⟩
      rw [single_no_short hi h] at hg
      exact notMem_empty _ hg
    rw [mirrorRecovery,he,ite_eq_left h,mirror_single_read hi h,fiveLow,single_low_empty hi h]
    norm_num
    linarith
  have hm : 2 ≤ smallOmega x := lt_of_le_of_ne (clock_nonunit h2) (Ne.symm h)
  rw [ite_eq_right h,zero_add,mirrorRecovery,fiveLow]
  rcases (highPowers N x).eq_empty_or_nonempty with hu|hu
  · rw [mirror_low_all hu,upperSingles,hu,filter_empty,card_empty,Nat.cast_zero,sub_zero,one_mul]
    rw [hu,card_empty] at hw
    split
    · ring
    next hlo =>
      have hv : Even (lowPowers N x).card := by
        by_contra ho
        obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp ho
        have h1 : 1 ≤ j := by linarith
        have hh := seventh_source_budget hb hx
        have hj1 : j = 1 := by
          by_contra he
          have he2 : 2 ≤ j := lt_of_le_of_ne h1 (Ne.symm he)
          have he3 : j ≤ 2 := le_of_not_gt (fun h3 => by linarith)
          exact hlo (by linarith)
        have ha := three_blocks_need_upper hn hi (by linarith)
        rw [hu,card_empty] at ha
        exact (lt_irrefl _ ha)
      have hh := even_low_power_cancellation hi (card_pos.mp (by linarith)) hv
      rw [phase_grid_read hi] at hh
      linarith
  have ha := card_pos.mpr hu
  rw [mirror_cross_zero hi hu hm,ite_eq_right
    (show (lowPowers N x).card ≠ 5 by intro h5; linarith),mul_zero]

/-- Two complementary signed quadratic tests cancel the full fifth-layer loss. -/
theorem polar_mirror_local (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) :
    polarRead N x + 2 * mirrorRecovery N x = if smallOmega x = 1 then 5 else 0 := by
  rw [mirror_recovers hn hb hx]
  have he := polar_discount_exact hn hb hx
  split <;> split at he <;> first | contradiction | linarith

theorem polar_mirror_count (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hb : N*N+2*N < (b+1)^7) :
    (∑ x ∈ innerPowerGrid N b, polarRead N x) + 2 * ∑ x ∈ innerPowerGrid N b, mirrorRecovery N x =
      (5:ℤ) * ((shellSet N).filter Nat.Prime).card := by
  apply mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0)
  rw [mul_sum,←sum_add_distrib,mul_sum,←mul_assoc,show (3:ℤ)*5=15 by norm_num,
    ←two_tip_quadratic hn h1 h2 hb]
  refine sum_congr rfl fun x hx => ?_
  have ha := (mem_erase.mp (mem_erase.mp hx).2).2
  rw [polar_mirror_local hn hb ha,mirror_quadratic_exact (mem_filter.mp ha).1
    (by nlinarith only [hn,(mem_Ioc.mp (mem_filter.mp ha).1).1]) (seventh_source_budget hb ha)]
  split <;> norm_num


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
