import MirrorDigits
import MirrorQuadratic
import PowerBands
import PowerFaces
import PowerHalf
import PowerPhase
import PowerPivot
import PowerQuintet
import PowerSlope
import PowerTip
import PowerZero
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open PowerBitmapAndBackfillClock

def polarRead (N x : ℕ) : ℤ :=
  (2 + 2*((lowPowers N x).card : ℤ) - (unitaryDigits N x).card) * shortPhase N x

def fiveLow (N x : ℕ) : ℤ :=
  if (lowPowers N x).card = 5 then shortPhase N x else 0

theorem single_low_empty (hi : x ∈ shellSet N) (h : smallOmega x = 1) :
    lowPowers N x = ∅ := by
  have hh : lowPowers N x ⊆ shortSources N x := by
    intro p hp
    obtain ⟨hv,hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hv,hu.trans (grid_root_le _)⟩
  rw [single_no_short hi h] at hh
  exact subset_empty.mp hh

theorem two_low_vanish (hi : x ∈ shellSet N) (h : smallOmega x = 2)
    (hl : (lowPowers N x).Nonempty) : shortPhase N x = 0 := by
  obtain ⟨p,hp⟩ := hl
  have hs : powerCrossings N x p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hv,hu⟩ := crossing_sizes hi hp ht
    have hh := pivot_length hp
    rw [whole_power_split,h] at hh
    linarith
  have hh := power_pivot_read hi hp
  rw [phase_grid_read hi,hs,sum_empty] at hh
  linarith

theorem five_low_bounds (hb : N*N+2*N < (b+1)^7) (hx : x ∈ headRows N b) :
    0 ≤ fiveLow N x ∧ fiveLow N x ≤ 6 := by
  rw [fiveLow]
  split
  · next hl =>
      have hi := (mem_filter.mp hx).1
      have hs := power_slope_wall (by norm_num) hb hx
      have he := five_excess hi hl (by linarith)
      rw [phase_grid_read hi] at he
      constructor <;> linarith
  norm_num

/-- The only possible deficit comes from five low blocks. -/
theorem polar_discount_exact (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) :
    polarRead N x + 4 * fiveLow N x = if smallOmega x = 1 then 1 else 0 := by
  have hi := (mem_filter.mp hx).1
  have h2 : 2 ≤ x := by nlinarith only [hn,(mem_Ioc.mp hi).1]
  have hc := unitary_grid_count hi
  have hw := whole_power_split N x
  have hu := high_power_limit hi
  have ht := power_slope_wall (by norm_num) hb hx
  unfold polarRead fiveLow
  by_cases h : smallOmega x = 1
  · have hs := (contrast_zero_iff_single_source hi h2).mpr h
    rw [phase_grid_read hi] at hs
    rw [single_low_empty hi h,single_source_column hi h,ite_eq_left h]
    norm_num
    linarith
  rw [ite_eq_right h]
  have hmin := lt_of_le_of_ne (clock_nonunit h2) (Ne.symm h)
  rcases (lowPowers N x).eq_empty_or_nonempty with hl|hl
  · rw [hl,card_empty] at hw
    rw [show smallOmega x = 2 by linarith] at hc
    norm_num at hc
    rw [hl,show (unitaryDigits N x).card = 2 by linarith]
    norm_num
  rcases Nat.even_or_odd (lowPowers N x).card with he|⟨m,hm⟩
  · have hs := even_low_power_cancellation hi hl he
    rw [phase_grid_read hi] at hs
    simp [show shortPhase N x = 0 by linarith]
  have hu6 := seventh_source_budget hb hx
  have hle : m ≤ 2 := by linarith
  rcases Nat.eq_zero_or_pos m with hz|hz
  · have h1 : (lowPowers N x).card = 1 := by norm_num [hm,hz]
    rcases (show 2 ≤ smallOmega x from hmin).eq_or_lt with hw2|hw2
    · simp [two_low_vanish hi hw2.symm hl]
    rw [show smallOmega x = 3 by linarith] at hc
    norm_num at hc
    rw [h1,show (unitaryDigits N x).card = 4 by linarith]
    norm_num
  rcases (show 1 ≤ m from hz).eq_or_lt with ho|ho
  · have h3 : (lowPowers N x).card = 3 := by norm_num [hm,←ho]
    have hne : smallOmega x ≠ 3 := fun eq => by
      have hs := three_blocks_need_upper hn hi eq
      linarith
    have h4 : smallOmega x = 4 := le_antisymm (by linarith)
      (lt_of_le_of_ne (by linarith) (Ne.symm hne))
    rw [h4] at hc
    norm_num at hc
    rw [h3,show (unitaryDigits N x).card = 8 by linarith]
    norm_num
  have h5 : (lowPowers N x).card = 5 := by norm_num [hm,le_antisymm hle ho]
  rw [show smallOmega x = 5 by linarith] at hc
  norm_num at hc
  rw [h5,show (unitaryDigits N x).card = 16 by linarith]
  norm_num


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
