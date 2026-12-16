import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import PowerQuartic
import PowerHalf
import PowerSlope
import PowerBands
import PowerPhase
import PowerZero
import PowerGuard
import SquareBitmapCost
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open PowerBitmapAndBackfillClock

/-- Retaining the unsigned axis costs one linear factor and saves a degree.
    The exceptional rows have exactly sixteen marks including the unit. -/
theorem seventh_dual_cubic (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) :
    (1-powerContrast N x^2)*(16-((unitaryDigits N x).card:ℤ)) =
      if smallOmega x = 1 then 15 else 0 := by
  have hi := (mem_filter.mp hx).1
  have h2 : 2 ≤ x := by nlinarith only [hn,(mem_Ioc.mp hi).1]
  by_cases h : smallOmega x = 1
  · rw [ite_eq_left h,(contrast_zero_iff_single_source hi h2).mpr h,single_source_column hi h]
    norm_num
  rw [ite_eq_right h]
  rcases le_or_gt |powerContrast N x| 1 with he|he
  · have ha := Int.one_le_abs (mt (contrast_zero_iff_single_source hi h2).mp h)
    rw [←sq_abs,le_antisymm he ha]
    ring
  obtain ⟨hl,hh,_⟩ := seventh_excess_shape hn hb hx he
  have hc := unitary_grid_count hi
  rw [←whole_power_split,hl,hh] at hc
  rw [show (unitaryDigits N x).card = 16 by norm_num at hc; linarith]
  norm_num

theorem one_source_square_gate (hb : 1 ≤ b) (hx : x ∈ headRows N b) :
    x.Prime ↔ smallOmega x = 1 ∧ x ∉ squareShadow N b (gridRoot N) := by
  have hi := (mem_filter.mp hx).1
  constructor
  · intro hp
    refine ⟨((clock_prime_iff _).mpr hp).2,fun h => ?_⟩
    obtain ⟨p,hp',hv⟩ := mem_biUnion.mp h
    have hd := (visible_square_slot x p).mpr (mem_filter.mp hv).2
    have ht : p ∣ x := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hd
    exact (above_bank_iff.mp (prime_clears_cut hi hp (grid_root_le N)) p (mem_filter.mp hp').2 ht).not_ge
      (mem_Ioc.mp (mem_filter.mp hp').1).2
  rintro ⟨hw,hs⟩
  by_contra he
  obtain ⟨hp,hh,hj,hv⟩ := isolated_power_rung hb
    (show x ∈ isolatedPowers N b from mem_filter.mpr ⟨hx,hw,he⟩)
  let j := eDepthExec x x.minFac / 2
  have h3 : 3 ≤ 2*j+1 := by unfold j; linarith only [(mem_Ioc.mp hj).1]
  have hz : x.minFac ≤ gridRoot N := le_icbrtNat_of_cube_le
    ((Nat.pow_le_pow_right hp.pos h3).trans (hv.le.trans (mem_Ioc.mp hi).2))
  exact hs (visible_square_row hi (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh,hz⟩,hp⟩)
    ((Nat.pow_dvd_pow x.minFac (le_trans (by norm_num : 2 ≤ 3) h3)).trans (dvd_of_eq hv)))

def powerMask (N b : ℕ) := headRows N b \ squareShadow N b (gridRoot N)

theorem seventh_prime_conservation (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hb : N*N+2*N < (b+1)^7) :
    (∑ x ∈ powerMask N b,
      (1-powerContrast N x^2)*(16-((unitaryDigits N x).card:ℤ))) =
      (15:ℤ) * ((shellSet N).filter Nat.Prime).card := by
  have hd (x : ℕ) (hx : x ∈ powerMask N b) :
      (1-powerContrast N x^2)*(16-((unitaryDigits N x).card:ℤ)) =
      15 * (if x.Prime then 1 else 0 : ℤ) := by
    obtain ⟨ha,hv⟩ := mem_sdiff.mp hx
    rw [seventh_dual_cubic hn hb ha]
    have he : x.Prime ↔ smallOmega x = 1 := (one_source_square_gate h1 ha).trans
      (and_iff_left hv)
    simp [he]
  have hp : (powerMask N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [powerMask,mem_filter,mem_sdiff]
    refine ⟨fun h => ⟨(mem_filter.mp h.1.1).1,h.2⟩,fun h => ?_⟩
    have hi : x ∈ headRows N b := mem_filter.mpr ⟨h.1,prime_clears_cut h.1 h.2 h2⟩
    exact ⟨⟨hi,((one_source_square_gate h1 hi).mp h.2).2⟩,h.2⟩
  rw [sum_congr rfl hd,←mul_sum,sum_boole,hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
