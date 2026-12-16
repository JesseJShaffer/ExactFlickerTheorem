import MirrorInterior
import MirrorDigits
import PowerHalf
import PowerSlope
import PowerZero
import PowerCubic
import TrimPrimeRead
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open PowerBitmapAndBackfillClock
/-- Three local sums. The first counts all marks, the second counts singleton
    marks, and the third changes sign at every whole prime-power block. -/
def mirrorQuadratic (N x : ℕ) : ℤ :=
  (14 + ((unitaryDigits N x).card : ℤ) -
    6 * ((unitaryDigits N x).filter fun d => smallOmega d = 1).card) *
    ∑ d ∈ unitaryDigits N x, (-1:ℤ)^smallOmega d

theorem seventh_source_budget (hb : N*N+2*N < (b+1)^7) (hx : x ∈ headRows N b) :
    smallOmega x ≤ 6 := by
  have h := power_slope_wall (by norm_num) hb hx
  rw [←whole_power_split]
  linarith only [h,Nat.zero_le (highPowers N x).card]

theorem mirror_single_read (hx : x ∈ shellSet N) (hw : smallOmega x = 1) :
    mirrorPhase N x = 1 := by
  have ht := single_source_column hx hw
  have he : primeDivisorSupport 1 = ∅ := by
    ext d
    rw [mem_primeDivisorSupport_iff le_rfl]
    exact iff_of_false (fun h => h.1.not_dvd_one h.2) (notMem_empty _)
  rw [←mirror_read hx,ht,sum_singleton,smallOmega,he,card_empty,pow_zero]

/-- No cutoff on any individual exponent. -/
theorem mirror_quadratic_exact (hx : x ∈ shellSet N) (h2 : 2 ≤ x)
    (h6 : smallOmega x ≤ 6) :
    mirrorQuadratic N x = if smallOmega x = 1 then 15 else 0 := by
  rw [mirrorQuadratic,mirror_read hx,←source_count_grid hx]
  by_cases h : smallOmega x = 1
  · rw [ite_eq_left h,mirror_single_read hx h,single_no_short hx h,single_source_column hx h]
    norm_num
  rw [ite_eq_right h]
  by_cases he : mirrorPhase N x = 0
  · rw [he,mul_zero]
  have hw : 2 ≤ smallOmega x := lt_of_le_of_ne (clock_nonunit h2) (Ne.symm h)
  have ho := Nat.not_even_iff_odd.mp (fun hc => he (mirror_even_zero hx (clock_nonunit h2) hc))
  obtain ⟨j,hj⟩ := ho
  have hh : j = 1 ∨ j = 2 := by
    have h1 : 1 ≤ j := by linarith
    have h3 : j ≤ 2 := by linarith
    exact h1.eq_or_lt.imp Eq.symm fun hl => le_antisymm h3 hl
  rw [sources_visible hx hw he]
  change (14 + ((unitaryDigits N x).card : ℤ) - 6 * (smallOmega x:ℤ)) * _ = _
  have hh2 := unitary_grid_count hx
  rcases hh with hjj|hjj
  · rw [hj,hjj] at hh2 ⊢
    norm_num at hh2 ⊢
    rw [show (unitaryDigits N x).card = 4 by linarith]
    norm_num
  rw [hj,hjj] at hh2 ⊢
  norm_num at hh2 ⊢
  rw [show (unitaryDigits N x).card = 16 by linarith]
  norm_num

theorem two_tip_quadratic (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hb : N*N+2*N < (b+1)^7) :
    (∑ x ∈ innerPowerGrid N b, mirrorQuadratic N x) =
      (15:ℤ) * ((shellSet N).filter Nat.Prime).card := by
  rw [←two_tip_prime_read hn h1 h2 hb]
  refine sum_congr rfl fun x hx => ?_
  have h := (mem_erase.mp (mem_erase.mp hx).2).2
  have hi := (mem_filter.mp h).1
  rw [mirror_quadratic_exact hi (by nlinarith only [(mem_Ioc.mp hi).1,hn])
    (seventh_source_budget hb h),seventh_dual_cubic hn hb h]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
