import PowerPhase
import PowerZero
import PowerSubsets
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {x N : ℕ}

/-- The cut is on whole powers, including a cube of a small prime. -/
def highPowers (N x : ℕ) := primeDivisorSupport x \ lowPowers N x

theorem high_power_limit (hx : x ∈ shellSet N) : (highPowers N x).card ≤ 2 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hs : highPowers N x ⊆ primeDivisorSupport x := sdiff_subset
  have hd : sourceProduct x (highPowers N x) ∣ x :=
    ⟨_,(source_product_split (Nat.one_le_of_lt hl) hs).1.symm⟩
  apply le_of_not_gt
  intro h
  have hh : (gridRoot N + 1)^3 ≤ x := calc
    _ ≤ (gridRoot N + 1)^(highPowers N x).card := Nat.pow_le_pow_right (by positivity) h
    _ = ∏ _p ∈ highPowers N x, (gridRoot N + 1) := (prod_const ..).symm
    _ ≤ sourceProduct x (highPowers N x) := by
      apply prod_le_prod
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      exact lt_of_not_ge fun he => hb (mem_filter.mpr ⟨ha,he⟩)
    _ ≤ x := Nat.le_of_dvd (Nat.one_le_of_lt hl) hd
  exact (icbrtNat_spec (N*N+2*N)).2.not_ge (hh.trans hu)

theorem all_high_contrast (hx : x ∈ shellSet N) (h : lowPowers N x = ∅)
    (hw : 2 ≤ smallOmega x) : powerContrast N x = -1 := by
  have hu := high_power_limit hx
  rw [highPowers,h,sdiff_empty] at hu
  have hs : smallOmega x = 2 := le_antisymm hu hw
  have hc (p : ℕ) (hp : p ∈ primeDivisorSupport x) : 1 + cubePhase N x p = 2 := by
    have he : ¬sourcePower x p ≤ gridRoot N := fun he =>
      (eq_empty_iff_forall_notMem.mp h p (mem_filter.mpr ⟨hp,he⟩))
    norm_num [cubePhase,he]
  have hi := phase_hyperbola hx
  rw [phaseColumn,h,card_empty,pow_zero,prod_congr rfl hc,prod_const] at hi
  unfold smallOmega at hs
  rw [hs] at hi
  rw [phase_grid_read hx]
  linarith only [hi]

theorem power_excess_odd (hx : x ∈ shellSet N) (h2 : 2 ≤ x)
    (he : 1 < |powerContrast N x|) : Odd (lowPowers N x).card := by
  apply Nat.not_even_iff_odd.mp
  intro h
  rcases (lowPowers N x).eq_empty_or_nonempty with hu|hu
  · have hw : 2 ≤ smallOmega x := by
      have hp : 1 ≤ smallOmega x := PowerBitmapAndBackfillClock.clock_nonunit h2
      refine lt_of_le_of_ne hp fun h1 => ?_
      rw [(contrast_zero_iff_single_source hx h2).mpr h1.symm] at he
      norm_num at he
    rw [all_high_contrast hx hu hw] at he
    norm_num at he
  rw [even_low_power_cancellation hx hu h] at he
  norm_num at he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
