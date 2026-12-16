import TierDigits
import TierProduct
import TrimAddresses
import PowerGuard
import PolarDiscount
import MirrorQuadratic
import TrimPrimeRead
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.LegendreBilateralRead.BilateralReadout

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

open PowerBitmapAndBackfillClock

def tierCarrier (N b : ℕ) :=
  headRows N b \ (Ioc 0 (powerRungs N b)).image (tipAddress N)

theorem tier_tips_cost (N b : ℕ) :
    (headRows N b).card ≤ (tierCarrier N b).card + powerRungs N b := by
  have h : (headRows N b).card ≤ (tierCarrier N b).card +
      ((Ioc 0 (powerRungs N b)).image (tipAddress N)).card := card_le_card_sdiff_add_card
  refine h.trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (by simp)

theorem tier_shell_local (hn : 1 ≤ N) (h1 : 1 ≤ b) (hx : x ∈ tierCarrier N b) :
    tierProduct N b x = if Nat.Prime x then 1 else 0 := by
  obtain ⟨ha,hh⟩ := mem_sdiff.mp hx
  have he : smallOmega x = 1 ↔ Nat.Prime x := by
    refine ⟨fun hw => ?_,fun hp => ((clock_prime_iff x).mpr hp).2⟩
    by_contra hh'
    exact hh (mem_image.mpr (isolated_power_tip h1 (mem_filter.mpr ⟨ha,hw,hh'⟩)))
  simp only [tier_product_exact hn h1 ha,he]

/-- Any head in the stated interval, including b = 1. Only the divisor columns
    through N, their complementary cofactors, and the odd tips are read. -/
theorem tier_shell_count (hn : 1 ≤ N) (h1 : 1 ≤ b) (hb : b ≤ N) :
    (∑ x ∈ tierCarrier N b, ∏ j ∈ Icc 0 (powerRungs N b),
      ∑ d ∈ tierDigits N x j, (-1:ℤ)^smallOmega d) =
      ((shellSet N).filter Nat.Prime).card := by
  have h (x : ℕ) (hx : x ∈ tierCarrier N b) :
      (∏ j ∈ Icc 0 (powerRungs N b), ∑ d ∈ tierDigits N x j, (-1:ℤ)^smallOmega d) =
        if Nat.Prime x then 1 else 0 := by
    rw [←tier_shell_local hn h1 hx]
    exact prod_congr rfl fun _ _ => tier_digit_read (mem_filter.mp (mem_sdiff.mp hx).1).1
  have hp : (tierCarrier N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [tierCarrier,mem_filter,mem_sdiff]
    refine ⟨fun he => ⟨(mem_filter.mp he.1.1).1,he.2⟩,fun he =>
      ⟨⟨mem_filter.mpr ⟨he.1,prime_clears_cut he.1 he.2 hb⟩,?_⟩,he.2⟩⟩
    intro hh
    obtain ⟨j,hj,hv⟩ := mem_image.mp hh
    rw [tip_power] at hv
    exact Nat.Prime.not_prime_pow (x:=_) (n:=2*j+1)
      (by linarith only [(mem_Ioc.mp hj).1]) (hv.symm ▸ he.2)
  rw [sum_congr rfl h,sum_boole,hp]

theorem polar_floor_exact (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hb : N*N+2*N < (b+1)^7) :
    (∑ x ∈ innerPowerGrid N b, polarRead N x) + 4 * ∑ x ∈ innerPowerGrid N b, fiveLow N x =
      (((shellSet N).filter Nat.Prime).card : ℤ) := by
  apply mul_left_cancel₀ (by norm_num : (15:ℤ) ≠ 0)
  rw [mul_sum,←sum_add_distrib,mul_sum,←two_tip_quadratic hn h1 h2 hb]
  refine sum_congr rfl fun x hx => ?_
  have ha := (mem_erase.mp (mem_erase.mp hx).2).2
  rw [polar_discount_exact hn hb ha,mirror_quadratic_exact (mem_filter.mp ha).1
    (by nlinarith only [hn,(mem_Ioc.mp (mem_filter.mp ha).1).1]) (seventh_source_budget hb ha)]
  split <;> norm_num

theorem polar_floor (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (hb : N*N+2*N < (b+1)^7) :
    (∑ x ∈ innerPowerGrid N b, polarRead N x) ≤ (((shellSet N).filter Nat.Prime).card : ℤ) := by
  rw [←polar_floor_exact hn h1 h2 hb]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ hx =>
    (five_low_bounds hb (mem_erase.mp (mem_erase.mp hx).2).2).1))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
