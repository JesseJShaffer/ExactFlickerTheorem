import TrimAddresses
import PowerCubic
import PowerZero
import PowerPhase
import PowerHalf
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x B A M y : ℕ}

open Topologies.Domains.ExactExponentDomains_PrimeEx PowerBitmapAndBackfillClock
variable {b : ℕ}

def innerPowerGrid (N b : ℕ) :=
  ((headRows N b).erase (tipAddress N 1)).erase (tipAddress N 2)

theorem trim_cost (N b : ℕ) :
    (headRows N b).card ≤ (innerPowerGrid N b).card + 2 := by
  have he (s : Finset ℕ) (a : ℕ) : s.card ≤ (s.erase a).card + 1 := by
    by_cases h : a ∈ s
    · rw [card_erase_of_mem h]; exact Nat.sub_add_cancel (card_pos.mpr ⟨_,h⟩) |>.ge
    rw [erase_eq_of_notMem h]; exact Nat.le_succ _
  unfold innerPowerGrid
  exact (he _ _).trans (Nat.add_le_add_right (he _ _) 1)

theorem trim_unit_iff (hn : 30 ≤ N) (h1 : 1 ≤ b) (h7 : N*N+2*N < (b+1)^7)
    (hx : x ∈ innerPowerGrid N b) : x.Prime ↔ powerContrast N x = 0 := by
  obtain ⟨hc,hf,hd⟩ := show x ≠ tipAddress N 1 ∧ x ≠ tipAddress N 2 ∧ x ∈ headRows N b from
    ⟨(mem_erase.mp (mem_erase.mp hx).2).1,(mem_erase.mp hx).1,(mem_erase.mp (mem_erase.mp hx).2).2⟩
  have hi := (mem_filter.mp hd).1
  rw [contrast_zero_iff_single_source hi (by nlinarith only [hn,(mem_Ioc.mp hi).1])]
  refine ⟨fun hp => ((clock_prime_iff _).mpr hp).2,fun hw => ?_⟩
  by_contra he
  exact (seventh_tip_pair hn h1 h7 (mem_filter.mpr ⟨hd,hw,he⟩)).elim hc hf

/-- All remaining horizontal layers stay in the sum, including repeated primes. -/
theorem two_tip_prime_read (hn : 30 ≤ N) (h1 : 1 ≤ b) (h2 : b ≤ N)
    (h7 : N*N+2*N < (b+1)^7) :
    (∑ x ∈ innerPowerGrid N b,
      (1-powerContrast N x^2)*(16-((unitaryDigits N x).card:ℤ))) =
      (15:ℤ) * ((shellSet N).filter Nat.Prime).card := by
  have hs (x : ℕ) (hx : x ∈ innerPowerGrid N b) :
      (1-powerContrast N x^2)*(16-((unitaryDigits N x).card:ℤ)) =
      15 * (if x.Prime then 1 else 0 : ℤ) := by
    have ha := (mem_erase.mp (mem_erase.mp hx).2).2
    have hi := (mem_filter.mp ha).1
    have he := trim_unit_iff hn h1 h7 hx
    rw [contrast_zero_iff_single_source hi (by nlinarith only [hn,(mem_Ioc.mp hi).1])] at he
    rw [seventh_dual_cubic hn h7 ha]
    simp [he]
  have he : (innerPowerGrid N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [innerPowerGrid,mem_filter,mem_erase]
    refine ⟨fun h => ⟨(mem_filter.mp h.1.2.2).1,h.2⟩,fun h => ?_⟩
    have ht (j : ℕ) (hj : 0 < j) : x ≠ tipAddress N j := by
      rw [tip_power]
      exact fun e => Nat.Prime.not_prime_pow (x:=_) (n:=2*j+1) (by linarith) (e ▸ h.2)
    exact ⟨⟨ht _ (by norm_num),ht _ (by norm_num),mem_filter.mpr
      ⟨h.1,prime_clears_cut h.1 h.2 h2⟩⟩,h.2⟩
  rw [sum_congr rfl hs,←mul_sum,sum_boole,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
