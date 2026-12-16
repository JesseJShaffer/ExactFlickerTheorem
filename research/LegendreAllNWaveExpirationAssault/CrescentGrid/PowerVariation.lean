import PowerPhase
import PowerBands
import PowerGuard
import PowerZero
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.LegendreBilateralRead.BilateralReadout

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x b : ℕ}

def phaseVariation (N b : ℕ) : ℤ := ∑ x ∈ headRows N b, |powerContrast N x|

def oddVariation (N b : ℕ) : ℤ :=
  ∑ x ∈ headRows N b with Odd (lowPowers N x).card, max (|powerContrast N x|-1) 0

theorem power_variation_digit (hx : x ∈ shellSet N) (h2 : 2 ≤ x) :
    |powerContrast N x| + (if x.Prime then 1 else 0 : ℤ) +
      (if smallOmega x = 1 ∧ ¬x.Prime then 1 else 0 : ℤ) =
      1 + if Odd (lowPowers N x).card then max (|powerContrast N x|-1) 0 else 0 := by
  by_cases h : smallOmega x = 1
  · rw [(contrast_zero_iff_single_source hx h2).mpr h]
    by_cases hp : x.Prime <;> norm_num [hp,h]
  have hp : ¬x.Prime := fun pp => h ((clock_prime_iff _).mpr pp).2
  have hl := Int.one_le_abs (mt (contrast_zero_iff_single_source hx h2).mp h)
  rw [ite_eq_right hp,ite_eq_right (fun ht => h ht.1),max_eq_left (by linarith only [hl] :
    0 ≤ |powerContrast N x|-1)]
  split
  · ring
  rename_i hv
  exact (by linarith only [hl,le_of_not_gt (mt (power_excess_odd hx h2) hv)])

theorem power_variation_exact (hn : 1 ≤ N) (hb : b ≤ N) :
    phaseVariation N b + ((shellSet N).filter Nat.Prime).card +
      (isolatedPowers N b).card = (headRows N b).card + oddVariation N b := by
  have h (x : ℕ) (hx : x ∈ headRows N b) := power_variation_digit
    (mem_filter.mp hx).1 (hn.trans_lt ((Nat.le_mul_self N).trans_lt
      (mem_Ioc.mp (mem_filter.mp hx).1).1))
  have hp : (headRows N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [headRows,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun he => ⟨⟨he.1,prime_clears_cut he.1 he.2 hb⟩,he.2⟩⟩
  have he := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,hp,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one,←sum_filter] at he
  exact he

theorem power_variation_floor (hn : 1 ≤ N) (h1 : 1 ≤ b) (hb : b ≤ N) :
    ((headRows N b).card : ℤ) - phaseVariation N b - powerRungs N b ≤
      ((shellSet N).filter Nat.Prime).card := by
  have h0 : 0 ≤ oddVariation N b := sum_nonneg fun _ _ => le_max_right _ _
  have hh : ((isolatedPowers N b).card : ℤ) ≤ powerRungs N b := by
    exact_mod_cast isolated_power_count h1
  linarith only [h0,hh,power_variation_exact hn hb]

/-- All head levels, including no screening at all, share the same comparison. -/
theorem phase_absolute_saves_square (N b : ℕ) :
    phaseVariation N b ≤ ∑ x ∈ headRows N b, powerContrast N x ^ 2 := by
  apply sum_le_sum
  intro x _
  rcases eq_or_ne (powerContrast N x) 0 with h|h
  · simp [h]
  have h1 := Int.one_le_abs h
  have hs := mul_le_mul_of_nonneg_left h1 (abs_nonneg (powerContrast N x))
  rwa [mul_one,←pow_two,sq_abs] at hs

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
