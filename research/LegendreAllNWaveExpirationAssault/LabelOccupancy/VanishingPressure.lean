import GeneratedCut
import UniformWindowCost
import BalancedWidth
import LiftedColumns
import FixedScreenColumns
import CrossingGram
import SignedLagPressure
import LagBudget
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b k : ℕ}

def scaleOnset (k : ℕ) : ℕ := max (2^192) ((4^(2^k))^3)

/-- The same ruler works at every screen between cube and square root. -/
theorem ruler_energy_decay (hk : 1 ≤ k) (hn : scaleOnset k ≤ N)
    (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) :
    ((k:ℤ)+2)^2 * earlyMoment N b ≤ 12*(N:ℤ)^2 := by
  obtain ⟨n,hn',hφ⟩ := generated_density hk
  obtain ⟨h192,hg⟩ := max_le_iff.mp hn
  have hE := generated_window_cost h192 hb h2 hs (hn'.trans (le_icbrtNat_of_cube_le hg))
  have hp : 0 < (genPrimorial n:ℤ) := by
    exact_mod_cast (show 0 < genPrimorial n by linarith [genPrimorial_two_le n])
  have hd : ((k:ℤ)+2)*(genPrimorial n).totient ≤ 2*genPrimorial n := by exact_mod_cast hφ
  apply le_of_mul_le_mul_left _ (show 0 < (genPrimorial n:ℤ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg ((k:ℤ)+2)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (sq_nonneg (N:ℤ))]

theorem fixed_energy_decay (hk : 1 ≤ k) (hn : scaleOnset k ≤ N) :
    ((k:ℤ)+2)^2 * fixedMoment N N.sqrt ≤ 12*(N:ℤ)^2 := by
  have h4 : 4 ≤ N := le_trans (by norm_num : 4 ≤ 2^192) (max_le_iff.mp hn).1
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr h4
  have h3 : N < (N.sqrt+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [fixed_lag_pressure h4,←lag_pressure_exact h3 h2 le_rfl]
  exact ruler_energy_decay hk hn h3 h2 le_rfl

theorem fixed_weighted_decay (hk : 1 ≤ k) (hn : scaleOnset k ≤ N) :
    ((k:ℚ)+2)^2 * (crossingWeight N N.sqrt * (fixedMoment N N.sqrt:ℚ)) ≤ 4*(N:ℚ)^2 := by
  have h4 : 4 ≤ N := le_trans (by norm_num : 4 ≤ 2^192) (max_le_iff.mp hn).1
  have hp := weight_le_keys h4
  have h : ((k:ℚ)+2)^2 * fixedMoment N N.sqrt ≤ 12*(N:ℚ)^2 := by
    exact_mod_cast fixed_energy_decay hk hn
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h hp.1).trans
  have he := hp.2.trans (third_key_mass (max_le_iff.mp hn).1)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (N:ℚ))]

theorem fixed_energy_vanishes (r : ℕ) :
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → (r:ℤ)^2 * fixedMoment N N.sqrt ≤ (N:ℤ)^2 := by
  refine ⟨scaleOnset (4*r+1), fun N hn => ?_⟩
  have h := fixed_energy_decay (show 1 ≤ 4*r+1 by linarith) hn
  push_cast at h
  have he : 0 ≤ fixedMoment N N.sqrt := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 12*(r:ℤ)^2 ≤ (4*(r:ℤ)+1+2)^2 := by nlinarith [Int.natCast_nonneg r,sq_nonneg (r:ℤ)]
  linarith only [h,mul_le_mul_of_nonneg_right hr he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
