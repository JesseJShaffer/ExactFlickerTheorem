import FirstBundles
import QuadraticSelector
import ProjectedLadder
import ContactProjection
import ResidualRead
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x : ℕ}

def dualCount (N b : ℕ) :=
  ∑ x ∈ headRows N b, ((quadraticColumns N x).card + (firstBundles N b x).card)

theorem dual_read (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h2 : 2 ≤ b)
    (hx : x ∈ headRows N b) :
    (quadraticColumns N x).card + (firstBundles N b x).card =
      if 0 < gridCharge N x then 1 else 0 := by
  have h1 : 1 ≤ gridRoot N := le_trans (by linarith : 1 ≤ b) hz
  have hm := (mem_filter.mp hx).1
  have he := residual_read hb hz (by linarith) hx
  rw [quadratic_selector_read hb (h2.trans hz) hx,first_bundles_card hb]
  by_cases hu : shellBank N x = 1
  · have h0 := early_vanishes_at_unit hb h1 hx hu
    rw [ite_eq_left hu,h0,add_zero] at he
    have hc := net_divisors_card hm
    rw [netDivisors,ite_eq_right (hu.le.trans h1).not_gt,quadratic_light hb h1 hx
      (hu.le.trans h1)] at hc
    have hzero := (Nat.add_eq_zero_iff.mp h0).2
    rw [ite_eq_left hu,hzero,ite_eq_right (lt_irrefl 0),hc,add_zero]
    split
    · rename_i hg
      exact le_antisymm (le_trans (Nat.le_add_right ..) he.le) hg
    exact Nat.eq_zero_of_not_pos (by assumption)
  have hn : ¬x.Prime := fun hp => hu ((unit_bank_rough hm).mpr
    (prime_clears_cut hm hp (grid_root_le N)))
  simp only [ite_eq_right hu,ite_eq_right hn,add_zero,zero_add,earlyContacts] at he
  rw [he,ite_eq_right hu]
  by_cases h : 0 < (shortEdges N b x).card
  · simp [h,(short_forces_heavy hb h1 hx h).2]
  simp [Nat.eq_zero_of_not_pos h]

theorem dual_count_exact (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) (h2 : 2 ≤ b) :
    dualCount N b = (chargedRows N b).card := by
  unfold dualCount chargedRows
  rw [sum_congr rfl (fun _ hx => dual_read hb hz h2 hx),sum_boole,Nat.cast_id]

theorem dual_grid_reduction
    (h : ∀ N : ℕ, 30 ≤ N → dualCount N (icbrtNat N) < (headRows N (gridRoot N)).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply projected_ladder_reduction
  intro n hn
  have hz : icbrtNat n ≤ gridRoot n :=
    le_icbrtNat_of_cube_le ((icbrtNat_spec n).1.trans (by nlinarith))
  have h2 : 2 ≤ icbrtNat n := le_icbrtNat_of_cube_le (by linarith)
  rw [←dual_count_exact (icbrtNat_spec n).2 hz h2]
  exact h n hn

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
