import SignedLagPressure
import LiftedColumns
import LiftedSupply
import CrossingGram
import PronicFixedMass
import RemainingCrossings
import FixedScreenColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GoldbachCondX1RowSpaceDualAndSignedCrossRoom
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar GoldbachCondX1RowSpaceAndBDHFano
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

/-- Independent of column signs. No decision about the primality of a shell row. -/
def keyMass (N : ℕ) : ℚ :=
  ∑ t ∈ (Ico N.sqrt (gridRoot N)).filter (fun t => (t+1).Prime), (1:ℚ)/t

theorem key_mass_lt_one (hn : 16 ≤ N) : keyMass N < 1 := by
  have hh : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have hz : N.sqrt ≤ gridRoot N := outer_cut_ge N
  have hu : (gridRoot N)^3 ≤ (N.sqrt+1)^4 := by
    have hl : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
    apply le_trans (icbrtNat_spec (N*N+2*N)).1
    nlinarith only [Nat.mul_le_mul hl hl]
  exact predecessor_mass_lt_one hh hz hu (filter_subset _ _) fun _ h => (mem_filter.mp h).2

theorem weight_le_keys (hn : 4 ≤ N) :
    0 ≤ crossingWeight N N.sqrt ∧ crossingWeight N N.sqrt ≤ keyMass N := by
  have hh (S : Finset ℕ) (h : S ⊆ activeMiddle N N.sqrt) :
      (∑ t ∈ S, (1:ℚ)/t) ≤ keyMass N := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    obtain ⟨hi,hc⟩ := mem_filter.mp (h ht)
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨hi,by_contra fun hp => hc (charge_composite_zero hn hl hr hp)⟩
  unfold crossingWeight signMass
  exact ⟨le_max_of_le_left (sum_nonneg fun _ _ => by positivity),
    max_le (hh _ (filter_subset _ _)) (hh _ (filter_subset _ _))⟩

/-- A uniform two-sided certificate. All quantities on the estimating side
can be read before the later screen, including the sign reversal cost. -/
theorem joint_lag_bounds (hn : 4 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) :
    liftedSupply N b ≤ ((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N ∧
    (unspent N N.sqrt:ℚ)^2 ≤ crossingWeight N N.sqrt * (fixedMoment N N.sqrt:ℚ) ∧
    crossingWeight N N.sqrt * (fixedMoment N N.sqrt:ℚ) ≤
      keyMass N * ((lagPressure N b + reversalPrice N b:ℤ):ℚ) := by
  refine ⟨lifted_supply_le hn hb hs,crossing_signed_square hn le_rfl (outer_cut_ge N),?_⟩
  rw [←lag_pressure_exact hb h2 hs]
  have he : 0 ≤ fixedMoment N N.sqrt := sum_nonneg fun _ _ => by positivity
  have ht := weight_le_keys hn
  exact mul_le_mul ht.2 (by exact_mod_cast lifted_moment_le hn hb hs)
    (by exact_mod_cast he) (ht.1.trans ht.2)

/-- The lower bound stays on the positive branch before squaring. -/
theorem lag_prime_floor (hn : 4 ≤ N) (hb : N < (b+1)^3)
    (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) :
    (max 0 ((liftedSupply N b:ℚ) - ((shellSet N).filter Nat.Prime).card))^2 ≤
      keyMass N * ((lagPressure N b + reversalPrice N b:ℤ):ℚ) := by
  obtain ⟨h,h1,h2'⟩ := joint_lag_bounds hn hb h2 hs
  rw [unspent_grid_step le_rfl (outer_cut_ge N)] at h
  have hh : (liftedSupply N b:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (unspent N N.sqrt:ℚ) := by exact_mod_cast h
  apply le_trans _ (h1.trans h2')
  rw [←sq_abs (unspent N N.sqrt:ℚ)]
  exact pow_le_pow_left₀ (le_max_left ..)
    (max_le (abs_nonneg _) ((sub_le_iff_le_add'.mpr hh).trans (le_abs_self _))) 2

theorem short_lift_range (hn : 8 ≤ N) : 2 ≤ icbrtNat N ∧ icbrtNat N ≤ N.sqrt := by
  have hh : 2 ≤ icbrtNat N := le_icbrtNat_of_cube_le hn
  have ht := (icbrtNat_spec N).1
  rw [pow_succ,sq] at ht
  exact ⟨hh,Nat.le_sqrt.mpr ((Nat.le_mul_of_pos_right _ (show 0 < icbrtNat N by linarith)).trans ht)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
