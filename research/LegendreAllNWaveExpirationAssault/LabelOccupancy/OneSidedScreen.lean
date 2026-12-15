import LiftedSupply
import LiftedColumns
import LagBudget
import FixedScreenColumns
import RemainingCrossings
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset GoldbachCondX1RowSpaceAndBDHFano CubicRSCTrapezoidGrammar
variable {N b : ℕ}

def middleKeys (N : ℕ) := (Ico N.sqrt (gridRoot N)).filter (fun t => (t+1).Prime)
def earlyTotal (N b : ℕ) : ℤ := ∑ t ∈ middleKeys N, earlyCharge N b (t+1)

/-- The short-screen correction is nonnegative *before* taking a square. -/
theorem early_total_upper (hn : 4 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    unspent N N.sqrt ≤ earlyTotal N b := by
  have he : ∑ t ∈ middleKeys N, fixedCharge N (t+1) = unspent N N.sqrt := by
    rw [fixed_column_suffix hn le_rfl (outer_cut_ge N)]
    refine sum_subset (filter_subset _ _) ?_
    intro t ht h
    exact charge_composite_zero hn (mem_Ico.mp ht).1 (mem_Ico.mp ht).2 fun hp =>
      h (mem_filter.mpr ⟨ht,hp⟩)
  rw [←he]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  exact (charge_interval hn hb hs (Nat.lt_succ_of_le (mem_Ico.mp ht).1) hp (mem_Ico.mp ht).2).2

theorem early_total_square (hn : 4 ≤ N) (b : ℕ) :
    (earlyTotal N b:ℚ)^2 ≤ keyMass N * (earlyMoment N b:ℚ) := by
  have h0 (t) (ht : t ∈ middleKeys N) : (0:ℚ) < 1/t := by
    have h := (show 2 ≤ N.sqrt from Nat.le_sqrt.mpr hn).trans (mem_Ico.mp (mem_filter.mp ht).1).1
    have : 0 < t := by linarith
    positivity
  have he := mass_cs (middleKeys N) (fun t => (earlyCharge N b (t+1):ℚ)) (fun t => 1/t)
    (fun t ht => (h0 t ht).le) fun t ht h => False.elim ((h0 t ht).ne' h)
  rw [earlyTotal,Int.cast_sum]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i hi => (h0 i hi).le))
  simp only [earlyMoment,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,div_div_eq_mul_div,
    div_one,mul_comm _ (_:ℚ)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem early_positive_square (hn : 4 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    (max 0 ((liftedSupply N b:ℚ) - ((shellSet N).filter Nat.Prime).card))^2 ≤
      keyMass N * (earlyMoment N b:ℚ) := by
  have h := lifted_supply_le hn hb hs
  rw [unspent_grid_step le_rfl (outer_cut_ge N)] at h
  have he : (liftedSupply N b:ℚ) ≤ ((shellSet N).filter Nat.Prime).card + (earlyTotal N b:ℚ) := by
    exact_mod_cast h.trans (add_le_add_right (early_total_upper hn hb hs) _)
  refine le_trans ?_ (early_total_square hn b)
  rw [←sq_abs (earlyTotal N b:ℚ)]
  exact pow_le_pow_left₀ (le_max_left ..)
    (max_le (abs_nonneg _) ((sub_le_iff_le_add'.mpr he).trans (le_abs_self _))) 2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
