import StruckCofactors
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth LegendreTail98LargeLcmAndBlockPure
open GoldbachO1GreedyDualOffDiag
variable {n t c : ℕ}

noncomputable def negativeModes (n t : ℕ) (D : Finset ℕ) :=
  ∑ m ∈ cap2LcmImage D, max (-(lambda2Weight D m * cap2Err n t m)) 0

theorem grouped_one_sign (n t : ℕ) (D : Finset ℕ) :
    cap2GroupedTri n t D = cap2CoherentErr n t D + 2*negativeModes n t D := by
  rw [cap2CoherentErr_eq_lcm_grouped,negativeModes,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rcases le_total 0 (lambda2Weight D m * cap2Err n t m) with h|h
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
    ring

theorem grouped_cost_identity (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    mainMass n t D + cap2GroupedTri n t D =
      spill4 n 2 t + (struckMass n t c + 2*negativeModes n t D) := by
  intro D
  have he := projection_spill_struck hn ht hc
  dsimp only at he
  rw [selberg_cap2set_main_plus_err_decomp n t (cap2Set_quadSupport n c hc)] at he
  unfold mainMass
  rw [grouped_one_sign,← add_assoc,← add_assoc,he]

/-- Keep the original minimum, even when the first branch is below the
    coherent sum. The last two entries are nonnegative on fresh blocks. -/
noncomputable def priceAdjustment (n t : ℕ) (D : Finset ℕ) : ℚ :=
  min (mainMass n t D - cap2CoherentErr n t D)
    (min (2*negativeModes n t D) (largeLcmUpper n t D - cap2LargeLcmErr n t D))

theorem price_adjust_exact (n t : ℕ) (D : Finset ℕ) :
    errorBudget n t D = cap2CoherentErr n t D + priceAdjustment n t D := by
  rw [errorBudget,priceAdjustment,← min_add_add_left,← min_add_add_left]
  have hs := cap2_signed_split n t D
  rw [grouped_one_sign,add_sub_cancel]
  exact congrArg (min (mainMass n t D)) (congrArg (min (cap2CoherentErr n t D +
    2*negativeModes n t D)) (by linarith only [hs]))

theorem shared_cost_exact (hn : 2 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    mainMass n t D + errorBudget n t D =
      spill4 n 2 t + (struckMass n t c + priceAdjustment n t D) := by
  intro D
  have h := grouped_cost_identity hn ht hc
  dsimp only at h
  rw [grouped_one_sign] at h
  rw [price_adjust_exact]
  unfold D
  linarith only [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
