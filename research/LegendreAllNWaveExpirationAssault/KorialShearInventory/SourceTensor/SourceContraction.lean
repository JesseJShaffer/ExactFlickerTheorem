import SignedPolarity
import WaveTensor
import DualRead
import DualInventory
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag

theorem lane_basis (hc : 1 ≤ c) (hx : 0 < x) :
    let D := cap2SetSelbergSupport n c
    laneSquare n c x = 1/totalG D idQ +
      ∑ m ∈ cap2LcmImage D, lambda2Weight D m / m * (waveInteraction m x:ℚ) := by
  intro D
  let S : Finset ℕ := {x}
  have h := lcm_expansion D (best D idQ) S id
  have he := lambda2_group D (fun m => ((S.filter (m ∣ ·)).card:ℚ))
  have hq : laneSquare n c x = ∑ m ∈ cap2LcmImage D,
      lambda2Weight D m * ((S.filter (m ∣ ·)).card:ℚ) := by
    refine Eq.trans ?_ (h.trans he.symm)
    rw [show S = {x} from rfl,sum_singleton]
    rfl
  have hm : ∑ m ∈ cap2LcmImage D, lambda2Weight D m / (m:ℚ) = 1/totalG D idQ :=
    lambda2_main_conservation (cap2Set_quadSupport n c hc)
  rw [hq,← hm,← sum_add_distrib]
  refine sum_congr rfl fun m hr => ?_
  obtain ⟨hp,hprod,_⟩ := wave_lcm_support hr
  have h0 : (m:ℚ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have ht : (waveInteraction m x:ℚ) + 1 = if m ∣ x then (m:ℚ) else 0 := by
    exact_mod_cast wave_interaction_exact hx hprod
  rw [← mul_one_add,add_comm (1:ℚ) _,ht]
  by_cases hd : m ∣ x
  · have e : S.filter (m ∣ ·) = S := filter_true_of_mem (by simpa [S] using hd)
    rw [e]
    simp [S,hd,div_mul_cancel₀ _ h0]
  · simp [S,hd]

theorem source_contraction (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    sourceProjection n t c - unitProjection n t c =
      (sourceSum n t:ℚ)/totalG D idQ +
      ∑ m ∈ cap2LcmImage D, lambda2Weight D m / m * (strandSum n t m false:ℚ) := by
  intro D
  let U := board (genPrimorial n) t 2
  have hr : sourceProjection n t c - unitProjection n t c =
      ∑ x ∈ U, (sourceDigit n x:ℚ) * laneSquare n c x := by
    rw [sourceProjection,unitProjection,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [sourceDigit,sub_mul]
  rw [hr]
  simp only [sourceSum,strandSum,switchedDigit,Bool.false_eq_true,ite_false,sub_zero,
    Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm (s := cap2LcmImage D),qsum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp : 0 < x := lt_of_lt_of_le Nat.two_pos (lane_range hn ht hx).1
  rw [lane_basis hc hp,mul_add,mul_one_div,mul_sum]
  refine congrArg (fun a : ℚ => (sourceDigit n x:ℚ)/totalG D idQ + a) (sum_congr rfl fun m _ => ?_)
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
