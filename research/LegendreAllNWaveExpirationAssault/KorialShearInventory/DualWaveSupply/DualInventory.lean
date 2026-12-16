import DualRead
import SurfaceSources
import SurfaceMultiplicity
import SurfaceTransport
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhCapacity
import Goldbach.Research.JhObstruction.JhHeadTurnover
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n t x p a b d c : ℕ}

noncomputable def unitProjection (n t c : ℕ) :=
  ∑ x ∈ board (genPrimorial n) t 2, laneSquare n c x

noncomputable def sourceProjection (n t c : ℕ) :=
  ∑ x ∈ board (genPrimorial n) t 2, ((afterBank n x).card:ℚ) * laneSquare n c x

noncomputable def quietProjection (n t c : ℕ) :=
  ∑ x ∈ board (genPrimorial n) t 2 with quietStrike n x, laneSquare n c x

noncomputable def unusedProjection (n t c : ℕ) :=
  ∑ x ∈ board (genPrimorial n) t 2,
    (((afterBank n x).card - 1 - (surfaceAt n t x).card:ℕ):ℚ) * laneSquare n c x

theorem lane_square_nonneg (n c x : ℕ) : 0 ≤ laneSquare n c x := sq_nonneg _

theorem unused_nonneg (n t c : ℕ) : 0 ≤ unusedProjection n t c :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (lane_square_nonneg _ _ _)

theorem unit_prime_indicator (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) :
    (∑ x ∈ board (genPrimorial n) t 2, if x.Prime then (1:ℚ) else 0) =
      blockPure (genPrimorial n) t 2 := by
  let S := board (genPrimorial n) t 2
  have he : S.filter Nat.Prime = primeLanes S := by
    ext x
    rw [mem_filter]
    by_cases hx : x ∈ S
    · exact (prime_lane_mem (lane_range hn ht hx).1).symm
    · have hh : x ∉ primeLanes S := fun h => hx (mem_filter.mp h).1
      simp [hx,hh]
  have hw : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,prime_fiber_count hw]

/-- Every surface cost has a distinct unit of excess at that address. -/
theorem dual_inventory (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : c ∈ Icc 1 (scanY n 2)) :
    let D := cap2SetSelbergSupport n c
    unitProjection n t c + cap2Form n t D (best D idQ) + unusedProjection n t c =
      blockPure (genPrimorial n) t 2 + quietProjection n t c + sourceProjection n t c := by
  intro D
  rw [surface_weighted_projection hn ht,← unit_prime_indicator hn ht,unitProjection,unusedProjection,
    quietProjection,sourceProjection,sum_filter,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h,h'⟩ := lane_range hn ht hx
  rw [Nat.cast_sub (surface_excess hn ht x),← lane_square_balance hc h h']
  change laneSquare n c x + _ * laneSquare n c x + _ = _
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
