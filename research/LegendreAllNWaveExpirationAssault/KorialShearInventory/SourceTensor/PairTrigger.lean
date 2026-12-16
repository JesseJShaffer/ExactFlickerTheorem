import SignedPolarity
import StrandDiagonal
import StrandHeight
import SwitchedPrice
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open Park01Legendre942

def hotRead (n t : ℕ) (D : Finset ℕ) (m : ℕ) : Prop :=
  ((pairBarrier n m : ℤ)+2*strandHeight n m+1) ≤
    unequalRead n t m (turnAt n t D m)

instance instHotRead (n t : ℕ) (D : Finset ℕ) (m : ℕ) : Decidable (hotRead n t D m) := by
  unfold hotRead
  infer_instance

noncomputable def strandOver (n t : ℕ) (D : Finset ℕ) (m : ℕ) : ℚ :=
  max (lambda2Weight D m / m * (orientedRead n t D m : ℚ) -
    |lambda2Weight D m| * strandHeight n m / m) 0

theorem strand_over_forces_pair (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ≤ scanY n 2) (hm : m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1)
    (ho : 0 < strandOver n t (cap2SetSelbergSupport n c) m) :
    hotRead n t (cap2SetSelbergSupport n c) m := by
  let D := cap2SetSelbergSupport n c
  let a := turnAt n t D m
  let B := (strandHeight n m:ℤ)
  have hh : B < |strandSum n t m a| := by
    by_contra! he
    have h' : |(orientedRead n t D m:ℚ)| ≤ (strandHeight n m:ℚ) := by exact_mod_cast he
    have h1 : lambda2Weight D m / m * (orientedRead n t D m:ℚ) ≤
        |lambda2Weight D m| * strandHeight n m / m := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h' (abs_nonneg _))) (Nat.cast_nonneg _)
    exact ho.not_ge (max_le (sub_nonpos.mpr h1) le_rfl)
  have hb : 0 ≤ B := Int.natCast_nonneg _
  have h1 : B + 1 ≤ |strandSum n t m a| := hh
  have he := pow_le_pow_left₀ (show 0 ≤ B+1 by linarith only [hb]) h1 2
  rw [sq_abs,strand_split] at he
  have hd := strand_diagonal_free hn ht hc hm a
  change strandDiagonal n t m a + _ ≤ B^2 at hd
  change _+2*B+1 ≤ unequalRead n t m a
  linarith only [hd,he]

noncomputable def pairExcess (n t c : ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ ((cap2LcmImage D).erase 1).filter (hotRead n t D), strandOver n t D m

theorem pair_excess_exact (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2) (hc : c ≤ scanY n 2) :
    let D := cap2SetSelbergSupport n c
    pairExcess n t c = ∑ m ∈ (cap2LcmImage D).erase 1, strandOver n t D m := by
  intro D
  refine sum_subset (filter_subset _ _) fun m hm he => ?_
  have hj : ¬ 0 < strandOver n t D m := fun hp =>
    he (mem_filter.mpr ⟨hm,strand_over_forces_pair hn ht hc hm hp⟩)
  exact le_antisymm (le_of_not_gt hj) (le_max_right _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
