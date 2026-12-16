import SignedPolarity
import SourceDepth
import WaveTensor
import DualRead
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth

def strandAtom (n t m : ℕ) (active : Bool) (x : ℕ) : ℤ :=
  switchedDigit n t x active * waveInteraction m x

def strandDiagonal (n t m : ℕ) (active : Bool) : ℤ :=
  ∑ x ∈ board (genPrimorial n) t 2, strandAtom n t m active x ^ 2

def unequalRead (n t m : ℕ) (active : Bool) : ℤ :=
  let U := board (genPrimorial n) t 2
  ∑ x ∈ U, ∑ u ∈ U.erase x, strandAtom n t m active x * strandAtom n t m active u

theorem strand_split (n t m : ℕ) (active : Bool) :
    strandSum n t m active ^ 2 =
      strandDiagonal n t m active + unequalRead n t m active := by
  let U := board (genPrimorial n) t 2
  let f := strandAtom n t m active
  change (∑ x ∈ U, f x)^2 = (∑ x ∈ U, f x^2) + ∑ x ∈ U, ∑ u ∈ U.erase x, f x*f u
  rw [sq,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum,← sum_erase_add U (fun u => f x*f u) hx,sq,add_comm]

theorem strand_atom_square (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hx : x ∈ board (genPrimorial n) t 2) (active : Bool)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    strandAtom n t m active x ^ 2 ≤
      9*(1 + if m ∣ x then (m:ℤ)^2 else 0) := by
  have hp := lt_of_lt_of_le Nat.two_pos (lane_range hn ht hx).1
  obtain ⟨hm0,he,_⟩ := wave_lcm_support hm
  have hv := wave_interaction_exact hp he
  have hg := switched_digit_cap hn ht hx active
  have hg2 : switchedDigit n t x active ^ 2 ≤ 9 :=
    (sq_le_sq.mpr (show |switchedDigit n t x active| ≤ |(3:ℤ)| by simpa using hg))
  rw [strandAtom,mul_pow]
  refine mul_le_mul hg2 ?_ (sq_nonneg _) (by norm_num)
  by_cases h : m ∣ x
  · rw [ite_eq_left h] at hv ⊢
    rw [eq_sub_of_add_eq hv]
    nlinarith [Int.natCast_nonneg m]
  · rw [ite_eq_right h] at hv ⊢
    rw [eq_sub_of_add_eq hv]
    norm_num

theorem strand_diagonal_cap (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) (active : Bool) :
    strandDiagonal n t m active ≤
      9*(2*(genPrimorial n:ℤ) + m^2 * ((cap2ZeroFiber n t m).card:ℤ)) := by
  let U := board (genPrimorial n) t 2
  have he : U.filter (m ∣ ·) = cap2ZeroFiber n t m := by
    ext x
    simp only [U,board,spanW,cap2ZeroFiber,mem_filter]
    tauto
  have hc : (U.card:ℤ) ≤ 2*(genPrimorial n:ℤ) := by
    have hw : U.card ≤ 2*genPrimorial n := by
      refine (card_filter_le _ _).trans ?_
      rw [spanW,Nat.card_Ico,add_mul,Nat.add_sub_cancel_left]
    exact_mod_cast hw
  refine (sum_le_sum (fun x hx => strand_atom_square hn ht hx active hm)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_filter,he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  simpa only [mul_one,mul_comm ((cap2ZeroFiber n t m).card:ℤ)] using
    (mul_le_mul_of_nonneg_left (add_le_add_left hc ((m:ℤ)^2*((cap2ZeroFiber n t m).card:ℤ)))
      (show (0:ℤ) ≤ 9 by norm_num))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
