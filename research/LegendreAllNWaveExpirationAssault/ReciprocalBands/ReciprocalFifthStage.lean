import ReciprocalLocalMark
import RankRulerSchedule
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
import ExactSpecies.RSC_canonicalDefinitions
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules
open ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower

def fifthCut (N : ℕ) := irootExec N 5

def fewShortRows (N r : ℕ) := (shellSet N).filter
  (fun x => isZRough r x ∧ Squarefree x ∧ (localMark (fifthCut N) x).card < 4)

def middleRanks (N r : ℕ) := (shellSet N).filter
  (fun x => isZRough r x ∧ Squarefree x ∧ 4 ≤ (localMark (fifthCut N) x).card ∧
    x.primeFactors.card < 30)

variable {N x r : ℕ}

theorem fifth_stage (hl : 568000 ≤ Nat.log 2 N) :
    rankRuler N ≤ fifthCut N ∧ (fifthCut N)^5 ≤ N ∧ N < (fifthCut N+1)^5 := by
  refine ⟨(le_irootExec_iff (by norm_num : 1 ≤ 5)).mpr ?_,
    irootExec_spec (X:=N) (by norm_num : 1 ≤ 5)⟩
  have hn : N ≠ 0 := (Nat.zero_lt_of_lt ((rank_ruler_under hl).1.trans
    (rank_ruler_under hl).2)).ne'
  rw [rankRuler,←pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num) (show bankExponent N * 5 ≤ Nat.log 2 N by
    linarith only [(bank_scale hl).1,Nat.zero_le (bankExponent N)])).trans
    (Nat.pow_log_le_self 2 hn)

theorem few_short_split (N r : ℕ) :
    (fewShortRows N r).card = ∑ j ∈ range 4, (shortMarkedRows N r (fifthCut N) j).card := by
  let D := fifthCut N
  have hf (x : ℕ) (hx : x ∈ fewShortRows N r) :
      (localMark D x).card ∈ range 4 := mem_range.mpr (mem_filter.mp hx).2.2.2
  have he (j : ℕ) (hj : j ∈ range 4) :
      (fewShortRows N r).filter (fun x => (localMark D x).card = j) =
      shortMarkedRows N r D j := by
    ext x
    simp only [fewShortRows,shortMarkedRows,mem_filter,D]
    exact ⟨fun ⟨⟨a,b,c,_⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ =>
      ⟨⟨a,b,c,d.trans_lt (mem_range.mp hj)⟩,d⟩⟩
  have h := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  exact h.symm.trans (sum_congr rfl fun j hj => congrArg card (he j hj))

/-- Four short sources cannot by themselves reach the square shell. -/
theorem middle_rank_read (hx : x ∈ middleRanks N r) :
    IsPurePk x.primeFactors.card x ∧ x.primeFactors.card ∈ Icc 5 29 := by
  obtain ⟨hw,_,hs,h4,h30⟩ := mem_filter.mp hx
  have hl := (mem_Ioc.mp hw).1
  have h1 := Nat.one_le_of_lt hl
  have hg : 5 ≤ x.primeFactors.card := by
    by_contra! hh
    have he : localMark (fifthCut N) x = x.primeFactors := eq_of_subset_of_card_le
      (filter_subset _ _) ((Nat.le_of_lt_succ hh).trans h4)
    have hd := prod_le_pow_card x.primeFactors id (fifthCut N)
      (fun p hp => (mem_filter.mp (show p ∈ localMark (fifthCut N) x by rwa [he])).2)
    change (∏ p ∈ x.primeFactors, p) ≤ _ at hd
    rw [Nat.prod_primeFactors_of_squarefree hs] at hd
    have hn : 1 ≤ N := by
      by_contra! h0
      have : N = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
      subst N
      simp [shellSet] at hw
    have ht : 0 < fifthCut N := (le_irootExec_iff (by norm_num : 1 ≤ 5)).mpr
      (by simpa using hn)
    have h5 : (fifthCut N)^5 ≤ N := (irootExec_spec (X:=N) (by norm_num : 1 ≤ 5)).1
    exact hl.not_ge (hd.trans ((Nat.pow_le_pow_right ht hh.le).trans
      (h5.trans (Nat.le_mul_of_pos_right N hn))))
  exact ⟨(isPurePk_iff_squarefree_and_card h1).mpr ⟨hs,rfl⟩,
    mem_Icc.mpr ⟨hg,Nat.le_of_lt_succ h30⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
