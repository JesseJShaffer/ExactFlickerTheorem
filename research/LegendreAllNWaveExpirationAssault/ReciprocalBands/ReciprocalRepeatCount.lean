import ReciprocalSquareColumns
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

def repeatedRows (N r : ℕ) :=
  (shellSet N).filter (fun x => isZRough r x ∧ ¬Squarefree x)

variable {N r : ℕ}

/-- Split by the size of the repeated source. The large side is counted
    by its complementary cofactor and has no dependence on the depth. -/
theorem repeat_count (hr : 2 ≤ r) (hw : r^3 ≤ N) :
    r*(repeatedRows N r).card ≤ 5*N := by
  let S (p : ℕ) := (shellSet N).filter (fun x => p*p ∣ x)
  let M := N/r
  let A := (Ioc r M).biUnion S
  let B := (Icc 1 (2*r^2)).biUnion (squareBaseCells N)
  have hp : 0 < r := Nat.zero_lt_of_lt hr
  have hn : 2 ≤ N := (le_trans (by norm_num : 2 ≤ 2^3) ((Nat.pow_le_pow_left hr 3).trans hw))
  have hh : r ≤ M := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [←sq]; exact (Nat.pow_le_pow_right hp (by norm_num : 2 ≤ 3)).trans hw)
  have he : repeatedRows N r ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hx,hc,hs⟩ := mem_filter.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,ht,hd⟩ := hs
    by_cases h : p ≤ M
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_Ioc.mpr
        ⟨above_bank_iff.mp hc p ht ((dvd_mul_right p p).trans hd),h⟩,mem_filter.mpr ⟨hx,hd⟩⟩)
    exact mem_union_right _ (square_large_placed hn hp hx (lt_of_not_ge h) hd)
  have hB : B.card ≤ 2*r^2 := by
    refine (card_biUnion_le).trans ((sum_le_sum (g := fun _ => 1)
      (fun a ha => square_cofactor_injection (mem_Icc.mp ha).1 N)).trans ?_)
    simp
  have hA : A.card ≤ 2*N/r + M := by
    apply (card_biUnion_le).trans
    have hc := square_cut_mass hp hh N
    unfold S
    linarith only [hc,Nat.sub_le M r,Nat.zero_le (2*N/M)]
  have hA' : r*A.card ≤ 3*N := by
    have ht := Nat.mul_le_mul_left r hA
    rw [mul_add] at ht
    unfold M at ht
    linarith only [ht,Nat.mul_div_le N r,Nat.mul_div_le (2*N) r]
  have hB' : r*B.card ≤ 2*N := by
    linarith only [Nat.mul_le_mul_left r hB,hw]
  have hi := Nat.mul_le_mul_left r ((card_le_card he).trans (card_union_le A B))
  rw [mul_add] at hi
  linarith only [hi,hA',hB']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
