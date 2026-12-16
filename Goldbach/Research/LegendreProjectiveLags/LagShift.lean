import Goldbach.Research.LegendreProjectiveLags.LagIndex
import Goldbach.Research.LegendreProjectiveLags.ContactGram
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

def lagStarts (N t p k : ℕ) :=
  (markedChart N t p).filter fun x => x + lagStep t p k ∈ markedChart N t p

def shiftMark (N t p k : ℕ) : ℚ :=
  ∑ x ∈ lagStarts N t p k,
    ((fullCells N x).card:ℚ)*(fullCells N (x+lagStep t p k)).card

def lagForward (N t p : ℕ) := (markedChart N t p).offDiag.filter fun v => v.1 < v.2

theorem lag_turn (N t p : ℕ) :
    lagMark N t p = 2 * ∑ v ∈ lagForward N t p,
      ((fullCells N v.1).card:ℚ)*(fullCells N v.2).card := by
  rw [two_mul,lagMark,←sum_filter_add_sum_filter_not _ (fun v => v.1 < v.2)]
  apply congrArg (_ + ·)
  refine sum_bij' (fun v _ => v.swap) (fun v _ => v.swap) ?_ ?_
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) (fun _ _ => mul_comm ..)
  · rintro ⟨x,y⟩ h
    obtain ⟨hv,hg⟩ := mem_filter.mp h
    obtain ⟨ha,hb,he⟩ := mem_offDiag.mp hv
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,he.symm⟩,lt_of_le_of_ne (le_of_not_gt hg) he.symm⟩
  rintro ⟨x,y⟩ h
  obtain ⟨hv,hg⟩ := mem_filter.mp h
  obtain ⟨ha,hb,he⟩ := mem_offDiag.mp hv
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,he.symm⟩,hg.not_gt⟩

/-- Transpose the shared prime into a strictly positive shift. The
weight at either endpoint is its own full primitive multiplicity. -/
theorem lag_shift_exact (hp : p ∈ gapPrimes N.sqrt N) (t : ℕ) :
    lagMark N t p = 2 * ∑ k ∈ lagTimes N, shiftMark N t p k := by
  rw [lag_turn]
  apply congrArg ((2:ℚ)*·)
  simp only [shiftMark,lagStarts,sum_filter]
  rw [←sum_product']
  simp only [←sum_filter]
  refine sum_bij' (fun v _ => ((v.2-v.1)/(p*chartPeriod t),v.1))
    (fun u _ => (u.2,u.2+lagStep t p u.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hv,hg⟩ := mem_filter.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hv
    obtain ⟨hk,hy,_⟩ := lag_index hp ha hb hg
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hk,ha⟩,hy ▸ hb⟩
  · rintro ⟨k,x⟩ h
    obtain ⟨hv,hg⟩ := mem_filter.mp h
    obtain ⟨hk,ha⟩ := mem_product.mp hv
    have hh : x < x+lagStep t p k := Nat.lt_add_of_pos_right
      (Nat.mul_pos (Nat.mul_pos (mem_filter.mp hp).2.pos
        (lt_of_lt_of_le (by norm_num : 0<4) (period_four t))) (mem_Ioc.mp hk).1)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hg,hh.ne⟩,hh⟩
  · intro v h
    obtain ⟨hv,hg⟩ := mem_filter.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hv
    exact Prod.ext rfl (lag_index hp ha hb hg).2.1.symm
  · intro u _
    exact Prod.ext (lag_start_unique (mem_filter.mp hp).2.pos ..) rfl
  intro v h
  obtain ⟨hv,hg⟩ := mem_filter.mp h
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hv
  have he := (lag_index hp ha hb hg).2.1
  exact congrArg (fun y => ((fullCells N v.1).card:ℚ)*(fullCells N y).card) he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
