import ChartContacts
import SparseContacts
import SparseRank
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N p P t : ℕ}

/-- Min of the raw price and the price per predicted contact.
For an absent chart the raw price is zero. -/
def projectiveWeight (F : ℚ) (p : ℕ) : ℚ :=
  if (p:ℚ)+1 ≤ 2*F then (p+1)/(2*F) else 1

def projectiveToll (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N,
    projectiveWeight (chartSupply N t N.sqrt) p * chartContact N t N.sqrt p

theorem chart_mass_nn (N t s : ℕ) : 0 ≤ chartSupply N t s :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem projective_weight_unit (F : ℚ) (p : ℕ) :
    0 ≤ projectiveWeight F p ∧ projectiveWeight F p ≤ 1 := by
  rw [projectiveWeight]
  split
  · rename_i h
    have h0 : 0 < 2*F := lt_of_lt_of_le (by positivity) h
    exact ⟨div_nonneg (by positivity) h0.le,(div_le_one h0).mpr h⟩
  norm_num

theorem chart_zero_contacts (hf : chartSupply N t N.sqrt=0)
    (hp : p ∈ gapPrimes N.sqrt N) : chartContact N t N.sqrt p=0 := by
  have h := (single_le_sum (s:=gapPrimes N.sqrt N)
    (f:=chartContact N t N.sqrt) (fun _ _ => contact_nonneg ..) hp).trans (chart_rank_total N t)
  rw [hf,mul_zero] at h
  exact le_antisymm h (contact_nonneg ..)

theorem projective_small (N t P : ℕ) :
    ∑ p ∈ gapPrimes N.sqrt N with p ≤ P,
      projectiveWeight (chartSupply N t N.sqrt) p * chartContact N t N.sqrt p ≤
      (3:ℚ)/2*(P+1) := by
  let F := chartSupply N t N.sqrt
  let L := (gapPrimes N.sqrt N).filter (· ≤ P)
  rcases (chart_mass_nn N t N.sqrt).eq_or_lt with h|h
  · rw [sum_eq_zero (fun _ hp => by
      rw [chart_zero_contacts h.symm (mem_filter.mp hp).1,mul_zero])]
    positivity
  have hf : 0 < 2*F := mul_pos (by norm_num) h
  have hw : 0 ≤ ((P:ℚ)+1)/(2*F) := by positivity
  calc
    _ ≤ ∑ p ∈ L, (((P:ℚ)+1)/(2*F))*chartContact N t N.sqrt p := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (contact_nonneg ..)
      have h1 : (p:ℚ)+1 ≤ (P:ℚ)+1 := by exact_mod_cast Nat.add_le_add_right (mem_filter.mp hp).2 1
      change projectiveWeight F p ≤ _
      rw [projectiveWeight]
      split
      · exact div_le_div_of_nonneg_right h1 hf.le
      exact (one_le_div hf).mpr ((le_of_not_ge ‹_›).trans h1)
    _ ≤ (((P:ℚ)+1)/(2*F))*(3*F) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => contact_nonneg ..)).trans (chart_rank_total N t)) hw
    _ = _ := by have hF : 0 < F := h; field_simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
