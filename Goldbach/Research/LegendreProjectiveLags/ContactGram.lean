import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreProjectiveLags.SparseRank
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N t p : ℕ}

/-- An address occurs once, with cardinality equal to its primitive cell count. -/
def markedChart (N t p : ℕ) := (chartRows N t N.sqrt).filter (p ∣ ·)

def sameMark (N t p : ℕ) : ℚ :=
  ∑ x ∈ markedChart N t p, ((fullCells N x).card:ℚ)^2

def lagMark (N t p : ℕ) : ℚ :=
  ∑ v ∈ (markedChart N t p).offDiag,
    ((fullCells N v.1).card:ℚ) * (fullCells N v.2).card

def denseWeight (F : ℚ) (p : ℕ) : ℚ :=
  if (p:ℚ)+1 ≤ 2*F then (p+1)/(2*F) else 0

def lagPrice (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N,
    denseWeight (chartSupply N t N.sqrt) p * lagMark N t p

theorem chart_contact_count (N t : ℕ) (hp : 0<p) :
    chartContact N t N.sqrt p =
      ∑ x ∈ markedChart N t p, ((fullCells N x).card:ℚ) := by
  rw [chartContact,markedChart,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [chart_contact_pulse (mem_filter.mp hx).1 hp]
  split <;> simp

theorem chart_pair_gram (N t : ℕ) (hp : 0<p) :
    chartContact N t N.sqrt p ^ 2 = sameMark N t p + lagMark N t p := by
  let S := markedChart N t p
  let f (v : ℕ × ℕ) := ((fullCells N v.1).card:ℚ) * (fullCells N v.2).card
  have hs : ∑ v ∈ S ×ˢ S, f v = (∑ v ∈ S.diag, f v) + ∑ v ∈ S.offDiag, f v := by
    rw [←sum_union (disjoint_diag_offDiag S),diag_union_offDiag]
  rw [sum_product,sum_diag] at hs
  rw [chart_contact_count N t hp,sq,sum_mul_sum,sameMark,lagMark]
  simpa only [f,S,sq] using hs

theorem chart_same_cap (N t : ℕ) (hp : 0<p) :
    sameMark N t p ≤ 4 * chartContact N t N.sqrt p := by
  rw [sameMark,chart_contact_count N t hp,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast screened_cell_bound (mem_filter.mp (mem_filter.mp hx).1).1)
    (Nat.cast_nonneg _)

theorem lag_nonneg (N t p : ℕ) : 0 ≤ lagMark N t p :=
  sum_nonneg fun _ _ => by positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
