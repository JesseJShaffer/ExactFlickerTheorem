import ReciprocalRootWindows

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

variable {N y m b d j : ℕ}

/-- The column itself determines how much square room the quotient retains. -/
def columnDepth (N m : ℕ) := (N/m).sqrt

theorem root_room (hy : y^(2*d+1) ≤ N*N) (h1 : 1 ≤ y) (hj : j ≤ d)
    (hm : m ∈ rootColumns b y j) :
    m ≤ N ∧ columnDepth N m ^ 2 * m ≤ N ∧
    y < (columnDepth N m + 1)^4 ∧ N < (columnDepth N m + 1)^(4*j+2) := by
  obtain ⟨hmp,hms⟩ := column_size hm
  have hi : m^2*y ≤ N^2 := calc
    _ ≤ (y^j)^2*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hms _)
    _ = y^(2*j+1) := by rw [←pow_mul,mul_comm j,pow_succ]
    _ ≤ y^(2*d+1) := Nat.pow_le_pow_right h1 (by linarith)
    _ ≤ _ := by rw [sq]; exact hy
  have hs : m ≤ N := by
    by_contra! he
    exact (Nat.pow_lt_pow_left he (by norm_num : (2:ℕ) ≠ 0)).not_ge
      ((Nat.le_mul_of_pos_right _ h1).trans hi)
  let D := columnDepth N m
  have hn : N < m*(D+1)^2 := by
    rw [sq,mul_comm m,← Nat.div_lt_iff_lt_mul hmp]
    exact Nat.lt_succ_sqrt _
  have ht := Nat.pow_lt_pow_left hn (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_pow,←pow_mul] at ht
  have hh : y < (D+1)^4 :=
    (Nat.mul_lt_mul_left (pow_pos hmp 2)).mp (hi.trans_lt ht)
  refine ⟨hs,?_,hh,?_⟩
  · rw [sq,← Nat.le_div_iff_mul_le hmp]
    exact Nat.sqrt_le _
  calc
    _ < m*(D+1)^2 := hn
    _ ≤ ((D+1)^4)^j*(D+1)^2 :=
      Nat.mul_le_mul_right _ (hms.trans (Nat.pow_le_pow_left hh.le _))
    _ = _ := by rw [←pow_mul,←pow_add]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
