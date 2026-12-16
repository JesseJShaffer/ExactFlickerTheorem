import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open DirectRHMabsFiberSawtooth
variable {X d e s H k i j : ℕ}
variable {B m : ℕ}

def phaseBin (X m B i : ℕ) := B*(i*X % m)/m

theorem bin_brackets (hm : 0 < m) (X B i : ℕ) :
    (phaseBin X m B i : ℚ) ≤ B * sawQ m (i*X) ∧
    B * sawQ m (i*X) < phaseBin X m B i + 1 := by
  rw [sawQ,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hm),div_lt_iff₀ (Nat.cast_pos.mpr hm)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (B*(i*X%m)) m
  · rw [mul_comm (_+1)]
    exact_mod_cast Nat.lt_mul_div_succ (B*(i*X%m)) hm

theorem near_shear (hm : 0 < m) (hB : 0 < B) (X : ℕ) :
    ∃ k ∈ Icc 1 B, ∃ j : ℕ, |(j:ℚ) - (k:ℚ)*X / m| < 1/(B:ℚ) := by
  have hl : Set.MapsTo (phaseBin X m B) ↑(range (B+1)) ↑(range B) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hB))
  obtain ⟨v,hv,u,hu,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hl
  suffices ∀ i l : ℕ, i < l → l ≤ B → phaseBin X m B i = phaseBin X m B l →
      ∃ k ∈ Icc 1 B, ∃ j : ℕ, |(j:ℚ) - (k:ℚ)*X / m| < 1/(B:ℚ) by
    rcases lt_or_gt_of_ne hne with h|h
    · exact this v u h (Nat.le_of_lt_succ (mem_range.mp hu)) he
    · exact this u v h (Nat.le_of_lt_succ (mem_range.mp hv)) he.symm
  intro i l hi hl heq
  have hg : i*X/m ≤ l*X/m := Nat.div_le_div_right (Nat.mul_le_mul_right _ hi.le)
  refine ⟨l-i,mem_Icc.mpr ⟨Nat.sub_pos_of_lt hi,(Nat.sub_le _ _).trans hl⟩,
    l*X/m-i*X/m,?_⟩
  rw [Nat.cast_sub hg,Nat.cast_sub hi.le]
  have hei := floor_add_sawQ hm (i*X)
  have hel := floor_add_sawQ hm (l*X)
  rw [Nat.cast_mul] at hei hel
  rw [sub_mul,sub_div,← hei,← hel,abs_lt,← neg_div,div_lt_iff₀ (Nat.cast_pos.mpr hB),
    lt_div_iff₀ (Nat.cast_pos.mpr hB)]
  have h1 := bin_brackets hm X B i
  have h2 := bin_brackets hm X B l
  rw [heq] at h1
  constructor <;> linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
