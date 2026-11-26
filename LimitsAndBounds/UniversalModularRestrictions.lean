module

public import LimitsAndBounds.CompositeKnowledgeRules
public import Topologies.ModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.UniversalModularRestrictions

@[expose] public section

/-- Residue `r` modulo `W` is universally Square-Immune if no `T : ℕ` satisfies `(T * T) % W = r % W`. -/
def IsSquareImmuneResidue (W r : ℕ) : Prop :=
  ∀ T : ℕ, (T * T) % W ≠ r % W

private theorem sq_mod_eq_rem_sq_mod (W T : ℕ) :
    (T * T) % W = ((T % W) * (T % W)) % W := by
  rw [Nat.mul_mod]

theorem mod6_five_isSquareImmune : IsSquareImmuneResidue 6 5 := by
  intro T
  rw [sq_mod_eq_rem_sq_mod 6 T]
  set u := T % 6
  have hu : u < 6 := Nat.mod_lt T (by norm_num)
  interval_cases u <;> norm_num

theorem mod12_five_seven_eleven_areSquareImmune :
    IsSquareImmuneResidue 12 5 ∧ IsSquareImmuneResidue 12 7 ∧ IsSquareImmuneResidue 12 11 := by
  have hcheck : ∀ r : ℕ, r % 12 = 5 ∨ r % 12 = 7 ∨ r % 12 = 11 → IsSquareImmuneResidue 12 r := by
    intro r hr T
    rw [sq_mod_eq_rem_sq_mod 12 T]
    set u := T % 12
    have hu : u < 12 := Nat.mod_lt T (by norm_num)
    rcases hr with hr5 | hr7 | hr11
    · rw [hr5]; interval_cases u <;> norm_num
    · rw [hr7]; interval_cases u <;> norm_num
    · rw [hr11]; interval_cases u <;> norm_num
  exact ⟨hcheck 5 (Or.inl rfl), hcheck 7 (Or.inr (Or.inl rfl)), hcheck 11 (Or.inr (Or.inr rfl))⟩

theorem odd_sq_mod8_eq_one {T : ℕ} (hOdd : T % 2 = 1) : (T * T) % 8 = 1 := by
  rw [sq_mod_eq_rem_sq_mod 8 T]
  set u := T % 8
  have hu : u < 8 := Nat.mod_lt T (by norm_num)
  have hu_odd : u % 2 = 1 := by
    have hd : T % 2 = (T % 8) % 2 := (Nat.mod_mod_of_dvd T ⟨4, rfl⟩).symm
    rw [← hd]; exact hOdd
  interval_cases u <;> first | rfl | exact False.elim (by norm_num at hu_odd)

end

end ExactFlickerTheorem.LimitsAndBounds.UniversalModularRestrictions
