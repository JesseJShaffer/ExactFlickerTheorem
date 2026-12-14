module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PrimitiveNormRails

@[expose] public section

local instance threePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem negOneBad {p : ℕ} [Fact (Nat.Prime p)] (h : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).2
  simpa only [Int.cast_neg, Int.cast_one] using
    (fun hx : IsSquare (-1 : ZMod p) => (ZMod.exists_sq_eq_neg_one_iff.mp hx) h)

private theorem negOneGood {p : ℕ} [Fact (Nat.Prime p)] (h : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  apply (legendreSym.eq_one_iff p (a := -1) (by simp)).2
  simp only [Int.cast_neg, Int.cast_one]
  apply ZMod.exists_sq_eq_neg_one_iff.mpr
  rw [h] <;> norm_num

private theorem reduceThree (p : ℕ) :
    legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
  rw [legendreSym.mod 3 (p : ℤ)] <;> rfl

private theorem twoAtThree : legendreSym 3 2 = -1 := by
  have e := legendreSym.mod 3 (-1)
  have h : (-1 : ℤ) % (3 : ℕ) = 2 := rfl
  rw [h] at e
  exact e.symm.trans (negOneBad (p := 3) rfl)

private theorem rail4 (p : ℕ) : p % 4 = (p % 12) % 4 :=
  (Nat.mod_mod_of_dvd p (show 4 ∣ 12 from ⟨3, rfl⟩)).symm

private theorem rail3 (p : ℕ) : p % 3 = (p % 12) % 3 :=
  (Nat.mod_mod_of_dvd p (show 3 ∣ 12 from ⟨4, rfl⟩)).symm

private theorem residue5 {p : ℕ} [Fact (Nat.Prime p)] (h : p % 12 = 5) :
    legendreSym p 3 = -1 ∧ legendreSym p (-3) = -1 := by
  have h4 : p % 4 = 1 := by rw [rail4 p, h]
  have h3 : p % 3 = 2 := by rw [rail3 p, h]
  have hr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hs : legendreSym p 3 = -1 := by
    calc
      _ = legendreSym 3 (p : ℤ) := hr.symm
      _ = _ := by rw [reduceThree p, h3] <;> exact twoAtThree
  refine ⟨hs, ?_⟩
  calc
    _ = legendreSym p (-1) * legendreSym p 3 := legendreSym.mul p (-1) 3
    _ = _ := by rw [negOneGood h4, hs] <;> rfl

private theorem residue7 {p : ℕ} [Fact (Nat.Prime p)] (h : p % 12 = 7) :
    legendreSym p 3 = -1 := by
  have h4 : p % 4 = 3 := by rw [rail4 p, h]
  have h3 : p % 3 = 1 := by rw [rail3 p, h]
  calc
    _ = -legendreSym 3 (p : ℤ) :=
      legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) rfl h4
    _ = _ := by rw [reduceThree p, h3] <;> simp

private theorem residue11 {p : ℕ} [Fact (Nat.Prime p)] (h : p % 12 = 11) :
    legendreSym p (-3) = -1 := by
  have h4 : p % 4 = 3 := by rw [rail4 p, h]
  have h3 : p % 3 = 2 := by rw [rail3 p, h]
  have he := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) rfl h4
  have hs : legendreSym p 3 = 1 := by
    calc
      _ = -legendreSym 3 (p : ℤ) := he
      _ = _ := by rw [reduceThree p, h3]; change -legendreSym 3 2 = 1; rw [twoAtThree] <;> rfl
  calc
    _ = legendreSym p (-1) * legendreSym p 3 := legendreSym.mul p (-1) 3
    _ = _ := by rw [negOneBad h4, hs] <;> rfl

/-- Local primitivity follows whenever the two coordinates are coprime. -/
theorem primitive_norm {p : ℕ} [Fact (Nat.Prime p)] {a k D : ℤ}
    (h : legendreSym p D = -1) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2 - D*k^2 :=
  fun hit => prim (legendreSym.prime_dvd_of_eq_neg_one h hit)

theorem gaussian {p : ℕ} [Fact (Nat.Prime p)] {a k : ℤ}
    (rail : p % 12 = 7 ∨ p % 12 = 11) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2 + k^2 := by
  have h4 : p % 4 = 3 := by rcases rail with h | h <;> rw [rail4 p, h]
  simpa using primitive_norm (a := a) (k := k) (negOneBad h4) prim

theorem eisenstein {p : ℕ} [Fact (Nat.Prime p)] {a k : ℤ}
    (rail : p % 12 = 5 ∨ p % 12 = 11) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2 + 3*k^2 := by
  have hs : legendreSym p (-3) = -1 := rail.elim (fun h => (residue5 h).2) residue11
  simpa using primitive_norm (a := a) (k := k) hs prim

theorem real_norm {p : ℕ} [Fact (Nat.Prime p)] {a k : ℤ}
    (rail : p % 12 = 5 ∨ p % 12 = 7) (prim : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ k)) :
    ¬ (p : ℤ) ∣ a^2 - 3*k^2 :=
  primitive_norm (rail.elim (fun h => (residue5 h).1) residue7) prim

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PrimitiveNormRails
