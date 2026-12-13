module

public import JointReciprocalPrimePlacement

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem triangular_axis_of_order {B q a c : ℚ}
    (hB : B ≤ 199 / 200) (hK : 501 / 500 ≤ B + q)
    (hq : q ≤ 1 / 5) (ha : 1 / 25 ≤ a) (hac : a ≤ c)
    (hM : B + q + a + c ≤ 6069 / 5000) :
    (B ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + B / 4) ∨
    (B + a ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + (B + a) / 4) ∨
    (B + c ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + (B + c) / 4) := by
  by_cases hlarge : B + c ≤ 999 / 1000
  · exact Or.inr (Or.inr ⟨hlarge, by linarith⟩)
  by_cases hsmall : B + a ≤ 999 / 1000
  · exact Or.inr (Or.inl ⟨hsmall, by linarith [lt_of_not_ge hlarge]⟩)
  · refine Or.inl ⟨by linarith, ?_⟩
    by_contra! h
    linarith [lt_of_not_ge hsmall, lt_of_not_ge hlarge]

/-- The full marked product fits the triangular carry with one of three
groupings whenever its exponent is at most 1.2138. -/
theorem vaughan_triangular_axis {B q a c : ℚ}
    (hB : B ≤ 199 / 200) (hK : 501 / 500 ≤ B + q)
    (hq : q ≤ 1 / 5) (ha : 1 / 25 ≤ a) (hc : 1 / 20 ≤ c)
    (hM : B + q + a + c ≤ 6069 / 5000) :
    (B ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + B / 4) ∨
    (B + a ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + (B + a) / 4) ∨
    (B + c ≤ 999 / 1000 ∧ B + q + a + c ≤ 997 / 1000 + (B + c) / 4) := by
  rcases le_total a c with hac | hca
  · exact triangular_axis_of_order hB hK hq ha hac hM
  · rcases triangular_axis_of_order hB hK hq (by linarith : (1 : ℚ) / 25 ≤ c)
        hca (by linarith : B + q + c + a ≤ 6069 / 5000) with h | h | h
    · exact Or.inl ⟨h.1, by linarith [h.2]⟩
    · exact Or.inr (Or.inr ⟨h.1, by linarith [h.2]⟩)
    · exact Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩)

/-- A comparison using the exact long and attached factors of the same modulus. -/
theorem vaughan_triangular_integer_gate {P Q T : ℕ} (hP : 0 < P) (k : ℕ) :
    (P * Q) ^ (4 * k) ≤ T * P ^ k ↔ (P ^ 3 * Q ^ 4) ^ k ≤ T := by
  have hbase : (P * Q) ^ 4 = P * (P ^ 3 * Q ^ 4) := by ring
  rw [pow_mul, hbase, mul_pow, mul_comm T]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.pow_pos hP),
    Nat.mul_le_mul_left _⟩

/-- The missed modulus gives a strict power bound on its actual cofactor. -/
theorem vaughan_retained_cofactor_bound {N M v i j : ℕ}
    (hv : 0 < v) (hj : j ≠ 0) (hM : N ^ i < M ^ j) (hx : M * v < (N + 1) ^ 2) :
    N ^ i * v ^ j < (N + 1) ^ (2 * j) := by
  calc
    _ < M ^ j * v ^ j := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos hv)
    _ = (M * v) ^ j := (mul_pow M v j).symm
    _ < ((N + 1) ^ 2) ^ j := Nat.pow_lt_pow_left hx hj
    _ = _ := (pow_mul _ _ _).symm

/-- A marked prime present to depth one cannot occur in either other factor. -/
theorem vaughan_prime_mark_isolated {K a c v x : ℕ}
    (hx : x = K * a * c * v) (hdepth : ¬ c * c ∣ x) :
    ¬ c ∣ K * a * v := by
  rintro ⟨d, hd⟩
  apply hdepth
  refine ⟨d, ?_⟩
  calc
    x = c * (K * a * v) := by rw [hx]; ring
    _ = (c * c) * d := by rw [hd, mul_assoc]

/-- After taking out a distinct marked prime, all eligible marks on a
squarefree divisor have the sign determined by that divisor. -/
theorem vaughan_product_moebius_sign {a c : ℕ}
    (hc : c.Prime) (hcop : a.Coprime c) :
    ArithmeticFunction.moebius a = -ArithmeticFunction.moebius (a * c) := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hc, mul_neg, mul_one, neg_neg]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
