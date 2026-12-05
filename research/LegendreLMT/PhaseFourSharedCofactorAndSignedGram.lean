module

public import PhaseFourKorialEliminatorAndSavingsBank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- Each cofactor has one status shared by every owner, both shells, and
each signed coordinate. Rearrangement happens before that status is read. -/
theorem shared_cofactor_aggregate {α β : Type*}
    (A : Finset α) (B : Finset β) (status : β → ℚ)
    (hit : α → β → ℚ) :
    (∑ a ∈ A, ∑ b ∈ B, status b * hit a b) =
      ∑ b ∈ B, status b * (∑ a ∈ A, hit a b) := by
  rw [Finset.sum_comm]
  congr 1
  ext b
  rw [Finset.mul_sum]

/-- A fixed head displacement is retained while all owner occurrences
of one cofactor are grouped before its shared status is applied. -/
theorem shared_cofactor_affine_aggregate {α β : Type*}
    (A : Finset α) (B : Finset β) (D₀ : ℚ)
    (status : β → ℚ) (hit : α → β → ℚ) :
    D₀ + (∑ a ∈ A, ∑ b ∈ B, status b * hit a b) =
      D₀ + ∑ b ∈ B, status b * (∑ a ∈ A, hit a b) := by
  rw [shared_cofactor_aggregate]

/-- A shared decision tightens the lower endpoint relative to treating
the two signed channels as separately selectable. -/
theorem shared_lower_tighter (p t lam : ℚ) (hlam : 0 ≤ lam) :
    min 0 p + lam * min 0 t ≤ min 0 (p + lam*t) := by
  apply le_min
  · have hp := min_le_left 0 p
    have ht := min_le_left 0 t
    nlinarith [mul_nonneg hlam (neg_nonneg.mpr ht)]
  · have hp := min_le_right 0 p
    have ht := min_le_right 0 t
    nlinarith [mul_nonneg hlam (sub_nonneg.mpr ht)]

/-- The same shared decision tightens the upper endpoint. -/
theorem shared_upper_tighter (p t lam : ℚ) (hlam : 0 ≤ lam) :
    max 0 (p + lam*t) ≤ max 0 p + lam * max 0 t := by
  apply max_le
  · have hp := le_max_left 0 p
    have ht := le_max_left 0 t
    nlinarith [mul_nonneg hlam ht]
  · have hp := le_max_right 0 p
    have ht := le_max_right 0 t
    nlinarith [mul_nonneg hlam (sub_nonneg.mpr ht)]

theorem shared_status_interval (p t lam status : ℚ)
    (hlam : 0 ≤ lam) (hs0 : 0 ≤ status) (hs1 : status ≤ 1) :
    min 0 p + lam*min 0 t ≤ status*(p+lam*t) ∧
      status*(p+lam*t) ≤ max 0 p + lam*max 0 t := by
  have hlo := shared_lower_tighter p t lam hlam
  have hhi := shared_upper_tighter p t lam hlam
  have midlo : min 0 (p+lam*t) ≤ status*(p+lam*t) := by
    by_cases h : 0 ≤ p+lam*t
    · simp [min_eq_left h]; exact mul_nonneg hs0 h
    · have hx : p+lam*t ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right hx]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (neg_nonneg.mpr hx)]
  have midhi : status*(p+lam*t) ≤ max 0 (p+lam*t) := by
    by_cases h : 0 ≤ p+lam*t
    · simp [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) h]
    · have hx : p+lam*t ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_left hx]
      nlinarith [mul_nonneg hs0 (neg_nonneg.mpr hx)]
  exact ⟨hlo.trans midlo, midhi.trans hhi⟩

/-- The same cofactor indicator gives joint containment after summing all
owner and shell occurrences. -/
theorem shared_cofactor_joint_containment {β : Type*}
    (B : Finset β) (p t status : β → ℚ) (lam f : ℚ)
    (hlam : 0 ≤ lam) (hs : ∀ b ∈ B, 0 ≤ status b ∧ status b ≤ 1) :
    f + ∑ b ∈ B, (min 0 (p b) + lam*min 0 (t b)) ≤
    f + ∑ b ∈ B, status b*(p b+lam*t b) ∧
    f + ∑ b ∈ B, status b*(p b+lam*t b) ≤
    f + ∑ b ∈ B, (max 0 (p b) + lam*max 0 (t b)) := by
  have hlo : (∑ b ∈ B, (min 0 (p b) + lam*min 0 (t b))) ≤
      ∑ b ∈ B, status b*(p b+lam*t b) := by
    apply Finset.sum_le_sum
    intro b hb
    exact (shared_status_interval (p b) (t b) lam (status b) hlam
      (hs b hb).1 (hs b hb).2).1
  have hhi : (∑ b ∈ B, status b*(p b+lam*t b)) ≤
      ∑ b ∈ B, (max 0 (p b) + lam*max 0 (t b)) := by
    apply Finset.sum_le_sum
    intro b hb
    exact (shared_status_interval (p b) (t b) lam (status b) hlam
      (hs b hb).1 (hs b hb).2).2
  exact ⟨by linarith, by linarith⟩

/-- The full five-term comparison keeps the joint cofactor status before
choosing interval endpoints. -/
theorem shared_cofactor_five_way {β : Type*}
    (B : Finset β) (p t status : β → ℚ) (lam : ℚ)
    (hlam : 0 ≤ lam) (hs : ∀ b ∈ B, 0 ≤ status b ∧ status b ≤ 1) :
    (∑ b ∈ B, (min 0 (p b) + lam*min 0 (t b))) ≤
    (∑ b ∈ B, min 0 (p b+lam*t b)) ∧
    (∑ b ∈ B, min 0 (p b+lam*t b)) ≤
    (∑ b ∈ B, status b*(p b+lam*t b)) ∧
    (∑ b ∈ B, status b*(p b+lam*t b)) ≤
    (∑ b ∈ B, max 0 (p b+lam*t b)) ∧
    (∑ b ∈ B, max 0 (p b+lam*t b)) ≤
    (∑ b ∈ B, (max 0 (p b) + lam*max 0 (t b))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Finset.sum_le_sum <;>
    intro b hb
  · exact shared_lower_tighter (p b) (t b) lam hlam
  · by_cases h : 0 ≤ p b+lam*t b
    · simp [min_eq_left h]
      exact mul_nonneg (hs b hb).1 h
    · have hx : p b+lam*t b ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right hx]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hs b hb).2)
        (neg_nonneg.mpr hx)]
  · by_cases h : 0 ≤ p b+lam*t b
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hs b hb).2) h]
    · have hx : p b+lam*t b ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_left hx]
      nlinarith [mul_nonneg (hs b hb).1 (neg_nonneg.mpr hx)]
  · exact shared_upper_tighter (p b) (t b) lam hlam
/-- The positive-drift period-six family, with its actual divisor prices. -/
def familyB1 (_lam : ℚ) : ℚ := 1
def familyB2 (_lam : ℚ) : ℚ := -2
def familyB3 (lam : ℚ) : ℚ := -3*lam/(1+lam)
def familyB6 (lam : ℚ) : ℚ := 6*lam/(1+lam)
theorem family_zero_mean (lam : ℚ) (hlam : 0 ≤ lam) :
    familyB1 lam + familyB2 lam / 2 +
      familyB3 lam / 3 + familyB6 lam / 6 = 0 := by
  have hn : 1+lam ≠ 0 := by linarith
  unfold familyB1 familyB2 familyB3 familyB6
  field_simp
  ring
def familyA2 (j : ℕ) : ℚ := 1 - 2*(if 2 ∣ j then 1 else 0)
def familyC6 (j : ℕ) : ℚ :=
  1 - 2*(if 2 ∣ j then 1 else 0) -
    3*(if 3 ∣ j then 1 else 0) +
    6*(if 6 ∣ j then 1 else 0)
def familyPhase (lam : ℚ) (j : ℕ) : ℚ :=
  (familyA2 j + lam*familyC6 j)/(1+lam)
theorem family_phase_residue (lam : ℚ) (hlam : 0 ≤ lam) :
    familyPhase lam 0 = (-1+2*lam)/(1+lam) ∧
    familyPhase lam 1 = 1 ∧
    familyPhase lam 2 = -1 ∧
    familyPhase lam 3 = (1-2*lam)/(1+lam) ∧
    familyPhase lam 4 = -1 ∧
    familyPhase lam 5 = 1 := by
  have hn : 1+lam ≠ 0 := by linarith
  norm_num [familyPhase, familyA2, familyC6]
  repeat' constructor
  all_goals field_simp [hn]
  all_goals ring
  all_goals simp [hn]
theorem family_slack_identity (lam N S₂ B₆ : ℚ) (hlam : 0 ≤ lam) :
    (1+lam) * (2/(1+lam)*N - (S₂-lam*B₆)/(1+lam)) =
      (2*N-S₂)+lam*B₆ := by
  have hn : 1+lam ≠ 0 := by linarith
  field_simp
  ring
theorem family_lambda_37_66 :
    familyB1 (37/66) = 1 ∧ familyB2 (37/66) = -2 ∧
      familyB3 (37/66) = -111/103 ∧
      familyB6 (37/66) = 222/103 := by
  norm_num [familyB1, familyB2, familyB3, familyB6]
/-- The two odd chiral rails and the even zero rail in one integer character. -/
def chiralFour (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
theorem chiralFour_mul (a b : ℕ) :
    chiralFour (a*b) = chiralFour a * chiralFour b := by
  have ha := Nat.mod_lt a (by norm_num : 0 < 4)
  have hb := Nat.mod_lt b (by norm_num : 0 < 4)
  interval_cases hA : a % 4 <;> interval_cases hB : b % 4 <;>
    simp [chiralFour, Nat.mul_mod, hA, hB]
theorem chiralFour_three_factors (j a b : ℕ) :
    chiralFour (j*a*b) =
      chiralFour j * chiralFour a * chiralFour b := by
  rw [chiralFour_mul, chiralFour_mul]
/-- The even-rail reduction requires odd cofactors. -/
theorem even_rail_of_odd_cofactors (j a b : ℕ)
    (ha : a % 2 = 1) (hb : b % 2 = 1) :
    ((j*a*b) % 4 = 0 ∨ (j*a*b) % 4 = 2) ↔
      (j % 4 = 0 ∨ j % 4 = 2) := by
  have mod4_even (n : ℕ) : (n % 4 = 0 ∨ n % 4 = 2) ↔ n % 2 = 0 := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hmod : (n % 4) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 4)
    interval_cases h : n % 4 <;> simp at hmod ⊢ <;> exact hmod.symm
  have parity : (j*a*b) % 2 = 0 ↔ j % 2 = 0 := by
    simp [Nat.mul_mod, ha, hb]
  exact (mod4_even _).trans (parity.trans (mod4_even _).symm)

/-- Rational Schur receiver in residual coordinates. The two residual
identities are what the finite Gram equation must supply. -/
theorem signed_gram_survivor_upper {α : Type*}
    (A : Finset α) (live residual : α → ℚ) (price : ℚ)
    (hlive : ∀ i ∈ A, live i = 0 ∨ live i = 1)
    (horth : ∑ i ∈ A, live i * residual i = ∑ i ∈ A, live i)
    (hmass : ∑ i ∈ A, residual i ^ 2 = price) :
    ∑ i ∈ A, live i ≤ price := by
  let S : ℚ := ∑ i ∈ A, live i
  have hs0 : 0 ≤ S := by
    unfold S
    apply Finset.sum_nonneg
    intro i hi
    rcases hlive i hi with h | h <;> simp [h]
  have hsquare : ∑ i ∈ A, live i ^ 2 = S := by
    unfold S
    apply Finset.sum_congr rfl
    intro i hi
    rcases hlive i hi with h | h <;> simp [h]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq A live residual
  rw [horth, hsquare, hmass] at cs
  change S^2 ≤ S*price at cs
  change S ≤ price
  by_cases hz : S = 0
  · rw [hz]
    have hp : 0 ≤ price := by
      rw [← hmass]
      exact Finset.sum_nonneg (fun i hi => sq_nonneg _)
    exact hp
  · have hp : 0 < S := lt_of_le_of_ne hs0 (Ne.symm hz)
    have : S ≤ price := by nlinarith
    exact this

/-- A finite Gram normal equation supplies the residual square mass. The
features are arbitrary rational rows on the same physical carrier. -/
theorem finite_gram_residual_mass {α β : Type*}
    (A : Finset α) (B : Finset β) (F : β → α → ℚ) (w : β → ℚ)
    (normal : ∀ j ∈ B,
      ∑ i ∈ A, F j i * (∑ k ∈ B, w k * F k i) =
        ∑ i ∈ A, F j i) :
    (∑ i ∈ A, (1 - ∑ j ∈ B, w j * F j i)^2) =
      (A.card : ℚ) -
        ∑ j ∈ B, w j * (∑ i ∈ A, F j i) := by
  let T : α → ℚ := fun i => ∑ j ∈ B, w j * F j i
  have hT : (∑ i ∈ A, T i) =
      ∑ j ∈ B, w j * (∑ i ∈ A, F j i) := by
    dsimp [T]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
  have hT2 : (∑ i ∈ A, (T i)^2) =
      ∑ j ∈ B, w j * (∑ i ∈ A, F j i) := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B, w j * F j i * T i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_mul]
        dsimp [T]
        ring
      _ = ∑ j ∈ B, w j * (∑ i ∈ A, F j i * T i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [normal j hj]
  calc
    _ = ∑ i ∈ A, (1 - 2*T i + (T i)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [T]
      ring
    _ = (A.card : ℚ) - 2*(∑ i ∈ A, T i) +
        (∑ i ∈ A, (T i)^2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const]
      ring
    _ = _ := by rw [hT, hT2]; ring

/-- The normal equation and feature orthogonality give the Schur upper
bound directly from a finite Gram matrix of (1,F). -/
theorem finite_gram_schur_survivor_upper {α β : Type*}
    (A : Finset α) (B : Finset β) (F : β → α → ℚ)
    (w : β → ℚ) (live : α → ℚ)
    (hlive : ∀ i ∈ A, live i = 0 ∨ live i = 1)
    (horth : ∀ j ∈ B, ∑ i ∈ A, live i * F j i = 0)
    (normal : ∀ j ∈ B,
      ∑ i ∈ A, F j i * (∑ k ∈ B, w k * F k i) =
        ∑ i ∈ A, F j i) :
    ∑ i ∈ A, live i ≤ (A.card : ℚ) -
      ∑ j ∈ B, w j * (∑ i ∈ A, F j i) := by
  let R : α → ℚ := fun i => 1 - ∑ j ∈ B, w j * F j i
  have hor : (∑ i ∈ A, live i * R i) = ∑ i ∈ A, live i := by
    dsimp [R]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hz : (∑ i ∈ A, live i * (∑ j ∈ B, w j * F j i)) = 0 := by
      calc
        _ = ∑ i ∈ A, ∑ j ∈ B, live i * (w j * F j i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = ∑ j ∈ B, ∑ i ∈ A, live i * (w j * F j i) :=
          Finset.sum_comm
        _ = ∑ j ∈ B, w j * (∑ i ∈ A, live i * F j i) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [horth j hj]
          ring
    rw [hz, sub_zero]
  exact signed_gram_survivor_upper A live R
    ((A.card : ℚ) - ∑ j ∈ B, w j * (∑ i ∈ A, F j i))
    hlive hor (finite_gram_residual_mass A B F w normal)

/-- The finite Gram of the actual feature rows, with its constant head. -/
def finiteGramEntry {α β : Type*}
    (A : Finset α) (F : β → α → ℚ) (j k : β) : ℚ :=
  ∑ i ∈ A, F j i * F k i

def finiteGramHead {α β : Type*}
    (A : Finset α) (F : β → α → ℚ) (j : β) : ℚ :=
  ∑ i ∈ A, F j i

theorem finite_gram_matrix_schur_survivor_upper {α β : Type*}
    (A : Finset α) (B : Finset β) (F : β → α → ℚ)
    (w : β → ℚ) (live : α → ℚ)
    (hlive : ∀ i ∈ A, live i = 0 ∨ live i = 1)
    (horth : ∀ j ∈ B, ∑ i ∈ A, live i * F j i = 0)
    (normal : ∀ j ∈ B,
      ∑ k ∈ B, finiteGramEntry A F j k * w k = finiteGramHead A F j) :
    ∑ i ∈ A, live i ≤ (A.card : ℚ) -
      ∑ j ∈ B, finiteGramHead A F j * w j := by
  have hnormal : ∀ j ∈ B,
      ∑ i ∈ A, F j i * (∑ k ∈ B, w k * F k i) =
        ∑ i ∈ A, F j i := by
    intro j hj
    calc
      _ = ∑ k ∈ B, (∑ i ∈ A, F j i * F k i) * w k := by
        calc
          _ = ∑ i ∈ A, ∑ k ∈ B, F j i * (w k * F k i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
          _ = ∑ k ∈ B, ∑ i ∈ A, F j i * (w k * F k i) :=
            Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := normal j hj
  have hb := finite_gram_schur_survivor_upper A B F w live
    hlive horth hnormal
  simpa only [finiteGramHead, mul_comm] using hb

/-- Every quadratic feature energy is nonnegative, so the finite Gram
matrix used above is positive semidefinite on rational coefficient vectors. -/
theorem finite_gram_feature_energy_nonneg {α β : Type*}
    (A : Finset α) (B : Finset β) (F : β → α → ℚ)
    (w : β → ℚ) :
    0 ≤ ∑ i ∈ A, (∑ j ∈ B, w j * F j i)^2 := by
  exact Finset.sum_nonneg (fun i hi => sq_nonneg _)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
