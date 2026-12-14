module

public import RiemannHypothesis.Research.DirectRHJointHead.SquarefreeMobiusM2Shift
public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth

@[expose] public section
open Finset ArithmeticFunction DirectRHJointHead
open ExactSpecies.PrimeEX.DehydratingPrimeEx ExactSpecies.PrimeEX.RehydratingPrimeEx

variable {R : Type*} [CommRing R] {m Q c S : ℕ}

theorem m2Term_eq_zero_of_not_squarefree (f : ℕ → R) (Q : ℕ) (h : ¬ Squarefree m) :
    m2Term f Q m = 0 := by
  rw [m2Term,moebius_eq_zero_of_not_squarefree h,Int.cast_zero,zero_mul,zero_mul]

/-- A nontrivial square or cube register in the source removes its entire fiber. -/
theorem m2Term_zero_of_square_amplitude (f : ℕ → R) (Q : ℕ) (hm : 1 ≤ m)
    (ht : 1 < rehydrateS (dehydrateNat m) * rehydrateC (dehydrateNat m)) :
    m2Term f Q m = 0 := by
  let t := rehydrateS (dehydrateNat m) * rehydrateC (dehydrateNat m)
  have ht' : 1 < t := ht
  have hd : t^2 ∣ m := (square_source_iff hm (Nat.le_of_lt ht')).mpr (dvd_refl t)
  apply m2Term_eq_zero_of_not_squarefree
  intro hs
  rw [sq] at hd
  exact ht'.ne' (Nat.isUnit_iff.mp (hs t hd))

theorem m2Term_four_eq_zero (f : ℕ → R) (Q : ℕ) : m2Term f Q 4 = 0 := by
  apply m2Term_eq_zero_of_not_squarefree
  intro hs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two (dvd_refl 4)

/-- Includes 9 ≤ Q < 16, when the fourth source is outside the bank. -/
theorem sqFree_fiber_peel_two_three (f : ℕ → R) (hone : f 1 = 1)
    (hmul : ∀ a b, 0 < a → 0 < b → f (a*b) = f a * f b) (hQ : 9 ≤ Q) :
    partialH (fun q => (moebius q ^ 2 : ℤ) • f q) Q =
      partialH f Q - f 4 * partialH f (Q / 4) - f 9 * partialH f (Q / 9) +
        ∑ m ∈ Icc 5 Q.sqrt, m2Term f Q m := by
  have h3 : 3 ≤ Q.sqrt := Nat.le_sqrt.mpr hQ
  have h2 : 2 ≤ Q.sqrt := (by norm_num : 2 ≤ (3:ℕ)).trans h3
  have htail : ∑ m ∈ Icc 4 Q.sqrt, m2Term f Q m =
      ∑ m ∈ Icc 5 Q.sqrt, m2Term f Q m := by
    rcases le_or_gt 4 Q.sqrt with h|h
    · rw [← insert_Icc_add_one_left_eq_Icc h,sum_insert (by simp),m2Term_four_eq_zero,zero_add]
      rfl
    · rw [Icc_eq_empty_of_lt h,Icc_eq_empty_of_lt (Nat.lt_succ_of_lt h)]
  have e2 : m2Term f Q 2 = -(f 4 * partialH f (Q/4)) := by
    rw [m2Term,moebius_apply_prime Nat.prime_two,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul]
    rfl
  have e3 : m2Term f Q 3 = -(f 9 * partialH f (Q/9)) := by
    rw [m2Term,moebius_apply_prime Nat.prime_three,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul]
    rfl
  rw [sqFree_m2_split f hone hmul,← insert_Icc_add_one_left_eq_Icc h2,
    sum_insert (by simp),show (2:ℕ)+1 = 3 by norm_num,← insert_Icc_add_one_left_eq_Icc h3,
    sum_insert (by simp),show (3:ℕ)+1 = 4 by norm_num,htail,e2,e3]
  simp only [sub_eq_add_neg,add_assoc]

theorem fiber_tail_five_cutoff (hm : 5 ≤ m) (Q : ℕ) : Q / m^2 ≤ Q / 25 :=
  Nat.div_le_div_left (Nat.pow_le_pow_left hm 2) (by norm_num)

theorem quartic_crossing (h : S ≤ Q / m^2) : m^4 * S^2 ≤ Q^2 := by
  have hq := (Nat.mul_le_mul_right (m^2) h).trans (Nat.div_mul_le_self Q (m^2))
  calc
    _ = (S * m^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hq 2

theorem quartic_horizon_necessary (hs : 0 < S) (hq : Q^2 ≤ c * S^2)
    (h : S ≤ Q / m^2) : m^4 ≤ c :=
  Nat.le_of_mul_le_mul_right ((quartic_crossing h).trans hq) (pow_pos hs 2)

theorem quartic_horizon_strict_m2_m3 (hs : 0 < S) (hq : Q^2 ≤ c * S^2) :
    (S ≤ Q / 4 → 16 ≤ c) ∧ (S ≤ Q / 9 → 81 ≤ c) :=
  ⟨fun h => quartic_horizon_necessary (m:=2) hs hq h,
    fun h => quartic_horizon_necessary (m:=3) hs hq h⟩

/-- v3.33 uses X = 3 c S (S+1) / 2 and Q = X / (sqrt X + 1).
Keep that multiplier separate from an upper bound for Q² / S². -/
theorem pronic_quartic_horizon (hs : 0 < S) (c : ℕ)
    (X : ℕ) (hx : X = 3 * c * S * (S+1) / 2)
    (h : S ≤ X / (X.sqrt+1) / m^2) :
    2 * m^4 * S ≤ 3 * c * (S+1) := by
  have hq : X / (X.sqrt+1) ≤ X.sqrt :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos X.sqrt)).mpr (Nat.lt_succ_sqrt X))
  have hsq : m^4 * S^2 ≤ X :=
    (quartic_crossing h).trans ((Nat.pow_le_pow_left hq 2).trans (by rw [sq]; exact Nat.sqrt_le X))
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    _ = (m^4*S^2)*2 := by ring
    _ ≤ X * 2 := Nat.mul_le_mul_right 2 hsq
    _ ≤ 3 * c * S * (S+1) := by rw [hx]; exact Nat.div_mul_le_self _ _
    _ = _ := by ring

end
end ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth
