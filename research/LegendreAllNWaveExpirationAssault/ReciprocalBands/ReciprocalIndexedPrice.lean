import ExactSpecies.RSC_canonicalDefinitions
import Mathlib.Algebra.Polynomial.Coeff

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset ExactSpecies.RSC_canonicalDefinitions

theorem indexed_face_price {R : Type*} [CommRing R]
    (S : Finset ℕ) (z : ℕ → R) (j : ℕ) :
    purePkSymmetricSum S z j = ∑ T ∈ powersetCard j S, ∏ p ∈ T, z p := by
  unfold purePkSymmetricSum
  rw [prod_one_add,Polynomial.finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib,←map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem marked_face_price (S : Finset ℕ) (z : ℕ → R) (hz : ∀ p, 0 ≤ z p)
    (j : ℕ) (p : ℕ) :
    (∑ T ∈ powersetCard (j+1) S with p ∈ T, ∏ q ∈ T, z q) ≤
    z p * purePkSymmetricSum S z j := by
  let B := (powersetCard (j+1) S).filter (p ∈ ·)
  let f (T : Finset ℕ) := T.erase p
  have hi : Set.InjOn f B := by
    intro T hT U hU h
    exact (insert_erase (mem_filter.mp hT).2).symm.trans
      ((congrArg (insert p) h).trans (insert_erase (mem_filter.mp hU).2))
  have hs : B.image f ⊆ powersetCard j S := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    obtain ⟨h,hp⟩ := mem_filter.mp hU
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans h1,by
      rw [show f U = U.erase p from rfl,card_erase_of_mem hp,h2,Nat.add_sub_cancel]⟩
  rw [indexed_face_price,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun T => z p * ∏ q ∈ T, z q) (fun T _ _ =>
      mul_nonneg (hz p) (prod_nonneg fun q _ => hz q)))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun T hT =>
    (mul_prod_erase T z (mem_filter.mp hT).2).symm)

theorem indexed_face_step (S : Finset ℕ) (z : ℕ → R) (hz : ∀ p, 0 ≤ z p) (j : ℕ) :
    ((j:R)+1) * purePkSymmetricSum S z (j+1) ≤
    (∑ p ∈ S, z p) * purePkSymmetricSum S z j := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun p _ => marked_face_price S z hz j p)
  rw [indexed_face_price,mul_sum]
  simp only [sum_filter]
  rw [sum_comm (s := S)]
  refine sum_le_sum fun T ht => ?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp ht).1,
    sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one]

theorem indexed_factorial_ceiling (S : Finset ℕ) (z : ℕ → R) (hz : ∀ p, 0 ≤ z p)
    (j : ℕ) :
    (j.factorial:R) * purePkSymmetricSum S z j ≤ (∑ p ∈ S, z p)^j := by
  induction j with
  | zero => simp [indexed_face_price]
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ']
    have h1 := mul_le_mul_of_nonneg_left (indexed_face_step S z hz j)
      (Nat.cast_nonneg (α := R) j.factorial)
    have h2 := mul_le_mul_of_nonneg_left ih (sum_nonneg (s := S) fun p _ => hz p)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using
      h1.trans ((show (j.factorial:R)*((∑ p ∈ S, z p)*purePkSymmetricSum S z j) =
        (∑ p ∈ S, z p)*((j.factorial:R)*purePkSymmetricSum S z j) by ring).le.trans h2)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
