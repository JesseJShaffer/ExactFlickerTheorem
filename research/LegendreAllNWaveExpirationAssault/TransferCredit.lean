import OrderedPayments

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- A price floor values excess credits that remain after pairing.
Insert a single balancing column strictly below the measured bank. -/
theorem product_with_floor {S : Finset ℕ} {A b : ℕ} (f g : ℕ → ℕ)
    (ha : 0 < A) (hs : ∀ p ∈ S, A < p ∧ p ≤ A^2)
    (hh : ∀ p ∈ S, (∑ q ∈ S with p ≤ q, f q) ≤ (∑ q ∈ S with p ≤ q, g q) + b) :
    A^(∑ p ∈ S, g p) * ∏ p ∈ S, p^f p ≤ A^((∑ p ∈ S, f p)+b) * ∏ p ∈ S, p^g p := by
  let F := ∑ p ∈ S, f p
  let G := ∑ p ∈ S, g p
  let u := fun i => if i = A then G+b else f i
  let v := fun i => if i = A then F else g i
  have hu (p : ℕ) (h : p ∈ S) : u p = f p :=
    ite_eq_right (hs p h).1.ne'
  have hv (p : ℕ) (h : p ∈ S) : v p = g p :=
    ite_eq_right (hs p h).1.ne'
  have hn : A ∉ S := fun h => (hs A h).1.false
  have he : ∀ p ∈ insert A S, 0 < p ∧ p ≤ A^2 := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨ha,by nlinarith⟩
    · exact ⟨ha.trans (hs p h).1,(hs p h).2⟩
  have ht : ∀ p ∈ insert A S,
      (∑ q ∈ insert A S with p ≤ q, u q) ≤ (∑ q ∈ insert A S with p ≤ q, v q) + b := by
    intro p hp
    rw [filter_insert]
    rcases mem_insert.mp hp with rfl|h
    · have ha' : S.filter (p ≤ ·) = S := filter_true_of_mem (fun i hi => (hs i hi).1.le)
      rw [ite_eq_left le_rfl,ha',sum_insert hn,sum_insert hn,
        sum_congr (s₂ := S) rfl hu,sum_congr (s₂ := S) rfl hv]
      simp only [u,v,ite_true,F,G]
      change G+b+F ≤ F+G+b
      exact le_of_eq (by ac_rfl)
    · rw [ite_eq_right (hs p h).1.not_ge]
      rw [sum_congr rfl (show ∀ q ∈ S.filter (p ≤ ·), u q = f q from
          fun _ hq => hu _ (mem_filter.mp hq).1),
        sum_congr rfl (show ∀ q ∈ S.filter (p ≤ ·), v q = g q from
          fun _ hq => hv _ (mem_filter.mp hq).1)]
      exact hh p h
  have h := descending_product u v (pow_pos ha 2) he ht
  have hf : ∏ p ∈ S, p^u p = ∏ p ∈ S, p^f p :=
    prod_congr rfl fun p hp => by rw [hu p hp]
  have hg : ∏ p ∈ S, p^v p = ∏ p ∈ S, p^g p :=
    prod_congr rfl fun p hp => by rw [hv p hp]
  rw [prod_insert hn,prod_insert hn,hf,hg] at h
  have hu' : u A = G+b := ite_eq_left rfl
  have hv' : v A = F := ite_eq_left rfl
  rw [hu',hv',show (A^2)^b = A^b*A^b by rw [← pow_mul,two_mul,pow_add],
    add_comm G,pow_add,mul_assoc, mul_assoc (A^b) (A^b),← mul_assoc (A^b) (A^F),← pow_add,
    add_comm b F] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos ha b)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
