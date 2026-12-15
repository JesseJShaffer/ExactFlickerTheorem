import SeparateTriples
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Delete an owner before each further choice. Signs are multiplied
before any of the four sums are taken. -/
def orderedFour (S : Finset ℕ) (w : ℕ → ℤ) :=
  ∑ p ∈ S, w p * separateTriples (S.erase p) w

theorem four_owners_identity (S : Finset ℕ) (w : ℕ → ℤ) :
    orderedFour S w = (∑ p ∈ S, w p)^4 -
      6*(∑ p ∈ S, w p)^2 * (∑ p ∈ S, w p^2) +
      3*(∑ p ∈ S, w p^2)^2 +
      8*(∑ p ∈ S, w p) * (∑ p ∈ S, w p^3) - 6*∑ p ∈ S, w p^4 := by
  let t := ∑ p ∈ S, w p
  let a := ∑ p ∈ S, w p^2
  let b := ∑ p ∈ S, w p^3
  calc
    _ = ∑ p ∈ S, (w p*(t^3-3*t*a+2*b) + (w p)^2*(3*a-3*t^2) +
          (w p)^3*(6*t) - (w p)^4*6) := by
      refine sum_congr rfl fun p hp => ?_
      unfold t a b
      rw [triple_formula,← sum_erase_add _ w hp,
        ← sum_erase_add _ (fun i => w i^2) hp,← sum_erase_add _ (fun i => w i^3) hp]
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,
        ← sum_mul,← sum_mul,← sum_mul,← sum_mul]
      unfold t a b
      ring

theorem quartic_loss (S : Finset ℕ) (w : ℕ → ℤ) :
    (∑ p ∈ S, w p)^4 ≤ 2 * orderedFour S w + 114*(∑ p ∈ S, (w p)^2)^2 := by
  let t := ∑ p ∈ S, w p
  let a := ∑ p ∈ S, w p^2
  have h : 0 ≤ ∑ p ∈ S, (t^2*w p^2 + 2*t*w p^3 + w p^4) := by
    apply sum_nonneg
    intro p _
    exact le_trans (sq_nonneg (t*w p+w p^2)) (by ring_nf; exact le_rfl)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hh : ∑ p ∈ S, (w p)^4 ≤ a^2 := by
    unfold a
    rw [sq,sum_mul]
    apply sum_le_sum
    intro p hp
    have he : w p^2 ≤ ∑ i ∈ S, w i^2 := single_le_sum (f := fun i => w i^2)
      (fun _ _ => sq_nonneg _) hp
    exact le_trans (le_of_eq (show w p^4=w p^2*w p^2 by ring))
      (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hg := sq_nonneg (t^2-10*a)
  unfold t at h hg
  unfold a at hh hg
  rw [four_owners_identity]
  linarith only [h,hh,hg]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
