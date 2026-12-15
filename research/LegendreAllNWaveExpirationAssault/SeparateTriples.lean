import MovingOwners
import OwnerPrice
import OrderedPayments
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Ordered triples of different owners. All signed permutations are retained. -/
def separateTriples (S : Finset ℕ) (w : ℕ → ℤ) :=
  ∑ p ∈ S, w p * ∑ q ∈ S.erase p, w q * ∑ r ∈ (S.erase p).erase q, w r

theorem erase_pair_formula (S : Finset ℕ) (w : ℕ → ℤ) :
    (∑ q ∈ S, w q * ∑ r ∈ S.erase q, w r) =
      (∑ q ∈ S, w q)^2 - ∑ q ∈ S, (w q)^2 := by
  rw [sq,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_erase_add _ w hq]; ring

theorem triple_formula (S : Finset ℕ) (w : ℕ → ℤ) :
    separateTriples S w = (∑ p ∈ S, w p)^3 -
      3*(∑ p ∈ S, w p)*(∑ p ∈ S, w p^2) + 2*∑ p ∈ S, w p^3 := by
  calc
    _ = ∑ p ∈ S, (w p * ((∑ q ∈ S, w q)^2 - (∑ q ∈ S, w q^2)) -
          2*(w p)^2*(∑ q ∈ S, w q) + 2*w p^3) := by
      refine sum_congr rfl fun p hp => ?_
      rw [erase_pair_formula,← sum_erase_add _ w hp,← sum_erase_add _ (fun i => w i^2) hp]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum]
      ring

theorem price_active (N z : ℕ) :
    priceWave N z = ∑ p ∈ movingOwners N z, (ownerPrice p : ℤ)*sourceSwing N z p := by
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp he
  by_cases h : sourceSwing N z p = 0
  · rw [h,mul_zero]
  · exact False.elim (he (mem_filter.mpr ⟨hp,h⟩))

def pricedTriple (N z : ℕ) :=
  separateTriples (movingOwners N z) (fun p => (ownerPrice p : ℤ)*sourceSwing N z p)

/-- This is a one-sided signed sum. A local negative cubic stays in
the sum as long as its window has a positive first moment. -/
def positiveTripleMass (N : ℕ) : ℤ :=
  ∑ z ∈ range (N*N+1), if 0 < priceWave N z then pricedTriple N z else 0

theorem triple_shortfall (S : Finset ℕ) (w : ℕ → ℤ) (l t : ℤ) (hl : 0 ≤ l) (ht : 1 ≤ t)
    (hc : (S.card : ℤ) ≤ 2*t^2) (hw : ∀ p ∈ S, |w p| ≤ 40*l)
    (hpos : 0 ≤ ∑ p ∈ S, w p) :
    (∑ p ∈ S, w p)^3 ≤ 2*separateTriples S w + (128*l*t)^3 := by
  let s := ∑ p ∈ S, w p
  have ht0 : 0 ≤ t := by linarith
  have hv : ∑ p ∈ S, (w p)^2 ≤ 3200*(l*t)^2 := by
    calc
      _ ≤ ∑ _p ∈ S, (40*l)^2 := by
        apply sum_le_sum
        intro p hp
        rw [← sq_abs (w p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw p hp) _
      _ = (S.card:ℤ)*(40*l)^2 := by simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (40*l))]
  have hb : ∑ p ∈ S, (w p)^3 ≥ -128000*(l*t)^3 := by
    have hcard := hc.trans (show 2*t^2 ≤ 2*t^3 by
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t)])
    calc
      _ ≥ ∑ _p ∈ S, -((40*l)^3) := by
        refine sum_le_sum fun p hp => ?_
        have ha := pow_le_pow_left₀ (abs_nonneg _) (hw p hp) 3
        rw [← abs_pow] at ha
        exact (abs_le.mp ha).1
      _ = (S.card:ℤ) * -((40*l)^3) := by simp
      _ ≥ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ (40*l)^3 by positivity)]
  have hsq := mul_nonneg (sq_nonneg (s-80*l*t)) (show 0 ≤ s+160*l*t from
    add_nonneg hpos (by positivity))
  have hm := mul_le_mul_of_nonneg_left hv hpos
  rw [triple_formula]
  unfold s at hsq
  linarith only [hsq,hm,hb,show 0 ≤ (l*t)^3 by positivity]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
