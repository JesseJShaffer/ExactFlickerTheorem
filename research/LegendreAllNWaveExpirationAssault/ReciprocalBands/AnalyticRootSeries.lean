import ReciprocalRootWindows
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

theorem column_inverse_sum (b y j : ℕ) :
    ∑ m ∈ rootColumns b y j, (1:ℝ)/m ≤ (recipPrimeSum b y)^j := by
  induction j with
  | zero => simp [rootColumns]
  | succ j ih =>
    rw [pow_succ']
    have h : 0 ≤ recipPrimeSum b y := sum_nonneg (fun _ _ => by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h)
    change _ ≤ (∑ p ∈ gapPrimes b y, (1:ℝ)/p) * _
    let s := gapPrimes b y ×ˢ rootColumns b y j
    let f : ℕ × ℕ → ℕ := fun t => t.1*t.2
    have hm : ∀ t ∈ s, f t ∈ rootColumns b y (j+1) :=
      fun t ht => mem_image_of_mem f ht
    rw [sum_mul_sum]
    have he : ∑ t ∈ s, (1:ℝ)/(f t) =
        ∑ p ∈ gapPrimes b y, ∑ m ∈ rootColumns b y j, (1:ℝ)/p*(1/m) := by
      unfold s f
      rw [sum_product]
      simp only [Nat.cast_mul,one_div,mul_inv]
    rw [←he,←sum_fiberwise_of_maps_to hm]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact single_le_sum (f := fun t => (1:ℝ)/(f t)) (fun _ _ => by positivity)
      (show t ∈ s.filter (fun u => f u = f t) from mem_filter.mpr ⟨ht,rfl⟩)

theorem root_series (d : ℕ) (a : ℝ) :
    (1-a)^2 * (∑ j ∈ Icc 1 d, (j:ℝ)*a^j) +
       a^(d+1) * (1+d*(1-a)) = a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos d),pow_succ a (d+1)]
    push_cast
    linear_combination ih

theorem weighted_columns (b y d : ℕ) (ha : recipPrimeSum b y ≤ 1) :
    (1-recipPrimeSum b y)^2 *
      (∑ j ∈ Icc 1 d, (j:ℝ)*(∑ m ∈ rootColumns b y j, (1:ℝ)/m)) ≤ recipPrimeSum b y := by
  have h : 0 ≤ recipPrimeSum b y := sum_nonneg fun _ _ => by positivity
  have hn := sub_nonneg.mpr ha
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (column_inverse_sum b y j) (Nat.cast_nonneg j)) (sq_nonneg _)) ?_
  exact (le_add_of_nonneg_right (by positivity :
    0 ≤ (recipPrimeSum b y)^(d+1) * (1+d*(1-recipPrimeSum b y)))).trans_eq (root_series d _)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
