module

public import CubicReciprocalPivot

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Toggle the same source on both short-divisor reads. Only faces
crossing the quotient cutoff retain their signs. -/
theorem reciprocal_short_collar {A : Finset ℕ} {B r : ℕ}
    (hr : r ∈ A) (hr1 : 1 ≤ r) :
    fullShadowLow A B = shadowDivisorWeight (A.erase r)
      (fun d => if d ≤ B ∧ B < r * d then 1 else 0) := by
  unfold fullShadowLow
  rw [shadow_divisor_weight_pivot hr]
  unfold shadowDivisorWeight
  refine Finset.sum_congr rfl fun t _ => ?_
  let d := ∏ p ∈ t, p
  change (-1 : ℚ) ^ t.card * ((if d ≤ B then 1 else 0) - (if r * d ≤ B then 1 else 0)) =
    (-1 : ℚ) ^ t.card * (if d ≤ B ∧ B < r * d then 1 else 0)
  congr 1
  by_cases hd : d ≤ B
  · by_cases hrd : r * d ≤ B
    · simp [hd, hrd, not_lt_of_ge hrd]
    · simp [hd, hrd, lt_of_not_ge hrd]
  · have hb : B < r * d := (lt_of_not_ge hd).trans_le (Nat.le_mul_of_pos_left d hr1)
    simp [hd, not_le_of_gt hb]

/-- Three distinct labels that can still fit on the short side after the
distinguished source has been peeled. -/
def reciprocalShortTriples (A : Finset ℕ) (B r : ℕ) : Finset (Finset ℕ) :=
  ((A.erase r).powersetCard 3).filter fun t => (∏ p ∈ t, p) ≤ B

private theorem negative_collar_rank_three {A : Finset ℕ} {B Z r : ℕ}
    (hr : r ∈ A) (hZ : B < (Z + 1) ^ 4) (hbank : ∀ p ∈ A, Z < p) :
    -fullShadowLow A B ≤
      ((reciprocalLongStar A B r).card : ℚ) + ((reciprocalShortTriples A B r).card : ℚ) := by
  let L := A.erase r
  let J (d : ℕ) : ℚ := if d ≤ B ∧ B < r * d then 1 else 0
  let F (d : ℕ) : ℚ := if d ≤ B then 1 else 0
  have hb : 1 ≤ r := (Nat.succ_pos Z).trans_le (hbank r hr)
  have hs :
      (∑ t ∈ L.powerset, if t.card = 1 then J (∏ p ∈ t, p) else 0) =
        ((reciprocalLongStar A B r).card : ℚ) := calc
    _ = ∑ p ∈ L, J p := by
      rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one, Finset.sum_map]
      simp
    _ = _ := by
      have he : L.filter (fun p => p ≤ B ∧ B < r * p) = reciprocalLongStar A B r := by
        ext p
        simp only [L, reciprocalLongStar, Finset.mem_filter, Finset.mem_erase, and_assoc]
      unfold J
      rw [← Finset.sum_filter, he]
      simp
  have ht :
      (∑ t ∈ L.powerset, if t.card = 3 then F (∏ p ∈ t, p) else 0) =
        ((reciprocalShortTriples A B r).card : ℚ) := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    unfold F reciprocalShortTriples L
    rw [← Finset.sum_filter]
    simp
  rw [reciprocal_short_collar hr hb, ← hs, ← ht, ← Finset.sum_add_distrib,
    shadowDivisorWeight, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun t ht' => ?_
  change -((-1 : ℚ) ^ t.card * J (∏ p ∈ t, p)) ≤
    (if t.card = 1 then J (∏ p ∈ t, p) else 0) +
    (if t.card = 3 then F (∏ p ∈ t, p) else 0)
  by_cases hlarge : 4 ≤ t.card
  · have hprod : (Z + 1) ^ t.card ≤ ∏ p ∈ t, p := by
      simpa using Finset.prod_le_prod (s := t) (f := fun _ => Z + 1) (g := id)
        (fun p hp => Nat.succ_le_of_lt (hbank p (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht' hp))))
    have hB := hZ.trans_le ((Nat.pow_le_pow_right (Nat.succ_pos Z) hlarge).trans hprod)
    simp [J, F, not_le_of_gt hB]
  · have hsmall := Nat.lt_of_not_ge hlarge
    by_cases hd : (∏ p ∈ t, p) ≤ B <;> by_cases hrd : B < r * ∏ p ∈ t, p
    all_goals interval_cases t.card <;> norm_num [J, F, hd, hrd]

/-- Below the fourth-source birth, positive collar faces have one or
three labels. Both catalogs use the original physical pivot. -/
theorem reciprocal_quartic_collar_bound {A : Finset ℕ} {q N Z r : ℕ}
    (hA : A.Nonempty) (hq : 0 < q) (hr : r ∈ A)
    (hbank : ∀ p ∈ A, Z < p) (hcap : N < q * (Z + 1) ^ 4)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead A N ≤
      2 * (((reciprocalLongStar A (N / q) r).card : ℚ) +
        ((reciprocalShortTriples A (N / q) r).card : ℚ)) := by
  have hZ : N / q < (Z + 1) ^ 4 := by
    apply lt_of_not_ge
    intro hb
    exact (not_le_of_gt hcap) (by
      simpa only [mul_comm q ((Z + 1) ^ 4)] using (Nat.le_div_iff_mul_le hq).mp hb)
  rw [reciprocal_pivot_short_fold hA hq hlo hhi]
  let phase : ℚ := (-1 : ℚ) ^ A.card
  let C : ℚ := ((reciprocalLongStar A (N / q) r).card : ℚ) +
    ((reciprocalShortTriples A (N / q) r).card : ℚ)
  change -(1 + phase) * fullShadowLow A (N / q) ≤ 2 * C
  have hphase : |phase| = 1 := by simp [phase, abs_pow]
  have hp0 : 0 ≤ 1 + phase := by linarith only [neg_abs_le phase, hphase]
  have hp2 : 1 + phase ≤ 2 := by linarith only [le_abs_self phase, hphase]
  have hC0 : 0 ≤ C := by positivity
  calc
    _ = (1 + phase) * (-fullShadowLow A (N / q)) := by ring
    _ ≤ (1 + phase) * C := mul_le_mul_of_nonneg_left (negative_collar_rank_three hr hZ hbank) hp0
    _ ≤ 2 * C := mul_le_mul_of_nonneg_right hp2 hC0

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
