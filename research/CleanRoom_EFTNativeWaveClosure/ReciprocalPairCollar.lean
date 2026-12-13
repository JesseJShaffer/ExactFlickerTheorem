module

public import QuarticReciprocalPivot
public import MaskPrefixCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_remainder_eq)

/-- Crossing faces with four labels keep a nonpositive sign. Before the
fifth-source birth the positive catalogues still have ranks one and three. -/
theorem reciprocal_short_odd_faces_before_fifth_birth {A : Finset ℕ} {B Z r : ℕ}
    (hr : r ∈ A) (hZ : B < (Z + 1) ^ 5) (hbank : ∀ p ∈ A, Z < p) :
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
  by_cases hlarge : 5 ≤ t.card
  · have hprod : (Z + 1) ^ t.card ≤ ∏ p ∈ t, p := by
      simpa using Finset.prod_le_prod (s := t) (f := fun _ => Z + 1) (g := id)
        (fun p hp => Nat.succ_le_of_lt (hbank p (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht' hp))))
    have hB := hZ.trans_le ((Nat.pow_le_pow_right (Nat.succ_pos Z) hlarge).trans hprod)
    simp [J, F, not_le_of_gt hB]
  · have hsmall := Nat.lt_of_not_ge hlarge
    by_cases hd : (∏ p ∈ t, p) ≤ B <;> by_cases hrd : B < r * ∏ p ∈ t, p
    all_goals interval_cases t.card <;> norm_num [J, F, hd, hrd]

theorem reciprocal_fifth_birth_collar_bound {A : Finset ℕ} {q N Z r : ℕ}
    (hA : A.Nonempty) (hq : 0 < q) (hr : r ∈ A)
    (hbank : ∀ p ∈ A, Z < p) (hcap : N < q * (Z + 1) ^ 5)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead A N ≤
      2 * (((reciprocalLongStar A (N / q) r).card : ℚ) +
        ((reciprocalShortTriples A (N / q) r).card : ℚ)) := by
  have hZ : N / q < (Z + 1) ^ 5 := by
    apply lt_of_not_ge
    intro hb
    exact (not_le_of_gt hcap) (by
      simpa only [mul_comm q ((Z + 1) ^ 5)] using (Nat.le_div_iff_mul_le hq).mp hb)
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
    _ ≤ (1 + phase) * C := mul_le_mul_of_nonneg_left
      (reciprocal_short_odd_faces_before_fifth_birth hr hZ hbank) hp0
    _ ≤ 2 * C := mul_le_mul_of_nonneg_right hp2 hC0

/-- A long mark turns into a reciprocal modulus on its physical address.
The upper bound records the full clip even at an integer endpoint. -/
theorem reciprocal_pair_collar_clip {N T q r p e : ℕ}
    (hlo : N * N < q * r * p * e) (hhi : q * r * p * e ≤ N * (N + 2))
    (hqp : q * p ≤ N) (hT : T < q * p) :
    N < r * e ∧ T * (r * e) ≤ N * (N + 2) := by
  have hprod : q * r * p * e = (q * p) * (r * e) := by ring
  rw [hprod] at hlo hhi
  constructor
  · apply lt_of_not_ge
    intro hre
    exact (not_le_of_gt hlo) (Nat.mul_le_mul hqp hre)
  · exact (Nat.mul_le_mul_right (r * e) hT.le).trans hhi

theorem reciprocal_pair_prime_read_unique {q p q' p' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hp' : p'.Prime)
    (horder : p < q) (horder' : p' < q') (hproduct : q * p = q' * p') :
    q = q' ∧ p = p' := by
  have hd : q ∣ q' * p' := hproduct ▸ dvd_mul_right q p
  rcases hq.dvd_mul.mp hd with h | h
  · have hqeq : q = q' := (Nat.prime_dvd_prime_iff_eq hq hq').mp h
    subst q'
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos hproduct⟩
  · have hqeq : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp').mp h
    subst p'
    have hpeq : p = q' :=
      Nat.eq_of_mul_eq_mul_left hq.pos (hproduct.trans (mul_comm q' q))
    have hreverse : q < p := hpeq.symm ▸ horder'
    exact False.elim (horder.not_ge hreverse.le)

theorem reciprocal_pair_mask_support {Y q r p e b : ℕ} (hpos : 0 < r * e)
    (hb : 0 < b) :
    Y % ((r * e) * b) = Y % (r * e) + (r * e) * ((Y / (r * e)) % b) ∧
      q * r * p * e = (r * e) * (q * p) := by
  refine ⟨?_, by ring⟩
  simpa only [mul_comm b (r * e)] using lifted_remainder_eq Y (r * e) b hpos hb

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
