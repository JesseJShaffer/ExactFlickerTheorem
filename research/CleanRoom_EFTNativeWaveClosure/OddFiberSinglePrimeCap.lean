module

public import SignedReciprocalWaveFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def reciprocalCutoffBands (x q r C v : ℕ) : ℚ :=
  (if r * v ≤ C ∧ C < q * (r * v) then 1 else 0) +
  (if C * (r * v) < x ∧ x ≤ C * (q * (r * v)) then 1 else 0)

private theorem reciprocal_nonneg (x q r C v : ℕ) :
    0 ≤ reciprocalCutoffBands x q r C v := by
  unfold reciprocalCutoffBands
  split <;> split <;> norm_num

private theorem reciprocal_bands_eq_zero_of_large {x q r C v u : ℕ}
    (hx : x = (r * v) * (q * u)) (hC : x < (C + 1) * (C + 1))
    (hbig : C < r * v) : reciprocalCutoffBands x q r C v = 0 := by
  have hqu : q * u ≤ C := by
    by_contra! hb
    apply not_le_of_gt hC
    rw [hx]
    exact Nat.mul_le_mul (Nat.succ_le_of_lt hbig) (Nat.succ_le_of_lt hb)
  have hlt : x ≤ C * (r * v) := by
    rw [hx, mul_comm C (r * v)]
    exact Nat.mul_le_mul_left _ hqu
  simp [reciprocalCutoffBands, not_le_of_gt hbig, not_lt_of_ge hlt]

private theorem reciprocal_factor_product {S : Finset ℕ} {q r : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r)
    {t : Finset ℕ} (ht : t ⊆ (S.erase r).erase q) :
    (∏ p ∈ S, p) = (r * (∏ p ∈ t, p)) * (q * (∏ p ∈ (S.erase r).erase q \ t, p)) := by
  have hqprod : q * (∏ p ∈ (S.erase r).erase q, p) = ∏ p ∈ S.erase r, p :=
    Finset.mul_prod_erase _ id hq
  have hrprod : r * (∏ p ∈ S.erase r, p) = ∏ p ∈ S, p := Finset.mul_prod_erase _ id hr
  calc
    _ = r * (q * (∏ p ∈ (S.erase r).erase q, p)) := by rw [hqprod, hrprod]
    _ = r * (q * ((∏ p ∈ (S.erase r).erase q \ t, p) * ∏ p ∈ t, p)) := by
      rw [Finset.prod_sdiff ht]
    _ = _ := by ring

/-- One unit credit and the singleton divisor cells bound the signed
odd score whenever every three-label product lies beyond the reciprocal band. -/
theorem odd_full_shadow_single_prime_positive_cap {S : Finset ℕ} {q r s C : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r) (he : Even (S.erase r).card)
    (hpos : ∀ p ∈ S, 0 < p) (hs : 1 ≤ s)
    (hmin : ∀ p ∈ (S.erase r).erase q, s ≤ p)
    (hC : (∏ p ∈ S, p) < (C + 1) * (C + 1)) (hwall : C < r * s ^ 3) :
    let x := ∏ p ∈ S, p
    fullShadowLow S C ≤
      (∑ p ∈ (S.erase r).erase q, reciprocalCutoffBands x q r C p) -
        reciprocalCutoffBands x q r C 1 := by
  let B := (S.erase r).erase q
  let x := ∏ p ∈ S, p
  let F := reciprocalCutoffBands x q r C
  have hnon (v : ℕ) : 0 ≤ F v := reciprocal_nonneg x q r C v
  have hlarge (t : Finset ℕ) (ht : t ⊆ B) (h3 : 3 ≤ t.card) : F (∏ p ∈ t, p) = 0 := by
    have hprod : s ^ t.card ≤ ∏ p ∈ t, p := by
      simpa using Finset.prod_le_prod (s := t) (f := fun _ => s) (g := id)
        (fun p hp => hmin p (ht hp))
    have hpow : s ^ 3 ≤ ∏ p ∈ t, p := (Nat.pow_le_pow_right hs h3).trans hprod
    exact reciprocal_bands_eq_zero_of_large (reciprocal_factor_product hr hq ht) hC
      (hwall.trans_le (Nat.mul_le_mul_left r hpow))
  have hsingle :
      (∑ t ∈ B.powerset, if t.card = 1 then F (∏ p ∈ t, p) else 0) = ∑ p ∈ B, F p := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one]
    rw [Finset.sum_map]
    simp
  have hunit : (∑ t ∈ B.powerset, if t = ∅ then F 1 else 0) = F 1 := by
    rw [Finset.sum_ite_eq']
    simp
  change fullShadowLow S C ≤ (∑ p ∈ B, F p) - F 1
  rw [odd_full_shadow_two_cutoff_bands hr hq he hpos]
  change -shadowDivisorWeight B F ≤ _
  unfold shadowDivisorWeight
  rw [← Finset.sum_neg_distrib, ← hsingle, ← hunit, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  by_cases ht0 : t = ∅
  · subst t
    simp
  by_cases ht1 : t.card = 1
  · simp [ht0, ht1]
  simp only [ht0, ht1, ↓reduceIte, sub_zero]
  rcases Nat.even_or_odd t.card with hev | hod
  · obtain ⟨a, ha⟩ := hev
    have hs' : (-1 : ℚ) ^ t.card = 1 := by
      rw [ha, pow_add, ← mul_pow]
      norm_num
    rw [hs', one_mul]
    exact neg_nonpos.mpr (hnon _)
  · obtain ⟨a, ha⟩ := hod
    have ha1 : 1 ≤ a := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact ht1 (by simp [ha, hz])
    have h3 : 3 ≤ t.card := by rw [ha]; linarith
    rw [hlarge t (Finset.mem_powerset.mp ht) h3, mul_zero, neg_zero]

/-- In the sharp unit-credit branch the least-source condition
makes every other divisor cell inactive. -/
theorem odd_full_shadow_least_largest_unit_credit {S : Finset ℕ} {q r N : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r) (hq1 : 1 ≤ q) (hrN : r ≤ N)
    (he : Even (S.erase r).card) (hL : N * N < ∏ p ∈ S, p)
    (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1))
    (hleast : ∀ p ∈ (S.erase r).erase q, q ≤ p) (hunit : N < q * r) :
    fullShadowLow S N = -2 := by
  refine (odd_full_shadow_reciprocal_wall hr hq hq1 hrN he hL hU ?_ ?_).trans (ite_eq_left hunit)
  · intro p hp
    exact hunit.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left r (hleast p hp))
  · exact fun p hp => hq1.trans (hleast p hp)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
