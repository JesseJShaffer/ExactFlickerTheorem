module

public import FullProperSourceFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem square_product_cut {a b N : ℕ} (hL : N * N < a * b)
    (hU : a * b < (N + 1) * (N + 1)) : a ≤ N ↔ N < b := by
  constructor
  · intro ha
    by_contra! hb
    exact (not_le_of_gt hL) (Nat.mul_le_mul ha hb)
  · intro hb
    by_contra! ha
    exact (not_le_of_gt hU) (Nat.mul_le_mul (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hb))

private theorem cutoff_jump (q u C : ℕ) (hq : 1 ≤ q) :
    (if u ≤ C then (1 : ℚ) else 0) - (if q * u ≤ C then 1 else 0) =
      if u ≤ C ∧ C < q * u then 1 else 0 := by
  by_cases hu : u ≤ C
  · by_cases hh : q * u ≤ C
    · simp [hu, hh, not_lt_of_ge hh]
    · simp [hu, hh, lt_of_not_ge hh]
  · have hh := (lt_of_not_ge hu).trans_le (Nat.le_mul_of_pos_left u hq)
    simp [hu, not_le_of_gt hh]

private theorem erased_even_sign {A : Finset ℕ} {q : ℕ} (hq : q ∈ A) (he : Even A.card) :
    (-1 : ℚ) ^ (A.erase q).card = -1 := by
  have hsign : (-1 : ℚ) ^ A.card = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, pow_add, ← mul_pow]
    norm_num
  have hf := pow_succ (-1 : ℚ) (A.erase q).card
  rw [Finset.card_erase_add_one hq, hsign] at hf
  linarith

/-- Two physical cutoff bands carry the full odd signed score for
every cutoff, including cutoffs used in a finite weighted average. -/
theorem odd_full_shadow_two_cutoff_bands {S : Finset ℕ} {q r C : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r) (he : Even (S.erase r).card)
    (hpos : ∀ p ∈ S, 0 < p) :
    let x := ∏ p ∈ S, p
    fullShadowLow S C = -shadowDivisorWeight ((S.erase r).erase q) (fun v =>
      (if r * v ≤ C ∧ C < q * (r * v) then 1 else 0) +
      (if C * (r * v) < x ∧ x ≤ C * (q * (r * v)) then 1 else 0)) := by
  let A := S.erase r
  let B := A.erase q
  let x := ∏ p ∈ S, p
  let low (u : ℕ) : ℚ := if u ≤ C then 1 else 0
  let J (u : ℕ) : ℚ := if u ≤ C ∧ C < q * u then 1 else 0
  let G (v : ℕ) : ℚ := if C * (r * v) < x ∧ x ≤ C * (q * (r * v)) then 1 else 0
  have hqpos := hpos q (Finset.mem_of_mem_erase hq)
  have hrpos := hpos r hr
  have hqprod : q * (∏ p ∈ B, p) = ∏ p ∈ A, p := Finset.mul_prod_erase A id hq
  have hprod : r * (q * ∏ p ∈ B, p) = x := by
    rw [hqprod]
    exact Finset.mul_prod_erase S id hr
  have hj (u : ℕ) : low u - low (q * u) = J u := cutoff_jump q u C hqpos
  have hpiv : fullShadowLow S C = shadowDivisorWeight B J -
      shadowDivisorWeight B (fun v => J (r * v)) := by
    change shadowDivisorWeight S low = _
    rw [shadow_divisor_weight_pivot hr, shadow_divisor_weight_pivot hq]
    simp only [shadowDivisorWeight, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [← hj, ← hj]
    rw [show r * (q * ∏ p ∈ t, p) = q * (r * ∏ p ∈ t, p) by ring]
    ring
  have href : shadowDivisorWeight B J = -shadowDivisorWeight B G := by
    rw [shadow_divisor_reverse B, show (-1 : ℚ) ^ B.card = -1 from erased_even_sign hq he,
      neg_one_mul, shadowDivisorWeight]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    let m := r * (∏ p ∈ t, p)
    let e := ∏ p ∈ B \ t, p
    have hsub := Finset.mem_powerset.mp ht
    have hm : 0 < m := Nat.mul_pos hrpos (Finset.prod_pos fun p hp =>
      hpos p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hp))))
    have hqm := Nat.mul_pos hqpos hm
    have hxe : x = m * (q * e) := by
      calc
        x = r * (q * ∏ p ∈ B, p) := hprod.symm
        _ = r * (q * (e * ∏ p ∈ t, p)) := by rw [Finset.prod_sdiff hsub]
        _ = _ := by dsimp only [m]; ring
    have ht₁ : C * m < x ↔ C < q * e := by
      rw [hxe, mul_comm C m]
      exact mul_lt_mul_iff_right₀ hm
    have ht₂ : x ≤ C * (q * m) ↔ e ≤ C := by
      rw [hxe, show m * (q * e) = e * (q * m) by ring]
      exact mul_le_mul_iff_left₀ hqm
    congr 1
    change (if e ≤ C ∧ C < q * e then (1 : ℚ) else 0) =
      (if C * m < x ∧ x ≤ C * (q * m) then 1 else 0)
    simp only [ht₁, ht₂, and_comm]
  change fullShadowLow S C = -shadowDivisorWeight B (fun v => J (r * v) + G v)
  rw [hpiv, href]
  simp only [shadowDivisorWeight, mul_add, Finset.sum_add_distrib]
  ring

/-- Reflect the second pivot onto the short reciprocal cofactor.
For ordered source labels, take `q` least and `r` greatest. -/
theorem odd_full_shadow_reciprocal_fold {S : Finset ℕ} {q r N : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r) (hq1 : 1 ≤ q) (he : Even (S.erase r).card)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N = -2 * shadowDivisorWeight ((S.erase r).erase q)
      (fun v => if r * v ≤ N ∧ N < q * (r * v) then 1 else 0) := by
  let A := S.erase r
  let B := A.erase q
  have hA : A.Nonempty := ⟨q, hq⟩
  have hneg : (-1 : ℚ) ^ B.card = -1 := erased_even_sign hq he
  have hprod : r * (q * ∏ p ∈ B, p) = ∏ p ∈ S, p := by
    have hqprod : q * (∏ p ∈ B, p) = ∏ p ∈ A, p := Finset.mul_prod_erase A id hq
    rw [hqprod]
    exact Finset.mul_prod_erase S id hr
  rw [odd_full_shadow_midpoint_peel hr hA he hL hU, fullShadowLow,
    shadow_divisor_weight_pivot hq, shadow_divisor_reverse B, hneg]
  rw [show (2 : ℚ) * (-1 * ∑ t ∈ B.powerset, (-1 : ℚ) ^ t.card *
      ((if (∏ p ∈ B \ t, p) ≤ N then 1 else 0) -
        (if q * (∏ p ∈ B \ t, p) ≤ N then 1 else 0))) =
      -2 * ∑ t ∈ B.powerset, (-1 : ℚ) ^ t.card *
      ((if (∏ p ∈ B \ t, p) ≤ N then 1 else 0) -
        (if q * (∏ p ∈ B \ t, p) ≤ N then 1 else 0)) by ring]
  unfold shadowDivisorWeight
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  let d := ∏ p ∈ t, p
  let e := ∏ p ∈ B \ t, p
  have hde : e * d = ∏ p ∈ B, p := Finset.prod_sdiff (Finset.mem_powerset.mp ht)
  have hp₁ : e * (q * (r * d)) = ∏ p ∈ S, p := by
    calc
      _ = r * (q * (e * d)) := by ring
      _ = _ := by rw [hde, hprod]
  have hp₂ : (q * e) * (r * d) = ∏ p ∈ S, p := by
    calc
      _ = r * (q * (e * d)) := by ring
      _ = _ := by rw [hde, hprod]
  have h₁ : e ≤ N ↔ N < q * (r * d) := square_product_cut (hp₁ ▸ hL) (hp₁ ▸ hU)
  have h₂ : q * e ≤ N ↔ N < r * d := square_product_cut (hp₂ ▸ hL) (hp₂ ▸ hU)
  congr 1
  change (if e ≤ N then (1 : ℚ) else 0) - (if q * e ≤ N then 1 else 0) =
    (if r * d ≤ N ∧ N < q * (r * d) then 1 else 0)
  simp only [h₁, h₂]
  by_cases hd : r * d ≤ N
  · by_cases ht' : N < q * (r * d) <;> simp [hd, ht', Nat.not_lt.mpr hd]
  · have hh := (lt_of_not_ge hd).trans_le (Nat.le_mul_of_pos_left (r * d) hq1)
    simp [hd, hh, lt_of_not_ge hd]

/-- If the greatest source times every unpeeled source exceeds the
midpoint, the only possible reciprocal divisor is the unit. -/
theorem odd_full_shadow_reciprocal_wall {S : Finset ℕ} {q r N : ℕ}
    (hr : r ∈ S) (hq : q ∈ S.erase r) (hq1 : 1 ≤ q) (hrN : r ≤ N)
    (he : Even (S.erase r).card)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1))
    (hwall : ∀ p ∈ (S.erase r).erase q, N < r * p)
    (hpos : ∀ p ∈ (S.erase r).erase q, 0 < p) :
    fullShadowLow S N = if N < q * r then -2 else 0 := by
  rw [odd_full_shadow_reciprocal_fold hr hq hq1 he hL hU, shadowDivisorWeight]
  let B := (S.erase r).erase q
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, one_mul, hrN, true_and]
    split <;> norm_num
  · intro t ht ht₀
    have hsub : t ⊆ B := Finset.mem_powerset.mp ht
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr ht₀
    have hlt : N < r * ∏ s ∈ t, s := (hwall p (hsub hp)).trans_le
      (Nat.mul_le_mul_left r (Nat.le_of_dvd (Finset.prod_pos fun s hs => hpos s (hsub hs))
        (Finset.dvd_prod_of_mem id hp)))
    simp only [not_le_of_gt hlt, false_and, ↓reduceIte, mul_zero]
  · simp

/-- Every smooth three-source row has its least source beyond the
wall from the two largest allowed factor labels. -/
theorem triprime_least_source_wall {q s r T N : ℕ}
    (hs : s ≤ T) (hr : r ≤ T) (hL : N * N < q * s * r) :
    N * N < q * (T * T) := by
  exact hL.trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left q (Nat.mul_le_mul hs hr))

/-- A separated smooth cutoff keeps the triprime credit at exactly
two on every cutoff in the support of the wave average. -/
theorem separated_triprime_full_shadow_credit {p q r T C : ℕ}
    (hp1 : 1 ≤ p) (hpq : p < q) (hqr : q < r) (hrT : r ≤ T) (hTC : T ≤ C)
    (hsep : C * T < p * q * r) : fullShadowLow {p, q, r} C = -2 := by
  have hqT := hqr.le.trans hrT
  have hpT := hpq.le.trans hqT
  have hpqC : C < p * q := lt_of_not_ge fun h =>
    (not_le_of_gt hsep) (Nat.mul_le_mul h hrT)
  have hprC : C < p * r := lt_of_not_ge fun h =>
    (not_le_of_gt hsep) (by simpa [mul_right_comm] using Nat.mul_le_mul h hqT)
  have hqrC : C < q * r := lt_of_not_ge fun h =>
    (not_le_of_gt hsep) (calc
      p * q * r = p * (q * r) := by ring
      _ ≤ T * C := Nat.mul_le_mul hpT h
      _ = C * T := Nat.mul_comm _ _)
  have hfull := hqrC.trans_le (Nat.le_mul_of_pos_left (q * r) hp1)
  have hp : p ∈ ({p, q, r} : Finset ℕ) := Finset.mem_insert_self _ _
  have hpe : p ∉ ({q, r} : Finset ℕ) := by
    simp [hpq.ne, (hpq.trans hqr).ne]
  unfold fullShadowLow
  rw [shadow_divisor_weight_pivot hp, Finset.erase_insert hpe, shadow_divisor_weight_double_hit hqr.ne.symm]
  simp only [Nat.mul_one, hp1.trans (hpT.trans hTC), hpT.trans hTC, hqT.trans hTC, hrT.trans hTC,
    not_le_of_gt hpqC, not_le_of_gt hprC, not_le_of_gt hqrC, not_le_of_gt hfull, ↓reduceIte]
  norm_num

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
