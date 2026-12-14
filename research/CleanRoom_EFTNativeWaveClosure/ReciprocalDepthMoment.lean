module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_remainder_identity)

/-- Each source appears in the same number of sets of a specified size. -/
theorem cofactor_face_source_sum (A : Finset ℕ) (f : ℕ → ℚ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ B ∈ A.powersetCard j, ∑ p ∈ B, f p =
      (((A.card - 1).choose (j - 1) : ℕ) : ℚ) * ∑ p ∈ A, f p := by
  have hcount (p : ℕ) (hp : p ∈ A) :
      ((A.powersetCard j).filter fun B => p ∈ B).card = (A.card - 1).choose (j - 1) := by
    simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset {p} A j (Finset.singleton_subset_iff.mpr hp)
        (by simpa using hj)
  calc
    _ = ∑ B ∈ A.powersetCard j, ∑ p ∈ A, if p ∈ B then f p else 0 := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
      exact (Finset.mem_powersetCard.mp hB).1
    _ = ∑ p ∈ A, ∑ B ∈ A.powersetCard j, if p ∈ B then f p else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount p hp]

/-- A capped sum of source sizes on sets of size `j` gives a lower bound for
the number and mass of small marked products at any depth at least `k`.
Source sizes and cutoff may be arbitrary rational coordinates. -/
theorem cofactor_depth_moment_floor {A : Finset ℕ} {f : ℕ → ℚ} {j k h : ℕ}
    {E T : ℚ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ A.card)
    (hT : ∑ p ∈ A, f p ≤ T) (hT0 : 0 ≤ T) (hgap : 0 ≤ E - (j : ℚ) * T / k) :
    (k.choose j : ℚ) * (E - (j : ℚ) * T / k) ^ (h + 1) ≤
      ∑ B ∈ A.powersetCard j, (max 0 (E - ∑ p ∈ B, f p)) ^ (h + 1) := by
  let S := A.powersetCard j
  let w := fun B : Finset ℕ => max 0 (E - ∑ p ∈ B, f p)
  let G := E - (j : ℚ) * T / k
  have hkn : 0 < k := lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) (le_trans hj hjk)
  have han : 0 < A.card := hkn.trans_le hk
  have hSr : (S.card : ℚ) = (A.card.choose j : ℚ) := by
    simp [S, Finset.card_powersetCard]
  have hS0 : 0 < (S.card : ℚ) := by
    rw [hSr]
    exact_mod_cast Nat.choose_pos (hjk.trans hk)
  have hc : (A.card : ℚ) * ((A.card - 1).choose (j - 1) : ℕ) = (S.card : ℚ) * j := by
    have hn := Nat.add_one_mul_choose_eq (A.card - 1) (j - 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt han), Nat.sub_add_cancel hj] at hn
    rw [hSr]
    exact_mod_cast hn
  have ham : (∑ B ∈ S, ∑ p ∈ B, f p) ≤ (S.card : ℚ) * ((j : ℚ) * T / k) := by
    rw [show S = A.powersetCard j from rfl, cofactor_face_source_sum A f hj]
    have hprev : (0 : ℚ) ≤ ((A.card - 1).choose (j - 1) : ℕ) := by positivity
    apply (mul_le_mul_of_nonneg_left hT hprev).trans
    rw [show (((A.card - 1).choose (j - 1) : ℕ) : ℚ) = (S.card : ℚ) * j / A.card from
      (eq_div_iff (by positivity : (A.card : ℚ) ≠ 0)).mpr (by rwa [mul_comm])]
    have hnt := mul_le_mul_of_nonneg_left (show (k : ℚ) ≤ A.card by exact_mod_cast hk)
      (show 0 ≤ (S.card : ℚ) * j * T by positivity)
    calc
      _ = ((S.card : ℚ) * j * T) / A.card := by ring
      _ ≤ ((S.card : ℚ) * j * T) / k :=
        (div_le_div_iff₀ (by exact_mod_cast han) (by exact_mod_cast hkn)).mpr hnt
      _ = _ := by ring
  have hmean : (S.card : ℚ) * G ≤ ∑ B ∈ S, w B := by
    calc
      _ ≤ (S.card : ℚ) * E - ∑ B ∈ S, ∑ p ∈ B, f p := by
        unfold G
        linarith
      _ = ∑ B ∈ S, (E - ∑ p ∈ B, f p) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_right _ _
  have hcmono : (k.choose j : ℚ) ≤ (S.card : ℚ) := by
    rw [hSr]
    exact_mod_cast Nat.choose_le_choose j hk
  have hpow : 0 ≤ G ^ (h + 1) := pow_nonneg hgap _
  have hJ := pow_sum_div_card_le_sum_pow (s := S) (f := w) (fun _ _ => le_max_left _ _) h
  calc
    _ ≤ (S.card : ℚ) * G ^ (h + 1) := mul_le_mul_of_nonneg_right hcmono hpow
    _ = ((S.card : ℚ) * G) ^ (h + 1) / (S.card : ℚ) ^ h := by
      rw [mul_pow, pow_succ (S.card : ℚ)]
      field_simp
    _ ≤ (∑ B ∈ S, w B) ^ (h + 1) / (S.card : ℚ) ^ h := by
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hS0.le hgap) hmean _) (by positivity)
    _ ≤ _ := hJ

theorem cofactor_signed_rank_truncation {A : Finset ℕ} {f : ℕ → ℚ} {j k h : ℕ}
    {E T : ℚ} (hj : 1 ≤ j) (hjk : j ≤ k) (hT : ∑ p ∈ A, f p ≤ T) (hT0 : 0 ≤ T)
    (hgap : 0 < E - (j : ℚ) * T / k) :
    let G := E - (j : ℚ) * T / k
    let charge := (∑ B ∈ A.powersetCard j, (max 0 (E - ∑ p ∈ B, f p)) ^ (h + 1)) /
      ((k.choose j : ℚ) * G ^ (h + 1))
    (if A.card < k ∨ 0 ≤ (-1 : ℚ) ^ A.card then (-1 : ℚ) ^ A.card else 0) - charge ≤
      (-1 : ℚ) ^ A.card := by
  let G := E - (j : ℚ) * T / k
  let denom := (k.choose j : ℚ) * G ^ (h + 1)
  let numer := ∑ B ∈ A.powersetCard j, (max 0 (E - ∑ p ∈ B, f p)) ^ (h + 1)
  have hchoose : 0 < (k.choose j : ℚ) := by exact_mod_cast Nat.choose_pos hjk
  have hd : 0 < denom := mul_pos hchoose (pow_pos hgap _)
  have hn : 0 ≤ numer := Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _
  change (if A.card < k ∨ 0 ≤ (-1 : ℚ) ^ A.card then (-1 : ℚ) ^ A.card else 0) -
    numer / denom ≤ _
  split_ifs with hkeep
  · exact sub_le_self _ (div_nonneg hn hd.le)
  · have hpay : 1 ≤ numer / denom := by
      rw [le_div_iff₀ hd, one_mul]
      have hrank : k ≤ A.card := le_of_not_gt fun h => hkeep (Or.inl h)
      exact cofactor_depth_moment_floor hj hjk hrank hT hT0 hgap.le
    have hnorm : |(-1 : ℚ) ^ A.card| ≤ 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    linarith [(abs_le.mp hnorm).1]

/-- The marked subset determines the lifted pulse, the zero remainder, and
the complete complementary factor at the same numbered wave address. -/
theorem cofactor_face_flicker {A B : Finset ℕ} {W t r x m : ℕ}
    (hB : B ⊆ A) (hA : ∀ p ∈ A, p.Prime) (hm : 0 < m) (hx : 0 < x)
    (hw : x = W * t + r) (hp : x = m * (∏ p ∈ A, p)) :
    let d := ∏ p ∈ B, p
    bPulse (m * d) (W * t) r = 1 ∧ x / (m * d) = (∏ p ∈ A \ B, p) ∧ x % (m * d) = 0 := by
  dsimp only
  let d := ∏ p ∈ B, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hA p (hB hp)).pos
  have he : x = (m * d) * (∏ p ∈ A \ B, p) := by
    rw [hp, mul_assoc, mul_comm d, Finset.prod_sdiff hB]
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  have hv : m * d ∣ x := ⟨_, he⟩
  refine ⟨(bPulse_eq_one_iff_dvd hmd (by rw [← hw]; exact hx)).mpr (hw ▸ hv), ?_,
    Nat.mod_eq_zero_of_dvd hv⟩
  rw [he, Nat.mul_div_cancel_left _ hmd]

theorem cofactor_face_product_unique {A B C : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (hB : B ⊆ A) (hC : C ⊆ A) (hprod : (∏ p ∈ B, p) = ∏ p ∈ C, p) : B = C := by
  have h := congrArg Nat.primeFactors hprod
  simpa only [Nat.primeFactors_prod (fun p hp => hA p (hB hp)),
    Nat.primeFactors_prod (fun p hp => hA p (hC hp))] using h

/-- The cofactor mask is a mixed-radix lift of the marked subset pullback. -/
theorem cofactor_face_mask_lift {A B : Finset ℕ} {m e : ℕ} (hB : B ⊆ A)
    (hA : ∀ p ∈ A, p.Prime) (hm : 0 < m) (he : 0 < e) (Y : ℕ) :
    let d := m * (∏ p ∈ B, p)
    (e * d) * ((Y / d) / e) + (Y % d + d * ((Y / d) % e)) = Y ∧
      Y % d + d * ((Y / d) % e) < e * d := by
  exact lifted_quotient_remainder_identity Y _ e
    (Nat.mul_pos hm (Finset.prod_pos fun p hp => (hA p (hB hp)).pos)) he

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
