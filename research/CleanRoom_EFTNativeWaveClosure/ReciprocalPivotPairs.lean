module

public import PivotDensityBalance
public import OrderedPrefixMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The signed mass of the balanced faces is the negative sum of the
two complementary short reads at the actual quotient threshold. -/
theorem reciprocal_pivot_short_fold {A : Finset ℕ} {q N : ℕ}
    (hA : A.Nonempty) (hq : 0 < q)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead A N = -(1 + (-1 : ℚ) ^ A.card) * fullShadowLow A (N / q) := by
  let low (d : ℕ) : ℚ := if d ≤ N / q then 1 else 0
  let sign (t : Finset ℕ) : ℚ := (-1 : ℚ) ^ t.card
  let revRead := ∑ t ∈ A.powerset, sign t * low (∏ p ∈ A \ t, p)
  have hcut (d : ℕ) : d ≤ N / q ↔ q * d ≤ N := by
    rw [Nat.le_div_iff_mul_le hq, mul_comm d q]
  have hgate (t : Finset ℕ) (ht : t ⊆ A) :
      (∏ p ∈ A \ t, p) ≤ N ↔ ¬ (∏ p ∈ t, p) ≤ N / q := by
    have hprod : (q * ∏ p ∈ t, p) * (∏ p ∈ A \ t, p) = q * (∏ p ∈ A, p) := by
      rw [mul_assoc, mul_comm (∏ p ∈ t, p), Finset.prod_sdiff ht]
    rw [square_shell_cofactor_gate (hprod.symm ▸ hlo) (hprod.symm ▸ hhi), hcut]
    exact lt_iff_not_ge
  have hzero : (∑ t ∈ A.powerset, sign t) = 0 := by
    simpa only [shadowDivisorWeight, sign, mul_one] using shadow_constant_zero hA 1
  have hread : pairedFrontierRead A N = (∑ t ∈ A.powerset, sign t) -
      fullShadowLow A (N / q) - revRead := by
    unfold pairedFrontierRead fullShadowLow shadowDivisorWeight revRead
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsub := Finset.mem_powerset.mp ht
    have hflip := hgate (A \ t) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hsub] at hflip
    simp only [hgate t hsub, hflip]
    by_cases hd : (∏ p ∈ t, p) ≤ N / q
    · by_cases he : (∏ p ∈ A \ t, p) ≤ N / q
      · have heN := he.trans (Nat.div_le_self _ _)
        exact False.elim ((hgate t hsub).mp heN hd)
      · simp [sign, low, hd, he]
    · by_cases he : (∏ p ∈ A \ t, p) ≤ N / q <;> simp [sign, low, hd, he]
  have hrev : fullShadowLow A (N / q) = (-1 : ℚ) ^ A.card * revRead :=
    shadow_divisor_reverse A low
  have hsq : (-1 : ℚ) ^ A.card * (-1 : ℚ) ^ A.card = 1 := by
    rw [← mul_pow]
    norm_num
  have hcomp : revRead = (-1 : ℚ) ^ A.card * fullShadowLow A (N / q) := by
    rw [hrev, ← mul_assoc, hsq, one_mul]
  rw [hread, hzero, hcomp]
  ring

/-- A short divisor below the next two-source birth has empty or
singleton support. -/
theorem rough_short_shadow_singletons {A : Finset ℕ} {Z B : ℕ}
    (hB : 1 ≤ B) (hZ : B < (Z + 1) ^ 2) (hbank : ∀ p ∈ A, Z < p) :
    fullShadowLow A B = 1 - ((A.filter (fun p => p ≤ B)).card : ℚ) := by
  let F (x : ℕ) : ℚ := if x ≤ B then 1 else 0
  have hsingle :
      (∑ t ∈ A.powerset, if t.card = 1 then F (∏ p ∈ t, p) else 0) =
        ((A.filter (fun p => p ≤ B)).card : ℚ) := calc
    _ = ∑ p ∈ A, F p := by
      rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one, Finset.sum_map]
      simp
    _ = _ := by
      unfold F
      rw [← Finset.sum_filter]
      simp
  have hunit : (∑ t ∈ A.powerset, if t = ∅ then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
  unfold fullShadowLow shadowDivisorWeight
  rw [← hunit, ← hsingle, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases he : t = ∅
  · subst t
    simp [hB]
  by_cases hc : t.card = 1
  · by_cases hv : (∏ p ∈ t, p) ≤ B <;> simp [F, he, hc, hv]
  have htwo : 2 ≤ t.card := by
    rcases Nat.lt_or_ge t.card 2 with h | h
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      exact False.elim (hc (Nat.le_antisymm (Nat.le_of_lt_succ h) hpos))
    · exact h
  have hmul : (Z + 1) ^ t.card ≤ ∏ p ∈ t, p := by
    simpa using Finset.prod_le_prod (s := t) (f := fun _ => Z + 1) (g := id)
      (fun p hp => Nat.succ_le_of_lt (hbank p (Finset.mem_powerset.mp ht hp)))
  have hlarge : B < ∏ p ∈ t, p :=
    hZ.trans_le ((Nat.pow_le_pow_right (Nat.succ_pos Z) htwo).trans hmul)
  simp [he, hc, not_le_of_gt hlarge]

/-- The complete pivot score is bounded by the catalog of ordered
distinct short pairs at the same physical address. -/
theorem reciprocal_pivot_short_pair_bound {A : Finset ℕ} {q N Z : ℕ}
    (hA : A.Nonempty) (hq : 0 < q) (hqN : q ≤ N)
    (hbank : ∀ p ∈ A, Z < p) (hcut : N < q * (Z + 1) ^ 2)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1)) :
    pairedFrontierRead A N ≤
      (((A.filter (fun p => p ≤ N / q)).offDiag).card : ℚ) := by
  have hB : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hqN)
  have hZ : N / q < (Z + 1) ^ 2 := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hcut) (by
      simpa only [mul_comm q ((Z + 1) ^ 2)] using (Nat.le_div_iff_mul_le hq).mp h)
  rw [reciprocal_pivot_short_fold hA hq hlo hhi, rough_short_shadow_singletons hB hZ hbank]
  let r := (A.filter (fun p => p ≤ N / q)).card
  let phase : ℚ := (-1 : ℚ) ^ A.card
  change -(1 + phase) * (1 - (r : ℚ)) ≤ _
  have hphase : |phase| = 1 := by simp [phase, abs_pow]
  have hp0 : 0 ≤ 1 + phase := by linarith only [neg_abs_le phase, hphase]
  have hp2 : 1 + phase ≤ 2 := by linarith only [le_abs_self phase, hphase]
  by_cases hr : r ≤ 1
  · have hpos : 0 ≤ 1 - (r : ℚ) := sub_nonneg.mpr (by exact_mod_cast hr)
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0) hpos).trans
      (Nat.cast_nonneg _)
  have hr2 : 2 ≤ r := Nat.lt_of_not_ge hr
  have hr2q : (2 : ℚ) ≤ r := by exact_mod_cast hr2
  rw [Finset.offDiag_card]
  change _ ≤ ((r * r - r : ℕ) : ℚ)
  rw [Nat.cast_sub (Nat.le_mul_self r), Nat.cast_mul]
  calc
    -(1 + phase) * (1 - (r : ℚ)) = (1 + phase) * ((r : ℚ) - 1) := by ring
    _ ≤ 2 * ((r : ℚ) - 1) := mul_le_mul_of_nonneg_right hp2 (by linarith only [hr2q])
    _ ≤ (r : ℚ) * r - r := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr2q)
        (show 0 ≤ (r : ℚ) - 1 by linarith only [hr2q])]

/-- A placed short pair crosses the lower product gate and keeps the
exact upper modulus relation used by the long pivot axis. -/
theorem reciprocal_short_pair_product_gates {q p r Z N : ℕ} (hq : 0 < q)
    (hp : p ≤ N / q) (hr : r ≤ N / q) (hpZ : Z < p) (hrZ : Z < r)
    (hcut : N < q * (Z + 1) ^ 2) :
    N < q * p * r ∧ q * (q * p * r) ≤ N * N := by
  have hp' : q * p ≤ N := by simpa only [mul_comm q p] using (Nat.le_div_iff_mul_le hq).mp hp
  have hr' : q * r ≤ N := by simpa only [mul_comm q r] using (Nat.le_div_iff_mul_le hq).mp hr
  constructor
  · calc
      N < q * (Z + 1) ^ 2 := hcut
      _ ≤ q * p * r := by
        rw [pow_two, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hpZ hrZ)
  · calc
      q * (q * p * r) = (q * p) * (q * r) := by ac_rfl
      _ ≤ N * N := Nat.mul_le_mul hp' hr'

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
