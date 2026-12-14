module

public import ReciprocalPivotPairs
public import QuintetPhysicalDebit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The short read through degree two below the third-source birth. -/
theorem rough_short_shadow_pairs {A : Finset ℕ} {Z B : ℕ}
    (hB : 1 ≤ B) (hZ : B < (Z + 1) ^ 3) (hbank : ∀ p ∈ A, Z < p) :
    fullShadowLow A B =
      1 - ((A.filter (fun p => p ≤ B)).card : ℚ) + ((shortQuintetPairs A B).card : ℚ) := by
  let F (x : ℕ) : ℚ := if x ≤ B then 1 else 0
  have hunit : (∑ t ∈ A.powerset, if t = ∅ then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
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
  have hpair :
      (∑ t ∈ A.powerset, if t.card = 2 then F (∏ p ∈ t, p) else 0) =
        ((shortQuintetPairs A B).card : ℚ) := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    unfold F shortQuintetPairs
    rw [← Finset.sum_filter]
    simp
  unfold fullShadowLow shadowDivisorWeight
  rw [← hunit, ← hsingle, ← hpair, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases he : t = ∅
  · subst t
    simp [F, hB]
  by_cases hc1 : t.card = 1
  · by_cases hv : (∏ p ∈ t, p) ≤ B <;> simp [F, he, hc1, hv]
  by_cases hc2 : t.card = 2
  · by_cases hv : (∏ p ∈ t, p) ≤ B <;> simp [F, he, hc2, hv]
  have hpos : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hthree : 3 ≤ t.card := by
    by_contra! h
    interval_cases ht' : t.card <;> simp_all
  have hmul : (Z + 1) ^ t.card ≤ ∏ p ∈ t, p := by
    simpa using Finset.prod_le_prod (s := t) (f := fun _ => Z + 1) (g := id)
      (fun p hp => Nat.succ_le_of_lt (hbank p (Finset.mem_powerset.mp ht hp)))
  have hlarge : B < ∏ p ∈ t, p :=
    hZ.trans_le ((Nat.pow_le_pow_right (Nat.succ_pos Z) hthree).trans hmul)
  simp [F, he, hc1, hc2, not_le_of_gt hlarge]

/-- The short vertices whose product with the distinguished short vertex
exceeds the quotient cutoff. -/
def reciprocalLongStar (A : Finset ℕ) (B r : ℕ) : Finset ℕ :=
  ((A.filter fun p => p ≤ B).erase r).filter fun p => B < r * p

private theorem short_star_credit {A : Finset ℕ} {B r : ℕ}
    (hr : r ∈ A) (hrB : r ≤ B) :
    (A.filter (fun p => p ≤ B)).card ≤
      1 + (shortQuintetPairs A B).card + (reciprocalLongStar A B r).card := by
  let C := A.filter fun p => p ≤ B
  let S := (C.erase r).filter fun p => r * p ≤ B
  let face (p : ℕ) := insert r ({p} : Finset ℕ)
  have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hr, hrB⟩
  have injective : Set.InjOn face S := by
    intro p hp s hs heq
    have hp' : r ∉ ({p} : Finset ℕ) := by
      simpa only [Finset.mem_singleton] using
        Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
    have hs' : r ∉ ({s} : Finset ℕ) := by
      simpa only [Finset.mem_singleton] using
        Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
    have hd := congrArg (fun t : Finset ℕ => t.erase r) heq
    simp only [face, Finset.erase_insert hp', Finset.erase_insert hs', Finset.singleton_inj] at hd
    exact hd
  have hsub : S.image face ⊆ shortQuintetPairs A B := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp', hmul⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpne, hpC⟩ := Finset.mem_erase.mp hp'
    have hnot : r ∉ ({p} : Finset ℕ) := by simpa using Ne.symm hpne
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hpC).1⟩
    · simp [face, Finset.card_insert_of_notMem hnot]
    · simpa [face, Finset.prod_insert hnot] using hmul
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn injective] at hcard
  have hsplit : S.card + (reciprocalLongStar A B r).card = (C.erase r).card := by
    simpa only [S, reciprocalLongStar, C, not_le] using
      Finset.card_filter_add_card_filter_not (s := C.erase r) (p := fun p => r * p ≤ B)
  change C.card ≤ _
  rw [← Finset.card_erase_add_one hrC, ← hsplit]
  linarith

/-- Short pairs through one distinguished vertex pay the corresponding
singleton signs. Only its pairs beyond the cutoff can give a positive debit. -/
theorem reciprocal_cubic_star_bound {A : Finset ℕ} {q N Z r : ℕ}
    (hA : A.Nonempty) (hq : 0 < q) (hqN : q ≤ N)
    (hbank : ∀ p ∈ A, Z < p) (hcap : N < q * (Z + 1) ^ 3)
    (hlo : N * N < q * (∏ p ∈ A, p))
    (hhi : q * (∏ p ∈ A, p) < (N + 1) * (N + 1))
    (hr : r ∈ A) (hrB : r ≤ N / q) :
    pairedFrontierRead A N ≤ 2 * ((reciprocalLongStar A (N / q) r).card : ℚ) := by
  have hB : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hqN)
  have hZ : N / q < (Z + 1) ^ 3 := by
    apply lt_of_not_ge
    intro hb
    exact (not_le_of_gt hcap) (by
      simpa only [mul_comm q ((Z + 1) ^ 3)] using (Nat.le_div_iff_mul_le hq).mp hb)
  rw [reciprocal_pivot_short_fold hA hq hlo hhi, rough_short_shadow_pairs hB hZ hbank]
  let phase : ℚ := (-1 : ℚ) ^ A.card
  let L := (reciprocalLongStar A (N / q) r).card
  let C := (A.filter fun p => p ≤ N / q).card
  let S := (shortQuintetPairs A (N / q)).card
  change -(1 + phase) * (1 - (C : ℚ) + S) ≤ 2 * (L : ℚ)
  have hphase : |phase| = 1 := by simp [phase, abs_pow]
  have hp0 : 0 ≤ 1 + phase := by linarith only [neg_abs_le phase, hphase]
  have hp2 : 1 + phase ≤ 2 := by linarith only [le_abs_self phase, hphase]
  have hcount : (C : ℚ) ≤ 1 + S + L := by exact_mod_cast short_star_credit hr hrB
  calc
    -(1 + phase) * (1 - (C : ℚ) + S) = (1 + phase) * ((C : ℚ) - 1 - S) := by ring
    _ ≤ (1 + phase) * (L : ℚ) := mul_le_mul_of_nonneg_left (by linarith only [hcount]) hp0
    _ ≤ 2 * (L : ℚ) := mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg L)

/-- Short singleton gates and one long product place the cofactor inside
the same physical reciprocal clip. -/
theorem reciprocal_cubic_star_modulus {q p r N : ℕ} (hq : 0 < q)
    (hp : p ≤ N / q) (hr : r ≤ N / q) (hlong : N / q < p * r) :
    N < q * (p * r) ∧ q * (q * (p * r)) ≤ N * N := by
  have hp' := (Nat.le_div_iff_mul_le hq).mp hp
  have hr' := (Nat.le_div_iff_mul_le hq).mp hr
  constructor
  · apply Nat.lt_of_not_ge
    intro h
    exact (not_le_of_gt hlong) ((Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm]))
  · calc
      q * (q * (p * r)) = (p * q) * (r * q) := by ac_rfl
      _ ≤ N * N := Nat.mul_le_mul hp' hr'

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
