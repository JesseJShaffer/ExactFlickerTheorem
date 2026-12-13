module

public import VaughanTypeTwoCarry

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

private theorem wide_axis_of_order {B q a c : ℚ}
    (hB : B ≤ 199 / 200) (hK : 501 / 500 ≤ B + q)
    (hq : q ≤ 1 / 5) (ha : 1 / 25 ≤ a) (hac : a ≤ c)
    (hM : B + q + a + c ≤ 30363 / 25000) :
    (B ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + B / 4) ∨
    (B + a ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + (B + a) / 4) ∨
    (B + c ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + (B + c) / 4) := by
  by_cases hlarge : B + c ≤ 999 / 1000
  · exact Or.inr (Or.inr ⟨hlarge, by linarith⟩)
  by_cases hsmall : B + a ≤ 999 / 1000
  · exact Or.inr (Or.inl ⟨hsmall, by linarith [lt_of_not_ge hlarge]⟩)
  · refine Or.inl ⟨by linarith, ?_⟩
    by_contra! h
    linarith [lt_of_not_ge hsmall, lt_of_not_ge hlarge]

/-- The triangular branch with a reserve of one ten-thousandth covers
the entire marked bank through exponent 1.21452. -/
theorem vaughan_wide_triangular_axis {B q a c : ℚ}
    (hB : B ≤ 199 / 200) (hK : 501 / 500 ≤ B + q)
    (hq : q ≤ 1 / 5) (ha : 1 / 25 ≤ a) (hc : 1 / 20 ≤ c)
    (hM : B + q + a + c ≤ 30363 / 25000) :
    (B ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + B / 4) ∨
    (B + a ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + (B + a) / 4) ∨
    (B + c ≤ 999 / 1000 ∧ B + q + a + c ≤ 9979 / 10000 + (B + c) / 4) := by
  rcases le_total a c with hac | hca
  · exact wide_axis_of_order hB hK hq ha hac hM
  · rcases wide_axis_of_order hB hK hq (by linarith : (1 : ℚ) / 25 ≤ c)
        hca (by linarith : B + q + c + a ≤ 30363 / 25000) with h | h | h
    · exact Or.inl ⟨h.1, by linarith [h.2]⟩
    · exact Or.inr (Or.inr ⟨h.1, by linarith [h.2]⟩)
    · exact Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩)

/-- Increasing the long factor increases the total exponent allowed by any
branch whose short-axis slope is at least negative one. -/
theorem vaughan_total_axis_monotone {c slope p P : ℚ}
    (hs : -1 ≤ slope) (hp : p ≤ P) :
    p + (c + slope * p) ≤ P + (c + slope * P) := by
  nlinarith [mul_nonneg (show 0 ≤ 1 + slope by linarith) (sub_nonneg.mpr hp)]

/-- The three positive flags of the signed quintet use one common long
factor. The square gate supplies the clipped complement for the last two. -/
theorem positive_quintet_common_axis {N q r a b p x : ℕ}
    (hra : r ≤ a) (hab : a ≤ b) (hbp : b ≤ p)
    (hx : x = q * r * a * b * p)
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1))
    (hf : (N < q * a * b ∧ a * b ≤ N) ∨ N < q * r * b ∨ N < q * r * a) :
    N < q * (a * b) ∧ a * b ≤ N := by
  rcases hf with h | h | h
  · exact ⟨by simpa only [mul_assoc] using h.1, h.2⟩
  · have hprod : x = (q * r * b) * (a * p) := by rw [hx]; ring
    have hc := (square_shell_cofactor_gate (hprod ▸ hlo) (hprod ▸ hhi)).mpr h
    have hqrab := Nat.mul_le_mul_right b (Nat.mul_le_mul_left q hra)
    refine ⟨?_, (Nat.mul_le_mul_left a hbp).trans hc⟩
    simpa only [mul_assoc] using h.trans_le hqrab
  · have hprod : x = (q * r * a) * (b * p) := by rw [hx]; ring
    have hc := (square_shell_cofactor_gate (hprod ▸ hlo) (hprod ▸ hhi)).mpr h
    have hrb : r ≤ b := hra.trans hab
    have hupper : q * r * a ≤ q * (a * b) := by
      rw [mul_assoc q r a, mul_comm r a]
      exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left a hrb)
    exact ⟨h.trans_le hupper, (Nat.mul_le_mul hab hbp).trans hc⟩

/-- Every divisor in the common prefix fits the short coordinate of either
signed row while the long coordinate remains fixed. -/
theorem signed_quintet_common_prefix {q r D d : ℕ}
    (hq : 0 < q) (hr : 1 ≤ r) (hd : d ≤ D / (q * r)) :
    q * d ≤ D ∧ q * r * d ≤ D := by
  have hqr : 0 < q * r := Nat.mul_pos hq hr
  have hmul : d * (q * r) ≤ D := (Nat.le_div_iff_mul_le hqr).mp hd
  have hshort : q * d ≤ q * r * d :=
    Nat.mul_le_mul_right d (by simpa only [mul_one] using Nat.mul_le_mul_left q hr)
  have hpos : q * r * d ≤ D := by simpa only [Nat.mul_comm (q * r) d] using hmul
  exact ⟨hshort.trans hpos, hpos⟩

/-- After the least owner is erased, a marked divisor below the cutoff
has at most one label if every pair of remaining sources exceeds it. -/
theorem vaughan_crossing_rank_one {S U : Finset ℕ} {T : ℕ}
    (hU : U ⊆ S) (hpos : ∀ p ∈ S, 1 ≤ p)
    (hpair : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → T < r * s)
    (hclip : (∏ p ∈ U, p) ≤ T) : U.card ≤ 1 := by
  by_contra! h
  obtain ⟨r, hr, s, hs, hne⟩ := Finset.one_lt_card.mp h
  have hsub : ({r, s} : Finset ℕ) ⊆ U := by
    intro p hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · exact heq.symm ▸ hr
    · exact (Finset.mem_singleton.mp hp).symm ▸ hs
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p) hsub
    (fun p hp _ => hpos p (hU hp))
  rw [Finset.prod_pair hne] at hprod
  exact (not_le_of_gt (hpair r (hU hr) s (hU hs) hne)) (hprod.trans hclip)

/-- When the marked divisor stays on the attached axis, adding any finite
set of fixed long factors preserves the initial interval for the owner fold. -/
theorem vaughan_fixed_axis_prefix_union {ι : Type*} (S : Finset ι)
    (cap attached : ι → ℕ) {T a : ℕ} (ha : 0 < a)
    (hpos : ∀ i ∈ S, 0 < attached i) :
    a ≤ max T (S.sup (fun i => cap i / attached i)) ↔
      a ≤ T ∨ ∃ i ∈ S, attached i * a ≤ cap i := by
  rw [le_max_iff, Finset.le_sup_iff (show (⊥ : ℕ) < a from ha)]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by simpa only [Nat.mul_comm a (attached i)] using
      (Nat.le_div_iff_mul_le (hpos i hi)).mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (Nat.le_div_iff_mul_le (hpos i hi)).mpr
      (by simpa only [Nat.mul_comm a (attached i)] using h)⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

