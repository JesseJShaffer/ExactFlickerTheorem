module

public import CoupledDepthPairBound

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The long axis contains the pivot and every placed label apart from the peeled source. -/
def attachedPeelAxis (q : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ :=
  q * ∏ a ∈ S.erase p, a

/-- Peel labels whose attached axis lies below the common carry cap. -/
def peelUnderAnchor (A q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => attachedPeelAxis q S p ≤ A

theorem attached_peel_axis_product {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (q : ℕ) :
    attachedPeelAxis q S p * p = q * ∏ a ∈ S, a := by
  simp only [attachedPeelAxis, mul_assoc, Finset.prod_erase_mul _ _ hp]

/-- The least feasible peel maximizes the long axis for the same physical product. -/
theorem least_peel_maximizes_axis {A q p : ℕ} {S : Finset ℕ}
    (hp : p ∈ peelUnderAnchor A q S)
    (hmin : ∀ z ∈ peelUnderAnchor A q S, p ≤ z) (hpos : 0 < p) :
    ∀ z ∈ peelUnderAnchor A q S, attachedPeelAxis q S z ≤ attachedPeelAxis q S p := by
  intro z hz
  have hprod := attached_peel_axis_product (Finset.mem_filter.mp hp).1 q
  have hprod' := attached_peel_axis_product (Finset.mem_filter.mp hz).1 q
  apply Nat.le_of_not_gt
  intro hgt
  have hlt : attachedPeelAxis q S p * p < attachedPeelAxis q S z * z :=
    (Nat.mul_lt_mul_of_pos_right hgt hpos).trans_le (Nat.mul_le_mul_left _ (hmin z hz))
  rw [hprod, hprod'] at hlt
  exact (Nat.lt_irrefl _) hlt

/-- Any attached label either exceeds the peeled source or is too small
to be peeled under the same cap. -/
theorem least_peel_attached_interval {A q p : ℕ} {S : Finset ℕ}
    (hmin : ∀ z ∈ peelUnderAnchor A q S, p ≤ z)
    {r : ℕ} (hr : r ∈ S.erase p) (hrpos : 0 < r) :
    p < r ∨ A * r < q * ∏ z ∈ S, z := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
  by_cases h : p < r
  · exact Or.inl h
  · have hrp : r < p := lt_of_le_of_ne (le_of_not_gt h) hne
    have hout : A < attachedPeelAxis q S r := by
      apply Nat.lt_of_not_ge
      intro hrA
      exact (not_lt_of_ge (hmin r (Finset.mem_filter.mpr ⟨hmem, hrA⟩))) hrp
    exact Or.inr ((Nat.mul_lt_mul_of_pos_right hout hrpos).trans_eq
      (attached_peel_axis_product hmem q))

/-- The chosen peel keeps the quotient and the lifted remainder on the same address. -/
theorem attached_peel_lifted_read {S : Finset ℕ} {p q b : ℕ} (hp : p ∈ S)
    (hd : 0 < ∏ a ∈ S, a) (hq : 0 < q) (hb : 0 < b) (x : ℕ) :
    x / (attachedPeelAxis q S p * (p * b)) = (x / (q * ∏ a ∈ S, a)) / b ∧
    x % (attachedPeelAxis q S p * (p * b)) =
      x % (q * ∏ a ∈ S, a) + (q * ∏ a ∈ S, a) * ((x / (q * ∏ a ∈ S, a)) % b) := by
  have hprod : p * (∏ a ∈ S.erase p, a) = ∏ a ∈ S, a := by
    rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact pivot_exchange_lifted_read hprod hd hq hb x

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
