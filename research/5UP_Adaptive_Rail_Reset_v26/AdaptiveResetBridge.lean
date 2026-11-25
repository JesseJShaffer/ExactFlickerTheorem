import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

/-- Physical depth in the original strict extremis carrier. -/
def extremisDepth (W a : ℕ) : ℕ := min a (W - 1 - a)

theorem extremis_depth_iff {W a Δ : ℕ} (hΔ : 0 < Δ) :
    Δ ≤ extremisDepth W a ↔ Δ ≤ a ∧ a + Δ < W := by
  unfold extremisDepth
  rw [le_min_iff]
  constructor
  · intro h
    exact ⟨h.1, by have hh := h.2; lia⟩
  · intro h
    exact ⟨h.1, by have hh := h.2; lia⟩

theorem extremis_depth_promotion_mono {W W' a : ℕ} (h : W ≤ W') :
    extremisDepth W a ≤ extremisDepth W' a := by
  unfold extremisDepth
  apply min_le_min (le_refl a)
  lia

/-- A retained old address is in the left half after sufficient promotion. -/
theorem promoted_old_depth_eq_address {W W' a : ℕ}
    (ha : a < W) (hW : 2 * W - 1 ≤ W') :
    extremisDepth W' a = a := by
  unfold extremisDepth
  apply min_eq_left
  lia

/-- Transport an actual prime-pair witness, not an assumed renewal property. -/
theorem ratchet_of_depth_witness {H W Δ s a i : ℕ}
    (hW : W ≤ H) (hs : 2 * (s + 1) ≤ Δ) (ha : a = 3 + 2 * i)
    (hd : Δ ≤ extremisDepth W a) (hhalf : a ≤ (H + 2 + 2 * s) / 2)
    (hp : Nat.Prime a) (hq : Nat.Prime (H + 2 + 2 * s - a)) :
    ∃ j : ℕ, 2 * j + 1 ≤ H ∧
      ratchetForwardLower s j ≤ (H + 2 + 2 * s) / 2 ∧
      Nat.Prime (ratchetForwardLower s j) ∧
      Nat.Prime (ratchetPinnedUpper H j) := by
  have hΔ : 0 < Δ := by lia
  have hc := (extremis_depth_iff hΔ).mp hd
  have hsi : s ≤ i := by have hh := hc.1; lia
  let j := i - s
  have hj : s + j = i := by dsimp [j]; lia
  have hb : 2 * j + 1 ≤ H := by have hh := hc.2; lia
  have hl : ratchetForwardLower s j = a := by
    unfold ratchetForwardLower
    lia
  have hu : ratchetPinnedUpper H j = H + 2 + 2 * s - a := by
    have hsum := ratchet_forward_sum_eq (s := s) hb
    rw [hl] at hsum
    lia
  exact ⟨j, hb, hl.symm ▸ hhalf, hl.symm ▸ hp, hu.symm ▸ hq⟩

#print axioms extremis_depth_iff
#print axioms extremis_depth_promotion_mono
#print axioms promoted_old_depth_eq_address
#print axioms ratchet_of_depth_witness

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
