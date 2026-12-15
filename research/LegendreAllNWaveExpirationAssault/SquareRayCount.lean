import SquareRayWidth
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def rayBlocks (N W R A B : ℕ) (S : Finset ℕ) (v : ℕ × ℕ) :=
  S.filter fun i => rayCell N W R (A+B*i) v.1 v.2

def slowBlocks (N W R A B L T : ℕ) (S : Finset ℕ) :=
  ((Icc 1 L) ×ˢ (Icc 0 (L*W*T^2))).biUnion (rayBlocks N W R A B S)

theorem ray_block_count {N W R A B L T : ℕ} {S : Finset ℕ} (hw : 0 < W) (ha : 0 < A)
    (hu : ∀ i ∈ S, A+B*i ≤ N) :
    R*B*(slowBlocks N W R A B L T S).card ≤ L*(L*W*T^2+1)*(2*N+R*B) := by
  let P := (Icc 1 L) ×ˢ (Icc 0 (L*W*T^2))
  have hh (v : ℕ × ℕ) (hv : v ∈ P) :
      R*B*(rayBlocks N W R A B S v).card ≤ 2*N+R*B := by
    apply ray_index_card
    intro i hi j hj hij
    have hh := one_ray_width hw (mem_Icc.mp (mem_product.mp hv).1).1
      (ha.trans_le (Nat.le_add_right A (B*i))) (Nat.add_le_add_left (Nat.mul_le_mul_left B hij) A)
      (hu _ (mem_filter.mp hj).1) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    linarith only [hh]
  unfold slowBlocks
  apply (Nat.mul_le_mul_left (R*B) card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_sum hh).trans
  rw [sum_const,card_product,Nat.card_Icc,Nat.card_Icc,smul_eq_mul]
  simp

theorem unexceptional_block {N W R A B L T D : ℕ} {S : Finset ℕ}
    (hw : 0 < W) (hr : 0 < R) (hl : 0 < L) (hd : 0 < D)
    {i : ℕ} (hi : i ∈ S) (hh : i ∉ slowBlocks N W R A B (D*L) T S)
    (ha : 0 < A+B*i) (hu : A+B*i ≤ N) (ht : N ≤ T*(A+B*i)) :
    ∃ m : ℕ, m ≤ D^2*(R*L) ∧ ∃ d : ℤ,
      (L:ℚ)*|((W:ℚ)*m+1)*squareSlope N (A+B*i)-D*d| < 1 := by
  rcases ray_choices ha hu ht hw hr hl hd with ⟨b,hb,t,hv,he⟩|h
  · exact (hh (mem_biUnion.mpr ⟨(b,t),mem_product.mpr ⟨hb,hv⟩,
      mem_filter.mpr ⟨hi,he⟩⟩)).elim
  exact h

theorem few_slow_blocks {N W A T D : ℕ} {S : Finset ℕ} (hw : 0 < W)
    (hd : 0 < D) (ht : D^2*W ≤ T) (hn : T^25 ≤ N) (ha : 0 < A) (hu : ∀ i ∈ S, A+T^15*i ≤ N) :
    T^3*T^15*(slowBlocks N W (T^10) A (T^15) (D*T^2) T S).card ≤ 6*N := by
  have hp := (Nat.mul_pos (pow_pos hd 2) hw).trans_le ht
  have hh := ray_block_count (R := T^10) (L := D*T^2) (T := T) hw ha hu
  have h1 : D*T^2*(D*T^2*W*T^2+1) ≤ 2*T^7 := by
    have hD : D ≤ T := (le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) D)
      (Nat.le_mul_of_pos_right _ hw)).trans ht
    linarith only [Nat.mul_le_mul_left (T^6) ht,Nat.mul_le_mul_right (T^2) hD,
      Nat.pow_le_pow_right hp (by norm_num : 3 ≤ 7)]
  have h2 : 2*N+T^10*T^15 ≤ 3*N := by linarith only [hn]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T^7 by positivity)
  linarith only [hh.trans (Nat.mul_le_mul h1 h2)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
