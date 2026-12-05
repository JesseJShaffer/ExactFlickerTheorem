module

public import PhaseTwoGeometry

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

def cellPrefix (mass : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (i+1), mass j

/-- The common physical prefix connects all disjoint quotient cells of the two endpoints. -/
theorem joint_prefix_price_identity (mass weight price : ℕ → ℚ) (n : ℕ)
    (last : price n = 0) :
    ∑ i ∈ Finset.range n,
        ((weight i-price i)*mass i + (price i-price (i+1))*cellPrefix mass i) =
      ∑ i ∈ Finset.range n, weight i*mass i := by
  have cash :
      (∑ i ∈ Finset.range n, (price i-price (i+1))*cellPrefix mass i) =
        ∑ i ∈ Finset.range n, price i*mass i := by
    calc
      _ = -(∑ i ∈ Finset.range n, cellPrefix mass i*shellForwardDiff price i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold shellForwardDiff
        ring
      _ = ∑ i ∈ Finset.range n, mass i*price i := by
        have h := shell_abel_summation_by_parts_Q mass price n
        rw [last,mul_zero,zero_sub] at h
        exact h.symm
      _ = _ := Finset.sum_congr rfl fun i _ => mul_comm (mass i) (price i)
  rw [Finset.sum_add_distrib, cash, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Any rational prices certify the lower envelope from segment capacity and prefix limits. -/
theorem joint_prefix_capacity_dual_lower (mass weight price capacity lower upper : ℕ → ℚ)
    (n : ℕ) (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    (∑ i ∈ Finset.range n,
        (min 0 (weight i-price i)*capacity i +
          min ((price i-price (i+1))*lower i) ((price i-price (i+1))*upper i))) ≤
      ∑ i ∈ Finset.range n, weight i*mass i := by
  rw [← joint_prefix_price_identity mass weight price n last]
  apply Finset.sum_le_sum
  intro i hi
  have idx := Finset.mem_range.mp hi
  have hm := cell i idx
  have hp := limits i idx
  apply add_le_add
  · rcases le_total (weight i-price i) 0 with neg | pos
    · rw [min_eq_right neg]
      exact mul_le_mul_of_nonpos_left hm.2 neg
    · rw [min_eq_left pos,zero_mul]
      exact mul_nonneg pos hm.1
  · rcases le_total (price i-price (i+1)) 0 with neg | pos
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hp.2 neg)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hp.1 pos)

/-- Transferring a shared capacity between two slots preserves total mass while changing
    the exact signed cofactor weight. -/
theorem joint_prefix_two_slot_transfer (a b m n : ℚ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    let shift := min m n
    (0 ≤ m+shift ∧ m+shift ≤ 2*m) ∧
    (0 ≤ n-shift ∧ n-shift ≤ 2*n) ∧
    (m+shift)+(n-shift)=m+n ∧
    a*(m+shift)+b*(n-shift)-(a*m+b*n)=(a-b)*shift := by
  intro shift
  have pos : 0 ≤ shift := le_min hm hn
  have ml : shift ≤ m := min_le_left _ _
  have nl : shift ≤ n := min_le_right _ _
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring,by ring⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
