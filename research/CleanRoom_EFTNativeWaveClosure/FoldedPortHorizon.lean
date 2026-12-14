module

public import OccurrenceRetainedPivot

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- The smaller of the two physical strides. The unmarked partner
may contain the least source or higher powers of other labels. -/
def foldedStride (x : ℕ) (t : Finset ℕ) : ℕ :=
  let m := ∏ p ∈ t,p
  min (x.minFac*m) (x/m)

theorem stride_fifth_of_square {D q x : ℕ} (hs : D^2 ≤ q*x) (hq : q^5 < x) :
    D^5 < x^3 := by
  have hx := Nat.zero_lt_of_lt hq
  have h5 := Nat.pow_le_pow_left hs 5
  rw [← pow_mul,mul_pow] at h5
  have ht : (D^5)^2 < (x^3)^2 := by
    rw [← pow_mul,← pow_mul]
    exact h5.trans_lt ((Nat.mul_lt_mul_of_pos_right hq (pow_pos hx 5)).trans_eq
      (pow_succ' x 5).symm)
  exact lt_of_not_ge fun h => ht.not_ge (Nat.pow_le_pow_left h 2)

theorem folded_stride_square (x : ℕ) (t : Finset ℕ) :
    foldedStride x t ^ 2 ≤ x.minFac * x := by
  let m := ∏ p ∈ t,p
  rw [pow_two]
  have h : foldedStride x t * foldedStride x t ≤ x.minFac*m*(x/m) :=
    Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_div_le x m))

theorem folded_stride_match {N x : ℕ} {t v : Finset ℕ}
    (hx : 0 < x) (h : portMatch N x t v) : foldedStride x t = foldedStride x v := by
  let m := ∏ p ∈ t,p
  let b := ∏ p ∈ v,p
  have hm : m*(x.minFac*b) = x := h.1
  have hb : b*(x.minFac*m) = x := by exact Eq.trans (by ac_rfl) hm
  have ht : 0 < m := Nat.pos_of_mul_pos_right (hx.trans_eq hm.symm)
  have hv : 0 < b := Nat.pos_of_mul_pos_right (hx.trans_eq hb.symm)
  have h1 : x/m = x.minFac*b := by
    conv => lhs; rw [← hm]
    exact Nat.mul_div_cancel_left _ ht
  have h2 : x/b = x.minFac*m := by
    conv => lhs; rw [← hb]
    exact Nat.mul_div_cancel_left _ hv
  change min (x.minFac*m) (x/m) = min (x.minFac*b) (x/b)
  rw [h1,h2,min_comm]

theorem folded_positive_horizon {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (h : 0 < portNet N x t) : foldedStride x t ^ 5 < x^3 :=
  stride_fifth_of_square (folded_stride_square _ _) (port_unmatched_cube hn hl hu ht h).2

/-- Symmetric selection preserves exact cancellation on the omitted part. -/
theorem folded_port_skew {N x : ℕ} (hx : 0 < x) (f : ℕ → ℚ) (t v : Finset ℕ) :
    f (foldedStride x t) * portMatchFee N x t v =
      -(f (foldedStride x v) * portMatchFee N x v t) := by
  rw [port_match_skew N x v t,mul_neg,neg_neg]
  by_cases h : portMatch N x t v
  · rw [folded_stride_match hx h]
  · simp [portMatchFee,h]

theorem folded_port_balance {x : ℕ} (N : ℕ) (hx : 0 < x) (f : ℕ → ℚ) :
    let C := (sharpFrontierSources N x).powerset
    (∑ t ∈ C, f (foldedStride x t) * portNet N x t) =
      ∑ t ∈ C, f (foldedStride x t) * portCap N x 3 t := by
  intro C
  have hz : (∑ t ∈ C, ∑ v ∈ C, f (foldedStride x t)*portMatchFee N x t v) = 0 := by
    let z := ∑ t ∈ C, ∑ v ∈ C, f (foldedStride x t)*portMatchFee N x t v
    have he : z = -z := by
      unfold z
      conv => lhs; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => folded_port_skew hx f v t
    exact show z = 0 by linarith only [he]
  simp only [portNet,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  exact sub_eq_self.mpr hz



/-- The complete source price in every nonnegative outer test is nonpositive.
The conclusion concerns the signed fee before any degree truncation. -/
theorem folded_outer_nonpos {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (f : ℕ → ℚ) (hf : ∀ d, 0 ≤ f d) (hz : ∀ d, d^5 < x^3 → f d = 0) :
    ∑ t ∈ (sharpFrontierSources N x).powerset, f (foldedStride x t) * portPrice N x t ≤ 0 := by
  have hb := folded_port_balance N (Nat.zero_lt_of_lt hl) f
  dsimp only at hb
  refine le_trans (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (port_cap_dominates N x 3 t) (hf (foldedStride x t))) ?_
  rw [← hb]
  refine Finset.sum_nonpos fun t ht => ?_
  rcases le_or_gt (portNet N x t) 0 with he|he
  · exact mul_nonpos_of_nonneg_of_nonpos (hf _) he
  · rw [hz _ (folded_positive_horizon hn hl hu ht he),zero_mul]

def foldedRead (N x Z : ℕ) : ℚ :=
  fullShadowLow (sharpFrontierSources N x) N -
    ∑ t ∈ (sharpFrontierSources N x).powerset,
      if foldedStride x t ^ 5 ≤ Z then portPrice N x t else 0

theorem folded_read_mono {N x A B : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (ha : x^3 ≤ A) (hab : A ≤ B) :
    foldedRead N x A ≤ foldedRead N x B := by
  have hh := folded_outer_nonpos hn hl hu (fun d => if A < d^5 ∧ d^5 ≤ B then 1 else 0)
    (by intro d; split <;> norm_num)
    (by intro d hd; simp [(hd.trans_le ha).not_gt])
  unfold foldedRead
  apply sub_le_sub_left
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases le_or_gt (foldedStride x t ^ 5) A with h|h
  · simp [h,h.trans hab,h.not_gt]
  · simp [h,h.not_ge]

theorem folded_row_lower {N x Z : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hz : x^3 ≤ Z) :
    foldedRead N x Z ≤ if x.Prime then 1 else 0 := by
  have hh := folded_outer_nonpos hn hl hu (fun d => if Z < d^5 then 1 else 0)
    (by intro d; split <;> norm_num)
    (by intro d hd; simp [(hd.trans_le hz).not_gt])
  rw [← port_signed_row hn hl hu]
  unfold foldedRead
  apply sub_le_sub_left
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases le_or_gt (foldedStride x t ^ 5) Z with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_ge]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
