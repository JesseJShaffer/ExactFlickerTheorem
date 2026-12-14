module

public import FoldedPortCollar

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Replace each unseen price by a pair count. -/
def foldedFee (N x A : ℕ) (t : Finset ℕ) : ℚ :=
  if foldedStride x t ≤ A then portPrice N x t else if t.card = 2 then 1 else 0

def collarRead (N x A : ℕ) : ℚ :=
  foldedRead N x (A^5) -
  (((sharpFrontierSources N x).powerset.filter (pairCollar A x)).card : ℚ)

theorem foldedFee_dominates {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ha : x^5 ≤ A^9)
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset) :
    portPrice N x t ≤ foldedFee N x A t := by
  unfold foldedFee
  split
  · exact le_rfl
  next h =>
    rcases le_or_gt (portPrice N x t) 0 with he|he
    · exact he.trans (by split <;> norm_num)
    obtain ⟨hg,h1⟩ := folded_short_support hn hl hu ha ht (lt_of_not_ge h) he
    rw [ite_eq_left hg.1,h1]

theorem collar_read_sum {N x A : ℕ} (hn : 1 ≤ N) (hl : N*N < x) (hA : N ≤ A) :
    collarRead N x A =
      fullShadowLow (sharpFrontierSources N x) N -
        ∑ t ∈ (sharpFrontierSources N x).powerset, foldedFee N x A t := by
  let C := (sharpFrontierSources N x).powerset
  have hg : ((C.filter (pairCollar A x)).card : ℚ) =
      ∑ t ∈ C, if pairCollar A x t then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold collarRead foldedRead
  rw [hg,sub_sub,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have he : foldedStride x t ^ 5 ≤ A^5 ↔ foldedStride x t ≤ A :=
    ⟨fun h => le_of_not_gt fun h' => h.not_gt (Nat.pow_lt_pow_left h' (by norm_num)),
     fun h => Nat.pow_le_pow_left h 5⟩
  simp only [he,foldedFee,collar_iff_stride hn hl hA ht]
  rcases le_or_gt (foldedStride x t) A with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_ge]

theorem collar_row_floor {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hA : N ≤ A) (ha : x^5 ≤ A^9) :
    collarRead N x A ≤ if x.Prime then 1 else 0 := by
  rw [collar_read_sum hn hl hA,← port_signed_row hn hl hu]
  exact sub_le_sub_left (Finset.sum_le_sum fun _ ht => foldedFee_dominates hn hl hu ha ht) _

theorem collar_read_mono {N x A B : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hA : N ≤ A) (ha : x^5 ≤ A^9) (hab : A ≤ B) :
    collarRead N x A ≤ collarRead N x B := by
  rw [collar_read_sum hn hl hA,collar_read_sum hn hl (hA.trans hab)]
  apply sub_le_sub_left
  refine Finset.sum_le_sum fun t ht => ?_
  rcases le_or_gt (foldedStride x t) B with h|h
  · rw [foldedFee,ite_eq_left h]
    exact foldedFee_dominates hn hl hu ha ht
  · simp only [foldedFee,ite_eq_right h.not_ge,ite_eq_right (hab.trans_lt h).not_ge]
    exact le_rfl

theorem collar_frame_floor {N U A : ℕ} (X : Finset ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U) (hu : U < (N+1)*(N+1))
    (hA : N ≤ A) (ha : U^5 ≤ A^9) :
    ∑ x ∈ X, collarRead N x A ≤ ((X.filter Nat.Prime).card:ℚ) := by
  have hh : ((X.filter Nat.Prime).card:ℚ) =
      ∑ x ∈ X, if x.Prime then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hh]
  exact Finset.sum_le_sum fun x h => collar_row_floor hn (hx x h).1 ((hx x h).2.trans_lt hu)
    hA ((Nat.pow_le_pow_left (hx x h).2 5).trans ha)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
