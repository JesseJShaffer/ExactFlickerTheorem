module

public import FullProperSourceFold
public import OrderedPrefixMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The two disjoint changes of the least-source read as the divisor
cutoff moves from `N` to `B`. Both tests use the same divisor label. -/
def leastSourceCutoffStrip (q d N B : ℕ) : ℚ :=
  (if N < d ∧ d ≤ B ∧ B < q * d then 1 else 0) -
    (if d ≤ N ∧ N < q * d ∧ q * d ≤ B then 1 else 0)

private theorem cutoff_strip_difference {q d N B : ℕ} (hq : 1 ≤ q) (hNB : N ≤ B) :
    ((if d ≤ B then (1 : ℚ) else 0) - (if q * d ≤ B then 1 else 0)) -
      ((if d ≤ N then 1 else 0) - (if q * d ≤ N then 1 else 0)) =
        leastSourceCutoffStrip q d N B := by
  have hdq : d ≤ q * d := Nat.le_mul_of_pos_left d hq
  by_cases hdN : d ≤ N
  · have hdB := hdN.trans hNB
    by_cases hqdN : q * d ≤ N
    · simp [leastSourceCutoffStrip, hdN, hdB, hqdN, hqdN.trans hNB, not_lt_of_ge hqdN,
        not_lt_of_ge hdN]
    · by_cases hqdB : q * d ≤ B <;>
        simp [leastSourceCutoffStrip, ← not_le, hdN, hdB, hqdN, hqdB]
  · have hNqd := (lt_of_not_ge hdN).trans_le hdq
    by_cases hdB : d ≤ B
    · by_cases hqdB : q * d ≤ B <;>
        simp [leastSourceCutoffStrip, ← not_le, hdN, hdB, hqdB, not_le_of_gt hNqd]
    · have hBqd := (lt_of_not_ge hdB).trans_le hdq
      simp [leastSourceCutoffStrip, hdN, hdB, not_le_of_gt hBqd, not_le_of_gt hNqd]

/-- Toggling the same physical prime on both cutoff reads cancels every
divisor in their common strip, at arbitrary source rank. -/
theorem least_source_cutoff_strip_difference {S : Finset ℕ} {q N B : ℕ}
    (hq : q ∈ S) (hq1 : 1 ≤ q) (hNB : N ≤ B) :
    fullShadowLow S B - fullShadowLow S N =
      shadowDivisorWeight (S.erase q) (fun d => leastSourceCutoffStrip q d N B) := by
  unfold fullShadowLow
  rw [shadow_divisor_weight_pivot hq (fun d => if d ≤ B then 1 else 0),
    shadow_divisor_weight_pivot hq (fun d => if d ≤ N then 1 else 0)]
  unfold shadowDivisorWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_sub, cutoff_strip_difference hq1 hNB]

/-- Every surviving mark keeps the quotient within the sharp square
frontier. The upper strip also clips it by the extended cutoff. -/
theorem cutoff_strip_cofactor_gates {q d e N B U : ℕ}
    (hL : N * N < q * d * e) (hU : q * d * e < (N + 1) * (N + 1))
    (hcap : q * d * e ≤ U) (hNB : N ≤ B) (h : leastSourceCutoffStrip q d N B ≠ 0) :
    e ≤ N ∧ (N < d → (B + 1) * e ≤ U) := by
  have hqd : N < q * d := by
    by_contra! hle
    exact h (by simp [leastSourceCutoffStrip, not_lt_of_ge hle, not_lt_of_ge (hle.trans hNB)])
  refine ⟨(square_shell_cofactor_gate hL hU).mpr hqd, ?_⟩
  intro hd
  have hB : B < q * d := by
    by_contra! hle
    exact h (by simp [leastSourceCutoffStrip, not_lt_of_ge hle, not_le_of_gt hd])
  exact (Nat.mul_le_mul_right e (Nat.succ_le_of_lt hB)).trans hcap

/-- The transfer charges a single width of the ordered mask per signed
cutoff difference on the physical cofactor. -/
theorem cutoff_strip_centered_mask_error (D a : ℕ) (hits : List ℕ) (mark : ℚ) :
    let U : ℚ := orderedPrefixMask D true a hits
    let L : ℚ := orderedPrefixMask D false a hits
    |mark * (if hits = [] then 1 else 0) - mark * ((U + L) / 2)| ≤ |mark| * ((U - L) / 2) := by
  intro U L
  have hup := ordered_prefix_signed_mask D a hits mark
  have hlo := ordered_prefix_signed_mask D a hits (-mark)
  change mark * (if hits = [] then 1 else 0) ≤ mark * ((U + L) / 2) + |mark| * ((U - L) / 2) at hup
  change (-mark) * (if hits = [] then 1 else 0) ≤ (-mark) * ((U + L) / 2) +
    |-mark| * ((U - L) / 2) at hlo
  rw [abs_neg, neg_mul, neg_mul] at hlo
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
