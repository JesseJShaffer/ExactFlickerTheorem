module

public import FoldedDisjointPairs

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def linkedCost (N x A : ℕ) : ℚ :=
  ((sharpFrontierSources N x).powerset.filter (collarLinked N x A)).card

def singleCost (N x A : ℕ) : ℚ :=
  ((sharpFrontierSources N x).powerset.filter (pairCollar A x)).card

def matchedCost (N x A : ℕ) : ℚ :=
  if Squarefree x then linkedCost N x A else singleCost N x A

def matchedRead (N x A : ℕ) : ℚ :=
  foldedRead N x (A^5) - matchedCost N x A

theorem linked_cost_le (N x A : ℕ) :
    0 ≤ linkedCost N x A ∧ linkedCost N x A ≤ singleCost N x A := by
  unfold linkedCost singleCost
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_card ?_)⟩
  intro t h
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem matched_improves (N x A : ℕ) : collarRead N x A ≤ matchedRead N x A := by
  apply sub_le_sub_left
  change matchedCost N x A ≤ singleCost N x A
  unfold matchedCost
  split
  · exact (linked_cost_le N x A).2
  · exact le_rfl

theorem folded_omitted_pay {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hA : N ≤ A) (ha : x^5 ≤ A^9)
    (hc : (∏ p ∈ sharpFrontierSources N x,p) = x ∨ Squarefree x) :
    foldedRead N x (A^5) - linkedCost N x A ≤ if x.Prime then 1 else 0 := by
  let C := (sharpFrontierSources N x).powerset
  let g (D : ℕ) : ℚ := if A < D then 1 else 0
  have hcomp : linkedCost N x A =
      ∑ t ∈ C, if collarLinked N x A t then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hpay : ∑ t ∈ C, g (foldedStride x t) * portPrice N x t ≤ linkedCost N x A := by
    have hh := folded_port_balance N (Nat.zero_lt_of_lt hl) g
    dsimp only at hh
    rw [hcomp]
    refine le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (port_cap_dominates N x 3 t) (show 0 ≤ g (foldedStride x t) by unfold g; split <;> norm_num)) ?_
    rw [← hh]
    refine Finset.sum_le_sum fun t ht => ?_
    by_cases hs : A < foldedStride x t
    · simp only [g,ite_eq_left hs,one_mul]
      rcases le_or_gt (portNet N x t) 0 with h|h
      · exact h.trans (by split <;> norm_num)
      obtain ⟨_,h1,h2⟩ := collar_net_pair hn hl hu ha ht hs h
      have hd := hc.elim id (collar_complete_or_repeat hn hl hu ht (h2.symm ▸ zero_lt_one))
      rw [ite_eq_left (collar_partner_forced hn hl hu hA ha ht hs h hd).1,h1]
    · simp only [g,ite_eq_right hs,zero_mul]
      split <;> norm_num
  rw [← port_signed_row hn hl hu,foldedRead,sub_sub]
  refine sub_le_sub_left (le_trans ?_ (add_le_add_right hpay _)) _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases le_or_gt (foldedStride x t) A with h|h
  · simp [g,h.not_gt,Nat.pow_le_pow_left h 5]
  · simp [g,h,(Nat.pow_lt_pow_left h (by norm_num : 5 ≠ 0)).not_ge]

theorem matched_row_floor {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hA : N ≤ A) (ha : x^5 ≤ A^9) :
    matchedRead N x A ≤ if x.Prime then 1 else 0 := by
  unfold matchedRead matchedCost
  split
  next he => exact folded_omitted_pay hn hl hu hA ha (.inr he)
  next => exact collar_row_floor hn hl hu hA ha

theorem matched_frame_floor {N U A : ℕ} (X : Finset ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U) (hu : U < (N+1)*(N+1))
    (hA : N ≤ A) (ha : U^5 ≤ A^9) :
    ∑ x ∈ X, matchedRead N x A ≤ ((X.filter Nat.Prime).card:ℚ) := by
  have hh : ((X.filter Nat.Prime).card:ℚ) =
      ∑ x ∈ X, if x.Prime then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hh]
  exact Finset.sum_le_sum fun x h => matched_row_floor hn (hx x h).1 ((hx x h).2.trans_lt hu)
    hA ((Nat.pow_le_pow_left (hx x h).2 5).trans ha)



theorem complete_labels_squarefree {N x : ℕ}
    (hd : (∏ p ∈ sharpFrontierSources N x,p) = x) : Squarefree x := by
  let S := sharpFrontierSources N x
  have hall (t : Finset ℕ) (ht : t ⊆ S) : ∀ p ∈ t,p.Prime := fun _ hp =>
    (Finset.mem_filter.mp (ht hp)).2.1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hmem : p ∈ S := (port_dvd_labels hp (hall S (Finset.Subset.refl S))).mp
    ((dvd_mul_right p p).trans (h.trans hd.symm.dvd))
  have hx : p*(∏ v ∈ S.erase p,v) = x := (Finset.mul_prod_erase S id hmem).trans hd
  obtain ⟨k,hk⟩ := h
  have hdiv : p ∣ (∏ v ∈ S.erase p,v) := ⟨k,Nat.eq_of_mul_eq_mul_left hp.pos
    ((hx.trans hk).trans (mul_assoc p p k))⟩
  exact (Finset.notMem_erase p S)
    ((port_dvd_labels hp (hall _ (Finset.erase_subset _ _))).mp hdiv)

def retainedShort (N J x A : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  if (∏ p ∈ S,p) = x then
    (foldedRead N x (A^5) - fullShadowLow S N) * insideTarget J S.card
  else 0

def retainedMatched (N J x A : ℕ) : ℚ :=
  retainedShort N J x A - if Squarefree x then linkedCost N x A else 0

/-- The same linked correction applies to any retained depth, on
the complete physical rows. -/
theorem retained_matched_bound (J : ℕ) {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hA : N ≤ A) (ha : x^5 ≤ A^9) :
    retainedMatched N J x A ≤ placedInsideRead N J x (sharpFrontierSources N x) := by
  let S := sharpFrontierSources N x
  have hzero := (linked_cost_le N x A).1
  unfold retainedMatched retainedShort placedInsideRead
  by_cases hd : (∏ p ∈ S,p) = x
  · have hS : S.Nonempty := by
      by_contra! h
      have he : 1 = x := by simpa [h] using hd
      nlinarith
    have hnp : ¬ x.Prime := by
      intro hp
      have he := (occurrence_nil hn hl hu).mpr hp
      exact hS.ne_empty (by rw [show S = _ from (occurrence_to_bank hl).symm,he]; rfl)
    have hf := folded_omitted_pay hn hl hu hA ha (.inl hd)
    rw [ite_eq_right hnp] at hf
    dsimp only
    rw [ite_eq_left hd,ite_eq_left (complete_labels_squarefree hd),ite_eq_left hd,
      inside_rank_projection J hS (hl.trans_eq hd.symm) (hd.trans_lt hu)]
    unfold insideTarget
    split <;> linarith only [hf,hzero]
  · dsimp only
    rw [ite_eq_right hd,ite_eq_right hd]
    split <;> linarith only [hzero]

theorem retained_matched_frame (J : ℕ) {N U A : ℕ} (X : Finset ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U) (hu : U < (N+1)*(N+1))
    (hA : N ≤ A) (ha : U^5 ≤ A^9) :
    ∑ x ∈ X, retainedMatched N J x A ≤
      ∑ x ∈ X, placedInsideRead N J x (sharpFrontierSources N x) :=
  Finset.sum_le_sum fun x h => retained_matched_bound J hn (hx x h).1 ((hx x h).2.trans_lt hu)
    hA ((Nat.pow_le_pow_left (hx x h).2 5).trans ha)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
