module

public import CollarUniformScale

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem collar_multiplier_pos (N : ℕ) : 0 < (collarMultiplier N:ℚ) := by
  unfold collarMultiplier
  positivity

/-- Signed full placement on a contained clip, with every omitted
positive fee paid. There is no separate rank or prime-power remainder. -/
theorem uniform_folded_frame {N U L H : ℕ} (hn : 1 ≤ N)
    (hl : N*N ≤ U) (hu : U < (N+1)*(N+1)) (hH : N ≤ 2*H)
    (hb : 30000 ≤ Nat.log 2 N) (X : Finset ℕ)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H) :
    (∑ x ∈ X, foldedRead N x ((collarCut U)^5)) - H/(collarMultiplier N:ℚ) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  obtain ⟨_,ha,hg,_⟩ := collar_scale_geometry hn hl
  have he := collar_frame_floor X hn (fun x h => ⟨(hx x h).1,(hx x h).2.1⟩) hu ha hg
  have hs := (le_div_iff₀' (collar_multiplier_pos N)).mpr (collar_uniform_charge hn hl hu hH hb X hx)
  simp only [collarRead,Finset.sum_sub_distrib] at he
  exact (sub_le_sub_left hs _).trans he

/-- The identical absolute budget transfers to the complete retained carrier
for arbitrary depth J and arbitrary head-clear subset X. -/
theorem uniform_retained_frame (J : ℕ) {N U L H : ℕ} (hn : 1 ≤ N)
    (hl : N*N ≤ U) (hu : U < (N+1)*(N+1)) (hH : N ≤ 2*H)
    (hb : 30000 ≤ Nat.log 2 N) (X : Finset ℕ)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H) :
    (∑ x ∈ X, retainedShort N J x (collarCut U)) - H/(collarMultiplier N:ℚ) ≤
    ∑ x ∈ X, placedInsideRead N J x (sharpFrontierSources N x) := by
  obtain ⟨_,ha,hg,_⟩ := collar_scale_geometry hn hl
  have he := retained_matched_frame J X hn (fun x h => ⟨(hx x h).1,(hx x h).2.1⟩) hu ha hg
  have hs := (le_div_iff₀' (collar_multiplier_pos N)).mpr (collar_uniform_charge hn hl hu hH hb X hx)
  simp only [retainedMatched,Finset.sum_sub_distrib] at he
  refine (sub_le_sub_left hs _).trans ((sub_le_sub_left (Finset.sum_le_sum ?_) _).trans he)
  intro x _
  split
  · exact (linked_cost_le N x (collarCut U)).2
  · exact Nat.cast_nonneg _


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
