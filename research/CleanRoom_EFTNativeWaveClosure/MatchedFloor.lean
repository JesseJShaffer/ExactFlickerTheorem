module

public import MatchedShape

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def matchedIndex : ℕ := 1350000

theorem matched_positive_shape {N x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hl : N*N < x) (hh : x < (N+1)*(N+1))
    (h : 0 < matchedSurplus N (2^matchedIndex) x) :
    (slotTerminal N N x ∧ liftedCut N < x.minFac) ∨
    ((∀ p ∈ x.primeFactors,p ≤ N) ∧ 5 ≤ x.primeFactorsList.length) :=
  matched_shape hn (a:=matchedIndex) rfl hl hh h

theorem matched_combined_floor {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    196155/1000000 * (N.factorial:ℚ)*(N:ℚ)^3 -
      phaseTriangle (N*N) N (matchedSurplus N (2^matchedIndex)) <
    taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have hf := lifted_half_floor hn
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have ha : 1350000 ≤ matchedIndex := le_rfl
  have hs : 2^(4*matchedIndex+128) ≤ N :=
    (Nat.pow_le_pow_right (by norm_num) (show 4*matchedIndex+128≤2399*cubeScale N
      by unfold matchedIndex; linarith only [ht])).trans ho
  have he (i : ℕ) (hi : i ∈ Finset.range N) :
      1000000*((∑ j ∈ Finset.range N, liftedRest N (liftedCut N) (N*N+i+j+1)) -
        ∑ j ∈ Finset.range N, matchedSurplus N (2^matchedIndex) (N*N+i+j+1)) ≤
      1845*((N.factorial:ℚ)*N*N) := by
    have hv := Finset.sum_le_sum (s:=Finset.range N)
      (fun j _ => (matched_receipt N (2^matchedIndex) (N*N+i+j+1)).1)
    rw [Finset.sum_add_distrib] at hv
    linarith only [hv,matched_due_clip ha hs hi]
  have hm := Finset.sum_le_sum he
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hm
  unfold phaseTriangle at hf ⊢
  unfold liftedCut at hm
  linarith only [hm,hf]

theorem matched_surplus_signed (N D x : ℕ) :
    matchedSurplus N D x = max (matchedSurplus N D x) 0 +
      min (liftedRest N (liftedCut N) x) 0 := by
  have he := (matched_receipt N D x).2
  have hm : min (liftedRest N (liftedCut N) x) 0 ≤ matchedSurplus N D x :=
    le_max_left _ _
  have hv : min (matchedSurplus N D x) 0 = min (liftedRest N (liftedCut N) x) 0 :=
    le_antisymm (min_le_min_right _ he) (le_min hm (min_le_right _ _))
  rw [← hv,max_add_min,add_zero]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
