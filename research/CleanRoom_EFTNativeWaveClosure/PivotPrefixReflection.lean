module

public import PivotPortMatching

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- The two prefix products use the same open-square address. -/
def prefixSide (N : ℕ) (t v : Finset ℕ) : ℚ :=
  if (∏ p ∈ t,p) ≤ N ∧ (∏ p ∈ v,p) ≤ N then -(-1:ℚ)^t.card else 0

def prefixJoint (N : ℕ) (t v : Finset ℕ) : ℚ :=
  (prefixSide N t v + prefixSide N v t)/2

theorem prefix_clip_iff {q m b N : ℕ}
    (hl : N*N < q*m*b) (hu : q*m*b < (N+1)*(N+1)) :
    b ≤ N ↔ N < q*m := by
  constructor
  · exact fun hb => lt_of_not_ge fun h => hl.not_ge (Nat.mul_le_mul h hb)
  · exact fun hm => le_of_not_gt fun h => hu.not_ge (Nat.mul_le_mul hm h)

theorem prefix_reflect_sum (T : Finset ℕ) (N : ℕ) :
    ∑ t ∈ T.powerset, prefixJoint N t (T \ t) =
    ∑ t ∈ T.powerset, prefixSide N t (T \ t) := by
  let f (t : Finset ℕ) := prefixSide N t (T \ t)
  have hs : ∑ t ∈ T.powerset, prefixSide N (T \ t) t = ∑ t ∈ T.powerset, f t := by
    rw [← three_complement T f]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [f,Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)]
  simp only [prefixJoint,← Finset.sum_div, Finset.sum_add_distrib, hs, f]
  ring

/-- All retained ranks on one complete row, using only prefix products.
The factor one half inside prefixJoint accounts for the two orientations. -/
theorem prefix_joint_read (J : ℕ) {S : Finset ℕ} {N q : ℕ}
    (hq : q ∈ S) (hp : 0 < q)
    (hl : N*N < ∏ p ∈ S,p) (hu : (∏ p ∈ S,p) < (N+1)*(N+1)) :
    insideRead N J S = (∑ t ∈ (S.erase q).powerset,
      prefixJoint N t (S.erase q \ t)) * insideTarget J S.card := by
  rw [inside_rank_projection J ⟨q,hq⟩ hl hu,pivot_edge_read N hq hp,
      edge_charge_balance,shadowDivisorWeight,prefix_reflect_sum,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have he : q*(∏ p ∈ t,p)*(∏ p ∈ S.erase q \ t,p) = ∏ p ∈ S,p := by
    rw [mul_assoc,mul_comm (∏ p ∈ t,p),Finset.prod_sdiff (Finset.mem_powerset.mp ht),
      Finset.mul_prod_erase S (fun i => i) hq]
  have hh := prefix_clip_iff (hl.trans_eq he.symm) (he.trans_lt hu)
  unfold prefixSide pivotEdge
  simp only [hh]
  split <;> simp

/-- A positive pair needs only one singleton to be retained. No debit is removed. -/
def prefixThin (N : ℕ) (t v : Finset ℕ) : ℚ :=
  if t.card = 1 ∨ v.card = 1 then prefixJoint N t v else min (prefixJoint N t v) 0

theorem prefix_thin_floor (J : ℕ) {S : Finset ℕ} {N q : ℕ}
    (hq : q ∈ S) (hp : 0 < q)
    (hl : N*N < ∏ p ∈ S,p) (hu : (∏ p ∈ S,p) < (N+1)*(N+1)) :
    (∑ t ∈ (S.erase q).powerset,
      prefixThin N t (S.erase q \ t)) * insideTarget J S.card ≤ insideRead N J S := by
  rw [prefix_joint_read J hq hp hl hu]
  apply mul_le_mul_of_nonneg_right _ (by unfold insideTarget; split <;> norm_num)
  refine Finset.sum_le_sum fun t _ => ?_
  unfold prefixThin
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem prefix_two_signs (N : ℕ) (t v : Finset ℕ)
    (ht : (∏ p ∈ t,p) ≤ N) (hv : (∏ p ∈ v,p) ≤ N) :
    prefixJoint N t v =
    if Odd t.card ∧ Odd v.card then 1 else if Even t.card ∧ Even v.card then -1 else 0 := by
  simp only [prefixJoint,prefixSide,ht,hv,and_self,ite_true]
  rcases Nat.even_or_odd t.card with he|ho
  · simp only [he.neg_one_pow,Nat.not_odd_iff_even.mpr he,he,false_and,true_and,ite_false]
    rcases Nat.even_or_odd v.card with he'|ho'
    · rw [he'.neg_one_pow,ite_eq_left he']
      norm_num
    · rw [ho'.neg_one_pow,ite_eq_right (Nat.not_even_iff_odd.mpr ho')]
      norm_num
  · simp only [ho.neg_one_pow,Nat.not_even_iff_odd.mpr ho,ho,false_and,true_and,ite_false]
    rcases Nat.even_or_odd v.card with he'|ho'
    · rw [he'.neg_one_pow,ite_eq_right (Nat.not_odd_iff_even.mpr he')]
      norm_num
    · rw [ho'.neg_one_pow,ite_eq_left ho']
      norm_num


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
