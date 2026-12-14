module

public import PivotCommonBand

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- One boundary, on the original integer quotient. -/
def pivotEdge (L q d : ℕ) : ℚ :=
  if d ≤ L ∧ L < q*d then 1 else 0

def edgeCharge (U : Finset ℕ) (L q : ℕ) (dir : ℚ) : ℚ :=
  ∑ t ∈ U.powerset, max (dir * (-1:ℚ)^t.card * pivotEdge L q (∏ s ∈ t, s)) 0

theorem edge_charge_balance (U : Finset ℕ) (L q : ℕ) :
    edgeCharge U L q 1 - edgeCharge U L q (-1) =
    shadowDivisorWeight U (pivotEdge L q) := by
  unfold edgeCharge shadowDivisorWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [one_mul,neg_one_mul,neg_mul]
  generalize (-1:ℚ)^t.card * _ = x
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

theorem edge_charge_nonneg (U : Finset ℕ) (L q : ℕ) (dir : ℚ) :
    0 ≤ edgeCharge U L q dir :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem edge_charge_unit (U : Finset ℕ) (L q : ℕ) :
    pivotEdge L q 1 ≤ edgeCharge U L q 1 := by
  let f (t : Finset ℕ) := max ((1:ℚ)*(-1:ℚ)^t.card * pivotEdge L q (∏ s ∈ t, s)) 0
  have hh : f ∅ ≤ edgeCharge U L q 1 :=
    Finset.single_le_sum (f := f) (fun _ _ => le_max_right _ _)
      (Finset.mem_powerset.mpr (Finset.empty_subset U))
  simp only [f,Finset.card_empty,pow_zero,Finset.prod_empty,one_mul] at hh
  exact (le_max_left _ _).trans hh

theorem pivot_edge_read {T : Finset ℕ} {q : ℕ} (L : ℕ)
    (hq : q ∈ T) (hq0 : 0 < q) :
    fullShadowLow T L = edgeCharge (T.erase q) L q 1 - edgeCharge (T.erase q) L q (-1) := by
  rw [edge_charge_balance,fullShadowLow,shadow_divisor_weight_pivot hq]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he (d : ℕ) : ((if d ≤ L then 1 else 0):ℚ) - (if q*d ≤ L then 1 else 0) =
      pivotEdge L q d := by
    unfold pivotEdge
    by_cases h : d ≤ L
    · by_cases hq' : q*d ≤ L
      · simp [h,hq']
      · simp [h,hq',lt_of_not_ge hq']
    · have hn := (lt_of_not_ge h).trans_le (Nat.le_mul_of_pos_left d hq0)
      simp [h,hn.not_ge]
  exact congrArg (fun y : ℚ => (-1:ℚ)^t.card * y) (he _)

private theorem edge_supported {L q u d e : ℕ} (z : ℚ)
    (hc : d ≤ L ∧ L < q*d → e ≤ L ∧ L < u*e) :
    max (z * pivotEdge L q d) 0 ≤ max (z * pivotEdge L u e) 0 := by
  unfold pivotEdge
  by_cases h : d ≤ L ∧ L < q*d
  · rw [ite_eq_left h,ite_eq_left (hc h)]
  · rw [ite_eq_right h,mul_zero,max_self]
    exact le_max_right _ _

/-- Swapping a smaller label into the toggle shrinks both signs
independently, including the charge on the second quotient. -/
theorem pivot_edge_exchange {T : Finset ℕ} {q u : ℕ} (L : ℕ) (dir : ℚ)
    (hq : q ∈ T) (hu : u ∈ T) (hle : q ≤ u) :
    edgeCharge (T.erase q) L q dir ≤ edgeCharge (T.erase u) L u dir := by
  rcases eq_or_ne q u with h|h
  · rw [h]
  let V := (T.erase q).erase u
  have huV : u ∉ V := Finset.notMem_erase _ _
  have hqV : q ∉ V := fun h' => Finset.notMem_erase q T (Finset.mem_of_mem_erase h')
  have hleft : T.erase q = insert u V :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm h,hu⟩)).symm
  have hright : T.erase u = insert q V := by
    unfold V
    rw [Finset.erase_right_comm,Finset.insert_erase (Finset.mem_erase.mpr ⟨h,hq⟩)]
  rw [edgeCharge,edgeCharge,hleft,hright,Finset.sum_powerset_insert huV,
    Finset.sum_powerset_insert hqV]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun t _ => edge_supported _ ?_
    exact fun h' => ⟨h'.1,h'.2.trans_le (Nat.mul_le_mul_right _ hle)⟩
  · refine Finset.sum_le_sum fun t ht => ?_
    have hnu : u ∉ t := fun hx => huV (Finset.mem_powerset.mp ht hx)
    have hnq : q ∉ t := fun hx => hqV (Finset.mem_powerset.mp ht hx)
    rw [Finset.card_insert_of_notMem hnu, Finset.card_insert_of_notMem hnq,
      Finset.prod_insert hnu,Finset.prod_insert hnq]
    refine edge_supported _ fun h' => ⟨(Nat.mul_le_mul_right _ hle).trans h'.1,?_⟩
    rw [mul_left_comm]
    exact h'.2

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
