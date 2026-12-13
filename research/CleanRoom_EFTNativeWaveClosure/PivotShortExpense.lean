module

public import PivotEdgeFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem edge_charge_insert {U : Finset ℕ} {r : ℕ} (L q : ℕ) (dir : ℚ)
    (hr : r ∉ U) (hr0 : 0 < r) :
    edgeCharge (insert r U) L q dir =
      edgeCharge U L q dir + edgeCharge U (L/r) q (-dir) := by
  unfold edgeCharge
  rw [Finset.sum_powerset_insert hr]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hn : r ∉ t := fun h => hr (Finset.mem_powerset.mp ht h)
  have he (d : ℕ) : pivotEdge L q (r*d) = pivotEdge (L/r) q d := by
    have h1 : d ≤ L/r ↔ r*d ≤ L := by rw [Nat.le_div_iff_mul_le hr0,mul_comm d]
    have h2 : L/r < q*d ↔ L < q*(r*d) := by
      rw [← not_le,← not_le (a := q*(r*d)),Nat.le_div_iff_mul_le hr0]
      rw [mul_comm (q*d),mul_left_comm]
    simp only [pivotEdge,h1,h2]
  rw [Finset.prod_insert hn,he,Finset.card_insert_of_notMem hn,pow_succ]
  ring_nf

/-- The inner debit is exactly the part of the short negative
boundary that contains the second label. No charge is paid twice. -/
theorem pivot_single_expense {S : Finset ℕ} {p r q : ℕ} (N : ℕ)
    (hr : r ∈ S.erase p) (hq : q ∈ (S.erase p).erase r) (hr0 : 0 < r) :
    pivotExpense ((S.erase p).erase r) N p r q =
      edgeCharge ((S.erase p).erase q) (N/p) q (-1) := by
  have hm : r ∈ (S.erase p).erase q :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm,hr⟩
  have h := edge_charge_insert (N/p) q (-1) (Finset.notMem_erase r ((S.erase p).erase q)) hr0
  have he : ((S.erase p).erase q).erase r = ((S.erase p).erase r).erase q :=
    Finset.erase_right_comm
  rw [Finset.insert_erase hm,he,Nat.div_div_eq_div_mul,neg_neg] at h
  exact h.symm

/-- Oriented loss on the one remaining short boundary. -/
def shortPivotLower (S : Finset ℕ) (N J p q : ℕ) : ℚ :=
  if S.card < 2*J ∧ Odd S.card then
    2 * ((if N < q*p then 1 else 0) - edgeCharge ((S.erase p).erase q) (N/p) q (-1))
  else 0

theorem short_pivot_collapse {S : Finset ℕ} {p r q : ℕ} (N J : ℕ)
    (hr : r ∈ S.erase p) (hq : q ∈ (S.erase p).erase r) (hr0 : 0 < r) :
    pivotLower S N J p r q = shortPivotLower S N J p q := by
  rw [pivotLower,pivot_single_expense N hr hq hr0,shortPivotLower]

/-- Subtract the unit before comparing the positive charges. -/
private theorem edge_nonempty_swap {T : Finset ℕ} {q u : ℕ} (L : ℕ)
    (hq : q ∈ T) (hu : u ∈ T) (h : q ≤ u) :
    edgeCharge (T.erase q) L q 1 - pivotEdge L q 1 ≤
    edgeCharge (T.erase u) L u 1 - pivotEdge L u 1 := by
  rcases eq_or_ne q u with h'|h'
  · rw [h']
  let V := (T.erase q).erase u
  have hq' : q ∉ V := fun h'' => Finset.notMem_erase q T (Finset.mem_of_mem_erase h'')
  have hu' : u ∉ V := Finset.notMem_erase _ _
  have hleft : T.erase q = insert u V :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm h',hu⟩)).symm
  have hright : T.erase u = insert q V := by
    unfold V
    rw [Finset.erase_right_comm,Finset.insert_erase (Finset.mem_erase.mpr ⟨h',hq⟩)]
  let cost (b : ℕ) (t : Finset ℕ) := max ((1:ℚ)*(-1:ℚ)^t.card*pivotEdge L b (∏ v ∈ t, v)) 0
  have unit (b : ℕ) : cost b ∅ = pivotEdge L b 1 := by
    simp only [cost,Finset.card_empty,pow_zero,Finset.prod_empty,one_mul]
    exact max_eq_left (by unfold pivotEdge; split <;> norm_num)
  have mono {b c d e : ℕ} (z : ℚ) (hc : d ≤ L ∧ L < b*d → e ≤ L ∧ L < c*e) :
      max (z*pivotEdge L b d) 0 ≤ max (z*pivotEdge L c e) 0 := by
    unfold pivotEdge
    by_cases hd : d ≤ L ∧ L < b*d
    · rw [ite_eq_left hd,ite_eq_left (hc hd)]
    · rw [ite_eq_right hd,mul_zero,max_self]
      exact le_max_right _ _
  change (∑ t ∈ (T.erase q).powerset, cost q t) - _ ≤
         (∑ t ∈ (T.erase u).powerset, cost u t) - _
  rw [hleft,hright,Finset.sum_powerset_insert hu',Finset.sum_powerset_insert hq',
    ← unit,← unit u,← sub_add_eq_add_sub,← sub_add_eq_add_sub]
  refine add_le_add ?_ ?_
  · have hz : ∅ ∈ V.powerset := Finset.mem_powerset.mpr (Finset.empty_subset V)
    rw [← Finset.sum_erase_eq_sub hz,← Finset.sum_erase_eq_sub hz]
    refine Finset.sum_le_sum fun t _ => mono _ ?_
    exact fun h'' => ⟨h''.1,h''.2.trans_le (Nat.mul_le_mul_right _ h)⟩
  · refine Finset.sum_le_sum fun t ht => ?_
    have hnu : u ∉ t := fun hx => hu' (Finset.mem_powerset.mp ht hx)
    have hnq : q ∉ t := fun hx => hq' (Finset.mem_powerset.mp ht hx)
    unfold cost
    rw [Finset.card_insert_of_notMem hnu,Finset.card_insert_of_notMem hnq,
      Finset.prod_insert hnu,Finset.prod_insert hnq]
    refine mono _ fun h'' => ⟨(Nat.mul_le_mul_right _ h).trans h''.1,?_⟩
    rw [mul_left_comm]
    exact h''.2

/-- The smallest source optimizes the net single-label floor, including
the jump of its unit when a larger label crosses the square threshold. -/
theorem short_pivot_least {S : Finset ℕ} {p q u N : ℕ} (J : ℕ)
    (hq : q ∈ S.erase p) (hu : u ∈ S.erase p) (hq0 : 0 < q) (h : q ≤ u)
    (hp0 : 0 < p) (hpN : p ≤ N) :
    shortPivotLower S N J p u ≤ shortPivotLower S N J p q := by
  have hl := edge_nonempty_swap (N/p) hq hu h
  rw [pivot_empty_face q hp0 hpN,pivot_empty_face u hp0 hpN] at hl
  have h1 := pivot_edge_read (N/p) hq hq0
  have h2 := pivot_edge_read (N/p) hu (hq0.trans_le h)
  unfold shortPivotLower
  split
  · linarith only [h1,h2,hl]
  · exact le_rfl

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
