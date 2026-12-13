module

public import PivotEdgeExchange

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- The two costs are kept separate on the same placed row. -/
def pivotExpense (T : Finset ℕ) (N p r q : ℕ) : ℚ :=
  edgeCharge (T.erase q) (N/p) q (-1) + edgeCharge (T.erase q) (N/(p*r)) q 1

/-- Additional credit outside the empty face. -/
def pivotExtra (T : Finset ℕ) (N p r q : ℕ) : ℚ :=
  edgeCharge (T.erase q) (N/p) q 1 - pivotEdge (N/p) q 1 +
    edgeCharge (T.erase q) (N/(p*r)) q (-1)

theorem pivot_extra_nonneg (T : Finset ℕ) (N p r q : ℕ) :
    0 ≤ pivotExtra T N p r q :=
  add_nonneg (sub_nonneg.mpr (edge_charge_unit _ _ _)) (edge_charge_nonneg _ _ _ _)

theorem pivot_empty_face {p N : ℕ} (q : ℕ) (hp : 0 < p) (hpN : p ≤ N) :
    pivotEdge (N/p) q 1 = if N < q*p then 1 else 0 := by
  have he : N/p < q ↔ N < q*p := by
    rw [← not_le,← not_le (a := q*p),Nat.le_div_iff_mul_le hp]
  simp [pivotEdge, Nat.le_div_iff_mul_le hp, hpN,he]

theorem pivot_expense_least {T : Finset ℕ} {q u : ℕ} (N p r : ℕ)
    (hq : q ∈ T) (hu : u ∈ T) (h : q ≤ u) :
    pivotExpense T N p r q ≤ pivotExpense T N p r u :=
  add_le_add (pivot_edge_exchange _ _ hq hu h) (pivot_edge_exchange _ _ hq hu h)

/-- Exact signed balance using only the two quotient boundaries. -/
theorem pivot_expense_balance {T : Finset ℕ} {N p r q : ℕ}
    (hq : q ∈ T) (hq0 : 0 < q) (hp0 : 0 < p) (hr0 : 0 < r) (hpN : p ≤ N) :
    pivotBand T p r N = (if N < q*p then 1 else 0) - pivotExpense T N p r q +
      pivotExtra T N p r q := by
  rw [pivot_band_difference _ hp0 hr0,pivot_edge_read _ hq hq0,pivot_edge_read _ hq hq0,
    pivotExpense,pivotExtra,pivot_empty_face q hp0 hpN]
  ring

def pivotLower (S : Finset ℕ) (N J p r q : ℕ) : ℚ :=
  if S.card < 2*J ∧ Odd S.card then
    2 * ((if N < q*p then 1 else 0) - pivotExpense ((S.erase p).erase r) N p r q)
  else 0

theorem pivot_lower_bound {S : Finset ℕ} {N p r q : ℕ} (J : ℕ)
    (hp : p ∈ S) (hr : r ∈ S.erase p) (hq : q ∈ (S.erase p).erase r)
    (hp0 : 0 < p) (hr0 : 0 < r) (hq0 : 0 < q) (hpN : p ≤ N)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    pivotLower S N J p r q ≤ insideRead N J S := by
  rw [pivot_band_complete J hp hr hp0 hr0 hl hu,pivot_expense_balance hq hq0 hp0 hr0 hpN,
    pivotLower]
  split
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pivot_extra_nonneg _ _ _ _ _))
      (by norm_num)
  · exact le_rfl



end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
