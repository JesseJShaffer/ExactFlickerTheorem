module
public import Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace SaitoV32.LocalSupportAcyclicityMarkedBirthAndRowLocalCutoffBridge
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
@[expose] public section

-- The global graph need not be a forest. Only the actual address support must have forest slack.
theorem localSupport_forestCap_ge_covered (V L : Finset ℕ) (w : ℕ → ℤ)
    (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ))
    (hw : ∀ x ∈ V, 0 ≤ w x)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L)
    (hloc : ∀ x ∈ coveredCarrier V L A,
      ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) ≤ (hitMultiplicity L A x : ℤ) - 1) :
    (∑ x ∈ coveredCarrier V L A, w x) ≤ forestCap V L w A E := by
  have hs := f0196_forest_cap_exact_slack V L w A E hEL
  have hn : 0 ≤ ∑ x ∈ coveredCarrier V L A,
      w x * (((hitMultiplicity L A x : ℤ) - 1) -
        ((inducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)) := by
    refine Finset.sum_nonneg fun x hx => ?_
    exact mul_nonneg (hw x (Finset.mem_filter.mp hx).1) (sub_nonneg.mpr (hloc x hx))
  linarith

-- Pointwise form: exact requirement for each nonempty induced support.
theorem local_slack (r e : ℤ) (he : e ≤ r - 1) : 0 ≤ r - 1 - e := sub_nonneg.mpr he

theorem empty_cycle_edge_slack (r e : ℤ) (he : e + 1 ≤ r - 1) : 0 ≤ r - 1 - (e+1) := sub_nonneg.mpr he

-- Marked first-owner graph: at most one active vertex on each side.
theorem two_arm_first_owner_slack (l u e : ℤ) (hl : l=0 ∨ l=1) (hu : u=0 ∨ u=1)
    (hpos : 0 < l+u) (he : e ≤ l*u) : e ≤ l+u-1 := by
  rcases hl with hl|hl
  · rcases hu with hu|hu
    · rw [hl,hu] at hpos; norm_num at hpos
    · rw [hl,hu] at he ⊢; linarith
  · rcases hu with hu|hu
    · rw [hl,hu] at he ⊢; linarith
    · rw [hl,hu] at he ⊢; linarith

-- The product D of distinct marked prime sources stays on its original arm.
theorem marked_birth_receiver (D m H q0 : ℕ) (hm : m = 1 ∨ q0 ≤ m)
    (hH : H ≤ D*m) (hD : D < H) : q0 ≤ m := by
  rcases hm with h|h
  · rw [h,mul_one] at hH; exact False.elim (Nat.not_le_of_gt hD hH)
  · exact h

theorem marked_mod24_inverse_cleared (D m z k : ℤ) (hsq : D^2=24*k+1) (hz : z=D*m) :
    z*D=m+24*(k*m) := by
  rw [hz]
  calc (D*m)*D = D^2*m := by ring
    _ = m+24*(k*m) := by rw [hsq]; ring

theorem square_active_rank_two_birth (p q m q0 : ℕ) (hpq : p < q)
    (h : q*q ≤ p*q*m) (hq : 0 < q) (hm : m=1 ∨ q0≤m) : q0 ≤ m := by
  rcases hm with hm|hm
  · rw [hm,mul_one] at h
    have hlt : p*q < q*q := Nat.mul_lt_mul_of_pos_right hpq hq
    exact False.elim (Nat.not_le_of_gt hlt h)
  · exact hm

theorem disjoint_row_caps (I : Finset ℕ) (a cap : ℕ → ℤ) (h : ∀ i ∈ I, a i ≤ cap i) :
    (∑ i ∈ I, a i) ≤ ∑ i ∈ I, cap i := Finset.sum_le_sum h

theorem row_local_credit (I : Finset ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ I, a i) - (∑ i ∈ I, b i) = ∑ i ∈ I, (a i-b i) := by rw [Finset.sum_sub_distrib]

theorem mod30_chiral_negative_control : (11 : ℕ)%30=41%30 ∧ (11 : ℕ)%4≠41%4 := by norm_num
end
end SaitoV32.LocalSupportAcyclicityMarkedBirthAndRowLocalCutoffBridge
