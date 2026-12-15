import AnalyticBlockAllocation
import AnalyticRayClipBox
import AnalyticOrderedSquare
import AxisSlotBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem cut_axis_rows (S : Finset ℕ) (k : ℕ) (B : Finset ℕ) (Z : ℝ)
    (c : ℕ → ℂ) (q r : ℕ → ℕ) (lo hi : ℕ) :
    clippedAxisSum S B Z c q r lo hi =
      clippedAxisSum (S.filter (· ≤ k)) B Z c q r lo hi +
      clippedAxisSum (S.filter (fun a => ¬ a ≤ k)) B Z c q r lo hi := by
  unfold clippedAxisSum
  rw [←sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [weakCut,weakCut,weakCut,filter_comm,filter_comm (p := fun a => ¬ a ≤ k)]
  exact (sum_filter_add_sum_filter_not ..).symm

theorem charge_blocks {N T lo hi A V R : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hr : 1 ≤ R) (hv : 1 ≤ V) (hv' : V ≤ R^4) (ha : R^4 ≤ A)
    (hl : N ≤ lo) (hu : hi ≤ T) (hz : (N:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*N^2)
    (L : ℕ) (hs : S ⊆ Ioc A (A+R^4*L))
    (hcap : ∀ a ∈ S, 10^12*(R^4)^19*a ≤ N ∧ T+a ≤ V*N)
    (l u : ℕ) {c : ℕ → ℂ} (hc : ∀ a ∈ S, ‖c a‖ ≤ 1) (q r : ℕ → ℕ) :
    (R:ℝ)*‖clippedAxisSum S (Ioc l u) Z c q r lo hi‖ ≤ 8*V*axisSlots N A (R^4*L) := by
  induction L generalizing S A with
  | zero =>
    have ht : S=∅ := by simpa using hs
    simp [ht,clippedAxisSum,weakCut,axisSlots]
  | succ L ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x,hx⟩ := he
      have hx' := (mem_Ioc.mp (hs hx)).1
      let k := A+R^4
      have h0 : S.filter (· ≤ k) ⊆ Ioc A k := by
        intro a hi
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hs (mem_filter.mp hi).1)).1,(mem_filter.mp hi).2⟩
      have h1 := local_axis_charge hr hv hv' ha
        ((Nat.mul_le_mul_left _ hx'.le).trans (hcap x hx).1)
        ((Nat.add_le_add_left hx'.le T).trans (hcap x hx).2) hl hu hz hz' h0 l u
        (fun a hi => hc a (mem_filter.mp hi).1) q r
      have h2 : S.filter (fun a => ¬ a ≤ k) ⊆ Ioc k (k+R^4*L) := by
        intro a hi
        obtain ⟨h,h'⟩ := mem_filter.mp hi
        refine mem_Ioc.mpr ⟨lt_of_not_ge h',?_⟩
        have h3 := (mem_Ioc.mp (hs h)).2
        rw [Nat.mul_succ] at h3
        unfold k
        linarith
      have h4 := ih (ha.trans (Nat.le_add_right ..)) h2
        (fun a hi => hcap a (mem_filter.mp hi).1) (fun a hi => hc a (mem_filter.mp hi).1)
      rw [cut_axis_rows S k,show R^4*L.succ=R^4+R^4*L by rw [Nat.mul_succ,add_comm],axis_slots_add]
      apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg R)).trans
      rw [Nat.cast_add,mul_add,mul_add]
      exact add_le_add h1 h4
    simp [not_nonempty_iff_eq_empty.mp he,clippedAxisSum,weakCut]
    positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
