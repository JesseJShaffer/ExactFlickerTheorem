import AnalyticSampleError
import CrestBoundarySlots
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

noncomputable def phaseErrorCap (N U B m : ℕ) : ℝ :=
  (N:ℝ)*(m*((30:ℝ)*B)^2) + 2*((U:ℝ)/B+1)*m^2

theorem shift_error_charge {N U B m p L : ℕ} (x : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hb : 0 < B) (hl : L ≤ p) (hn : L ≤ N) (hu : p ≤ U) :
    ∑ s ∈ range L, |sampleError m p (x+s)| ≤ phaseErrorCap N U B m := by
  let A := boundarySlots B L p x
  have h (s : ℕ) (hs : s ∈ range L) :
      |sampleError m p (x+s)| ≤ m*((30:ℝ)*B)^2 + if s ∈ A then (m:ℝ)^2 else 0 := by
    split_ifs with he
    · exact (sample_error_unit ..).trans (le_add_of_nonneg_left (by positivity))
    rw [add_zero]
    have he' : p ≤ B*((x+s)%p) ∧ B*((x+s)%p)+p ≤ B*p := by
      simpa only [A,boundarySlots,mem_filter,hs,true_and,not_or,not_lt] using he
    exact sample_error_clear hm hp hb he'.1 he'.2
  apply (sum_le_sum h).trans
  have ha : A ⊆ range L := filter_subset ..
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,phaseErrorCap]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hs : (A.card:ℝ) ≤ 2*((p/B:ℕ)+1:ℝ) := by exact_mod_cast boundary_slot_count x hb hl hp
  apply hs.trans
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ 1) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.div_mul_le_self p B).trans hu

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
