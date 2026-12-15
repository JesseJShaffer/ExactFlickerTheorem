import LabelTicks
import LabelSpan
import EvenLabelEnergy
import ComplementMatching
import LiftedColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b H t : ℕ}

theorem tick_partition (N b H : ℕ) :
    occupiedTicks H (contacts N b) =
      (Ico N.sqrt (gridRoot N)).biUnion fun t => occupiedTicks H (labelSlice N b t) := by
  ext k
  constructor
  · intro h
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i.1,(mem_sigma.mp hi).1,
      mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,hk⟩⟩
  intro h
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp ht
  exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hk⟩

theorem tick_energy_partition (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1) :
    tickEnergy N H (contacts N b) =
      ∑ t ∈ Ico N.sqrt (gridRoot N), tickEnergy N H (labelSlice N b t) := by
  have hd : (↑(Ico N.sqrt (gridRoot N)) : Set ℕ).PairwiseDisjoint
      (fun t => occupiedTicks H (labelSlice N b t)) := by
    intro t _ u _ h
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i,hi,hik⟩ := mem_biUnion.mp hk
    obtain ⟨j,hj,hjk⟩ := mem_biUnion.mp hk'
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨hj,hu⟩ := mem_filter.mp hj
    exact h (ht.symm.trans ((tick_owner hn h2 hh hi hj hik hjk).trans hu))
  rw [tickEnergy,tick_partition,sum_biUnion hd]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro k hk
  obtain ⟨i,hi,hik⟩ := mem_biUnion.mp hk
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  apply congrArg (fun x : ℤ => x^2)
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro j hj hx
  exact ite_eq_right (fun hjk => hx (mem_filter.mpr ⟨hj,(tick_owner hn h2 hh hj hi hjk hik).trans ht⟩))

/-- All distant pairs are bounded by a single signed, short-window energy. -/
theorem short_window_bound (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1) :
    (H:ℤ)^2 * earlyMoment N b ≤
      ((N:ℤ)+H*gridRoot N)*tickEnergy N H (contacts N b) := by
  rw [tick_energy_partition hn h2 hh,earlyMoment,mul_sum,mul_sum]
  apply sum_le_sum
  intro t ht
  have hs := tick_square N H (labelSlice N b t)
  rw [label_slice_sum ht] at hs
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg t)).trans ?_
  rw [←mul_assoc]
  have he : 0 ≤ tickEnergy N H (labelSlice N b t) := sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tick_span_bound (H:=H) (N:=N) (t:=t) h2) he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
