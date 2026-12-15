import AnalyticNearRead
import AnalyticSurvivingOwners
import AnalyticLateCost
import HeldOwnerTranspose
import OwnerPairs
import StablePrimeRanks
import RulerPulsePromotion
import LayeredBank
import EarlierLabelCells
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem near_open_bound (N D z : ℕ) :
    (∑ v ∈ (pureOwners N z).filter (fun v => v.1 ≤ N*D), logHold N v) ≤
      nearRead N D (waveGate z 1) := by
  let E := (((Ioc N (N*D)).filter Nat.Prime) ×ˢ range N).filter
    (fun v => (waveGate z 1 (v.2+1))=1)
  have he : (pureOwners N z).filter (fun v => v.1 ≤ N*D) ⊆ E := by
    intro v hv
    obtain ⟨h,hD⟩ := mem_filter.mp hv
    obtain ⟨hp,hz⟩ := mem_filter.mp (mem_sdiff.mp h).1
    obtain ⟨hn,hq,_,hu,_⟩ := paid_pair_spec hp
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hD⟩,hq⟩,mem_range.mpr hu⟩,?_⟩
    simp [waveGate,prefix_pulse_eq (Nat.succ_pos _) (le_refl 1),hz]
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => log_hold_nonneg ..)).trans_eq ?_
  unfold E
  simp only [nearRead,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [held_sum_transpose (mem_Ioc.mp (mem_filter.mp hp).1).1,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [logHold,waveGate,prefix_pulse_eq (Nat.succ_pos i) (le_refl 1),
    one_dvd,and_true]
  split_ifs <;> first | contradiction | simp
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
