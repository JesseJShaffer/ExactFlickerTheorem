import AnalyticSlopeSteps
import AnalyticClipSupports
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

def labelShare (p : ℕ) (k : ℕ) (L : ℝ) (S : Finset ℕ) :=
  if p ∈ S then Real.log p * railTop L S ^ k else 0

def entryShare (a : ℕ → ℝ) (p : ℕ) (k : ℕ) (L : ℝ) (S : Finset ℕ) :=
  a p * rampTail (railTop L S) p ^ k

/-- Insertion of p reduces the available height by exactly its logarithm
until the new support no longer fits. -/
theorem label_drop {S : Finset ℕ} (hp : p ∉ S) (L : ℝ) :
    rampTail (railTop L S) p = railTop L (insert p S) := by
  unfold railTop rampTail railLog
  rw [sum_insert hp]
  have ht := Real.log_natCast_nonneg p
  rcases le_total 0 (L-∑ q ∈ S, Real.log q) with h|h
  · rw [max_eq_left h,sub_sub,add_comm (Real.log p)]
  rw [max_eq_right h,max_eq_right (by linarith),max_eq_right (by linarith)]

/-- Pair the supports differing only at p. The read on the already
occupied side reuses its own height, so the bracket has no floor error. -/
theorem replacement_share (hp : p ∈ pulseBank b) (k : ℕ) (L : ℝ) :
    railArea (pulseBank b) (entryShare (fun q => Real.log q/q) p k L) ≤
      railArea (pulseBank b) (labelShare p k L) ∧
    railArea (pulseBank b) (labelShare p k L) ≤
      railArea (pulseBank b) (entryShare (fun q => Real.log q/(q-1:ℝ)) p k L) := by
  have hp' := (mem_filter.mp hp).2
  have hv : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
  have hn : (p:ℝ) ≠ 0 := by linarith
  have hm : (p:ℝ)-1 ≠ 0 := by linarith
  constructor <;> rw [rail_area_split hp,rail_area_split hp,railArea,railArea,
    ←sum_add_distrib,←sum_add_distrib] <;> refine sum_le_sum fun S hs => ?_
  · have h : p ∉ S := fun he => notMem_erase _ _ (mem_powerset.mp hs he)
    have hr : rampTail (railTop L (insert p S)) p ≤ railTop L (insert p S) :=
      max_le (sub_le_self _ (Real.log_natCast_nonneg p)) (le_max_right ..)
    simp only [entryShare,labelShare,mem_insert_self,h,ite_false,ite_true,label_drop h,
      rail_mass_insert hp' h,mul_zero,zero_add]
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ rampTail (railTop L (insert p S)) p from le_max_right ..) hr k)
      (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu
      (div_nonneg (rail_mass_nonneg _) (by linarith)))) ?_
    apply le_of_eq
    field_simp
    ring
  have h : p ∉ S := fun he => notMem_erase _ _ (mem_powerset.mp hs he)
  simp only [entryShare,labelShare,mem_insert_self,h,ite_false,ite_true,label_drop h,
    rail_mass_insert hp' h,mul_zero,zero_add]
  have hv' := rail_mass_nonneg S
  have hl := Real.log_natCast_nonneg p
  have hr : 0 ≤ rampTail (railTop L (insert p S)) p := le_max_right ..
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply le_of_eq
  ring

theorem label_total (b k : ℕ) (L : ℝ) :
    (∑ p ∈ pulseBank b, railArea (pulseBank b) (labelShare p k L)) =
    railArea (pulseBank b) (fun S => railLog S * railTop L S ^ k) := by
  unfold railArea
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  simp only [←mul_sum,labelShare,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (mem_powerset.mp hs),←sum_mul,railLog]

theorem entry_total (a : ℕ → ℝ) (b k : ℕ) (L : ℝ) :
    (∑ p ∈ pulseBank b, railArea (pulseBank b) (entryShare a p k L)) =
    railArea (pulseBank b) (fun S =>
      ∑ p ∈ pulseBank b, a p * rampTail (railTop L S) p ^ k) := by
  simp only [railArea,entryShare,mul_sum]
  rw [sum_comm]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
