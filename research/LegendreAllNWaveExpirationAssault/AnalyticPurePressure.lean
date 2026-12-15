import AnalyticDeepMask
import AnalyticSurvivingOwners
import AnalyticLateCost
import AnalyticReferenceHead
import StablePrimeRanks
import PowerTailPayment
import RankRulerSchedule
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open FirstWave

noncomputable def purePressure (N : ℕ) :=
  (∑ v ∈ pureOwners N (rankRuler N), logHold N v) - earlierGrid N (rankRuler N)

theorem remove_repeated_holds (N z : ℕ) :
    (∑ v ∈ openOwners N z, logHold N v) ≤
      (∑ v ∈ pureOwners N z, logHold N v) + ∑ v ∈ latePowers N z 1, logHold N v := by
  have he : openOwners N z ⊆ pureOwners N z ∪ latePowers N z 1 := by
    intro v hv
    by_cases h : v ∈ latePowers N z 1
    · exact mem_union.mpr (Or.inr h)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hv,h⟩))
  rw [←sum_union (show Disjoint (pureOwners N z) (latePowers N z 1)
    from disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)]
  exact sum_le_sum_of_subset_of_nonneg he fun _ _ _ => log_hold_nonneg ..

theorem half_rim_volume {N : ℕ} (hn : 30 ≤ N) : N^2 ≤ 2*heldVolume N := by
  have h1 : 3*N ≤ 10*(N/3) := by
    linarith only [Nat.lt_mul_div_succ N (by norm_num : 0 < 3),hn]
  have h2 : 5*N ≤ 3*(2*N-N/3) := by
    linarith only [Nat.mul_div_le N 3,Nat.sub_add_cancel
      ((Nat.div_le_self N 3).trans (Nat.le_mul_of_pos_left N (by norm_num : 0 < 2)))]
  unfold heldVolume
  linarith only [Nat.mul_le_mul h1 h2]

/-- A missed shell puts a fixed positive excess entirely on finitely many
pure indexed species. This is a necessary condition on a weighted sum. -/
theorem pure_pressure_of_miss {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hm : ¬ShellPrime N) :
    124*(heldVolume N:ℝ) < 125*purePressure N := by
  have hu : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hv : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hu
  have h := deep_mask_reserve hl
  rw [missed_stack_exact (by linarith only [hu]) hm] at h
  have hp : (0:ℝ) < N := by exact_mod_cast (by linarith only [hu] : 0<N)
  unfold purePressure
  linarith only [h,hv,remove_repeated_holds N (rankRuler N),
    log_hold_omission hl,sq_pos_of_pos hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
