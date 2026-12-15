import AnalyticHeldPayment
import AnalyticShiftSign
import AnalyticRemoteBalance
import AnalyticReferenceHead
import AnalyticSurvivingOwners
import AnalyticPurePressure
import RankRulerSchedule
import RemoteColumns
import OwnerPairs
import EarlierLabelCells
import StablePrimeRanks
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.JhObstruction.JhMarkRelay
import ExactSpecies.RSC_canonicalDefinitions
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx FirstWave
open ExactSpecies.RSC_canonicalDefinitions

def lowShiftOwners (N z D : ℕ) :=
  (remoteOwners N z D).filter (fun v => bigOmega (pairAddress v) ≤ 23)

theorem low_shift_shape {N D : ℕ} (hl : 568000 ≤ Nat.log 2 N) {v : ℕ × ℕ}
    (hv : v ∈ lowShiftOwners N (rankRuler N) D) :
    N*D < v.1 ∧ ∃ k ∈ Icc 2 23, IsPurePk k (pairAddress v) := by
  obtain ⟨hr,hk⟩ := mem_filter.mp hv
  obtain ⟨he,hh⟩ := mem_filter.mp hr
  exact ⟨hh,_,mem_Icc.mpr ⟨(open_owner_ceiling (mem_sdiff.mp he).1
    (rank_ruler_horizon hl)).1,hk⟩,pure_owner_purity he⟩

theorem shift_read_exact {N z D : ℕ} (hd : 1 ≤ D) :
    (∑ v ∈ remoteOwners N z D, signedHold N z D v) =
      remotePressure N z D + dormantGrid N z D := by
  rw [remotePressure,←held_payment_exact hd]
  simp only [signedHold,logHold,mul_sub,sum_sub_distrib]
  ring

theorem low_shift_bound {N D : ℕ} (hl : 568000 ≤ Nat.log 2 N) (hd : 1 ≤ D) :
    let z := rankRuler N
    remotePressure N z D + dormantGrid N z D ≤
      ∑ v ∈ lowShiftOwners N z D, signedHold N z D v := by
  intro z
  rw [←shift_read_exact hd,←sum_filter_add_sum_filter_not _ (fun v => bigOmega (pairAddress v) ≤ 23)]
  refine add_le_of_nonpos_right (sum_nonpos ?_)
  intro v hv
  exact shift_high_nonpos hl (mem_filter.mp hv).1 (lt_of_not_ge (mem_filter.mp hv).2)

/-- Residual signed exposure on the full set of remaining pure ranks. -/
theorem low_shift_of_miss {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : 2 ≤ D) (hc : D ≤ rankRuler N^40) (hm : ¬ShellPrime N) :
    let z := rankRuler N
    897*(heldVolume N:ℝ) + 1000*dormantGrid N z D <
      1000*∑ v ∈ lowShiftOwners N z D, signedHold N z D v := by
  have h := low_shift_bound (le_trans (by norm_num) hl : 568000 ≤ Nat.log 2 N)
    (le_trans (by norm_num) hd)
  dsimp only at h ⊢
  linarith only [h,pure_pressure_of_miss hl hm,remote_pressure_bound hl hd hc]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
