import AnalyticPurePressure
import AnalyticSurvivingOwners
import AnalyticNearOwners
import AnalyticNearExcess
import AnalyticNearRead
import AnalyticNearScale
import AnalyticTailGrid
import AnalyticRemoteGrid
import AnalyticSignedRankLimit
import AnalyticHighOwnerSign
import AnalyticOwnerDividend
import RemoteColumns
import StablePrimeRanks
import RimCut
import RankRulerSchedule
import OwnerPairs
import LayeredBank
import AnalyticReferenceHead
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx FirstWave

noncomputable def remotePressure (N z D : ℕ) :=
  (∑ v ∈ remoteOwners N z D, logHold N v) - remoteGrid N z (rimCut N D)

theorem remote_pressure_bound {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : 2 ≤ D) (hc : D ≤ rankRuler N^40) :
    200*(purePressure N - remotePressure N (rankRuler N) D) ≤ 19*heldVolume N := by
  let z := rankRuler N
  obtain ⟨ha,hb,_⟩ := near_axis_cap hl hc
  have h := remote_grid_exact (N:=N) (z:=z) (rim_cut_bracket hd (ha.trans hb)).1
  have he := sum_filter_add_sum_filter_not (pureOwners N z)
    (fun v => v.1 ≤ N*D) (logHold N)
  simp only [not_le] at he
  have ht := near_excess hl hd hc
  dsimp only at ht
  change 200*((∑ v ∈ pureOwners N z, logHold N v) - earlierGrid N z -
    ((∑ v ∈ (pureOwners N z).filter (fun v => N*D < v.1), logHold N v) -
      remoteGrid N z (rimCut N D))) ≤ _
  change 200*(nearRead N D (waveGate z 1) - tailGrid N (rimCut N D) (waveGate z 1)) ≤ _ at ht
  linarith only [h,he,ht,near_open_bound N D z]

noncomputable def residualGrid (N z D : ℕ) :=
  remoteGrid N z (rimCut N D) - ∑ v ∈ remoteOwners N z D, rowDividend N z v

theorem residual_grid_nonneg {N z D : ℕ} (hd : 1 ≤ D) : 0 ≤ residualGrid N z D :=
  sub_nonneg.mpr (remote_grid_dividend hd)

def remoteExposed (N z D : ℕ) := (remoteOwners N z D).filter
  (fun v => bigOmega (pairAddress v) ≤ 26)

theorem remote_pressure_rank {N D : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    let z := rankRuler N
    remotePressure N z D + residualGrid N z D ≤
      ∑ v ∈ remoteExposed N z D, ownerBalance N z v := by
  intro z
  have hh : remotePressure N z D + residualGrid N z D =
      ∑ v ∈ remoteOwners N z D, ownerBalance N z v := by
    simp only [remotePressure,residualGrid,ownerBalance,sum_sub_distrib]
    ring
  rw [hh,←sum_filter_add_sum_filter_not _ (fun v => bigOmega (pairAddress v) ≤ 26)]
  refine add_le_of_nonpos_right (sum_nonpos ?_)
  intro v hv
  exact high_owner_nonpos hl (mem_filter.mp (mem_filter.mp hv).1).1
    (lt_of_not_ge (mem_filter.mp hv).2)

/-- Uniformly for every integer cutoff in this range. Negative balances
are retained on all the remaining low ranks. -/
theorem remote_pressure_of_miss {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : 2 ≤ D) (hc : D ≤ rankRuler N^40) (hm : ¬ShellPrime N) :
    let z := rankRuler N
    897*(heldVolume N:ℝ) + 1000*residualGrid N z D <
      1000*∑ v ∈ remoteExposed N z D, ownerBalance N z v := by
  intro z
  have h := remote_pressure_rank (D:=D) (le_trans (by norm_num) hl : 568000 ≤ Nat.log 2 N)
  unfold z
  dsimp only at h
  linarith only [h,pure_pressure_of_miss hl hm,remote_pressure_bound hl hd hc]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
