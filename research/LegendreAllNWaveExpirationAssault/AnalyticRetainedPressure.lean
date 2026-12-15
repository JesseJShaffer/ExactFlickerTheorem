import AnalyticPurePressure
import AnalyticPureDecay
import AnalyticSurvivingOwners
import StablePrimeRanks
import RankRulerSchedule
import Goldbach.Research.JhObstruction.JhMarkRelay
import OwnerPairs
import Topologies.Domains.ExactExponentDomains_PrimeEx
import ExactSpecies.RSC_canonicalDefinitions
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx FirstWave
open ExactSpecies.RSC_canonicalDefinitions

def retainedRanks (N : ℕ) :=
  (pureOwners N (rankRuler N)).filter (fun v => bigOmega (pairAddress v) < 64)

noncomputable def retainedPressure (N : ℕ) :=
  (∑ v ∈ retainedRanks N, logHold N v) - earlierGrid N (rankRuler N)

theorem retained_pure_range {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) {v : ℕ × ℕ}
    (hv : v ∈ retainedRanks N) : ∃ k ∈ Icc 2 63, IsPurePk k (pairAddress v) := by
  obtain ⟨he,hh⟩ := mem_filter.mp hv
  exact ⟨_,mem_Icc.mpr ⟨(open_owner_ceiling (mem_sdiff.mp he).1
    (rank_ruler_horizon hl)).1,Nat.le_of_lt_succ hh⟩,pure_owner_purity he⟩

theorem retained_rank_split (N : ℕ) :
    purePressure N = retainedPressure N + ∑ v ∈ ranksFrom N 64, logHold N v := by
  have h := sum_filter_add_sum_filter_not (pureOwners N (rankRuler N))
    (fun v => bigOmega (pairAddress v) < 64) (logHold N)
  simp only [not_lt] at h
  unfold purePressure retainedPressure retainedRanks ranksFrom
  rw [←h]
  ring

theorem retained_pressure_of_miss {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hm : ¬ShellPrime N) :
    991*(heldVolume N:ℝ) < 1000*retainedPressure N := by
  have hp := pure_pressure_of_miss hl hm
  rw [retained_rank_split] at hp
  have h1 := geometric_log_hold (le_trans (by norm_num) hl : 568000 ≤ Nat.log 2 N) 64
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hv : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  linarith only [h1,hv,hp,sq_nonneg (N:ℝ)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
