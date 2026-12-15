import AnalyticHighOwnerSign
import AnalyticPurePressure
import AnalyticOwnerDividend
import AnalyticSurvivingOwners
import StablePrimeRanks
import RankRulerSchedule
import OwnerPairs
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.JhObstruction.JhMarkRelay
import ExactSpecies.RSC_canonicalDefinitions
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx FirstWave
open ExactSpecies.RSC_canonicalDefinitions

noncomputable def ownerBalance (N z : ℕ) (v : ℕ × ℕ) :=
  logHold N v - rowDividend N z v

theorem same_grid_balance (N : ℕ) :
    let z := rankRuler N
    (∑ v ∈ pureOwners N z, ownerBalance N z v) =
      purePressure N + unassignedGrid N z := by
  intro z
  simp only [ownerBalance,sum_sub_distrib,purePressure]
  rw [←common_grid_payment]
  dsimp [z]
  ring

def exposedOwners (N z : ℕ) :=
  (pureOwners N z).filter (fun v => bigOmega (pairAddress v) ≤ 26)

theorem exposed_range {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) {v : ℕ × ℕ}
    (hv : v ∈ exposedOwners N (rankRuler N)) : ∃ k ∈ Icc 2 26, IsPurePk k (pairAddress v) := by
  obtain ⟨he,hh⟩ := mem_filter.mp hv
  exact ⟨_,mem_Icc.mpr ⟨(open_owner_ceiling (mem_sdiff.mp he).1
    (rank_ruler_horizon hl)).1,hh⟩,pure_owner_purity he⟩

theorem positive_ranks_only {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    let z := rankRuler N
    purePressure N + unassignedGrid N z ≤
      ∑ v ∈ exposedOwners N z, ownerBalance N z v := by
  intro z
  rw [←same_grid_balance]
  have hid := sum_filter_add_sum_filter_not (pureOwners N z)
    (fun v => bigOmega (pairAddress v) ≤ 26) (ownerBalance N z)
  rw [←hid]
  refine add_le_of_nonpos_right (sum_nonpos ?_)
  intro v hv
  exact high_owner_nonpos hl (mem_filter.mp hv).1 (lt_of_not_ge (mem_filter.mp hv).2)

/-- A miss requires this net excess even after keeping the negative
contributions at ranks two through twenty-six. -/
theorem signed_rank_pressure {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hm : ¬ShellPrime N) :
    let z := rankRuler N
    124*(heldVolume N:ℝ) + 125*unassignedGrid N z <
      125*(∑ v ∈ exposedOwners N z, ownerBalance N z v) := by
  have hh := positive_ranks_only (le_trans (by norm_num) hl : 568000 ≤ Nat.log 2 N)
  dsimp at hh ⊢
  linarith only [pure_pressure_of_miss hl hm,hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
