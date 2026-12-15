import ReciprocalFixedRoots
import CrossingRulerThreshold
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

variable {N x : ℕ}

def phaseHead (N : ℕ) := phaseFactor N ^ 3

theorem phase_head_horizon (hl : 4000000000 ≤ Nat.log 2 N) :
    N < phaseHead N ^ 947 := by
  let j := Nat.log 2 N/2840
  have hj : 2840 ≤ j := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr
    (le_trans (by norm_num) hl)
  have hu : Nat.log 2 N < 2840*(j+1) := Nat.lt_mul_div_succ _ (by norm_num)
  rw [phaseHead,phaseFactor,←pow_mul,←pow_mul]
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).trans_le
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_)
  change Nat.log 2 N + 1 ≤ j*(3*947)
  linarith only [hj,hu]

theorem phase_bank_depth (hl : 4000000000 ≤ Nat.log 2 N)
    (hx : x ∈ shellSet N) (hh : isZRough (phaseHead N) x) : bigOmega x < 1894 :=
  ordered_bank_depth (phase_head_horizon hl) hx hh

theorem phase_head_place (hl : 4000000000 ≤ Nat.log 2 N) :
    phaseHead N ≤ lastRoot N := by
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hi : phaseHead N ^ 2 ≤ N.sqrt := by
    rw [Nat.le_sqrt,←sq,phaseHead,←pow_mul,←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hf) (le_trans (by norm_num : (3:ℕ)*(2*2) ≤ 2840) he)).trans hs
  exact (le_irootExec_iff (by norm_num : 1 ≤ 50)).mpr
    (by rw [show (50:ℕ) = 2*25 from rfl,pow_mul]; exact (Nat.pow_le_pow_left hi 25).trans (Nat.pow_le_pow_right ((Nat.pow_pos (Nat.pow_pos (Nat.zero_lt_of_lt hf))).trans_le hi) (by norm_num)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
