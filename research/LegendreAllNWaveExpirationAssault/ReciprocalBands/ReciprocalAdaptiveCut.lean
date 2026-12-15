import ReciprocalPhaseDepth
import CrossingRulerThreshold
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

variable {N y z x : ℕ}

def phaseTarget (N : ℕ) := irootExec (N^4) 9

theorem phase_target_fit (hl : 4000000000 ≤ Nat.log 2 N) :
    phaseHead N ≤ phaseTarget N ∧ phaseTarget N ≤ N.sqrt ∧ N^4 < (phaseTarget N+1)^9 := by
  have h := irootExec_spec (X := N^4) (by norm_num : 1 ≤ 9)
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hi : phaseHead N ^ 9 ≤ N := by
    rw [phaseHead,←pow_mul]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hf)
      ((by norm_num : (3:ℕ)*9 ≤ 2840).trans he)).trans hs
  refine ⟨(le_irootExec_iff (by norm_num : 1 ≤ 9)).mpr (hi.trans
    (Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) _)),?_,h.2⟩
  rw [Nat.le_sqrt,←sq]
  by_contra! ht
  have hp : 0 < phaseTarget N := Nat.pos_of_ne_zero (by
    intro hq
    rw [hq] at ht
    simp at ht)
  have hu := Nat.pow_lt_pow_left ht (by norm_num : (4:ℕ) ≠ 0)
  rw [←pow_mul] at hu
  exact hu.not_ge ((Nat.pow_le_pow_right hp (by norm_num : 2*4 ≤ 9)).trans h.1)

theorem phase_target_cross (hn : 0 < N) (hy : N^4 < (y+1)^9)
    (hz : N*N+2*N < (z+1)^3) : N < (y+1)*(z+1) := by
  have hh : N < (y+1)^3 := by
    by_contra! h
    have ht := Nat.pow_le_pow_left h 3
    rw [←pow_mul] at ht
    exact hy.not_ge (ht.trans (Nat.pow_le_pow_right hn (by norm_num : 3 ≤ 4)))
  by_contra! he
  have ht := Nat.pow_le_pow_left he 3
  rw [mul_pow] at ht
  have hw : N*(N*N) < (y+1)^3 * (z+1)^3 :=
    (Nat.mul_lt_mul_of_pos_left ((Nat.le_add_right _ _).trans_lt hz) hn).trans_le
      (Nat.mul_le_mul_right _ hh.le)
  rw [show N*(N*N) = N^3 by ring] at hw
  exact hw.not_ge ht

/-- Every terminal clock stops before its fifth tick, repeats included. -/
theorem phase_target_slots (hy : 3 ≤ y) (hh : N^4 < (y+1)^9)
    (hn : 2 ≤ N) (hx : x ∈ shellSet N) (hc : isZRough y x) : bigOmega x < 5 := by
  have hu : x^2 ≤ 4*N^4 := calc
    _ ≤ (2*N^2)^2 := Nat.pow_le_pow_left ((Finset.mem_Ioc.mp hx).2.trans
      (by nlinarith only [Nat.mul_le_mul_right N hn])) _
    _ = _ := by ring
  have he : 4*N^4 < ((y+1)^5)^2 := by
    rw [←pow_mul,show 5*2 = 9+1 by norm_num,pow_succ (y+1) 9,mul_comm _ (y+1)]
    exact (Nat.mul_lt_mul_of_pos_left hh (by norm_num : 0 < 4)).trans_le
      (Nat.mul_le_mul_right _ (by linarith))
  exact power_stretch_reverse_backfill_omega_lt
    ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hx).1) hc
    (lt_of_not_ge fun h => (hu.trans_lt he).not_ge (Nat.pow_le_pow_left h 2))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
