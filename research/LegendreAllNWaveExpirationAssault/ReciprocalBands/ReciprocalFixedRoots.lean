import RankRulerSchedule
import ReciprocalBankScale
import LimitsAndBounds.GPFownershipRules
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

variable {N x : ℕ}

def lastRoot (N : ℕ) := irootExec (N.sqrt^49) 50

theorem last_root_place (hl : 568000 ≤ Nat.log 2 N) :
    rankRuler N ≤ lastRoot N ∧ lastRoot N ≤ N.sqrt ∧
    N.sqrt^49 < (lastRoot N+1)^50 := by
  have hi := irootExec_spec (X := N.sqrt^49) (by norm_num : 1 ≤ 50)
  have hh : rankRuler N^100 ≤ N :=
    (rank_power_fits hl).trans ((Nat.le_self_pow (by norm_num : (9:ℕ) ≠ 0) _).trans
      (short_scale_room hl).2.1)
  have hs : rankRuler N^50 ≤ N.sqrt := by
    rw [Nat.le_sqrt,←sq,←pow_mul]
    exact hh
  have h1 : 1 ≤ N.sqrt := (Nat.zero_lt_of_lt (rank_ruler_under hl).1).trans_le (Nat.le_self_pow (by norm_num : (50:ℕ) ≠ 0)
    (rankRuler N) |>.trans hs)
  refine ⟨(le_irootExec_iff (by norm_num : 1 ≤ 50)).mpr (hs.trans
    (Nat.le_self_pow (by norm_num : (49:ℕ) ≠ 0) _)),?_,hi.2⟩
  by_contra! ht
  exact (Nat.pow_lt_pow_left ht (by norm_num : (50:ℕ) ≠ 0)).not_ge
    (hi.1.trans (Nat.pow_le_pow_right h1 (by norm_num : 49 ≤ 50)))

theorem ordered_bank_depth {r k : ℕ} (hu : N < r^k) (hx : x ∈ shellSet N)
    (hh : isZRough r x) : bigOmega x < k*2 := by
  have hm := mem_Ioc.mp hx
  have ht : x < (N+1)^2 := hm.2.trans_lt (by nlinarith)
  have hf : N+1 ≤ (r+1)^k := hu.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _)
  apply power_stretch_reverse_backfill_omega_lt ((Nat.zero_le _).trans_lt hm.1) hh
  exact ht.trans_le ((Nat.pow_le_pow_left hf 2).trans_eq (pow_mul _ k 2).symm)

/-- No unbounded-depth family remains once this initial bank is paid. -/
theorem fixed_bank_depth (hl : 568000 ≤ Nat.log 2 N) (hx : x ∈ shellSet N)
    (hh : isZRough (rankRuler N) x) : bigOmega x < 2272000 :=
  ordered_bank_depth (rank_ruler_horizon hl) hx hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
