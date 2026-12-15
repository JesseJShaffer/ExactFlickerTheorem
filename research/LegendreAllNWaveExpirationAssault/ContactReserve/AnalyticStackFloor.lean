import ContactRegular
import ContactStackScale
import ContactScale
import ContactQuota
import ContactCredit
import LagScale
import AnalyticContactSupply
import AnalyticContactHigh
import ReciprocalPhaseDepth
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave

variable {N k : ℕ}

/-- All rulers and all proper sources use this one exceptional set. -/
theorem stack_loss_bound (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    10*k*lagScale N*(stackExceptions N k).card < N := by
  have hn : 0 < N := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hl
  have he := stack_loss_price (contactWindow N) (phaseHead N) (contactTop N)
    (stackCut N k) (stackWidth N k) (stackDepth N k)
  unfold stackExceptions
  linarith only [Nat.mul_le_mul_left (k*lagScale N) he,stack_high_cost hl h,
    stack_low_cost hl h,hn]

theorem stack_simultaneous_approximation (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    let P := ((shellSet N).filter Nat.Prime).card
    P ≤ (stackWhole N k).card ∧ 10*k*lagScale N*((stackWhole N k).card - P) < N := by
  intro P
  obtain ⟨h1,h2⟩ := stack_whole_bounds hl h
  rw [contact_prime_read ((contact_order hl).1.trans (contact_top_le hl))] at h1 h2
  refine ⟨h1,lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (stack_loss_bound hl h)⟩
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact h2

theorem stack_shell_survives (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (he : (contactWindow N).card ≤ 290*k*(stackWhole N k).card +
        contactCredit N (phaseHead N) (contactTop N)) : ShellPrime N := by
  have hs := (stack_simultaneous_approximation hl h).2
  apply contact_window_alive
  rw [contact_prime_read ((contact_order hl).1.trans (contact_top_le hl))]
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht,Nat.sub_zero] at hs
  linarith only [hs,Nat.mul_le_mul_left (lagScale N) he,contact_supply hl]

theorem stack_unconditional_margin (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    290*k*(stackExceptions N k).card + contactCredit N (phaseHead N) (contactTop N) <
      (contactWindow N).card := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (lagScale N))
  linarith only [stack_loss_bound hl h,contact_supply hl]

theorem stack_first_precision (hl : 4000000000 ≤ Nat.log 2 N) : stackFits N 1 :=
  ⟨le_rfl,(Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr (le_trans (by norm_num) hl)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
