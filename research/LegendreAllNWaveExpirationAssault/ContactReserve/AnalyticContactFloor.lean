import AnalyticContactPrice
import AnalyticContactSupply
import ContactQuota
import ContactScale
import ContactTiles
import ContactCredit
import LagScale
import ReciprocalPhaseDepth
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar FirstWave
variable {N W M k : ℕ}

/-- A two-direction count approximates the whole prime count to any
    specified precision. The ruler may depend on the shell. -/
theorem contact_approximation (hl : 4000000000 ≤ Nat.log 2 N)
    (hw : contactRuler (phaseHead N) W) (hm : contactRoom N W k M) :
    let P := ((shellSet N).filter Nat.Prime).card
    P ≤ (contactRead N W M).card ∧ k*lagScale N*((contactRead N W M).card - P) < N := by
  have hn : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hl
  have hy := contact_top_le hl
  have he := contact_order hl
  have h := contact_read_price hy hw (contact_cost hn (contact_label_price hl) he.2.1 hm)
  rwa [contact_prime_read (he.1.trans hy)] at h

theorem contact_shell_survives (hl : 4000000000 ≤ Nat.log 2 N)
    (hw : contactRuler (phaseHead N) W) (hm : contactRoom N W k M)
    (h : N ≤ k*lagScale N*(contactRead N W M).card) : ShellPrime N := by
  have he := (contact_approximation hl hw hm).2
  apply contact_window_alive
  rw [contact_prime_read ((contact_order hl).1.trans (contact_top_le hl))]
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht,Nat.sub_zero] at he
  exact he.not_ge h

/-- One need only expose 1/(29 k) of this window. The extra hits on
    the removed part reduce this count target. -/
theorem contact_fraction_survives (hl : 4000000000 ≤ Nat.log 2 N)
    (hw : contactRuler (phaseHead N) W) (hm : contactRoom N W k M)
    (h : (contactWindow N).card ≤ 29*k*(contactRead N W M).card +
        contactCredit N (phaseHead N) (contactTop N)) : ShellPrime N := by
  apply contact_shell_survives hl hw hm
  linarith only [Nat.mul_le_mul_left (lagScale N) h,contact_supply hl]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
