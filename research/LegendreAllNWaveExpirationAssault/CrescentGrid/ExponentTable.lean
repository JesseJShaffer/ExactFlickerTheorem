import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx

/-- Joint multiplicity, support and full divisor count up to fourth order. -/
def towerState (m w t : ℕ) : Prop :=
  (m = 0 ∧ w = 0 ∧ t = 1) ∨ (m = 1 ∧ w = 1 ∧ t = 2) ∨
  (m = 2 ∧ w = 1 ∧ t = 3) ∨ (m = 2 ∧ w = 2 ∧ t = 4) ∨
  (m = 3 ∧ w = 1 ∧ t = 4) ∨ (m = 3 ∧ w = 2 ∧ t = 6) ∨
  (m = 3 ∧ w = 3 ∧ t = 8) ∨ (m = 4 ∧ w = 1 ∧ t = 5) ∨
  (m = 4 ∧ w = 2 ∧ t = 8) ∨ (m = 4 ∧ w = 2 ∧ t = 9) ∨
  (m = 4 ∧ w = 3 ∧ t = 12) ∨ (m = 4 ∧ w = 4 ∧ t = 16)

theorem tower_step {m w t e : ℕ} (hs : towerState m w t) (hp : 1 ≤ e)
    (ht : e + m < 5) : towerState (e+m) (w+1) ((e+1)*t) := by
  unfold towerState at hs
  rcases hs with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  all_goals have : e ≤ 4 := by linarith only [ht]
  all_goals interval_cases e <;> norm_num at ht <;> norm_num [towerState]

theorem tower_read {x : ℕ} (hx : 1 ≤ x) (ht : bigOmega x < 5) :
    towerState (bigOmega x) (smallOmega x) (divisorCountTau x) := by
  have aux (S : Finset ℕ) (hS : S ⊆ primeDivisorSupport x)
      (hm : ∑ p ∈ S, eDepthExec x p < 5) :
      towerState (∑ p ∈ S, eDepthExec x p) S.card (∏ p ∈ S, (eDepthExec x p+1)) := by
    induction S using Finset.induction_on with
    | empty => simp [towerState]
    | @insert p S hp ih =>
      obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hx).mp (hS (mem_insert_self p S))
      rw [sum_insert hp] at hm
      rw [sum_insert hp,card_insert_of_notMem hp,prod_insert hp]
      exact tower_step (ih (subset_trans (subset_insert p S) hS)
        ((Nat.le_add_left _ _).trans_lt hm)) ((depth_gate pp hx).mpr (by rwa [pow_one])) hm
  exact aux _ (Subset.refl _) ht

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
