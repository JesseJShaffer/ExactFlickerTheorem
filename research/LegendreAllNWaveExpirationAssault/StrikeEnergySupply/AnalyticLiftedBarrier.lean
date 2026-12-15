import AnalyticSupplyHeight
import AdaptiveOwnerWindows
import TwoScreenBarrier
import PhaseSupply
import SupplyCoefficient
import LagBudget
import CrossingGram
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

theorem height_order (hb : 2000000000000 ≤ Nat.log 2 b) (h : b^3 ≤ N) :
    (2^216)^3 ≤ N := by
  have hh : 216 ≤ Nat.log 2 b := by linarith
  have hb0 : b ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at hb
    norm_num at hb
  exact le_trans (Nat.pow_le_pow_left
    ((Nat.pow_le_pow_right (by norm_num : 0 < 2) hh).trans (Nat.pow_log_le_self 2 hb0)) 3) h

theorem lifted_base_floor (hb : 2000000000000 ≤ Nat.log 2 (icbrtNat N)) :
    let b := icbrtNat N
    (N:ℚ)/(16000000*(Nat.log 2 b+1)) + mixedReturn N b ≤ liftedSupply N b := by
  obtain ⟨ha,hc⟩ := icbrtNat_spec N
  have hl := height_order hb ha
  have hn : 8 ≤ N := (show 8 ≤ (2^216)^3 by norm_num).trans hl
  have hs := (short_lift_range hn).2
  have hu := (simultaneous_supply_lower hl hc hs).1
  refine le_trans (add_le_add_left ?_ _) hu
  have he : (N:ℚ) ≤ 5000000*((Nat.log 2 (icbrtNat N):ℚ)+1)*
      (headRows N (icbrtNat N)).card := by
    exact_mod_cast cube_clear_integer hb ha (N*N)
  rw [div_le_iff₀ (by positivity)]
  linarith only [he, Nat.cast_nonneg (α:=ℚ) N]

theorem pair_raise {J F D a c : ℚ} (h : J ≤ F) (hc : (F+D)^2 ≤ a ∧ (max 0 F)^2 ≤ c) :
    (max 0 (J+D))^2 ≤ a ∧ (max 0 J)^2 ≤ c := by
  have he : J+D ≤ F+D := by linarith
  have h1 : max 0 (J+D) ≤ |F+D| := max_le (abs_nonneg _) (he.trans (le_abs_self _))
  have h2 : max 0 J ≤ max 0 F := max_le_max le_rfl h
  exact ⟨(pow_le_pow_left₀ (le_max_left ..) h1 2).trans ((sq_abs _).le.trans hc.1),
    (pow_le_pow_left₀ (le_max_left ..) h2 2).trans hc.2⟩

/-- A missed shell must simultaneously absorb the new positive baseline,
the actual signed returns and the later screen's short-source refund. -/
theorem missed_lifted_cost (hb : 2000000000000 ≤ Nat.log 2 (icbrtNat N))
    (hm : ¬ShellPrime N) (width : ℕ → ℕ) (hw : ∀ p, 0 < width p) :
    let b := icbrtNat N
    let J := (N:ℚ)/(16000000*(Nat.log 2 b+1)) + mixedReturn N b
    (max 0 (J + ∑ x ∈ headRows N b, (shortRefund N x:ℚ)))^2 ≤
      crossingWeight N N.sqrt * ownerWindowPrice N N.sqrt width ∧
    (max 0 J)^2 ≤ keyMass N * ownerWindowPrice N b width := by
  have hn : 64 ≤ N := (show 64 ≤ (2^216)^3 by norm_num).trans
    (height_order hb (icbrtNat_spec N).1)
  have hc := missed_two_screen_cost hn hm width hw
  rw [← lifted_phase_split] at hc
  exact pair_raise (lifted_base_floor hb) hc

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
