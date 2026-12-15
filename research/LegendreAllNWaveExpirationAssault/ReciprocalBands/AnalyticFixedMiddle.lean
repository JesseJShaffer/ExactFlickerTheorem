import AnalyticFixedReserve
import AnalyticMiddleReserve
import ReciprocalFixedRoots
import RankRulerSchedule
import AnalyticBankBudget
import AnalyticTerminalReserve
import AnalyticTerminalPower
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticClipTransfer
import ReciprocalBandBalance
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

noncomputable section

/-- Both endpoints of the unresolved sum are explicit powers. The only
    scale hypothesis is on the shell index itself. -/
theorem fixed_middle_reserve {N : ℕ} (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := rankRuler N
    let b := lastRoot N
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(473/10000) + headGain r * screenSum N r (mixCredit y z) +
      headGain b * screenSum N b (middleReturn b y z) ≤
      headGain b * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ priceBand r b, signedChange N p (bandValue y z) := by
  let b := lastRoot N
  let y := N.sqrt
  let z := icbrtNat (N*N+2*N)
  obtain ⟨hr,ht,_⟩ := rank_bank_cost hl
  obtain ⟨hrb,hy,he'⟩ := last_root_place (le_trans (by norm_num) hl)
  have he := he'.le
  have hlb := ht.trans (Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hr))
    (show (rankRuler N:ℝ) ≤ lastRoot N by exact_mod_cast hrb))
  have hb := hr.trans hrb
  have h2 : 2 ≤ y := le_trans (by linarith : 2 ≤ b) hy
  have h1 : 1 ≤ y.sqrt := Nat.sqrt_pos.mpr (by linarith)
  have h3 := terminal_depth_fits hb he
  have hn : N ≤ (y+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt N).le
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hh' := fixed_screen_reserve hl (hrb.trans hy) hz (Nat.sqrt_le_self N) hn
  dsimp only at hh'
  rw [between_head_change hrb N (bandValue y z)] at hh'
  have ht := signed_head_prime_floor hy (shell_cross_cut N) (icbrtNat_spec _).2
    (fun _ => y.sqrt) (fun _ _ => ⟨h1,h3⟩)
  have hbill := terminal_power_interval hb hlb hy he (Nat.sqrt_le N)
  have hnn : 0 ≤ screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hnn).trans ht)
    (gain_pos b).le
  dsimp only [y,z] at hh' hf hbill ⊢
  linarith only [hh',hf,hbill]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
