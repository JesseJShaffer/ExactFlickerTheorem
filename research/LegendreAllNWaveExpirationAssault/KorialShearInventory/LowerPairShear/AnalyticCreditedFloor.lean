import AnalyticDepthTerminal
import DepthTerminalFloor
import DepthTerminalShear
import LagClipped
import LagPower
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem credited_trimmed_floor (hl : 2^58 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    (A.card:ℚ)/200 + pulseDividend N b ≤
      ((A.filter Nat.Prime).card:ℚ) + trimmedReturn N b (lagQuota N 4000000000) := by
  have hs : 1800000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have he := depth_tail_charge hl
  dsimp only at he ⊢
  have hh : 800 * (firstHits (headRows N (icbrtNat N))
      (gapPrimes (icbrtNat N) N) (lagQuota N 4000000000):ℚ) ≤
      (headRows N (icbrtNat N)).card := by exact_mod_cast he
  linarith only [hh,depth_terminal_cost hs (lagQuota N 4000000000),credited_clipped_floor hs]

theorem credited_trimmed_survival (hl : 2^58 ≤ Nat.log 2 N)
    (h : trimmedReturn N (icbrtNat N) (lagQuota N 4000000000) -
      pulseDividend N (icbrtNat N) < ((headRows N (icbrtNat N)).card:ℚ)/200) :
    FirstWave.ShellPrime N := by
  have he := credited_trimmed_floor hl
  dsimp only at he
  have hp : (0:ℚ) < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [he,h]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
