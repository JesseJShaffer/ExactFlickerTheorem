import DepthPairTensor
import DepthShearReturn
import DepthReferenceFloor
import DepthTerminalAward
import TensorMean
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b : ℕ}

def pulseDividend (N b : ℕ) : ℚ := ∑ x ∈ headRows N b, terminalBonus N b x

theorem credited_contact_floor (hb : N < (b+1)^3) :
    let A := headRows N b
    let S := gapPrimes b N
    (A.card:ℚ) + rungContacts N A S + pulseDividend N b ≤
      ((A.filter Nat.Prime).card:ℚ) + labelHits A b N := by
  have h := sum_le_sum (fun x (hx : x ∈ headRows N b) => terminal_row_bound hb hx)
  have hcounts : (∑ x ∈ headRows N b, (((gapPrimes b N).filter (· ∣ x)).card:ℚ)) =
      ∑ p ∈ gapPrimes b N, ((strikeOn (headRows N b) p).card:ℚ) := by
    simp only [strikeOn,←sum_boole]
    rw [sum_comm]
  dsimp only [rungAt] at h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    rung_swap,sum_boole,hcounts] at h
  exact h

theorem credited_reference_floor (hb : N < (b+1)^3) :
    let A := headRows N b
    rungReference N b * A.card + pulseDividend N b ≤
      ((A.filter Nat.Prime).card:ℚ) + depthReturn N b := by
  have h := credited_contact_floor hb
  dsimp only at h ⊢
  linarith only [h,depth_return_balance N b]

theorem credited_clipped_floor (hl : 1800000 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    (A.card:ℚ)/160 + pulseDividend N b ≤
      ((A.filter Nat.Prime).card:ℚ) + depthReturn N b := by
  dsimp only
  refine le_trans (add_le_add_left ?_ _) (credited_reference_floor (icbrtNat_spec N).2)
  rw [div_eq_inv_mul,←one_div]
  exact mul_le_mul_of_nonneg_right (depth_reference_floor hl) (Nat.cast_nonneg _)

theorem credited_clipped_survival (hl : 1800000 ≤ Nat.log 2 N)
    (h : depthReturn N (icbrtNat N) - pulseDividend N (icbrtNat N) <
      ((headRows N (icbrtNat N)).card:ℚ)/160) : FirstWave.ShellPrime N := by
  have he := credited_clipped_floor hl
  dsimp only at he
  have hp : (0:ℚ) < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [he,h]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
