import UpperPool
import PairBalance
import PairBandRead
import AnalyticPressureThreshold
import AnalyticPairBound
import AnalyticPairStarts
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

/-- No loss for duplicate pairs is needed when the two bands are read together. -/
theorem missed_pool_pressure (hl : 2^53 ≤ Nat.log 2 N) (hm : ¬ ShellPrime N) (L : ℤ) :
    let b := icbrtNat N
    let A := (headRows N b).card
    ((39*(A:ℤ) + 40*lowerCredit N b)^2 ≤ 480*upperPool N b L) ∧
      upperPool N b L ≤ exteriorPool N b L := by
  let b := icbrtNat N
  let z := gridRoot N
  let A := (headRows N b).card
  have hb : N < (b+1)^3 := (icbrtNat_spec N).2
  obtain ⟨h2,_,_,hr⟩ := large_pair_inputs hl
  have hz : (headRows N b).filter Nat.Prime = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨ha,hw⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    exact hm ⟨x,hp,ha,by linarith only [hw]⟩
  have he := band_read_terminal hb
  rw [hz,card_empty,←Nat.cast_sum] at he
  have hc : (bandRead N b z:ℚ) + lowerCredit N b = 0 := by exact_mod_cast he
  have hd : (A:ℚ) ≤ bandRead N b z + columnStarts N b z + afterBoth N b z := by
    exact_mod_cast pair_balance b (grid_root_le N)
  have hf : 40*(columnStarts N b z:ℚ) ≤ A := by exact_mod_cast column_start_share hl le_rfl
  have hx : 39*(A:ℚ) + 40*lowerCredit N b ≤ 40*afterBoth N b z := by
    linarith only [hc,hd,hf]
  have hy := pow_le_pow_left₀ (by positivity) hx 2
  have he' := (after_both_square N b z).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))
  have hu : (jointExposure N b z:ℚ) ≤ upperPool N b L := by
    exact_mod_cast pooled_upper_debit hb h2 L
  refine ⟨?_,pool_le_exterior hb h2 L⟩
  have h : (39*(A:ℚ) + 40*lowerCredit N b)^2 ≤ 480*upperPool N b L := by
    linarith only [hy,he',hu]
  exact_mod_cast h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
