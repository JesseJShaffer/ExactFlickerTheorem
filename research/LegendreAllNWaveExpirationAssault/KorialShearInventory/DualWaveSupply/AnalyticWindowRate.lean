import AnalyticSourceRate
import SupplyBracket
import SourcePowers
import SourceBalance
import SourceWindow
import UnitProjectionRead
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c : ℕ}
open GoldbachO1GreedyDualOffDiag
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

theorem source_rate_upper (hn : 128 ≤ n) (ht : t ∈ freshGaps n 2) :
    sourceRate n t ≤ 811/1000 + 6/(n:ℚ) := by
  have h := window_factorial_rate hn (window_head_power hn) (window_four_nine (by linarith) ht)
  have he : windowLabels n t = (Ioc (scanY n 2) (t*genPrimorial n).sqrt).filter Nat.Prime := by
    ext j
    simp only [windowLabels,sourceBank,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
  rw [sourceRate,he]
  unfold recipPrimeSum at h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

theorem supply_main_pos (n : ℕ) (hc : 1 ≤ c) : 0 < uniformSupply n c := by
  have hw : 0 < genPrimorial n := lt_of_lt_of_le Nat.two_pos (genPrimorial_two_le _)
  exact div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hw)))
    (totalG_pos (cap2Set_quadSupport n c hc))

theorem window_reserve (hn : 6000 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    47 * uniformSupply n c ≤ 250 * (uniformSupply n c * (1 - sourceRate n t)) := by
  have hr := source_rate_upper (by linarith) ht
  have he : 6/(n:ℚ) ≤ 1/1000 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n)) (by norm_num)]
    linarith only [show (6000:ℚ) ≤ n by exact_mod_cast hn]
  have h : 47 ≤ 250 * (1 - sourceRate n t) := by linarith only [he,hr]
  linarith only [mul_le_mul_of_nonneg_right h (supply_main_pos n hc).le]

theorem all_cut_pressure_floor (hn : 6000 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2), 47 * uniformSupply n c ≤ 250 * pressure n t c := by
  rw [source_floor_iff (show 3 ≤ n by linarith)] at hf
  push Not at hf
  obtain ⟨t,ht,hm,h⟩ := hf
  exact ⟨t,ht,hm,fun c hc => (window_reserve hn ht (mem_Icc.mp hc).1).trans
    (mul_le_mul_of_nonneg_left (h c hc) (by norm_num))⟩

theorem failure_on_harmonic_scale (hn : 6000 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2), 47 * (genPrimorial n:ℚ) ≤ 125 * (pressure n t c * rungPrice n c) := by
  obtain ⟨t,ht,hm,h⟩ := all_cut_pressure_floor hn hf
  refine ⟨t,ht,hm,fun c hc => ?_⟩
  have he := (supply_rung_sandwich (show 3 ≤ n by linarith) hc).2
  have hh : 0 ≤ rungPrice n c :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) he) (supply_main_pos n (mem_Icc.mp hc).1)
  linarith only [mul_le_mul_of_nonneg_right (h c hc) hh,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
