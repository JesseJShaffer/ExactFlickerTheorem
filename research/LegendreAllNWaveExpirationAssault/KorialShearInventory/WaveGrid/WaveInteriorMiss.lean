import WaveHeadHarmonic
import WaveInteriorPrice
import WaveTerminalDecay
import WaveTerminalPrice
import WaveScanScale
import WaveTailFloor
import WaveTensorScale
import WaveTensorPrice
import WaveGridSplit
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {n t a : ℕ}

theorem wave_interior_rung (ha : 1 ≤ a) (hn : (48*a)^3 ≤ n) (ht : t ∈ freshGaps n 2)
    {S : Finset ℕ} (hs : WaveAxisBank n (scanY n 2) S) :
    let y := scanY n 2
    waveTensorCost n t (waveExactRadius n) y ≤ waveInteriorPrice n t y S +
      65*(genPrimorial n:ℚ)/(64*a*harmonicQ y) := by
  intro y
  let H := harmonicQ y
  let W : ℚ := genPrimorial n
  have hn' : 256 ≤ n := le_trans (by norm_num : 256 ≤ (48*1)^3)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) 3).trans hn)
  have h0 : 48*a ≤ n := (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _).trans hn
  have ha' : 0 < (a:ℚ) := Nat.cast_pos.mpr ha
  have hh : 0 < H := (wave_head_reciprocal hn').1
  have hw : 0 ≤ W := Nat.cast_nonneg _
  have hq : genPrimeAt (n+1) ≤ y := wave_next_head (show 3 ≤ n by linarith)
  have hy : y ∈ Icc 1 (scanY n 2) := mem_Icc.mpr ⟨(genPrimeAt_prime _).one_le.trans hq,le_rfl⟩
  have hi : 48*a*H ≤ ((n:ℚ)+2)^3 := by
    have hnq : 48*(a:ℚ) ≤ n := by exact_mod_cast h0
    rw [pow_succ']
    exact mul_le_mul (by linarith only [hnq]) (wave_harmonic_height hn') hh.le (by positivity)
  have hu : 3*W/(4*((n:ℚ)+2)^3)+W/(a*H) ≤ 65*W/(64*a*H) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hi hw]
  apply (wave_interior_price hn' ht hy hs).trans
  rw [add_left_comm]
  exact add_le_add le_rfl ((add_le_add le_rfl (wave_terminal_rung ha hn)).trans hu)

/-- A failing trough must still pay the interior even after a uniform allowance
    for every top label and every moderate read. -/
theorem wave_interior_miss (ha : 1 ≤ a) (hn : (48*a)^3 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      (∀ R, ¬ WaveGridRoom n t R) ∧
      ∀ R, ∀ S, WaveAxisBank n (scanY n 2) S →
           let y := scanY n 2
           (waveBase n t).card - ((waveOuter n t R).card:ℚ) - waveDC n t y -
             waveInteriorPrice n t y S ≤ 65*(genPrimorial n:ℚ)/(64*a*harmonicQ y) := by
  have hn' : 3 ≤ n := le_trans (by norm_num : 3 ≤ (48*1)^3)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) 3).trans hn)
  have he := mt (wave_grid_tail99 hn') hf
  push Not at he
  obtain ⟨t,ht,hm,h⟩ := he
  refine ⟨t,ht,hm,fun r => (h r).1,?_⟩
  intro r S hs y
  have hy : y ∈ Icc 1 (scanY n 2) :=
    mem_Icc.mpr ⟨(genPrimeAt_prime _).one_le.trans (wave_next_head hn'),le_rfl⟩
  have hh : (waveBase n t).card - ((waveOuter n t r).card:ℚ) ≤
      waveDC n t y + waveTensorCost n t (waveExactRadius n) y :=
    le_of_not_gt fun hlt => (h r).2 ⟨y,hy,hlt⟩
  linarith only [hh,wave_interior_rung ha hn ht hs]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
