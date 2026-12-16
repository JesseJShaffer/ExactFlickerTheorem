import WaveUnitPromotion
import WaveTensorPrice
import WaveTensorScale
import WaveGridSplit
import WaveScanScale
import WaveCapSurface
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreStage5RowSpace.LegendreStage3Tail99ExactC11Bridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave Park01Legendre942 PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open LegendreStage5RowSpaceAndStage3C11 GoldbachO1GreedyDualOffDiag
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {n t R : ℕ}

/-- Two price options on the same retained wave. All prime labels stop at the cube cut. -/
def WaveGridRoom (n t R : ℕ) : Prop :=
  (waveOuter n t R).card + (waveSurvivors n t R).card < (waveBase n t).card ∨
  2*((waveSurface n t R).card:ℚ) <
    waveH (genPrimorial n) (scanY n 2) * ((waveBase n t).card - ((waveOuter n t R).card:ℚ))

theorem wave_total_scale (n : ℕ) :
    ((genPrimorial n).totient:ℚ)*harmonicQ (scanY n 2) ≤
      genPrimorial n * totalG (cap2SetSelbergSupport n (scanY n 2)) idQ :=
  (waveH_generated_floor _ _).trans (mul_le_mul_of_nonneg_left
    (selberg_totalG_ge_coprime_harmonic_sum n _ le_rfl) (Nat.cast_nonneg _))

theorem wave_full_price (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (h : 2*((waveSurface n t R).card:ℚ) <
      waveH (genPrimorial n) (scanY n 2) * ((waveBase n t).card - ((waveOuter n t R).card:ℚ))) :
    let D := cap2SetSelbergSupport n (scanY n 2)
    mainMass n t D + errorBudget n t D < (blockPure (genPrimorial n) t 2 : ℚ) := by
  let D := cap2SetSelbergSupport n (scanY n 2)
  let P : ℚ := blockPure (genPrimorial n) t 2
  let H := waveH (genPrimorial n) (scanY n 2)
  have hy := (genPrimeAt_prime _).one_le.trans (wave_next_head hn)
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (waveH_one _ hy)
  have hg : H ≤ totalG D idQ := selberg_totalG_ge_coprime_harmonic_sum _ _ le_rfl
  have hp : ((waveBase n t).card:ℚ) - (waveOuter n t R).card ≤ P := by
    apply sub_le_iff_le_add.mpr
    unfold P
    rw [add_comm,← Nat.cast_add,wave_grid_balance hn ht]
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have ht' : 2*(cap2Card n t:ℚ) < P * totalG D idQ := calc
    _ ≤ 2*((waveSurface n t R).card:ℚ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (waveSurface_prices n t R).1) (by norm_num)
    _ < _ := h
    _ ≤ H*P := mul_le_mul_of_nonneg_left hp hH.le
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
  have hm : 2*mainMass n t D < P := by
    rw [mainMass,← mul_div_assoc]
    exact (div_lt_iff₀ (hH.trans_le hg)).mpr ht'
  rw [two_mul] at hm
  exact lt_of_le_of_lt (add_le_add le_rfl (min_le_left _ _)) hm

noncomputable def waveDC (n t c : ℕ) : ℚ :=
  (waveSurface n t (waveExactRadius n)).card / totalG (cap2SetSelbergSupport n c) idQ

def WaveTensorRoom (n t R : ℕ) : Prop :=
  ∃ c ∈ Icc 1 (scanY n 2), waveDC n t c + waveTensorCost n t (waveExactRadius n) c <
    (waveBase n t).card - ((waveOuter n t R).card:ℚ)

theorem wave_grid_tail99 (hn : 3 ≤ n)
    (h : ∀ t ∈ freshGaps n 2, dualTrough n t →
      ∃ R, WaveGridRoom n t R ∨ WaveTensorRoom n t R) :
    Tail99BlockPureFloor n := by
  intro t ht hm
  have hbal := blockPure_add_composites_eq_two_totient (genPrimorial_two_le n)
    (mem_Icc.mp (mem_filter.mp ht).1).1
  have hy := wave_next_head hn
  obtain ⟨R,(hR|hR)|⟨c,hc,hR⟩⟩ := h t ht hm
  · refine ⟨genPrimeAt (n+1),mem_Icc.mpr ⟨(genPrimeAt_prime _).pos,hy⟩,?_⟩
    dsimp only
    rw [← hbal,Nat.cast_add,(generated_first_exact hy t).1]
    have hlt := hR.trans_le (Nat.le_add_right _ (waveOuter n t R \ waveBase n t).card)
    rw [← wave_grid_balance hn ht] at hlt
    exact add_lt_add_left (Nat.cast_lt.mpr ((waveSurface_prices n t R).2.trans_lt
      (Nat.lt_of_add_lt_add_left hlt))) _
  · refine ⟨scanY n 2,mem_Icc.mpr ⟨(genPrimeAt_prime _).one_le.trans hy,le_rfl⟩,?_⟩
    dsimp only
    rw [← hbal,Nat.cast_add]
    exact add_lt_add_left (wave_full_price hn ht hR) _
  · refine ⟨c,hc,?_⟩
    dsimp only
    rw [← hbal,Nat.cast_add]
    have htop := wave_exact_radius_bound n
    rw [waveDC,(wave_grid_exact hn ht htop).2,wave_tensor_price hn ht htop] at hR
    refine add_lt_add_left (lt_of_le_of_lt (add_le_add le_rfl
      ((min_le_right _ _).trans (min_le_left _ _))) (hR.trans_le ?_)) _
    apply sub_le_iff_le_add.mpr
    rw [add_comm,← Nat.cast_add,wave_grid_balance hn ht]
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
