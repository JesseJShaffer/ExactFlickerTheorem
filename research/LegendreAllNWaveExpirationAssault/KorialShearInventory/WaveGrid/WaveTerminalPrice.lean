import WaveClipScales
import WaveInnerRuler
import WaveAxisWeights
import WaveRepeatedLimit
import WaveMiss
import WaveTensorPrice
import WaveTensorScale
import WaveTerminalWeights
import WaveTerminalPacking
import WaveTerminalMass
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c m : ℕ} {B : Finset ℕ}
open GoldbachO1GreedyDualOffDiag

theorem wave_long_price (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c))
    (hy : scanY n 2 < m) :
    |(waveTensorRead n t (waveExactRadius n) m:ℚ)| ≤ 41*(genPrimorial n:ℚ)/100 := by
  have h2 : 2 ≤ n := by linarith
  have hp := (mem_Icc.mp hc).1.trans_lt ((mem_Icc.mp hc).2.trans_lt hy)
  have hl := (wave_lcm_cut (mem_erase.mpr ⟨hp.ne',hm⟩)).2.trans
    (Nat.pow_le_pow_left (mem_Icc.mp hc).2 2)
  have hz := wave_zero_six (t := t) hn (zero_lt_one.trans hp)
    ((Nat.mul_le_mul_left 3003000 hl).trans (wave_clip_scales hn).2.1)
  have hd : cap2DivCount n t m ≤ (cap2ZeroFiber n t m).card := by
    apply (cap2_large_charge h2 ht hm hy).trans
    unfold largeCharge
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have he := wave_tensor_count (show 3 ≤ n by linarith) ht (wave_exact_radius_bound n) hm
  have hi := (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left m hd)).trans hz
  have hs := wave_surface_minority hn ht
  have hh : 100*|waveTensorRead n t (waveExactRadius n) m| ≤ 41*(genPrimorial n:ℤ) := by
    zify at hi hs
    rw [← abs_of_nonneg (by norm_num : (0:ℤ) ≤ 100),← abs_mul,abs_le]
    constructor
    · linarith only [he,hs,Int.natCast_nonneg (genPrimorial n),
        mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg (cap2DivCount n t m))]
    · linarith only [he,hi,Int.natCast_nonneg (cap2Card n t)]
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<100),mul_comm,← Int.cast_abs]
  exact_mod_cast hh

def WaveAxisBank (n c : ℕ) (B : Finset ℕ) : Prop :=
  B ⊆ cap2SetSelbergSupport n c ∧
    (∑ i ∈ B, |best (cap2SetSelbergSupport n c) idQ i|/(i:ℚ)) * totalG (cap2SetSelbergSupport n c) idQ ≤ 1/3

theorem wave_empty_bank (n c : ℕ) : WaveAxisBank n c ∅ := by
  norm_num [WaveAxisBank]

theorem wave_terminal_fraction (hn : 256 ≤ n) (hc : 1 ≤ c) (hb : WaveAxisBank n c B) :
    (41:ℚ)/100 * (totalG (waveTerminal n c) idQ /
        totalG (cap2SetSelbergSupport n c) idQ + ∑ i ∈ B, |best (cap2SetSelbergSupport n c) idQ i|/(i:ℚ))^2 ≤
      5/(2*totalG (cap2SetSelbergSupport n c) idQ ^2) := by
  have hp : 16 ≤ (genPrimeAt (n+1)).sqrt := Nat.le_sqrt.mpr
    ((show 16*16 ≤ n+1 by linarith).trans (genPrimeAt_strictMono.id_le _))
  have hk : (16:ℚ) ≤ (genPrimeAt (n+1)).sqrt := by exact_mod_cast hp
  have hs := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 15)
    (show 15 ≤ ((genPrimeAt (n+1)).sqrt:ℚ)-1 by linarith only [hk])
  have hl : totalG (waveTerminal n c) idQ ≤ 32/15 := by
    linarith only [wave_terminal_mass (by linarith : 3 ≤ n) hc,hs]
  have h0 : 0 ≤ totalG (waveTerminal n c) idQ :=
    sum_nonneg fun i _ => by rw [kernelG_id_eq_totient]; positivity
  have hg := totalG_pos (cap2Set_quadSupport n c hc)
  let G := totalG (cap2SetSelbergSupport n c) idQ
  let K := ∑ i ∈ B, |best (cap2SetSelbergSupport n c) idQ i|/(i:ℚ)
  let T := totalG (waveTerminal n c) idQ
  have hh : T+K*G ≤ 37/15 := by
    have he : K*G ≤ 1/3 := hb.2
    unfold T
    linarith only [hl,he]
  have hk : 0 ≤ K := sum_nonneg fun i _ => by positivity
  have ht : 0 ≤ T+K*G := add_nonneg h0 (mul_nonneg hk hg.le)
  have hp' : 0 < G := hg
  change 41/100 * (T/G + K)^2 ≤ 5/(2*G^2)
  rw [show T/G+K = (T+K*G)/G by field_simp,div_pow]
  field_simp
  linarith only [pow_le_pow_left₀ ht hh 2]

/-- Uniform over every fresh position. No estimate for the number of marked
    rows of any particular species enters the terminal coefficient sum. -/
theorem wave_terminal_price (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) (hb : WaveAxisBank n c B) :
    let D := cap2SetSelbergSupport n c
    ∑ m ∈ waveTopLabels n c B, |lambda2Weight D m| *
      |(waveTensorRead n t (waveExactRadius n) m:ℚ)| / m ≤
        5*(genPrimorial n:ℚ)/(2*totalG D idQ ^2) := by
  intro D
  let w : ℚ := genPrimorial n
  calc
    _ ≤ 41*w/100 * ∑ m ∈ waveTopLabels n c B, |lambda2Weight D m|/m := by
      rw [mul_sum]
      refine sum_le_sum fun m hm => ?_
      rw [← mul_div_assoc,mul_comm (41*w/100)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (wave_long_price hn ht hc (mem_filter.mp hm).1 (mem_filter.mp hm).2.1)
        (abs_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ 41*w/100 * (totalG (waveTerminal n c) idQ / totalG D idQ + ∑ i ∈ B, |best (cap2SetSelbergSupport n c) idQ i|/(i:ℚ))^2 :=
      mul_le_mul_of_nonneg_left (wave_top_weights hc hb.1) (by unfold w; positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (wave_terminal_fraction hn (mem_Icc.mp hc).1 hb)
        (Nat.cast_nonneg (genPrimorial n): 0 ≤ (genPrimorial n:ℚ))
      unfold w D
      convert hh using 1 <;> ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
