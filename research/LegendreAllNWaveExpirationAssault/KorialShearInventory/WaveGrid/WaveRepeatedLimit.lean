import WaveAddressPairs
import WaveTensor
import WaveClipScales
import WaveInnerRuler
import WaveUnitClip
import WaveMiss
import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.SquarefreeTailDepthAndFiberMultiplicity
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c m : ℕ}
open LegendreCubeLPFGeode

theorem wave_surface_minority (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2) :
    100*cap2Card n t ≤ 41*genPrimorial n := by
  have h3 : 3 ≤ n := by linarith
  have hy : 1 ≤ scanY n 2 := (genPrimeAt_prime _).one_le.trans (wave_next_head h3)
  have hs := (Nat.mul_le_mul_right (32^67) (Nat.mul_le_mul_left 1000 hy)).trans (wave_clip_scales hn).1
  have hz := wave_zero_inner (t := t) (m := 1) hn (by norm_num) hs
  have he : cap2Card n t ≤ 2*(cap2ZeroFiber n t 1).card := by
    simpa [cap2DivCount,cap2Card] using cap2_dual_charge (by linarith : 2 ≤ n) ht 1
  linarith only [hz,he,Nat.zero_le (genPrimorial n)]

theorem wave_repeated_inner (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) (hy : m ≤ scanY n 2) :
    1000 * waveRepeated n t m ≤ 1000*(genPrimorial n:ℤ) + 812*(genPrimorial n:ℤ)*m := by
  have h2 : 2 ≤ n := by linarith
  have he := wave_repeated_cap (by linarith : 3 ≤ n) ht hm (K := 2) (generated_fiber_le_two h2 ht)
    (fun x => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (generated_fiber_le_two h2 ht x))
  have hs := (Nat.mul_le_mul_right (32^67) (Nat.mul_le_mul_left 1000 hy)).trans (wave_clip_scales hn).1
  have hz := wave_zero_inner (t := t) hn (wave_lcm_support hm).1 hs
  have hd : 1000 * (m*cap2DivCount n t m) ≤ 406 * genPrimorial n := by
    linarith only [hz,Nat.mul_le_mul_left m (cap2_dual_charge h2 ht m)]
  have hi := Nat.mul_le_mul_left m hd
  have hc := wave_surface_minority hn ht
  push_cast at he
  zify at hi hc
  linarith only [he,hi,hc,Int.natCast_nonneg (genPrimorial n)]

theorem wave_repeated_outer (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) (hy : scanY n 2 < m)
    (hl : m ≤ scanY n 2 ^ 2) :
    50 * waveRepeated n t m ≤ 50*(genPrimorial n:ℤ) + 27*(genPrimorial n:ℤ)*m := by
  have h2 : 2 ≤ n := by linarith
  have hb := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hh : (t+2)*genPrimorial n-1 ≤ scanTop n 2 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb 2)) 1
  have hu := hh.trans_lt (wave_cut_bracket n).2
  have hc : (t+2)*genPrimorial n-1 < (scanCut n 2+1)*(scanY n 2+1)^3 :=
    hh.trans_lt (yCubeAll_spec _ _).2
  obtain ⟨hp,_,hs⟩ := wave_lcm_support hm
  have hk := cap2set_large_mark_unique (q := genPrimeAt (n+1)) hu hc hy
    (fun p h hd => hs p (Nat.mem_primeFactors.mpr ⟨h,hd,hp.ne'⟩))
  have he := wave_repeated_cap (by linarith : 3 ≤ n) ht hm (K := 1)
    (generated_fiber_le_two h2 ht) hk
  have hz := wave_zero_thirty (t := t) h2 hp
    ((Nat.mul_le_mul_left 3000 hl).trans ((Nat.mul_le_mul_right _
      (show 3000 ≤ 3003000 by norm_num)).trans (wave_clip_scales hn).2.1))
  have hd : cap2DivCount n t m ≤ (cap2ZeroFiber n t m).card := by
    apply (cap2_large_charge h2 ht hm hy).trans
    unfold largeCharge
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have hi := Nat.mul_le_mul_left m ((Nat.mul_le_mul_left 50 (Nat.mul_le_mul_left m hd)).trans hz)
  have hC := wave_surface_minority hn ht
  push_cast at he
  zify at hi hC
  linarith only [he,hi,hC,Int.natCast_nonneg (genPrimorial n)]

/-- In units of one twentieth of Wm. -/
def wavePairRate (n m : ℕ) := if m ≤ scanY n 2 then 1 else 6

theorem wave_repeated_limit (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) (hm : m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1) :
    20*waveRepeated n t m + (wavePairRate n m:ℤ)*genPrimorial n*m ≤
      20*((genPrimorial n).sqrt*(m.sqrt:ℤ))^2 := by
  obtain ⟨h1,h2⟩ := wave_lcm_cut hm
  have hl := h2.trans (Nat.pow_le_pow_left (mem_Icc.mp hc).2 2)
  have h0 : 256 ≤ m := hn.trans ((Nat.le_succ _).trans ((genPrimeAt_strictMono.id_le _).trans h1))
  have hr := wave_root_window hn h0
  have hw := Nat.mul_le_mul_left (genPrimorial n) h0
  have hp := Nat.zero_le (genPrimorial n * m)
  zify at hr hw hp
  unfold wavePairRate
  split
  next h =>
    push_cast
    linarith only [wave_repeated_inner hn ht (mem_erase.mp hm).2 h,hr,hw,hp]
  next h =>
    push_cast
    linarith only [wave_repeated_outer hn ht (mem_erase.mp hm).2 (lt_of_not_ge h) hl,hr,hw,hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
