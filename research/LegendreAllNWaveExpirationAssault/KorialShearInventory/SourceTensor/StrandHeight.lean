import StrandDiagonal
import WaveClipScales
import WaveInnerRuler
import WaveMiss
import SupplyScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.TwoRegimeLargeLcmPhysicalSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open Park01Legendre942

def rootFactor (n : ℕ) : ℕ := if 32768 ≤ n then 2 else 3

def strandHeight (n m : ℕ) := rootFactor n * (genPrimorial n).sqrt * m.sqrt

def pairBarrier (n m : ℕ) : ℕ := (if 32768 ≤ n then 1 else 4)*genPrimorial n*m

theorem inner_clip_all (hn : 32768 ≤ n) (hm : m ≤ (scanY n 2)^2) :
    1000*m*32^67 ≤ genPrimorial n := by
  have hf : 10+335 ≤ n+1 := by linarith only [hn]
  have he : 1000*32^67 ≤ (2:ℕ)^(n+1) := by
    have aux : ∀ i j : ℕ, i+j ≤ n+1 → (2:ℕ)^i*2^j ≤ 2^(n+1) :=
      fun i j h => (pow_add (2:ℕ) i j).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos h)
    exact le_trans (Nat.mul_le_mul (by norm_num : 1000 ≤ 2^10)
      (unit_pow_left (i := 5) (j := 67) (k := 335) (by norm_num))) (aux 10 335 hf)
  calc
    _ = 1000*32^67*m := by ring
    _ ≤ 2^(n+1)*scanY n 2^2 := Nat.mul_le_mul he hm
    _ ≤ _ := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (unit_scale_bound hn le_rfl)

theorem strand_diagonal_free (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ≤ scanY n 2) (hm : m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1)
    (active : Bool) :
    strandDiagonal n t m active + (pairBarrier n m : ℤ) ≤ (strandHeight n m : ℤ)^2 := by
  have hd := strand_diagonal_cap (show 3 ≤ n by linarith) ht (mem_erase.mp hm).2 active
  have h0 : 256 ≤ m := le_trans (show 256 ≤ n+1 by linarith)
    ((genPrimeAt_strictMono.id_le _).trans (wave_lcm_cut hm).1)
  have hu := (wave_lcm_cut hm).2.trans (Nat.pow_le_pow_left hc 2)
  have hr := wave_root_window hn h0
  have hl := Nat.mul_le_mul_left (genPrimorial n) h0
  have hp : 0 < m := lt_of_lt_of_le (by norm_num) h0
  refine le_trans (add_le_add hd le_rfl) ?_
  suffices h : 9*(2*genPrimorial n+m^2*(cap2ZeroFiber n t m).card)+pairBarrier n m ≤
      strandHeight n m^2 by exact_mod_cast h
  unfold strandHeight rootFactor pairBarrier
  split
  · rename_i hs
    have h := Nat.mul_le_mul_left m (wave_zero_inner (t := t) hn hp (inner_clip_all hs hu))
    linarith only [hr,hl,h,Nat.zero_le (genPrimorial n*m)]
  · have h := Nat.mul_le_mul_left m (wave_zero_six (t := t) hn hp
      ((Nat.mul_le_mul_left 3003000 hu).trans (wave_clip_scales hn).2.1))
    linarith only [hr,hl,h,Nat.zero_le (genPrimorial n*m)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
