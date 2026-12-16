import WaveRepeatedLimit
import WaveAddressPairs
import WaveTensorPrice
import WaveTensorScale
import WaveExcessPrice
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c m : ℕ}

/-- Sole input from the physical marks is the signed sum over unequal addresses. -/
noncomputable def wavePairExcess (n t m : ℕ) :=
  let H := (genPrimorial n).sqrt*m.sqrt
  let d := 20*waveBetween n t m - (wavePairRate n m:ℤ)*genPrimorial n*m
  (H^2+d.toNat/20).sqrt-H

theorem wave_pair_activation (n t m : ℕ) :
    0 < wavePairExcess n t m ↔
      (wavePairRate n m:ℤ)*genPrimorial n*m + 20*(2*((genPrimorial n).sqrt*(m.sqrt:ℤ))+1) ≤
        20*waveBetween n t m := by
  let H := (genPrimorial n).sqrt*m.sqrt
  let d := 20*waveBetween n t m - (wavePairRate n m:ℤ)*genPrimorial n*m
  change 0 < (H^2+d.toNat/20).sqrt-H ↔ _
  rw [Nat.sub_pos_iff_lt,← Nat.succ_le_iff,Nat.le_sqrt]
  have hx : (H+1)*(H+1) = H^2+(2*H+1) := by ring
  rw [hx,Nat.add_le_add_iff_left,Nat.le_div_iff_mul_le (by norm_num : 0 < 20)]
  have he : (2*H+1)*20 ≤ d.toNat ↔ (((2*H+1)*20:ℕ):ℤ) ≤ d := by
    constructor
    · intro h
      have hd : 0 ≤ d := by
        by_contra! hbad
        rw [Int.toNat_of_nonpos hbad.le] at h
        linarith
      exact (Int.le_toNat hd).mp h
    · exact fun h => Int.ofNat_le.mp (h.trans (Int.self_le_toNat _))
  rw [he]
  unfold d H
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem wave_pair_read (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) (hm : m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1) :
    max (|(waveTensorRead n t (waveExactRadius n) m:ℚ)| -
        (genPrimorial n).sqrt*(m.sqrt:ℚ)) 0 ≤ wavePairExcess n t m := by
  let H := (genPrimorial n).sqrt*m.sqrt
  let T := waveTensorRead n t (waveExactRadius n) m
  let d := 20*waveBetween n t m - (wavePairRate n m:ℤ)*genPrimorial n*m
  have he : T.natAbs ≤ (H^2+d.toNat/20).sqrt := by
    rw [Nat.le_sqrt,← pow_two]
    have hh : (T.natAbs^2-H^2)*20 ≤ d.toNat := by
      rcases le_total (T.natAbs^2) (H^2) with h|h
      · rw [Nat.sub_eq_zero_of_le h,zero_mul]
        exact Nat.zero_le _
      apply Int.ofNat_le.mp
      apply le_trans _ (Int.self_le_toNat _)
      rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_pow,Int.natAbs_sq]
      unfold T H d
      push_cast
      linarith only [wave_repeated_limit hn ht hc hm,
        wave_address_split (show 3 ≤ n by linarith) ht m]
    exact tsub_le_iff_left.mp ((Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mpr hh)
  have ha : T.natAbs ≤ wavePairExcess n t m+H := he.trans le_tsub_add
  have hq := (Nat.cast_le (α := ℚ)).mpr ha
  have hT : (T.natAbs:ℚ) = |(T:ℚ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [hT,Nat.cast_add] at hq
  refine max_le (sub_le_iff_le_add.mpr ?_) (Nat.cast_nonneg _)
  simpa only [T,H,Nat.cast_mul] using hq

noncomputable def wavePairPrice (n t c : ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ (cap2LcmImage D).erase 1,
    |lambda2Weight D m| * (wavePairExcess n t m:ℚ) / m

theorem wave_distinct_price (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) :
    waveTensorCost n t (waveExactRadius n) c ≤
      3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) + wavePairPrice n t c := by
  apply (wave_tensor_excess_bound hn hc).trans
  apply add_le_add le_rfl
  exact sum_le_sum fun _ hm => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wave_pair_read hn ht hc hm) (abs_nonneg _)) (Nat.cast_nonneg _)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
