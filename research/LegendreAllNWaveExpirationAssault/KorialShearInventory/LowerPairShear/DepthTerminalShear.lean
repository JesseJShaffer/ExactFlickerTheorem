import DepthSignedTensor
import DepthShearReturn
import DepthLoadRange
import LagClipped
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open LegendreClosure.KorialFTDMFilterBank
variable {N p M b : ℕ}

def trimmedReturn (N b M : ℕ) : ℚ :=
  -(∑ p ∈ gapPrimes b N, if 2*N < M*p then 0 else tiltedSingle N b p) - panelTensor N b

theorem shear_terminal_width (hp : 0 < p) (hm : 2*N < M*p) :
    channelHitCount (headRows N b) p ≤ M := by
  rw [channelHitCount,headRows,bilateral_shear _ _ hp]
  split
  · refine (card_filter_le ..).trans ?_
    rw [Nat.card_Ioc]
    have h := Nat.lt_div_mul_add (a:=N*N) hp
    have hh : (N*N+2*N)/p < N*N/p+M+1 := by
      rw [Nat.div_lt_iff_lt_mul hp]
      linarith only [h,hm]
    exact Nat.sub_le_iff_le_add.mpr (by linarith)
  exact Nat.zero_le _

theorem single_load_range (hl : 1800000 ≤ Nat.log 2 N)
    (hp : p ∈ gapPrimes (icbrtNat N) N) :
    1/2 ≤ 1-partnerLoad N (icbrtNat N) p ∧ 1-partnerLoad N (icbrtNat N) p ≤ 1 := by
  let j := Nat.log 2 N / 18
  have hj : 100000 ≤ j := (Nat.le_div_iff_mul_le (by norm_num)).mpr hl
  have hn : 2^(18*j) ≤ N := (Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 (by rintro rfl; norm_num at hl))
  have hu : N < 2^(18*j+18) := by
    apply (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).trans_le
    apply Nat.pow_le_pow_right (by norm_num)
    have h := Nat.lt_div_mul_add (a:=Nat.log 2 N) (by norm_num : 0 < 18)
    unfold j
    linarith
  obtain ⟨hd,he⟩ := weighted_partner_load hj hn hu hp
  constructor <;> linarith

theorem tilted_lower (hl : 1800000 ≤ Nat.log 2 N)
    (hp : p ∈ gapPrimes (icbrtNat N) N) :
    -(channelHitCount (headRows N (icbrtNat N)) p:ℚ) ≤ tiltedSingle N (icbrtNat N) p := by
  let A := headRows N (icbrtNat N)
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
  have he : (compensation (fun _ => 1) A p:ℚ)/p =
      A.card/(p:ℚ) - channelHitCount A p := by
    simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one,channelHitCount,strikeOn]
    push_cast
    field_simp
  rw [tiltedSingle,he,mul_sub]
  have ht := single_load_range hl hp
  have hh := mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (channelHitCount A p) :
    (0:ℚ) ≤ _)
  have hc := mul_nonneg (show 0 ≤ 1-partnerLoad N (icbrtNat N) p by linarith [ht.1])
    (show (0:ℚ) ≤ A.card/(p:ℚ) by positivity)
  linarith only [hh,hc]

theorem depth_terminal_cost (hl : 1800000 ≤ Nat.log 2 N) (M : ℕ) :
    let b := icbrtNat N
    depthReturn N b ≤ trimmedReturn N b M + firstHits (headRows N b) (gapPrimes b N) M := by
  let b := icbrtNat N
  have h (p : ℕ) (hp : p ∈ gapPrimes b N) :
      (if 2*N < M*p then (0:ℚ) else tiltedSingle N b p) ≤
      tiltedSingle N b p + (↑(min M (channelHitCount (headRows N b) p)):ℚ) := by
    split
    · rename_i h
      rw [min_eq_right (shear_terminal_width (mem_filter.mp hp).2.pos h)]
      exact neg_le_iff_add_nonneg.mp (tilted_lower hl hp)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he := sum_le_sum h
  rw [sum_add_distrib,←Nat.cast_sum] at he
  dsimp only [trimmedReturn,firstHits]
  linarith only [he,depth_tensor_identity N b]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
