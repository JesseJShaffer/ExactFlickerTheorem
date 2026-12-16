import DepthSignedTensor
import DepthPairGrid
import DepthPairBudget
import OctaveCapacity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N p q j i l : ℕ}

def partnerCap (i l : ℕ) : ℚ :=
  if i+l ≤ 21 then ((i:ℚ)+l+2)/36 else 0

theorem partner_cap_half (hi : i ∈ Ico 6 18) :
    ∑ l ∈ Ico 6 18, partnerCap i l * octaveCap l ≤ 1/2 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  rw [sum_Ico_eq_sum_range]
  interval_cases i <;> norm_num [partnerCap,octaveCap,sum_range_succ]

theorem pair_lane_range (hj : 100000 ≤ j) (hu : N < 2^(18*j+18))
    (hp : p ∈ depthSlice N j i) (hq : q ∈ depthSlice N j l)
    (he : (p*q)^6 ≤ N^7) : i+l ≤ 21 := by
  have hx : 2^(i*j+l*j) ≤ p*q := by
    rw [pow_add]
    exact Nat.mul_le_mul (lane_left hp).le (lane_left hq).le
  have hh := ((Nat.pow_le_pow_left hx 6).trans he).trans_lt
    (Nat.pow_lt_pow_left hu (by norm_num))
  rw [←pow_mul,←pow_mul] at hh
  have h := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hh
  exact le_of_not_gt fun hf => by nlinarith only [h,hj,Nat.mul_le_mul_right j hf]

theorem lane_share_cap (hj : 0 < j) (hn : 2^(18*j) ≤ N) (hi : i < 17)
    (hp : p ∈ depthSlice N j i) : rungShare N p ≤ ((i:ℚ)+1)/36 := by
  have hd : Nat.log 2 p ≤ (i+1)*j := by
    apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    exact (Nat.pow_log_le_self _ (mem_filter.mp (mem_filter.mp hp).1).2.ne_zero).trans
      (lane_right hj hi hp)
  have he : 36*j ≤ Nat.log 2 (N*N+2*N) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [show 36*j = 18*j+18*j by ring,pow_add]
    exact (Nat.mul_le_mul hn hn).trans (Nat.le_add_right ..)
  have hpos : 0 < Nat.log 2 (N*N+2*N) := (Nat.mul_pos (by norm_num) hj).trans_le he
  rw [rungShare,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show Nat.log 2 p * 36 ≤ (i+1)*Nat.log 2 (N*N+2*N) by
    nlinarith only [Nat.mul_le_mul_right 36 hd,Nat.mul_le_mul_left (i+1) he])

theorem lane_partner_cap (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N)
    (hu : N < 2^(18*j+18)) (hi : i ∈ Ico 6 18) (hl : l ∈ Ico 6 18)
    (hp : p ∈ depthSlice N j i) (hq : q ∈ depthSlice N j l) :
    rungPair N p q + rungPair N q p ≤ partnerCap i l := by
  by_cases hc : (p*q)^6 ≤ N^7
  · have he := pair_lane_range hj hu hp hq hc
    have h1 := (mem_Ico.mp hi).1
    have h2 := (mem_Ico.mp hl).1
    rw [partnerCap,ite_eq_left he]
    apply le_trans (add_le_add rung_pair_le rung_pair_le)
    linarith only [lane_share_cap (by linarith : 0 < j) hn (by linarith) hp,
      lane_share_cap (by linarith : 0 < j) hn (by linarith) hq]
  simp only [rungPair,Nat.mul_comm q p,hc,and_false,ite_false,add_zero,partnerCap]
  split <;> positivity

theorem weighted_partner_load (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N)
    (hu : N < 2^(18*j+18)) (hp : p ∈ gapPrimes (icbrtNat N) N) :
    0 ≤ partnerLoad N (icbrtNat N) p ∧ partnerLoad N (icbrtNat N) p ≤ 1/2 := by
  refine ⟨sum_nonneg fun _ _ => mul_nonneg
    (add_nonneg rung_pair_nonneg rung_pair_nonneg) (by positivity),?_⟩
  have hj' : 0 < j := by linarith
  have hi := lane_in_range hj' hn hp
  refine le_trans ?_ (partner_cap_half hi)
  rw [partnerLoad,←sum_fiberwise_of_maps_to (fun _ h => lane_in_range hj' hn h)]
  refine sum_le_sum fun l hl => ?_
  have hpos : 0 ≤ partnerCap (depthLane j p) l := by
    unfold partnerCap
    split <;> positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (lane_cap hj hu hl) hpos)
  rw [laneRate,mul_sum]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
    (lane_partner_cap hj hn hu hi hl (mem_filter.mpr ⟨hp,rfl⟩) hq) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
