import DepthPairBudget
import OctaveCapacity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N p q i j l : ℕ}

def depthLane (j p : ℕ) := min 17 (Nat.log 2 (p-1) / j)

def depthSlice (N j i : ℕ) :=
  (gapPrimes (icbrtNat N) N).filter (fun p => depthLane j p = i)

def laneRate (N j i : ℕ) : ℚ := ∑ p ∈ depthSlice N j i, (1:ℚ)/p

theorem lane_in_range (hj : 0 < j) (hn : 2^(18*j) ≤ N)
    (hp : p ∈ gapPrimes (icbrtNat N) N) :
    depthLane j p ∈ Ico 6 18 := by
  have hb : 2^(6*j) ≤ icbrtNat N := by
    apply le_icbrtNat_of_cube_le
    rw [←pow_mul,show 6*j*3 = 18*j by ring]
    exact hn
  have h := hb.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  exact mem_Ico.mpr ⟨le_min (by norm_num)
    ((Nat.le_div_iff_mul_le hj).mpr
      (Nat.le_log_of_pow_le (by norm_num) (Nat.le_sub_one_of_lt h))),
      (min_le_left _ _).trans_lt (by norm_num)⟩

theorem lane_left (hp : p ∈ depthSlice N j i) : 2^(i*j) < p := by
  obtain ⟨he,hm⟩ := mem_filter.mp hp
  have hl := Nat.div_mul_le_self (Nat.log 2 (p-1)) j
  have hd := (Nat.mul_le_mul_right j (hm.symm.le.trans (min_le_right _ _))).trans hl
  have hn := (mem_filter.mp he).2
  exact Nat.lt_of_le_of_lt ((Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hd).trans
    (Nat.pow_log_le_self 2 (Nat.sub_pos_of_lt hn.one_lt).ne')) (Nat.sub_one_lt hn.ne_zero)

theorem lane_right (hj : 0 < j) (hi : i < 17) (hp : p ∈ depthSlice N j i) :
    p ≤ 2^((i+1)*j) := by
  have hh := (mem_filter.mp hp).2
  unfold depthLane at hh
  have hm : Nat.log 2 (p-1) / j < i+1 := by
    exact (min_lt_iff.mp (hh.trans_lt (Nat.lt_succ_self _))).resolve_left
      (show i+1 ≤ 17 from hi).not_gt
  have he := (Nat.div_lt_iff_lt_mul hj).mp hm
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p-1)
  have hu := h.trans_le (Nat.pow_le_pow_right (by norm_num) he)
  exact (Nat.sub_add_cancel (mem_filter.mp (mem_filter.mp hp).1).2.pos).symm.le.trans hu

theorem lane_cap (hj : 100000 ≤ j) (hn : N < 2^(18*j+18)) (hi : i ∈ Ico 6 18) :
    laneRate N j i ≤ octaveCap i := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  refine slice_rate_cap hl hj (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun p hp => ⟨lane_left hp,?_⟩)
  rcases lt_or_eq_of_le (show i ≤ 17 by linarith) with h | h
  · exact (lane_right (by linarith) h hp).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_add_right ..))
  rw [h]
  exact (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.trans hn.le

theorem shallow_product (hj : 0 < j) (hn : 2^(18*j) ≤ N)
    (hi : i ∈ Ico 6 18) (hl : l ∈ Ico 6 18)
    (hp : p ∈ depthSlice N j i) (hq : q ∈ depthSlice N j l)
    (h : i+l ≤ 19) : (p*q)^6 ≤ N^7 := by
  have hi' := (mem_Ico.mp hi).1
  have hl' := (mem_Ico.mp hl).1
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul
    (lane_right hj (by linarith) hp) (lane_right hj (by linarith) hq)) 6).trans ?_
  rw [←pow_add,←pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hn 7)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith only [Nat.mul_le_mul_right j h]

theorem lane_share (hj : 100000 ≤ j) (hN : N < 2^(18*j+18)) (hp : p ∈ depthSlice N j i) :
    (i:ℚ)/37 ≤ rungShare N p := by
  have hd : i*j ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (lane_left hp).le
  have hl : Nat.log 2 (N*N+2*N) < 37*j := by
    have he : N*N+2*N < 2^(37*j) := calc
      _ < (N+1)^2 := by nlinarith
      _ ≤ (2^(18*j+18))^2 := Nat.pow_le_pow_left hN 2
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by linarith)
    exact lt_of_not_ge fun h => he.not_ge ((Nat.pow_le_pow_right (by norm_num) h).trans
      (Nat.pow_log_le_self _ (by
        have h2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
        have hn := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
        nlinarith)))
  obtain ⟨h,pp⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hpos : 0 < Nat.log 2 (N*N+2*N) := Nat.le_log_of_pow_le (by norm_num)
    (show 2^1 ≤ N*N+2*N by nlinarith [pp.two_le,(mem_Ioc.mp h).2])
  rw [rungShare,div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast (show i*Nat.log 2 (N*N+2*N) ≤ Nat.log 2 p*37 by
    nlinarith only [Nat.mul_le_mul_left i hl.le,Nat.mul_le_mul_right 37 hd])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
