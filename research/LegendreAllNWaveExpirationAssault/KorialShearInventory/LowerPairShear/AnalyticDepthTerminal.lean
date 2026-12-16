import AnalyticFirstHits
import AnalyticPairStarts
import PairHeadRoom
import LagQuotaRoom
import LagScale
import LagPower
import LagClipped
import DepthTerminalShear
import DepthReferenceFloor
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N k : ℕ}

theorem depth_power_slack (hk : 58 ≤ k) :
    8000000000 * (80000*(2*k+9)+5) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    linarith only [ih,Nat.zero_le k]

theorem depth_tail_room (hl : 2^58 ≤ Nat.log 2 N) :
    4000000000 * (80000 * (Nat.log 2 (lagQuota N 4000000000 * lagScale N ^ 2) + 7) + 5)
      ≤ lagScale N := by
  let j := lagDepth N 4000000000
  let B := lagScale N
  have hB : 2^58 ≤ B := hl.trans (Nat.le_add_right ..)
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hj : 800000000000000*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hk : 58 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hb.ne').mpr hB
  have hE : B^2 < 2^(2*(Nat.log 2 B+1)) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) B) (by norm_num)
  have hh : 2^j*B^2 < 2^(j+2*(Nat.log 2 B+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hE (by positivity)
  have hg := Nat.log_lt_of_lt_pow (by positivity : 2^j*B^2 ≠ 0) hh
  have he := (depth_power_slack hk).trans (Nat.pow_log_le_self 2 hb.ne')
  change 4000000000 * (80000 * (Nat.log 2 (2^j * B ^ 2) + 7) + 5) ≤ B
  linarith only [hg,he,hj,show Nat.log 2 N ≤ B from Nat.le_add_right ..,hl]

theorem depth_tail_charge (hl : 2^58 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    800 * firstHits (headRows N b) (gapPrimes b N) (lagQuota N 4000000000) ≤
      (headRows N b).card := by
  let M := lagQuota N 4000000000
  let b := icbrtNat N
  have h0 : 2^53 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hm : 1 ≤ M := Nat.one_le_two_pow
  have hu : M ≤ lagQuota N 160000000 :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.div_le_div_left (by norm_num :
      200000*160000000 ≤ 200000*4000000000) (by norm_num))
  have hx := (quota_input_room h0 hm hu).1
  have hs : gapPrimes b N ⊆ gapPrimes 0 N := by
    intro p hp
    obtain ⟨he,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,(mem_Ioc.mp he).2⟩,pp⟩
  have h := first_hits_bound (N:=N) (M:=M) (le_trans (by norm_num) hl) hm hx
    ((Nat.sqrt_le_self _).trans (pair_head_room h0).1) (A:=headRows N b) (Subset.refl _) hs
  have hb : 0 < lagScale N := by unfold lagScale; positivity
  have hc : 4000000000 * lagScale N * firstHits (headRows N b) (gapPrimes b N) M ≤ N := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_left 4000000000 h,Nat.mul_le_mul_left N (depth_tail_room hl)]
  dsimp only
  apply le_of_mul_le_mul_left _ (show 0 < 5000000 * lagScale N by positivity)
  linarith only [hc,cube_pair_floor h0]

/-- Only short marginal columns and the clipped tensor remain. -/
theorem trimmed_depth_floor (hl : 2^58 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    (A.card:ℚ)/200 ≤ ((A.filter Nat.Prime).card:ℚ) +
      trimmedReturn N b (lagQuota N 4000000000) := by
  have hs : 1800000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have he := depth_tail_charge hl
  dsimp only at he ⊢
  have hh : 800 * (firstHits (headRows N (icbrtNat N))
      (gapPrimes (icbrtNat N) N) (lagQuota N 4000000000):ℚ) ≤
      (headRows N (icbrtNat N)).card := by exact_mod_cast he
  linarith only [hh,depth_terminal_cost hs (lagQuota N 4000000000),depth_clipped_floor hs]

theorem trimmed_depth_survival (hl : 2^58 ≤ Nat.log 2 N)
    (h : trimmedReturn N (icbrtNat N) (lagQuota N 4000000000) <
      ((headRows N (icbrtNat N)).card:ℚ)/200) : FirstWave.ShellPrime N := by
  have he := h.trans_le (trimmed_depth_floor hl)
  have hp : (0:ℚ) < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [he]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
