import DepthLaneTransfer
import DepthLaneReference
import DepthPairGrid
import DepthPairBudget
import DepthShearReturn
import OctaveCapacity
import OuterRungRate
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N j : ℕ}

theorem depth_diagonal (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N) (hu : N < 2^(18*j+18)) :
    1 - gapRate (icbrtNat N) N + laneFlux (laneRate N j) ≤
      rungReference N (icbrtNat N) + gapRate (icbrtNat N) N / 10000 := by
  let S := gapPrimes (icbrtNat N) N
  have hi := sum_le_sum (s:=S) fun p hp => sum_le_sum (s:=S) (fun _ hq => lane_smaller hj hn hu hp hq)
  have d (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ S, if p = q then (1/(p:ℚ))/10000 else 0) = (1/(p:ℚ))/10000 := by
    rw [sum_ite_eq,ite_eq_left hp]
  simp only [sum_add_distrib] at hi
  rw [sum_congr rfl d] at hi
  rw [lane_expand (by linarith : 0 < j) hn,rungReference,add_assoc]
  apply add_le_add_right
  simpa only [S,gapRate,div_eq_mul_inv,←sum_mul] using hi

/-- Uniform positive allowance, with the entire pair panel above
    the seven-sixths product cutoff omitted. -/
theorem depth_reference_floor (hl : 1800000 ≤ Nat.log 2 N) :
    (1:ℚ)/160 ≤ rungReference N (icbrtNat N) := by
  let j := Nat.log 2 N / 18
  have hj : 100000 ≤ j := (Nat.le_div_iff_mul_le (by norm_num)).mpr hl
  have hN : N ≠ 0 := fun h => by simp [h] at hl
  have hn : 2^(18*j) ≤ N :=
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self 2 hN)
  have hu : N < 2^(18*j+18) := by
    apply (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).trans_le
    apply Nat.pow_le_pow_right (by norm_num)
    have h := Nat.lt_div_mul_add (a:=Nat.log 2 N) (by norm_num : 0 < 18)
    unfold j
    linarith
  have hp (i : ℕ) (_ : i ∈ Ico 6 18) : 0 ≤ laneRate N j i :=
    sum_nonneg fun _ _ => by positivity
  have h := lane_flux_mono hp (fun _ hi => lane_cap hj hu hi)
  have ht := (sum_le_sum fun _ hi => lane_cap hj hu hi).trans lane_cap_sum
  rw [lanes_mass (by linarith : 0 < j) hn] at h ht
  linarith only [depth_diagonal hj hn hu,lane_cap_sum,lane_cap_flux,h,ht]

theorem depth_clipped_floor (hl : 1800000 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    (A.card:ℚ)/160 ≤ ((A.filter Nat.Prime).card:ℚ) + depthReturn N b := by
  dsimp only
  refine le_trans ?_ (depth_return_floor N (icbrtNat N))
  rw [div_eq_inv_mul,←one_div]
  exact mul_le_mul_of_nonneg_right (depth_reference_floor hl) (Nat.cast_nonneg _)

theorem depth_clipped_survival (hl : 1800000 ≤ Nat.log 2 N)
    (h : depthReturn N (icbrtNat N) < ((headRows N (icbrtNat N)).card:ℚ)/160) :
    FirstWave.ShellPrime N := by
  have h1 := h.trans_le (depth_clipped_floor hl)
  have h2 : (0:ℚ) < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [h1]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp h2)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
