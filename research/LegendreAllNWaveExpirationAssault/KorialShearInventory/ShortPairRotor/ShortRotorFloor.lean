import ShortLaneTransfer
import ShortLaneFlux
import ShortRotorPanel
import ShortRotorCount
import ShortOwnerCrossing
import DepthLaneReference
import DepthLaneTransfer
import DepthPairGrid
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

theorem short_diagonal (hj : 100000 ≤ j) (hn : 2^(18*j) ≤ N) :
    1 - gapRate (icbrtNat N) N + shortFlux (laneRate N j) ≤
      edgeReference N (icbrtNat N) + gapRate (icbrtNat N) N / 10000 := by
  let S := gapPrimes (icbrtNat N) N
  have hi := sum_le_sum (s:=S) fun p hp => sum_le_sum (s:=S) (fun _ hq => short_lane_smaller hj hn hp hq)
  have d (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ S, if p = q then (1/(p:ℚ))/10000 else 0) = (1/(p:ℚ))/10000 := by
    rw [sum_ite_eq,ite_eq_left hp]
  simp only [sum_add_distrib] at hi
  rw [sum_congr rfl d] at hi
  rw [short_lane_expand (by linarith : 0 < j) hn,edgeReference,add_assoc]
  apply add_le_add_right
  simpa only [S,gapRate,div_eq_mul_inv,←sum_mul] using hi

/-- Only single labels and bilateral products through N enter this center. -/
theorem short_reference_floor (hl : 1800000 ≤ Nat.log 2 N) :
    (1:ℚ)/40 ≤ edgeReference N (icbrtNat N) := by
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
  have h := short_flux_mono (fun _ hi => lane_cap hj hu hi)
  have ht := (sum_le_sum fun _ hi => lane_cap hj hu hi).trans lane_cap_sum
  rw [lanes_mass (by linarith : 0 < j) hn] at h ht
  linarith only [short_diagonal hj hn,lane_cap_sum,short_flux_cap,h,ht]

theorem short_uniform_floor (hl : 1800000 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    (A.card:ℚ)/40 + 2 * (crossedRows N b).card ≤ ((A.filter Nat.Prime).card:ℚ) + edgeReturn N b + rotorTax N b := by
  dsimp only
  refine le_trans (add_le_add_left ?_ _) (short_rotor_floor (icbrtNat_spec N).2)
  rw [div_eq_inv_mul,←one_div]
  exact mul_le_mul_of_nonneg_right (short_reference_floor hl) (Nat.cast_nonneg _)

theorem short_rotor_survival (hl : 1800000 ≤ Nat.log 2 N)
    (h : edgeReturn N (icbrtNat N) + rotorTax N (icbrtNat N) -
      2 * (crossedRows N (icbrtNat N)).card <
      ((headRows N (icbrtNat N)).card:ℚ)/40) : FirstWave.ShellPrime N := by
  have he := short_uniform_floor hl
  dsimp only at he
  have hp : (0:ℚ) < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [he,h]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
