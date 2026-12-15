import LagScale
import CrossingRulerThreshold
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {k B N : ℕ}

theorem start_height_room (hk : 53 ≤ k) :
    200000000 * (80000*(2*k+9)+5) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ]
    linarith

theorem start_log_room (h : 2^53 ≤ B) :
    200000000 * (80000*(Nat.log 2 (1*B^2)+7)+5) ≤ B := by
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : 0 < 2^53) h
  have hk : 53 ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hb.ne').mpr h
  have hu : B^2 < 2^(2*(Nat.log 2 B+1)) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) _) (by norm_num)
  have hh := (Nat.log_lt_of_lt_pow (by positivity : B^2 ≠ 0) hu)
  have he := (start_height_room hk).trans (Nat.pow_log_le_self 2 hb.ne')
  rw [one_mul]
  linarith only [hh,he]

theorem pair_head_room (hl : 2^53 ≤ Nat.log 2 N) :
    phaseFactor N ≤ icbrtNat N ∧
    2000000000000 ≤ Nat.log 2 (icbrtNat N) ∧
    40000000000000000 * lagScale N ^ 2 ≤ icbrtNat N ∧
    1 * lagScale N ^ 2 ≤ phaseFactor N ^ 3 := by
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hh,_,e,he,heN⟩ := phase_factor_room (by linarith)
  have hf : 0 < phaseFactor N := by linarith
  have ho : phaseFactor N ≤ icbrtNat N := le_icbrtNat_of_cube_le
    ((Nat.pow_le_pow_right hf (show 3 ≤ e by linarith)).trans heN)
  have hL := lag_quartic_room hl'
  have hB : 2^53 ≤ lagScale N := hl.trans (Nat.le_add_right ..)
  have hbig : 40000000000000000 ≤ 304 * lagScale N ^ 2 :=
    le_trans (by norm_num : 40000000000000000 ≤ 304 * (2^53 : ℕ) ^ 2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))
  have hwide : 40000000000000000 * lagScale N ^ 2 ≤ phaseFactor N :=
    (Nat.mul_le_mul_right _ hbig).trans (by rw [mul_assoc,←pow_add]; exact hL)
  refine ⟨ho,?_,hwide.trans ho,?_⟩
  · have hlog := Nat.log_mono_right (b:=2) ho
    rw [phaseFactor,Nat.log_pow (by norm_num : 1 < 2)] at hlog
    refine le_trans ?_ hlog
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (le_trans (by norm_num) hl)
  exact (Nat.mul_le_mul_right _ (by norm_num : 1 ≤ 40000000000000000)).trans
    (hwide.trans (Nat.le_self_pow (by norm_num) _))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
