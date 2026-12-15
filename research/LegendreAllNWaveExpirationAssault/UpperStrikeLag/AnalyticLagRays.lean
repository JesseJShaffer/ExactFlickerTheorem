import AnalyticLagArc
import AnalyticLagScale
import LagScale
import AnalyticShortWindow
import AnalyticLiftedTensor
import AnalyticRayScreen
import AnalyticPivotRates
import ReciprocalBankScale
import CrossingRulerThreshold
import LayeredBank
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
variable {N A D r : ℕ}

theorem lag_ray_accuracy (hl : 568000 ≤ Nat.log 2 N) (ha : shortStart N ≤ A)
    (ha' : A ≤ N) :
    let F := phaseFactor N
    let L := lagShift N
    let T := (L:ℝ)*↑(2*N-L:ℕ)*internalPrice N A
    ∀ m : ℕ, 1 ≤ m → m ≤ F → |rayRead N A L (gridBit m) - T/m| ≤ (L:ℝ)*N/F := by
  intro F L T m hm hm'
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hf,_,e,he,hs⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hp : 0 < (F:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hf)
  obtain ⟨_,h2,_,h3⟩ := lag_shift_room hl
  have hc : 2*N-L+L ≤ 2*N := (Nat.sub_add_cancel (by
    linarith only [h2,Nat.zero_le N] : lagShift N ≤ 2*N)).le
  have hbill : F * |m * internalRead N A L (fun j => b_pulse_z j m) - T| ≤ (L:ℝ)*N := by
    unfold T
    rw [internal_pulse_sum N A L hm]
    apply le_of_mul_le_mul_left _ hp
    rw [←mul_assoc,←sq]
    refine (lag_suffix_error hf he hs hm hm' ha ha' hc).trans ?_
    have hw : 152*(lagScale N:ℝ)^2*N ≤ (F:ℝ)*L := by exact_mod_cast h3
    have ht := (lag_harmonic_range hl).2.2.2
    have hm0 := mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ 152*(lagScale N:ℝ)*(N:ℝ)^2)
    rw [lagScale,Nat.cast_add,Nat.cast_ofNat] at hw hm0
    unfold sourceRate
    linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) N),hm0]
  rw [ray_grid_bit _ _ _ hm]
  apply le_trans _ ((le_div_iff₀' hp).mpr hbill)
  have hv : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans_eq ?_
  rw [←abs_of_pos h1,←abs_mul,abs_of_pos h1,mul_sub,mul_div_cancel₀ _ h1.ne']

theorem lag_screen_read (hl : 568000 ≤ Nat.log 2 N) (hd : 1 ≤ D)
    (hf : D ≤ phaseFactor N^3) (hr : (phaseFactor N).sqrt ≤ r) :
    let H : ℝ := harmonicQ (phaseFactor N).sqrt
    let L := lagShift N
    H * internalRead N (N/D) L (waveGate r 1) ≤
      2*(L:ℝ)*N*((Nat.log 2 D:ℝ)+7) := by
  intro H L
  let F := phaseFactor N
  have hp : 0 < (F:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (short_scale_room hl).1)
  have hh : 1 ≤ H := (lag_harmonic_range hl).1
  have hh' : 0 < H := by linarith
  obtain ⟨ha,h0,h1⟩ := lag_price hl hd hf
  have h2 : F.sqrt^2 ≤ F := by rw [sq]; exact Nat.sqrt_le _
  have h := ray_screen_charge hr (lag_ray_accuracy hl ha (Nat.div_le_self ..))
    (by positivity) (by positivity) h2
  have h3 : (L:ℝ)*N/F*(4*(F.sqrt:ℝ)^2) ≤ 4*L*N*H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    have ht : (F.sqrt:ℝ)^2 ≤ F := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L:ℝ)*N),
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (L:ℝ)*N*F)]
  have hw : (↑(2*N-L:ℕ):ℝ) ≤ 2*N := by exact_mod_cast Nat.sub_le (2*N) L
  have ht := mul_le_mul hw h1 h0 (by positivity)
  apply le_of_mul_le_mul_left _ hh'
  rw [←mul_assoc,←sq]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L:ℝ)*H),h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
