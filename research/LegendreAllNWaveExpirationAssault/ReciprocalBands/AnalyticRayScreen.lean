import AnalyticLiftedGram
import AnalyticLiftedTensor
import AnalyticShortWindow
import AnalyticBandReserve
import ChargedColumns
import ReciprocalColumnLimit
import ReciprocalHarmonicGram
import ReciprocalPrimeClips
import LayeredBank
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

noncomputable section

variable {N A L F D b d : ℕ} {B T : ℝ}

theorem ray_read_congr {f g : ℕ → ℚ} (h : ∀ j, 1 ≤ j → f j ≤ g j) :
    rayRead N A L f ≤ rayRead N A L g := by
  unfold rayRead
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Rat.cast_le.mpr ?_)
    (Real.log_natCast_nonneg p)
  exact sum_le_sum fun s _ => sum_le_sum fun j hj =>
    h j (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hj).1)

theorem ray_grid_bit (N A L : ℕ) (hd : 1 ≤ d) :
    rayRead N A L (gridBit d) = internalRead N A L (fun j => b_pulse_z j d) := by
  have he (j : ℕ) (hj : 1 ≤ j) : gridBit d j = (b_pulse_z j d:ℚ) := by
    by_cases hx : d ∣ j
    · rw [gridBit,ite_eq_left hx,(b_pulse_z_eq_one_iff_dvd hj hd).mpr hx,Int.cast_one]
    rw [gridBit,ite_eq_right hx,(b_pulse_z_eq_zero_iff_not_dvd hj hd).mpr hx,Int.cast_zero]
  rw [←ray_read_integer]
  exact le_antisymm (ray_read_congr fun j h => (he j h).le)
    (ray_read_congr fun j h => (he j h).ge)

theorem ray_screen_charge (hd : D ≤ b)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ F → |rayRead N A L (gridBit m) - T/m| ≤ B)
    (hb : 0 ≤ B) (ht : 0 ≤ T) (hw : D^2 ≤ F) :
    (harmonicQ D:ℝ)^2 * internalRead N A L (waveGate b 1) ≤
      T*(harmonicQ D:ℝ) + B*(4*(D:ℝ)^2) := by
  have he : rayRead N A L ((harmonicQ D)^2 • fun j => (waveGate b 1 j:ℚ)) =
      (harmonicQ D:ℝ)^2 * internalRead N A L (waveGate b 1) := by
    rw [map_smul,Rat.smul_def,Rat.cast_pow,ray_read_integer]
  rw [←he]
  refine (ray_read_congr ?_).trans (lifted_head_gram h hb ht hw)
  intro j hj
  rw [Pi.smul_apply,smul_eq_mul,gate_of_bank hj]
  by_cases hv : isZRough b j
  · simp [hv,clear_signal_exact hd hv]
  simp only [ite_eq_right hv,Int.cast_zero,mul_zero]
  exact sq_nonneg _

theorem screened_rays_scalar {H G C P R : ℝ}
    (hh : 1000 ≤ H) (hg : 0 < G) (hg' : G ≤ 13*H) (hc : 0 ≤ C) (hp : P ≤ 4/5*C)
    (hf : 0 < R) (hd : (D:ℝ)^2 ≤ R)
    (hv : H^2*T ≤ P*H + C/R*(4*(D:ℝ)^2)) : G*T ≤ 11*C := by
  have hh' : 0 < H := by linarith
  have h1 : C/R*(4*(D:ℝ)^2) ≤ 4*C := calc
    _ ≤ C/R*(4*R) := by gcongr
    _ = _ := by field_simp
  have h2 : H^2*T ≤ C*(4/5*H+4) := by
    linarith only [hv,h1,mul_le_mul_of_nonneg_right hp hh'.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < H^2)
  rw [mul_left_comm _ G]
  refine (mul_le_mul_of_nonneg_left h2 hg.le).trans ?_
  calc
    _ ≤ (13*H)*(C*(4/5*H+4)) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hc hh'.le),
      mul_nonneg hc hh'.le]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
