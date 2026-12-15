import AnalyticCenteredPromotion
import AnalyticCenteredRead
import RulerPulseShape
import RulerTransfer
import PrefixUnitCrest
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

theorem centered_crest_saving {F N e : ℕ} (hf : 30 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    15*(F:ℝ)^2 * |centeredRead N wholeMark| ≤ 16*centeredCost N := by
  have step (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 30) :=
    centered_pulse_saving (le_trans (by norm_num : 2 ≤ 30) hf) he hs hd (hu.trans hf)
  have h2 := step 2 (by norm_num) (by norm_num)
  have h3 := step 3 (by norm_num) (by norm_num)
  have h5 := step 5 (by norm_num) (by norm_num)
  have h30 := step 30 (by norm_num) le_rfl
  have conv (a : ℝ) : (F:ℝ)^2 * |a| = |(F:ℝ)^2*a| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))]
  have hu : centeredRead N wholeMark = centeredPulse N 1 - centeredPulse N 2 -
      centeredPulse N 3 - centeredPulse N 5 + centeredPulse N 30 := by
    change centeredRead N ((fun j => b_pulse_z j 1) - (fun j => b_pulse_z j 2)
      - (fun j => b_pulse_z j 3) - (fun j => b_pulse_z j 5) + (fun j => b_pulse_z j 30)) = _
    simp only [map_add,map_sub,centeredPulse]
  rw [conv,abs_le] at h2 h3 h5 h30
  rw [hu,mul_assoc,conv,←abs_of_pos (by norm_num : (0:ℝ)<15),←abs_mul,abs_le]
  norm_num at h2 h3 h5 h30
  constructor <;> linarith only [h2,h3,h5,h30]

/-- The j=1 read vanishes before applying the price. The same small-shift
bound therefore holds for the earlier owners alone. -/
theorem centered_ruler_saving {F N e W : ℕ} (hf : 30 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hw : Squarefree W) (hu : W ≤ F) :
    15*(F:ℝ)^2*W.totient *
      |centeredRead N (fun j => if j=1 then 0 else earlierCorrection W j)| ≤
      (15*(W:ℝ)^2 + 16*W.totient*((W:ℝ)-W.totient))*centeredCost N := by
  have h1 := centered_promotion (le_trans (by norm_num : 2 ≤ 30) hf) he hs hw
    (le_refl 1) (Nat.coprime_one_right W) (by simpa using hu)
  have hx : 0 ≤ (W:ℝ)-W.totient :=
    sub_nonneg.mpr (by exact_mod_cast Nat.totient_le W)
  have h2 := mul_le_mul_of_nonneg_left (centered_crest_saving hf he hs)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.totient) hx)
  have ht : centeredRead N (fun j => if j=1 then 0 else earlierCorrection W j) =
      centeredRead N (unitJump W - ((W:ℤ)-W.totient) • wholeMark) := by
    apply centered_read_eq
    intro j hj
    rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,whole_head_zero W hj]
  rw [ht,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mask_at_one]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)).trans ?_
  rw [abs_mul,abs_of_nonneg hx]
  linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
