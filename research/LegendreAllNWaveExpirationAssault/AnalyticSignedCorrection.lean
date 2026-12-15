import AnalyticOwnerIdentity
import AnalyticUnitAdjustment
import AnalyticPrefixSaving
import AnalyticOutsideCost
import AnalyticExteriorLift
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def crestSlope :=
  Real.log 2/2 + Real.log 3/3 + Real.log 5/5 - Real.log 30/30

theorem log_crest_cost {F N e H L : ℕ} (hf : 30 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hh : H+L ≤ 2*N) :
    15*(F:ℝ)^2 * |logCrest N H L - L*H*crestSlope| ≤ 16*transferCost N := by
  have step (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 30) :=
    exterior_log_lift (le_trans (by norm_num : 2 ≤ 30) hf) he hs hd (hu.trans hf) hh
  have h2 := step 2 (by norm_num) (by norm_num)
  have h3 := step 3 (by norm_num) (by norm_num)
  have h5 := step 5 (by norm_num) (by norm_num)
  have h30 := step 30 (by norm_num) le_rfl
  have conv (a : ℝ) : (F:ℝ)^2*|a| = |(F:ℝ)^2*a| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))]
  rw [conv,abs_le] at h2 h3 h5 h30
  rw [logCrest,crestSlope,mul_assoc,conv,←abs_of_pos (by norm_num : (0:ℝ)<15),←abs_mul,abs_le]
  norm_num at h2 h3 h5 h30
  constructor <;> linarith only [h2,h3,h5,h30]

noncomputable def signedSlope (W : ℕ) :=
  W.totient*primeRise W - ((W:ℝ)-W.totient)*crestSlope

theorem signed_correction_balance (N H L W : ℕ) :
    signedRulerLog N H L W - L*H*signedSlope W =
      adjustedRead N H L W 1 - ((W:ℝ)-W.totient)*(logCrest N H L - L*H*crestSlope) := by
  rw [signed_ruler_log_eq,signedSlope,adjustedRead,Nat.cast_one,Real.log_one]
  ring

theorem signed_correction_bound {F N e W H L : ℕ} (hf : 30 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hh : H+L ≤ 2*N)
    (hw : Squarefree W) (hu : W ≤ F) :
    15*(F:ℝ)^2*W.totient * |signedRulerLog N H L W - L*H*signedSlope W| ≤
      (15*(W:ℝ)^2 + 16*W.totient*((W:ℝ)-W.totient))*transferCost N := by
  have h1 := adjusted_read_all (le_trans (by norm_num : 2 ≤ 30) hf) he hs hh hw
    (le_refl 1) (Nat.coprime_one_right W) (by simpa using hu)
  have hx : 0 ≤ (W:ℝ)-W.totient :=
    sub_nonneg.mpr (by exact_mod_cast Nat.totient_le W)
  have h2 := mul_le_mul_of_nonneg_left (log_crest_cost hf he hs hh)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.totient) hx)
  rw [signed_correction_balance]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)).trans ?_
  rw [abs_mul,abs_of_nonneg hx]
  linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
