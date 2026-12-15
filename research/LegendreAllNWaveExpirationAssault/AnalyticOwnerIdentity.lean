import AnalyticOwnerFunctional
import RulerPulseShape
import RulerPulsePromotion
import AnalyticExteriorLift
import PrefixUnitCrest
import RulerTransfer
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable def rulerRead (N H L W d : ℕ) :=
  ownerFunctional N H L (prefixPulse W d)

theorem ruler_read_promote {q d : ℕ} (hd : 1 ≤ d) (hq : q.Prime)
    (hc : q.Coprime d) (N H L W : ℕ) :
    rulerRead N H L (q*W) d = rulerRead N H L W d - rulerRead N H L W (q*d) := by
  rw [rulerRead,rulerRead,rulerRead,←map_sub]
  exact owner_functional_eq _ _ _ (fun _ hj => prefix_pulse_promote hj hd hq hc W)

theorem ruler_read_first {d : ℕ} (hd : 1 ≤ d) (N H L : ℕ) :
    rulerRead N H L 1 d = outsideLog N H L d := by
  rw [rulerRead,←owner_at_pulse _ _ _ hd]
  apply owner_functional_eq
  intro j _
  simp [prefixPulse,prefix_indicator]

theorem ruler_read_unit (N H L W : ℕ) :
    ownerFunctional N H L (unitJump W) =
      W*rulerRead N H L W 1 - W.totient*outsideLog N H L 1 := by
  have hh : ownerFunctional N H L (unitJump W) = ownerFunctional N H L
      ((W:ℤ) • prefixPulse W 1 - (W.totient:ℤ) • (fun j => b_pulse_z j 1)) := by
    apply owner_functional_eq
    intro j hj
    simp [unitJump,prefixPulse,
      (b_pulse_z_eq_one_iff_dvd hj (le_refl 1)).mpr (one_dvd j)]
  rw [hh,map_sub,map_zsmul,map_zsmul,owner_at_pulse _ _ _ (le_refl 1),rulerRead]
  simp [zsmul_eq_mul]

noncomputable def logCrest (N H L : ℕ) :=
  outsideLog N H L 1 - outsideLog N H L 2 - outsideLog N H L 3 -
    outsideLog N H L 5 + outsideLog N H L 30

theorem ruler_read_crest (N H L : ℕ) :
    ownerFunctional N H L wholeMark = logCrest N H L := by
  change ownerFunctional N H L ((fun j => b_pulse_z j 1) - (fun j => b_pulse_z j 2)
    - (fun j => b_pulse_z j 3) - (fun j => b_pulse_z j 5) + (fun j => b_pulse_z j 30)) = _
  simp only [map_add,map_sub,logCrest]
  rw [owner_at_pulse _ _ _ (le_refl 1),owner_at_pulse _ _ _ (by norm_num : 0<2),
    owner_at_pulse _ _ _ (by norm_num : 0<3),owner_at_pulse _ _ _ (by norm_num : 0<5),
    owner_at_pulse _ _ _ (by norm_num : 0<30)]

noncomputable def signedRulerLog (N H L W : ℕ) :=
  ownerFunctional N H L (fun j => if j=1 then 0 else earlierCorrection W j)

theorem signed_ruler_log_eq (N H L W : ℕ) :
    signedRulerLog N H L W =
      W*rulerRead N H L W 1 - W.totient*outsideLog N H L 1 -
      ((W:ℝ)-W.totient)*logCrest N H L := by
  have h : signedRulerLog N H L W = ownerFunctional N H L
      (unitJump W - ((W:ℤ)-W.totient) • wholeMark) := by
    apply owner_functional_eq
    intro j hj
    rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,whole_head_zero W hj]
  rw [h,map_sub,map_zsmul,ruler_read_unit,ruler_read_crest]
  simp [zsmul_eq_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
