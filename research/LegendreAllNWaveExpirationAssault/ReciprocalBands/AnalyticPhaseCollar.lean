import LegendreClosure.KorialFTDMFilterBank
import AnalyticTerminalBill
import AnalyticRootCost
import AnalyticTowerGain
import AnalyticLongColumn
import AnalyticSignedHead
import ReciprocalColumnLimit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

noncomputable section

variable {N p F : ℕ}

theorem phase_column_cost {G B V H R : ℝ} (hg : 0 < G) (hg' : G ≤ 17/8*H)
    (hh : 2000 ≤ H) (hv : H ≤ R) (hr : R ≤ V)
    (hb : B*H^2 ≤ 2*V*H + (H+4*R)) :
    G*B ≤ 2*V*(213/100) := by
  have hh' : 0 < H := by linarith
  have hv' : 0 ≤ V := hh'.le.trans (hv.trans hr)
  apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb hg.le).trans ?_
  have hl : 0 ≤ R := hh'.le.trans hv
  refine (mul_le_mul_of_nonneg_right hg' (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv hh'.le, mul_le_mul_of_nonneg_right hr hh'.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ V*H by positivity), mul_nonneg hv' hh'.le]

/-- Price a screened prime column with its actual clipped endpoints. -/
theorem phase_column_limit {d : ℕ} (hp : p.Prime) (hf : 32 ≤ F) (hl : 2000 ≤ Real.log F)
    (hd : 1 ≤ d)
    (hw : F^2*p ≤ N) :
    headGain (F^d) * (screenedChannel N (F^d) p:ℝ) ≤ 2*N*(1/(p:ℝ))*(213/100)*d := by
  have he : 0 < F := Nat.zero_lt_of_lt hf
  have h1 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hb : F ≤ F^2 := Nat.le_self_pow (by norm_num) F
  have hh : Real.log F ≤ (harmonicQ F:ℝ) :=
    (Real.log_le_log (by positivity : 0 < (F:ℝ)) (by linarith : (F:ℝ) ≤ F+1)).trans
      (log_rung_below F)
  have ht := column_gram_limit (Nat.le_add_right (N*N) (2*N)) hp.pos
    he (Nat.le_self_pow (Nat.ne_of_gt hd) F)
  have hx : (screenedChannel N (F^d) p:ℝ) ≤ (clipBill (N*N/p) ((N*N+2*N)/p) F:ℝ) := by
    rw [screenedChannel,channelHitCount,filter_filter]
    simp only [and_comm (a := isZRough (F^d) _)]
    simpa only [shellSet,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ht
  have ha : (F:ℝ)^2 ≤ N*(1/(p:ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ h1]
    exact_mod_cast hw
  have hlarge := Nat.le_self_pow (Nat.ne_of_gt hd) F
  have hg := tower_gain (hf.trans hlarge) (hl.trans (Real.log_le_log (by positivity)
    (by exact_mod_cast hlarge : (F:ℝ) ≤ (↑(F^d:ℕ):ℝ))))
  rw [Nat.cast_pow, Real.log_pow] at hg
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [←div_le_iff₀ hd',mul_div_right_comm,mul_assoc (2:ℝ) (N:ℝ)]
  have hpos := div_pos (gain_pos (F^d)) hd'
  refine (mul_le_mul_of_nonneg_left hx hpos.le).trans ?_
  refine phase_column_cost hpos (H := (harmonicQ F:ℝ)) ?_ (hl.trans hh)
    ((root_harmonic_upper F).trans (by exact_mod_cast hb)) ha ?_
  · rw [div_le_iff₀ hd']
    linarith only [hg,mul_le_mul_of_nonneg_right hh hd'.le]
  rw [←mul_assoc (2:ℝ) (N:ℝ)]
  exact terminal_column_bound N F hp.pos

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
