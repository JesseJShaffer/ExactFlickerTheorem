import AnalyticCenteredRead
import AnalyticUnitAdjustment
import RulerPulsePromotion
import PrefixUnitCrest
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable def maskedResidual (N W d : ℕ) :=
  (W:ℝ)*d*centeredRead N (prefixPulse W d) - W.totient*centeredPulse N 1

theorem centered_step {W q d : ℕ} (hd : 1 ≤ d)
    (hq : q.Prime) (hc : q.Coprime W) (hdq : q.Coprime d) (N : ℕ) :
    maskedResidual N (q*W) d = q*maskedResidual N W d - maskedResidual N W (q*d) := by
  have hr : centeredRead N (prefixPulse (q*W) d) =
      centeredRead N (prefixPulse W d) - centeredRead N (prefixPulse W (q*d)) := by
    rw [←map_sub]
    exact centered_read_eq N fun j hj => prefix_pulse_promote hj hd hq hdq W
  unfold maskedResidual
  rw [hr,Nat.totient_mul hc,Nat.totient_prime hq,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub hq.pos,Nat.cast_one]
  ring

theorem first_mask {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    maskedResidual N 1 d = -(centeredPulse N 1 - d*centeredPulse N d) := by
  have h : centeredRead N (prefixPulse 1 d) = centeredPulse N d := by
    apply centered_read_eq
    intro j hj
    rw [prefix_pulse_eq hj hd]
    by_cases hh : d ∣ j
    · simp [hh,(b_pulse_z_eq_one_iff_dvd hj hd).mpr hh]
    simp [hh,(b_pulse_z_eq_zero_iff_not_dvd hj hd).mpr hh]
  rw [maskedResidual,h,Nat.totient_one,Nat.cast_one]
  ring

theorem update_mask_bound {F N W q d : ℕ} (hd : 1 ≤ d)
    (hq : q.Prime) (hc : q.Coprime W) (hdq : q.Coprime d)
    (h1 : (F:ℝ)^2*W.totient * |maskedResidual N W d| ≤ (W:ℝ)^2*centeredCost N)
    (h2 : (F:ℝ)^2*W.totient * |maskedResidual N W (q*d)| ≤ (W:ℝ)^2*centeredCost N) :
    (F:ℝ)^2*(q*W).totient * |maskedResidual N (q*W) d| ≤ ((q*W:ℕ):ℝ)^2*centeredCost N := by
  have hh : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hq.pos)
  rw [centered_step hd hq hc hdq,Nat.totient_mul hc,Nat.totient_prime hq,
    Nat.cast_mul,Nat.cast_sub hq.pos,Nat.cast_one,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..)
    (mul_nonneg (sq_nonneg _) (mul_nonneg hh (by positivity)))).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  have hpos := mul_nonneg (sq_nonneg (W:ℝ)) (show 0 ≤ centeredCost N from
    add_nonneg (transfer_nonneg N) (by positivity))
  have hu := mul_le_mul_of_nonneg_left h1 (mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) q))
  have hv := mul_le_mul_of_nonneg_left h2 hh
  linarith only [hu,hv,hpos]

theorem centered_promotion {F N e W d : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hw : Squarefree W) (hd : 1 ≤ d) (hc : W.Coprime d) (hu : W*d ≤ F) :
    (F:ℝ)^2*W.totient * |maskedResidual N W d| ≤ (W:ℝ)^2*centeredCost N := by
  induction W using Nat.strong_induction_on generalizing d with
  | ind W ih =>
    by_cases h : W=1
    · subst W
      rw [one_mul] at hu
      rw [first_mask hd,abs_neg]
      simpa using centered_pulse_saving hf he hs hd hu
    obtain ⟨q,hq,v,hv⟩ := Nat.exists_prime_and_dvd h
    subst W
    obtain ⟨h1,_,h2⟩ := Nat.squarefree_mul_iff.mp hw
    obtain ⟨h3,h4⟩ := Nat.coprime_mul_iff_left.mp hc
    have hp : 0 < v := Nat.pos_of_ne_zero h2.ne_zero
    have ht : v < q*v := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp
    refine update_mask_bound hd hq h1 h3 (ih v ht h2 hd h4 ?_)
      (ih v ht h2 (Nat.mul_pos hq.pos hd) (Nat.coprime_mul_iff_right.mpr ⟨h1.symm,h4⟩) ?_)
    · exact (Nat.mul_le_mul_right d ht.le).trans hu
    rw [←mul_assoc,mul_comm v]
    exact hu

theorem mask_at_one (N W : ℕ) : centeredRead N (unitJump W) = maskedResidual N W 1 := by
  have h : centeredRead N (unitJump W) = centeredRead N
      ((W:ℤ) • prefixPulse W 1 - (W.totient:ℤ) • (fun j => b_pulse_z j 1)) := by
    apply centered_read_eq
    intro j hj
    simp [unitJump,prefixPulse,(b_pulse_z_eq_one_iff_dvd hj (le_refl 1)).mpr (one_dvd j)]
  rw [h,map_sub,map_zsmul,map_zsmul,maskedResidual,centeredPulse]
  simp [zsmul_eq_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
