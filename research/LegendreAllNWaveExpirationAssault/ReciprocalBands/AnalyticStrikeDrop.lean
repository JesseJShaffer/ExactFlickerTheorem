import AnalyticClipTransfer
import AnalyticBandReserve
import AnalyticLongColumn
import AnalyticPhaseCollar
import AnalyticPhaseRays
import AnalyticRootCost
import AnalyticSignedHead
import AnalyticTerminalBill
import AnalyticTerminalPower
import AnalyticTowerGain
import ReciprocalColumnLimit
import ReciprocalPhaseDepth
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
noncomputable section

variable {N b y z : ℕ}

/-- Uniform cost of a disjoint first-owner fibre, at its own predecessor head. -/
theorem first_column_cost (hl : 4000000000 ≤ Nat.log 2 N)
    (hs : phaseHead N ≤ b) (hw : b+1 ≤ N.sqrt) :
    headGain b * (screenedChannel N b (b+1):ℝ) ≤ 2*N*(1/((b+1:ℕ):ℝ))*(426/100) := by
  let D := b.sqrt
  obtain ⟨hf,hfl⟩ := phase_bank_size hl
  have hb : 32 ≤ b := hf.trans ((Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _).trans hs)
  have hd : 1 ≤ D := Nat.sqrt_pos.mpr (by linarith)
  have hlog : 6000 ≤ Real.log b := by
    have hv := Real.log_le_log (by unfold phaseHead; positivity : 0 < (phaseHead N:ℝ))
      (show (phaseHead N:ℝ) ≤ b by exact_mod_cast hs)
    rw [phaseHead,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hv
    linarith
  have ht := column_gram_limit (Nat.le_add_right (N*N) (2*N)) (Nat.succ_pos b) hd
    (Nat.sqrt_le_self b)
  have hx : (screenedChannel N b (b+1):ℝ) ≤
      (clipBill (N*N/(b+1)) ((N*N+2*N)/(b+1)) D:ℝ) := by
    rw [screenedChannel,channelHitCount,filter_filter]
    simp only [and_comm (a := isZRough b _)]
    simpa only [shellSet,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ht
  have ha : (D:ℝ)^2 ≤ N*(1/((b+1:ℕ):ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < ((b+1:ℕ):ℝ))]
    exact_mod_cast (show D^2*(b+1) ≤ N by
      rw [sq]
      exact (Nat.mul_le_mul_right _ ((Nat.sqrt_le b).trans (Nat.le_succ _))).trans
        (Nat.le_sqrt.mp hw))
  have hh : Real.log b ≤ 2*(harmonicQ D:ℝ) := harmonic_half_scale hb le_rfl
  have hg := tower_gain hb (by linarith)
  have hg' : 0 < headGain b / 2 := half_pos (gain_pos b)
  have hc := phase_column_cost hg' (H := (harmonicQ D:ℝ))
    (by linarith only [hg,hh]) (by linarith only [hlog,hh])
    ((root_harmonic_upper D).trans (by exact_mod_cast
      (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) D))) ha
    (B := (clipBill (N*N/(b+1)) ((N*N+2*N)/(b+1)) D:ℝ))
    (by rw [←mul_assoc (2:ℝ) (N:ℝ)]; exact terminal_column_bound N D (Nat.succ_pos b))
  linarith only [hc,mul_le_mul_of_nonneg_left hx hg'.le]

def positiveHead (N b y z : ℕ) : ℝ :=
  max (headGain b * screenSum N b (bandValue y z)) 0

/-- Clip the running signed balance only after summing the whole carrier. -/
theorem positive_drop_price (hl : 4000000000 ≤ Nat.log 2 N)
    (hs : phaseHead N ≤ b) (hw : b+1 ≤ N.sqrt)
    (he : N < (y+1)*(z+1)) (hp : (b+1).Prime) :
    positiveHead N b y z - positiveHead N (b+1) y z ≤
      2*N*(1/((b+1:ℕ):ℝ))*(426/100) := by
  have hc := first_column_cost hl hs hw
  have h := head_step b
  rw [ite_eq_left hp] at h
  have hgain : headGain b ≤ headGain (b+1) := by
    have hu : b+1 ∉ pulseBank b := fun hu =>
      (Nat.lt_succ_self _).not_ge (mem_Icc.mp (mem_filter.mp hu).1).2
    unfold headGain
    rw [h,prod_insert hu]
    apply le_mul_of_one_le_left (gain_pos b).le
    have hd : 1 < ((b+1:ℕ):ℝ) := by exact_mod_cast hp.one_lt
    rw [le_div_iff₀ (by linarith : 0 < ((b+1:ℕ):ℝ)-1)]
    linarith
  have hd : screenSum N b (bandValue y z) ≤ screenSum N (b+1) (bandValue y z) +
      (screenedChannel N b (b+1):ℝ) := by
    unfold screenSum screenedChannel channelHitCount
    rw [card_filter,Nat.cast_sum]
    simp only [sum_filter]
    rw [←sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hr : isZRough (b+1) x ↔ isZRough b x ∧ ¬(b+1) ∣ x := by
      simp only [isZRough,h,forall_mem_insert,and_comm]
    by_cases a : isZRough b x <;> by_cases d : b+1 ∣ x <;>
      simp [hr,a,d,band_top hx he]
  have hpos : headGain b * screenSum N (b+1) (bandValue y z) ≤
      positiveHead N (b+1) y z := by
    rcases le_total (screenSum N (b+1) (bandValue y z)) 0 with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos (gain_pos _).le ha).trans (le_max_right ..)
    exact (mul_le_mul_of_nonneg_right hgain ha).trans (le_max_left ..)
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith only [hc,hpos,mul_le_mul_of_nonneg_left hd (gain_pos b).le]
  exact add_nonneg (by positivity) (le_max_right ..)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
