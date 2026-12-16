import AnalyticReplacement
import AnalyticSlopeSteps
import AnalyticClipSupports
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

def stepMoment (b : ℕ) (L : ℝ) (k : ℕ) :=
  railArea (pulseBank b) (fun S => railTop L S ^ k)

def heightMoment (b : ℕ) (L : ℝ) (k : ℕ) := stepMoment b L k / L^k

theorem step_nonneg (b k : ℕ) (L : ℝ) : 0 ≤ stepMoment b L k := by
  unfold stepMoment railArea
  exact sum_nonneg fun S _ => mul_nonneg (rail_mass_nonneg S)
    (pow_nonneg (show 0 ≤ railTop L S from le_max_right ..) _)

theorem step_balance (b : ℕ) (hk : 1 ≤ k) (L : ℝ) :
    railArea (pulseBank b) (fun S => railLog S * railTop L S ^ k) =
      L*stepMoment b L k - stepMoment b L (k+1) := by
  unfold stepMoment railArea
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  dsimp only
  rw [pow_succ]
  unfold railTop
  rcases le_total (L-railLog S) 0 with h|h
  · simp [max_eq_right h,zero_pow (Nat.ne_of_gt hk)]
  rw [max_eq_left h]
  ring

theorem step_ramp_area (a : ℕ → ℝ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hL : 0 ≤ L) (hl : L ≤ Real.log b) (C : ℝ)
    (hs : ∀ m, 1 ≤ m → m ≤ b →
      Real.log m-C+1 ≤ (∑ p ∈ pulseBank m, a p) ∧
        (∑ p ∈ pulseBank m, a p) ≤ Real.log m+C) :
    |(∑ p ∈ pulseBank b, railArea (pulseBank b) (entryShare a p k L)) -
      stepMoment b L (k+1)/((k:ℝ)+1)| ≤ C*stepMoment b L k := by
  rw [entry_total,stepMoment,stepMoment,railArea,railArea,railArea,div_eq_mul_inv,
    sum_mul,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S _ => ?_)
  have hu : railTop L S ≤ L := max_le (sub_le_self _ (rail_log_nonneg S)) hL
  have h := ramp_total a hk (show 0 ≤ railTop L S from le_max_right ..) (hu.trans hl) hb hs
  rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (rail_mass_nonneg S),
    mul_left_comm C,←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h (rail_mass_nonneg S)

/-- The distribution of leftover logarithmic height is forced by the
fixed-label replacement law, uniformly for every positive integer order. -/
theorem step_recurrence (hk : 1 ≤ k) (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (hL : 0 ≤ L) (hl : L ≤ Real.log b) :
    |(L*stepMoment b L k-stepMoment b L (k+1)) -
        stepMoment b L (k+1)/((k:ℝ)+1)| ≤ Real.log b/500000 * stepMoment b L k := by
  rw [←step_balance b hk]
  rw [←label_total,abs_le]
  have hd := sum_le_sum (s:=pulseBank b) fun p hp => (replacement_share hp k L).1
  have hu := sum_le_sum (s:=pulseBank b) fun p hp => (replacement_share hp k L).2
  have h (m : ℕ) (hm : 1 ≤ m) (hi : m ≤ b) := slope_inputs hx le_rfl hm hi
  constructor
  · refine le_trans ?_ (sub_le_sub_right hd _)
    refine (abs_le.mp (step_ramp_area (fun p => Real.log p/p) hk hb hL hl _ ?_)).1
    intro m hm hi
    obtain ⟨h1,h2,h3⟩ := h m hm hi
    exact ⟨h1,h2.trans h3⟩
  refine le_trans (sub_le_sub_right hu _) ?_
  refine (abs_le.mp (step_ramp_area (fun p => Real.log p/(p-1:ℝ)) hk hb hL hl _ ?_)).2
  intro m hm hi
  obtain ⟨h1,h2,h3⟩ := h m hm hi
  exact ⟨h1.trans h2,h3⟩

theorem normalized_step (hk : 1 ≤ k) (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (hl : L ≤ Real.log b) (hr : Real.log b ≤ 2*L) :
    |heightMoment b L k - heightMoment b L (k+1) -
      heightMoment b L (k+1)/((k:ℝ)+1)| ≤ heightMoment b L k/100000 := by
  have hp : 0 < L := by linarith
  have he := step_recurrence hk hx hb hp.le hl
  unfold heightMoment
  have heq : stepMoment b L k / L ^ k - stepMoment b L (k+1) / L^(k+1) -
      stepMoment b L (k+1)/L^(k+1)/((k:ℝ)+1) =
      ((L*stepMoment b L k-stepMoment b L (k+1)) -
        stepMoment b L (k+1)/((k:ℝ)+1))/L^(k+1) := by
    rw [pow_succ]
    field_simp
  rw [heq,abs_div,abs_of_pos (by positivity : 0 < L^(k+1)),div_le_iff₀ (by positivity)]
  exact he.trans (by
    rw [pow_succ,show stepMoment b L k / L ^ k / 100000 * (L^k*L) =
        L/100000 * stepMoment b L k by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) (step_nonneg b k L))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
