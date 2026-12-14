module

public import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.ReverseTriangleMabsAndFiberCapstone
public import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity
public import RiemannHypothesis.Research.BlockGroupedAbel2.DirectRHBlockGroupedCapstone
public import RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer

@[expose] public noncomputable section
open Finset DirectRHBlockGroupedAbel2 DirectRHMabsFiberSawtooth RiemannHypothesis.Research
open DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
open DirectRHBackwardAbel2SquarefreeRingAndVPoleWeilBridge
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open PrimePulseGenerator.PrimePulseGeneratorSource

/-- A pulse at the lifted modulus has a low digit at d and a carry digit at p. -/
theorem gem04_lifted_window {p d L U : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (h : L ≤ U) :
    U % (p*d) = U % d + d * (U/d % p) ∧
    (∑ x ∈ Ioc L U, (bPulse (p*d) x 0 : ℚ)) =
      ((U-L : ℕ):ℚ) / (p*d:ℕ) + (sawQ d L - sawQ d U)/p + (sawQ p (L/d) - sawQ p (U/d)) := by
  have hm : 1 ≤ p*d := Nat.mul_pos hp hd
  refine ⟨lifted_remainder_eq U d p hd hp,?_⟩
  rw [← show (∑ x ∈ Ioc L U, divPulseQ (p*d) x) = ∑ x ∈ Ioc L U, (bPulse (p*d) x 0 : ℚ) from
    sum_congr rfl fun x hx => divPulseQ_eq_bPulse hm (Nat.succ_le_of_lt
      (lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hx).1)),
    flicker_sawtooth_window_telescope hm h,sawQ_quotient_lift hd hp L,
    sawQ_quotient_lift hd hp U]
  ring

def windowError (s : ℂ) (Q L U : ℕ) :=
  (∑ d ∈ Icc 1 Q, phase148 (s-1) d * ((∑ x ∈ Ioc L U, divPulseQ d x : ℚ) : ℂ)) -
    ((U-L : ℕ):ℂ) * harmonicPartial (phase148 s) Q

def digitCap (s : ℂ) (d : ℕ) : ℝ := ‖phase148 (s-1) d‖ * ((d-1 : ℕ):ℝ) / d

/-- Apply the complete-cycle discount only to the actual packet coordinates. -/
theorem gem04_digit_band (s : ℂ) {l Q L U : ℕ} (hl : 1 ≤ l) (h : L ≤ U) :
    ‖∑ d ∈ Icc l Q, phase148 (s-1) d * ((sawQ d L - sawQ d U : ℚ):ℂ)‖ ≤
      ∑ d ∈ Icc l Q, if d ∣ U-L then 0 else digitCap s d := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hp := hl.trans (mem_Icc.mp hd).1
  split
  · rename_i hv
    obtain ⟨k,hk⟩ := hv
    have he : U = L + k*d := by rw [mul_comm,← hk,Nat.add_sub_of_le h]
    rw [he,(flicker_sawtooth_period_zero hp L k).1]
    simp
  · rw [norm_mul,Complex.norm_ratCast,← Rat.cast_abs,digitCap,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [Rat.cast_div,Rat.cast_natCast] using
      ((Rat.cast_le (K := ℝ)).mpr (flicker_sawtooth_oscillation_bound hp L U))

/-- The suffix [l,Q] used by the horizon replay. Subtract before taking norms. -/
theorem gem04_packet_suffix (s : ℂ) {l Q L U : ℕ} (hl : 1 ≤ l) (hq : l ≤ Q)
    (h : L ≤ U) :
    ‖windowError s Q L U - windowError s (l-1) L U‖ ≤
      ∑ d ∈ Icc l Q, if d ∣ U-L then 0 else digitCap s d := by
  have sub : Icc 1 (l-1) ⊆ Icc 1 Q := fun d hd =>
    mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans ((Nat.sub_le _ _).trans hq)⟩
  have eq : Icc 1 Q \ Icc 1 (l-1) = Icc l Q := by
    ext d
    simp only [mem_sdiff,mem_Icc]
    constructor
    · rintro ⟨⟨hd,hQ⟩,h'⟩
      exact ⟨by by_contra! ht; exact h' ⟨hd,Nat.le_sub_one_of_lt ht⟩,hQ⟩
    · rintro ⟨hd,hQ⟩
      exact ⟨⟨hl.trans hd,hQ⟩,fun h' =>
        (Nat.not_le_of_lt (Nat.sub_lt hl Nat.one_pos)) (hd.trans h'.2)⟩
  simp only [windowError,phase148_sawtooth_window _ _ h,add_sub_cancel_left]
  rw [← sum_sdiff_eq_sub sub,eq]
  exact gem04_digit_band s hl h

theorem gem04_complete_cycle_discount (s : ℂ) (Q : ℕ) {L U : ℕ} (h : L ≤ U) :
    ‖windowError s Q L U‖ ≤ ∑ d ∈ Icc 1 Q, if d ∣ U-L then 0 else digitCap s d := by
  rw [windowError,phase148_sawtooth_window _ _ h,add_sub_cancel_left]
  exact gem04_digit_band s le_rfl h

theorem gem04_sawtooth_window_block_bound (s : ℂ) (Q : ℕ) {L U : ℕ} (h : L ≤ U) :
    ‖(∑ d ∈ Icc 1 Q, phase148 (s-1) d * ((∑ x ∈ Ioc L U, divPulseQ d x : ℚ) : ℂ)) -
      ((U-L : ℕ):ℂ) * harmonicPartial (phase148 s) Q‖ ≤
    ∑ d ∈ Icc 1 Q, ‖phase148 (s-1) d‖ * ((d-1 : ℕ):ℝ) / d := by
  refine (gem04_complete_cycle_discount s Q h).trans (sum_le_sum fun d _ => ?_)
  split
  · positivity
  · exact le_rfl

theorem gem04_sawtooth_strict (s : ℂ) {Q L U : ℕ} (hq : 1 ≤ Q) (h : L ≤ U) :
    ‖windowError s Q L U‖ < ∑ d ∈ Icc 1 Q, ‖phase148 (s-1) d‖ := by
  apply lt_of_le_of_lt (gem04_sawtooth_window_block_bound s Q h)
  apply sum_lt_sum
  · intro d hd
    rw [mul_div_assoc]
    have hp := (mem_Icc.mp hd).1
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one (Nat.cast_pos.mpr hp)).mpr (Nat.cast_le.mpr (Nat.sub_le d 1)))
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,hq⟩,?_⟩
    simp [phase148,sqFreeWeight]

theorem gem04_normalized_window (s : ℂ) (Q : ℕ) {L U : ℕ} (h : L < U) :
    ‖windowError s Q L U / ((U-L : ℕ):ℂ)‖ ≤
      (1 / ((U-L : ℕ):ℝ)) * ∑ d ∈ Icc 1 Q, digitCap s d := by
  rw [norm_div,Complex.norm_natCast,one_div,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (gem04_sawtooth_window_block_bound s Q h.le) (Nat.cast_nonneg _)

theorem gem04_horizon (s : ℂ) (Q X₀ : ℕ) (hx : 0 < X₀) :
    ‖windowError s Q 0 X₀ / (X₀:ℂ)‖ ≤
      (1 / (X₀:ℝ)) * ∑ d ∈ Icc 1 Q, digitCap s d := by
  simpa only [Nat.sub_zero] using gem04_normalized_window s Q hx

def fejerB1 (u : ℝ) : ℝ := max 0 (1 - |u|)
def fejerDipole (h A y : ℝ) : ℝ :=
  2 * fejerB1 (y/h) - fejerB1 ((y-A)/h) - fejerB1 ((y+A)/h)

def fejerDipoleHat (h A r : ℝ) : ℝ :=
  4 * h * Real.sinc (h*r/2)^2 * Real.sin (A*r/2)^2

theorem cubic_gap (L h : ℝ) :
    4/27 * L^3 - h * (L-h)^2 = (4*L - 3*h) * (3*h - L)^2 / 27 := by ring

theorem fejer_b1_dipole_cubic_leverage_optimum {L h : ℝ} (hL : 0 < L) (_hh : 0 ≤ h)
    (hu : h ≤ L) :
    h * (L-h)^2 ≤ (4/27:ℝ) * L^3 ∧
    (h * (L-h)^2 = (4/27:ℝ) * L^3 ↔ h = L/3) := by
  have hp : 0 < 4*L - 3*h := by linarith
  constructor
  · rw [← sub_nonneg,cubic_gap]
    positivity
  · rw [eq_comm,← sub_eq_zero,cubic_gap,div_eq_zero_iff,mul_eq_zero]
    simp only [hp.ne',false_or, sq_eq_zero_iff,show (27:ℝ) ≠ 0 by norm_num,or_false]
    constructor <;> intro he <;> linarith

theorem fejerB1_vanish {h y : ℝ} (hp : 0 < h) (hy : h ≤ |y|) :
    fejerB1 (y/h) = 0 := by
  rw [fejerB1,abs_div,abs_of_pos hp,max_eq_left]
  exact sub_nonpos.mpr ((one_le_div hp).mpr hy)

theorem fejerDipole_vanish {L h y : ℝ} (hh : 0 ≤ h) (hu : h ≤ L) (hy : L ≤ |y|) :
    fejerDipole h (L-h) y = 0 := by
  rcases hh.eq_or_lt with he|hp
  · simp [← he,fejerDipole]
    ring
  have hd : h ≤ |y - (L-h)| := by
    have he := abs_sub_abs_le_abs_sub y (L-h)
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at he
    linarith
  have ha : h ≤ |y + (L-h)| := by
    have he := abs_sub_abs_le_abs_sub y (-(L-h))
    rw [abs_neg,sub_neg_eq_add,abs_of_nonneg (sub_nonneg.mpr hu)] at he
    linarith
  rw [fejerDipole,fejerB1_vanish hp (hu.trans hy),fejerB1_vanish hp hd,fejerB1_vanish hp ha]
  ring

theorem fejerDipole_compact {L h : ℝ} (hh : 0 ≤ h) (hu : h ≤ L) :
    HasCompactSupport (fejerDipole h (L-h)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun x hx => ?_
  exact fejerDipole_vanish hh hu (le_of_not_gt (fun he => hx (abs_le.mp he.le)))

theorem fejerDipoleHat_nonneg {h : ℝ} (hh : 0 ≤ h) (A r : ℝ) : 0 ≤ fejerDipoleHat h A r := by
  unfold fejerDipoleHat
  positivity

theorem fejerDipoleHat_optimal_pos {L r : ℝ} (hL : 0 < L)
    (hx : Real.sin ((L/3)*r/2) ≠ 0) (hy : Real.sin ((2*L/3)*r/2) ≠ 0) :
    0 < fejerDipoleHat (L/3) (2*L/3) r := by
  have h : L/3*r/2 ≠ 0 := fun e => hx (by rw [e,Real.sin_zero])
  rw [fejerDipoleHat,Real.sinc_of_ne_zero h]
  exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (div_ne_zero hx h)))
    (sq_pos_of_ne_zero hy)

open MeasureTheory

/-- Integral of the central half tent at a nonzero angular frequency. -/
theorem half_tent_cos {h r : ℝ} (hh : 0 < h) (hr : r ≠ 0) :
    (∫ x in (0:ℝ)..h, fejerB1 (x/h) * Real.cos (r*x)) =
      (1 - Real.cos (r*h)) / (h*r^2) := by
  let F := fun x : ℝ => (1-x/h)*Real.sin (r*x)/r - Real.cos (r*x)/(h*r^2)
  have eq : (∫ x in (0:ℝ)..h, fejerB1 (x/h) * Real.cos (r*x)) = F h - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hh.le] at hx
      have hj : fejerB1 (x/h) = 1-x/h := by
        rw [fejerB1,abs_of_nonneg (div_nonneg hx.1 hh.le),max_eq_right]
        exact sub_nonneg.mpr ((div_le_one hh).mpr hx.2)
      rw [hj]
      have ha := (hasDerivAt_id' x).const_mul r
      have hb := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).div_const h)
      convert ((hb.mul ha.sin).div_const r).sub (ha.cos.div_const (h*r^2)) using 1
      simp only [Pi.sub_apply]
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by unfold fejerB1; fun_prop) _ _
  rw [eq]
  simp only [F,div_self hh.ne',sub_self,zero_mul,zero_div,mul_zero,Real.sin_zero,Real.cos_zero]
  ring

theorem tent_cos_transform {h r : ℝ} (hh : 0 < h) (hr : r ≠ 0) :
    (∫ x : ℝ, fejerB1 (x/h) * Real.cos (r*x)) = h * Real.sinc (h*r/2)^2 := by
  let f := fun x : ℝ => fejerB1 (x/h) * Real.cos (r*x)
  have cont : Continuous f := by unfold f fejerB1; fun_prop
  have cut : (∫ x, f x) = ∫ x in -h..h, f x := by
    rw [intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hy : h ≤ |x| := le_of_not_gt fun hn =>
      hx ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
    simp only [f,fejerB1_vanish hh hy,zero_mul]
  have sym : (∫ x in -h..0, f x) = ∫ x in 0..h, f x := by
    have he : ∀ x, f (-x) = f x := fun x => by
      simp only [f,fejerB1,neg_div,abs_neg,mul_neg,Real.cos_neg]
    simpa only [he,neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := h) f).symm
  rw [cut,← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-h) 0)
    (cont.intervalIntegrable 0 h),sym]
  dsimp only [f]
  have hr' : h*r/2 ≠ 0 := div_ne_zero (mul_ne_zero hh.ne' hr) two_ne_zero
  rw [half_tent_cos hh hr,Real.sinc_of_ne_zero hr']
  have he : 1 - Real.cos (r*h) = 2 * Real.sin (h*r/2)^2 := by
    rw [show r*h = 2*(h*r/2) by ring,Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (h*r/2)]
  rw [he]
  field_simp
  ring

theorem translated_tent_integrable {h : ℝ} (hh : 0 < h) (a r : ℝ) :
    Integrable (fun x : ℝ => fejerB1 ((x-a)/h) * Real.cos (r*x)) := by
  refine Continuous.integrable_of_hasCompactSupport (by unfold fejerB1; fun_prop)
    (HasCompactSupport.intro (isCompact_Icc (a := a-h) (b := a+h)) ?_)
  intro x hx
  have hy : h ≤ |x-a| := by
    apply le_of_not_gt
    intro he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp he
    exact hx ⟨by linarith,by linarith⟩
  rw [fejerB1_vanish hh hy,zero_mul]

/-- Translation of the side lobes before summing the two opposite phases. -/
theorem fejer_cos_integral {h : ℝ} (hh : 0 < h) (A r : ℝ) :
    (∫ x : ℝ, fejerDipole h A x * Real.cos (r*x)) = fejerDipoleHat h A r := by
  let t := fun a x : ℝ => fejerB1 ((x-a)/h) * Real.cos (r*x)
  have ti : ∀ a, Integrable (t a) := fun a => translated_tent_integrable hh a r
  let f := fun x : ℝ => fejerB1 (x/h) * Real.cos (r*x)
  have eq : (fun x : ℝ => fejerDipole h A x * Real.cos (r*x)) =
      fun x => 2*t 0 x - (t A x + t (-A) x) := by
    ext x
    simp only [fejerDipole,t,sub_zero,sub_neg_eq_add]
    ring
  have side : (∫ x, t A x) + (∫ x, t (-A) x) = 2 * Real.cos (A*r) * ∫ x, f x := by
    rw [← integral_add_right_eq_self (t A) A,← integral_add_right_eq_self (t (-A)) (-A),
      ← integral_add ((ti A).comp_add_right A) ((ti (-A)).comp_add_right (-A)),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [t,f,add_sub_cancel_right,mul_add,Real.cos_add,mul_neg,Real.cos_neg,Real.sin_neg,
      mul_comm A r]
    ring
  rw [eq,integral_sub ((ti 0).const_mul 2) ((ti A).add (ti (-A)) : Integrable (fun x => t A x + t (-A) x)),
    integral_const_mul, integral_add (ti A) (ti (-A)),side]
  have ht : t 0 = f := by ext x; simp only [t,f,sub_zero]
  rw [ht,fejerDipoleHat]
  by_cases hr : r = 0
  · simp [hr]
  have he : Real.cos (A*r) = 1 - 2 * Real.sin (A*r/2)^2 := by
    calc
      _ = Real.cos (2*(A*r/2)) := by ring_nf
      _ = _ := by rw [Real.cos_two_mul']; linarith only [Real.sin_sq_add_cos_sq (A*r/2)]
  unfold f
  rw [tent_cos_transform hh hr,he]
  ring

theorem fejer_sin_integral (h A r : ℝ) :
    (∫ x : ℝ, fejerDipole h A x * Real.sin (r*x)) = 0 := by
  let f := fun x : ℝ => fejerDipole h A x * Real.sin (r*x)
  have he (x : ℝ) : f (-x) = -(f x) := by
    have sym : fejerDipole h A (-x) = fejerDipole h A x := by
      simp only [fejerDipole,fejerB1,show -x-A = -(x+A) by ring,
        show -x+A = -(x-A) by ring,neg_div,abs_neg]
      ring
    simp only [f,sym,mul_neg,Real.sin_neg]
  have hsym := integral_neg_eq_self f volume
  simp_rw [he,integral_neg] at hsym
  change (∫ x, f x) = 0
  linarith

/-- Angular frequency convention. The transform is real, including at zero. -/
theorem fejer_angular_transform {L h : ℝ} (hh : 0 < h) (hu : h ≤ L) (r : ℝ) :
    (∫ x : ℝ, (fejerDipole h (L-h) x : ℂ) * Complex.exp (-(↑(r*x)) * Complex.I)) =
      (fejerDipoleHat h (L-h) r : ℂ) := by
  let g := fejerDipole h (L-h)
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun x => g x * f x) := by
    have hg : Continuous g := by unfold g fejerDipole fejerB1; fun_prop
    exact (hg.mul hf).integrable_of_hasCompactSupport (fejerDipole_compact hh.le hu).mul_right
  have hc := (hi (fun x => Real.cos (r*x)) (by fun_prop)).ofReal (𝕜 := ℂ)
  have hs := (hi (fun x => Real.sin (r*x)) (by fun_prop)).ofReal (𝕜 := ℂ)
  have eq : (fun x : ℝ => (g x : ℂ) * Complex.exp (-(↑(r*x)) * Complex.I)) =
      fun x => ↑(g x * Real.cos (r*x)) - ↑(g x * Real.sin (r*x)) * Complex.I := by
    ext x
    simp only [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  rw [eq]
  erw [integral_sub hc (hs.mul_const Complex.I),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,fejer_cos_integral hh,fejer_sin_integral]
  simp

end
end ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer
