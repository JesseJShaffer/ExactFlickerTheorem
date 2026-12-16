import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open DirectRHMabsFiberSawtooth
variable {X d e s H k i j : ℕ}

def clippedSaw (X d e s i : ℕ) := sawQ (d*e*(s+i)) X

def crossSlope (X d e s k i : ℕ) : ℚ :=
  (k:ℚ)*X / (d*(s+(i:ℚ))*(s+(i:ℚ)+e*k))

def slideGap (X d e s k j i : ℕ) : ℚ := j - crossSlope X d e s k i

def parabolaDigit (u : ℚ) := u*(1-u)

theorem clipped_lift (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (X i : ℕ) :
    clippedSaw X d e s i = sawQ (d*e) X/(s+i) + sawQ (s+i) (X/(d*e)) := by
  rw [clippedSaw,mul_comm (d*e),sawQ_quotient_lift (Nat.mul_pos hd he)
    (show 1 ≤ s+i by linarith),Nat.cast_add]

theorem clipped_unit (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (X i : ℕ) :
    0 ≤ clippedSaw X d e s i ∧ clippedSaw X d e s i < 1 := by
  have h : 0 < d*e*(s+i) := by positivity
  unfold clippedSaw sawQ
  exact ⟨by positivity,(div_lt_one (Nat.cast_pos.mpr h)).mpr (by exact_mod_cast Nat.mod_lt _ h)⟩

theorem reciprocal_exact_step (hd : 0 < d) (he : 0 < e) (hs : 0 < s)
    (X k j i : ℕ) :
    ∃ a : ℤ, clippedSaw X d e s i + slideGap X d e s k j i =
      clippedSaw X d e s (i+e*k) + a := by
  let m := d*e*(s+i)
  let u := d*e*(s+(i+e*k))
  have hm : 0 < m := by unfold m; positivity
  have hu : 0 < u := by unfold u; positivity
  refine ⟨(j:ℤ)+Int.ofNat (X/u)-Int.ofNat (X/m),?_⟩
  have hc : (X:ℚ)/m - X/(u:ℚ) = crossSlope X d e s k i := by
    unfold m u crossSlope
    push_cast
    field_simp
    ring
  change sawQ m X + _ = sawQ u X + _
  rw [← floor_add_sawQ hm X,← floor_add_sawQ hu X] at hc
  rw [slideGap,← hc]
  rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,
      Int.cast_natCast,Int.cast_natCast]
  ring

theorem gap_mono (X d e s k j : ℕ) (hd : 0 < d) (hs : 0 < s) :
    Monotone (slideGap X d e s k j) := by
  intro i l h
  have hil : (s:ℚ)+i ≤ (s:ℚ)+l := add_le_add le_rfl (Nat.cast_le.mpr h)
  refine sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hil (by positivity)) (add_le_add hil le_rfl)
    (by positivity) (by positivity)

theorem parabola_window {u : ℚ} (hl : 0 ≤ u) (hu : u < 1) :
    0 ≤ parabolaDigit u ∧ parabolaDigit u ≤ 1/4 := by
  unfold parabolaDigit
  exact ⟨mul_nonneg hl (by linarith),by nlinarith [sq_nonneg (2*u-1)]⟩

/-- Crossing an integral seam only raises the wrapped parabola. -/
theorem parabola_wrap {u : ℚ} (hl : 0 ≤ u) (hu : u < 1) (a : ℤ) :
    parabolaDigit (u+a) ≤ parabolaDigit u := by
  rcases lt_trichotomy a 0 with h|h|h
  · have ha : (a:ℚ) ≤ -1 := by exact_mod_cast (show a ≤ -1 from Int.le_sub_one_of_lt h)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : u+a ≤ 0)
      (show 0 ≤ 1-(u+a) by linarith)).trans (parabola_window hl hu).1
  · simp [h]
  · have ha : (1:ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a from h)
    exact (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u+a by linarith)
      (show 1-(u+a) ≤ 0 by linarith)).trans (parabola_window hl hu).1

theorem gap_quadratic (hd : 0 < d) (he : 0 < e) (hs : 0 < s)
    (X k j i : ℕ) :
    let v := clippedSaw X d e s i
    let w := clippedSaw X d e s (i+e*k)
    let r := slideGap X d e s k j i
    r*(1-2*v)-r^2 ≤ parabolaDigit w - parabolaDigit v ∧
    parabolaDigit w - parabolaDigit v ≤ r*(1-2*w)+r^2 := by
  intro v w r
  obtain ⟨a,ha⟩ := reciprocal_exact_step hd he hs X k j i
  change v+r=w+a at ha
  obtain ⟨hv,hv'⟩ := clipped_unit hd he hs X i
  obtain ⟨hw,hw'⟩ := clipped_unit hd he hs X (i+e*k)
  have h1 : parabolaDigit (v+r) ≤ parabolaDigit w := ha ▸ parabola_wrap hw hw' a
  have h2 : parabolaDigit (w-r) ≤ parabolaDigit v := by
    rw [show w-r=v+↑(-a) by rw [Int.cast_neg]; linarith only [ha]]
    exact parabola_wrap hv hv' _
  unfold parabolaDigit at *
  constructor <;> linarith only [h1,h2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
