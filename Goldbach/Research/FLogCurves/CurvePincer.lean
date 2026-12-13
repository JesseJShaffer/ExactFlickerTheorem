module

public import Goldbach.Research.FLogCurves.CurveConcavity
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

/-- Straight interpolation is the lower envelope on each physical rung. -/
def chordQ (A : Ruler) (x : ℚ) : ℚ :=
  let k := rungAt A x
  k + (x - A.mark k) / widthQ A k

theorem rise_enclosure {P : RungPatch} (hp : regular P) {s : ℚ} (hs : inPatch P s) :
    0 ≤ rise P s - s/P.w ∧ rise P s - s/P.w ≤ P.a*P.w := by
  constructor
  · unfold rise
    rw [add_sub_cancel_left]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_pos hp.2.1 hp.2.2.1).le hs.1)
      (sub_nonneg.mpr hs.2)) (mix_pos hp hs).le
  · have h := mul_le_mul_of_nonneg_left hs.2 hp.2.1.le
    rcases hs.1.eq_or_lt with he | he
    · rw [← he, (patch_ends hp).1, zero_div, sub_zero]
      exact (mul_pos hp.2.1 hp.1).le
    have ht := tangent_strict hp (show inPatch P 0 from ⟨le_rfl, hp.1.le⟩) hs he.ne
    rw [(patch_ends hp).1, (patch_ends hp).2.2.1, sub_zero, zero_add,
      add_mul, one_div, inv_mul_eq_div] at ht
    linarith

theorem slope_width_cap {w : ℚ} (hw : 1 ≤ w) : (knotSlope w - 1/w)*w ≤ 1/w := by
  have hp : 0 < w := by linarith
  have ht : 0 < 2*w-1 := by linarith
  unfold knotSlope
  field_simp
  linarith

theorem curve_enclosure (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    0 ≤ curve A x - chordQ A x ∧
    curve A x - chordQ A x ≤ 1/widthQ A (rungAt A x) ∧
    1/widthQ A (rungAt A x) < 2/x := by
  obtain ⟨hr,hu⟩ := rational_bracket A hx
  obtain ⟨h1,h2,_⟩ := widths_grow A hr.1
  have h3 := h1.trans h2
  obtain ⟨hlo,hup⟩ := rise_enclosure (patch_regular A hr.1) (rung_local hr)
  rw [(chart_agrees hr).1]
  simp only [chart, chordQ, add_sub_add_left_eq_sub]
  refine ⟨hlo, hup.trans (slope_width_cap h3), ?_⟩
  apply (div_lt_div_iff₀ (by linarith : 0 < widthQ A (rungAt A x)) (by linarith : 0 < x)).mpr
  unfold widthQ at *
  linarith

theorem factorial_rung_width (k : ℕ) :
    widthQ factorialRuler k = ((k * k.factorial : ℕ) : ℚ) := by
  change (flexp (k+1) : ℚ) - flexp k = _
  rw [flexp_eq_factorial, flexp_eq_factorial, Nat.factorial_succ]
  push_cast
  ring

/-- The same rational cap bounds the interpolation lift and the #150 Euler width. -/
theorem euler_curve_pincer {N : ℕ} (hn : 0 < N) (a : ℤ) :
    ∃ h : 0 < flog N,
      pincerWidthQ (eulerTailPincer a (flog N) h) = 1 / ((flog N : ℚ) * (flog N).factorial) ∧
      0 ≤ fLogQ N - chordQ factorialRuler N ∧
      fLogQ N - chordQ factorialRuler N ≤ pincerWidthQ (eulerTailPincer a (flog N) h) ∧
      pincerWidthQ (eulerTailPincer a (flog N) h) < 2 / (N:ℚ) := by
  have h : 0 < flog N := factorialRuler.start hn
  have eq := (ef25_factorial_tail_pincer a (flog N) h).2
  rw [Rat.divInt_eq_div] at eq
  push_cast at eq
  have hc := curve_enclosure factorialRuler (x := N) (by exact_mod_cast (show 1 ≤ N from hn))
  rw [rungAt, Nat.floor_natCast, factorial_rung_width] at hc
  rw [Nat.cast_mul] at hc
  refine ⟨h,eq,?_⟩
  rw [eq]
  exact hc

/-- The rational parallax at the recovered integer levels is exactly the native one. -/
theorem recovered_parallax {N : ℕ} (hn : 0 < N) :
    0 < ((⌊fLogQ N⌋₊ : ℚ) - ⌊pLogQ N⌋₊) /
      ((1 + (⌊pLogQ N⌋₊ : ℚ)) * (1 + (⌊fLogQ N⌋₊ : ℚ))) := by
  have h : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  rw [fLogQ, pLogQ, curve_floor factorialRuler h, curve_floor primorialRuler h, Nat.floor_natCast]
  exact (flickerParallax_pos_of_pos hn).1

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
