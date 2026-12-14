module

public import Goldbach.Research.FLogCurves.ReciprocalRungs
public import RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge
open RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
open RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge (glogRecip u085)

/-- The Gamma argument is k+1 on the real chart and k on glogRecip. -/
theorem gLogQ_real (k : ℕ) : (gLogQ k : ℝ) = glogReal ((k:ℝ)+1) := by
  unfold gLogQ
  push_cast
  linarith [glogReal_nat_succ k]

theorem gLogQ_complex (k : ℕ) : (gLogQ k : ℂ) = glogRecip (k:ℂ) := by
  have h := congrArg Complex.ofReal (gLogQ_real k)
  rw [glogReal_eq_glogRecip_ofReal] at h
  simpa using h

/-- Preserve the coordinate inside the rung. Removing the exact tangent
    excess converts the reading back to its affine position. -/
theorem curve_real_position (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    let k := ⌊curve A x⌋₊
    let e := ((curve A x - chordQ A x : ℚ) : ℝ)
    0 ≤ e ∧ e < 2/(x:ℝ) ∧
    (x:ℝ) = A.mark k + (widthQ A k : ℝ) * ((curve A x : ℝ) - k - e) := by
  obtain ⟨ha,hb,hc⟩ := curve_enclosure A hx
  have ht := widths_grow A (rational_bracket A hx).1.1
  have hw : 0 < widthQ A (rungAt A x) := by linarith [ht.1,ht.2.1]
  have hid : x = A.mark (rungAt A x) + widthQ A (rungAt A x) *
      (curve A x - (rungAt A x : ℚ) - (curve A x - chordQ A x)) := by
    unfold chordQ
    dsimp only
    field_simp
    ring
  dsimp only
  rw [curve_floor A hx]
  refine ⟨by exact_mod_cast ha, by exact_mod_cast hb.trans_lt hc, ?_⟩
  have ht' := congrArg (fun u : ℚ => (u:ℝ)) hid
  push_cast at ht' ⊢
  exact ht'

theorem curve_real_log (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    let k := ⌊curve A x⌋₊
    Real.log (A.mark k : ℝ) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < Real.log (A.mark (k+1) : ℝ) := by
  obtain ⟨⟨_,hl,_⟩,hu⟩ := rational_bracket A hx
  dsimp only
  rw [curve_floor A hx]
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hx)
  exact ⟨Real.log_le_log (Nat.cast_pos.mpr (A.pos _)) (by exact_mod_cast hl),
    Real.log_lt_log hx' (by exact_mod_cast hu)⟩

theorem curve_square_real_log (A : Ruler) {x : ℚ} (hx : 1 ≤ x) :
    let k := ⌊curve (squareRuler A) x⌋₊
    2 * Real.log (A.mark k : ℝ) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < 2 * Real.log (A.mark (k+1) : ℝ) := by
  have h := curve_real_log (squareRuler A) hx
  simpa only [squareRuler, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h

/-- Translate the two factorial marks to the reciprocal Gamma chart. -/
theorem gamma_mark_log (k : ℕ) :
    Real.log (flexp k : ℝ) = -Real.log (1 + glogReal ((k:ℝ)+1)) := by
  rw [flexp_eq_factorial, glogReal_nat_succ, Real.log_inv, neg_neg]

theorem factorial_gamma_logs {x : ℚ} (hx : 1 ≤ x) :
    let f := ⌊fLogQ x⌋₊
    let s := ⌊sqFlogQ x⌋₊
    (-Real.log (1 + glogReal ((f:ℝ)+1))) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < -Real.log (1 + glogReal (((f+1:ℕ):ℝ)+1)) ∧
    2 * -Real.log (1 + glogReal ((s:ℝ)+1)) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < 2 * -Real.log (1 + glogReal (((s+1:ℕ):ℝ)+1)) := by
  dsimp only
  rw [← gamma_mark_log, ← gamma_mark_log, ← gamma_mark_log, ← gamma_mark_log]
  have hf := curve_real_log factorialRuler hx
  exact ⟨hf.1,hf.2,curve_square_real_log factorialRuler hx⟩

/-- Lower and upper log scales from the native binDepth bounds. -/
theorem primorial_log_range (k : ℕ) :
    Real.log (flexp k : ℝ) + (∑ i ∈ Finset.Icc 1 k, Real.log (binDepth i : ℝ)) -
      (k:ℝ) * Real.log 10 ≤ Real.log (pexp k : ℝ) ∧
    Real.log (pexp k : ℝ) ≤ Real.log (flexp k : ℝ) +
      (∑ i ∈ Finset.Icc 1 k, Real.log (binDepth i : ℝ)) + (k:ℝ) * Real.log 8 :=
  (flog_plog_real_log_parallax_and_sandwich k).2.2.2.2

theorem primorial_curve_logs {x : ℚ} (hx : 1 ≤ x) :
    let p := ⌊pLogQ x⌋₊
    let t := ⌊sqPlogQ x⌋₊
    let base := fun k : ℕ => Real.log (flexp k : ℝ) +
      ∑ i ∈ Finset.Icc 1 k, Real.log (binDepth i : ℝ)
    base p - (p:ℝ) * Real.log 10 ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < base (p+1) + ((p+1:ℕ):ℝ) * Real.log 8 ∧
    2 * (base t - (t:ℝ) * Real.log 10) ≤ Real.log (x:ℝ) ∧
    Real.log (x:ℝ) < 2 * (base (t+1) + ((t+1:ℕ):ℝ) * Real.log 8) := by
  have hp := curve_real_log primorialRuler hx
  have ht := curve_square_real_log primorialRuler hx
  exact ⟨(primorial_log_range _).1.trans hp.1, hp.2.trans_le (primorial_log_range _).2,
    (mul_le_mul_of_nonneg_left (primorial_log_range _).1 (by norm_num : (0:ℝ) ≤ 2)).trans ht.1,
    ht.2.trans_le (mul_le_mul_of_nonneg_left (primorial_log_range _).2 (by norm_num))⟩

/-- The parallax of the actual rational readings, including their
    within-rung positions. This also identifies the two #085 coordinates. -/
def diskRead (p f : ℚ) : Prop :=
  let P := (p:ℝ)
  let F := (f:ℝ)
  flickerParallax P F = ((1 / (1+p) - 1 / (1+f) : ℚ) : ℝ) ∧
  flickerParallax P F =
    (u085 ((1+F : ℝ) : ℂ)).re - (u085 ((1+P : ℝ) : ℂ)).re ∧
  0 < flickerParallax P F ∧ flickerParallax P F < 1

theorem curve_disk_read (A B : Ruler) {x : ℚ} (hx : 1 ≤ x)
    (h : A.cut ⌊x⌋₊ + 1 ≤ B.cut ⌊x⌋₊) : diskRead (curve A x) (curve B x) := by
  obtain ⟨ha,hb⟩ := curve_index_exact A hx
  have hc := (curve_index_exact B hx).1
  have hstep : (rungAt A x:ℚ) + 1 ≤ rungAt B x := by
    unfold rungAt
    exact_mod_cast h
  have h0 : 0 ≤ (curve A x : ℝ) :=
    Rat.cast_nonneg.mpr ((Nat.cast_nonneg _).trans ha)
  have h1 : (curve A x : ℝ) < (curve B x : ℝ) :=
    Rat.cast_lt.mpr (hb.trans_le (hstep.trans hc))
  have h2 := h0.trans h1.le
  obtain ⟨he,hbnd⟩ := flickerParallax_eq_sub_inv h0 h2
  refine ⟨by simpa using he, ?_, hbnd h1⟩
  rw [flickerParallax, (flickerCompress_eq_u085_re h0).1, (flickerCompress_eq_u085_re h2).1]

theorem five_curve_bridge {x : ℚ} (hx : 1 ≤ x) :
    diskRead (pLogQ x) (fLogQ x) ∧ diskRead (sqPlogQ x) (sqFlogQ x) ∧
    (gLogQ ⌊fLogQ x⌋₊ : ℂ) = glogRecip (⌊fLogQ x⌋₊ : ℂ) ∧
    (gLogQ ⌊sqFlogQ x⌋₊ : ℂ) = glogRecip (⌊sqFlogQ x⌋₊ : ℂ) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  exact ⟨curve_disk_read primorialRuler factorialRuler hx (plog_lt_flog hn),
    curve_disk_read (squareRuler primorialRuler) (squareRuler factorialRuler)
      hx (plog_lt_flog (Nat.sqrt_pos.mpr hn)), gLogQ_complex _, gLogQ_complex _⟩

/-- A rational progression on any of the four curves gives strictly
    negative interior weights for the two-step Abel identity. -/
theorem curve_abel_sign (R : Ruler) {s d : ℚ} (hs : 1 ≤ s) (hd : 0 < d) (j : ℕ) :
    let K := fun i : ℕ => curve R (s + (i:ℚ)*d)
    K j - 2*K (j+1) + K (j+2) < 0 := by
  let x := s + (j:ℚ)*d
  have hx : 1 ≤ x := hs.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hd.le))
  have h := curve_strict_concavity R hx (show x < x+d by linarith)
    (show x+d < x+2*d by linarith)
  rw [add_sub_cancel_left, show x+2*d-(x+d) = d by ring] at h
  have h' := lt_of_mul_lt_mul_right h hd.le
  dsimp only
  push_cast
  rw [show s+((j:ℚ)+1)*d = x+d by unfold x; ring,
    show s+((j:ℚ)+2)*d = x+2*d by unfold x; ring]
  change curve R x - 2*curve R (x+d) + curve R (x+2*d) < 0
  linarith

/-- With nonnegative prefix B the four boundary terms give an upper
    bound after casting the signed rational sum to the real line. -/
theorem curve_abel_boundary (R : Ruler) {s d : ℚ} (hs : 1 ≤ s) (hd : 0 < d)
    (A B : ℕ → ℚ) (N : ℕ) (hab : ∀ j, B (j+1) - B j = A j)
    (hb : ∀ j ∈ Finset.range N, 0 ≤ B j) :
    let K := fun i : ℕ => curve R (s + (i:ℚ)*d)
    (∑ j ∈ Finset.range N, ((A (j+1):ℝ) - A j) * (K (j+2):ℝ)) ≤
      (A N:ℝ) * K (N+1) - (A 0:ℝ) * K 1 + (B N:ℝ) * ((K N:ℝ) - K (N+1)) -
        (B 0:ℝ) * ((K 0:ℝ) - K 1) := by
  let K := fun i : ℕ => curve R (s + (i:ℚ)*d)
  have h := RiemannHypothesis.Research.All10BWeilAllKDilationAndDiscreteAbelERHBridge.iterated_abel_two_step
    A B K hab N
  have he : ∑ j ∈ Finset.range N, B j * (K j - 2*K (j+1) + K (j+2)) ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (hb j hj) (curve_abel_sign R hs hd j).le
  have hc := Rat.cast_le (K := ℝ) |>.mpr (h.trans_le (add_le_of_nonpos_right he))
  push_cast at hc
  exact hc

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
